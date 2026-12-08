# TASLAK_ONERI: micro_product_credit_allocator.py
"""
KONU-9-MIKRO-URUN-KREDI (calisma_alani=dorg5525)
Sifir-Nakit Startup/OSS Hibe Basvuru Paketleri ve Mikro Urun Kredi Tahsis Dogrulayicisi.
Para birimi: Yalnizca USD. Harici bagimlilik yoktur (Python 3 standart kutuphane).
"""

from dataclasses import dataclass
from typing import List, Dict, Set, Tuple


@dataclass(frozen=True)
class GrantPackage:
    grant_id: str
    provider: str
    credit_usd: int          # Tam sayi USD (kurus hatasini onlemek icin tam USD)
    expiry_days: int         # Kalan gecerlilik suresi (gun)
    allowed_categories: Set[str]
    single_product_lock: bool  # True ise bu hibe yalnizca tek bir urune baglanabilir


@dataclass(frozen=True)
class MicroProductDemand:
    product_name: str        # Muhur, Altech, Tahta Lab, TasteTwin
    category: str            # compute, gpu, storage, api
    required_usd: int        # Tam sayi USD
    priority: int            # 1 = en yuksek oncelik


@dataclass(frozen=True)
class AllocationRecord:
    product_name: str
    grant_id: str
    allocated_usd: int


def allocate_zero_cash_credits(
    grants: List[GrantPackage],
    demands: List[MicroProductDemand],
) -> Tuple[List[AllocationRecord], Dict[str, int], Dict[str, int]]:
    """
    FEFO (First-Expired, First-Out / En Erken Suresi Dolan Ilk Kullanilir) ve
    Oncelik tabanli Sifir-Nakit kredi tahsis algoritmasi.
    
    Donus:
      - allocations: Yapilan tahsis kayitlari
      - remaining_grant_usd: Hibe basina kalan USD
      - unfulfilled_demand_usd: Urun basina karsilanamayan USD (Sifir-nakit geregi nakitle kapatilmaz, is yuku kısılır)
    """
    # Dogrulama: Tum tutarlar pozitif USD olmali
    for g in grants:
        if g.credit_usd < 0 or g.expiry_days <= 0:
            raise ValueError(f"Gecersiz hibe parametresi: {g.grant_id}")
    for d in demands:
        if d.required_usd < 0:
            raise ValueError(f"Gecersiz talep parametresi: {d.product_name}")

    # Hibeleri suresi en erken dolandan baslayarak, esitlikte kilitli olanlara oncelik vererek sirala
    sorted_grants = sorted(
        grants,
        key=lambda g: (g.expiry_days, not g.single_product_lock, g.grant_id)
    )
    # Talepleri oncelik sirasina gore sirala (1 en yuksek)
    sorted_demands = sorted(
        demands,
        key=lambda d: (d.priority, d.product_name, d.category)
    )

    remaining_grant: Dict[str, int] = {g.grant_id: g.credit_usd for g in sorted_grants}
    unfulfilled_demand: Dict[str, int] = {}
    grant_locked_to: Dict[str, str] = {}  # grant_id -> product_name (single_product_lock icin)
    allocations: List[AllocationRecord] = []

    for idx, demand in enumerate(sorted_demands):
        demand_key = f"{demand.product_name}:{demand.category}:{idx}"
        needed = demand.required_usd

        for grant in sorted_grants:
            if needed == 0:
                break
            avail = remaining_grant[grant.grant_id]
            if avail == 0:
                continue
            if demand.category not in grant.allowed_categories:
                continue
            if grant.single_product_lock:
                locked_prod = grant_locked_to.get(grant.grant_id)
                if locked_prod is not None and locked_prod != demand.product_name:
                    continue

            use_usd = min(needed, avail)
            if use_usd > 0:
                remaining_grant[grant.grant_id] -= use_usd
                needed -= use_usd
                if grant.single_product_lock:
                    grant_locked_to[grant.grant_id] = demand.product_name
                allocations.append(
                    AllocationRecord(
                        product_name=demand.product_name,
                        grant_id=grant.grant_id,
                        allocated_usd=use_usd,
                    )
                )

        unfulfilled_demand[demand_key] = needed

    return allocations, remaining_grant, unfulfilled_demand


def verify_zero_cash_invariants(
    grants: List[GrantPackage],
    demands: List[MicroProductDemand],
    allocations: List[AllocationRecord],
    remaining_grant: Dict[str, int],
    unfulfilled_demand: Dict[str, int],
) -> bool:
    """
    Sifir-nakit (0 USD out-of-pocket) ve hibe kurallari degismezlerini (invariants) dogrular.
    """
    grant_map = {g.grant_id: g for g in grants}

    # 1. Hicbir hibeden kapasitesinden fazla USD cekilemez (0 USD nakit asimi garantisi)
    allocated_per_grant: Dict[str, int] = {g.grant_id: 0 for g in grants}
    products_per_grant: Dict[str, Set[str]] = {g.grant_id: set() for g in grants}

    for rec in allocations:
        assert rec.allocated_usd > 0, "Tahsis edilen tutar pozitif USD olmalidir."
        allocated_per_grant[rec.grant_id] += rec.allocated_usd
        products_per_grant[rec.grant_id].add(rec.product_name)

    for g_id, g in grant_map.items():
        assert allocated_per_grant[g_id] + remaining_grant[g_id] == g.credit_usd, (
            f"Hibe kutle korunumu hatasi ({g_id})"
        )
        assert remaining_grant[g_id] >= 0, f"Negatif bakiye / nakit sızıntısı ({g_id})"
        if g.single_product_lock:
            assert len(products_per_grant[g_id]) <= 1, (
                f"Tek urun kilidi ihlali ({g_id}): {products_per_grant[g_id]}"
            )

    # 2. Talep kutle korunumu: Tahsis edilen + karsilanamayan == toplam talep (USD)
    total_demand_usd = sum(d.required_usd for d in demands)
    total_allocated_usd = sum(r.allocated_usd for r in allocations)
    total_unfulfilled_usd = sum(unfulfilled_demand.values())
    assert total_allocated_usd + total_unfulfilled_usd == total_demand_usd, (
        "Talep kutle korunumu hatasi"
    )

    return True


def run_self_tests() -> None:
    # Ornek Hibe Paketi Havuzu (Tumu USD)
    grants = [
        GrantPackage(
            grant_id="GRANT-OSS-FAST-EXPIRY",
            provider="CloudA",
            credit_usd=1000,
            expiry_days=30,
            allowed_categories={"compute", "storage"},
            single_product_lock=False,
        ),
        GrantPackage(
            grant_id="GRANT-STARTUP-LOCKED",
            provider="CloudB",
            credit_usd=2500,
            expiry_days=90,
            allowed_categories={"gpu", "compute", "api"},
            single_product_lock=True,  # Yalnizca tek bir urune baglanabilir
        ),
        GrantPackage(
            grant_id="GRANT-FOUNDERS-POOL",
            provider="CloudC",
            credit_usd=1500,
            expiry_days=180,
            allowed_categories={"compute", "gpu", "storage", "api"},
            single_product_lock=False,
        ),
    ]

    # 4 Cevik Nis Urun Talebi (Muhur, Altech, Tahta Lab, TasteTwin)
    demands = [
        MicroProductDemand("Muhur", "compute", 600, priority=1),
        MicroProductDemand("Altech", "gpu", 2000, priority=1),
        MicroProductDemand("Tahta Lab", "storage", 500, priority=2),
        MicroProductDemand("TasteTwin", "api", 1200, priority=2),
        MicroProductDemand("Altech", "api", 500, priority=3),
    ]

    allocs, rem_grants, unfulfilled = allocate_zero_cash_credits(grants, demands)
    assert verify_zero_cash_invariants(grants, demands, allocs, rem_grants, unfulfilled) is True

    # Deterministik Senaryo Kontrolleri:
    # 1) Muhur (600 USD compute, prio 1) -> En erken suresi dolan GRANT-OSS-FAST-EXPIRY (1000 USD, 30 gun) kullanmali.
    muhur_allocs = [a for a in allocs if a.product_name == "Muhur"]
    assert len(muhur_allocs) == 1
    assert muhur_allocs[0].grant_id == "GRANT-OSS-FAST-EXPIRY"
    assert muhur_allocs[0].allocated_usd == 600

    # 2) Altech (2000 USD gpu, prio 1) -> GRANT-OSS-FAST-EXPIRY gpu desteklemez;
    #    GRANT-STARTUP-LOCKED (2500 USD, 90 gun, single_product_lock=True) Altech'e kilitlenmeli.
    altech_gpu_allocs = [a for a in allocs if a.product_name == "Altech" and a.allocated_usd == 2000]
    assert len(altech_gpu_allocs) == 1
    assert altech_gpu_allocs[0].grant_id == "GRANT-STARTUP-LOCKED"

    # 3) Tahta Lab (500 USD storage, prio 2) -> GRANT-OSS-FAST-EXPIRY'de kalan 400 USD'yi ve
    #    GRANT-FOUNDERS-POOL'dan 100 USD'yi almali.
    tahta_allocs = [(a.grant_id, a.allocated_usd) for a in allocs if a.product_name == "Tahta Lab"]
    assert tahta_allocs == [("GRANT-OSS-FAST-EXPIRY", 400), ("GRANT-FOUNDERS-POOL", 100)]

    # 4) TasteTwin (1200 USD api, prio 2) -> GRANT-STARTUP-LOCKED Altech'e kilitli oldugu icin ORADAN ALAMAZ!
    #    GRANT-FOUNDERS-POOL'dan (kalan 1400 USD) 1200 USD almali.
    tastetwin_allocs = [(a.grant_id, a.allocated_usd) for a in allocs if a.product_name == "TasteTwin"]
    assert tastetwin_allocs == [("GRANT-FOUNDERS-POOL", 1200)]

    # 5) Altech (500 USD api, prio 3) -> GRANT-STARTUP-LOCKED zaten Altech'e kilitli oldugu icin
    #    oradaki kalan 500 USD'yi kullanabilir!
    altech_api_allocs = [
        (a.grant_id, a.allocated_usd)
        for a in allocs
        if a.product_name == "Altech" and a.allocated_usd == 500
    ]
    assert altech_api_allocs == [("GRANT-STARTUP-LOCKED", 500)]

    # Toplam kontrol
    assert rem_grants == {
        "GRANT-OSS-FAST-EXPIRY": 0,
        "GRANT-STARTUP-LOCKED": 0,
        "GRANT-FOUNDERS-POOL": 200,
    }
    assert sum(unfulfilled.values()) == 0
    print("SELF_TEST_OK: total_allocated_usd=4800 remaining_pool_usd=200 cash_overrun_usd=0")


if __name__ == "__main__":
    run_self_tests()
