-- TASLAK_ONERI -> STATIK_VE_EK_DOGRULANDI (Canli DDL ROLLBACK dry-run salt-okunur PG17 kapisi nedeniyle acik)
-- Kaynak: HIBRIT-KESIF-202611281542-7EB818 | Paket: STRAT-CD5CD79EA4
-- Hedef: AlpLab Bulut v15 PG17 KONU-2 / KONU-12 cift-zamanli HyperMem TKG katmani
-- Canli PG17 ortam kontrolu (2026-12-16): PostgreSQL 17.11, btree_gist 1.7 kurulu, public.hypermem_* henuz yok.

CREATE EXTENSION IF NOT EXISTS btree_gist;

CREATE TABLE IF NOT EXISTS public.hypermem_topics (
    topic_id TEXT PRIMARY KEY,
    created_tx TIMESTAMPTZ NOT NULL DEFAULT clock_timestamp()
);

CREATE TABLE IF NOT EXISTS public.hypermem_episodes (
    episode_id TEXT PRIMARY KEY,
    topic_id TEXT NOT NULL REFERENCES public.hypermem_topics(topic_id),
    source_agent TEXT NOT NULL,
    recorded_tx TIMESTAMPTZ NOT NULL DEFAULT clock_timestamp()
);

CREATE TABLE IF NOT EXISTS public.hypermem_bitemporal_facts (
    fact_id BIGSERIAL PRIMARY KEY,
    topic_id TEXT NOT NULL REFERENCES public.hypermem_topics(topic_id),
    episode_id TEXT NOT NULL REFERENCES public.hypermem_episodes(episode_id),
    subject_uri TEXT NOT NULL,
    predicate_uri TEXT NOT NULL,
    object_value TEXT NOT NULL,
    attributes_touched JSONB NOT NULL DEFAULT '[]'::jsonb,
    mapping_arxiv_ref TEXT NOT NULL DEFAULT 'arXiv:2511.06455',
    source_agent TEXT NOT NULL,
    source_weight DOUBLE PRECISION NOT NULL CHECK (source_weight > 0.0),
    valid_range TSTZRANGE NOT NULL,
    tx_range TSTZRANGE NOT NULL DEFAULT tstzrange(clock_timestamp(), NULL, '[)'),
    superseded_by BIGINT REFERENCES public.hypermem_bitemporal_facts(fact_id),
    EXCLUDE USING gist (
        subject_uri WITH =,
        predicate_uri WITH =,
        source_agent WITH =,
        valid_range WITH &&,
        tx_range WITH &&
    )
);

CREATE INDEX IF NOT EXISTS idx_hypermem_bitemporal_asof
    ON public.hypermem_bitemporal_facts USING gist (valid_range, tx_range);
