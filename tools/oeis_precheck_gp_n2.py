"""Multi-offset and keyword OEIS pre-check utility for pi*(GP(n, 2))."""

from __future__ import annotations

import json
from typing import Dict, List
import urllib.parse
import urllib.request

DEFAULT_UA = (
    "Mozilla/5.0 (compatible; Google-Agent; "
    "+https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
)


def build_oeis_queries(terms: List[int]) -> List[Dict[str, str]]:
    """Generate multi-offset sequence queries and pebbling keyword queries."""
    queries: List[Dict[str, str]] = [
        {"kind": "exact_offset_n5", "query": ",".join(str(x) for x in terms)},
    ]
    if len(terms) >= 5:
        queries.append(
            {"kind": "shifted_offset_n6", "query": ",".join(str(x) for x in terms[1:])}
        )
    queries.extend(
        [
            {"kind": "keyword_optimal_pebbling", "query": '"optimal pebbling"'},
            {"kind": "keyword_pebbling_number", "query": '"pebbling number"'},
            {"kind": "keyword_petersen_pebbling", "query": '"pebbling" "Petersen"'},
        ]
    )
    return queries


def check_oeis_query(query: str, timeout: int = 15) -> Dict[str, object]:
    """Query OEIS JSON API for a single sequence or keyword string."""
    url = f"https://oeis.org/search?q={urllib.parse.quote(query)}&fmt=json"
    req = urllib.request.Request(url, headers={"User-Agent": DEFAULT_UA})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    results = data if isinstance(data, list) else (data.get("results") or [])
    matches = []
    for item in results[:10]:
        num = item.get("number")
        matches.append(
            {
                "id": f"A{num:06d}" if isinstance(num, int) else str(num),
                "name": item.get("name", ""),
                "data": str(item.get("data", ""))[:100],
            }
        )
    return {"query": query, "match_count": len(results), "top_matches": matches}
