"""Small independent checks. No sampling, network, files or external packages."""
from itertools import product
from math import factorial
from fractions import Fraction
from collections import Counter
from pathlib import Path
import json


def examples():
    # Exhaust every small ticket list and collect physical (character, finish)
    # pairs directly. This does not use the proof's set-inclusion shortcut.
    for n in range(2, 6):
        for k in range(1, n + 1):
            a = b = 0
            for xs in product(range(n), repeat=k):
                single = {(d, d == t) for t in xs for d in range(n)}
                clustered = {(d, t == 0) for t in xs for d in range(n)}
                a += len(single) == 2*n
                b += len(clustered) == 2*n
            assert b == n**k - 1 - (n-1)**k
            assert a == (factorial(n) if k == n else 0)
            if n >= 3 and k >= 2:
                assert a < b

    # Count the 12-case experiment again using a state recurrence.
    # A state is the number of distinct foils already seen.
    states = Counter({0: 1})
    for _ in range(12):
        new = Counter()
        for seen, ways in states.items():
            new[seen] += seen * ways
            new[seen+1] += (12-seen) * ways
        states = new
    # For B, two bits say whether we have seen a plain and/or a foil case.
    masks = Counter({0: 1})
    for _ in range(12):
        new = Counter()
        for mask, ways in masks.items():
            new[mask | 1] += 11*ways
            new[mask | 2] += ways
        masks = new
    assert sum(states.values()) == sum(masks.values()) == 12**12
    assert states[12] == factorial(12) == 479001600
    assert masks[3] == 12**12 - 11**12 - 1 == 5777672071534
    assert 12000*states[12] < masks[3]

    # Ticket 12 represents a case with no hidden figure.
    pool = [12]*132 + list(range(12))
    for seen in range(12):
        survivors = [t for t in pool if t >= seen]
        assert len(survivors) == 144-seen and survivors.count(seen) == 1

    # All three projections of both factories must cover the entire square.
    losses = []
    for c in [0, 1]:
        triples = [(i, (i+j)%13, (i+2*j+c)%13) for i,j in product(range(13), repeat=2)]
        for x,y in [(0,1), (0,2), (1,2)]:
            assert len({(p[x],p[y]) for p in triples}) == 169
        losses.append(sum(a == b == d for a,b,d in triples))
    assert losses == [13,0]
    return {"histories": 12**12, "guaranteed": states[12], "jackpot": masks[3],
            "ratio": str(Fraction(masks[3], states[12])), "triple_failures": losses,
            "triple_seeds": 169, "last_box": "1/133"}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute")
    result = examples()
    manifest = Path(__file__).parents[1] / "verification.json"
    if manifest.exists():
        assert result == json.loads(manifest.read_text(encoding="utf-8"))["examples"]
    print(json.dumps(result, indent=2))
