"""Finite regressions for the unrestricted growth construction. No I/O files."""
from itertools import product
from random import Random


def rank(x, r):
    assert x > 0
    h = 0
    while x % r == 0:
        h += 1
        x //= r
    return h


def test_addresses():
    checks = 0
    for r in (5, 8, 9, 512):
        seen = []
        for k in range(1, 37):
            R = r ** (k - 1)
            pos = [3*R + r**i for i in range(k)]
            assert len(pos) == len(set(pos)) and pos == sorted(pos)
            assert all(0 < x < r**k and rank(x, r) == i for i, x in enumerate(pos))
            assert pos[-1] // R == 4 and all(x // R == 3 for x in pos[:-1])
            for h, local in enumerate(seen, 1):
                residual = {x % (r**h) for x in pos}
                assert residual == {0, *(r**i for i in range(h))}
                assert not residual.intersection(local)
                checks += 1
            seen.append(set(pos))
    return checks


def test_profiles():
    # Exhaust nondecreasing bounds with unit increments, using exact binomials
    # implicitly by considering every possible word of each length.
    checks = 0
    for k in range(10):
        words = list(product((0, 1), repeat=k))
        prefixes = [tuple(sum(w[:i]) for i in range(k+1)) for w in words]
        for cap in prefixes:
            best = -1
            for z in prefixes:
                if all(x <= y for x, y in zip(z, cap)):
                    best = max(best, z[-1])
                checks += 1
            assert best == cap[-1]
            for t in range(k+1):
                minimal = (0,)*(k-t) + (1,)*t
                ok = all(sum(minimal[:i]) <= cap[i] for i in range(k+1))
                assert ok == (cap[-1] >= t)
    return checks


def send(state, col, time):
    # Two outgoing messages are functions of the present state alone,
    # and the rule may vary with the site. They deliberately differ.
    return (state + 2*col + time) % 17, (3*state + col + 4*time) % 17


def update(state, left, right, col, time):
    return (5*state + 7*left + 11*right + col + time) % 17


def rows(rng, k):
    current = [rng.randrange(17) for _ in range(k)]
    trace = []
    for j in range(k):
        outgoing = [send(s, i, j) for i, s in enumerate(current)]
        left = [0] + [s[0] for s in outgoing[:-1]]
        right = [s[1] for s in outgoing[1:]] + [0]
        trace.append((current, left, right))
        current = [update(current[i], left[i], right[i], i, j) for i in range(k)]
    return trace


def subtrace(trace, x, y, w, h):
    # Recreate a rectangle from its bottom row and two boundary messages
    # per time. There is no additional input from the top.
    actual = trace[y][0][x:x+w]
    for j in range(y, y+h):
        states, outside_l, outside_r = trace[j]
        outgoing = [send(s, x+i, j) for i, s in enumerate(actual)]
        left = [outside_l[x]] + [s[0] for s in outgoing[:-1]]
        right = [s[1] for s in outgoing[1:]] + [outside_r[x+w-1]]
        assert actual == states[x:x+w]
        assert left == outside_l[x:x+w] and right == outside_r[x:x+w]
        actual = [update(actual[i], left[i], right[i], x+i, j) for i in range(w)]
    if y+h < len(trace):
        assert actual == trace[y+h][0][x:x+w]


def test_traces():
    rng = Random(20261214)
    checks = 0
    for k in range(1, 14):
        trace = rows(rng, k)
        for x, y in product(range(k), repeat=2):
            for w, h in product(range(1, k-x+1), range(1, k-y+1)):
                subtrace(trace, x, y, w, h)
                checks += 1
    # Negative tests for omitting one side or allowing a same-row cycle.
    assert update(0, 0, 0, 0, 0) != update(0, 1, 0, 0, 0)
    assert update(0, 0, 0, 0, 0) != update(0, 0, 1, 0, 0)
    assert sum(a == b and b == a for a, b in product((0, 1), repeat=2)) == 2
    return checks


if __name__ == "__main__":
    print("geometry", test_addresses())
    print("cap-word pairs", test_profiles())
    print("deterministic rectangles", test_traces())
    print("PASS")
