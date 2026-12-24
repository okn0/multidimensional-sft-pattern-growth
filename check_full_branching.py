"""Finite tests for the full branching construction. No oracle or external inputs.

Run with python -B -X utf8 check_full_branching.py. The coordinate tests
are independent of the unbounded rejection-time hypothesis.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def slots(r, k):
    size = r ** (k - 1)
    u = (size - 1) // (r - 1)
    jumps = [0] + [r**i for i in range(k - 1)]
    x = [[(12 + 8 * d) * size + 2 * u + i for i in jumps] for d in range(10)]
    y = [[(110 + 8 * d) * size + 6 * u + i for i in jumps] for d in range(10)]
    g = [(10 + 8 * d + 4 * (d >= 5)) * size + 48 * u for d in range(10)]
    return x, y, g, 2 * u, (r - 1) * size + (r - 2) * u


def digit_band(r):
    x, y, g, low, high = slots(r, 1)
    mx = set(sum(x, []) + g)
    my = set(sum(y, []) + [low, high])
    b = set(range(r)) - mx - my - {2, 3, 6, 7, 48, r-2}
    assert len(mx) == 20 and len(my) == 12 and 5 * (r - len(b)) < r
    return mx, my, b


def verify_positions(r, stats):
    mx, my, b = digit_band(r)
    for k in range(1, 11):
        size = r ** (k - 1)
        x, y, g, low, high = slots(r, k)
        assert 0 <= low < high < size * r
        for d in range(10):
            assert len(set(x[d])) == len(set(y[d])) == k
            assert sorted(x[d]) == x[d] and sorted(y[d]) == y[d]
            assert low < min(y[d]) and max(y[d]) < high
            assert (g[d] < min(x[d])) if d < 5 else (g[d] > max(x[d]))
            if d:
                assert max(g[d-1], *x[d-1]) // size < min(g[d], *x[d]) // size
            for coords, markers, tail in (
                (x[d], mx, {2, 3}), (y[d], my, {6, 7}),
                ([g[d]], mx, {48}), ([low, high], my, {2, r-2})
            ):
                for z in coords:
                    assert z // size in markers
                    assert z // size not in b
                    for i in range(k-1):
                        q = z // (r ** i) % r
                        assert q in tail and q not in markers | b | {0, r-1}
                        stats["tail"] += 1
        if k == 1:
            continue
        s = size // r
        xc, yc, _, _, _ = slots(r, k-1)
        reserved = {z // s for z in sum(y, []) + [low, high]}
        for j in range(r):
            for c in range(10):
                for i, y0 in enumerate(yc[c]):
                    y1 = j * size + y0
                    assert low < y1 < high and y1 // s not in reserved
                    assert y1 // s % r == 110 + 8 * c
                    stats["rows"] += 1
        for a in range(r):
            for d, tap in enumerate(g):
                right = a <= tap // size
                for c in (range(5) if right else range(5, 10)):
                    for i, x0 in enumerate(xc[c]):
                        source = a * size + x0
                        assert (source < tap if right else source > tap)
                        child_gate = a * size + slots_child_gate(r, k-1, c)
                        assert (child_gate < source if right else child_gate > source)
                        assert x[d][i] // size != tap // size
                        stats["routes"] += 1
                        if a == tap // size:
                            stats["same_child_tap"] += 1
        # A downward-only input rule would miss the extreme lower row.
        for d in range(10):
            assert max(sum(yc, [])) < y[d][-1]
            assert (r-1)*size + min(sum(yc, [])) > y[d][-1]
            stats["requires_both_vertical_directions"] += 1


def slots_child_gate(r, k, d):
    size = r ** (k - 1)
    return (12 + 8*d + (-2 if d < 5 else 2)) * size + 48*((size-1)//(r-1))

def verify_suffixes(stats):
    # The four possible marker/nonmarker pairs. A primary diagram may
    # start exactly on a marker and consume no other markers. Report
    # prefixes also admit an arbitrary initial letter.
    for length in range(1, 9):
        for word in product(range(4), repeat=length):
            live = set()
            for i in range(length):
                x = bool(word[i] & 1) and all(z & 1 == 0 for z in word[i+1:])
                y = bool(word[i] & 2) and all(z & 2 == 0 for z in word[i+1:])
                report = (i+1 == length or
                          (word[i+1] & 2 and all(z & 2 == 0 for z in word[i+2:])))
                if x or y or report:
                    live.add(i)
            assert len(live) <= 4
            stats["marker_words"] += 1
            if len(live) == 4:
                stats["four_possible_origins"] += 1
    assert stats["four_possible_origins"]


def columns(a, b, step):
    return range(min(a, b)//step, max(a, b)//step+1)


def verify_visibility(r, stats):
    # Quotient by height-a squares; only extremal squares of intervals
    # and the squares immediately before/after can change the tests.
    for k in (4, 5, 9):
        x, y, g, low, high = slots(r, k)
        size = r ** (k-1)
        for a in range(1, k-2):
            step = r**a
            cx = lambda i: {q // step for q in x[i]}
            cy = lambda i: {q // step for q in y[i]}
            for d in range(10):
                gate = g[d]//step
                assert gate not in cx(d)
                assert low//step not in cy(d)
                for i, u in enumerate(x[d]):
                    assert u // step % r not in {0, r-1}
                    assert y[d][i] // step % r not in {0, r-1}
                    # Every horizontal incoming copy stays in its own
                    # module's band. The reverse outgoing direction would
                    # expose a report and its read-only gate together.
                    band = columns(g[d], u, step)
                    for c in range(10):
                        if c == d:
                            continue
                        assert g[c] // step not in band
                        assert all(v not in band for v in cx(c))
                    exterior = r*size-1 if d < 5 else 0
                    assert gate not in columns(u, exterior, step)
                    assert gate in columns(u, r*size-1-exterior, step)
                    stats["reverse_direction_failures"] += 1
                    for j, v in enumerate(y[d]):
                        # A row and column seen by the same height-a
                        # square have their common vertex inside it.
                        assert u//step in columns(g[d], x[d][-1 if d < 5 else 0], step)
                        assert v//step in columns(low, y[d][-1], step)
                        stats["crossings"] += 1
            child_y = slots(r, k-1)[1]
            for j in (0, 110, 182, r-1):
                for c in range(10):
                    for v in child_y[c]:
                        row = (j*size+v)//step
                        assert row % r not in {0, r-1}
                        assert row > low//step and all(row not in cy(d) for d in range(10))
                        stats["extreme_seams"] += 1


def verify_votes(stats):
    for num in (0, 1, 2, 3):
        for freed in combinations(range(10), num):
            for bad in product((0, 1), repeat=num):
                for target in (0, 1):
                    bits = [target] * 10
                    for d, value in zip(freed, bad):
                        bits[d] = value
                    for arm in (bits[:5], bits[5:]):
                        correct = int(sum(arm) >= 3) == target
                        if num < 3:
                            assert correct
                            stats["both_arms"] += 1
                        elif not correct:
                            stats["three_releases_failures"] += 1
    assert stats["three_releases_failures"]


def pair_residues(r, digits, delta, b):
    # Solve zeta-xi = delta modulo r^digits using actual carries.
    out1 = out2 = 0
    for index in range(digits):
        for q in sorted(b):
            carry, rem = divmod(q + delta, r)
            if rem in b:
                out1 += q * r**index
                out2 += rem * r**index
                delta = carry
                break
        else:
            raise AssertionError("No admissible digit")
    return out1, out2


def common_ancestors(r, offsets, b):
    # Test both positive and negative block differences. No block with
    # all digits in B can carry a +/-1 to the next place indefinitely.
    assert len(offsets) <= 5
    states = offsets[:]
    for depth in range(64):
        for i in sorted(b):
            choices = [divmod(i+t, r) for t in states]
            if all(z in b for c, z in choices):
                states = [c for c, z in choices]
                break
        else:
            raise AssertionError("No common digit")
        if all(t == 0 for t in states):
            return depth + 1
    raise AssertionError("Carries did not stop")

def verify_interval(r, m, outside_left, outside_right, total, count, b, stats):
    # The two protected endpoint substrings have (length,ones,edge bit).
    # Check all changes by absolute coordinates relative to the first block.
    length1, ones1, edge1 = outside_left
    length2, ones2, edge2 = outside_right
    unit = r**m
    dist = (total-1)*unit + length1 + length2
    assert 12*unit <= count <= dist - 12*unit
    inverted = edge1 and edge2
    target = count
    if inverted:
        ones1, ones2 = length1-ones1, length2-ones2
        edge1, edge2 = 0, 0
        target = dist - count
        stats["complement"] += 1
    xi0 = min(b)*((unit-1)//(r-1))
    a0, b0 = unit, total*unit
    a1, b1 = a0+unit, b0-unit
    middle = target - ones1 - ones2 - edge1*xi0 - edge2*(unit-xi0)
    assert 8*unit <= middle <= b1-a1-8*unit
    xi, zeta = pair_residues(r, m, middle % unit, b)
    start = a1+unit+xi
    end = start+middle
    assert a1 < start < end < b1 and end % unit == zeta
    runs = [(start, end)]
    flips = [start, end]
    if edge1:
        runs.insert(0, (a0, a0+xi0))
        flips.insert(0, a0+xi0)
    if edge2:
        runs.append((b0-unit+xi0, b0))
        flips.append(b0-unit+xi0)
    assert all(i < j for i, j in runs)
    assert all(q < u for (_,q), (u,_) in zip(runs, runs[1:]))
    assert all(f//(r**i) % r in b for f in flips for i in range(m))
    answer = ones1 + ones2 + sum(j-i for i,j in runs)
    assert (dist-answer if inverted else answer) == count
    blocks = [0, total] + [f//unit for f in flips]
    assert len(set(blocks)) == len(blocks) <= 5
    common_ancestors(r, [z - total for z in blocks], b)
    stats["intervals"] += 1
    if len(blocks) == 5:
        stats["needs_five"] += 1


def verify_displacements(r, stats):
    rng = Random(31001+r)
    b = digit_band(r)[2]
    for m in (1, 2, 5):
        unit = r**m
        for j in range(500):
            N = unit*(1000 if j < 32 else rng.randint(1000, 10**8))
            if j < 32:
                other = N * [-1, 0, 1, 2][j//8] // 2
            else:
                other = rng.randint(-N, N)
            u, v = (N if j%2 else -N), other
            if j%4 < 2:
                u, v = v, u
            lam = max((Fraction(1,3), Fraction(2,3)), key=lambda t: abs(u-t*v))
            mu = max((Fraction(1,3), Fraction(2,3)), key=lambda t: abs(v+t*u))
            a = (u-lam*v)/(1+lam*mu)
            bval = (v+mu*u)/(1+lam*mu)
            assert 12*min(abs(a), abs(bval)) >= N
            left = [rng.randrange(unit) for _ in range(2)]
            right = [rng.randrange(unit) for _ in range(2)]
            if j == 0:
                left, right = [unit-1,0], [0,unit-1]
            targets = [int(z)-((int(z)-right[i]+left[i]) % unit)
                       for i,z in enumerate((a,bval))]
            assert abs(a-targets[0]) <= unit and abs(bval-targets[1]) <= unit
            s, t = targets[1]-v, u-targets[0]
            for i, (dist, ones) in enumerate(zip(targets, (s,t))):
                assert dist*ones > 0
                lo, hi = (left[i], right[i]) if dist > 0 else (right[i], left[i])
                blocks, rem = divmod(abs(dist)+lo-hi, unit)
                assert rem == 0
                lengths = [unit-lo,hi]
                endpoints = []
                for z, length in enumerate(lengths):
                    # Include empty right prefix and arbitrary endpoint changes.
                    edge = (j >> z) & 1
                    count = rng.randrange(length)+edge if length else 0
                    endpoints.append((length,count,edge))
                verify_interval(r,m,*endpoints,blocks,abs(ones),b,stats)
            assert (targets[0]+t,targets[1]-s) == (u,v)
            stats["exact_vectors"] += 1


def verify_frequency(stats):
    for r in (512, 521):
        for m in (1, 2, 4, 8, 16):
            for holes in range(m+1):
                leaves = pow(6, holes) * pow(r*r, m-holes)
                assert Fraction(leaves, r**(2*m)) == Fraction(6, r*r)**holes
                stats["area_ratios"] += 1
    # Count a prefix from scratch in small intervals. Include abrupt
    # upward and downward jumps, endpoints 0 and 1, and truncation.
    for vals in [(1, 8, 2, 9), (10, 0, 10, 0), (0, 10, 0, 10), (5, 5, 5, 5)]:
        prior = 0
        for j, value in enumerate(vals, 1):
            start, stop = 2**(j*j), 2**((j+1)**2)
            period = j*value//10
            n = stop-start
            q,h = divmod(n,j)
            total = prior + q*period + min(period,h)
            assert abs(10*total - stop*value)*j <= 10*(j*start+stop+j*j)
            for t in set([0,1,n//2,n-1,n] + list(range(min(n,8192)))):
                a, rem = divmod(t, j)
                count = prior + a*period + min(period,rem)
                assert abs(10*(count-prior)-t*value)*j <= 10*(t+j*j)
                if t <= 64:
                    assert count == prior + sum(z%j<period for z in range(t))
                stats["interior_prefixes"] += 1
            prior = total


def main():
    stats = Counter()
    for r in (512, 521):
        verify_positions(r, stats)
        verify_visibility(r, stats)
        verify_displacements(r, stats)
    verify_suffixes(stats)
    verify_votes(stats)
    verify_frequency(stats)
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
