"""Deterministic boundary and mutation tests for the unrestricted language proof.

Works in ordinary CPython, needs no data files. The arithmetic checks inspect
coordinate words and directed port values. They do not enumerate infinite
configurations or formalize the construction as a whole.
"""
from itertools import product
from random import Random


def rank(r, x):
    assert x != 0
    i = 0
    while x % r == 0:
        i += 1
        x //= r
    return i


def tag(r, x):
    return x // r**rank(r, x) % r


def event(r, x, y):
    """Compute the actual counter increments, in order x,y."""
    px, py = r**rank(r, y), r**rank(r, x)
    return (x // px - (x-1) // px, y // py - (y-1) // py)


def check_events():
    count = missed = 0
    for r in (5, 8, 512, 519):
        for k, h in product(range(1, 9), range(1, 9)):
            for dx, dy in product((1, -1, 2, r+1, r**3-1), repeat=2):
                x, y = dx*r**k, dy*r**h
                main = event(r, x, y)
                thin_x = event(r, x//r, y)
                thin_y = event(r, x, y//r)
                assert (main == (0, 1) and thin_y == (1, 1)) == (h == k+1)
                assert (main == thin_x == (1, 0)) == (k >= h+2)
                if (main == thin_x == (0, 1)) != (k >= h+2):
                    missed += 1
                for b in (-1, 0, 1):
                    # Holding to the next retained site uses floor division
                    # independently of whether the index is negative.
                    for i in (0, 1, h, h+1):
                        assert (x+b)//r//r**i % r == (x+b)//r**(i+1) % r
                count += 1
    assert missed
    return count, missed


def check_boundary():
    count = 0
    for r in (5, 8, 512, 519):
        for h in range(1, 8):
            for k in range(h+1, h+6):
                for sign in (-1, 1):
                    for z in (0, 1, r-1):
                        b = (z*r**(k-h)+sign)*r**h
                        ind = {k-1, k, k+1}
                        # The exceptional incoming register of the interval's
                        # first site must not be identified with its interior.
                        for j in ind:
                            lo = b // r**j
                            hi = (b+r**h-1) // r**j
                            assert lo == hi
                            if b % r**j == 0:
                                assert lo != (b-1) // r**j
                            count += 1
    return count


def check_single_query():
    count = 0
    r = 8
    for m in range(1, 12):
        a = 3*r**(m-1)
        assert tag(r, a) == 3
        for j in range(m):
            low = (tag(r, a-r**j), tag(r, a+r**j))
            assert (low == (r-1, 1)) == (j+1<m)
            if j+1 < m:
                assert rank(r, a+r**j) == j
        for v in product((0, 1), repeat=m):
            bounds = [sum(v[:j]) for j in range(m+1)]
            for t in range(m+1):
                z = (0,)*(m-t) + (1,)*t
                assert all(sum(z[:j]) <= a for j, a in enumerate(bounds)) == (bounds[m] >= t)
                count += 1
    return count


def check_frame():
    """Enumerate frame parent links, and explicitly translate all nine offsets."""
    cases = 0
    for r in (5, 8, 512):
        for x in range(r):
            for y in range(r):
                for a, b in product((-1, 0, 1), repeat=2):
                    X, i = divmod(x+a, r)
                    Y, j = divmod(y+b, r)
                    assert -1 <= X <= 1 and -1 <= Y <= 1
                    assert (r*X+i-x, r*Y+j-y) == (a,b)
                    cases += 1
    return cases


def check_projection():
    """Look at 2p-block windows for aligned low and isolated high positions."""
    cases = 0
    for r in (5, 8, 31, 512):
        for p in range(1, 7):
            for k in range(p+3, p+10):
                B = 3*r**(k-1)
                real = [B+r**i for i in range(k)]
                radius = r**p
                assert [a-B for a in real if -radius <= a-B < radius] == [r**i for i in range(p)]
                for i in range(p+2, k):
                    t = real[i]
                    assert [a-t for a in real if -radius <= a-t < radius] == [0]
                    assert t % radius == B % radius == 0
                    assert t-real[i-1] > radius
                    if i+1 < k:
                        assert real[i+1]-t > radius
                    cases += 1
    return cases


def check_periodic_tail():
    """Genuine and singular positions after repeating a digit block."""
    cases = 0
    r = 8
    rng = Random(110117)
    for p, length in product(range(3, 9), range(4, 9)):
        q = p+length
        low_max = r**(p-2)
        for _, carry, kind in product(range(40), (False, True), range(4)):
            low = r**p-rng.randrange(1, low_max) if carry else rng.randrange(low_max)
            if carry or kind == 0:
                cycle = r**length - 1
            elif kind == 1:
                cycle = 0
            elif kind == 2:
                cycle = 3*r**(length-1)
            else:
                cycle = rng.randrange(r**length)
            hi = cycle*(1+r**length+r**(2*length))
            anchor = low + r**p*hi
            for off in (0, 1, r, low_max-1, low_max):
                x = anchor + off
                # x crossing the first p-boundary has only zero high digits.
                if low+off >= r**p:
                    assert (x//r**p) % r**(3*length) == 0
                if x % r**p:
                    i = rank(r, x)
                    for k in range(p+1, p+3*length+1):
                        if x % r**k == 3*r**(k-1)+r**i:
                            assert k <= q
                if cycle in (0, r**length - 1):
                    s = -low if cycle == 0 else r**p-low
                    assert (anchor+s) % r**(q+1) == 0
                cases += 1
    return cases

def check_cuts():
    """Finite end restrictions, extension at a corner, neutral-edge mutation."""
    count = bad = 0
    for nx, ny in product(range(1, 7), repeat=2):
        for cuts in product(range(nx+1), range(ny+1)):
            for ex, ey in product((0, 1, 3), repeat=2):
                for closex, closey in product((False, True), repeat=2):
                    if closex and (ex or cuts[0] < nx):
                        continue
                    if closey and (ey or cuts[1] < ny):
                        continue
                    m, n = nx+ex, ny+ey
                    u = [i >= cuts[0] for i in range(m)]
                    v = [j >= cuts[1] for j in range(n)]
                    assert (not closex or not any(u)) and (not closey or not any(v))
                    def dead(i,j):
                        return u[i] or v[j]
                    # Each tuple stands for data on the two forward edges.
                    # Give a non-neutral message to every eligible edge.
                    def old(i,j):
                        return (0,0) if dead(i,j) else (2+i+j,3+i+j)
                    def sent(i,j):
                        return old(i,j) if i<nx and j<ny else (0,0)
                    def recv(i,j):
                        west = old(i-1,j)[0] if 0<i<=nx and j<ny else 0
                        south = old(i,j-1)[1] if 0<j<=ny and i<nx else 0
                        return west,south
                    for i,j in product(range(m),range(n)):
                        assert (i<nx and j<ny) or dead(i,j)
                        if dead(i,j):
                            assert sent(i,j) == (0,0)
                            if recv(i,j) != (0,0):
                                bad += 1
                        if i:
                            assert sent(i-1,j)[0] == recv(i,j)[0]
                            assert not u[i-1] or u[i]
                        if j:
                            assert sent(i,j-1)[1] == recv(i,j)[1]
                            assert not v[j-1] or v[j]
                    count += 1
    assert bad
    return count, bad


def check_controls():
    """Compare uniform default 2 with the new residue-indexed maps."""
    cases = 0
    for r in (5, 8, 512):
        # On two sides of a singular boundary the children facing it have
        # different parent residues even though they have the same height.
        extreme = (r-1,0)
        for active in product((False,True),repeat=2):
            for inputs in product((0, 1, r-1, 2), repeat=2):
                phi = [2]*r
                for v, b, c in zip(extreme,active,inputs):
                    if b:
                        phi[v] = c
                assert all(not b or phi[v]==c for v,b,c in zip(extreme,active,inputs))
                cases += 1
        assert all(2 != v for v in extreme)
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This check uses Python assertions.")
    print("grid events and wrong-direction discrepancies", check_events())
    print("boundary intervals",check_boundary())
    print("one-pattern tests",check_single_query())
    print("frame offsets",check_frame())
    print("limit site approximations",check_projection())
    print("periodic coordinate tails",check_periodic_tail())
    print("cuts and failures of the neutral-incoming variant",check_cuts())
    print("single-child control pairs",check_controls())
    print("PASS")
