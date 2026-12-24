"""Deterministic finite checks of the higher-dimensional gluing formulas."""
from fractions import Fraction
from itertools import product
from random import Random


def rows(v):
    s = -1
    p = [v[0]] + [-x for x in v[1:]]
    out = []
    for i in range(len(v)):
        assert p[0] == v[i]
        assert sorted(map(abs, p)) == sorted(map(abs, v))
        out.append(p)
        p = [s*x for x in p[1:]+[-p[0]]]
        s = 1
    assert p == out[0]
    return out


def numerators(ps, x, q):
    d = len(ps)
    D = q**d + x**d
    powers = [q**(d-1-j) * x**j for j in range(d)]
    w = [sum(a*t for a, t in zip(p, powers)) for p in ps]
    for i in range(d):
        s = -1 if i == 0 else 1
        assert q*w[i] == D*ps[i][0] + s*x*w[(i+1) % d]
    return q, w, D


def test_placements():
    rng = Random(390263)
    checks = samples = 0
    for d in range(2, 14):
        M = d*(d-1)+1
        Q = 3*M
        K = 0
        for _ in range(d):
            K = (1+2*M)*(1+2*K)
        R = 512**2
        scale = 40*(Q**d)*R*K + 1
        vecs = ([x for x in product((-1, 0, 1), repeat=d) if any(x)]
                if d <= 5 else
                [tuple(int(i==j) for j in range(d)) for i in range(d)] +
                [tuple(rng.randint(-50, 50) for _ in range(d)) for _ in range(52)])
        for raw in vecs:
            v = [x*scale for x in raw]
            ps = rows(v)
            good = []
            for x in range(M, 2*M):
                q, w, D = numerators(ps, x, Q)
                if min(map(abs, w)) > 40*(Q**d)*R:
                    good.append((x, w, D))
                samples += 1
            assert good
            x, w, D = good[0]
            offs = [rng.randint(-R, R) for _ in v]
            a = [q*z//D for z in w]
            rounded = [b-(b-o)%R for b,o in zip(a,offs)]
            for i, b in enumerate(rounded):
                assert (b-offs[i])%R == 0 and 0 <= q*w[i] - b*D < R*D
                s = -1 if i == 0 else 1
                required = s*(b-v[i])
                j = (i+1)%d
                assert required*rounded[j] > 0
                assert 12*R <= abs(required) <= abs(rounded[j])-12*R
                assert abs(required-Fraction(x,Q)*rounded[j]) <= 2*R
            checks += 1
    # A slope fixed in advance fails on the integer vector (1, 2).
    assert numerators(rows((1, 2)), 1, 2)[1][0] == 0
    return checks, samples


def test_rows():
    rng = Random(29371)
    checks = 0
    for d in range(2, 17):
        for _ in range(32):
            bit = [[rng.randrange(2) for j in range(19)] for _ in range(d)]
            def sums(i,t):
                return (t//19)*sum(bit[i]) + sum(bit[i][:t%19])
            v = [0] + [rng.randint(-40, 40) for _ in range(1,d)]
            last = None
            for a in range(-70,71):
                y = [a] + [0]*(d-1)
                for i in range(d-1, 0, -1):
                    j = (i+1)%d
                    y[i] = v[i]+sums(j,y[j])
                out = [y[i] + (1 if i==0 else -1)*sums((i+1)%d, y[(i+1)%d])
                       for i in range(d)]
                assert out[1:] == v[1:]
                gap = 1 + int(all(bit[i][z%19] for i,z in enumerate(y)))
                if last is not None:
                    x0, gap0, prev = last
                    assert out[0] == x0+gap0
                    assert max(abs(b-c) for b,c in zip(y,prev)) <= d*gap0
                last = (out[0], gap, y)
                checks += 1
    # Changing the sign on the closing edge permits a collapse.
    for d in range(2,12):
        def wrong_image(x):
            return [x[i]-x[(i+1)%d] for i in range(d)]
        assert wrong_image([0]*d) == wrong_image([5]*d)
    return checks


def test_arms():
    checks = 0
    for r in (512, 539):
        for k in (3, 4, 6):
            R = r**(k-1)
            Z = 2*(r**k-1)//(r-1)
            z = 2*(R-1)//(r-1)
            assert Z == 2*R+z
            G = [(12+8*p+(-2 if p<5 else 2))*R+48*(R-1)//(r-1)
                 for p in range(10)]
            assert min(b-a for a,b in zip(G, G[1:])) == 8*R
            for a in range(r):
                for p,g in enumerate(G):
                    arm = range(5) if a <= g//R else range(5,10)
                    for c in arm:
                        gate = a*R + (12+8*c+(-2 if c<5 else 2))*(R//r) + 48*((R//r)-1)//(r-1)
                        for i in range(k-1):
                            src = a*R + (12+8*c)*(R//r)+2*((R//r)-1)//(r-1)
                            if i:
                                src += r**(i-1)
                            assert (gate<src<g) if c<5 else (g<src<gate)
                            checks += 1
    return checks


if __name__ == "__main__":
    print("placements, slopes", test_placements())
    print("cyclic rows", test_rows())
    print("gates", test_arms())
    print("PASS")
