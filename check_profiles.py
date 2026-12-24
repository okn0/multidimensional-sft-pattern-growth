"""Exact finite checks of the profile interpolation and cumulative records."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random


def cumulative(x):
    out = [0]
    for value in x:
        out.append(out[-1] + value)
    return out


def max_record(words):
    totals = [cumulative(x) for x in words]
    maximum = [max(q) for q in zip(*totals)]
    return tuple(y-x for x, y in zip(maximum, maximum[1:]))


def unary_check(words, candidate):
    # Each tape uses a single left-justified unary word. Check that
    # Boolean OR of these unary tracks implements maximum, not sum.
    length = len(candidate)
    tapes = [[0]*length for _ in range(1+len(words))]
    for t in range(length):
        for tape, w in zip(tapes, (candidate, *words)):
            if w[t]:
                tape[tape.index(0)] = 1
        if any(a != max(rest) for a,*rest in zip(*tapes)):
            return False
    return True


def verify_records(stats):
    for size in range(6):
        values = list(product((0, 1), repeat=size))
        for pair in combinations_with_replacement(values, 2):
            ref = max_record(pair)
            assert set(ref) <= {0,1}
            for guess in values:
                assert unary_check(pair,guess) == (guess == ref)
                stats["candidate_words"] += 1
            by_or = tuple(max(q) for q in zip(*pair))
            if by_or != ref:
                stats["incorrect_bitwise_or"] += 1
    for size in range(5):
        values = list(product((0, 1), repeat=size))
        for x, y, z in product(values, repeat=3):
            assert max_record((max_record((x,y)),z)) == max_record((x,y,z))
            stats["associative_merge"] += 1
    assert max_record(((1,0),(0,1))) == (1,0)


def envelope(w, L, T, gamma, output, stats):
    # gamma is a lower bound for every increment, values are exact.
    start = L+3
    d = cumulative([(i % T < L) for i in range(len(w)-1)])
    def lower(x):
        return x.numerator // x.denominator
    D = lower((1+L)/(gamma - F(L,T))) + 1
    assert len(w) >= output+D+1
    j = [lower(q)+start for q in w]
    s = [t-d[i] for i,t in enumerate(j)]
    assert s and min(s) >= 0
    h = s.copy()
    for i in range(len(h)-2,-1,-1):
        h[i] = min(h[i], h[i+1])
    a = []
    for m in range(output+1):
        finite = min(s[m:m+D+1])
        assert finite == h[m]
        a.append(min(m-d[m],finite))
        if m:
            assert a[m]-a[m-1] in (0,1)
            assert d[m]==d[m-1] or a[m]==a[m-1]
            if s[m] < s[m-1]:
                stats["raw_descent"] += 1
        else:
            assert a[m] == 0
        assert abs(a[m] + d[m] - w[m]) <= start + 2
        for t in {a[m], a[m]+1, a[m]-1}:
            positive = t <= m-d[m] and all(w[u] >= t+d[u]-start for u in range(m,m+D+1))
            assert positive == (a[m] >= t)
            stats["thresholds"] += 1
    return a


def check_envelopes(stats):
    rng = Random(419)
    for L,T,gamma in ((1,7,F(1,4)), (5,19,F(1,3)), (2,37,F(1,16)),
                      (8,63,F(2,15)), (4,641,F(1,127))):
        D = int((1+L)/(gamma-F(L,T))) + 1
        size = 75 + 2*D
        for j in range(8):
            inc = [gamma if (i//7+j)%3 == 0 else
                   (1 if j == 0 else rng.choice([gamma,F(1),F(1,2)]))
                   for i in range(size)]
            upper = cumulative(inc)
            lower = cumulative([q if rng.randint(0,1) else gamma for q in inc])
            high = envelope(upper,L,T,gamma,75,stats)
            low = envelope(lower,L,T,gamma,75,stats)
            assert all(a <= b for a,b in zip(low, high))
            stats["monotone_envelopes"] += 1
    assert stats["raw_descent"] > 0


def check_rows(stats):
    for r in (512, 521):
        for k in range(1,26):
            span = r**(k-1)
            U = (span-1)//(r-1)
            offsets = [0]+[r**p for p in range(k-1)]
            for c in range(10):
                rows = {}
                for i, j in product(range(k),repeat=2):
                    y = (110+8*c)*span + 6*U + offsets[i]+2*offsets[j]
                    assert y not in rows
                    rows[y] = (i,j)
                    z = y%span
                    u=v=0
                    for t in range(1,k):
                        z, b = divmod(z,r)
                        assert b in (6,7,8,9)
                        if (b-6)&1:
                            assert u==0
                            u=t
                        if (b-6)&2:
                            assert v==0
                            v=t
                    assert (u,v)==(i,j)
                    assert 2*U < y < (r-1)*span+(r-2)*U
                    if j==0:
                        assert y==(110+8*c)*span+6*U+offsets[i]
                        stats["unchanged_report_rows"] += 1
                    stats["clock_rows"] += 1
                assert len(rows)==k*k and rows[max(rows)]==(k-1,k-1)
                assert rows[min(rows)]==(0,0)
            n = 2*r**k
            l = r**k//2-2*r**(k-1)-1
            assert 5*l >= n
            stats["gap_constants"] += 1

def tree_maxima(r, a, free):
    # At each height h, enumerate every possible root decision (small
    # versus large) and the amount of charged budget passed to the
    # children. Different children may choose different subtrees.
    # For a fixed ceiling on each child's cost, taking a maximum in
    # each coordinate of the node counts gives the sharp upper envelope.
    m = len(free)
    prev = [[1] for _ in range(m+1)]
    for h in range(1,m+1):
        cur=[]
        for cap in range(m+1):
            cap = min(cap, a[h])
            alternatives = []
            for large in (0,1):
                cost = int(large and not free[h-1])
                if cost <= cap:
                    choices = r*r if large else 6
                    alternatives.append([choices*n for n in prev[cap-cost]]+[1])
            cur.append([max(z) for z in zip(*alternatives)])
        prev=cur
    return prev[-1]


def check_tree(stats):
    r = 512
    for m in range(1,9):
        for word in product((0,1,2), repeat=m):
            free = [int(x==2) for x in word]
            a = cumulative([int(x==1) for x in word])
            d = cumulative(free)
            assert all(x+y <= j for j,(x,y) in enumerate(zip(a,d)))
            Fm = [6**(j-x-y)*r**(2*(x+y)) for j,(x,y) in enumerate(zip(a,d))]
            counts = tree_maxima(r,a,free)
            assert counts[0]==Fm[-1]
            for k,n in enumerate(counts):
                assert n*6**k <= Fm[-1]
                if n*Fm[k] > Fm[-1]:
                    stats["false_layer_bound"] += 1
            stats["tree_profiles"] += 1
    assert stats["false_layer_bound"]


def main():
    stats = Counter()
    verify_records(stats)
    check_tree(stats)
    check_rows(stats)
    check_envelopes(stats)
    print(dict(sorted(stats.items())))


if __name__=="__main__":
    main()
