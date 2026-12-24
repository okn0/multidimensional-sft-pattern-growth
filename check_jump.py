"""Finite diagnostics for the density theorem. No infinite claim is inferred."""
from fractions import Fraction
from itertools import product


def recurrence():
    # Every assignment of the two threshold predicates through 8 pairs.
    # The closed form uses the most recent false floor to truncate peaks.
    tests = 0
    for n in range(9):
        for seq in product((0, 1, 2, 3), repeat=n):
            held = False
            live = []
            for mask in seq:
                high, floor = bool(mask&1), bool(mask&2)
                raised = held or high
                held = raised and floor
                live.append(high)
                assert any(live) == raised
                if not floor:
                    live.clear()
                assert any(live) == held
            tests += 1
    return tests


def false_peaks():
    # Every index is false. Its own first failure is u=4; j=0 also
    # refutes all higher rational candidates. Without m>=i arbitrarily
    # late single events survive by delaying the witness for u=0.
    def witness(j, u):
        return j+1 if u < 4 else None
    limit = 80
    events = [[] for _ in range(limit+1)]
    wrong = [[] for _ in events]
    past = [0]*(limit+1)
    for s in range(1,limit+1):
        for i in range(s+1):
            length = 0
            for u in range(s):
                if not all(witness(j,u) is not None and witness(j,u)<=s for j in range(i+1)):
                    break
                length += 1
            if length > past[i]:
                wrong[s].append(i)
                if length>=i:
                    events[s].append(i)
            past[i] = length
    assert not any(events[6:])
    assert all(wrong[6:])
    # A single successful computation with a negative answer has one
    # canonical certificate even if the same omission is known later.
    offered = [s for s in range(120) if s >= 17]
    first = [s for s in offered if s-1 not in offered]
    assert first == [17] and len(offered)>100
    return sum(map(len,events)),sum(map(len,wrong)),len(offered)


def density():
    # Rational targets, complete periods and every partial period.
    count = 0
    for j in range(1,41):
        for q in range(1,10):
            for p in range(q+1):
                taken = (j*p)//q
                for rem in range(j):
                    for cycles in (0,1,3,1000):
                        length = j*cycles+rem
                        have = cycles*taken+min(rem,taken)
                        assert abs(have*q-length*p)*j <= q*(length+j*j)
                        count += 1
    return count


def base_four():
    # Recover each bit for both extremal tails, with both signs of
    # approximation error 1/12 of the last weight.
    n = 12
    count = 0
    for bits in product((0,1), repeat=n):
        num = sum(bit*4**(n-i-1) for i,bit in enumerate(bits))
        for tail,err in product((0,4),(-1,1)):
            remain = 12*num+tail+err
            for i,bit in enumerate(bits):
                weight = 12*4**(n-i-1)
                got = int(3*remain > 2*weight)
                assert got == bit
                remain -= weight*got
                count += 1
    return count


def sparse_peaks():
    # At a fixed positive dimension the filler zeros would destroy
    # convergence if each stage forgot the preceding value.
    def grade(t):
        return Fraction(2,3)-Fraction(1,3*t)
    carry = Fraction(0)
    peaks = []
    forget = []
    for j in range(1,3000):
        high = grade(j) if j & (j-1)==0 else Fraction(0)
        cap = Fraction(2,3) + Fraction(1,3*j) if j%5==0 else Fraction(1)
        up = max(carry, high)
        carry = min(up, cap)
        peaks.extend((up,carry))
        forget.extend((high,min(high,cap)))
    assert min(peaks[-2000:]) > Fraction(66,100)
    assert min(forget[-2000:]) == 0
    return len(peaks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Requires assertions")
    print("alternating thresholds",recurrence())
    print("high events with cutoff, without, duplicated certificates",false_peaks())
    print("partial period inequalities",density())
    print("base-four decisions",base_four())
    print("sparse peak terms",sparse_peaks())
    print("PASS")
