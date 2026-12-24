"""Exact integer/rational tests for the order comparison. No logs evaluated."""
from fractions import Fraction
from itertools import product


def L(n):
    k = n.bit_length()-1
    return k + Fraction(n,2**k)


def dyadic(n):
    # L(n) equals this index plus the mantissa, hence is exact here.
    return n.bit_length()-1


def check_small():
    # Rescale a triangular pulse to [1,3] in log2(L) so both slopes
    # are encountered on a small integer grid. Work with the D-th power.
    count = 0
    for d in (2,3,5):
        D = 12
        for S in (0,4,12,12*d-4,12*d):
            for enabled in (True,False):
                prev = prev_u = None
                for n in range(1,2049):
                    ell = L(n)
                    factor = max(1,min(ell/2,8/ell)) if enabled else 1
                    if S == 0:
                        val = ell**D * factor
                        assert val >= (dyadic(n)+1)**D
                    elif S == d*D:
                        val = Fraction(n**S) / ell**D * factor
                    else:
                        val = n**S * factor
                    upper = Fraction(val, n**(d*D))
                    if n>1:
                        assert prev <= val
                        assert upper <= prev_u
                    prev,prev_u = val,upper
                    count += 1
    assert Fraction(63**2,6) > Fraction(64**2,7)
    assert 63**2/L(63) < 64**2/L(64)
    return count


def check_scales():
    # Simulate on the log2(L) axis without materializing double exponentials.
    count = 0
    for D in (2,4,19):
        end = 0
        for j in range(60):
            a = 2*j+4
            w = D*a
            # Example slow envelope, log2 H on this axis is floor(sqrt(x)).
            b = max(end+1,4*a*a)
            assert b > end and 4*a*a <= b
            end = b+2*w
            for x in (b-1,b,b+1,b+w-1,b+w,b+w+1,end-1,end,end+1):
                tri = lambda t:max(0,min(t-b,end-t))
                assert abs(tri(x+1)-tri(x)) <= 1
                assert tri(x) <= min(x,a*D)
                if x == b+w:
                    assert tri(x)==a*D
                count += 1
    return count


def check_readout():
    count = 0
    used = set()
    for i,k in product(range(16),range(20)):
        j = 2**i * (2*k+1)-1
        assert j not in used
        used.add(j)
        assert 2*k <= j
        for delta,rounding,bit in product(range(-k,k+1),(0,1),(0,1)):
            # Subtract the floor log of the baseline from both sides.
            value = (2*j+4)*bit + delta
            probe = j+1+rounding
            assert (value >= probe) == bool(bit)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Requires Python assertions.")
    print("integer scale comparisons",check_small())
    print("dyadic index endpoints",check_scales())
    print("bounded error decisions",check_readout())
    print("PASS")
