"""Test finite ingredients of Theorems J--L, independently of any infinite tiling."""

from collections import Counter
from itertools import product
from random import Random


def check_meet_join(count):
    # A fixed positive query over three inputs for each of six questions.
    qs = [(0, 1, 2), (2, 1, 3), (1, 0, 4), (4, 2, 5), (0, 5, 1), (5, 4, 3)]

    def questions(w):
        return [int(w[a] and w[b] or w[c]) for a,b,c in qs]

    def answers(w):
        # Mock a noisy rational approximation and take its monotone envelope.
        t = sum(questions(w))
        approximate = [0, 0, 1, 3, 2, 4, 5]
        v = max(approximate[:t+1])
        return [int(v*period >= 5*z)
                for period in range(1, 8) for z in range(1, period+1)]

    for w in product(range(2), repeat=6):
        prior = answers(w)
        assert prior == [int(sum(questions(w)) >= min(
            u for u,v in enumerate([0,0,1,3,2,4,5]) if v*period >= 5*z))
            for period in range(1,8) for z in range(1,period+1)]
        for z in product(*(range(a+1) for a in w)):
            new = answers(z)
            assert all(x <= y for x,y in zip(new, prior))
            count["monotone_pairs"] += 1
            count["comparisons"] += len(new)


def check_slots(count):
    for L, T in ((1,2), (4,7), (5,6), (173,1021)):
        data = T - L

        def slot(i):
            q, u = divmod(i-1, data)
            return q*T + L + u + 1

        def read(i):
            q, u = divmod(i-1, T)
            if u < L:
                return "allowed", 0
            j = q*data + u-L + 1
            if j >= 2 and not (j & (j-1)):
                log = j.bit_length()-1
                if log % 2 == 1:
                    return "code", (log-1)//2
                return "absent", (log-2)//2
            return "regular", j

        for i in range(500):
            assert read(slot(2**(2*i+1))) == ("code", i)
            assert read(slot(2**(2*i+2))) == ("absent", i)
            count["codes"] += 1
        for q in range(250):
            assert all(read(q*T + u + 1)[0] == "allowed" for u in range(L))
            count["runs"] += 1
        for j in range(1,2000):
            if j==1 or j & (j-1):
                assert read(slot(j)) == ("regular", j)
                count["regular"] += 1


def check_tag_identification(count):
    rand = Random(494)
    for r in (5, 8, 512, 1031):
        def tag(x):
            if x == 0:
                # Also exercise the potential singular column.
                return rand.randrange(1,r)
            while not x % r:
                x //= r
            return x % r

        def observed(x, k):
            for i in range(k):
                d = r**i
                pair = tag(x-d), tag(x+d)
                phase = 0 if pair == (r-1, 1) else tag(x)
                if phase != int(i+1 == k):
                    return False
            return True

        for k in range(1, 13):
            step = r**(k-1)
            z = [j*step for j in range(-2*r, 2*r+1)]
            z.extend(rand.randint(-r**(k+1), r**(k+1)) for _ in range(500))
            for x in z:
                assert observed(x,k) == (x % (step*r) == step)
                count["decoded"] += 1
                if x == 0:
                    count["singular"] += 1
            assert 2*step+1 <= r**k
            # The phase digit 100 belongs to the full-branching construction only.
            if r < 512:
                continue
            for i in range(k+2):
                loc = 100*(r**i-1)//(r-1)
                assert loc % (r**i) == loc
                assert loc < 100*(r**(i+1)-1)//(r-1)
                count["distinct_leaves"] += 1


def main():
    stats = Counter()
    check_meet_join(stats)
    check_slots(stats)
    check_tag_identification(stats)
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
