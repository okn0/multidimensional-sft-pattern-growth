"""Finite tests for the octal construction. No simulation of an oracle.
The infinite noncomputability assertion is proved in the accompanying text.
"""
from collections import Counter
from itertools import product
from random import Random

R = 8


def valuation(x, r=R):
    assert x
    k = 0
    while x % r == 0:
        k += 1
        x //= r
    return k


def atlas(c):
    # Work on actual coordinates of both signs. The finite grid formulas
    # below agree with every regular extension of a sufficiently long prefix.
    coords = [i for i in range(-270, 275) if i != 0]
    rank = {i: valuation(i) for i in coords}
    def digit(x, k):
        return (x // R**k) % R
    def block(x,y,h):
        return h, x//R**h, y//R**h
    for i,j in product(coords,repeat=2):
        k,l=rank[i],rank[j]
        x,y=digit(i,k),digit(j,l)
        if y==1:
            h=block(i,j,l+1)
            wrap = digit(i-1,l)==7 and digit(i,l)==0
            assert wrap == (block(i-1,j,l+1)!=h)
            c["row holds"]+=1
        if x==1:
            v,p=block(i,j,k+1),block(i,j,k+2)
            assert (block(i,j-1,k+1)!=v)==(digit(j-1,k)==7 and digit(j,k)==0)
            coarse = j - j%R
            assert digit(coarse//R,k) == digit(j,k+1)
            assert (block(i,j-1,k+2)!=p)==(digit(j-1,k+1)==7 and digit(j,k+1)==0)
            c["column holds"]+=1
            if y==1 and k==l:
                assert v==h
                assert (v[1]//R,v[2]//R)==p[1:]
                assert (v[1]%R,v[2]%R)==(digit(i,l+1),digit(j,k+1))
                c["child addresses"]+=1
            if y==1 and l==k+1:
                assert h==p
                c["parent relays"]+=1
    for k in range(1,15):
        for b in range(-3,4):
            base=b*R**k
            for i in range(k-1):
                assert R**i < R**(k-1)
                assert valuation(base+R**i)==i
                c["input addresses"]+=1


def expansion(c):
    # Count active sites by explicit low-to-high test, versus top-down recursion.
    def allowed(x,y,z):
        return 1 <= y <= 4 and (z or 1 <= x <= 4)
    for h in range(1,4):
        for bits in product((0,1),repeat=h):
            def descend(x,y,k):
                if k==0:
                    return {(x,y)}
                return set().union(*(descend(x+a*R**(k-1),y+b*R**(k-1),k-1)
                    for a,b in product(range(R),repeat=2) if allowed(a,b,bits[k-1])))
            active=descend(0,0,h)
            n=R**h
            assert len(active)==2**(4*h+sum(bits))
            for x,y in product(range(n),repeat=2):
                a,b=x,y
                for i,z in enumerate(bits):
                    if not allowed(a%R,b%R,z):
                        assert (x,y) not in active
                        break
                    a//=R
                    b//=R
                else:
                    assert (x,y) in active
                c["leaf statuses"]+=1
            c["trees"]+=1


def delayed(c):
    # A check may be indefinitely later than the first level containing a position.
    for i in range(13):
        for t in (0,1,27,8**6,8**18):
            query_time=8**i+t
            k=1
            while not (8**(k-1)>query_time):
                k+=1
            assert k>=i+2 and 8**(k-2)<=query_time<8**(k-1)
            c["delayed reads"]+=1
    # Finite sample of stage enumerations; a late event must cut back old prefixes.
    events={0:[2,8,128],1:[1,5,9999],2:[40,80],3:[2,65535]}
    def simulation(n,s):
        e=valuation(n,4)
        return n//4**e%4==1 and not any(n<q<=s for q in events.get(e,[]))
    for n in range(1,20001):
        values=[simulation(n,s) for s in (0,5,90,200,10000,70000)]
        assert values==sorted(values,reverse=True)
        c["lost after delay"]+=values[0] and not values[-1]
        c["staged memberships"]+=1
    assert c["lost after delay"]>0


def boundary(c):
    # Deterministic three-neighbour spacetime with disjoint rectangles of
    # several sizes. Every cropped window decodes from its bottom and sides.
    rng=Random(112031)
    N=90
    role=[[None]*N for _ in range(N)]
    for x,y,z in ((2,3,27),(34,4,51),(1,45,17),(5,65,23),(42,62,11)):
        for i,j in product(range(x,x+z),range(y,y+z)):
            role[j][i]=(i==x,i==x+z-1,j==y)
    data=[rng.randrange(2) for _ in range(N)]
    def step(board,x,y):
        if role[y][x] is None:
            return 0
        left,right,init=role[y][x]
        if init:
            return int(left)+2*data[x]
        a,b,d=(0 if left else board[y-1][x-1]),board[y-1][x],(0 if right else board[y-1][x+1])
        return (a*3+b+d*2+data[x])%7
    world=[[0]*N for _ in range(N)]
    for y,x in product(range(N),repeat=2):
        world[y][x]=step(world,x,y)
    for m in range(3,51):
        for _ in range(14):
            x0,y0=rng.randrange(N-m),rng.randrange(N-m)
            out={}
            for y in range(y0,y0+m):
                out[y]={}
                for x in range(x0,x0+m):
                    frame = y==y0 or x in (x0,x0+m-1)
                    out[y][x]=world[y][x] if frame else step(out,x,y)
                    assert out[y][x]==world[y][x]
                    c["decoded interior"]+=not frame
            c["cropped windows"]+=1


if __name__=="__main__":
    counts=Counter()
    atlas(counts)
    expansion(counts)
    delayed(counts)
    boundary(counts)
    print(dict(counts))
