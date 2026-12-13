"""Independent exact rational replay, not the proof of the universal result."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from random import Random

def need(ok,*context):
    if not ok: raise AssertionError(context)

def norm2(z): return z[0]**2+z[1]**2
def cmul(z,w):
    a,b=z; c,d=w
    return a*c-b*d,a*d+b*c
def cube(z): return cmul(cmul(z,z),z)
def radial(z):
    q=norm2(z)
    return (q*z[0],q*z[1])

h,k,e,r,s=F(6366,10000),F(2122,10000),F(2,15),F(78892,100000),F(40325,100000)
need(h*F(31416,10000)<2 and 3*k*F(31416,10000)<2,"grid margins")
for H,v in ((h,r),(k,s)):
    need(0<=e<H and 32*v**3<27*H*(1-(e/H)**2)**2,"radial margin",H,v)
need(4*r**3-3*r+s>0,"strict cubic gap")
# Unit-circle and tangent equality controls; r >= 1/2 is essential for
# pointwise tangent positivity on the whole interval [-1,1].
z=(F(4,5),F(3,5)); R=F(4,5)
need(norm2(z)==1 and cube(z)[0]==4*R**3-3*R,"Chebyshev identity")
need(cube(z)[0]==(12*R**2-3)*z[0]-8*R**3,"tangent equality")
R=F(1,4); c=F(-1)
need(4*c**3-3*c<(12*R**2-3)*c-8*R**3,"discarding tangent hypothesis fails")
# Exact disk inequality is sharp for a real root at the optimizing q
# when the other quantities are chosen consistently; test general
# complex roots via squared distance, without sqrt.
rng=Random(15615)
disks=0
for _ in range(4000):
    x,y=F(rng.randrange(-20,21),20),F(rng.randrange(-20,21),20)
    H=F(rng.randrange(1,41),40)
    d=F(rng.randrange(0,40),40)
    z=(x,y)
    p,q=radial(z)
    if d<H and (p-H)**2+q*q<=d*d:
        need(x>=0 and 27*(H*H-d*d)**2<=32*H**3*x**3,"radial disk",z,H,d)
        disks+=1
need(disks>0,"nonvacuous disk tests")
for j in range(-12,13):
    t=F(j,12)
    u=((1-t*t)/(1+t*t),2*t/(1+t*t))
    need(norm2(u)==1,"circle")
    c=u[0]
    need(cube(u)[0]==4*c**3-3*c,"third")
    for R in (F(1,2),r,F(4,5),F(1)):
        need(cube(u)[0]>=(12*R**2-3)*c-8*R**3,"tangent",u,R)
def sidon(A):
    vals=[a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(vals)==len(set(vals))
def maximal(A,N):
    return sidon(A) and all(not sidon((*A,x)) for x in range(1,N+1) if x not in A)
def law(A):
    m=len(A)
    c=Counter(a+b-d for a,b,d in product(A,repeat=3))
    return {x:F(n,m**3) for x,n in c.items()}
def uniform(N): return {x:F(1,N) for x in range(1,N+1)}
def tv(p,q):
    return sum((abs(p.get(x,0)-q.get(x,0)) for x in p.keys()|q.keys()),F(0))/2
# N=1, dependent copies and heterogeneous marginals are actual obstructions.
need(tv(law((1,)),uniform(1))==0,"strict N=1 boundary")
U=uniform(5)
need(tv({x:F(1,5) for x in range(1,6)},U)==0,"dependent/heterogeneous counterlaw")
laws=mx=0
for N in range(2,12):
    U=uniform(N)
    for m in range(1,N+1):
        for A in combinations(range(1,N+1),m):
            need(tv(law(A),U)>F(1,15),"actual law",N,A)
            laws+=1
            if maximal(A,N):
                need(15*(N-2*m*m)<7*max(2*N,m**3),"maximal",N,A)
                mx+=1
outside=0
for N in range(2,20):
    U=uniform(N)
    for _ in range(35):
        A=tuple(sorted(rng.sample(range(-N,2*N+1),rng.randrange(1,min(9,3*N+1)))))
        need(tv(law(A),U)>F(1,15),"outside source support",N,A)
        outside+=1
# Exact finite arithmetic of the effective cut, including both sides of
# the max boundary. These tests supplement, not replace, Lean.
arithmetic=0
for m in range(1,121):
    for N in {2,max(2,m**3//2-1),max(2,m**3//2),max(2,m**3//2+1),
              107999,108000,108001,max(2,(7*m**3+30*m*m)//15)}:
        if 15*(N-2*m*m)<7*max(2*N,m**3):
            if N>=108000:
                need(2*N<m**3 and 15*N<7*m**3+30*m*m,"cubic branch",m,N)
            for L in (1,5,20,60,100):
                if N>=max(108000,L**3+2*L**2):
                    need(15*L*N<(7*L+30)*m**3,"effective coefficient",m,N,L)
            arithmetic+=1
print(f"PASS {disks} exact disk controls, 100 tangent checks, {laws} signed laws, {mx} maximal sets, {outside} outside-grid-support laws, {arithmetic} arithmetic branches")
