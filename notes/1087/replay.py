"""Cross-check a five-position certificate directly from the Lean matrices.

For each choice of a principal submatrix, compute its determinant by
division-free cofactor expansion. Positive semidefiniteness follows
from nonnegative principal minors of the symmetric matrix. The local
score is summed over 15 pair partitions and 60 ordered root triples.

Run with Python 3.10+ and no optimization flags. Optional arguments are
the paths of Certificate.lean and certificate.json, respectively.
"""
from pathlib import Path
import re
import sys
import json
from itertools import combinations, product, permutations
from fractions import Fraction
from collections import Counter

root = Path(__file__).resolve().parent
lean = Path(sys.argv[1]) if len(sys.argv)>1 else root.parents[1] / 'ErdosNotes/P1087/Certificate.lean'
cert = Path(sys.argv[2]) if len(sys.argv)>2 else root / 'certificate.json'
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
data = json.loads(cert.read_text())
source = lean.read_text(encoding="utf-8")
assert data["denominator"] == 16_000_000

def extract(name,n):
    if f'private def base{name} ' in source:
        assert f'def {name} (i j : ℕ) : ℤ := base{name} (index {n} i) (index {n} j)' in source
        key = f'private def base{name} (i j : Fin {n + 1})'
    else:
        key = f'def {name} (i j'
    part = source.split(key,1)[1].split('def ',1)[0]
    assert '| _, _ => 0' in part
    entries = re.findall(r'\| (\d+), (\d+) => (-?\d+)',part)
    assert len(entries)==n*n
    m=[[None]*n for _ in range(n)]
    for i,j,c in entries:
        assert m[int(i)][int(j)] is None
        m[int(i)][int(j)]=int(c)
    assert all(type(x) is int for row in m for x in row)
    assert m==data["pairs" if name=="P" else name[1:]]
    return m

def all_minors(mat,label):
    # Dynamic cofactor expansion over row masks. Entirely integer, without division.
    n=len(mat)
    assert list(map(list,zip(*mat)))==mat
    stats=Counter()
    for k in range(1,n+1):
        for s in combinations(range(n),k):
            dp=[1]
            for mask in range(1,1<<k):
                row=s[mask.bit_count()-1]
                det=0
                t=mask
                sign=(-1)**(mask.bit_count()+1)
                while t:
                    j=(t&-t).bit_length()-1
                    det+=sign*mat[row][s[j]]*dp[mask^(1<<j)]
                    sign*=-1
                    t^=1<<j
                dp.append(det)
            assert dp[-1]>=0, (label, s, dp[-1])
            if dp[-1]: stats[k]+=1
    print(label, 'rank',max(stats),'nonnegative minors',(1<<n)-1,'positive',sum(stats.values()))

P=extract("P",6)
T={k:extract("T"+str(k),8) for k in [0,3,4,7]}
z=[-3,-3,-1,-1,1,1]
u=[0,1,0,0,0,0]
R=[[P[i][j]-10*(z[i]*z[j]+u[i]*u[j]) for j in range(6)] for i in range(6)]
all_minors(P,"P")
all_minors(R,"P adjusted for stability")
for k,mat in T.items(): all_minors(mat, "T"+str(k))
V=tuple(range(5))
edges=tuple(combinations(V,2))
slacks=Counter()
tight_graphs=0
consistent=Counter()
for word in product((False,True),repeat=10):
    if all(word): continue
    E=[[0]*5 for _ in V]
    for (a,b),bit in zip(edges,word):
        if bit: E[a][b]=E[b][a]=1
    # Compress 120 orderings using symmetries of scores.
    # Each deleted position accounts for 24 orderings of the remaining four.
    sparse = sum(sum(word)-sum(row)<=1 for row in E)
    # Fix the root and its pairing of the other vertices. Every pairing
    # gives 2*2*2 identical scores by symmetry.
    first=0
    for a in V:
        b,*rest=[i for i in V if i!=a]
        for c in rest:
            d,e=[i for i in rest if i!=c]
            first+=P[2*(E[a][b]+E[a][c])+E[b][c]][2*(E[a][d]+E[a][e])+E[d][e]]
    # Each ordered triple of roots gives two identical scores.
    second=0
    for roots in permutations(V,3):
        a,b,c=roots
        pat=E[a][b]+2*E[a][c]+4*E[b][c]
        if pat in T:
            left,right=[sum(E[r][v]<<i for i,r in enumerate(roots)) for v in V if v not in roots]
            second+=T[pat][left][right]
    s = Fraction(sparse,5)-Fraction(1,64)-Fraction(4*first+second,60*data["denominator"])
    assert s>=0
    slacks[s]+=1
    complete_partite=all(E[y][z]==0 or E[x][y] or E[x][z] for x,y,z in permutations(V,3))
    consistent[complete_partite,s==0]+=1
print('noncomplete graphs',sum(slacks.values()),'tight',slacks[0],'smallest positive average slack',min(s for s in slacks if s))
print('complete multipartite & tight',consistent)
assert consistent[True,True]==51 and consistent[False,True]==260 and not consistent[True,False]
