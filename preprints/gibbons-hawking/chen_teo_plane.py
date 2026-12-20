"""Exact rational certificate of the transverse Jacobi first-jet test."""
from itertools import combinations, product
from math import comb,lcm
from functools import lru_cache
from pathlib import Path
import argparse
import sympy as S
from chen_teo_jet import curvature, Q

RESCALE = [Q(135,512), Q(549,2048), Q(55,128), Q(267,128)]

SEED = [(3,2,1,4), (1,-2,3,-1), (1,-1,-2,1), (-3,4,3,3)]
SCALE = [Q(1,76), Q(1,15), Q(7,5), Q(1,1)]
I = range(4)
t,x,y = S.symbols('t x y')
variables = (t,x,y)


def dot(G,u,v):
    return sum(u[i]*G[i][j]*v[j] for i,j in product(I,repeat=2))


def prepare():
    g,r,dr=curvature()
    # Positive rational scalings approximate unit lengths, without introducing radicals.
    raw=[(SCALE[0],0,0,0),(0,SCALE[1],0,0),(0,0,SCALE[2],0),
         (0,0,-g[2][3]/g[2][2]*SCALE[3],SCALE[3])]
    B=[]
    for row, multiplier in zip(SEED, RESCALE):
        z=[sum(a*e[i] for a,e in zip(row,raw)) for i in I]
        for v in B:
            projection=dot(g,z,v)/dot(g,v,v)
            z=[a-projection*b for a,b in zip(z,v)]
        # Scalar rescaling leaves the orthogonal plane unchanged.
        B.append([multiplier*a for a in z])
    weights=[dot(g,v,v) for v in B]
    assert all(v>0 for v in weights)
    assert all(dot(g,B[i],B[j])==0 for i,j in combinations(I,2))
    ri=[(idx,q) for idx,q in r.items() if q]
    di=[(idx,q) for idx,q in dr.items() if q]
    from math import prod
    def transform(entries,n):
        return {slots:sum(q*prod(B[a][i] for a,i in zip(slots,idx)) for idx,q in entries)
                for slots in product(I,repeat=n)}
    rb=transform(ri,4)
    db=transform(di,5)
    # Cyclic interior test in generator plane span(B[2],B[3]).
    def J(v):
        return [sum(v[i]*rb[i,2,k,2] for i in I)/weights[k] for k in I]
    j=J([0,0,0,1]); jj=J(j)
    cyclic=j[0]*jj[1]-j[1]*jj[0]
    assert cyclic != 0
    print('Cyclic determinant sign:', 1 if cyclic>0 else -1, flush=True)
    return weights, rb, db


def chart_polynomials(w,R,D,side,axis):
    # On side i set the i-th normal coefficient to 1; t is in [-1,1].
    # In its orthogonal complement choose the largest tangent coefficient to be 1.
    i,j=side,1-side
    N = [S.S(0)]*4
    N[i],N[j] = S.S(1),t
    q = [S.S(0)]*4
    q[i],q[j] = t,-w[i]/w[j]
    E = [q,[0,0,1,0],[0,0,0,1]]
    u = iter((x,y))
    coeff=[S.S(1) if k==axis else next(u) for k in range(3)]
    V=[sum(c*e[l] for c,e in zip(coeff,E)) for l in I]
    col=[sum(w[k]*V[k]*e[k] for k in I) for e in E]
    def pairing(e,with_derivative):
        if with_derivative:
            return sum(D[d,i,j,k,l]*V[d]*N[i]*V[j]*e[k]*V[l]
                       for d,i,j,k,l in product(I,repeat=5) if D[d,i,j,k,l]
                       and N[i] and e[k])
        return sum(R[i,j,k,l]*N[i]*V[j]*e[k]*V[l]
                   for i,j,k,l in product(I,repeat=4) if R[i,j,k,l] and N[i] and e[k])
    polynomials=[]
    # Testing minors involving the unit coefficient is sufficient, since its metric pairing is positive.
    for deriv in [False,True]:
        p=[pairing(e,deriv) for e in E]
        polynomials += [S.Poly(p[j]*col[axis]-p[axis]*col[j],*variables,domain=S.QQ)
                        for j in range(3) if j!=axis]
    return polynomials


def coefficients_on_cube(poly):
    """Bernstein coefficients on [-1,1]^3, cleared by a positive denominator."""
    if poly.is_zero:
        return (0,0,0),(0,)
    degrees=tuple(int(poly.degree(v)) for v in variables)
    # Transform a monomial from [-1,1] to [0,1], then convert powers into Bernstein form.
    @lru_cache(None)
    def weight(n,k,a):
        return sum(Q(comb(a,j)*2**j*(-1)**(a-j)*comb(k,j),comb(n,j))
                   for j in range(min(k,a)+1))
    terms=[(powers,Q(c)) for powers,c in poly.terms()]
    result=[]
    for index in product(*(range(d+1) for d in degrees)):
        value=Q(0)
        for powers,c in terms:
            for k,n,a in zip(index,degrees,powers):
                c *= weight(n,k,a)
            value+=c
        result.append(value)
    den=lcm(*(value.denominator for value in result))
    return degrees,tuple(value.numerator*(den//value.denominator) for value in result)


@lru_cache(None)
def lines(degrees,axis):
    sizes=tuple(d+1 for d in degrees)
    stride=(sizes[1]*sizes[2],sizes[2],1)
    total=sizes[0]*sizes[1]*sizes[2]
    return [[i+j*stride[axis] for j in range(sizes[axis])]
            for i in range(total) if (i//stride[axis])%sizes[axis]==0]


def split(degrees,values,axis):
    """Midpoint de Casteljau, scaled by 2**degree to stay in integers."""
    n=degrees[axis]
    left,right=[0]*len(values),[0]*len(values)
    for indices in lines(degrees,axis):
        row=[values[i] for i in indices]
        left[indices[0]]=row[0]<<n
        right[indices[n]]=row[-1]<<n
        for step in range(1,n+1):
            row=[a+b for a,b in zip(row,row[1:])]
            left[indices[step]]=row[0]<<(n-step)
            right[indices[n-step]]=row[-1]<<(n-step)
    return left,right


def exclude(bernstein):
    stack=[(0,[values for _,values in bernstein])]
    max_depth=leaves=0
    while stack:
        depth,coefficients=stack.pop()
        if any(min(v)>0 or max(v)<0 for v in coefficients):
            max_depth=max(depth,max_depth)
            leaves+=1
            continue
        if depth==48:
            raise RuntimeError('A cube remains undecided at depth 48')
        i=depth%3
        left,right=zip(*(split(d,v,i) for (d,_),v in zip(bernstein,coefficients)))
        stack.extend(((depth+1,left),(depth+1,right)))
    return leaves,max_depth


def write_lean(path, charts):
    lines = ["import ChenTeoBernstein", "", "namespace ChenTeo", "",
             "set_option maxRecDepth 4096", "set_option maxHeartbeats 0", ""]
    for index, chart in enumerate(charts):
        for slot, (degrees, values) in enumerate(chart):
            lines += [f"private def chart{index}p{slot} : Bernstein := ⟨{degrees}, #[",
                      ",\n".join(", ".join(map(str, values[i:i+3]))
                                    for i in range(0,len(values),3)) + "]⟩", ""]
        polylist = ", ".join(f"chart{index}p{slot}" for slot in range(len(chart)))
        lines += [f"theorem chart{index}_verified : verify 26 0 #[{polylist}] = true := by",
                  "  native_decide", ""]
    lines += """/-- The saved charts, indexed by normal side, tangent pivot, and minor. -/
def chartData (side : Fin 2) (pivot : Fin 3) (minor : Fin 4) : Bernstein :=
  let charts : Fin 6 → Fin 4 → Bernstein :=
    ![![chart0p0, chart0p1, chart0p2, chart0p3],
      ![chart1p0, chart1p1, chart1p2, chart1p3],
      ![chart2p0, chart2p1, chart2p2, chart2p3],
      ![chart3p0, chart3p1, chart3p2, chart3p3],
      ![chart4p0, chart4p1, chart4p2, chart4p3],
      ![chart5p0, chart5p1, chart5p2, chart5p3]]
  charts ⟨side.val * 3 + pivot.val, by omega⟩ minor

theorem chartData_verified (side : Fin 2) (pivot : Fin 3) :
    verify 26 0 (Array.ofFn (chartData side pivot)) = true := by
  fin_cases side <;> fin_cases pivot
  · exact chart0_verified
  · exact chart1_verified
  · exact chart2_verified
  · exact chart3_verified
  · exact chart4_verified
  · exact chart5_verified""".splitlines()
    lines += ["", "end ChenTeo", ""]
    path.write_text("\n".join(lines))


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-output', type=Path)
    args = parser.parse_args()
    w,R,D=prepare()
    charts = []
    for side,axis in product(range(2),range(3)):
        p=chart_polynomials(w,R,D,side,axis)
        coeff=[coefficients_on_cube(poly) for poly in p]
        charts.append(coeff)
        leaves,depth=exclude(coeff)
        print(f'normal {side}, tangent {axis}: {leaves} leaves, max depth {depth}',flush=True)
    if args.lean_output:
        write_lean(args.lean_output, charts)


if __name__=='__main__':
    run()
