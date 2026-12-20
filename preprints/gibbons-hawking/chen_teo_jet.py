"""Exact third metric jet and curvature at a regular Chen–Teo point."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod, sqrt
import json

ORDER = 3
POWERS = [(a, n-a) for n in range(ORDER+1) for a in range(n+1)]
INDEX = range(4)
POINT = (Q(-19, 20), Q(-5, 4), Q(0), Q(0))


class Jet:
    """Ordinary bivariate Taylor coefficients through total degree three."""
    def __init__(self, v=0):
        self.terms = v if isinstance(v, dict) else {(0, 0): Q(v)}

    def __getitem__(self, pair):
        return self.terms.get(pair, Q(0))

    def __add__(self, other):
        other = as_jet(other)
        return Jet({ij: self[ij]+other[ij] for ij in POWERS})

    __radd__ = __add__

    def __neg__(self):
        return Jet({ij: -value for ij, value in self.terms.items()})

    def __sub__(self, other):
        return self + -as_jet(other)

    def __rsub__(self, other):
        return as_jet(other) + -self

    def __mul__(self, other):
        other = as_jet(other)
        return Jet({(a,b): sum(self[i,j]*other[a-i,b-j]
                    for i in range(a+1) for j in range(b+1))
                    for a,b in POWERS})

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Jet(1)
        for _ in range(n):
            out *= self
        return out

    def reciprocal(self):
        constant = self[0,0]
        out = {(0,0): 1/constant}
        for a,b in POWERS[1:]:
            out[a,b] = -sum(self[i,j]*out[a-i,b-j] for i in range(a+1)
                            for j in range(b+1) if i or j)/constant
        return Jet(out)

    def __truediv__(self, other):
        return self * as_jet(other).reciprocal()

    def diff(self, i):
        if i == 0:
            return Jet({(a,b): (a+1)*self[a+1,b] for a,b in POWERS})
        if i == 1:
            return Jet({(a,b): (b+1)*self[a,b+1] for a,b in POWERS})
        return Jet()


def as_jet(v):
    return v if isinstance(v, Jet) else Jet(v)


def metric_jet():
    # Equations (3.1), (3.2), (4.4) of Aksteiner–Andersson, arXiv:2112.11863v2.
    xi, x2 = Q(3, 5), Q(-1)
    nu = -2*xi**2
    ratio = 1-2*xi+2*xi**2
    x1 = -xi*ratio*x2/(1-2*xi)
    x3 = ratio*x2/(4*xi**2*(1-xi))
    x4 = Q(0)
    assert x1 < POINT[1] < x2 < POINT[0] < x3 < x4
    a0, a1 = 0, -x1*x2*x3
    a3, a4 = -(x1+x2+x3), 1
    x = Jet({(0,0): POINT[0], (1,0): Q(1)})
    y = Jet({(0,0): POINT[1], (0,1): Q(1)})

    def quartic(z):
        return (z-x1)*(z-x2)*(z-x3)*z

    X, Y = quartic(x), quartic(y)
    F = X*y**2-x**2*Y
    H = (nu*x+y)*((nu*x-y)*(a1-a3*x*y)+2*(1-nu)*a4*x**2*y**2)
    G = X*(a0*nu**2+2*a3*nu*y**3-a4*y**4+2*a4*nu*y**4) + (
        a0-2*a0*nu-2*a1*nu*x-a4*nu**2*x**4)*Y
    assert X[0,0] > 0 > Y[0,0] and H[0,0] > 0 and F[0,0] > 0
    sep = x-y
    g = [[Jet() for _ in INDEX] for _ in INDEX]
    g[0][0] = H/(sep**3*X)
    g[1][1] = -H/(sep**3*Y)
    g[2][2] = F/(H*sep)
    g[2][3] = g[3][2] = G/(H*sep)
    g[3][3] = G**2/(F*H*sep)-H*X*Y/(sep**3*F)
    h = [[Jet() for _ in INDEX] for _ in INDEX]
    h[0][0], h[1][1] = g[0][0].reciprocal(), g[1][1].reciprocal()
    det = g[2][2]*g[3][3]-g[2][3]**2
    h[2][2],h[3][3],h[2][3] = g[3][3]/det,g[2][2]/det,-g[2][3]/det
    h[3][2] = h[2][3]
    assert all((sum(g[i][j]*h[j][k] for j in INDEX)-int(i==k))[a,b]==0
               for i,k in product(INDEX,repeat=2) for a,b in POWERS)
    return g, h


def curvature():
    g, h = metric_jet()
    gamma = {}
    for i,j,k in product(INDEX,repeat=3):
        gamma[i,j,k] = sum(h[i][s]*(g[s][k].diff(j)+g[s][j].diff(k)
                            -g[j][k].diff(s)) for s in INDEX) / 2
    # R[i,j,k,l] = g(R(e_i,e_j)e_l,e_k).
    raised = {}
    for s,i,j,l in product(INDEX,repeat=4):
        raised[s,i,j,l] = gamma[s,j,l].diff(i)-gamma[s,i,l].diff(j)+sum(
            gamma[s,i,m]*gamma[m,j,l]-gamma[s,j,m]*gamma[m,i,l] for m in INDEX)
    R = {(i,j,k,l): sum(g[k][s]*raised[s,i,j,l] for s in INDEX)
         for i,j,k,l in product(INDEX,repeat=4)}
    r = {idx: value[0,0] for idx, value in R.items()}
    nabla = {}
    for d,i,j,k,l in product(INDEX,repeat=5):
        # Differentiate the lowered tensor, then subtract the four connections.
        nabla[d,i,j,k,l] = R[i,j,k,l].diff(d)[0,0] - sum(
            gamma[m,d,i][0,0]*r[m,j,k,l] + gamma[m,d,j][0,0]*r[i,m,k,l]
            + gamma[m,d,k][0,0]*r[i,j,m,l] + gamma[m,d,l][0,0]*r[i,j,k,m]
            for m in INDEX)
    for k,l in product(INDEX,repeat=2):
        assert sum(h[i][j][0,0]*r[i,k,j,l] for i,j in product(INDEX,repeat=2)) == 0
        for d in INDEX:
            assert sum(h[i][j][0,0]*nabla[d,i,k,j,l] for i,j in product(INDEX,repeat=2)) == 0
    return [[v[0,0] for v in row] for row in g], r, nabla


def exact_chiral(g, r, nabla):
    # Rational orthogonal frame in positive coordinate orientation.
    columns = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,-g[2][3]/g[2][2],1)]
    weights = [sum(v[i]*g[i][j]*v[j] for i,j in product(INDEX,repeat=2)) for v in columns]
    squared_volume = prod(weights)
    volume = Q(isqrt(squared_volume.numerator), isqrt(squared_volume.denominator))
    assert volume**2 == squared_volume
    cyclic = [(1,2,3),(2,3,1),(3,1,2)]

    def packet(sign):
        return [[(Q(1), (0,i)), (sign*volume/(weights[j]*weights[k]), (j,k))]
                for i,j,k in cyclic]

    plen = [2*weights[0]*weights[i] for i,_,_ in cyclic]
    def component(tensor, slots):
        return sum(prod(columns[a][i] for a,i in zip(slots,idx))*tensor[idx]
                   for idx in product(INDEX,repeat=len(slots)) if tensor[idx]
                   and all(columns[a][i] for a,i in zip(slots,idx)))

    def block(tensor, before, sign, sign2):
        return [[sum(c*d*component(tensor,before+ab+cd)
                     for c,ab in P for d,cd in Qp)/plen[i]
                 for Qp in packet(sign2)] for i,P in enumerate(packet(sign))]

    ary = [(r,())]+[(nabla,(i,)) for i in INDEX]
    out = {}
    for th,(tensor,before) in enumerate(ary):
        assert all(value==0 for row in block(tensor,before,1,-1) for value in row)
        assert all(value==0 for row in block(tensor,before,-1,1) for value in row)
        for sign in (1,-1):
            mat = block(tensor,before,sign,sign)
            assert sum(mat[i][i] for i in range(3)) == 0
            assert all(plen[i]*mat[i][j] == plen[j]*mat[j][i]
                       for i,j in product(range(3),repeat=2))
            out[th,sign] = mat
    return out


def orthonormal_display(g, r, nabla):
    # Keep the orientation dx dy dτ dφ; remove the Killing cross term.
    column = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,-g[2][3]/g[2][2],1)]
    weights = [sum(v[i]*g[i][j]*v[j] for i,j in product(INDEX,repeat=2)) for v in column]
    assert all(d > 0 for d in weights)
    e = [[float(z)/sqrt(d) for z in v] for v,d in zip(column,weights)]

    def component(tensor, slots):
        return sum(prod(e[a][i] for a,i in zip(slots,idx))*float(tensor[idx])
                   for idx in product(INDEX,repeat=len(slots)) if tensor[idx]
                   and all(e[a][i] for a,i in zip(slots,idx)))

    # Ω_i^±=(e_0∧e_i ± e_j∧e_k)/sqrt(2), cyclic (i,j,k).
    pairs = [((0,i),(j,k)) for i,j,k in [(1,2,3),(2,3,1),(3,1,2)]]
    def block(tensor, before, sign):
        return [[sum(sign**(i+j)*component(tensor,before+P[i]+Qp[j])
                     for i,j in product(range(2),repeat=2))/2
                 for Qp in pairs] for P in pairs]
    blocks = {f'W{sign:+}': block(r,(),sign) for sign in [1,-1]}
    for sign in [1,-1]:
        blocks[f'dW{sign:+}'] = [block(nabla,(d,),sign) for d in INDEX]
    return blocks


if __name__ == '__main__':
    g,r,nabla = curvature()
    exact = exact_chiral(g,r,nabla)
    discriminants = {}
    for sign in (1, -1):
        a = exact[0, sign]
        # Characteristic polynomial x³ + bx + c, since the trace is zero.
        b = -sum(a[i][j]*a[j][i] for i,j in product(range(3),repeat=2))/2
        c = -sum(a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3]
                          -a[1][(i+2)%3]*a[2][(i+1)%3]) for i in range(3))
        discriminant = -4*b**3-27*c**2
        discriminants[f'W{sign:+}'] = str(discriminant)
        assert (discriminant == 0 and b != 0) if sign == 1 else discriminant > 0
    print(json.dumps({
        'chiral_characteristic_discriminants': discriminants,
        'rational_chiral_blocks': {str(key): [[str(x) for x in row] for row in mat]
                                    for key,mat in exact.items()},
        'orthonormal_blocks_rounded': orthonormal_display(g,r,nabla)
    }, indent=2))
