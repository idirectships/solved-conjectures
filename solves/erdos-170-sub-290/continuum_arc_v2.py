"""Exact short-arc dual polynomial on a continuum of arc positions."""
from fractions import Fraction as Q
from math import comb, lcm

LEFT = Q(17,64)
RIGHT = Q(85,256)
CENTER = Q(304564738,10**9)
CONTACT = Q(451781352899296,10**15)
SLOPE = Q(7,5)
TARGET = Q(289812004548470,10**14)
TANGENT = Q(3053997508242565,10**15)


def contact(a):
    return CONTACT + SLOPE*(a-CENTER)


def series(a, b, iterations, primal=False):
    """Return scaled Bernstein controls for a finite primal or adjoint Neumann sum."""
    r = 1+2*a
    unit = lcm(a.denominator, b.denominator)
    ai, bi, ri = (int(x*unit) for x in (a,b,r))
    knots = sorted({x for base in (0,ri,bi,ri-bi) for k in range(-10,11)
                    if bi <= (x := base+k*ai) <= ri})
    index = {x:i for i,x in enumerate(knots)}
    widths = [y-x for x,y in zip(knots,knots[1:])]
    forward, reverse, upper = [], [], []
    for x,y in zip(knots, knots[1:]):
        # A negative index selects the zero primitive below the support.
        forward.append(index[x-ai] if y-ai > bi else -1)
        upper.append(index[x+ai] if x+ai < ri else -1)
        reverse.append(index[ri-y] if ri-x > bi else -1)
        if forward[-1] >= 0 and knots[forward[-1]+1] != y-ai:
            raise ValueError("forward integration partition")
        if reverse[-1] >= 0 and knots[reverse[-1]+1] != ri-x:
            raise ValueError("reverse integration partition")

        if upper[-1] >= 0 and knots[upper[-1]+1] != y+ai:
            raise ValueError("upper integration partition")

    controls = [[1] for _ in widths]
    scale = 1
    for degree in range(iterations):
        primitive = []
        prefix = 0
        for w, row in zip(widths,controls):
            coeffs = [prefix]
            for value in row:
                prefix += w*value
                coeffs.append(prefix)
            primitive.append(coeffs)
        primitive.append([0]*(degree+2))
        scale *= unit*(degree+1)
        if primal:
            # The second window integrates from x+a up to R.
            tail = [prefix]*(degree+2)
            controls = [[scale-u-prefix+v for u,v in zip(reversed(primitive[j]),
                          primitive[i] if i >= 0 else tail)] for i,j in zip(upper,reverse)]
        else:
            controls = [[scale-u-v for u,v in zip(primitive[i],reversed(primitive[j]))]
                        for i,j in zip(forward,reverse)]
    return unit, knots, scale, controls


def dual_mass(a, iterations):
    unit, knots, scale, controls = series(a, contact(a), iterations)
    total = sum((r-l)*sum(row) for l,r,row in zip(knots,knots[1:],controls))
    return Q(total,scale*unit*(iterations+1))


def topology_cuts():
    # Every possible spatial knot has the form m*a+c. The finite list
    # contains every translate meeting [b,R] anywhere in the parameter range.
    offset = CONTACT-SLOPE*CENTER
    forms = {(m+k,c) for m,c in ((0,0),(2,1),(SLOPE,offset),(2-SLOPE,1-offset))
             for k in range(-10,11)}
    cuts = {LEFT, CENTER, RIGHT}
    for step in (Q(1,10**5), Q(1,10**7)):
        cuts.update((CENTER-step, CENTER+step))
    for m,c in forms:
        for n,d in forms:
            if n == m:
                continue
            x = Q(d-c,m-n)
            if LEFT < x < RIGHT and contact(x) <= m*x+c <= 1+2*x:
                cuts.add(x)
    return sorted(cuts)


def bernstein_from_grid(values):
    """Newton forward interpolation, then powers to Bernstein on [0,1]."""
    n = len(values)-1
    delta, basis, power = list(values), [Q(1)], [Q(0)]*(n+1)
    for k in range(n+1):
        for j,c in enumerate(basis):
            power[j] += delta[0]*c
        if k < n:
            delta = [y-x for x,y in zip(delta,delta[1:])]
            basis = [Q(n*x-k*y,k+1) for x,y in zip([0,*basis],[*basis,0])]
    return [sum(power[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1))
            for i in range(n+1)]


def check():
    iterations = 59
    degree = iterations+1
    cuts = topology_cuts()
    for x in (LEFT,RIGHT):
        a,b,r = x,contact(x),1+2*x
        if not (a < b < 2*a and a <= Q(1,3) and max(r-2*b,r-a-b) < 1):
            raise ValueError("short-arc support range")
    least = None
    for l,h in zip(cuts,cuts[1:]):
        values = []
        for j in range(degree+1):
            a = l+Q(j,degree)*(h-l)
            mass = dual_mass(a,iterations)
            line = Q(TANGENT**2 + 2*(1+2*a)*TARGET, 2*TANGENT)
            values.append(2+a+mass-line)
        low = min(bernstein_from_grid(values))
        if low <= 0:
            raise ValueError(f"short-arc parameter lower bound at {l,h}: {low}")
        least = low if least is None else min(least,low)
    return len(cuts)-1, least


def primal_certificate():
    """Degree-70 primal, with every outgoing integral recomputed after clipping."""
    a, b = CENTER, CONTACT
    iterations = 70
    unit, knots, scale, raw = series(a,b,iterations,primal=True)
    ai, ri = int(a*unit), int((1+2*a)*unit)
    index = {x:i for i,x in enumerate(knots)}
    controls = [[max(0,x) for x in row] for row in raw]
    # The primitive controls are in units of 1/(scale*unit*degree).
    degree = iterations+1
    denominator = scale*unit*degree
    prefix = 0
    primitive = []
    for lo,hi,row in zip(knots,knots[1:],controls):
        values = [prefix]
        for control in row:
            prefix += (hi-lo)*control
            values.append(prefix)
        primitive.append(values)
    zero, total = [0]*(degree+1), [prefix]*(degree+1)
    least = None
    for i,(lo,hi,row) in enumerate(zip(knots,knots[1:],controls)):
        reverse = primitive[index[ri-hi]][::-1] if ri-lo > knots[0] else zero
        upper = primitive[index[lo+ai]] if lo+ai < ri else total
        kernel = [x+prefix-y for x,y in zip(reverse,upper)]
        if i == 0 and kernel[0] < denominator:
            raise ValueError("uncovered target below the contact")
        # Elevate f to the same degree as its moving integral.
        elevated = [unit*(k*l+(degree-k)*r) for k,(l,r) in
                    enumerate(zip([0,*row],[*row,0]))]
        local = min(x+y for x,y in zip(elevated,kernel))
        least = local if least is None else min(least,local)
    if least < denominator:
        raise ValueError("degree-71 witness failed")
    slack_factor = 1+Q(1,10**18)
    cost = Q((2+a+slack_factor*Q(prefix,denominator))**2,2*(1+2*a))
    return cost,len(controls),min(Q(least,denominator),Q(1))*slack_factor-1


if __name__ == "__main__":
    intervals, _ = check()
    print("Short-arc parameter intervals certified:", intervals)
