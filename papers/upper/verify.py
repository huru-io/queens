"""Independent integer checks. No imports from the lab or optimizer."""
from decimal import Decimal, getcontext
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

P = (0, 11, 5, 7, 10, 4, 2, 9, 3, 6, 8, 12, 1)
A, B = 322187, 1520000
assert 1496*A*A - 507*(B-3*A)**2 == 50154077
assert 53*B - 250*A == 250*53
getcontext().prec = 24
print("alpha", 1 / (3 + (Decimal(1496)/507).sqrt()))


def direct(b):
    m = 13*b
    cols = [b*j + (2*i+1) % b for j in P for i in range(b)]
    minus = {i-c for i, c in enumerate(cols)}
    plus = {i+c-m+1 for i, c in enumerate(cols)}
    assert len(set(cols)) == len(minus) == len(plus) == m
    assert min(cols) == 0 and max(cols) == m-1
    energy = sum(map(abs, minus)) + sum(map(abs, plus))
    assert 3*energy == 320*b*b-2
    return minus, plus


def physical(n, b, half):
    minus, plus = direct(b)
    N = n if n % 2 else n-1
    m = 13*b
    t = (N-m)//2
    h = (t+m)//2
    axes = {j: (h if j == N else abs(2*min(j, N-1-j)-t+1)-h)
            for j in range(n) if not t <= j < t+m}
    tent = lambda j: 2*max(0, h-abs(j))
    whole = 2*sum(axes.values())
    whole += sum(tent(d) for d in range(1-n, n) if d not in minus)
    whole += sum(tent(d) for d in range(1-N, 2*n-N) if d not in plus)
    assert whole == 2*half
    cells = 0
    for i in axes:
        for j in axes:
            d, s = i-j, i+j-N+1
            if d not in minus and s not in plus:
                assert axes[i]+axes[j]+tent(d)+tent(s) >= 0
                cells += 1
    print("cell check n, m, available, half", n, m, cells, half)


for b in range(1, 600):
    if gcd(b, 6) == 1:
        direct(b)
print("checked all admissible products 1 <= b < 600")


def sufficient(N, b):
    x = 13*b-1
    return 3*x >= N or 1496*x*x >= 507*(N-3*x)**2


def check(n, N, b):
    m = 13*b
    assert 3*m <= N and gcd(b, 6) == 1 and sufficient(N, b)
    t = (N-m)//2
    h = (t+m)//2
    half = 2*(t*t//2)-2*h*t+2*h*h-2*m*h+(320*b*b-2)//3+(n-N)*h
    assert 4056*(half-(n-N)*h) == (507*(N-3*m)**2 - 1496*m*m
                                   - 2704 - 4056*(t%2) + 2028*((t+m)%2))
    assert half < 0
    return half


b, worst, changes = 1, None, 0
for N in range(441, B, 2):
    while gcd(b, 6) != 1 or not sufficient(N, b):
        b += 1
    assert not sufficient(N, b-4)  # predecessor is b-2 or b-4
    if gcd(b-2, 6) == 1:
        assert not sufficient(N, b-2)
    x = 13*b-53
    assert 3*x < N and 1496*x*x < 507*(N-3*x)**2
    c = (A*N+B+13*B-1)//(13*B)
    while gcd(c, 6) != 1:
        c += 1
    assert A*N+B <= B*13*c < A*N+53*B
    changes += 2*(c != b)
    for n in (N, N+1):
        half = check(n, N, b)
        if b != c:
            check(n, N, c)
        if worst is None or half > worst[0]:
            worst = (half, n, 13*b)
        if n in (441, 442, 670):
            physical(n, b, half)
        if n == B:
            assert 250*13*c < 53*n
print("both sizing rules checked for n=441..1520000 inclusive", B-440, "sides")
print("sides with differing sizes", changes)
print("least rule maximum (half, n, m)", worst)
assert worst == (-141, 670, 143)
