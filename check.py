"""Exact finite checks for Even Dirichlet beta values as rank-two periods."""
from fractions import Fraction as Q
from math import factorial, comb


def bernoulli(n):
    b = [Q(1)]
    for j in range(1, n + 1):
        b.append(-sum(comb(j + 1, k) * b[k] for k in range(j)) / (j + 1))
    return b


def exp_entry(r, s, x):
    return x**(s-r) / factorial(s-r) if s >= r else Q(0)


def full_rank(weights):
    # Evaluate t^(-j) at t=2^(-r), then eliminate over Q.
    d = len(weights)
    a = [[Q(2**(r*j)) for j in weights] for r in range(d)]
    for h in range(d):
        if not a[h][h]:
            return False
        for r in range(h + 1, d):
            factor = a[r][h] / a[h][h]
            a[r] = [u - factor*v for u, v in zip(a[r], a[h])]
    return True


def check(n):
    x = Q(1, 4)
    b = bernoulli(n)
    assert b[1] == -Q(1, 2)
    for r in range(n):
        for s in range(n):
            val = sum(exp_entry(r, h, -x) * exp_entry(h, s, x) for h in range(n))
            assert val == int(r == s)
            if r > s:
                assert exp_entry(r, s, -x) == 0
    js = list(range(2, n + 1, 2))
    for j in js:
        shift = (1 - Q(2, 2**j))*b[j] / (2**(j+1)*factorial(j))
        # Compare with Re Li_j(exp(2 pi i x)) / (2 pi i)^j via B_j(x).
        poly = sum(comb(j, h)*b[h]*x**(j-h) for h in range(j+1))
        assert shift == -poly / (2*factorial(j))
        if j in (2, 4):
            assert shift == {2: Q(1,192), 4: -Q(7,184320)}[j]
    assert full_rank(js) and full_rank(js[::2])
    assert not full_rank([2, 2])  # negative control
    print(f"PASS  order {n:2}  even weights {len(js):2}  group dimension {1+len(js):2}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    for n in (2, 4, 6, 10, 16, 24, 32):
        check(n)
    print("Finite identities only. No numerical transcendence test.")
