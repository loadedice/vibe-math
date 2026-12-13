"""Check the candidate using exact volumes. No Kolmogorov complexity oracle."""
from bisect import bisect_right
from itertools import accumulate
from math import comb, log2


def tables(s):
    """Return V(r) and W(r) = 2**F(r) for 0 <= r <= n = 16*s."""
    n = 16 * s
    volume = list(accumulate(comb(n, i) for i in range(n + 1)))

    def raw(r):
        if r <= s:
            return volume[s + r]
        if r <= 2 * s:
            return volume[2 * s] * volume[r - s]
        return volume[s] * volume[r]

    return volume, [min(2**n, raw(r)) for r in range(n + 1)]


def check(s):
    n = 16 * s
    v, w = tables(s)
    assert w[0] == v[s] and max(w) <= 2**n, ("P2", n)
    for r in range(n + 1):
        # The largest m with V(m) <= W(r) gives the strongest P4 test.
        m = bisect_right(v, w[r]) - 1
        assert m >= 0
        for t in range(r, n + 1):
            assert w[r] <= w[t], ("P1", n, r, t)
            assert w[t] <= w[r] * v[t - r], ("P3", n, r, t)
            assert v[min(n, m + t - r)] <= w[t], ("P4", n, r, t, m)
    assert w[s] == v[2 * s] and w[2 * s] == v[s] * v[2 * s]
    assert w[2 * s] * v[s] > w[s] * v[2 * s]
    # Only the display uses floating point.
    rise = log2(w[2 * s] * v[s]) - log2(w[s] * v[2 * s])
    print(f"{n:4d}  {rise:11.4f}  {rise/n:10.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so that assertions are enabled.")
    print("   n  rise (bits)      rise/n")
    for scale in range(1, 17):
        check(scale)
    print("All finite checks passed.")
