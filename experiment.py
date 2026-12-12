"""Reproduce the 15 triples in Numerical.lean using exact integer arithmetic.

Run with Python 3.8 or newer. The Lean proof checks the bounds and all
entries independently and does not invoke this script.
"""
from math import isqrt
from pathlib import Path
from csv import writer
from ast import literal_eval

ROOT = Path(__file__).resolve().parent


def root(z, q):
    """Integer part of the q-th root, for q in {1, 2}."""
    return z if q == 1 else isqrt(z)


def sharpen(d, q, x):
    """If n >= x, return an improved lower bound and an upper bound."""
    e = 8 * d - q
    low = root((d**8 * x**8 - 1) // (e * (x + d)**8), q) + 1
    high = root(d**8 * (x + e) // (e * x), q)
    return max(x, low), high


def interval(d, q, steps=2):
    """Apply two lower-bound improvements, then compute the upper bound."""
    modulus = 2 ** (d + 3 - q)
    x = modulus + (2 if q == 1 else -3)
    for _ in range(steps):
        x, _ = sharpen(d, q, x)
    _, upper = sharpen(d, q, x)
    return x, upper, modulus


def candidates(d, q, steps=2):
    """Intersect the certified interval with the allowed residue classes."""
    low, high, modulus = interval(d, q, steps)
    for offset in ((2,) if q == 1 else (2, -3)):
        first = (low - offset + modulus - 1) // modulus
        last = (high - offset) // modulus
        assert last - first < 2
        for j in range(first, last + 1):
            yield modulus * j + offset


def residue(a, n, modulus=41):
    """Power sum modulo the given modulus via a complete block and a tail."""
    blocks, tail = divmod(n, modulus)
    terms = [pow(i, a, modulus) for i in range(1, modulus + 1)]
    return (blocks * sum(terms) + sum(terms[:tail])) % modulus


def save(filename, fields, values):
    with (ROOT / 'figures' / filename).open('w', encoding='utf-8', newline='') as out:
        csv = writer(out, lineterminator='\n')
        csv.writerow(fields.split())
        csv.writerows(values)


def check():
    (ROOT / 'figures').mkdir(exist_ok=True)
    intervals, triples, residues = [], [], []
    for q in (1, 2):
        for a in range(1, 196):
            start, _, modulus = interval(a+1, q, 0)
            first, _, _ = interval(a+1, q, 1)
            lower, upper, _ = interval(a+1, q)
            options = list(candidates(a+1, q))
            intervals.append((a, q, modulus, start, first, lower, upper, len(options)))
            for n in options:
                c = 8*a + 7 - q
                left, right = pow(residue(a, n), 8, 41), residue(c, n)
                # Recompute without using periodicity or a precomputed table.
                assert left == pow(sum(pow(k, a, 41) for k in range(1, n+1)), 8, 41)
                assert right == sum(pow(k, c, 41) for k in range(1, n+1)) % 41
                assert left != right
                triples.append((a, q, n))
                residues.append((a, q, c, n, left, right))
    source = (ROOT / 'Numerical.lean').read_text(encoding='utf-8')
    data = source.split('def survivors', 1)[1].split(':=', 1)[1].split(']', 1)[0].strip()
    assert len(triples) == 15 and triples == literal_eval(data + ']')
    save('intervals.csv', 'a q modulus start first lower upper count', intervals)
    save('residues.csv', 'a q c n left_mod_41 right_mod_41', residues)
    gaps = []
    for b in range(4, 33, 4):
        for delta in range(1, b-1):
            if delta <= b // 2:
                test = 'lower_half'
            elif delta % 2 == 0 and 3*delta <= 2*(b-1):
                test = 'even_exponent'
            else:
                test = 'survives_gap_test'
            gaps.append((b, delta, test))
    assert [(b, d) for b, d, t in gaps if b <= 8 and t == 'survives_gap_test'] == [(8, 5), (8, 6)]
    save('gaps.csv', 'b delta test', gaps)
    print(f'{len(intervals)} intervals checked. All {len(triples)} candidates differ modulo 41.')
    return gaps, residues


if __name__ == '__main__':
    check()
