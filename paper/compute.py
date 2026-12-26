"""Exact finite checks for the class-three identity-fibre paper.

(1) commuting pairs in D_16 and D_16 x D_16, by group arithmetic;
(2) the list of dimension pairs (t, s) left in the assembly of Theorem 1;
(3) the binary average: every four-dimensional space of alternating forms on
    F_2^5 that contains a fixed rank-two form.
"""

# Standard Library
from itertools import combinations, product

# First Party
from ouropen_emit import Emitter

ORDER_ROT = 8
DIM = 5
PAIRS = list(combinations(range(DIM), 2))
POINTS = range(1, 2**DIM)
# Points outside the radical of e_0* ^ e_1* come first in the byte order.
ORDER = sorted(POINTS, key=lambda y: y & 3 == 0)
MOVED = sum(y & 3 != 0 for y in POINTS)
SLOT = {y: slot for slot, y in enumerate(ORDER)}


def dihedral_mul(a, b):
    """Multiply r^i f^j elements of the dihedral group of order 16."""
    return ((a[0] + (-b[0] if a[1] else b[0])) % ORDER_ROT, a[1] ^ b[1])


def commuting_pairs():
    """Count the solutions of [x, y] = 1 in D_16."""
    group = list(product(range(ORDER_ROT), range(2)))
    pairs = sum(dihedral_mul(a, b) == dihedral_mul(b, a)
                for a in group for b in group)
    return len(group), pairs


def remaining_dimensions(bound=9):
    """List (t, s) with t >= 3 left after the rows t = 1, 2 and m+s >= 10."""
    left, small = set(), set()
    for m, s in product(range(3, bound), range(2, bound)):
        if m + s > bound:
            continue
        for t in range(1, min(m, s * (s - 1) // 2) + 1):
            if t >= 3:
                left.add((t, s))
            elif m + s < 5 + t:
                small.add((t, m, s))
    return sorted(left), sorted(small)


def subspaces(dim, k):
    """Yield a basis (as integers) of every k-space of F_2^dim."""
    for pivots in combinations(range(dim), k):
        free = [(row, c) for row, p in enumerate(pivots)
                for c in range(p + 1, dim) if c not in pivots]
        for code in range(2**len(free)):
            basis = [1 << p for p in pivots]
            for bit, (row, c) in enumerate(free):
                basis[row] |= (code >> bit & 1) << c
            yield basis


def form_tables():
    """Pack, per form, the points of its radical and its line factors.

    Each point owns one byte of an integer, so sums over a space of forms
    are integer sums. A line factor of f is a nonzero linear form alpha
    with f = alpha ^ g.
    """
    count = 2**len(PAIRS)
    radical, factor = [0] * count, [0] * count
    for code in range(count):
        gram = [0] * DIM
        for bit, (i, j) in enumerate(PAIRS):
            if code >> bit & 1:
                gram[i] |= 1 << j
                gram[j] |= 1 << i
        rows = [0] * 2**DIM
        for y in POINTS:
            low = (y & -y).bit_length() - 1
            rows[y] = rows[y & (y - 1)] ^ gram[low]
            if rows[y] == 0:
                radical[code] |= 1 << 8 * SLOT[y]
    for alpha in POINTS:
        codes = set()
        for f in range(2**DIM):
            code = 0
            for bit, (i, j) in enumerate(PAIRS):
                minor = (alpha >> i & f >> j & 1) ^ (alpha >> j & f >> i & 1)
                code |= minor << bit
            codes.add(code)
        for code in codes:
            factor[code] |= 1 << 8 * SLOT[alpha]
    return radical, factor


def binary_average():
    """Minimum of sum N(y) over all four-spaces containing e_0* ^ e_1*.

    A point y outside the radical of that form has a line factor alpha of
    the form with alpha(y) = 1, so its best count is at least 2. This lower
    bound discards most spaces; the others are evaluated exactly.
    """
    radical, factor = form_tables()
    count = len(radical)
    pair_rad = [radical[c] + radical[c ^ 1] for c in range(count)]
    pair_fac = [factor[c] + factor[c ^ 1] for c in range(count)]
    outside = {y: [SLOT[a] for a in POINTS if bin(a & y).count('1') % 2]
               for y in POINTS}
    total, minimum = 0, None
    for b0, b1, b2 in subspaces(len(PAIRS) - 1, 3):
        total += 1
        b0, b1, b2 = b0 << 1, b1 << 1, b2 << 1
        span = (0, b0, b1, b0 ^ b1, b2, b0 ^ b2, b1 ^ b2, b0 ^ b1 ^ b2)
        rad = sum([pair_rad[c] for c in span]).to_bytes(31, 'little')
        # A kernel of order 2^(4 - rank) turns 4 N(y) into an integer.
        bound = (16 * rad.count(1, 0, MOVED) + 6 * rad.count(2, 0, MOVED)
                 + 8 * rad.count(1, MOVED) + 3 * rad.count(2, MOVED))
        if minimum is not None and bound >= minimum:
            continue
        fac = sum([pair_fac[c] for c in span]).to_bytes(31, 'little')
        four_n = sum({1: 8, 2: 3}.get(rad[SLOT[y]], 0)
                     * max(fac[a] for a in outside[y]) for y in POINTS)
        if four_n < bound:
            raise ValueError(f'lower bound fails: {four_n} < {bound}')
        if minimum is None or four_n < minimum:
            minimum = four_n
    return total, minimum


def main():
    """Run every check and write the generated numbers."""
    out = Emitter()
    order, pairs = commuting_pairs()
    left, small = remaining_dimensions()
    if left != [(3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (5, 4)]:
        raise ValueError(f'unexpected dimension pairs {left}')
    if small != [(1, 3, 2), (2, 3, 3)]:
        raise ValueError(f'unexpected small triples {small}')
    spaces, minimum = binary_average()
    if minimum < 4 * 32 or minimum % 4:
        raise ValueError(f'binary average fails: {minimum}/4')
    out.emit('d16_order', order, note='Order of D_16')
    out.emit('d16_pairs', pairs, note='Commuting pairs in D_16')
    out.emit('d16_square_order', order**2, note='Order of D_16 x D_16')
    out.emit('d16_square_pairs', pairs**2,
             note='Commuting pairs in D_16 x D_16')
    out.emit('dimension_pairs', len(left),
             note='Pairs (t, s) with t >= 3 left in the assembly')
    out.emit('binary_spaces', spaces,
             note='Four-spaces of forms containing the fixed rank-two form')
    out.emit('binary_minimum', minimum // 4,
             note='Smallest sum of N(y) over these spaces')
    out.save()


if __name__ == '__main__':
    main()
