"""Exact check for the five-vertex graph certificate. Python 3 standard library."""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import json

def require(test, message):
    if not test:
        raise ValueError(message)

def rank_if_psd(matrix, size):
    """Symmetric elimination by Schur complements in the rationals."""
    require(len(matrix) == size and all(len(row) == size for row in matrix), 'shape')
    require(all(type(x) is int for row in matrix for x in row), 'non-integer entry')
    require(all(matrix[i][j] == matrix[j][i] for i, j in combinations(range(size), 2)), 'asymmetry')
    part = [[Fraction(x) for x in row] for row in matrix]
    rank = 0
    while part:
        pivot = part[0][0]
        require(pivot >= 0, 'negative pivot')
        if pivot:
            rank += 1
            part = [[r[j] - r[0] * part[0][j] / pivot for j in range(1,len(part))]
                    for r in part[1:]]
        else:
            require(not any(part[0]), 'nonzero entry next to a zero pivot')
            part = [r[1:] for r in part[1:]]
    return rank

edges = tuple(combinations(range(5), 2))
orders = tuple(permutations(range(5)))

def check():
    data = json.loads(Path(__file__).with_name('certificate.json').read_text())
    scale = data['denominator']
    require(type(scale) is int and scale > 0, 'denominator')
    pairs = data['pairs']
    triples = {m: data[str(m)] for m in (0, 3, 4, 7)}
    print('Pair matrix rank', rank_if_psd(pairs, 6))
    print('Triple matrix ranks', {m: rank_if_psd(M, 8) for m, M in triples.items()})
    tight = 0
    smallest = None
    for mask in range(1023):  # all 10-bit words except the complete graph
        g = [[0] * 5 for _ in range(5)]
        for bit, (i,j) in enumerate(edges):
            g[i][j] = g[j][i] = (mask >> bit) & 1
        score = 0
        count = 0
        for a,b,c,d,e in orders:
            # One root a. The flag index is twice its degree to the pair
            # plus the adjacency of the pair.
            left = 2 * (g[a][b] + g[a][c]) + g[b][c]
            right = 2 * (g[a][d] + g[a][e]) + g[d][e]
            score += pairs[left][right]
            # Three ordered roots a,b,c. An unlisted root pattern scores 0.
            m = g[a][b] + 2*g[a][c] + 4*g[b][c]
            u = g[a][d] + 2*g[b][d] + 4*g[c][d]
            v = g[a][e] + 2*g[b][e] + 4*g[c][e]
            if m in triples:
                score += triples[m][u][v]
            count += g[a][b]+g[a][c]+g[a][d]+g[b][c]+g[b][d]+g[c][d] <= 1
        slack = scale * (64 * count - 120) - 64 * score
        require(slack >= 0, f'negative slack for graph {mask}')
        if slack:
            smallest = slack if smallest is None else min(smallest, slack)
        else:
            tight += 1
    print('Checked 1023 labelled graphs, each in all 120 orders.')
    print('Tight graphs', tight)
    print('Smallest positive average slack', Fraction(smallest, scale*120*64))

if __name__ == '__main__':
    check()
