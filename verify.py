"""Verify two graph6 records independently of Lean using Python 3.9+."""
from itertools import combinations
from pathlib import Path
from ast import literal_eval

HERE = Path(__file__).resolve().parent
V = range(22)

def check(condition, message):
    if not condition:
        raise ValueError(message)

def graph6_edges(line):
    check(len(line) == 40 and line[0] == "U", "graph6 order or length")
    check(all(63 <= ord(c) <= 126 for c in line), "graph6 character")
    bits = ''.join(f'{ord(c)-63:06b}' for c in line[1:])
    check(bits[231:] == '000', "bad padding")
    pairs = ((i,j) for j in V for i in range(j))
    return {(i,j) for (i,j), bit in zip(pairs, bits) if bit == '1'}

def verify(name, line):
    E = graph6_edges(line)
    check(len(E) == 99, "edge count")
    N = [{j for j in V if (min(i,j),max(i,j)) in E} for i in V]
    check(all(len(row)==9 for row in N), "not 9-regular")
    source = (HERE / 'Witness.lean').read_text(encoding='utf-8')
    data = source.split(f'def {name} : Graph := ')[1].splitlines()[0]
    masks = literal_eval(data)
    check(masks == [sum(1 << j for j in row) for row in N], "Lean data mismatch")
    triangles = [(i,j,k) for i,j,k in combinations(V,3)
                 if (i,j) in E and (i,k) in E and (j,k) in E]
    t = [sum(i in tri for tri in triangles) for i in V]
    check(t == list(range(3,25)), "incident counts")
    check(len(triangles) == 99, "triangle count")
    check(all(sum(len(N[i] & N[j]) for j in N[i]) == 2*t[i] for i in V),
          "independent common-neighbor count")
    print(f'{name}: 22 vertices, degree 9, {len(E)} edges, {len(triangles)} triangles')
    print('Incident counts:', *t)
    return E

if __name__ == '__main__':
    a,b = (HERE / 'graphs.g6').read_text(encoding='ascii').splitlines()
    A,B = verify('A',a),verify('B',b)
    check((0,2) in A and (0,2) not in B, "distinguishing edge")
    print('The labeling by incident counts is unique. The graphs are nonisomorphic.')
