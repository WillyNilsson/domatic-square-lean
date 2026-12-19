"""Finite checks for "Domatic numbers of a Cartesian square are not bounded by those of the factor".

Standard library only. Run:  python3 -I -S -B verify.py

1. Theorem 1: F (three triangles sharing a vertex) and K3 have no total domatic 2-colouring, and the
   stated colouring of their product is a total domatic 4-colouring; the product has minimum degree 4.
2. Lemma 4 for n = 1: no colouring of G_1 with two colours is total domatic (all 2^20 colourings).
3. Lemma 6 for n = 1, 2: the colouring phi is total domatic at every vertex of G_n x G_n.
The statement for every n is proved in Lean (Square.lean); these checks do not replace it.
"""
import itertools


def is_total(adj, col, k):
    return all({col[w] for w in adj[v]} == set(range(k)) for v in adj)


def has_total(adj, k):
    vs = sorted(adj)
    return any(is_total(adj, dict(zip(vs, c)), k) for c in itertools.product(range(k), repeat=len(vs)))


def small_example():
    # F: centre 0, triangles {0, 1, 2}, {0, 3, 4}, {0, 5, 6}.  K: triangle on 0, 1, 2.
    F = {0: [1, 2, 3, 4, 5, 6], 1: [0, 2], 2: [0, 1], 3: [0, 4], 4: [0, 3], 5: [0, 6], 6: [0, 5]}
    K = {0: [1, 2], 1: [0, 2], 2: [0, 1]}
    assert not has_total(F, 2) and not has_total(K, 2)
    P = {(g, h): [(x, h) for x in F[g]] + [(g, y) for y in K[h]] for g in F for h in K}
    assert len(P) == 21 and min(len(nb) for nb in P.values()) == 4
    # colour 3 plays the role of the star; triangle i = (g - 1) // 2
    col = {(g, h): 3 if g == 0 else (h + (g - 1) // 2) % 3 for g in F for h in K}
    assert is_total(P, col, 4)
    print("PASS. F and K3 have no total domatic 2-colouring; the 21-vertex product has a total domatic "
          "4-colouring and minimum degree 4.")


def build(n):
    C = range(n + 1)
    funcs = list(itertools.product(C, repeat=n + 1))
    cells = [("cell", x, y) for x in C for y in C]
    tests = [("test", kind, f, a) for kind in ("r", "c") for f in funcs for a in C]
    adj = {v: [] for v in cells + tests}
    for cell in cells:
        _, x, y = cell
        for test in tests:
            _, kind, f, _a = test
            if (y == f[x]) if kind == "r" else (x == f[y]):
                adj[cell].append(test)
                adj[test].append(cell)
    return adj


def phi(v, w, n):
    m = n + 1
    if v[0] == "cell" and w[0] == "cell":
        return 0
    if v[0] == "test" and w[0] == "cell":
        return (v[3] + (w[1] if v[1] == "r" else w[2])) % m
    if v[0] == "cell" and w[0] == "test":
        return (w[3] + (v[2] if w[1] == "r" else v[1])) % m
    return (v[3] + w[3]) % m


def general_construction():
    for n in (1, 2):
        G = build(n)
        assert len(G) == (n + 1) ** 2 + 2 * (n + 1) ** (n + 2)
        assert all(G[v] for v in G)
        for v in G:
            for w in G:
                seen = {phi(x, w, n) for x in G[v]} | {phi(v, y, n) for y in G[w]}
                assert seen == set(range(n + 1)), (n, v, w)
        if n == 1:
            assert not has_total(G, 2)
        print(f"PASS. n = {n}: G_n has {len(G)} vertices and no isolated vertex; phi is total domatic "
              f"with {n + 1} colours on all {len(G) ** 2} vertices of the square."
              + (" No total domatic 2-colouring of G_1." if n == 1 else ""))


if __name__ == "__main__":
    small_example()
    general_construction()
