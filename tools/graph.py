"""The 58 graphs, built from their definitions and the files in data/, without Lean.

    python3 tools/graph.py               list the graphs
    python3 tools/graph.py K S FILE      write the adjacency matrix of the graph for R(K,S) to FILE
    python3 tools/graph.py --check       simple tests of the data and of all 58 constructions

The matrix has one line of 0 and 1 for every point; 1 = joined (red).  The graph has no K pairwise
joined and no S pairwise unjoined points; this program does not check that.  If the name of FILE
ends in .gz, the file is compressed.  Needs Python 3.10 or later and numpy.

The base graph G(q), for a prime q with q mod 4 = 1:
    the points are the 2(q+1) nonzero vectors over the integers modulo q, up to nonzero square
    factors.  They are written (x,+) and (x,-) for x = 0, ..., q-1 and x = inf: (x,+) is the vector
    (1,x), and (inf,+) is (0,1); the point with the sign - is the vector times the smallest
    non-square.  Two points u, v are joined if det(u,v) is a nonzero square; the points (x,+) and
    (x,-), called antipodal, are joined too.
m copies of G(q): the points (a,u) with 0 <= a < m.  Two points of the same copy are joined as in
    G(q); (a,u) and (b,v) with a != b are joined if u != v and u, v are not joined in G(q).
New points: each has one or two labels, which are numbers of copies.  It is joined to all points of
    these copies and to no other old point.
A map s from G(q) to the integers modulo m with s(x,-) = -s(x,+): (a,u) and (b,u'), with u and u'
    antipodal, are joined also when s(u) = b - a != 0; the points (0,u) with s(u) = 0 are left out.
One step, from a graph for R(K-1,S) to R(K,S): take pairwise unjoined points c_1, ..., c_{S-1} and
    add points a_p and b_p, p < S.  a_p is joined to all old points except c_p; b_p to c_p and its
    neighbours; a_p to b_p; b_p to b_q if exactly one of p, q is at most 2; no other new pair.
    The graph for R(21,27) comes from the one for R(19,27) by two steps with the same points c_p.
The order of the points: copy by copy, in a copy (0,+), (0,-), (1,+), ..., (inf,+), (inf,-); then the
    new points in the order of the file; then the a_p, then the b_p, for each step.
"""
import gzip
import sys
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parent.parent / "data"

# (K, S): (bound, q, number of copies, extra), the bound R(K,S) >= bound; the graph has bound - 1 points.
# extra = 0: only the copies;  n > 0: n new points, pairwise joined, the point v with the label v mod m;
# "new": new points from data/;  "map": the map s from data/;  "step": one step from the graph for (K-1,S)
GRAPHS = {
    (9, 13): (975, 61, 8, "map"), (9, 14): (1113, 61, 9, "map"), (9, 15): (1241, 61, 10, "map"),
    (12, 17): (2845, 157, 9, 0), (12, 18): (3172, 157, 10, 11),
    (13, 17): (3873, 241, 8, 0), (13, 18): (4369, 241, 9, 12), (13, 19): (4891, 241, 10, "new"),
    (13, 20): (5413, 241, 11, "new"),
    (14, 17): (3905, 241, 8, "step"), (14, 18): (4403, 241, 9, "step"), (14, 19): (4927, 241, 10, "step"),
    (14, 20): (5451, 241, 11, "step"),
    (15, 19): (5881, 293, 10, 0),
    (15, 21): (8757, 397, 11, 0), (15, 22): (9567, 397, 12, 14), (15, 23): (10414, 397, 13, "new"),
    (15, 24): (11257, 397, 14, "new"), (15, 25): (12091, 397, 15, "new"), (15, 26): (12961, 397, 16, "new"),
    (15, 29): (15524, 397, 19, "new"), (15, 30): (16434, 397, 20, "new"), (15, 31): (17284, 397, 21, "new"),
    (15, 32): (18080, 397, 22, "new"), (15, 33): (18876, 397, 23, "new"), (15, 34): (19672, 397, 24, "new"),
    (15, 35): (20503, 433, 24, "map"),
    (16, 19): (6733, 373, 9, 0), (16, 26): (13477, 461, 15, "map"),
    (17, 25): (19085, 733, 13, 0), (17, 26): (20569, 733, 14, 16), (17, 27): (22086, 733, 15, "new"),
    (17, 28): (23601, 733, 16, "new"), (17, 29): (25107, 733, 17, "new"), (17, 30): (26649, 733, 18, "new"),
    (18, 25): (19133, 733, 13, "step"), (18, 26): (20619, 733, 14, "step"),
    (18, 27): (23883, 821, 15, "map"), (18, 28): (25577, 821, 16, "map"), (18, 29): (27277, 821, 17, "map"),
    (18, 30): (28975, 821, 18, "map"),
    (19, 24): (19153, 797, 12, 0), (19, 25): (22897, 953, 12, 0), (19, 26): (24823, 953, 13, 18),
    (19, 27): (38137, 1361, 14, 0), (19, 28): (40879, 1361, 15, 18), (19, 29): (43650, 1361, 16, "new"),
    (19, 30): (46421, 1361, 17, "new"), (19, 31): (49183, 1361, 18, "new"), (19, 32): (51981, 1361, 19, "new"),
    (19, 33): (54705, 1361, 20, "new"),
    (20, 25): (28117, 1277, 11, 0), (20, 26): (30692, 1277, 12, 19),
    (20, 27): (38189, 1361, 14, "step"), (20, 28): (40933, 1361, 15, "step"), (20, 29): (43706, 1361, 16, "step"),
    (20, 30): (46479, 1361, 17, "step"), (21, 27): (38241, 1361, 14, "step"),
}


def table(name):
    """The lines of a file in data/ without the comments, as lists of words."""
    text = (DATA / name).read_text(encoding="utf-8")
    return [line.split() for line in text.splitlines() if line and line[0] != "#"]


@lru_cache(maxsize=1)
def base(q):
    """Two matrices over the points of G(q): joined inside a copy, and joined between two copies."""
    square = np.zeros(q, bool)
    square[[x * x % q for x in range(1, q)]] = True
    ns = next(x for x in range(2, q) if not square[x])
    u = np.array([(z, z * x % q) if x < q else (0, z) for x in range(q + 1) for z in (1, ns)])
    det = (np.outer(u[:, 0], u[:, 1]) - np.outer(u[:, 1], u[:, 0])) % q
    inside = square[det] | (det == 0)
    np.fill_diagonal(inside, False)
    return inside.astype(np.uint8), (~square[det] & (det != 0)).astype(np.uint8)


class Graph:
    """The graph for R(K,S).  `size` is the number of points, `rows(I)` the rows of the matrix with the
    numbers I, one byte for each entry."""

    def __init__(self, K, S):
        self.bound, self.q, self.m, self.extra = GRAPHS[K, S]
        self.n = 2 * (self.q + 1)
        self.s = self.labels = self.H = self.old = None
        if self.extra == "step":
            self.old = Graph(K - 1, S)
            self.c = self.old.unjoined(S - 1)
            self.size = self.old.size + 2 * len(self.c)
            return
        points = np.array([(a, u) for a in range(self.m) for u in range(self.n)])
        if self.extra == "map":
            self.s = np.array([int(x) for line in table(f"map_q{self.q}_m{self.m}.txt") for x in line[1:]])
            points = points[(points[:, 0] > 0) | (self.s[points[:, 1]] > 0)]
        elif self.extra == "new":
            lines = table(f"new_points_{self.bound - 1 - self.m * self.n}.txt")
            self.labels = [set(map(int, line[0].split(","))) for line in lines]
            self.H = np.array([list(line[1]) for line in lines]).astype(np.uint8)
        else:
            self.labels = [{v % self.m} for v in range(self.extra)]
            self.H = 1 - np.eye(self.extra, dtype=np.uint8)
        self.points = points
        self.size = len(points) + len(self.labels or [])
        self.place = {(int(a), int(u)): i for i, (a, u) in enumerate(points)}

    def unjoined(self, k):
        """k pairwise unjoined points: the points of copy 0 in the file in data/, their antipodal points in
        copy 1 and, if these are fewer than k, new points that are not joined to the copies 0 and 1."""
        if self.old:
            return self.old.unjoined(k)
        u = [(self.q if x == "inf" else int(x)) * 2 + "+-".index(sign) for x, sign in table(f"independent_q{self.q}.txt")]
        c = u + [self.n + (x ^ 1) for x in u]
        free = [v for v, label in enumerate(self.labels) if not label & {0, 1}]
        more = next(v for v in combinations(free, k - len(c)) if not self.H[np.ix_(v, v)].any())
        c = np.array(c + [self.m * self.n + v for v in more])
        assert len(set(c)) == k and not self.rows(c)[:, c].any()
        return c

    def rows(self, I):
        I = np.asarray(I)
        out = np.zeros((len(I), self.size), np.uint8)
        if self.old:
            N, k, c = self.old.size, len(self.c), self.c
            is_old = I < N
            out[is_old, :N] = self.old.rows(I[is_old])
            out[is_old, N:N + k] = I[is_old, None] != c
            out[is_old, N + k:] = out[is_old][:, c] | (I[is_old, None] == c)
            low = np.arange(k) < 2
            for r in np.flatnonzero(~is_old):
                p, second = (I[r] - N) % k, I[r] >= N + k
                if second:
                    out[r, :N] = self.old.rows([c[p]])[0]
                    out[r, c[p]] = 1
                    out[r, N + p] = 1
                    out[r, N + k:] = low != low[p]
                else:
                    out[r, :N] = 1
                    out[r, c[p]] = 0
                    out[r, N + k + p] = 1
            return out
        inside, between = base(self.q)
        M = len(self.points)
        copy, u = self.points[:, 0], self.points[:, 1]
        starts = np.searchsorted(copy, np.arange(self.m + 1))
        for r, i in enumerate(I):
            if i >= M:                                          # a new point
                v = i - M
                for a in self.labels[v]:
                    out[r, starts[a]:starts[a + 1]] = 1
                out[r, M:] = self.H[v]
                continue
            a, x = copy[i], u[i]
            out[r, :M] = between[x][u]
            out[r, starts[a]:starts[a + 1]] = inside[x][u[starts[a]:starts[a + 1]]]
            if self.labels:
                out[r, M:] = [a in label for label in self.labels]
            if self.s is not None and self.s[x]:
                j = self.place.get((int(a + self.s[x]) % self.m, int(x) ^ 1))
                if j is not None:
                    out[r, j] = 1
        return out

    def describe(self):
        if self.old:
            return self.old.describe().removesuffix(", one step") + (", two steps" if self.old.old else ", one step")
        new = self.size - self.m * self.n
        return (f"{self.m} copies of G({self.q})" + (f" with a map s, {-new} points left out" if self.s is not None
                                                     else f" and {new} new points" if new else ""))


def check(K, S):
    """The number of points; the data; and a symmetric matrix without loops, on a part of the points."""
    g = Graph(K, S)
    assert g.size == g.bound - 1 and (g.old is None or (g.old.q, g.old.m) == (g.q, g.m))
    if g.s is not None:
        assert len(g.s) == g.n and not ((g.s[0::2] + g.s[1::2]) % g.m).any() and g.s.max() < g.m
    if g.labels:
        assert all(1 <= len(label) <= 2 and 0 <= min(label) and max(label) < g.m for label in g.labels)
        assert g.H.max() <= 1 and (g.H == g.H.T).all() and not g.H.diagonal().any()
    step = max(1, g.size // 997)
    I = np.union1d(np.arange(0, g.size, step), np.arange(max(0, g.size - 600), g.size))
    part = g.rows(I)[:, I]
    assert part.max() == 1 and (part == part.T).all() and not part.diagonal().any()
    print(f"R({K},{S}): {g.size} points, {g.describe()}: ok, {len(I)} points compared", flush=True)


def write(K, S, name):
    g = Graph(K, S)
    with (gzip.open if name.endswith(".gz") else open)(name, "wb") as f:
        for i in range(0, g.size, 256):
            part = g.rows(range(i, min(i + 256, g.size))) + 48
            f.write(b"".join(row.tobytes() + b"\n" for row in part))
    print(f"{name}: {g.size} points, {g.describe()}")


if __name__ == "__main__":
    args = sys.argv[1:]
    if not args:
        for K, S in GRAPHS:
            g = Graph(K, S)
            print(f"R({K},{S}) >= {g.bound}: {g.size} points, {g.describe()}")
    elif args == ["--check"]:
        for K, S in GRAPHS:
            check(K, S)
        print(f"{len(GRAPHS)} graphs: all tests passed")
    elif len(args) == 3 and (int(args[0]), int(args[1])) in GRAPHS:
        write(int(args[0]), int(args[1]), args[2])
    else:
        sys.exit(__doc__)
