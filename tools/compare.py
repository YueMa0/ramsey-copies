"""Compare the graphs of the Lean theorems, printed by Lean itself, with the matrices of graph.py.

    cd lean
    lake build RamseyCopies RamseyCopies.Print
    lake env python3 ../tools/compare.py [--jobs N] [K S]...      (default: one job, all graphs)

For every graph, Lean first checks that the printed graph is the one in a theorem of the package,
which says that it has no K pairwise joined and no S pairwise unjoined points.  Then it prints rows
of the adjacency matrix, always with all columns:

    all rows, if the graph has at most 9000 points;
    otherwise the first 16 rows, every 101st row, the rows of all new points and, in a graph with a
    map s, the row of one point of each antipodal pair in copy 1; these rows show every value of s.

Control: when one pair is changed in the matrix of graph.py, two entries must differ.
For the eleven graphs with "step" in graph.py the Lean proof uses an inequality between Ramsey numbers
and no explicit graph, so there is nothing to compare.
"""
import argparse
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
from graph import GRAPHS, Graph

LEAN = Path(__file__).resolve().parent.parent / "lean"
HEAD = """import RamseyCopies.{module}
import RamseyCopies.Print
set_option maxRecDepth 20000
open Copies Copies.Double Copies.Bits Copies.Rings

example : RamseyIncrement.IsRamseyFree ({graph}) {K} {S} := {theorem}
#eval Print.printRows ({graph}) ({points}) {choice}
"""


def in_lean(K, S, g):
    """The module, the graph, the list of its points, and the theorem about it."""
    q, m, Q = g.q, g.m, f"Q{g.q}"
    base = f"(base {q} {Q}.sq)"
    if g.extra == "map":
        if q == 61:
            module, s, odd, theorem = "Flip61", f"Flip61.sOf {m} Flip61.T{m}", f"Flip61.table{m}.odd", f"Flip61.graph{S}"
        else:
            u = S if q == 821 else ""
            module, s, odd, theorem = Q, f"flipOf {m} {Q}.S{u}", f"{Q}.table{u}.odd", f"{Q}.graph{u}"
        return module, f"shifted (antipodal {Q}.facts) ({s}) {odd}", f"Print.kept ({s})", theorem
    if not g.labels:
        theorem = "Q157.graph" if q == 157 else f"{Q}.graph {m} (by decide)"
        return Q, f"copies {base} {m}", f"Print.points {q} {m}", theorem
    N = len(g.labels)
    points = f"Print.withNew {q} {m} {N}"
    if q < 293:             # the rows of the new points are the bits of one number
        theorem = "New.graph157" if q == 157 else f"New.graph{m}"
        return f"Add{q}", f"added {base} (labels {m} New.S{q}_{m}) (graphOf {N} New.R{q}_{m})", points, theorem
    if g.extra != "new":    # pairwise joined
        module = Q if q == 1277 else f"Add{q}"
        return module, f"added {base} {Q}.tag (⊤ : SimpleGraph (Fin {N}))", points, f"{Q}.graph{S}"
    R = f"Ring{N:03d}"      # one row for each orbit of the cyclic symmetry
    text = (LEAN / "RamseyCopies" / f"{R}.lean").read_text(encoding="utf-8")
    b, k, r, m0 = re.search(r"conditions : New (\d+) (\d+) (\d+) (\d+) ", text).groups()
    graph = f"added {base} (tags {m} {m0} {k} {r} {R}.P) (ring {b} {k} {r} {R}.B)"
    return "More397" if N > 224 else f"Add{q}", graph, points, f"{Q}.ring_graph {R}.conditions {m} (by decide) (by decide)"


def choose(g):
    """The numbers of the rows that are printed, and the same choice for Lean."""
    if g.size <= 9000:
        return np.arange(g.size), "fun _ => true"
    new = g.size - len(g.labels or [])
    a, b = np.searchsorted(g.points[:, 0], [1, 2]) if g.s is not None else (0, 0)
    i = np.arange(g.size)
    rows = i[(i < 16) | (i % 101 == 0) | (i >= new) | (a <= i) & (i < b) & ((i - a) % 2 == 0)]
    return rows, f"fun i => i < 16 || i % 101 == 0 || {new} ≤ i || ({a} ≤ i && i < {b} && (i - {a}) % 2 == 0)"


def compare(K, S):
    g = Graph(K, S)
    if g.old:
        print(f"R({K},{S}): no explicit graph in Lean, not compared", flush=True)
        return True
    module, graph, points, theorem = in_lean(K, S, g)
    rows, choice = choose(g)
    start = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "Rows.lean"
        file.write_text(HEAD.format(module=module, graph=graph, K=K, S=S, theorem=theorem, points=points,
                                    choice=choice), encoding="utf-8")
        r = subprocess.run(["lean", str(file)], cwd=LEAN, capture_output=True)
    lines = r.stdout.split()
    if r.returncode or len(lines) != len(rows) or any(len(x) != g.size for x in lines):
        print(f"R({K},{S}): FAILED\n" + (r.stdout[:1500] + r.stderr[:500]).decode())
        return False
    printed = np.frombuffer(b"".join(lines), np.uint8).reshape(len(rows), g.size) - 48
    matrix = g.rows(rows)
    differ = int((printed != matrix).sum())
    matrix[3, 9] ^= 1
    matrix[9, 3] ^= 1
    control = int((printed != matrix).sum())
    ok = printed.max() == 1 and differ == 0 and control == 2 and rows[9] == 9
    print(f"R({K},{S}): {'' if ok else 'WRONG '}{len(rows)} of {g.size} rows, {printed.size} entries, {differ} differ, "
          f"with one pair changed {control} differ; {time.time() - start:.0f} s", flush=True)
    return ok


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("numbers", type=int, nargs="*")
    args = ap.parse_args()
    cells = list(zip(args.numbers[::2], args.numbers[1::2])) or list(GRAPHS)
    with ThreadPoolExecutor(args.jobs) as pool:
        good = list(pool.map(lambda cell: compare(*cell), cells))
    compared = sum(GRAPHS[cell][3] != "step" for cell in cells)
    print(f"{compared} of {len(cells)} graphs compared: " + ("no difference" if all(good) else "NOT ALL IDENTICAL"))
    sys.exit(not all(good))
