"""Controls: finite checks of the proofs with one number, one bit or one label changed, which must be false.

    cd lean
    lake build
    lake env python3 ../tools/controls.py [--jobs N] [GROUP]...      (default: one job, all groups)

A group is one of the primes q or the number of points of one of the larger graphs of new points.
For every changed check P, Lean's kernel proves `not P` by evaluation (`decide +kernel`); if P were
still true, Lean would report an error and the program would fail.

For every q the three numbers of the base graph are covered: w (largest red clique), c (largest induced
disjoint union of red cliques) and e (excess).  The searches that prove w, c and e are repeated with a
target that is one point smaller; then they find a solution and give `false`.  For the larger q only the
part of the search that contains a solution is repeated.  For q = 157 and 241 the smaller value of e is
refuted by an explicit set.
"""
import argparse
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / "lean"
W, C, E = "w one smaller", "c one smaller", "e one smaller"
BIT, DIGIT, CLASS, TWO = "one bit of the squares", "one digit of the map s", "classes of s, one point less", "two classes of s together"


def excess(q, parts, e):
    """The claim "at most e more points than parts" for a set of points in the neighbourhood of (inf,+): two points
    are joined exactly when they are in different parts.  The points are (x,+); None is the point (inf,-)."""
    H = ", ".join(f"((none,true),{i})" if x is None else f"((some {x},false),{i})" for i, part in enumerate(parts) for x in part)
    return (f"∀ H ∈ [([{H}] : List (W {q} × ℕ))], H.Nodup → (∀ u ∈ H, mat sq (none,false) u.1 = true) → "
            f"(∀ u ∈ H, ∀ v ∈ H, u ≠ v → mat sq u.1 v.1 = (u.2 != v.2)) → H.length ≤ {len(parts)} + {e}")


# group: (module, names to open, [(what is changed, the check)])
GROUPS = {
    61: ("Flip61", "Copies.Double Copies.Search Copies.Q61 Copies.Flip61", [
        (W, "run 61 sq 373 4 (startK 61 sq) = true"),
        (C, "run 61 sq 373 5 (start 61 sq) = true"),
        (E, "run 61 sq 373 4 (startE 61 sq) = true"),
        (BIT, "∀ k < 60, 2^k % 61 ≠ 0 ∧ (sq ^^^ 2^5).testBit (2^k % 61) = (k % 2 == 0)"),
        (DIGIT + ", 8 copies", "∀ u : W 61, sOf 8 (T8 ^^^ 2^20) (bar u) = -sOf 8 (T8 ^^^ 2^20) u"),
        (DIGIT + ", 9 copies", "∀ u : W 61, sOf 9 (T9 ^^^ 2^20) (bar u) = -sOf 9 (T9 ^^^ 2^20) u"),
        (DIGIT + ", 10 copies", "∀ u : W 61, sOf 10 (T10 ^^^ 2^20) (bar u) = -sOf 10 (T10 ^^^ 2^20) u"),
        (CLASS + ", 8 copies", "∀ j < 8, j ≠ 0 → run 61 sq 373 2 (C8.getD j 0) = true"),
        (CLASS + ", 9 copies", "∀ j < 9, j ≠ 0 → run 61 sq 373 2 (C9.getD j 0) = true"),
        (CLASS + ", 10 copies", "∀ j < 10, j ≠ 0 → run 61 sq 373 2 (C10.getD j 0) = true"),
        (TWO, "∀ j < 7, j ≠ 0 → run 61 sq 373 3 (C8.getD j 0 ||| C8.getD (j+1) 0) = true")]),
    157: ("Add157", "Copies.Double Copies.Search Copies.Bits Copies.New Copies.Q157", [
        (W, "run 157 sq 1019 6 (startK 157 sq) = true"),
        (C, "run 157 sq 1019 8 (start 157 sq) = true"),
        (E + ", an explicit set of 8 points in one part", excess(157, [[None, 0, 2, 72, 125, 131, 133, 151]], 6)),
        (BIT, "∀ k < 156, 5^k % 157 ≠ 0 ∧ (sq ^^^ 2^5).testBit (5^k % 157) = (k % 2 == 0)"),
        ("11 new points, red cliques ≤ 10", "noClique 13 (row 11 R157_10) 11 (2^11-1) = true"),
        ("11 new points, two with the same label not joined", "∀ a < 10, noClique 13 (corow 11 (R157_10 ^^^ 2^10)) 2 (inside 11 10 S157_10 a a) = true")]),
    241: ("Add241", "Copies.Double Copies.Search Copies.Bits Copies.New Copies.Q241", [
        (W, "run 241 sq 1453 6 (startK 241 sq) = true"),
        (C, "run 241 sq 1453 9 (start 241 sq) = true"),
        (E + ", an explicit set of 11 points in three parts", excess(241, [[9, 82, 120, 151, 194], [1, 169, 200], [0, 7, 210]], 7)),
        (BIT, "∀ k < 240, 7^k % 241 ≠ 0 ∧ (sq ^^^ 2^5).testBit (7^k % 241) = (k % 2 == 0)"),
        ("12 new points, red cliques ≤ 11", "noClique 13 (row 12 R241_9) 12 (2^12-1) = true"),
        ("50 new points, red cliques ≤ 11", "noClique 53 (row 50 R241_10) 12 (2^50-1) = true"),
        ("50 new points, red cliques with a common label ≤ 3", "∀ a < 10, noClique 53 (row 50 R241_10) 4 (S241_10.getD a 0) = true"),
        ("50 new points, blue cliques ≤ 1", "noClique 53 (corow 50 R241_10) 2 (2^50-1) = true"),
        ("88 new points, red cliques ≤ 11", "noClique 101 (row 88 R241_11) 12 (2^88-1) = true"),
        ("88 new points, red cliques with a common label ≤ 3", "∀ a < 11, noClique 101 (row 88 R241_11) 4 (S241_11.getD a 0) = true"),
        ("88 new points, blue cliques ≤ 2", "noClique 101 (corow 88 R241_11) 3 (2^88-1) = true")]),
    293: ("Q293", "Copies.Double Copies.Circle Copies.Spaced Copies.Q293", [
        (W, "piece 9 146 b nb 5 59 1 startK = true"),
        (C, "piece 9 146 b nb 10 143 1 startC = true"),
        (E, "xpiece 9 146 b nb 1 5 65 1 startX = true"),
        (BIT, "squares 293 292 = Nat.xor sq (2^7)")]),
    373: ("Q373", "Copies.Double Copies.Circle Copies.Spaced Copies.Q373", [
        (W, "piece 10 186 b nb 5 58 1 startK = true"),
        (C, "piece 10 186 b nb 11 171 1 startC = true"),
        (E, "xpiece 10 186 b nb 1 6 83 1 startX = true"),
        (BIT, "squares 373 372 = Nat.xor sq (2^7)")]),
    397: ("Q397", "Copies.Double Copies.Circle Copies.Spaced Copies.Q397", [
        (W, "piece 10 198 b nb 6 55 1 startK = true"),
        (C, "piece 10 198 b nb 10 223 1 startC = true"),
        (E, "xpiece 10 198 b nb 2 5 84 1 startX = true"),
        (BIT, "squares 397 396 = Nat.xor sq (2^7)")]),
    433: ("Q433", "Copies.Double Copies.Search Copies.Wheel Copies.Q433", [
        (W, "clique.cut 9 216 8 [] 97 1 = true"),
        (C, "(triangle 1).cut 9 216 9 [] 208 1 = true"),
        (C + " (points and pairs)", "pairs 433 sq 25 216 9 T2 9 81 63 1 = true"),
        (E, "(jobA 433 sq 25 216 9 T 0 6 3).cut 9 216 8 [] 62 1 = true"),
        (BIT, "∀ k < 432, 5^k % 433 ≠ 0 ∧ (sq ^^^ 2^3).testBit (5^k % 433) = (k % 2 == 0)"),
        ("one representative left out", "Reps 433 sq 25 216 T (reps.drop 1)"),
        (DIGIT, "∀ u : W 433, flipOf 24 (S ^^^ 2^16) (bar u) = -flipOf 24 (S ^^^ 2^16) u"),
        (CLASS, "∀ j < 24, j ≠ 0 → run 433 sq 2621 2 (C.getD j 0) = true"),
        (TWO, "∀ j < 23, j ≠ 0 → run 433 sq 2621 3 (C.getD j 0 ||| C.getD (j+1) 0) = true")]),
    461: ("Q461", "Copies.Double Copies.Search Copies.Wheel Copies.Q461", [
        (W, "clique.cut 9 230 8 [] 67 1 = true"),
        (C, "(triangle 62).cut 9 230 10 [] 124 1 = true"),
        (E, "(jobA 461 sq 4 230 9 T 0 6 13).cut 9 230 8 [] 106 1 = true"),
        (BIT, "∀ k < 460, 2^k % 461 ≠ 0 ∧ (sq ^^^ 2^3).testBit (2^k % 461) = (k % 2 == 0)"),
        ("one representative left out", "Reps 461 sq 4 230 T (reps.drop 1)"),
        (DIGIT, "∀ u : W 461, flipOf 15 (S ^^^ 2^16) (bar u) = -flipOf 15 (S ^^^ 2^16) u"),
        (CLASS, "∀ j < 15, j ≠ 0 → run 461 sq 2789 3 (C.getD j 0) = true"),
        (TWO, "∀ j < 14, j ≠ 0 → run 461 sq 2789 4 (C.getD j 0 ||| C.getD (j+1) 0) = true")]),
    733: ("Q733", "Copies.Double Copies.Search Copies.Wheel Copies.Q733", [
        (W, "clique.cut 10 366 8 [] 341 1 = true"),
        (C, "(triangle 58).cut 10 366 11 [] 71 1 = true"),
        (C + " (points and pairs)", "pairs 733 sq 36 366 10 T2 11 104 39 1 = true"),
        (E + ", three parts", "(jobA 733 sq 36 366 10 T 1 9 120).cut 10 366 10 [] 318 1 = true"),
        (BIT, "∀ k < 732, 6^k % 733 ≠ 0 ∧ (sq ^^^ 2^3).testBit (6^k % 733) = (k % 2 == 0)"),
        ("one representative left out", "Reps 733 sq 36 366 T (reps.drop 1)")]),
    797: ("Q797.Data", "Copies.Double Copies.Search Copies.Wheel Copies.Q797", [
        (W, "clique.cut 10 398 6 [] 2 1 = true"),
        (C, "(jobL 797 sq 4 398 10 T 10 17 102).cut 10 398 13 [] 258 1 = true"),
        (E + ", three parts", "(jobS 797 sq 4 398 10 T 2 10 14 91).cut 10 398 10 [] 87 1 = true"),
        (E + ", four parts", "(jobS 797 sq 4 398 10 T 3 10 15 91).cut 10 398 11 [] 209 1 = true"),
        (E + ", five parts", "(jobS 797 sq 4 398 10 T 4 10 16 4).cut 10 398 12 [] 128 1 = true"),
        (BIT, "∀ k < 796, 2^k % 797 ≠ 0 ∧ (sq ^^^ 2^3).testBit (2^k % 797) = (k % 2 == 0)"),
        ("one representative left out", "Reps 797 sq 4 398 T (reps.drop 1)"),
        ("one key of the representatives changed", "Reps 797 sq 4 398 (T ^^^ 2^88) reps"),
        ("one representative of the pairs left out", "Reps2 797 sq 4 398 T2 (reps2.drop 1)")]),
    821: ("Q821", "Copies.Double Copies.Search Copies.Wheel Copies.Q821", [
        (W, "clique.cut 10 410 9 [] 224 1 = true"),
        (C, "(triangle 31).cut 10 410 12 [] 241 1 = true"),
        (E + ", two parts", "(jobA 821 sq 4 410 10 T 0 6 17).cut 10 410 9 [] 328 1 = true"),
        (E + ", three parts", "(jobA 821 sq 4 410 10 T 1 9 17).cut 10 410 10 [] 383 1 = true"),
        (E + ", four parts", "(jobA 821 sq 4 410 10 T 2 11 60).cut 10 410 11 [] 68 1 = true"),
        (BIT, "∀ k < 820, 2^k % 821 ≠ 0 ∧ (sq ^^^ 2^3).testBit (2^k % 821) = (k % 2 == 0)"),
        ("one representative left out", "Reps 821 sq 4 410 T (reps.drop 1)")]
        + [x for m, u in ((15, 27), (16, 28), (17, 29), (18, 30)) for x in (
            (f"{DIGIT}, {m} copies", f"∀ u : W 821, flipOf {m} (S{u} ^^^ 2^16) (bar u) = -flipOf {m} (S{u} ^^^ 2^16) u"),
            (f"{CLASS}, {m} copies", f"∀ j < {m}, j ≠ 0 → run 821 sq 4957 4 (C{u}.getD j 0) = true"))]
        + [(TWO, "∀ j < 14, j ≠ 0 → run 821 sq 4957 5 (C27.getD j 0 ||| C27.getD (j+1) 0) = true")]),
    953: ("Q953", "Copies.Double Copies.Search Copies.Wheel Copies.Q953", [
        (W, "clique.cut 10 476 8 [] 337 1 = true"),
        (C, "(triangle 164).cut 10 476 13 [] 450 1 = true"),
        (C + " (points and pairs)", "pairs 953 sq 9 476 10 T2 13 232 16 1 = true"),
        (E + ", three parts", "(jobA 953 sq 9 476 10 T 1 10 13).cut 10 476 11 [] 306 1 = true"),
        (E + ", four parts", "(jobA 953 sq 9 476 10 T 2 12 39).cut 10 476 12 [] 78 1 = true"),
        (BIT, "∀ k < 952, 3^k % 953 ≠ 0 ∧ (sq ^^^ 2^3).testBit (3^k % 953) = (k % 2 == 0)"),
        ("one representative left out", "Reps 953 sq 9 476 T (reps.drop 1)")]),
    1277: ("Q1277.Data", "Copies.Double Copies.Search Copies.Wheel Copies.Q1277", [
        (W, "clique.cut 11 638 8 [] 5 1 = true"),
        (C, "(jobL 1277 sq 4 638 11 T 12 18 305).cut 11 638 14 [] 491 1 = true"),
        (E + ", three parts", "(jobS 1277 sq 4 638 11 T 2 12 16 305).cut 11 638 12 [] 382 1 = true"),
        (E + ", four parts", "(jobS 1277 sq 4 638 11 T 3 12 17 52).cut 11 638 13 [] 309 1 = true"),
        (BIT, "∀ k < 1276, 2^k % 1277 ≠ 0 ∧ (sq ^^^ 2^3).testBit (2^k % 1277) = (k % 2 == 0)"),
        ("one representative left out", "Reps 1277 sq 4 638 T (reps.drop 1)"),
        ("one key of the representatives changed", "Reps 1277 sq 4 638 (T ^^^ 2^112) reps"),
        ("one representative of the pairs left out", "Reps2 1277 sq 4 638 T2 (reps2.drop 1)")]),
    1361: ("Q1361.Data", "Copies.Double Copies.Search Copies.Wheel Copies.Q1361", [
        (W, "clique.cut 11 680 9 [] 78 1 = true"),
        (C, "(jobL 1361 sq 9 680 11 T 13 17 91).cut 11 680 13 [] 654 1 = true"),
        (C + " (points and pairs)", "(pair 92).cutY 11 680 13 [] 47 1 = true"),
        (E + ", three parts", "(jobS 1361 sq 9 680 11 T 2 13 15 120).cut 11 680 11 [] 334 1 = true"),
        (E + ", four parts", "(jobS 1361 sq 9 680 11 T 3 13 16 208).cut 11 680 12 [] 381 1 = true"),
        (BIT, "∀ k < 1360, 3^k % 1361 ≠ 0 ∧ (sq ^^^ 2^3).testBit (3^k % 1361) = (k % 2 == 0)"),
        ("one representative left out", "Reps 1361 sq 9 680 T (reps.drop 1)"),
        ("one key of the representatives changed", "Reps 1361 sq 9 680 (T ^^^ 2^40) reps"),
        ("one representative of the pairs left out", "Reps2 1361 sq 9 680 T2 (reps2.drop 1)")]),
}

# Graphs of new points with a cyclic symmetry.  number of points: (the points where the search for red
# and for blue cliques finds a solution, an orbit, its labels without one of them, as bits)
RINGS = {65: (0, 3, 1, 1 << 1), 112: (2, 5, 2, 1 << 0), 150: (3, 7, 2, 1 << 1), 224: (1, 7, 0, 1 << 1),
         399: (2, 8, 0, 1 << 18), 513: (9, 10, 0, 1 << 14), 567: (9, 0, 0, 1 << 2)}


def ring(N):
    red, blue, orbit, labels = RINGS[N]
    R = f"Ring{N:03d}"
    text = (LEAN / "RamseyCopies" / f"{R}.lean").read_text(encoding="utf-8")
    b, k, r, m, d, c, f = map(int, re.search(r"conditions : New (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) ", text).groups())
    rows = f"(fun o => cond (Nat.beq o 1) (Nat.xor ({R}.B o) (2^({b}*7))) ({R}.B o))"
    few = f"(fun o => cond (Nat.beq o {orbit}) {labels} ({R}.P o))"
    ones = f"(2^{b}-1)"
    names = f"names {m} {k} {r} {ones} {few}"
    return R, "Copies.Colour Copies.Rings", [
        (f"red cliques ≤ {c - 1}", f"{R}.red {c - 1} ({R}.redTop {red}) = true"),
        (f"blue cliques ≤ {f - 1}", f"{R}.blue {f - 1} ({R}.blueTop {blue}) = true"),
        (f"red cliques with a common label ≤ {d - 1}", f"∀ a < {m}, {R}.red {d} (owners {b} {k} {r} {N} {R}.P (a*31)) = true"),
        ("one bit of a row (then the matrix is not symmetric)", f"∀ o < {k}, ∀ u < {N}, hit {b} {k} {r} {rows} o u = hit {b} {k} {r} {rows} u o"),
        ("one label of an orbit left out (blue cliques with fewer labels than points)",
         f"∀ o < {k}, hunt (2^({b}*{N})) ({ones}*{ones}) {N} {f} (corow {b} {k} {N} {ones} {R}.B) ({names}) (pick {b} {m} {k} {r} {N} {few}) "
         f"{f - 1} 1 ({R}.blueTop o) ({names} (o*{ones})) ({names} (o*{ones})) = true")]


def run(group):
    module, names, checks = ring(group) if group in RINGS else GROUPS[group]
    text = (f"import RamseyCopies.{module}\nset_option maxRecDepth 20000\nopen Copies {names}\n"
            + "".join(f"example : ¬({check}) := by decide +kernel\n" for _, check in checks))
    start = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "Controls.lean"
        file.write_text(text, encoding="utf-8")
        r = subprocess.run(["lean", str(file)], cwd=LEAN, capture_output=True, text=True)
    ok = r.returncode == 0 and not r.stdout.strip()
    lines = [f"{'new points' if group in RINGS else 'q'} = {group}: {len(checks)} changed checks, "
             + ("all false" if ok else "NOT ALL FALSE") + f"; {time.time() - start:.0f} s"]
    lines += [f"    {name}" for name, _ in checks]
    if not ok:
        lines.append((r.stdout + r.stderr)[:3000])
    print("\n".join(lines), flush=True)
    return ok


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("group", type=int, nargs="*")
    args = ap.parse_args()
    with ThreadPoolExecutor(args.jobs) as pool:
        good = list(pool.map(run, args.group or [*GROUPS, *RINGS]))
    print(f"{len(good)} groups: " + ("every changed check is false" if all(good) else "SOME CONTROL IS WRONG"))
    sys.exit(not all(good))
