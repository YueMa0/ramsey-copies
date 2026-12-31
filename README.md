# 58 Ramsey lower bounds from copies of doubled Paley graphs

This repository contains 58 lower bounds for two-colour Ramsey numbers, from R(9,13) ≥ 975 to R(21,27) ≥ 38241, and a proof of all of them in Lean 4 with Mathlib. They come from one lemma about m copies of a graph, applied to fourteen graphs, and from two improvements of this lemma; eleven of them need a known one-step rule in addition. They have not been peer reviewed.

Below, two points of a graph are either joined (red) or unjoined (blue). A graph on N points without k pairwise joined and without s pairwise unjoined points shows that R(k,s) ≥ N+1.

## The bounds

All graphs are built from copies of a base graph G(q) with 2(q+1) points. The last column names the lemma: the copy lemma alone, lemma A (new points), lemma B (changed antipodal pairs), or the one-step rule.

| Bound | Points | q | Copies | Construction |
|---|---|---|---|---|
| R(9,13) ≥ 975 | 974 | 61 | 8 | B, 18 points left out |
| R(9,14) ≥ 1113 | 1112 | 61 | 9 | B, 4 points left out |
| R(9,15) ≥ 1241 | 1240 | 61 | 10 | B |
| R(12,17) ≥ 2845 | 2844 | 157 | 9 | copies |
| R(12,18) ≥ 3172 | 3171 | 157 | 10 | A, 11 new points |
| R(13,17) ≥ 3873 | 3872 | 241 | 8 | copies |
| R(13,18) ≥ 4369 | 4368 | 241 | 9 | A, 12 new points |
| R(13,19) ≥ 4891 | 4890 | 241 | 10 | A, 50 new points |
| R(13,20) ≥ 5413 | 5412 | 241 | 11 | A, 88 new points |
| R(14,17) ≥ 3905 | 3904 | 241 | 8 | one step from R(13,17) |
| R(14,18) ≥ 4403 | 4402 | 241 | 9 | one step from R(13,18) |
| R(14,19) ≥ 4927 | 4926 | 241 | 10 | one step from R(13,19) |
| R(14,20) ≥ 5451 | 5450 | 241 | 11 | one step from R(13,20) |
| R(15,19) ≥ 5881 | 5880 | 293 | 10 | copies |
| R(15,21) ≥ 8757 | 8756 | 397 | 11 | copies |
| R(15,22) ≥ 9567 | 9566 | 397 | 12 | A, 14 new points |
| R(15,23) ≥ 10414 | 10413 | 397 | 13 | A, 65 new points |
| R(15,24) ≥ 11257 | 11256 | 397 | 14 | A, 112 new points |
| R(15,25) ≥ 12091 | 12090 | 397 | 15 | A, 150 new points |
| R(15,26) ≥ 12961 | 12960 | 397 | 16 | A, 224 new points |
| R(15,29) ≥ 15524 | 15523 | 397 | 19 | A, 399 new points |
| R(15,30) ≥ 16434 | 16433 | 397 | 20 | A, 513 new points |
| R(15,31) ≥ 17284 | 17283 | 397 | 21 | A, 567 new points |
| R(15,32) ≥ 18080 | 18079 | 397 | 22 | A, 567 new points |
| R(15,33) ≥ 18876 | 18875 | 397 | 23 | A, 567 new points |
| R(15,34) ≥ 19672 | 19671 | 397 | 24 | A, 567 new points |
| R(15,35) ≥ 20503 | 20502 | 433 | 24 | B, 330 points left out |
| R(16,19) ≥ 6733 | 6732 | 373 | 9 | copies |
| R(16,26) ≥ 13477 | 13476 | 461 | 15 | B, 384 points left out |
| R(17,25) ≥ 19085 | 19084 | 733 | 13 | copies |
| R(17,26) ≥ 20569 | 20568 | 733 | 14 | A, 16 new points |
| R(17,27) ≥ 22086 | 22085 | 733 | 15 | A, 65 new points |
| R(17,28) ≥ 23601 | 23600 | 733 | 16 | A, 112 new points |
| R(17,29) ≥ 25107 | 25106 | 733 | 17 | A, 150 new points |
| R(17,30) ≥ 26649 | 26648 | 733 | 18 | A, 224 new points |
| R(18,25) ≥ 19133 | 19132 | 733 | 13 | one step from R(17,25) |
| R(18,26) ≥ 20619 | 20618 | 733 | 14 | one step from R(17,26) |
| R(18,27) ≥ 23883 | 23882 | 821 | 15 | B, 778 points left out |
| R(18,28) ≥ 25577 | 25576 | 821 | 16 | B, 728 points left out |
| R(18,29) ≥ 27277 | 27276 | 821 | 17 | B, 672 points left out |
| R(18,30) ≥ 28975 | 28974 | 821 | 18 | B, 618 points left out |
| R(19,24) ≥ 19153 | 19152 | 797 | 12 | copies |
| R(19,25) ≥ 22897 | 22896 | 953 | 12 | copies |
| R(19,26) ≥ 24823 | 24822 | 953 | 13 | A, 18 new points |
| R(19,27) ≥ 38137 | 38136 | 1361 | 14 | copies |
| R(19,28) ≥ 40879 | 40878 | 1361 | 15 | A, 18 new points |
| R(19,29) ≥ 43650 | 43649 | 1361 | 16 | A, 65 new points |
| R(19,30) ≥ 46421 | 46420 | 1361 | 17 | A, 112 new points |
| R(19,31) ≥ 49183 | 49182 | 1361 | 18 | A, 150 new points |
| R(19,32) ≥ 51981 | 51980 | 1361 | 19 | A, 224 new points |
| R(19,33) ≥ 54705 | 54704 | 1361 | 20 | A, 224 new points |
| R(20,25) ≥ 28117 | 28116 | 1277 | 11 | copies |
| R(20,26) ≥ 30692 | 30691 | 1277 | 12 | A, 19 new points |
| R(20,27) ≥ 38189 | 38188 | 1361 | 14 | one step from R(19,27) |
| R(20,28) ≥ 40933 | 40932 | 1361 | 15 | one step from R(19,28) |
| R(20,29) ≥ 43706 | 43705 | 1361 | 16 | one step from R(19,29) |
| R(20,30) ≥ 46479 | 46478 | 1361 | 17 | one step from R(19,30) |
| R(21,27) ≥ 38241 | 38240 | 1361 | 14 | one step from R(20,27) |

Nine of these bounds are below other public values (as of 31 December 2026). W. Mitchell's record of 29 December 2026, *Lower bounds for 36 two-colour Ramsey numbers from determinant graphs* ([doi:10.5281/zenodo.25743273](https://doi.org/10.5281/zenodo.25743273)), gives R(19,25) ≥ 27931. With the [one-step rule](#one-step), its bounds for (16,25), (17,24) and (19,25) also give more than the table does for (16,26), (17,25), (17,26), (17,27), (18,25), (18,26), (19,24) and (19,26).

The package also proves bounds for all larger numbers m of copies:

- R(9, m+5) ≥ 124m + 1 for m ≥ 10
- R(12, m+8) ≥ 316m + 12 for m ≥ 10
- R(13, m+9) ≥ 484m + 89 for m ≥ 11
- R(15, m+9) ≥ 588m + 1 for m ≥ 10
- R(15, m+10) ≥ 796m + 568 for m ≥ 21
- R(16, m+10) ≥ 748m + 1 for m ≥ 9
- R(17, m+12) ≥ 1468m + 1 for m ≥ 13
- R(19, m+12) ≥ 1596m + 1 for m ≥ 9
- R(19, m+13) ≥ 1908m + 1 for m ≥ 12
- R(19, m+13) ≥ 2724m + 1 for m ≥ 14
- R(20, m+14) ≥ 2556m + 1 for m ≥ 11

## The construction

### The base graph G(q)

Let q be a prime with q ≡ 1 (mod 4). The points of G(q) are the nonzero vectors of F_q², where two vectors count as the same point if they differ by a nonzero square factor. Two points are joined if the determinant of their vectors is a nonzero square. This is the doubled Paley graph of Shearer and Mathon. In addition we join the two points x and x̄ that lie on the same line; we call them antipodal. Every other point is joined to exactly one of x and x̄.

Four numbers of the base graph matter:

- w, the largest number of pairwise joined points;
- c, the largest number of points in an induced disjoint union of cliques;
- F, the largest number of points in an induced complete multipartite graph (a set of pairwise unjoined points counts as one part);
- e, the largest value of |H| − p(H), where H is an induced complete multipartite graph inside the neighbourhood of a point x, and p(H) is the number of its parts. In lemma B only the sets H without x̄ count; we write e′ for this number.

| q | Points | w | c | F | e |
|---|---|---|---|---|---|
| 61 | 124 | 6 | 8 | 12 | e′ = 4 |
| 157 | 316 | 8 | 11 | 16 | 7 |
| 241 | 484 | 8 | 12 | 16 | 8 |
| 293 | 588 | 9 | 14 | 18 | 8 |
| 373 | 748 | 9 | 15 | 18 | 9 |
| 397 | 796 | 10 | 14 | 20 | 9 |
| 433 | 868 | 12 | 14 | 24 | e′ = 10 |
| 461 | 924 | 12 | 15 | 24 | e′ = 10 |
| 733 | 1468 | 12 | 16 | 24 | 11 |
| 797 | 1596 | 10 | 18 | 20 | 11 |
| 821 | 1644 | 13 | 17 | 26 | e′ = 11 |
| 953 | 1908 | 12 | 18 | 24 | 12 |
| 1277 | 2556 | 12 | 19 | 24 | 13 |
| 1361 | 2724 | 13 | 18 | 26 | 12 |

The proofs need these values as upper bounds, and this is what is proved in Lean. For w, c and e it is done by exhaustive searches that Lean's kernel evaluates, after a reduction by the symmetries of G(q) that is proved too. For q = 797, 1277 and 1361 the searches for c and e (for e after joined and unjoined pairs have been exchanged) begin with a largest clique and bound the size of the others: two cliques without a joined pair between them have at most w points together, because they become one clique when the points of one of them are replaced by their antipodal points. F = 2w follows from the values of w and c.

### The copy lemma

Let G be any graph on n points, with the numbers c, F and e defined as above. Take m copies of G. Two points of the same copy are joined as in G. Points (a,x) and (b,y) of different copies a ≠ b are joined if x ≠ y and x, y are unjoined in G.

**Lemma.** This graph on mn points has no c+1 pairwise joined and no max(F, m+e)+1 pairwise unjoined points. So R(c+1, max(F, m+e)+1) ≥ mn+1.

*Idea of the proof.* Pairwise joined points lie over distinct points of G. In one copy they form a clique of G, and between two copies they are unjoined in G. So they form an induced disjoint union of cliques in G, and there are at most c of them.

Let B be a set of pairwise unjoined points. The points of B in one copy are pairwise unjoined in G; points in different copies are equal or joined in G. If no point of G occurs twice, B is an induced complete multipartite graph in G and has at most F points. Now suppose that a point x of G occurs twice, that is, in two copies. Then every other point of G that occurs in B is joined to x, and a copy in which x occurs contains nothing else of B; the same holds for every other point that occurs twice. Let p be the number of the remaining copies with points of B. Their points form an induced complete multipartite graph H with p parts in the neighbourhood of x. So |B| ≤ (m−p) + |H| ≤ (m−p) + (p+e) = m+e.

### Lemma A: new points

Now let every point x of G have an antipodal point x̄ as above: x and x̄ are joined, and every other point is joined to exactly one of them. Add a set N of new points with a graph on it, and give every new point one or two labels among the m copies. A new point is joined to all points of the copies in its labels and to no other old point. Suppose that

1. at most c−w pairwise joined new points have a common label, and at most c new points are pairwise joined;
2. any set of pairwise unjoined new points has at most f points, and at most as many points as there are labels on them.

**Lemma A.** Then R(c+1, max(F+f, m+e)+1) ≥ mn + |N| + 1.

*Idea of the proof.* A set of pairwise joined points in two copies has at most w points: replace its points in one of the copies by their antipodal points, and it becomes a clique of G. If a set of pairwise joined points contains old and new points, the old ones lie in copies that are labels of all the new ones, so in at most two copies; this gives at most w + (c−w) points. A set of pairwise unjoined points with b new points, carrying l ≥ b labels, has its old points in the other m−l copies. If a point of G occurs twice there are at most (m−l) + e + b ≤ m+e points, otherwise at most F+f.

The new points used here are pairwise joined (11, 12, 14, 16, 18 or 19 points, the point v with the label v mod m), or they are one of the nine graphs in [data/](data) with 50 to 567 points. The nine graphs were found by a computer search with a prescribed cyclic symmetry.

### Lemma B: joining antipodal pairs of different copies

In the m copies, (a,x) and (b,x̄) are unjoined for a ≠ b. Let s be a map from the points of G to the integers modulo m with s(x̄) = −s(x). Join (a,x) and (b,x̄) if s(x) = b−a ≠ 0, and leave out the points (0,x) with s(x) = 0; let z be their number. Let δ be the largest number of pairwise joined points in a set {x : s(x) = j} with j ≠ 0, and i the largest number of pairwise unjoined points of G (i = w for G(q)).

**Lemma B.** Then R(max(c, w+δ)+1, max(F, m+max(e′, i−2))+1) ≥ mn − z + 1.

*Idea of the proof.* A set of pairwise joined points that contains a new joined pair (a,x), (b,x̄) lies in the two copies a and b. Replace its points in the copy b by their antipodal points: they form a clique of G together with those in the copy a, and the points that occur twice lie in the class s = b−a. This gives at most w+δ points. For pairwise unjoined points, the proof of the copy lemma changes only if x occurs twice and x̄ occurs too. Then all other points lie in the copy of x̄; there are at most i of them together with x̄, and x occurs in at most m−2 copies.

The point of the change is that e′ can be smaller than e, so that one more copy fits; δ is at most c−w here. The maps s are in [data/](data); they were found by a computer search too.

### One step

R(k+1,s) ≥ R(k,s) + 2s − 2 for s ≥ 5, a theorem of Xu, Shao and Radziszowski. It gives the eleven bounds with "one step" in the table; R(21,27) comes from R(20,27), which is one of them.

## The files

- [lean/](lean): the Lean package. [Results.lean](lean/RamseyCopies/Results.lean) contains the 58 bounds, [Plain.lean](lean/RamseyCopies/Plain.lean) the three lemmas. [Print.lean](lean/RamseyCopies/Print.lean) prints rows of the graphs; no theorem depends on it.
- [data/](data): the maps s, the graphs on the new points with their labels, and three sets of 8, 12 and 13 pairwise unjoined points for the one-step graphs. The first lines of every file explain it.
- [tools/graph.py](tools/graph.py) builds the adjacency matrix of any of the 58 graphs from the definitions and data/, without Lean. `python3 tools/graph.py 9 13 graph.txt` writes a graph as rows of 0 and 1. The definitions, with the order of the points, are in the first lines of the program.
- [verify.sh](verify.sh) and the other programs in [tools/](tools) are explained below.

Every bound is stated twice in Results.lean, for example

```lean
theorem ramsey_15_35 : 20503 ≤ ramseyNumber 15 35

theorem plain_15_35 : ∃ G : SimpleGraph (Fin 20502),
    (∀ t : Finset (Fin 20502), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 20502), t.card = 35 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y)
```

where `ramseyNumber` is Tatarevic's definition in [RamseyNumber.lean](lean/RamseyIncrement/RamseyNumber.lean). In Plain.lean the three lemmas `plain_copies`, `plain_added` and `plain_flipped` are stated for an arbitrary finite graph, with nothing but `Finset`, `Fin` and `SimpleGraph.Adj`.

## How to check

The package is for Lean 4.35.0 with Mathlib; you need [elan](https://github.com/leanprover/elan). To check only the proofs:

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the axioms of the 116 theorems and the three lemmas; they are propext, Classical.choice and Quot.sound. There is no `sorry` and no `native_decide`. The compilation takes many hours of CPU time; the times are given below.

`sh verify.sh DIR`, with an empty directory DIR for temporary files, does everything; it needs Python 3.10 or later with numpy:

1. builds the 58 graphs from their definitions with tools/graph.py and tests the data, the number of points and the symmetry of the matrices;
2. looks for `sorry`, `axiom`, `native_decide` and similar words in the Lean files;
3. compiles the package from source;
4. prints the axioms of the 119 theorems;
5. controls: Lean proves for 147 checks of the proofs that they are false after a small change. The changes are a bound for w, c or e that is one smaller, for every q, or one bit, one digit, one label or one entry of a list in the data;
6. compares the 47 graphs of the Lean theorems, printed by Lean, with those of tools/graph.py, bit by bit: all rows of the twelve with at most 9000 points; for the other 35 the first 16 rows, every 101st row, the rows of all new points and, for lemma B, the row of one point of each antipodal pair in copy 1. When one pair of points is changed in the matrix, two entries must differ;
7. exports the theorems with leanexport and checks them with nanoda, a type checker that does not use Lean's kernel. After one bit has been changed in the list of the squares modulo q, nanoda must reject the proof.

On an Apple M4, compiling everything (step 3) takes about 17 hours in one thread; the times of the modules add up to 9.2 hours for q = 1361, 3.5 hours for q = 1277 and 4.4 hours for the rest. It was done in two parts, with four processes at a time for most of it, and took about 4 hours and 15 minutes in all. With JOBS=4 and the package already compiled, steps 1 to 6 took 7 minutes, almost all of it for step 6.

Step 7 takes about 20 hours of CPU time: 13.1 hours for q = 1361, 4.7 hours for q = 1277 and 2.6 hours for the other twelve values of q together. With JOBS=4 the check of q = 1361 took 3.3 hours and that of q = 1277 1.2 hours, each with four threads. Among the others q = 953 takes longest, 60 minutes in one thread.

A Lean process needs up to 2 GB of memory besides the library files, which all processes share. nanoda needs less than 1 GB for each of the twelve smaller values of q and, with four threads, 2.0 GB for q = 1277 and 2.8 GB for q = 1361. `LEAN_NUM_THREADS=4 lake build` compiles at most four modules at the same time and so limits the memory.

JOBS is the number of processes, or of threads for the two long checks in step 7, at the same time (default 1). `FRESH=no` keeps the modules that are already compiled. `KERNELS=short` leaves out q = 1277 and q = 1361 in step 7, and `KERNELS=no` leaves out the whole step. The programs in tools/ can also be run alone, for a part of the graphs or for some values of q; their first lines say how.

## What has not been checked

- Only 12 of the 58 finished graphs were also searched for forbidden sets by programs that read only the matrix and, in some cases, a list of symmetries or a division of the points into blocks: (9,13), (9,14), (9,15), (12,17), (12,18), (13,17), (13,18), (13,19), (13,20), (15,19), (15,21) and (16,19). These programs are not in this repository. They verify on the matrix whatever they use of its structure; for (9,13) and (9,14) the search for unjoined points uses no symmetry at all. The matrices are the same as those of tools/graph.py, and so as the graphs in Lean. The other 46 graphs have not been searched as a whole; for these there is only the proof.
- For the 35 graphs with more than 9000 points that are compared with Lean, step 6 looks at a part of the rows only.
- For the eleven bounds by one step, (14,17), (14,18), (14,19), (14,20), (18,25), (18,26), (20,27), (20,28), (20,29), (20,30) and (21,27), the Lean proof uses the inequality between the Ramsey numbers. tools/graph.py builds a graph by the same construction, but this graph is not compared with Lean.
- The package was compiled in two parts and not in one run from the beginning. lake reports that all compiled modules are up to date with the sources.
- The proofs have not been read by anyone outside this project.

## Credits

- The base graphs without the antipodal pairs are due to Shearer (J. Combin. Theory A 42, 1986) and Mathon (J. Combin. Theory B 42, 1987). For m = 2, the m copies are the double cover of the two-graph of G, which is classical.
- Closest to the copy lemma, as far as we know, are the ordered label lifts that were made public in December 2026: by J. A. Liu ([jamesal1/ramsey_records](https://github.com/jamesal1/ramsey_records)), by P. Vachharajani ([doi:10.5281/zenodo.25695017](https://doi.org/10.5281/zenodo.25695017)) and by C. Hamilton (*Copy-Lift Lower Bounds*, [doi:10.5281/zenodo.25574630](https://doi.org/10.5281/zenodo.25574630)). Applied to m unjoined points, as W. Mitchell did at [ramseygraphs.org](https://www.ramseygraphs.org), they have the same effect, that every further copy adds only one to the largest number of pairwise unjoined points; but the rule between two copies is a different one.
- Constructions with a fixed number of copies of an arbitrary graph: Xu, Xie, Exoo and Radziszowski (Electronic J. Combin. 11, 2004, #R35), B. Jang ([doi:10.5281/zenodo.24128875](https://doi.org/10.5281/zenodo.24128875)) and C. J. Beisel (*Which n-copy constructions are possible?*, draft, [ramseygraphs.org/writeups](https://www.ramseygraphs.org/writeups)).
- The one-step rule is due to Xu, Shao and Radziszowski (2011).
- **Milos Tatarevic** ([arXiv:2608.06531](https://arxiv.org/abs/2608.06531)): the Lean modules in lean/RamseyIncrement, among them the definition of `ramseyNumber` and the proof of the one-step rule.
- **Author**: Yue Ma. The work was done with AI systems: the constructions, the programs and the Lean proofs were made with Claude (Anthropic), used through Claude Code, and build on earlier work in the same project with OpenAI's Codex. Yue Ma directed the project and decides what is published.

## License

MIT; see [LICENSE](LICENSE).
