"""Check the final theorems with nanoda, a type checker that is independent of Lean's own kernel.

    cd lean
    lake build
    lake env python3 ../tools/kernels.py [--jobs N] [--dir DIR] [--skip-large] [q]...

Without a list of q all fourteen values are checked, with --skip-large all but the two longest, q = 1277
and 1361 (README.md says how long they take).

For every q the theorems of Results.lean that use the base graph G(q) are exported with leanexport,
together with everything they depend on, and nanoda checks the export.  The bounds are read from the
statements that nanoda prints.  Control: one bit of the list of the squares modulo q is changed in the
export; the type checker of nanoda must then reject it.
The theorems for all large numbers of copies are included, and with q = 61 the three general lemmas.

leanexport and nanoda_bin come with the Lean toolchain; `lake env` puts them on the PATH.  The variables
LEANEXPORT and NANODA can name other copies.
DIR (default: lean/.lake/kernels) holds one export of up to 120 MB for each q that is being checked.
With --jobs N (default 1), the two longest checks run first, one after the other, each with N threads of
nanoda; the others run in one thread, N of them at the same time.
The two Malloc variables make macOS give freed memory back at once; other systems ignore them.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
from graph import GRAPHS

LEAN = Path(__file__).resolve().parent.parent / "lean"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
DEFINITIONS = [f"RamseyIncrement.{name}" for name in ("ramseyNumber", "ForcesRamsey", "IsRamseyFree")]
MORE = {61: ["Flip61.family", "plain_copies", "plain_added", "plain_flipped"], 157: ["New.family157"],
        241: ["New.family241"], 293: ["Q293.family"], 373: ["Q373.family"], 397: ["Q397.family", "Q397.family_new"],
        733: ["Q733.family"], 797: ["Q797.family"], 953: ["Q953.family"], 1277: ["Q1277.family"], 1361: ["Q1361.family"]}
LARGE = [1361, 1277]
BIT = 20


def squares(q):
    """The number whose bits are the squares modulo q, from the Lean file that defines it."""
    for name in (f"S{q}.lean", f"Q{q}/Sq.lean", f"Q{q}/Data.lean"):
        file = LEAN / "RamseyCopies" / name
        if file.exists():
            return int(re.search(r"^def sq : ℕ := (0x[0-9a-f]+)", file.read_text(encoding="utf-8"), re.M).group(1), 16)


def check(q, work, threads=1):
    def say(text):
        print(f"q = {q}: {text}", flush=True)

    def run(name, cmd, out=None):
        """The exit code and what the program writes to its two outputs (`out`: a file for the first)."""
        start = time.time()
        env = dict(os.environ, MallocDeferredReclaim="0", MallocLargeCache="0")
        log, err = out or work / "out.txt", work / "err.txt"
        with open(log, "w") as so, open(err, "w") as se:
            p = subprocess.Popen([str(c) for c in cmd], cwd=LEAN, stdout=so, stderr=se, env=env)
            _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        peak = usage.ru_maxrss / (2 ** 20 if sys.platform == "darwin" else 2 ** 10)
        say(f"{name}: exit code {p.returncode}, {time.time() - start:.0f} s, "
            f"CPU time {usage.ru_utime + usage.ru_stime:.0f} s, {peak:.0f} MB")
        return p.returncode, "" if out else log.read_text(), err.read_text().strip()

    cells = [(K, S) for (K, S), g in GRAPHS.items() if g[1] == q]
    theorems = [f"Copies.Results.{kind}_{K}_{S}" for K, S in cells for kind in ("ramsey", "plain")]
    theorems += [f"Copies.{name}" for name in MORE.get(q, [])]
    say(f"{len(theorems)} theorems, among them " + ", ".join(f"R({K},{S})" for K, S in cells))
    export, config = work / "proof.ndjson", work / "nanoda.json"

    code, _, message = run("leanexport", [os.environ.get("LEANEXPORT", "leanexport"), "RamseyCopies.Results", "--",
                                          *theorems, *DEFINITIONS], export)
    if code or message:                         # an unknown name is only reported as a message
        return say("export failed: " + message[-1000:])
    text = export.read_text()
    say(f"export: {export.stat().st_size} bytes, SHA-256 {hashlib.sha256(text.encode()).hexdigest()}")
    options = dict(export_file_path=str(export), permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
                   unknown_pp_declar_hard_error=True, nat_extension=True, string_extension=True, num_threads=threads,
                   pp_declars=theorems + DEFINITIONS, pp_to_stdout=True, print_success_message=True)
    config.write_text(json.dumps(options))
    nanoda = [os.environ.get("NANODA", "nanoda_bin"), config]
    code, out, message = run("nanoda", nanoda)
    out = " ".join(out.split())
    summary = re.search(r"Checked \d+ declarations with no errors", out)
    if code or not summary:
        return say("nanoda did not accept the proof: " + out[-500:] + message[-500:])
    for K, S in cells:
        if (f"theorem Copies.Results.ramsey_{K}_{S} : LE.le (OfNat.ofNat {GRAPHS[K, S][0]}) "
                f"(RamseyIncrement.ramseyNumber (OfNat.ofNat {K}) (OfNat.ofNat {S})) := _") not in out:
            return say(f"the statement for R({K},{S}) is not the expected one")
    axioms = ", ".join(sorted(set(re.findall(r"\baxiom ([\w.]*\w)", out))))
    say(f"{summary.group()}; " + ", ".join(f"R({K},{S}) >= {GRAPHS[K, S][0]}" for K, S in cells) + f"; axioms: {axioms}")

    value = squares(q)
    if text.count(f'"{value}"') != 1:
        return say("the list of squares does not occur exactly once in the export")
    export.write_text(text.replace(f'"{value}"', f'"{value ^ 1 << BIT}"'))
    config.write_text(json.dumps(options | dict(num_threads=1)))
    del text
    code, _, message = run("nanoda, changed proof", nanoda)
    if not code or "src/tc.rs" not in message:  # the type checker itself must complain
        return say("the changed proof was not rejected by the type checker: " + message[-500:])
    say("the changed proof is rejected: " + " ".join(message.split())[:120])
    return True


def main():
    sys.set_int_max_str_digits(0)
    primes = sorted({g[1] for g in GRAPHS.values()})
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--dir", default=str(LEAN / ".lake" / "kernels"))
    ap.add_argument("--skip-large", action="store_true")
    ap.add_argument("q", type=int, nargs="*")
    args = ap.parse_args()

    def job(q, threads=1):
        work = Path(args.dir).resolve() / f"q{q}"           # a folder of its own for every q
        work.mkdir(parents=True)
        try:
            return bool(check(q, work, threads))
        finally:
            shutil.rmtree(work)

    chosen = sorted(args.q or primes, reverse=True)         # the longest checks first
    large = [] if args.skip_large else [q for q in chosen if q in LARGE]
    good = [job(q, args.jobs) for q in large]
    with ThreadPoolExecutor(args.jobs) as pool:
        good += pool.map(job, [q for q in chosen if q not in LARGE])
    print(f"{len(good)} of {len(primes)} values of q: " + ("accepted, and every changed proof rejected" if all(good) else "FAILED"))
    sys.exit(not all(good))


if __name__ == "__main__":
    main()
