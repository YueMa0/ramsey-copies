/- A search for induced disjoint unions of cliques, on bit masks, cheap for the kernel. -/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace Copies.Search
open Finset

/-- Clear the lowest bit. -/
def clr (x : ℕ) : ℕ := Nat.land x (Nat.sub x 1)
/-- Clear the j lowest bits. -/
def clrs (j : ℕ) : ℕ → ℕ := Nat.rec (fun x => x) (fun _ f x => f (clr x)) j

/-- For every bit of X that is not among the k highest, where Y = clrs k X: `g r X'` with r = 2^i mod p for the
bit i and X' = the bits of X above i. -/
def loop (p : ℕ) (g : ℕ → ℕ → Bool) (t : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false)
    (fun _ f X Y =>
      Bool.rec
        ((fun X' => Bool.rec false (f X' (clr Y))
          (Nat.rec (g 0 X') (fun r _ => g (Nat.succ r) X') (Nat.mod (Nat.xor X X') p) : Bool)) (clr X))
        true (Nat.beq Y 0)) t

/-- true means: no solution with k more points. -/
def srch (p : ℕ) (shift mask : ℕ → ℕ) (k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false)
    (fun k f X => loop p (fun r X' => f (Nat.land (Nat.lor X' (Nat.shiftRight X' (shift r))) (mask r))) p X (clrs k X)) k

/-- i with 2^i = r mod p, by trial. -/
def dlog (p r : ℕ) (t : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun i _ => i) (fun _ f i x => Bool.rec (f (Nat.succ i) (Nat.mod (Nat.mul 2 x) p)) i (Nat.beq x r)) t

/-- The masks for a graph with neighbourhoods `nb` on n vertices. -/
def maskOf (n : ℕ) (nb : ℕ → ℕ) (i : ℕ) : ℕ :=
  let a := nb (i % n)
  let b := (2^n-1) ^^^ a
  if i / n == 0 then a ||| (b <<< n) ||| (b <<< (2*n)) else (a <<< n) ||| (b <<< (2*n))
def shiftOf (n : ℕ) (i : ℕ) : ℕ := if i / n == 2 then n else 0

/-! ### The neighbourhoods in the graph on 2(q+1) points -/
def rot (q m x : ℕ) : ℕ := ((m <<< x) ||| (m >>> (q-x))) &&& (2^q-1)
/-- `sq` is the mask of the nonzero squares modulo q; vertex (x,i) has number x + (q+1) i, with x = q for the point at infinity. -/
def nbr (q sq u : ℕ) : ℕ :=
  let x := u % (q+1)
  let i := (q+1) * (u / (q+1))
  let j := (q+1) - i
  if x == q then ((2^q-1) <<< i) ||| (2^q <<< j)
  else ((rot q sq x ||| 2^q) <<< i) ||| ((rot q ((2^q-2) ^^^ sq) x ||| 2^x) <<< j)
/-- The start: the points at infinity and 0 in the first cluster, the point (1,true) in the second. -/
def start (q sq : ℕ) : ℕ :=
  let n := 2*(q+1)
  let a := nbr q sq q
  let b := nbr q sq 0
  let c := nbr q sq (q+2)
  let all := 2^n-1
  let P := (a &&& b) &&& (all ^^^ c)
  let far := (all ^^^ (a ||| b)) &&& (all ^^^ 2^(q+2))
  P ||| ((far &&& c) <<< n) ||| ((far &&& (all ^^^ c)) <<< (2*n))
/-- Two points of the first cluster only. -/
def startK (q sq : ℕ) : ℕ := nbr q sq q &&& nbr q sq 0

/-- The start: ∞ and 0 in the first clique, (1,true) alone, and a second clique that is joined to none of the three. -/
def startE (q sq : ℕ) : ℕ :=
  let n := 2*(q+1)
  let a := nbr q sq q
  let b := nbr q sq 0
  let c := nbr q sq (q+2)
  let all := 2^n-1
  let far := (all ^^^ (a ||| b)) &&& (all ^^^ 2^(q+2))
  ((a &&& b) &&& (all ^^^ c)) ||| ((far &&& (all ^^^ c)) <<< n)

def run (q sq p k X : ℕ) : Bool :=
  srch p (fun r => shiftOf (2*(q+1)) (dlog p r p 0 1)) (fun r => maskOf (2*(q+1)) (nbr q sq) (dlog p r p 0 1)) k X
end Copies.Search
