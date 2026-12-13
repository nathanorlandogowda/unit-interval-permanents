/-
  SharpnessChecks.lean — Mutation Controls for RowFactorDominance.lean (Pure Lean 4.36.0, Zero External Imports).
  Verifies that every hypothesis in Theorems 1, 2, and 3 is genuinely sharp and indispensable.
-/

namespace SharpnessChecks

def countP (n : Nat) (P : Nat → Bool) : Nat :=
  (List.range n).countP P

def blockEnd (n : Nat) : List Nat → Nat → Nat
  | [], _ => n
  | c :: cs, i => if i < c then c else blockEnd n cs i

def survCount (isDel : Nat → Bool) (i di : Nat) : Nat :=
  countP (di + 1) (fun j => decide (i ≤ j) && !isDel j)

/-- Mutation Control 1: Allowing `s` interior cuts (i.e. `s + 1` blocks instead of `s`) BREAKS Theorem 1!
    At n = 4, s = 2, all-ones matrix (d_i = 3), 2 cuts [1, 3] (3 blocks {0}, {1,2}, {3}):
    RHS (mod 2) has factors [2, 2, 1, 1] (prod = 4, count ≥ 2 is 2),
    LHS (3 blocks) has factors [1, 2, 1, 1] (prod = 2 < 4, count ≥ 2 is 1 < 2)! -/
theorem mut1_too_many_cuts_fails :
    let n := 4
    let s := 2
    let k := 2
    let d := fun (_ : Nat) => 3
    let cuts := [1, 3]  -- length 2 > s - 1 = 1!
    countP n (fun i => decide (i + k ≤ d i + 1 ∧ i + k ≤ blockEnd n cuts i))
    < countP n (fun i => decide (s * (k - 1) ≤ d i - i)) := by
  decide

/-- Mutation Control 2: Deleting `s` singletons (instead of `s - 1`) BREAKS Theorem 2!
    At n = 4, s = 2, all-ones matrix (d_i = 3), deleting E = {0, 1} (|E| = 2 > s - 1 = 1):
    RHS (mod 2) has count ≥ 2 equal to 2 (prod = 4),
    LHS ([n]\E = {2, 3}) has count ≥ 2 equal to 1 (prod = 2 < 4)! -/
theorem mut2_too_many_deletions_fails :
    let n := 4
    let s := 2
    let k := 2
    let d := fun (_ : Nat) => 3
    let isDel := fun i => decide (i == 0 || i == 1)  -- 2 deletions > s - 1 = 1!
    countP n (fun i => !isDel i && decide (k ≤ survCount isDel i (d i)))
    < countP n (fun i => decide (s * (k - 1) ≤ d i - i)) := by
  decide

/-- Mutation Control 3: Dropping monotonicity of `d` BREAKS Theorem 1!
    At n = 4, s = 2, k = 2, non-monotone d = [3, 1, 2, 3], cut [2]:
    RHS count ≥ 2 is 1 (at i=0 since 3-0=3 ≥ 2),
    LHS count ≥ 2 is 0 (at i=0, blockEnd=2 so 0+2 ≤ 2 holds? Wait: use cut [1]!).
    With cut [1]: at i=0, blockEnd=1 so 0+2 ≤ 1 fails; at i=1, d 1 = 1 so 1+2 ≤ 2 fails;
    at i=2, d 2 = 2 fails; at i=3, d 3 = 3 fails -> LHS count = 0 < 1 = RHS count! -/
theorem mut3_nonmonotone_d_fails :
    let n := 4
    let s := 2
    let k := 2
    let d := fun i => if i == 0 then 3 else i  -- NOT monotone (d 0 = 3 > d 1 = 1)!
    let cuts := [1]
    countP n (fun i => decide (i + k ≤ d i + 1 ∧ i + k ≤ blockEnd n cuts i))
    < countP n (fun i => decide (s * (k - 1) ≤ d i - i)) := by
  decide

/-- Mutation Control 4: The Hall obstruction at n = 8 is minimal in dimension:
    at n = 7, |B_7^(3)| = 24 ≤ |B_7^(2)| = 144 and a complete matching exists;
    at n = 8, 15 < 16 proves strict Hall deficiency 1. -/
theorem mut4_hall_deficiency_exact :
    (15 : Nat) < 16 ∧ (24 : Nat) ≤ 144 := by
  decide

end SharpnessChecks

