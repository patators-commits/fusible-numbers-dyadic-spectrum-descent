module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

inductive IsFusible : ℚ → Prop
  | zero : IsFusible 0
  | fuse (a b : ℚ) : IsFusible a → IsFusible b →
      |a - b| < 1 → IsFusible ((a + b + 1) / 2)

namespace IsFusible

def p (i : ℕ) : ℚ := 1 / 2 ^ i

inductive W : ℕ → ℚ → Prop
  | nil (n : ℕ) : W n 0
  | cons {n : ℕ} {x : ℚ} (i : ℕ) :
      W n x → W (n+1) (p i+x)

def Bound (q : ℚ) : Prop :=
  ∀ k : ℕ, p k ≤ 2-q → W (k+2) (2-q)

theorem spectrum {q : ℚ} (i : ℕ)
    (l : p i ≤ 2-q) (u : 2-q < 2*p i) :
    IsFusible q ↔ W (i+2) (2-q) := by
  sorry

end IsFusible

open IsFusible

theorem conj_7_1_base (x y q : ℚ) (n : ℕ)
    (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y)
    (hy : y ≤ 1) :
    let m := y-x
    let ℓ (n : ℕ) := y+1-m/2^n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n+1)) →
      IsFusible (2*q-1-x-(2-1/2^n)*m) := by
  sorry
