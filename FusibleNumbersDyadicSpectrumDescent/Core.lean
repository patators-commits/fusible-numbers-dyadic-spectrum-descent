module

public import FusibleNumbersDyadicSpectrumDescent.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

namespace IsFusible

theorem nonneg {x : ℚ} (f : IsFusible x) : 0 ≤ x := by
  induction f with
  | zero => exact le_rfl
  | fuse a b _ _ _ ha hb => linarith

theorem dyadic {x : ℚ} (f : IsFusible x) :
    ∃ k m : ℕ, x = (m : ℚ) / 2 ^ k := by
  induction f with
  | zero => exact ⟨0, 0, by norm_num⟩
  | fuse a b _ _ _ ha hb =>
    obtain ⟨i, m, rfl⟩ := ha
    obtain ⟨j, n, rfl⟩ := hb
    refine ⟨i+j+1, m*2^j+n*2^i+2^(i+j), ?_⟩
    push_cast
    simp only [pow_add, pow_one]
    field_simp <;> ring

@[simp] lemma pz : p 0 = 1 := by norm_num [p]

lemma p1 : p 1 = 1/2 := by norm_num [p]

lemma pad (i n : ℕ) : p (i+n) = p i / 2 ^ n := by
  simp only [p, pow_add]
  field_simp <;> ring

lemma ps (i : ℕ) : p (i+1) = p i / 2 := by
  simpa only [pow_one] using pad i 1

lemma pp (i : ℕ) : 0 < p i := by
  unfold p
  positivity

lemma ple {i j : ℕ} (h : i ≤ j) : p j ≤ p i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [ps]
    linarith [pp i]

lemma pone (i : ℕ) : p i ≤ 1 := by
  simpa only [pz] using ple (Nat.zero_le i)

lemma jump {i k : ℕ} (h : p i < 2*p k) : p i ≤ p k := by
  by_cases e : k ≤ i
  · exact ple e
  have t := ple (show i+1 ≤ k by omega)
  linarith [ps i]

lemma locate (i : ℕ) {x : ℚ} (u : x < 2) (l : p i ≤ x) :
    ∃ k : ℕ, p k ≤ x ∧ x < 2*p k := by
  induction i with
  | zero => exact ⟨0, l, by linarith [pz]⟩
  | succ i ih =>
    by_cases h : p i ≤ x
    · exact ih h
    · exact ⟨i+1, l, by linarith [ps i]⟩

theorem ladder {x : ℚ} (f : IsFusible x) (i : ℕ) :
    IsFusible (x+1-p i) := by
  induction i with
  | zero => simpa using f
  | succ i ih =>
    rw [ps, show x+1-p i/2 = (x+(x+1-p i)+1)/2 by ring]
    exact fuse _ _ f ih
      (abs_lt.mpr ⟨by linarith [pp i], by linarith [pone i]⟩)

lemma base (i : ℕ) : IsFusible (1-p i) := by
  simpa only [zero_add] using ladder IsFusible.zero i

lemma addOne {x : ℚ} (f : IsFusible x) : IsFusible (x+1) := by
  have up {a : ℚ} (g : IsFusible a) : IsFusible (a+1/2) := by
    rw [show a+1/2 = (a+a+1)/2 by ring]
    exact fuse _ _ g g (by norm_num)
  rw [show x+1 = x+1/2+1/2 by ring]
  exact up (up f)

theorem interval_ladder {x y : ℚ} (fx : IsFusible x)
    (fy : IsFusible y) (hxy : x < y)
    (gap : ∀ z, IsFusible z → z ∉ Set.Ioo x y) (n : ℕ) :
    IsFusible (y+1-(y-x)/2^n) := by
  have h : y ≤ x+1 := by
    apply le_of_not_gt
    intro e
    exact gap _ fx.addOne ⟨by linarith, e⟩
  suffices ∀ k : ℕ, IsFusible (y+1-(y-x)/2^k) ∧
      y ≤ y+1-(y-x)/2^k ∧ y+1-(y-x)/2^k < y+1 from
    (this n).1
  intro k
  induction k with
  | zero =>
    rw [pow_zero, div_one, show y+1-(y-x) = x+1 by ring]
    exact ⟨fx.addOne, h, by linarith⟩
  | succ k ih =>
    obtain ⟨f, l, u⟩ := ih
    have e : y+1-(y-x)/2^(k+1) =
        (y+(y+1-(y-x)/2^k)+1)/2 := by
      rw [pow_succ]
      field_simp <;> ring
    rw [e]
    exact ⟨fuse _ _ fy f (abs_lt.mpr ⟨by linarith, by linarith⟩),
      by linarith, by linarith⟩

lemma small {x : ℚ} (f : IsFusible x) : x = 0 ∨ 1/2 ≤ x := by
  cases f with
  | zero => exact Or.inl rfl
  | fuse a b fa fb _ =>
    exact Or.inr (by linarith [fa.nonneg, fb.nonneg])

lemma lowAux {x : ℚ} (f : IsFusible x) :
    x < 1 → ∃ i : ℕ, x = 1-p i := by
  induction f with
  | zero =>
    intro _
    exact ⟨0, by norm_num [p]⟩
  | fuse a b fa fb _ ia ib =>
    intro u
    rcases fa.small with rfl | ha
    · obtain ⟨i, e⟩ := ib (by linarith)
      exact ⟨i+1, by rw [ps]; linarith⟩
    rcases fb.small with rfl | hb
    · obtain ⟨i, e⟩ := ia (by linarith)
      exact ⟨i+1, by rw [ps]; linarith⟩
    · linarith

theorem classification (x : ℚ) :
    IsFusible x ∧ x < 1 ↔ ∃ i : ℕ, x = 1-1/2^i := by
  constructor
  · rintro ⟨f, h⟩
    exact lowAux f h
  · rintro ⟨i, e⟩
    change x = 1-p i at e
    rw [e]
    exact ⟨base i, by linarith [pp i]⟩

-- W n x permits at most n binary summands, with repetitions.

lemma W.nn {n x} (h : W n x) : 0 ≤ x := by
  induction h with
  | nil => exact le_rfl
  | cons i _ ih => linarith [pp i]

lemma W.empty {x} (h : W 0 x) : x = 0 := by
  cases h
  rfl

lemma W.more {n x} (h : W n x) : W (n+1) x := by
  induction h with
  | nil => exact .nil _
  | cons i _ ih => exact .cons i ih

lemma W.mono {m n x} (h : W m x) (e : m ≤ n) : W n x := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.more

lemma W.add {m n x y} (h : W m x) (g : W n y) :
    W (m+n) (x+y) := by
  induction h with
  | nil m =>
    rw [zero_add]
    exact g.mono (by omega)
  | @cons m x i _ ih =>
    rw [show m+1+n = m+n+1 by omega, add_assoc (p i) x y]
    exact .cons i ih

lemma W.half {n x} (h : W n x) : W n (x/2) := by
  induction h with
  | nil =>
    rw [zero_div]
    exact .nil _
  | cons i _ ih =>
    rw [add_div, ← ps]
    exact .cons _ ih

lemma W.dbl {n x} (h : W n x) : x < 1 → W n (2*x) := by
  induction h with
  | nil =>
    intro _
    rw [mul_zero]
    exact .nil _
  | @cons n y i g ih =>
    intro u
    cases i with
    | zero => linarith [pz, g.nn]
    | succ i =>
      rw [mul_add, ps, show 2*(p i/2) = p i by ring]
      exact .cons i (ih (by linarith [pp (i+1)]))

lemma W.uncons {n x} (h : W (n+1) x) (l : 0 < x) :
    ∃ i y, W n y ∧ x = p i+y := by
  cases h with
  | nil => linarith
  | cons i g => exact ⟨i, _, g, rfl⟩

lemma two (n i j : ℕ) : W (n+2) (p i+p j) := by
  have t : W (n+1) (p j) := by
    simpa only [add_zero] using W.cons j (W.nil n)
  exact .cons i t

-- Remove the leading power, allowing carries in the witness.

lemma stripAux (n : ℕ) :
    ∀ {x : ℚ} (k : ℕ), W n x → p k ≤ x → x < 2*p k →
      ∃ m, n = m+1 ∧ W m (x-p k) := by
  induction n with
  | zero =>
    intro x k w l _
    linarith [w.empty, pp k]
  | succ n ih =>
    intro x k w l u
    refine ⟨n, rfl, ?_⟩
    obtain ⟨i, y, g, rfl⟩ := w.uncons (lt_of_lt_of_le (pp k) l)
    by_cases e : p i = p k
    · rw [show p i+y-p k = y by linarith]
      exact g
    by_cases t : p k ≤ y
    · obtain ⟨m, hm, v⟩ := ih k g t (by linarith [pp i])
      rw [hm, show p i+y-p k = p i+(y-p k) by linarith]
      exact W.cons i v
    have hy : y < p k := lt_of_not_ge t
    have a : p i ≤ p k := jump (by linarith [g.nn])
    have b : p i ≤ p (k+1) :=
      jump (by linarith [lt_of_le_of_ne a e, ps k])
    obtain ⟨m, hm, v⟩ := ih (k+1) g
      (by linarith [ps k]) (by linarith [ps k])
    have z : W n (p i+(y-p (k+1))) := by
      rw [hm]
      exact W.cons i v
    obtain ⟨r, hr, d⟩ := ih (k+1) z
      (by linarith [ps k]) (by linarith [ps k])
    rw [hr, show p i+y-p k = p i+(y-p (k+1))-p (k+1)
      by linarith [ps k]]
    exact d.more

lemma W.strip {n x} (w : W (n+1) x) (k : ℕ)
    (l : p k ≤ x) (u : x < 2*p k) : W n (x-p k) := by
  obtain ⟨m, hm, v⟩ := stripAux (n+1) k w l u
  have e : m = n := by omega
  subst m
  exact v

lemma sortedBound {a b : ℚ} (fa : IsFusible a) (fb : IsFusible b)
    (hab : a ≤ b) (gap : b-a < 1) (ia : Bound a) (ib : Bound b) :
    Bound ((a+b+1)/2) := by
  intro k l
  cases k with
  | zero =>
    rw [pz] at l
    have f := fuse a b fa fb
      (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rcases lt_or_eq_of_le (show (a+b+1)/2 ≤ 1 by linarith) with h | h
    · obtain ⟨i, e⟩ := f.lowAux h
      rw [show 2-(a+b+1)/2 = p 0+p i by linarith [pz]]
      exact two 0 0 i
    · rw [h, show (2 : ℚ)-1 = p 1+p 1 by norm_num [p]]
      exact two 0 1 1
  | succ k =>
    rw [ps] at l
    by_cases ha : a < 1
    · obtain ⟨i, e⟩ := fa.lowAux ha
      have h : W (k+3) (p i+(2-b)) := by
        by_cases u : p k ≤ 2-b
        · exact W.cons i (ib k u)
        have v := ib (k+1) (by linarith [ps k])
        have z : W (k+2) (2-b-p (k+1)) :=
          v.strip (k+1) (by linarith [ps k]) (by linarith [ps k])
        have pi : p i ≤ p (k+1) := jump (by linarith [ps k])
        have r : W (k+2) (p i+(2-b-p (k+1))-p (k+1)) :=
          (W.cons i z).strip (k+1)
            (by linarith [ps k]) (by linarith [ps k])
        rw [show p i+(2-b) =
            p k+(p i+(2-b-p (k+1))-p (k+1)) by linarith [ps k]]
        exact W.cons k r
      rw [show 2-(a+b+1)/2 = (p i+(2-b))/2 by linarith]
      exact h.half
    · have va : W 3 (2-a) := ia 1 (by linarith [p1, pp k])
      have vb := ib k (by linarith)
      have h : W (k+3) ((2-a)+(2-b)-1) := by
        by_cases ta : 2-a = 1
        · rw [show (2-a)+(2-b)-1 = 2-b by linarith]
          exact vb.more
        have ua : 2-a < 1 := by
          rcases lt_or_eq_of_le (show 2-a ≤ 1 by linarith) with h | h
          · exact h
          · exact (ta h).elim
        have ra : W 2 (2-a-p 1) :=
          va.strip 1 (by linarith [p1, pp k]) (by linarith [p1])
        by_cases sb : p 1 ≤ 2-b
        · have rb : W (k+1) (2-b-p 1) :=
            vb.strip 1 sb (by linarith [p1])
          rw [show (2-a)+(2-b)-1 = (2-b-p 1)+(2-a-p 1)
            by linarith [p1]]
          exact rb.add ra
        · have g : W (k+4) ((2-b)+(2-a-p 1)) := vb.add ra
          have r : W (k+3) ((2-b)+(2-a-p 1)-p 1) :=
            g.strip 1 (by linarith [p1, pp k]) (by linarith [p1])
          rw [show (2-a)+(2-b)-1 = (2-b)+(2-a-p 1)-p 1
            by linarith [p1]]
          exact r
      rw [show 2-(a+b+1)/2 = ((2-a)+(2-b)-1)/2 by ring]
      exact h.half

lemma bounded {q : ℚ} (f : IsFusible q) : Bound q := by
  induction f with
  | zero =>
    intro k _
    rw [show (2 : ℚ)-0 = p 0+p 0 by norm_num [p]]
    exact two k 0 0
  | fuse a b fa fb e ia ib =>
    obtain ⟨lo, hi⟩ := abs_lt.mp e
    rcases le_total a b with h | h
    · exact sortedBound fa fb h (by linarith) ia ib
    · rw [add_comm a b]
      exact sortedBound fb fa h hi ib ia

-- Construct a fusion by removing the second leading power.

lemma build (h : ℕ) :
    ∀ {d : ℚ}, W (h+2) d → p h ≤ d → d < 2*p h →
      IsFusible (2-d) := by
  induction h with
  | zero =>
    intro d w l u
    have g : W 1 (d-p 0) := w.strip 0 l u
    by_cases t : 0 < d-p 0
    · obtain ⟨i, y, v, e⟩ := g.uncons t
      rw [show 2-d = 1-p i by linarith [pz, v.empty]]
      exact base i
    · rw [show 2-d = 0+1 by linarith [pz]]
      exact addOne IsFusible.zero
  | succ h ih =>
    intro d w l u
    have v : W (h+2) (d-p (h+1)) := w.strip (h+1) l u
    by_cases t : 0 < d-p (h+1)
    · obtain ⟨i, y, a, e⟩ := v.uncons t
      obtain ⟨k, hk, uk⟩ := locate i (x := d-p (h+1))
        (by linarith [pone (h+1)]) (by linarith [a.nn])
      cases k with
      | zero => linarith [pz, pone (h+1)]
      | succ k =>
        have r : W (h+1) (d-p (h+1)-p (k+1)) :=
          v.strip (k+1) hk uk
        have rr := r.dbl (by linarith [pone (h+1), pp (k+1)])
        let b := p h+2*(d-p (h+1)-p (k+1))
        have bl : p h ≤ b := by dsimp [b]; linarith
        have bu : b < 2*p h := by
          dsimp [b]
          linarith [ps h, pp (k+1)]
        have f : IsFusible (2-b) := ih (W.cons h rr) bl bu
        have z : |(1-p k)-(2-b)| < 1 := by
          apply abs_lt.mpr
          constructor <;> linarith [ps k, ps h, pone h, pp k]
        rw [show 2-d = (1-p k+(2-b)+1)/2 by
          dsimp [b]
          linarith [ps h, ps k]]
        exact fuse _ _ (base k) f z
    · rw [show 2-d = 1-p (h+1)+1 by linarith]
      exact addOne (base (h+1))

theorem spectrum {q : ℚ} (i : ℕ)
    (l : p i ≤ 2-q) (u : 2-q < 2*p i) :
    IsFusible q ↔ W (i+2) (2-q) := by
  constructor
  · intro f
    exact f.bounded i l
  · intro w
    have f := build i w l u
    rwa [show 2-(2-q) = q by ring] at f

lemma pullBack {q : ℚ} (f : IsFusible q) (i j : ℕ)
    (h : p j ≤ p (i+1))
    (l : p (i+1)+p j/2 < 2-q)
    (u : 2-q ≤ p (i+1)+p j) :
    IsFusible (2-(2*(2-q)-p j)) := by
  apply build i
  · rcases lt_or_eq_of_le u with lt | eq
    · have w := f.bounded (i+1) (by linarith [pp j])
      have r : W (i+2) (2-q-p (i+1)) :=
        w.strip (i+1) (by linarith [pp j]) (by linarith)
      have s : W (i+1) (2-q-p (i+1)-p (j+1)) :=
        r.strip (j+1) (by linarith [ps j]) (by linarith [ps j])
      have d := s.dbl (by linarith [pone (i+1), pp (j+1)])
      rw [show 2*(2-q)-p j =
          p i+2*(2-q-p (i+1)-p (j+1)) by linarith [ps i, ps j]]
      exact W.cons i d
    · rw [show 2*(2-q)-p j = p i+p j by linarith [ps i]]
      exact two i i j
  · linarith [ps i]
  · linarith [ps i, pp i]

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
  dsimp only
  intro fq hq
  obtain ⟨i, ex⟩ := fus_x.lowAux (by linarith)
  have ey : y = 1-p (i+1) := by
    have a : x < 1-p (i+1) := by linarith [ps i, pp i]
    have b : y ≤ 1-p (i+1) := by
      apply le_of_not_gt
      intro e
      exact nmem_Ioo _ (base (i+1)) ⟨a, e⟩
    obtain ⟨k, ek⟩ := fus_y.lowAux (by linarith [pp (i+1)])
    have c : p k ≤ p (i+1) := jump (by linarith [ps i])
    linarith
  have em : y-x = p (i+1) := by linarith [ps i]
  obtain ⟨l, u⟩ := hq
  rw [em, ← pad] at l
  rw [em, ← pad, ← Nat.add_assoc (i+1) n 1, ps (i+1+n)] at u
  have eq : 2*q-1-x-(2-1/2^n)*(y-x) =
      2-(2*(2-q)-p (i+1+n)) := by
    rw [em, pad (i+1) n, ex, ps i]
    ring
  rw [eq]
  exact pullBack fq i (i+1+n) (ple (by omega))
    (by linarith) (by linarith)
