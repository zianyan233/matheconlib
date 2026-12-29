/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Ordinary regret matching: a contract for existing trajectories

Design check for #1863, following Arthur Freitas Ramos's
[review](https://github.com/matheconlib/matheconlib/issues/1863#issuecomment-8175514083)
and [finite-time proof](https://github.com/Arthur742Ramos/verified-regret-matching-lean/tree/52e2c3d).
We do not define another recursion. Each client supplies its actual signed scores
and gains. The selector is only required after the first play, and the bound
only needs the selector's mass identity. No RM+ or sampled-play claim.
-/

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.RegretMatchingBridge

variable {A : Type*} [Fintype A]

/-- Total positive score, without changing the underlying signed scores. -/
@[expose] public def mass (r : A → ℝ) : ℝ := ∑ a, max (r a) 0

/-- The ordinary selector uses the uniform law at zero positive mass. -/
@[expose] public def selector [Nonempty A] (r : A → ℝ) : FinDist A :=
  if h : mass r = 0 then FinDist.uniform
  else ⟨fun a ↦ max (r a) 0 / mass r, fun a ↦
    div_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _), by
    rw [← Finset.sum_div]
    exact div_self h⟩

/-- The same equation covers both normalization and the zero-mass fallback. -/
public theorem selector_mass [Nonempty A] (r : A → ℝ) (a : A) :
    max (r a) 0 = mass r * selector r a := by
  unfold selector
  by_cases h : mass r = 0
  · have hz : max (r a) 0 ≤ mass r :=
      Finset.single_le_sum (f := fun b ↦ max (r b) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ a)
    rw [dite_eq_left h, h, zero_mul]
    exact le_antisymm (hz.trans_eq h) (le_max_right _ _)
  · rw [dite_eq_right h]
    change max (r a) 0 = mass r * (max (r a) 0 / mass r)
    field_simp

/-- Averaging signed scores before selection has no effect, including at zero mass. -/
public theorem selector_div [Nonempty A] (r : A → ℝ) {d : ℝ} (hd : 0 < d) :
    selector (fun a ↦ r a / d) = selector r := by
  have hs (a : A) : max (r a / d) 0 = max (r a) 0 / d := by
    simpa only [zero_div] using max_div_div_right hd.le (r a) 0
  have hm : mass (fun a ↦ r a / d) = mass r / d := by
    simp only [mass, hs, Finset.sum_div]
  by_cases h : mass r = 0
  · have hz := hm.trans (by rw [h, zero_div] : mass r / d = 0)
    unfold selector
    rw [dite_eq_left hz, dite_eq_left h]
  · have hn := ne_of_eq_of_ne hm (div_ne_zero h hd.ne')
    apply Subtype.ext
    funext a
    apply mul_left_cancel₀ hn
    change mass _ * selector _ a = mass _ * selector _ a
    rw [← selector_mass, hs, hm, selector_mass r a]
    ring

/-- Scores at horizon T include all and only plays with indices less than T. -/
public theorem signed_sum {ι : Type*} (R g : ℕ → ι → ℝ)
    (zero : ∀ a, R 0 a = 0) (step : ∀ t a, R (t + 1) a = R t a + g t a)
    (T : ℕ) (a : ι) : R T a = ∑ k ∈ Finset.range T, g k a := by
  induction T with
  | zero => simp [zero]
  | succ t ih => rw [step, ih, Finset.sum_range_succ]

private lemma square_increment (x y : ℝ) :
    max (x + y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * (max x 0 * y) + y ^ 2 := by
  have h : max (x + y) 0 ^ 2 ≤ (max x 0 + y) ^ 2 := by
    rcases le_total (x + y) 0 with h | h
    · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left h]
      exact pow_le_pow_left₀ h (add_le_add_left (le_max_left x 0) y) 2
  linarith

/-- Charge the actual squared gains, counting the supplied initial play exactly once. -/
public theorem supplied_potential (R p g : ℕ → A → ℝ)
    (zero : ∀ a, R 0 a = 0) (step : ∀ t a, R (t + 1) a = R t a + g t a)
    (center : ∀ t, ∑ a, p t a * g t a = 0)
    (rule : ∀ t, 0 < t → ∀ a, max (R t a) 0 = mass (R t) * p t a) (T : ℕ) :
    ∑ a, max (R T a) 0 ^ 2 ≤ ∑ t ∈ Finset.range T, ∑ a, g t a ^ 2 := by
  induction T with
  | zero => simp [zero]
  | succ t ih =>
    have cancel : ∑ a, max (R t a) 0 * g t a = 0 := by
      by_cases ht : t = 0
      · simp [ht, zero]
      simp only [rule t (Nat.pos_of_ne_zero ht), mul_assoc, ← Finset.mul_sum, center, mul_zero]
    simp only [step, Finset.sum_range_succ]
    refine (Finset.sum_le_sum fun a _ ↦ square_increment _ _).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      cancel, mul_zero, add_zero]
    exact add_le_add_left ih _

/-- Extract a pure comparator without replacing the actual cost by a worst case. -/
public theorem pure_cost (r : A → ℝ) {cost : ℝ}
    (h : ∑ a, max (r a) 0 ^ 2 ≤ cost) (a : A) : r a ≤ Real.sqrt cost := by
  have hs := (Finset.single_le_sum (f := fun b ↦ max (r b) 0 ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans h
  exact (le_max_left _ 0).trans (Real.le_sqrt_of_sq_le hs)

/-- A common bound for pure actions holds against every fixed mixed comparator. -/
public theorem mixed_of_pure (r : A → ℝ) {C : ℝ} (h : ∀ a, r a ≤ C) (q : FinDist A) :
    ∑ a, q a * r a ≤ C := by
  calc
    _ ≤ ∑ a, q a * C := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (q.nonneg a)
    _ = C := by rw [← Finset.sum_mul, show ∑ a, q a = 1 from q.sum_one, one_mul]

/-- If each stage gain is at most B in absolute value, recover the uniform rate.
This applies when the deviation and incumbent payoffs lie in an interval of width B. -/
public theorem uniform_bound (r : A → ℝ) (g : ℕ → A → ℝ) (T : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (potential : ∑ a, max (r a) 0 ^ 2 ≤ ∑ t ∈ Finset.range T, ∑ a, g t a ^ 2)
    (width : ∀ t < T, ∀ a, |g t a| ≤ B) (a : A) :
    r a ≤ B * Real.sqrt (Fintype.card A * (T : ℝ)) := by
  have upper : (∑ t ∈ Finset.range T, ∑ b, g t b ^ 2) ≤
      B ^ 2 * (Fintype.card A * (T : ℝ)) := by
    calc
      _ ≤ ∑ _t ∈ Finset.range T, ∑ _b : A, B ^ 2 := by
        refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun b _ ↦ ?_
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (width t (Finset.mem_range.mp ht) b) 2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul]
        ring
  simpa only [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB] using
    pure_cost r (potential.trans upper) a

/-- A payoff spread bound suffices: subtracting the incumbent preserves pairwise
differences, and centering gives the absolute bound even if payoff levels drift. -/
public theorem centered_width (p : FinDist A) (g : A → ℝ) {B : ℝ}
    (center : ∑ a, p a * g a = 0) (spread : ∀ a b, g a - g b ≤ B) (a : A) :
    |g a| ≤ B := by
  have mean (x : ℝ) : ∑ b, p b * x = x := by
    rw [← Finset.sum_mul, show ∑ b, p b = 1 from p.sum_one, one_mul]
  have lo : ∑ b, p b * (g b - g a) ≤ ∑ b, p b * B :=
    Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (spread b a) (p.nonneg b)
  have hi : ∑ b, p b * (g a - g b) ≤ ∑ b, p b * B :=
    Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (spread a b) (p.nonneg b)
  simp only [mul_sub, Finset.sum_sub_distrib, center, mean] at lo hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The cumulative bound for any fixed mixed comparator, including at horizon zero. -/
public theorem mixed_regret (R g : ℕ → A → ℝ) (p : ℕ → FinDist A)
    (zero : ∀ a, R 0 a = 0) (step : ∀ t a, R (t + 1) a = R t a + g t a)
    (center : ∀ t, ∑ a, p t a * g t a = 0)
    (rule : ∀ t, 0 < t → ∀ a, max (R t a) 0 = mass (R t) * p t a)
    (T : ℕ) {B : ℝ} (hB : 0 ≤ B) (spread : ∀ t < T, ∀ a b, g t a - g t b ≤ B)
    (q : FinDist A) :
    ∑ a, q a * R T a ≤ B * Real.sqrt (Fintype.card A * (T : ℝ)) := by
  have pot := supplied_potential R (fun t a ↦ p t a) g zero step center rule T
  exact mixed_of_pure _ (uniform_bound _ g T hB pot
    (fun t ht ↦ centered_width (p t) (g t) (center t) (spread t ht))) q

end MathEconLibExamples.GameTheory.RegretMatchingBridge

end
