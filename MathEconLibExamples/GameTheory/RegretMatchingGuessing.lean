/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Authors: Bo Cowgill, Yuanhongde Wang
-/
module

public import MathEconLibExamples.GameTheory.RegretMatchingBridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compatibility test for the two-action guessing example

Scores, positiveScore, matchProb, gains, norm_gains_le_one and cumulative are
verbatim extracts from Bo Cowgill's [draft #1869](https://github.com/matheconlib/matheconlib/blob/38c4e51926b5e03d66409672070ef11fc1ae0d2c/MathEconLibTest/GameTheory/ConeRegretMatching.lean),
based on Jingyuan Li's two-move example. The adapter below checks the signed
indexing and mass law against the existing recursion, not against a fresh path.
-/

namespace MathEconLibExamples.GameTheory.RegretMatchingGuessing

open MathEconLibExamples.GameTheory.RegretMatchingBridge

private abbrev Scores := EuclideanSpace ℝ (Fin 2)

private noncomputable def positiveScore (s : Scores) (i : Fin 2) : ℝ := max (s i) 0

private noncomputable def matchProb (s : Scores) : Set.Icc (0 : ℝ) 1 := by
  let mass := positiveScore s 0 + positiveScore s 1
  refine ⟨if mass = 0 then 1 / 2 else positiveScore s 0 / mass, ?_⟩
  have h₀ : 0 ≤ positiveScore s 0 := le_max_right _ _
  have h₁ : 0 ≤ positiveScore s 1 := le_max_right _ _
  by_cases h : mass = 0
  · norm_num [h]
  · have hm : 0 < mass := (add_nonneg h₀ h₁).lt_of_ne (Ne.symm h)
    simp only [h, ite_false, Set.mem_Icc]
    exact ⟨div_nonneg h₀ hm.le, (div_le_one hm).2 (le_add_of_nonneg_right h₁)⟩

private noncomputable def gains (p : Set.Icc (0 : ℝ) 1) (b : Bool) : Scores :=
  if b then !₂[1 - (p : ℝ), -(p : ℝ)] else !₂[(p : ℝ) - 1, (p : ℝ)]

private theorem norm_gains_le_one (p : Set.Icc (0 : ℝ) 1) (b : Bool) : ‖gains p b‖ ≤ 1 := by
  have hsq : (p : ℝ) ^ 2 ≤ p := by nlinarith [p.2.1, p.2.2]
  have hn : ‖gains p b‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    cases b <;> simp [gains] <;> nlinarith
  nlinarith [norm_nonneg (gains p b)]

private noncomputable def cumulative (p₀ : Set.Icc (0 : ℝ) 1) (b : ℕ → Bool) : ℕ → Scores
  | 0 => 0
  | n + 1 =>
    let s := cumulative p₀ b n
    s + gains (if n = 0 then p₀ else matchProb s) (b n)

noncomputable section

private theorem match_eq (s : Scores) :
    (matchProb s : ℝ) = selector (fun i ↦ s i) 0 := by
  let m := positiveScore s 0 + positiveScore s 1
  have hm : mass (fun i ↦ s i) = m := by rw [mass, Fin.sum_univ_two]; rfl
  change (if m = 0 then 1 / 2 else positiveScore s 0 / m) = _
  unfold selector
  by_cases h : m = 0
  · rw [dite_eq_left (hm.trans h), ite_eq_left h]
    norm_num
  · rw [dite_eq_right (ne_of_eq_of_ne hm h), ite_eq_right h]
    change positiveScore s 0 / m = positiveScore s 0 / mass (fun i ↦ s i)
    rw [hm]

variable (p₀ : Set.Icc (0 : ℝ) 1) (b : ℕ → Bool)

/-- The existing two-action recursion evaluated coordinatewise. -/
public def guessScore (t : ℕ) (a : Fin 2) : ℝ := cumulative p₀ b t a

private def prob (t : ℕ) : Set.Icc (0 : ℝ) 1 :=
  if t = 0 then p₀ else matchProb (cumulative p₀ b t)

/-- The supplied probability, then the draft's selected probabilities. -/
public def weights (t : ℕ) : Fin 2 → ℝ :=
  ![(prob p₀ b t : ℝ), 1 - (prob p₀ b t : ℝ)]

/-- Actual stage gains for an arbitrary opponent sequence. -/
public def stage (t : ℕ) (a : Fin 2) : ℝ := gains (prob p₀ b t) (b t) a

private theorem init (a : Fin 2) : guessScore p₀ b 0 a = 0 := by
  rfl

private theorem next_step (t : ℕ) (a : Fin 2) :
    guessScore p₀ b (t + 1) a = guessScore p₀ b t a + stage p₀ b t a := by
  rfl

/-- Both actions count exactly the first T plays, including the supplied one. -/
public theorem guessing_sum (T : ℕ) (a : Fin 2) :
    guessScore p₀ b T a = ∑ t ∈ Finset.range T, stage p₀ b t a :=
  signed_sum _ _ (init p₀ b) (next_step p₀ b) T a

/-- Both coordinates agree with the ordinary selector, even on fallback. -/
public theorem guessing_mass (t : ℕ) (ht : 0 < t) (a : Fin 2) :
    max (guessScore p₀ b t a) 0 = mass (guessScore p₀ b t) * weights p₀ b t a := by
  let q := selector (guessScore p₀ b t)
  have h : (prob p₀ b t : ℝ) = q 0 := by
    rw [prob, ite_eq_right ht.ne']
    exact match_eq _
  have hq : q 0 + q 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (show ∑ i, q i = 1 from q.sum_one)
  have eq : weights p₀ b t a = q a := by
    refine Fin.cases h ?_ a
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change 1 - (prob p₀ b t : ℝ) = q 1
    linarith
  rw [eq]
  exact selector_mass _ a

private theorem center (t : ℕ) :
    ∑ a, weights p₀ b t a * stage p₀ b t a = 0 := by
  rw [Fin.sum_univ_two]
  cases h : b t <;> simp [weights, stage, gains, h] <;> ring

/-- The sharp game-specific bound remains √T, not √(2T). -/
public theorem guessing_bound (T : ℕ) (a : Fin 2) :
    guessScore p₀ b T a ≤ Real.sqrt T := by
  have h := supplied_potential _ _ _ (init p₀ b) (next_step p₀ b)
    (center p₀ b) (guessing_mass p₀ b) T
  refine pure_cost _ (h.trans ?_) a
  calc
    _ ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hn := norm_gains_le_one (prob p₀ b t) (b t)
      have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [EuclideanSpace.real_norm_sq_eq, one_pow] at hs
      exact hs
    _ = _ := by simp

end

end MathEconLibExamples.GameTheory.RegretMatchingGuessing
