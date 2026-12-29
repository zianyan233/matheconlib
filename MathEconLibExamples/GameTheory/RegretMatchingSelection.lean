/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
public import MathEconLibExamples.GameTheory.RegretMatchingBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Equilibrium selection by simultaneous regret matching

In a zero-sum game with three actions per player, keep the initial row strategy uniform
and vary only the column mixture. For every `p ∈ [1/5, 4/5]`, `target_nash` verifies the
mixed equilibrium `((p, 1-p, 0), (1, 0, 0))`. From the corresponding full-support start,
`stationary` gives this profile at every play after the first. It is the play, not the
signed regret state, that becomes constant. `different_selections` compares two runs.

This ports the constructive part of Yuanhongde Wang (2026),
*Equilibrium Selection by the First Round of Regret Matching*
([DOI](https://doi.org/10.5281/zenodo.25223342)),
§§2–4, from the author's
[Lean development](https://github.com/zianyan233/regret-matching-equilibrium-selection).
The source also characterizes all equilibria and proves average-play limits; neither
is needed here.

The question is initialization independence in Q. Ju, T. Tellier, M. Sun, Z. Fang and
Y. Luo (2025), *Preference-CFR: Beyond Nash Equilibrium for Better Game Strategies*
([ICML](https://proceedings.mlr.press/v267/ju25b.html)), §3.2, Conjecture 3.1. We use ordinary
regret matching (equations 4–5), not RM+ or the preference-weighted algorithm.
-/

noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.RegretMatchingSelection

local notation "Mix" => FinDist (Fin 3)
local notation "Strategies" => Fin 2 → Mix
local notation "Regrets" => Fin 2 → Fin 3 → ℝ
local notation "Segment" => Set.Icc (1 / 5 : ℝ) (4 / 5)

/-- Player 0 receives the matrix entry and player 1 its negative. -/
@[expose] public def game : StrategicGame (Fin 2) (fun _ ↦ Fin 3) ℝ where
  payoff i s :=
    let u : ℝ := ![![0, 4, -1], ![0, -1, 4], ![-3, 3, 3]] (s 0) (s 1)
    if i = 0 then u else -u

private def value (x y : Mix) : ℝ :=
  x 0 * (4 * y 1 - y 2) + x 1 * (4 * y 2 - y 1) +
    x 2 * (-3 * y 0 + 3 * y 1 + 3 * y 2)

private lemma payoff (i : Fin 2) (s : Strategies) :
    game.finiteExpectedPayoff i s =
      if i = 0 then value (s 0) (s 1) else -value (s 0) (s 1) := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum,
    ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  fin_cases i <;>
    simp [Fin.sum_univ_three, Fin.prod_univ_two, finTwoArrowEquiv, game, value] <;> ring

/-- The row mixes the first two actions; the column plays its first action. -/
@[expose] public def target (p : Segment) : Strategies :=
  ![⟨![(p : ℝ), 1 - p, 0], by
      intro a
      fin_cases a <;> simp <;> linarith [p.property.1, p.property.2], by
      simp [Fin.sum_univ_three]⟩, FinDist.pure 0]

private lemma target_row (p : Segment) (a : Fin 3) :
    target p 0 a = ![(p : ℝ), 1 - p, 0] a := rfl

private lemma target_col (p : Segment) : target p 1 = FinDist.pure 0 := rfl

/-- No unilateral deviation, including an arbitrary mixed deviation, improves payoff. -/
public theorem target_nash (p : Segment) : game.IsFiniteMixedNash (target p) := by
  rw [StrategicGame.isFiniteMixedNash_iff]
  intro i τ
  -- The two unused columns give the column player nonpositive payoffs.
  have h₁ : 0 ≤ 5 * (p : ℝ) - 1 := by linarith [p.property.1]
  have h₂ : 0 ≤ 4 - 5 * (p : ℝ) := by linarith [p.property.2]
  fin_cases i <;> simp [payoff, value, target_row, target_col]
  linarith [mul_nonneg (show 0 ≤ τ 1 from τ.nonneg 1) h₁,
    mul_nonneg (show 0 ≤ τ 2 from τ.nonneg 2) h₂]

/-- The uniform row is fixed; only the split between the last two columns varies. -/
@[expose] public def start (p : Segment) : Strategies :=
  ![FinDist.uniform, ⟨![(2 : ℝ) / 3, (3 * (p : ℝ) + 1) / 15, (4 - 3 * (p : ℝ)) / 15], by
      intro a
      fin_cases a <;> norm_num <;> linarith [p.property.1, p.property.2], by
      simp [Fin.sum_univ_three]
      ring⟩]

private lemma start_row (p : Segment) : start p 0 = FinDist.uniform := rfl

private lemma start_col (p : Segment) (a : Fin 3) :
    start p 1 a = ![2 / 3, (3 * (p : ℝ) + 1) / 15, (4 - 3 * (p : ℝ)) / 15] a := rfl

/-- Both players give positive probability to all three actions, endpoints included. -/
public lemma start_full (p : Segment) (i : Fin 2) (a : Fin 3) : 0 < start p i a := by
  fin_cases i <;> fin_cases a <;> norm_num [start_row, start_col] <;>
    linarith [p.property.1, p.property.2]

/-! ### Signed external regrets and simultaneous play -/

/-- Each pure deviation is evaluated against the same pre-update opponent. -/
private def gain (s : Strategies) : Regrets := fun i a ↦
  game.finiteExpectedPayoff i (Function.update s i (FinDist.pure a)) -
    game.finiteExpectedPayoff i s

open MathEconLibExamples.GameTheory.RegretMatchingBridge

example : selector (0 : Fin 3 → ℝ) = FinDist.uniform := by
  simp [selector, mass]

private def update (n : ℕ) (r : Regrets) : Strategies := fun i ↦
  selector (fun a ↦ r i a / ((n : ℝ) + 1))

/-- Zero prior regrets. State `n` includes the supplied play 0 through play `n`. -/
private def cumulative (s : Strategies) : ℕ → Regrets
  | 0 => gain s
  | n + 1 => cumulative s n + gain (update n (cumulative s n))

/-- Ordinary simultaneous regret matching for this game, with supplied initial play. -/
public def play (s : Strategies) : ℕ → Strategies
  | 0 => s
  | n + 1 => update n (cumulative s n)

/-- The initial play is supplied, not obtained by normalizing zero regrets. -/
public lemma play_zero (s : Strategies) : play s 0 = s := by
  rw [play]

/-- Averaging preserves the normalized positive part when its original mass is one. -/
private lemma match_average (r : Fin 3 → ℝ) (x : Mix) {d : ℝ} (hd : 0 < d)
    (h : ∀ a, max (r a) 0 = x a) : selector (fun a ↦ r a / d) = x := by
  have hs (a : Fin 3) : max (r a / d) 0 = x a / d := by
    simpa only [zero_div, h] using max_div_div_right hd.le (r a) 0
  have hm : mass (fun a ↦ r a / d) = 1 / d := by
    simp only [mass, hs, ← Finset.sum_div]
    rw [show ∑ a, x a = 1 from x.sum_one]
  unfold selector
  have hpos : 0 < mass (fun a ↦ r a / d) := hm.symm ▸ one_div_pos.mpr hd
  rw [dite_eq_right hpos.ne']
  apply Subtype.ext
  funext a
  change max (r a / d) 0 / mass (fun a ↦ r a / d) = x a
  rw [hm, hs]
  field_simp

/-! ### Selection along the entire segment -/

private def scores (p : Segment) (n : ℕ) : Regrets :=
  ![![(p : ℝ), 1 - p, -1 - 3 * (n : ℝ)],
    ![1, -2 - (n : ℝ) * (5 * (p : ℝ) - 1), -2 - (n : ℝ) * (4 - 5 * (p : ℝ))]]

private lemma first_gain (p : Segment) : gain (start p) = scores p 0 := by
  funext i a
  fin_cases i <;> fin_cases a <;>
    simp [gain, payoff, value, start_row, start_col, scores] <;> ring

private lemma step_scores (p : Segment) (n : ℕ) :
    scores p n + gain (target p) = scores p (n + 1) := by
  funext i a
  fin_cases i <;> fin_cases a <;>
    simp [gain, payoff, value, target_row, target_col, scores] <;> ring

-- Even at an endpoint the unused column with zero increment retains regret -2.
private lemma select (p : Segment) (n : ℕ) : update n (scores p n) = target p := by
  have hp : 0 ≤ (p : ℝ) := by linarith [p.property.1]
  have hq : 0 ≤ 1 - (p : ℝ) := by linarith [p.property.2]
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hr : -1 - 3 * (n : ℝ) ≤ 0 := by linarith
  have hc : -2 - (n : ℝ) * (5 * (p : ℝ) - 1) ≤ 0 := by
    linarith [mul_nonneg hn (show 0 ≤ 5 * (p : ℝ) - 1 by linarith [p.property.1])]
  have hd : -2 - (n : ℝ) * (4 - 5 * (p : ℝ)) ≤ 0 := by
    linarith [mul_nonneg hn (show 0 ≤ 4 - 5 * (p : ℝ) by linarith [p.property.2])]
  funext i
  refine match_average (scores p n i) (target p i) (d := (n : ℝ) + 1) (by positivity) ?_
  intro a
  fin_cases i <;> fin_cases a <;>
    simp [scores, target_row, target_col, max_eq_left hp, max_eq_left hq, max_eq_right hr,
      max_eq_right hc, max_eq_right hd]

/-- The first update selects the target and no subsequent update changes play. -/
public theorem stationary (p : Segment) (n : ℕ) : play (start p) (n + 1) = target p := by
  have state : cumulative (start p) n = scores p n := by
    induction n with
    | zero => exact first_gain p
    | succ n ih => rw [cumulative, ih, select, step_scores]
  rw [play, state, select]

/-- Two full-support starts differing only in the column strategy select distinct
mixed Nash equilibria from play 1 onwards. -/
public theorem different_selections :
    ∃ s t e f : Strategies,
      (∀ i a, 0 < s i a) ∧ (∀ i a, 0 < t i a) ∧ s 0 = t 0 ∧ s 1 ≠ t 1 ∧
      game.IsFiniteMixedNash e ∧ game.IsFiniteMixedNash f ∧ e ≠ f ∧
      ∀ n : ℕ, play s (n + 1) = e ∧ play t (n + 1) = f := by
  let p : Segment := ⟨1 / 3, by norm_num [Set.mem_Icc]⟩
  let q : Segment := ⟨2 / 3, by norm_num [Set.mem_Icc]⟩
  refine ⟨start p, start q, target p, target q, start_full p, start_full q, rfl, ?_,
    target_nash p, target_nash q, ?_, fun n ↦ ⟨stationary p n, stationary q n⟩⟩
  · intro h
    have := congrArg (fun x : Mix ↦ x 1) h
    norm_num [start_col, p, q] at this
  · intro h
    have := congrArg (fun s : Strategies ↦ s 0 0) h
    norm_num [target_row, p, q] at this

private lemma gain_center (s : Strategies) (i : Fin 2) :
    ∑ a, s i a * gain s i a = 0 := by
  simp only [gain, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    show ∑ a, s i a = 1 from (s i).sum_one, one_mul]
  fin_cases i <;> simp [Fin.sum_univ_three, payoff, value]
  ring

/-- Signed gain for an actual play of the example, relative to the incumbent. -/
public def stageGain (s : Strategies) (i : Fin 2) (t : ℕ) (a : Fin 3) : ℝ :=
  game.finiteExpectedPayoff i (Function.update (play s t) i (FinDist.pure a)) -
    game.finiteExpectedPayoff i (play s t)

/-- Index the original state by the number of plays: state n in #1812 is score (n+1). -/
public def score (s : Strategies) (i : Fin 2) : ℕ → Fin 3 → ℝ
  | 0 => 0
  | n + 1 => cumulative s n i

/-- There is no prior score, even when the first play is nonuniform. -/
public theorem score_zero (s : Strategies) (i : Fin 2) (a : Fin 3) : score s i 0 a = 0 := by
  simp [score]

/-- The same pre-update profile supplies both payoffs, including at time zero. -/
public theorem score_succ (s : Strategies) (i : Fin 2) (t : ℕ) (a : Fin 3) :
    score s i (t + 1) a = score s i t a + stageGain s i t a := by
  cases t with
  | zero => simp [score, cumulative, stageGain, gain, play_zero]
  | succ n => rfl

/-- Exactly the first T gains contribute; the gain at time T is excluded. -/
public theorem score_eq_sum (s : Strategies) (i : Fin 2) (T : ℕ) (a : Fin 3) :
    score s i T a = ∑ k ∈ Finset.range T, stageGain s i k a :=
  signed_sum _ _ (score_zero s i) (score_succ s i) T a

/-- The average-score implementation really selects from the signed cumulative scores. -/
public theorem play_selected (s : Strategies) (i : Fin 2) (t : ℕ) (ht : 0 < t) :
    play s t i = selector (score s i t) := by
  cases t with
  | zero => exact (Nat.lt_irrefl _ ht).elim
  | succ n => exact selector_div (cumulative s n i) (d := (n : ℝ) + 1) (by positivity)

/-- Exact mass identity, including the fallback branch. -/
public theorem play_mass (s : Strategies) (i : Fin 2) (t : ℕ) (ht : 0 < t) (a : Fin 3) :
    max (score s i t a) 0 = mass (score s i t) * play s t i a := by
  rw [play_selected s i t ht]
  exact selector_mass _ _

/-- A supplied Nash profile is not yet a selected profile. Every target has a pure
column, but its first update falls back to uniform play for both players. -/
public theorem target_moves (p : Segment) :
    game.IsFiniteMixedNash (play (target p) 0) ∧
    play (target p) 1 = (fun _ ↦ FinDist.uniform) ∧
    play (target p) 1 ≠ play (target p) 0 := by
  have nex : play (target p) 1 = (fun _ ↦ FinDist.uniform) := by
    funext i
    have hn := ((StrategicGame.isFiniteMixedNash_iff game _).mp (target_nash p)) i
    have h (a : Fin 3) : score (target p) i 1 a ≤ 0 := by
      rw [score_succ, score_zero, zero_add, stageGain, play_zero]
      exact sub_nonpos.mpr (hn (FinDist.pure a))
    have hz : mass (score (target p) i 1) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ max_eq_right (h a)
    rw [play_selected _ _ _ Nat.one_pos, selector, dite_eq_left hz]
  rw [play_zero]
  refine ⟨target_nash p, nex, ?_⟩
  rw [nex]
  intro he
  have bad := congrArg (fun x : Strategies ↦ x 1 0) he
  norm_num [target_col] at bad

/-- The data-dependent bound for the actual path, with any supplied initial profile. -/
public theorem selection_potential (s : Strategies) (i : Fin 2) (T : ℕ) :
    ∑ a, max (∑ k ∈ Finset.range T, stageGain s i k a) 0 ^ 2 ≤
      ∑ t ∈ Finset.range T, ∑ a, stageGain s i t a ^ 2 := by
  simp only [← score_eq_sum]
  exact supplied_potential (score s i) (fun t a ↦ play s t i a) (stageGain s i)
    (score_zero s i) (score_succ s i) (fun t ↦ gain_center (play s t) i) (play_mass s i) T

/-- Each fixed pure action's average advantage, using the actual cost of every play. -/
public theorem selection_average (s : Strategies) (i : Fin 2) (a : Fin 3)
    {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, stageGain s i k a) / T ≤
      Real.sqrt (∑ t ∈ Finset.range T, ∑ b, stageGain s i t b ^ 2) / T := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pure_cost (fun b ↦ ∑ t ∈ Finset.range T, stageGain s i t b) (selection_potential s i T) a

/-- A fixed mixed deviation under a within-round payoff spread bound. -/
public theorem selection_mixed (s : Strategies) (i : Fin 2) (T : ℕ) (q : Mix)
    {B : ℝ} (hB : 0 ≤ B)
    (spread : ∀ t < T, ∀ a b, stageGain s i t a - stageGain s i t b ≤ B) :
    ∑ a, q a * score s i T a ≤ B * Real.sqrt (Fintype.card (Fin 3) * (T : ℝ)) :=
  mixed_regret (score s i) (stageGain s i) (fun t ↦ play s t i) (score_zero s i)
    (score_succ s i) (fun t ↦ gain_center (play s t) i) (play_mass s i) T hB spread q

end MathEconLibExamples.GameTheory.RegretMatchingSelection

end
