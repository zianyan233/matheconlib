/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
public import Mathlib.Analysis.Real.Sqrt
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

private def mass (r : Fin 3 → ℝ) : ℝ := ∑ a, max (r a) 0

/-- Only the action rule clips regrets. Zero positive mass gives uniform play. -/
private def matchRegret (r : Fin 3 → ℝ) : Mix :=
  if h : mass r = 0 then FinDist.uniform
  else ⟨fun a ↦ max (r a) 0 / mass r, fun a ↦
    div_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _), by
    rw [← Finset.sum_div]
    exact div_self h⟩

example : matchRegret 0 = FinDist.uniform := by
  simp [matchRegret, mass]

private def update (n : ℕ) (r : Regrets) : Strategies := fun i ↦
  matchRegret (fun a ↦ r i a / ((n : ℝ) + 1))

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

-- Timing check: neither the supplied play nor the most recent gain is dropped.
example (s : Strategies) (n : ℕ) :
    cumulative s n = ∑ k ∈ Finset.range (n + 1), gain (play s k) := by
  induction n with
  | zero => simp [cumulative, play_zero]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, cumulative, play]

/-- Averaging preserves the normalized positive part when its original mass is one. -/
private lemma match_average (r : Fin 3 → ℝ) (x : Mix) {d : ℝ} (hd : 0 < d)
    (h : ∀ a, max (r a) 0 = x a) : matchRegret (fun a ↦ r a / d) = x := by
  have hs (a : Fin 3) : max (r a / d) 0 = x a / d := by
    simpa only [zero_div, h] using max_div_div_right hd.le (r a) 0
  have hm : mass (fun a ↦ r a / d) = 1 / d := by
    simp only [mass, hs, ← Finset.sum_div]
    rw [show ∑ a, x a = 1 from x.sum_one]
  unfold matchRegret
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

/-! ### Design check for #1863: a supplied first play

Use the ordinary signed path, not RM+. The standard positive-part potential argument
(cf. Arthur Freitas Ramos, verified-regret-matching-lean, Basic and Bounds, 52e2c3d)
needs only proportionality at positive horizons. No condition on the initial
distribution is required by the selector. Charge actual squared stage gains.
-/

private lemma square_increment (x y : ℝ) :
    max (x + y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * (max x 0 * y) + y ^ 2 := by
  have h : max (x + y) 0 ^ 2 ≤ (max x 0 + y) ^ 2 := by
    rcases le_total (x + y) 0 with h | h
    · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left h]
      exact pow_le_pow_left₀ h (add_le_add_left (le_max_left x 0) y) 2
  linarith

/-- One player's path. Positive scores need only be a multiple of the current
probabilities for t > 0. The incumbent centers the gains under the actual play. -/
public theorem supplied_potential {A : Type*} [Fintype A] (p : ℕ → A → ℝ)
    (g : ℕ → A → ℝ) (center : ∀ t, ∑ a, p t a * g t a = 0)
    (rule : ∀ t, 0 < t → ∃ c : ℝ, ∀ a, max (∑ k ∈ Finset.range t, g k a) 0 = c * p t a)
    (T : ℕ) :
    ∑ a, max (∑ k ∈ Finset.range T, g k a) 0 ^ 2 ≤
      ∑ t ∈ Finset.range T, ∑ a, g t a ^ 2 := by
  induction T with
  | zero => simp
  | succ t ih =>
    have cancel : ∑ a, max (∑ k ∈ Finset.range t, g k a) 0 * g t a = 0 := by
      by_cases ht : t = 0
      · simp [ht]
      obtain ⟨c, hc⟩ := rule t (Nat.pos_of_ne_zero ht)
      simp only [hc, mul_assoc, ← Finset.mul_sum, center, mul_zero]
    simp only [Finset.sum_range_succ]
    refine (Finset.sum_le_sum fun a _ ↦ square_increment _ _).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      cancel, mul_zero, add_zero]
    exact add_le_add_left ih _

private lemma gain_center (s : Strategies) (i : Fin 2) :
    ∑ a, s i a * gain s i a = 0 := by
  simp only [gain, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    show ∑ a, s i a = 1 from (s i).sum_one, one_mul]
  fin_cases i <;> simp [Fin.sum_univ_three, payoff, value]
  ring

private lemma positive_proportional (r : Fin 3 → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, ∀ a, max (r a) 0 = c * matchRegret (fun b ↦ r b / d) a := by
  let q := fun b ↦ r b / d
  have hs (a : Fin 3) : max (q a) 0 = max (r a) 0 / d := by
    simpa only [q, zero_div] using max_div_div_right hd.le (r a) 0
  refine ⟨d * mass q, fun a ↦ ?_⟩
  change max (r a) 0 = _ * matchRegret q a
  by_cases h : mass q = 0
  · have hz : max (q a) 0 ≤ mass q :=
      Finset.single_le_sum (f := fun b ↦ max (q b) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ a)
    rw [h, mul_zero, zero_mul]
    rw [hs, h, div_le_iff₀ hd, zero_mul] at hz
    exact le_antisymm hz (le_max_right _ _)
  · unfold matchRegret
    rw [dite_eq_right h]
    change max (r a) 0 = d * mass q * (max (q a) 0 / mass q)
    rw [hs]
    field_simp

/-- Signed gain for an actual play of the example, relative to the incumbent. -/
public def stageGain (s : Strategies) (i : Fin 2) (t : ℕ) (a : Fin 3) : ℝ :=
  game.finiteExpectedPayoff i (Function.update (play s t) i (FinDist.pure a)) -
    game.finiteExpectedPayoff i (play s t)

/-- The concrete simultaneous trajectory, with any initial profile, satisfies the
data-dependent bound. This includes the supplied play, even at horizon one. -/
public theorem selection_potential (s : Strategies) (i : Fin 2) (T : ℕ) :
    ∑ a, max (∑ k ∈ Finset.range T, stageGain s i k a) 0 ^ 2 ≤
      ∑ t ∈ Finset.range T, ∑ a, stageGain s i t a ^ 2 := by
  refine supplied_potential (fun t a ↦ play s t i a) (stageGain s i)
    (fun t ↦ gain_center (play s t) i) ?_ T
  rintro (_ | n) ht
  · exact (Nat.lt_irrefl _ ht).elim
  have timing (m : ℕ) (a : Fin 3) :
      ∑ k ∈ Finset.range (m + 1), stageGain s i k a = cumulative s m i a := by
    induction m with
    | zero => simp [stageGain, cumulative, gain, play_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, cumulative]
      simp only [stageGain, play, Pi.add_apply, gain]
  simp only [timing, play]
  exact positive_proportional (cumulative s n i) (d := (n : ℝ) + 1) (by positivity)

/-- Each fixed pure action's average advantage, using the actual cost of every play. -/
public theorem selection_average (s : Strategies) (i : Fin 2) (a : Fin 3)
    {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, stageGain s i k a) / T ≤
      Real.sqrt (∑ t ∈ Finset.range T, ∑ b, stageGain s i t b ^ 2) / T := by
  have h := (Finset.single_le_sum
    (f := fun b ↦ max (∑ k ∈ Finset.range T, stageGain s i k b) 0 ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans (selection_potential s i T)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (le_max_left _ 0).trans (Real.le_sqrt_of_sq_le h)

end MathEconLibExamples.GameTheory.RegretMatchingSelection

end
