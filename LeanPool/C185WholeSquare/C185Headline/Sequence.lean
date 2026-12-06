/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Reverse.Experiment

/-! The published whole-square sequence, obtained by diagonal selection
from the registered B146 fixed-pair comparison. -/

public section

noncomputable section
open C185Square C185Multi C185General C185Fine C185Interior C185Poisson C185CutScan Filter
open scoped NNReal Topology
namespace C185Headline

theorem vertex_card (N : ℕ) : Fintype.card (Site N) = (N + 1)^2 := by
  simp [Site, Nat.pow_two]

theorem plaquette_card (N : ℕ) : Fintype.card (Edge N) = N^2 := by
  simp [Edge, Nat.pow_two]

theorem complete_field_card (N : ℕ) : Fintype.card (C185Multi.Field N) = 3^(N^2) := by
  classical
  change Fintype.card (Edge N → Fin 3) = 3^(N^2)
  rw [Fintype.card_fun, Fintype.card_fin, plaquette_card]

/-- The compact native alphabet test gives both of the printed lower-coefficient
conditions: subcritical matching transports them to the other law. -/
theorem printed_label_condition (P : Pair) (M : submatch P) (u : ShortWord) :
    (Ends u ∧ ¬ ordinary P (C185Native.radiusWord u.2 8)) ↔
      (Ends u ∧
        (∀ (v : Bool) (j : ℕ), j < 4 → coeffAt P v (C185Native.radiusWord u.2 8) j = 0) ∧
        coeffAt P true (C185Native.radiusWord u.2 8) 4 ≠
          coeffAt P false (C185Native.radiusWord u.2 8) 4) := by
  constructor
  · rintro ⟨ends, rare⟩
    obtain ⟨low, diff⟩ := Classical.not_not.mp rare
    exact ⟨ends, fun v j hj => (low_transfer P M v _ j hj).symm.trans (low j hj), diff⟩
  · rintro ⟨ends, low, diff⟩
    exact ⟨ends, fun ordinary => ordinary ⟨low true, diff⟩⟩

/-- The nonnegative rate is the printed fourth coefficient times B²,
not an assumed or fitted input. -/
theorem printed_rate (P : Pair) (M : submatch P) (B : ℝ≥0) (v : Bool) (u : Labels P) :
    (shapeRate P B v u : ℝ) =
      (B : ℝ)^2 * coeffAt P v (C185Native.radiusWord u.val.2 8) 4 := by
  simp only [shapeRate, NNReal.coe_mul, NNReal.coe_pow, beta_true_rate P M]

theorem zero_exposure_rates (P : Pair) (v : Bool) (u : Labels P) :
    shapeRate P 0 v u = 0 := by
  simp [shapeRate]

private theorem tv_nonnegative {X : Type*} (a b : X → ℝ) : 0 ≤ tv a b := by
  unfold tv
  exact div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)

private theorem diagonal_rows {K : ℕ → Type}
    (valid : (N : ℕ) → K N → Prop)
    (error : (N : ℕ) → K N → Bool → Bool → ℝ)
    (nonnegative : ∀ N x a v, 0 ≤ error N x a v)
    (fallback : (N : ℕ) → K N) (fallback_valid : ∀ N, valid N (fallback N))
    (approximable : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ∃ x : K N, valid N x ∧ ∀ a v, error N x a v < ε) :
    ∃ R : (N : ℕ) → K N, (∀ N, valid N (R N)) ∧
      ∀ a : Bool, Tendsto (fun N => max (error N (R N) a false) (error N (R N) a true))
        atTop (𝓝 0) := by
  classical
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have thresholds : ∀ k, ∃ Q : ℕ, ∀ N, Q ≤ N →
      ∃ x : K N, valid N x ∧ ∀ a v, error N x a v < δ k :=
    fun k => eventually_atTop.mp (approximable (δ k) (by dsimp [δ]; positivity))
  choose T good using thresholds
  let m (N : ℕ) : ℕ := Nat.findGreatest (fun k => T k ≤ N) N
  have picked (N : ℕ) (h : T 0 ≤ N) : T (m N) ≤ N :=
    Nat.findGreatest_spec (P := fun k => T k ≤ N) (m := 0) (Nat.zero_le N) h
  have grows : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro k
    apply eventually_atTop.mpr
    refine ⟨max k (T k), fun N h => ?_⟩
    exact Nat.le_findGreatest (P := fun k => T k ≤ N) ((le_max_left _ _).trans h)
      ((le_max_right _ _).trans h)
  have small : Tendsto (fun N => δ (m N)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp grows
  let R (N : ℕ) : K N :=
    if h : T 0 ≤ N then (good (m N) N (picked N h)).choose else fallback N
  have bound (N : ℕ) (h : T 0 ≤ N) : valid N (R N) ∧ ∀ a v, error N (R N) a v < δ (m N) := by
    simpa only [R, dite_eq_left h] using (good (m N) N (picked N h)).choose_spec
  refine ⟨R, ?_, fun a => ?_⟩
  · intro N
    by_cases h : T 0 ≤ N
    · exact (bound N h).1
    · simpa only [R, dite_eq_right h] using fallback_valid N
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    · exact Eventually.of_forall fun N => (nonnegative N (R N) a false).trans (le_max_left _ _)
    · filter_upwards [eventually_ge_atTop (T 0)] with N h
      exact (max_lt ((bound N h).2 a false) ((bound N h).2 a true)).le

/-- The paper's exact fixed-pair whole-square comparison. The push-forward
is the deterministic map counting observed collared words. The single
sequence of stochastic rows acts on both input laws and neither depends
on the unknown alternative. Errors are maximized over the two alternatives.
No hypothesis rules out zero limiting exposure or zero Poisson rates. -/
theorem whole_square_experiment (P : Pair) (M : submatch P)
    {s : ℕ → ℝ} {B : ℝ≥0}
    (hs : ∀ N, 0 < s N) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N : ℝ) * (s N)^2) atTop (𝓝 (B : ℝ))) :
    (∀ N (v : Bool),
      fiberPush (collared P) (fullMass N (P v).μ (s N)) = scanLaw P N v (s N)) ∧
    (∀ v : Bool, Tendsto (fun N =>
      tv (scanLaw P N v (s N)) (pois (shapeRate P B v))) atTop (𝓝 0)) ∧
    (∃ R : (N : ℕ) → (Labels P → ℕ) → C185Multi.Field N → ℝ,
      (∀ N, Rows (R N)) ∧
      Tendsto (fun N => max
        (tv (fullMass N (P false).μ (s N)) (runK (pois (shapeRate P B false)) (R N)))
        (tv (fullMass N (P true).μ (s N)) (runK (pois (shapeRate P B true)) (R N))))
        atTop (𝓝 0) ∧
      Tendsto (fun N => max
        (tv (fullMass N (P false).μ (s N)) (runK (scanLaw P N false (s N)) (R N)))
        (tv (fullMass N (P true).μ (s N)) (runK (scanLaw P N true (s N)) (R N))))
        atTop (𝓝 0)) ∧
    Tendsto (fun N => tv (fullMass N (P false).μ (s N)) (fullMass N (P true).μ (s N)))
      atTop (𝓝 (tv (pois (shapeRate P B false)) (pois (shapeRate P B true)))) := by
  classical
  let U (v : Bool) := pois (shapeRate P B v)
  let A (N : ℕ) (v : Bool) := fullMass N (P v).μ (s N)
  let D (N : ℕ) (v : Bool) := scanLaw P N v (s N)
  let V (N : ℕ) (flag v : Bool) := if flag then U v else D N v
  let fallback (N : ℕ) : (Labels P → ℕ) → C185Multi.Field N → ℝ :=
    fun _ w => if w = (fun _ => 0) then 1 else 0
  have fallback_rows (N : ℕ) : Rows (fallback N) := by
    intro _
    exact ⟨fun _ => by dsimp [fallback]; split <;> norm_num, by simp [fallback]⟩
  have base := C185Reverse.original_fixed_pair_experiment P M hs h0 hB
  have approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ∃ K : (Labels P → ℕ) → C185Multi.Field N → ℝ,
        Rows K ∧ ∀ a v, tv (A N v) (runK (V N a v) K) < ε := by
    intro ε positive
    filter_upwards [base.2 ε positive] with N h
    obtain ⟨K, row, e⟩ := h
    refine ⟨K, row, ?_⟩
    intro a v
    cases a
    · exact (e v).2
    · exact (e v).1
  obtain ⟨R, valid, convergence⟩ :=
    diagonal_rows (fun _ K => Rows K) (fun N K a v => tv (A N v) (runK (V N a v) K))
      (fun _ _ _ _ => tv_nonnegative _ _) fallback fallback_rows approx
  refine ⟨fun N v => C185Reverse.scan_forward_actual P N v (s N), base.1,
    ⟨R, valid, convergence true, convergence false⟩, ?_⟩
  change Tendsto (fun N => tv (A N false) (A N true)) atTop (𝓝 (tv (U false) (U true)))
  rw [C185Reverse.count_tv_symm (U false) (U true)]
  exact (C185Reverse.whole_square_tv_limit P M hs h0 hB).congr' <|
    Eventually.of_forall fun N => C185Reverse.count_tv_symm (A N true) (A N false)

end C185Headline
