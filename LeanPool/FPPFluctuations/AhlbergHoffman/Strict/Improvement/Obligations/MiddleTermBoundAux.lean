/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndTailAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MiddleTermBoundAuxBasic
public import Mathlib.Probability.Independence.Integration

/-!
# Helpers for `middleTerm_bound`: the middle term at a fixed phase

Source: Part V, Section 9.4.

Fix `(π, L, φ, m)` with `L > 0`, a level `M`, and suppose that

* every column cost `Z_i` is measurable with `E |Z_i| ≤ C₀` (`crossingCost_abs_mean`),
* the two end terms `K_{t} 1{K_{t} > M}` at the selected ends `t = t_m` and `t = t_{m+1}` have mean
at most `E`
  (`endTail`), and
* for each of the four cut pairs `c` the alternative cost `U(c)` is measurable and independent of
the interior family
  `(Z_i)_{t + R < i < u' - R}` (`offerIndependence`).

Then the mean of `1{U(selected pair) > M} ∑_{i ∈ [t_m, t_{m+1})} Z_i⁺ 1{Z_i > M}` is at most
`2 E + ∑_c P(U(c) > M) · 36 L C₀` (`phase_bound`): the indices within `R` of an end give the end
terms
(`sum_Ico_split`), and for the others the event of selecting a pair is dropped (the sum over the
four pairs) and
the product formula for independent variables is used (`lintegral_indicator_mul_sum_le`); the number
of interior
indices is at most `b + a₁ = 36 L`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.MiddleTermBoundAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The mean of `1{U > M} ∑_{i ∈ s} Z_i⁺` for `U` independent of `(Z_i)_{i ∈ s}` is the product of
the two means, and
is at most `P(U > M) · |s| C₀`. -/
theorem lintegral_indicator_mul_sum_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (s : Finset ℤ) (U : Ω → ℝ) (Z : ℤ → Ω → ℝ) (hU : Measurable U)
    (hZ : ∀ i, Measurable (Z i)) (M C₀ : ℝ)
    (hind : IndepFun U (fun x (i : ↥s) => Z (i : ℤ) x) ν)
    (hint : ∀ i, ∫⁻ x, ENNReal.ofReal |Z i x| ∂ν ≤ ENNReal.ofReal C₀) :
    ∫⁻ x, ENNReal.ofReal (if M < U x then ∑ i ∈ s, max (Z i x) 0 else 0) ∂ν ≤
      ν {x | M < U x} * ((s.card : ℝ≥0∞) * ENNReal.ofReal C₀) := by
  classical
  have hA : MeasurableSet {u : ℝ | M < u} := measurableSet_lt measurable_const measurable_id
  let φ : ℝ → ℝ≥0∞ := Set.indicator {u : ℝ | M < u} 1
  let ψ : (↥s → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (∑ i, max (y i) 0)
  have hφ : Measurable φ := measurable_const.indicator hA
  have hψ : Measurable ψ := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => ?_)
    exact (measurable_pi_apply i).max measurable_const
  have hY : Measurable (fun x (i : ↥s) => Z (i : ℤ) x) := measurable_pi_iff.2 fun i => hZ i
  have hind' := hind.comp hφ hψ
  have key : ∀ x, ENNReal.ofReal (if M < U x then ∑ i ∈ s, max (Z i x) 0 else 0) =
      (φ ∘ U) x * (ψ ∘ fun x (i : ↥s) => Z (i : ℤ) x) x := by
    intro x
    by_cases h : M < U x
    · simp only [φ, ψ, Function.comp_apply, Set.indicator_of_mem (show U x ∈ {u : ℝ | M < u} from
    h),
        Pi.one_apply, one_mul, h, ↓reduceIte]
      rw [Finset.sum_coe_sort s (fun i => max (Z i x) 0)]
    · simp [φ, ψ, h]
  simp_rw [key]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hφ.comp hU).aemeasurable (hψ.comp
  hY).aemeasurable
    hind']
  refine mul_le_mul' (le_of_eq ?_) ?_
  · have : (φ ∘ U) = Set.indicator {x | M < U x} 1 := by
      funext x
      simp [φ, Set.indicator]
    rw [this]
    exact lintegral_indicator_one (s := {x | M < U x}) (hA.preimage hU)
  · have h := EndTailAux.lintegral_sum_pos_le (ν := ν) s hZ hint
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun x => ?_
    simp only [ψ, Function.comp_apply]
    rw [Finset.sum_coe_sort s (fun i => max (Z i x) 0)]

/-- The number of interior indices of a cut pair is at most `b + a₁ = 36 L`. -/
theorem card_Ioo_pairEnds_le (L : ℕ) (m : ℤ) (c : Fin 4) :
    (Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)).card ≤ 36 * L := by
  have h1 : (c.val / 2 : ℕ) = 0 ∨ (c.val / 2 : ℕ) = 1 := by have := c.isLt; omega
  have h2 : (c.val % 2 : ℕ) = 0 ∨ (c.val % 2 : ℕ) = 1 := by omega
  have e : (m + 1) * (24 * (L : ℤ)) = m * (24 * L) + 24 * L := by ring
  rw [Int.card_Ioo]
  unfold pairEnds blockLength blockShift blockR
  simp only
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [h1, h2] <;> push_cast <;> omega

/-- The end term `K 1{K > M}` at the selected end `t_m` is measurable. -/
theorem measurable_endTerm (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (M : ℝ)
    (hZ : letI := worldMeasurableSpace π.U BlockLabel; ∀ i, Measurable (crossingCost π L φ i)) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (fun x => ENNReal.ofReal
      (if M < endSum π L φ (selectedEnd π L φ m x) x then endSum π L φ (selectedEnd π L φ m x) x
      else 0)) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have h₀ := EndTailAux.measurable_endSum π L φ (m * blockLength L) hZ
  have h₁ := EndTailAux.measurable_endSum π L φ (m * blockLength L + blockShift L) hZ
  have hmin : Measurable (fun x => if endSum π L φ (m * blockLength L) x ≤
      endSum π L φ (m * blockLength L + blockShift L) x then endSum π L φ (m * blockLength L) x
        else endSum π L φ (m * blockLength L + blockShift L) x) :=
    Measurable.ite (measurableSet_le h₀ h₁) h₀ h₁
  simp only [EndTailAux.endSum_selectedEnd]
  exact (Measurable.ite (measurableSet_lt measurable_const hmin) hmin
  measurable_const).ennreal_ofReal

/-- The pointwise bound for the middle integrand: the two end terms plus the sum over the four cut
pairs of the
interior terms. -/
theorem integrand_le (π : RoadPair P g n) {L : ℕ} (φ : ℝ) (m : ℤ) (M : ℝ) (x : World π.U BlockLabel)
:
    (if M < offerCost π L φ m (selectedPair π L φ m x) x then
        ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
          (if M < crossingCost π L φ i x then max (crossingCost π L φ i x) 0 else 0)
      else 0) ≤
    (if M < endSum π L φ (selectedEnd π L φ m x) x then endSum π L φ (selectedEnd π L φ m x) x else
    0) +
      (if M < endSum π L φ (selectedEnd π L φ (m + 1) x) x then
        endSum π L φ (selectedEnd π L φ (m + 1) x) x else 0) +
      ∑ c : Fin 4, (if M < offerCost π L φ m c x then
        ∑ i ∈ Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L),
          max (crossingCost π L φ i x) 0 else 0) := by
  have hR : 0 ≤ blockR L := by unfold blockR; positivity
  have hsplit := sum_Ico_split (fun i => crossingCost π L φ i x) hR (selectedEnd π L φ m x)
    (selectedEnd π L φ (m + 1) x) M
  have hends := pairEnds_selectedPair π L φ m x
  have h1 : (pairEnds L m (selectedPair π L φ m x)).1 = selectedEnd π L φ m x := by rw [hends]
  have h2 : (pairEnds L m (selectedPair π L φ m x)).2 = selectedEnd π L φ (m + 1) x := by rw [hends]
  have hnn : ∀ c : Fin 4, 0 ≤ (if M < offerCost π L φ m c x then
        ∑ i ∈ Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L),
          max (crossingCost π L φ i x) 0 else 0) := fun c => by
    split_ifs
    · exact Finset.sum_nonneg fun i _ => le_max_right _ _
    · exact le_rfl
  have hE₁ : 0 ≤ (if M < endSum π L φ (selectedEnd π L φ m x) x then
      endSum π L φ (selectedEnd π L φ m x) x else 0) := by
    split_ifs
    · exact EndTailAux.endSum_nonneg π L φ _ x
    · exact le_rfl
  have hE₂ : 0 ≤ (if M < endSum π L φ (selectedEnd π L φ (m + 1) x) x then
      endSum π L φ (selectedEnd π L φ (m + 1) x) x else 0) := by
    split_ifs
    · exact EndTailAux.endSum_nonneg π L φ _ x
    · exact le_rfl
  have hsel := Finset.single_le_sum (f := fun c : Fin 4 => (if M < offerCost π L φ m c x then
        ∑ i ∈ Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L),
          max (crossingCost π L φ i x) 0 else 0)) (fun c _ => hnn c)
    (Finset.mem_univ (selectedPair π L φ m x))
  simp only [h1, h2] at hsel
  by_cases hU : M < offerCost π L φ m (selectedPair π L φ m x) x
  · simp only [hU, ↓reduceIte] at hsel ⊢
    unfold endSum
    linarith [Finset.sum_nonneg (fun c (_ : c ∈ Finset.univ) => hnn c)]
  · simp only [hU, ↓reduceIte]
    have := Finset.sum_nonneg (fun c (_ : c ∈ Finset.univ) => hnn c)
    linarith

/-- The mean of the middle integrand at a fixed phase. -/
theorem phase_bound (π : RoadPair P g n) {L : ℕ} (φ : ℝ) (m : ℤ) {C₀ E M : ℝ}
    (hZ : letI := worldMeasurableSpace π.U BlockLabel; ∀ i, Measurable (crossingCost π L φ i))
    (hint : letI := worldMeasurableSpace π.U BlockLabel; ∀ i,
      ∫⁻ x, ENNReal.ofReal |crossingCost π L φ i x| ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal
      C₀)
    (hE₁ : letI := worldMeasurableSpace π.U BlockLabel;
      ∫⁻ y, ENNReal.ofReal (if M < endSum π L φ (selectedEnd π L φ m y) y then
        endSum π L φ (selectedEnd π L φ m y) y else 0) ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal
        E)
    (hE₂ : letI := worldMeasurableSpace π.U BlockLabel;
      ∫⁻ y, ENNReal.ofReal (if M < endSum π L φ (selectedEnd π L φ (m + 1) y) y then
        endSum π L φ (selectedEnd π L φ (m + 1) y) y else 0) ∂(worldLaw P π.U BlockLabel) ≤
        ENNReal.ofReal E)
    (hU : letI := worldMeasurableSpace π.U BlockLabel; ∀ c : Fin 4,
      Measurable (offerCost π L φ m c) ∧
      IndepFun (offerCost π L φ m c)
        (fun (x : World π.U BlockLabel)
          (i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L))) =>
            crossingCost π L φ (i : ℤ) x)
        (worldLaw P π.U BlockLabel)) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∫⁻ x, ENNReal.ofReal
        (if M < offerCost π L φ m (selectedPair π L φ m x) x then
          ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
            (if M < crossingCost π L φ i x then max (crossingCost π L φ i x) 0 else 0)
        else 0) ∂(worldLaw P π.U BlockLabel) ≤
      ENNReal.ofReal E + ENNReal.ofReal E +
        ∑ c : Fin 4, worldLaw P π.U BlockLabel {x | M < offerCost π L φ m c x} *
          (((36 * L : ℕ) : ℝ≥0∞) * ENNReal.ofReal C₀) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have hprob := EndTailAux.isProbabilityMeasure_worldLaw P π.U BlockLabel
  -- the three summands of the pointwise bound
  let e₁ : World π.U BlockLabel → ℝ≥0∞ := fun x => ENNReal.ofReal
    (if M < endSum π L φ (selectedEnd π L φ m x) x then endSum π L φ (selectedEnd π L φ m x) x else
    0)
  let e₂ : World π.U BlockLabel → ℝ≥0∞ := fun x => ENNReal.ofReal
    (if M < endSum π L φ (selectedEnd π L φ (m + 1) x) x then
      endSum π L φ (selectedEnd π L φ (m + 1) x) x else 0)
  let h : Fin 4 → World π.U BlockLabel → ℝ≥0∞ := fun c x => ENNReal.ofReal
    (if M < offerCost π L φ m c x then
      ∑ i ∈ Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L),
        max (crossingCost π L φ i x) 0 else 0)
  have he₁ : Measurable e₁ := measurable_endTerm π L φ m M hZ
  have he₂ : Measurable e₂ := measurable_endTerm π L φ (m + 1) M hZ
  have hh : ∀ c, Measurable (h c) := by
    intro c
    obtain ⟨hUc, -⟩ := hU c
    refine Measurable.ennreal_ofReal (Measurable.ite (measurableSet_lt measurable_const hUc) ?_
      measurable_const)
    exact Finset.measurable_sum _ fun i _ => (hZ i).max measurable_const
  have hpt : ∀ x, ENNReal.ofReal
      (if M < offerCost π L φ m (selectedPair π L φ m x) x then
        ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
          (if M < crossingCost π L φ i x then max (crossingCost π L φ i x) 0 else 0)
      else 0) ≤ e₁ x + (e₂ x + ∑ c, h c x) := by
    intro x
    have hle := integrand_le π (L := L) φ m M x
    have hnn : ∀ c : Fin 4, 0 ≤ (if M < offerCost π L φ m c x then
        ∑ i ∈ Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L),
          max (crossingCost π L φ i x) 0 else 0) := fun c => by
      split_ifs
      · exact Finset.sum_nonneg fun i _ => le_max_right _ _
      · exact le_rfl
    have hE₁ : 0 ≤ (if M < endSum π L φ (selectedEnd π L φ m x) x then
        endSum π L φ (selectedEnd π L φ m x) x else 0) := by
      split_ifs
      · exact EndTailAux.endSum_nonneg π L φ _ x
      · exact le_rfl
    have hE₂ : 0 ≤ (if M < endSum π L φ (selectedEnd π L φ (m + 1) x) x then
        endSum π L φ (selectedEnd π L φ (m + 1) x) x else 0) := by
      split_ifs
      · exact EndTailAux.endSum_nonneg π L φ _ x
      · exact le_rfl
    calc _ ≤ ENNReal.ofReal ((if M < endSum π L φ (selectedEnd π L φ m x) x then
            endSum π L φ (selectedEnd π L φ m x) x else 0) +
          ((if M < endSum π L φ (selectedEnd π L φ (m + 1) x) x then
            endSum π L φ (selectedEnd π L φ (m + 1) x) x else 0) +
          ∑ c : Fin 4, (if M < offerCost π L φ m c x then
            ∑ i ∈ Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L),
              max (crossingCost π L φ i x) 0 else 0))) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = e₁ x + (e₂ x + ∑ c, h c x) := by
          rw [ENNReal.ofReal_add hE₁ (add_nonneg hE₂ (Finset.sum_nonneg fun c _ => hnn c)),
            ENNReal.ofReal_add hE₂ (Finset.sum_nonneg fun c _ => hnn c),
            ENNReal.ofReal_sum_of_nonneg fun c _ => hnn c]
  have hmeas : ∀ c ∈ (Finset.univ : Finset (Fin 4)), Measurable (h c) := fun c _ => hh c
  calc _ ≤ ∫⁻ x, (e₁ x + (e₂ x + ∑ c, h c x)) ∂(worldLaw P π.U BlockLabel) := lintegral_mono hpt
    _ = ∫⁻ x, e₁ x ∂(worldLaw P π.U BlockLabel) + (∫⁻ x, e₂ x ∂(worldLaw P π.U BlockLabel) +
          ∑ c, ∫⁻ x, h c x ∂(worldLaw P π.U BlockLabel)) := by
        rw [lintegral_add_left he₁, lintegral_add_left he₂, lintegral_finsetSum _ hmeas]
    _ ≤ ENNReal.ofReal E + (ENNReal.ofReal E + ∑ c : Fin 4, worldLaw P π.U BlockLabel {x | M <
    offerCost π L φ m c x} *
          (((36 * L : ℕ) : ℝ≥0∞) * ENNReal.ofReal C₀)) := by
        refine add_le_add hE₁ (add_le_add hE₂ (Finset.sum_le_sum fun c _ => ?_))
        obtain ⟨hUc, hind⟩ := hU c
        refine (lintegral_indicator_mul_sum_le (worldLaw P π.U BlockLabel)
          (Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L))
          (offerCost π L φ m c) (fun i => crossingCost π L φ i) hUc hZ M C₀ hind hint).trans ?_
        gcongr
        exact_mod_cast card_Ioo_pairEnds_le L m c
    _ = _ := by ring

/-- The assembly over the phases: the phase average of the middle term is at most
`(4 D + 144 L C_a C_o) / T`, where `2 D / M` bounds each end term, `C_a` bounds `E |Z_i|` and `C_o
  / T` bounds the phase
average of `P(U > T)`. -/
theorem middle_main (π : RoadPair P g n) {L : ℕ} (φ : ℕ → ℝ) (m : ℤ) {q_s : ℕ} (hq : 0 < q_s)
    {C_a C_o D T M : ℝ} (hCa : 0 ≤ C_a) (hCo : 0 ≤ C_o) (hD : 0 ≤ D) (hT : 0 < T) (hM : T ≤ M)
    (hZ : letI := worldMeasurableSpace π.U BlockLabel;
      ∀ a < q_s, ∀ i, Measurable (crossingCost π L (φ a) i))
    (hint : letI := worldMeasurableSpace π.U BlockLabel; ∀ a < q_s, ∀ i,
      ∫⁻ x, ENNReal.ofReal |crossingCost π L (φ a) i x| ∂(worldLaw P π.U BlockLabel) ≤
      ENNReal.ofReal C_a)
    (hE₁ : letI := worldMeasurableSpace π.U BlockLabel; ∀ a < q_s,
      ∫⁻ y, ENNReal.ofReal (if M < endSum π L (φ a) (selectedEnd π L (φ a) m y) y then
        endSum π L (φ a) (selectedEnd π L (φ a) m y) y else 0) ∂(worldLaw P π.U BlockLabel) ≤
          ENNReal.ofReal (2 * D / M))
    (hE₂ : letI := worldMeasurableSpace π.U BlockLabel; ∀ a < q_s,
      ∫⁻ y, ENNReal.ofReal (if M < endSum π L (φ a) (selectedEnd π L (φ a) (m + 1) y) y then
        endSum π L (φ a) (selectedEnd π L (φ a) (m + 1) y) y else 0) ∂(worldLaw P π.U BlockLabel) ≤
          ENNReal.ofReal (2 * D / M))
    (hU : letI := worldMeasurableSpace π.U BlockLabel; ∀ a < q_s, ∀ c : Fin 4,
      Measurable (offerCost π L (φ a) m c) ∧
      IndepFun (offerCost π L (φ a) m c)
        (fun (x : World π.U BlockLabel)
          (i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L))) =>
            crossingCost π L (φ a) (i : ℤ) x)
        (worldLaw P π.U BlockLabel))
    (hO : letI := worldMeasurableSpace π.U BlockLabel; ∀ c : Fin 4,
      (q_s : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q_s,
        worldLaw P π.U BlockLabel {x | T < offerCost π L (φ a) m c x} ≤ ENNReal.ofReal (C_o / T)) :
    letI := worldMeasurableSpace π.U BlockLabel
    (q_s : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q_s, ∫⁻ x, ENNReal.ofReal
        (if M < offerCost π L (φ a) m (selectedPair π L (φ a) m x) x then
          ∑ i ∈ Finset.Ico (selectedEnd π L (φ a) m x) (selectedEnd π L (φ a) (m + 1) x),
            (if M < crossingCost π L (φ a) i x then max (crossingCost π L (φ a) i x) 0 else 0)
        else 0) ∂(worldLaw P π.U BlockLabel) ≤
      ENNReal.ofReal ((4 * D + 144 * (L : ℝ) * C_a * C_o) / T) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have hMpos : 0 < M := lt_of_lt_of_le hT hM
  have hphase := fun a (ha : a < q_s) => phase_bound π (L := L) (φ a) m (hZ a ha) (hint a ha)
    (hE₁ a ha) (hE₂ a ha) (hU a ha)
  have havg := phase_average_le hq
    (fun a => ∫⁻ x, ENNReal.ofReal
        (if M < offerCost π L (φ a) m (selectedPair π L (φ a) m x) x then
          ∑ i ∈ Finset.Ico (selectedEnd π L (φ a) m x) (selectedEnd π L (φ a) (m + 1) x),
            (if M < crossingCost π L (φ a) i x then max (crossingCost π L (φ a) i x) 0 else 0)
        else 0) ∂(worldLaw P π.U BlockLabel))
    (ENNReal.ofReal (2 * D / M)) (((36 * L : ℕ) : ℝ≥0∞) * ENNReal.ofReal C_a)
    (ENNReal.ofReal (C_o / T))
    (fun a c => worldLaw P π.U BlockLabel {x | M < offerCost π L (φ a) m c x}) hphase
    (fun c => le_trans (mul_le_mul_right (Finset.sum_le_sum fun a _ =>
      measure_mono fun x hx => lt_of_le_of_lt hM hx) _) (hO c))
  refine havg.trans ?_
  have hK : ((36 * L : ℕ) : ℝ≥0∞) * ENNReal.ofReal C_a = ENNReal.ofReal (36 * (L : ℝ) * C_a) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    ring
  have h4 : ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have hle : ENNReal.ofReal (2 * D / M) ≤ ENNReal.ofReal (2 * D / T) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hT hM)
  calc ENNReal.ofReal (2 * D / M) + ENNReal.ofReal (2 * D / M) +
        ∑ _c : Fin 4, ENNReal.ofReal (C_o / T) * (((36 * L : ℕ) : ℝ≥0∞) * ENNReal.ofReal C_a)
      ≤ ENNReal.ofReal (2 * D / T) + ENNReal.ofReal (2 * D / T) +
        ∑ _c : Fin 4, ENNReal.ofReal (C_o / T) * (((36 * L : ℕ) : ℝ≥0∞) * ENNReal.ofReal C_a) := by
        gcongr
    _ = ENNReal.ofReal ((4 * D + 144 * (L : ℝ) * C_a * C_o) / T) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h4, hK,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

end AhlbergHoffman.Strict.Improvement.MiddleTermBoundAux
