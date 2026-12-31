/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Moment.Packing
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! The approach count under arbitrary exterior weights (pl:3833–3840, 3986–3990). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private noncomputable def momentIndicator {Ω : Type*} (A : Set Ω) : Ω → ℝ≥0∞ :=
  A.indicator (fun _ => 1)

private noncomputable def momentCount {α Ω : Type*} (Z : Finset α) (A : α → Set Ω)
    (ω : Ω) : ℝ≥0∞ :=
  ∑ z ∈ Z, momentIndicator (A z) ω

private theorem momentIndicator_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    (hA : MeasurableSet A) : Measurable (momentIndicator A) :=
  measurable_const.indicator hA

private theorem momentCount_measurable {α Ω : Type*} [MeasurableSpace Ω] (Z : Finset α)
    (A : α → Set Ω) (hA : ∀ z ∈ Z, MeasurableSet (A z)) : Measurable (momentCount Z A) :=
  Finset.measurable_sum Z fun z hz => momentIndicator_measurable (hA z hz)

open Classical in
private theorem momentCount_eq_card {α Ω : Type*} (Z : Finset α) (A : α → Set Ω) (ω : Ω) :
    momentCount Z A ω = ((Z.filter (fun z => ω ∈ A z)).card : ℝ≥0∞) := by
  classical
  simp only [momentCount, momentIndicator, indicator, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter, apply_ite, Nat.cast_one, Nat.cast_zero]

private theorem momentCount_le_add {α Ω : Type*} (Z U : Finset α) (A A' : α → Set Ω)
    (ω ω' : Ω) (h : ∀ z ∈ Z, z ∉ U → ω ∈ A z → ω' ∈ A' z) :
    momentCount Z A ω ≤ (U.card : ℝ≥0∞) + momentCount Z A' ω' := by
  classical
  rw [momentCount_eq_card, momentCount_eq_card, ← Nat.cast_add]
  apply Nat.cast_le.mpr
  have hs : Z.filter (fun z => ω ∈ A z) ⊆ U ∪ Z.filter (fun z => ω' ∈ A' z) := by
    intro z hz
    obtain ⟨hz, hA⟩ := Finset.mem_filter.mp hz
    by_cases hzU : z ∈ U
    · exact Finset.mem_union_left _ hzU
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h z hz hzU hA⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le ..)

private theorem moment_one_change {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {A D : Set Ω} (hA : MeasurableSet A) (hD : MeasurableSet D)
    {G : Set (Ω × Fresh)} (hG : MeasurableSet G) {T : Ω × Fresh → Ω} (hT : Measurable T)
    {V W : Ω → ℝ≥0∞} (hV : Measurable V) (hW : Measurable W) {CF : ℝ≥0∞}
    (hDensity : (Q.prod freshLaw).map T ≤ CF • Q)
    (hSuccess : ∀ ω ∈ A, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | (ω, u) ∈ G})
    (hChange : ∀ᵐ ω ∂Q, ∀ u, ω ∈ A → (ω, u) ∈ G → T (ω, u) ∈ D ∧ V ω ≤ W (T (ω, u))) :
    ∫⁻ ω, momentIndicator A ω * V ω ∂Q ≤
      (2 * CF) * ∫⁻ ω, momentIndicator D ω * W ω ∂Q := by
  let f (ω : Ω) := momentIndicator A ω * V ω
  let g (ω : Ω) := momentIndicator D ω * W ω
  let s (q : Ω × Fresh) := G.indicator (fun q => f q.1) q
  have hf : Measurable f := (momentIndicator_measurable hA).mul hV
  have hg : Measurable g := (momentIndicator_measurable hD).mul hW
  have hs : Measurable s := (hf.comp measurable_fst).indicator hG
  have hFirst : (∫⁻ ω, f ω ∂Q) ≤ 2 * ∫⁻ q, s q ∂Q.prod freshLaw := by
    rw [lintegral_prod _ hs.aemeasurable]
    have hm : Measurable (fun ω => ∫⁻ u, s (ω, u) ∂freshLaw) := hs.lintegral_prod_right'
    rw [← lintegral_const_mul 2 hm]
    apply lintegral_mono
    intro ω
    change f ω ≤ 2 * ∫⁻ u, s (ω, u) ∂freshLaw
    have hsω : (fun u => s (ω, u)) = {u | (ω, u) ∈ G}.indicator (fun _ => f ω) := by
      ext u
      rfl
    have hGω : MeasurableSet {u | (ω, u) ∈ G} := measurable_prodMk_left hG
    rw [hsω, lintegral_indicator_const hGω]
    by_cases hω : ω ∈ A
    · calc
        f ω = 2 * (f ω * (1 / 2 : ℝ≥0∞)) := by
          rw [mul_left_comm]
          rw [div_eq_mul_inv, one_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
        _ ≤ _ := by gcongr; exact hSuccess ω hω
    · simp [f, momentIndicator, hω]
  have hSecond : (∫⁻ q, s q ∂Q.prod freshLaw) ≤ CF * ∫⁻ ω, g ω ∂Q := by
    have hpt : ∀ᵐ q ∂Q.prod freshLaw, s q ≤ g (T q) := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hs (hg.comp hT))).2
      filter_upwards [hChange] with ω hω
      exact Eventually.of_forall fun u => by
        by_cases hAω : ω ∈ A <;> by_cases hGω : (ω, u) ∈ G
        · obtain ⟨hDω, hWω⟩ := hω u hAω hGω
          simpa [f, g, s, momentIndicator, hAω, hGω, hDω] using hWω
        all_goals simp [f, s, momentIndicator, hAω, hGω]
    calc
      _ ≤ ∫⁻ q, g (T q) ∂Q.prod freshLaw := lintegral_mono_ae hpt
      _ = ∫⁻ ω, g ω ∂(Q.prod freshLaw).map T := (lintegral_map hg hT).symm
      _ ≤ ∫⁻ ω, g ω ∂CF • Q := lintegral_mono' hDensity le_rfl
      _ = _ := lintegral_smul_measure CF g
  change (∫⁻ ω, f ω ∂Q) ≤ (2 * CF) * ∫⁻ ω, g ω ∂Q
  rw [mul_assoc]
  exact hFirst.trans (by gcongr)

private theorem moment_count_step {α Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
 (Z : Finset α) (A A' D : α → Set Ω)
    (hA : ∀ z ∈ Z, MeasurableSet (A z)) (hA' : ∀ z ∈ Z, MeasurableSet (A' z))
    (hD : ∀ z ∈ Z, MeasurableSet (D z))
    (G : α → Set (Ω × Fresh)) (hG : ∀ z ∈ Z, MeasurableSet (G z))
    (T : α → Ω × Fresh → Ω) (hT : ∀ z ∈ Z, Measurable (T z)) (CF K M : ℝ≥0∞) (j : ℕ)
    (hDensity : ∀ z ∈ Z, (Q.prod freshLaw).map (T z) ≤ CF • Q)
    (hSuccess : ∀ z ∈ Z, ∀ ω ∈ A z, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | (ω, u) ∈ G z})
    (hChange : ∀ z ∈ Z, ∀ᵐ ω ∂Q, ∀ u, ω ∈ A z → (ω, u) ∈ G z →
      T z (ω, u) ∈ D z ∧ momentCount Z A ω ≤ K + momentCount Z A' (T z (ω, u)))
    (hMult : ∀ ω, momentCount Z D ω ≤ M) :
    ∫⁻ ω, momentCount Z A ω ^ (j + 1) ∂Q ≤
      (2 * CF * M) * ∫⁻ ω, (K + momentCount Z A' ω) ^ j ∂Q := by
  let V (ω : Ω) := momentCount Z A ω ^ j
  let W (ω : Ω) := (K + momentCount Z A' ω) ^ j
  have hV : Measurable V := (momentCount_measurable Z A hA).pow_const _
  have hW : Measurable W := (measurable_const.add (momentCount_measurable Z A' hA')).pow_const _
  have hLeft (z : α) (hz : z ∈ Z) : Measurable (fun ω => momentIndicator (A z) ω * V ω) :=
    (momentIndicator_measurable (hA z hz)).mul hV
  have hRight (z : α) (hz : z ∈ Z) : Measurable (fun ω => momentIndicator (D z) ω * W ω) :=
    (momentIndicator_measurable (hD z hz)).mul hW
  calc
    _ = ∫⁻ ω, ∑ z ∈ Z, momentIndicator (A z) ω * V ω ∂Q := by
      apply lintegral_congr
      intro ω
      rw [← Finset.sum_mul, pow_succ']
      rfl
    _ = ∑ z ∈ Z, ∫⁻ ω, momentIndicator (A z) ω * V ω ∂Q := lintegral_finsetSum Z hLeft
    _ ≤ ∑ z ∈ Z, (2 * CF) * ∫⁻ ω, momentIndicator (D z) ω * W ω ∂Q := by
      apply Finset.sum_le_sum
      intro z hz
      apply moment_one_change Q (hA z hz) (hD z hz) (hG z hz) (hT z hz) hV hW
        (hDensity z hz) (hSuccess z hz)
      filter_upwards [hChange z hz] with ω hω
      intro u ha hg
      obtain ⟨hd, hle⟩ := hω u ha hg
      exact ⟨hd, pow_le_pow_left hle j⟩
    _ = (2 * CF) * ∫⁻ ω, momentCount Z D ω * W ω ∂Q := by
      rw [← Finset.mul_sum, ← lintegral_finsetSum Z hRight]
      congr 1
      apply lintegral_congr
      intro ω
      exact (Finset.sum_mul ..).symm
    _ ≤ _ := by
      change _ ≤ (2 * CF * M) * ∫⁻ ω, W ω ∂Q
      rw [mul_assoc (2 * CF) M, ← lintegral_const_mul M hW]
      have h := lintegral_mono (μ := Q) (f := fun ω => momentCount Z D ω * W ω)
        (g := fun ω => M * W ω) (fun ω => mul_le_mul' (hMult ω) le_rfl)
      exact mul_le_mul' le_rfl h

private theorem moment_shift_bound {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {V : Ω → ℝ≥0∞} (hV : Measurable V) (K C : ℝ≥0∞) (j : ℕ)
    (h : ∫⁻ ω, V ω ^ j ∂Q ≤ C) :
    ∫⁻ ω, (K + V ω) ^ j ∂Q ≤ 2 ^ j * (K ^ j + C) := by
  have hp : ∀ ω, (K + V ω) ^ j ≤ 2 ^ j * (K ^ j + V ω ^ j) := by
    intro ω
    rcases le_total K (V ω) with hv | hv
    · calc
        _ ≤ (V ω + V ω) ^ j := pow_le_pow_left (add_le_add_left hv _) _
        _ = 2 ^ j * V ω ^ j := by rw [← two_mul, mul_pow]
        _ ≤ _ := mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le)
    · calc
        _ ≤ (K + K) ^ j := pow_le_pow_left (add_le_add_right hv _) _
        _ = 2 ^ j * K ^ j := by rw [← two_mul, mul_pow]
        _ ≤ _ := mul_le_mul' le_rfl (le_add_of_nonneg_right zero_le)
  refine (lintegral_mono hp).trans ?_
  have hVj : Measurable (fun ω => V ω ^ j) := hV.pow_const _
  have hSum : Measurable (fun ω => K ^ j + V ω ^ j) := measurable_const.add hVj
  rw [lintegral_const_mul _ hSum, lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  gcongr

private theorem moment_test_inter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hB : MeasurableSet B) (ε : ℝ)
    (hAprob : ENNReal.ofReal (1 - ε / 2) ≤ P A)
    (hBprob : ENNReal.ofReal (1 - ε / 2) ≤ P B) :
    ENNReal.ofReal (1 - ε) ≤ P (A ∩ B) := by
  by_cases hε : 1 - ε ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hε]
    exact zero_le
  have hn : 0 ≤ 1 - ε / 2 := by linarith
  have toReal_le {E : Set Ω} (hE : ENNReal.ofReal (1 - ε / 2) ≤ P E) :
      1 - ε / 2 ≤ P.real E := by
    simpa only [Measure.real, ENNReal.toReal_ofReal hn] using
      ENNReal.toReal_mono (measure_ne_top P E) hE
  have hUnion : P.real (A ∪ B) ≤ 1 := by
    exact (measureReal_mono (subset_univ (A ∪ B)) (μ := P)).trans_eq (by simp)
  have heq := measureReal_union_add_inter (μ := P) (s := A) hB
  have hr : 1 - ε ≤ P.real (A ∩ B) := by
    linarith only [heq, hUnion, toReal_le hAprob, toReal_le hBprob]
  exact (ENNReal.ofReal_le_ofReal hr).trans ENNReal.ofReal_toReal_le

/-- The statement assumed as `h_approach_make_of_useful` in `approach_moment_of_useful_of_inputs`.
-/
private abbrev ApproachMakeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
          ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ) (Gstar : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1))
            (T : ∀ (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ), LocalChange (fun _ : Edge 1 => F)
              (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1) (ENNReal.ofReal CF)),
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
            ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
            1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
            2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
            hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
            ∀ κ y : ℤ,
              MeasurableSet (Gstar k t ρ κ y) ∧
              IsDeterminedOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 3)ᶜ (Gstar k t ρ κ y) ∧
              ENNReal.ofReal (1 - ξ) ≤ P (Gstar k t ρ κ y) ∧
              (T k t ρ κ y).IsDecreasing ∧
              (T k t ρ κ y).ReadsOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1)ᶜ ∧
              ∀ ω ∈ Gstar k t ρ κ y, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | MakeGood μ t (k ^ 19) ρ (b k t
                ρ) κ y
                (hgt k t ρ) Hmax M₀ ((T k t ρ κ y).toFun (ω, u))}

/-- The statement assumed as `h_scaleR_growth` in `approach_moment_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP :
            IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The conclusion of `approach_moment_of_useful_of_inputs`. -/
private abbrev ApproachMomentOfUsefulOfInputsConclusion (F : Measure ℝ≥0)
    (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∀ C₀ : ℝ, 10 ≤ C₀ → ∀ Dstar : ℕ, 1 ≤ Dstar → ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ ρ₀ : ℕ, ∃ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - ε) ≤ P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)),
        (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          Dstar) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator
            (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal C

open Classical in
/-- The proof of `approach_moment_of_useful_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem approach_moment_of_useful_of_inputs_core
    (h_approach_make_of_useful : ApproachMakeOfUsefulInput) (h_scaleR_growth : ScaleRGrowthInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ApproachMomentOfUsefulOfInputsConclusion F P μ := by
  unfold ApproachMomentOfUsefulOfInputsConclusion
  intro C₀ hC₀ Dstar _ j hj ε hε
  clear hj
  revert ε hε C₀ hC₀
  induction j with
  | zero =>
    intro C₀ _ ε hε
    refine ⟨1, zero_lt_one, 0, 0, fun _ _ _ _ _ => univ, ?_, ?_⟩
    · exact fun _ _ _ _ _ => ⟨MeasurableSet.univ, fun _ _ _ => Iff.rfl⟩
    · intro k _ t _ ρ _ _
      refine ⟨fun _ _ => ?_, fun _ _ _ _ _ _ _ _ _ => ?_⟩
      · rw [measure_univ, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hε])
      · simp
  | succ j ih =>
    intro C₀ hC₀ ε hε
    have hε₂ : 0 < ε / 2 := half_pos hε
    obtain ⟨Hmax, CF, hHmax, _hCF, kMake, ρMake, b, hgt, Gstar, Tc, hMake⟩ :=
      h_approach_make_of_useful F hU P hP μ hμ (100 * C₀) (by linarith) (ε / 2) hε₂
    let C₀' := Hmax + 10 * C₀
    obtain ⟨Cprev, _hCprev, kPrev, ρPrev, Gprev, hGprev, hPrev⟩ :=
      ih C₀' (by dsimp only [C₀']; linarith only [hC₀, hHmax]) (ε / 2) hε₂
    obtain ⟨c, hc, hGrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_ge ((1 / c) ^ (4 : ℝ))
    obtain ⟨M, hM⟩ := card_forcedEvent_le C₀ hC₀ Dstar
    let K : ℝ≥0∞ := ((51 * Dstar : ℕ) : ℝ≥0∞)
    let Bnd : ℝ≥0∞ := 2 * ENNReal.ofReal CF * M *
      (2 ^ j * (K ^ j + ENNReal.ofReal Cprev)) + 1
    have hBnd : Bnd ≠ ⊤ := by
      dsimp only [Bnd, K]
      finiteness
    have hBndpos : 0 < Bnd := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left zero_le)
    let G (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ) :=
      if kMake ≤ k ∧ |t| ≤ 5 / 4 ∧ ρMake ≤ ρ ∧
          ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ)
      then Gstar k t ρ κ y ∩ Gprev k t ρ κ y else univ
    refine ⟨Bnd.toReal, ENNReal.toReal_pos hBndpos.ne' hBnd, max (max kMake kPrev) (max 1 N),
      max (max ρMake ρPrev) 1, G, ?_, ?_⟩
    · intro k t ρ κ y
      dsimp only [G]
      split
      · rename_i h
        obtain ⟨_, hbρ, _, _, hstar⟩ := hMake k h.1 t h.2.1 ρ h.2.2.1 h.2.2.2
        obtain ⟨hms, hreads, _, _, _, _⟩ := hstar κ y
        have hW : 0 ≤ scaleW μ (ρ * k ^ 19 : ℕ) t := sq_nonneg _
        have hsub := approach_bandEdges_subset_boxEdges (μ := μ) (t := t) (L := k ^ 19)
          (κ := κ) (y := y) (show b k t ρ ≤ ρ by omega) (by norm_num : (3 : ℝ) ≤ 4)
          (show 0 ≤ scaleW μ (ρ * (k ^ 19 : ℕ)) t by exact_mod_cast hW)
        refine ⟨hms.inter (hGprev k t ρ κ y).1, ?_⟩
        intro ω ω' hEq
        exact and_congr (hreads ω ω' (fun e he =>
          hEq e (not_not.mpr (hsub (not_not.mp he))))) ((hGprev k t ρ κ y).2 ω ω' hEq)
      · exact ⟨MeasurableSet.univ, fun _ _ _ => Iff.rfl⟩
    · intro k hk t ht ρ hρ hsize
      have hkMake : kMake ≤ k := by omega
      have hkPrev : kPrev ≤ k := by omega
      have hρMake : ρMake ≤ ρ := by omega
      have hρPrev : ρPrev ≤ ρ := by omega
      have hk₁ : 1 ≤ k := by omega
      have hρ₁ : 1 ≤ ρ := by omega
      let L := k ^ 19
      have hkL : k ≤ L := by
        simpa only [pow_one] using (pow_le_pow_right hk₁ (by decide : 1 ≤ (19 : ℕ)))
      have hL : 1 ≤ L := hk₁.trans hkL
      let r : ℝ := ((ρ * L : ℕ) : ℝ)
      have hkr : (k : ℝ) ≤ r := by
        exact Nat.cast_le.mpr (hkL.trans (by simpa only [one_mul] using Nat.mul_le_mul_right L hρ₁))
      have hr : 1 ≤ r := (by exact_mod_cast hk₁ : (1 : ℝ) ≤ k).trans hkr
      have hNr : (N : ℝ) ≤ r := (by exact_mod_cast (show N ≤ k by omega) : (N : ℝ) ≤ k).trans hkr
      have hSmall := Real.rpow_le_rpow (by positivity : 0 ≤ (1 / c) ^ (4 : ℝ)) (hN.trans hNr)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / c), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at hSmall
      have hR : 1 ≤ scaleR μ r t := by
        exact ((div_le_iff₀' hc).mp hSmall).trans (hGrowth t ht 1 r le_rfl hr).2.2
      have hQ : 0 < scaleR μ r t := zero_lt_one.trans_le hR
      have hW : 1 ≤ scaleW μ r t := by
        rw [scaleW, ← one_pow 2]
        exact pow_le_pow_left₀ zero_le_one hR 2
      obtain ⟨hb, hbρ, hh, hhH, hstar⟩ := hMake k hkMake t ht ρ hρMake hsize
      obtain ⟨hprevProb, hprevMom⟩ := hPrev k hkPrev t ht ρ hρPrev hsize
      have hG (κ y : ℤ) : G k t ρ κ y = Gstar k t ρ κ y ∩ Gprev k t ρ κ y :=
        ite_eq_left ⟨hkMake, ht, hρMake, hsize⟩
      refine ⟨fun κ y => ?_, ?_⟩
      · rw [hG κ y]
        exact moment_test_inter P (hGprev k t ρ κ y).1 ε (hstar κ y).2.2.1 (hprevProb κ y)
      intro i₀ i₁ Z hwindow hpack x f g hfin
      let box (z : ℤ × ℤ) := approachBoxEdges μ t L ρ z.1 z.2
      let S : Set (Edge 1) := ⋃ z ∈ Z, box z
      let R := refill S x
      let Q₀ := Measure.infinitePi (fun _ : Edge 1 => F)
      let Q := Q₀.map R
      have hRmeas : Measurable R := (measurable_refill S).comp measurable_prodMk_left
      let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Q₀.map R))
      let A (z : ℤ × ℤ) := approachEvent μ t L i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1 z.2
      let A' (z : ℤ × ℤ) := approachEvent μ t L i₀ i₁ f g ρ C₀' z.1 z.2 ∩ Gprev k t ρ z.1 z.2
      let D (z : ℤ × ℤ) := forcedEvent μ t L i₀ i₁ f g ρ C₀ z.1 z.2
      let T (z : ℤ × ℤ) := (Tc k t ρ z.1 z.2).toFun
      let Good (z : ℤ × ℤ) :=
        {q | MakeGood μ t L ρ (b k t ρ) z.1 z.2 (hgt k t ρ) Hmax (100 * C₀) (T z q)}
      have hAm (z : ℤ × ℤ) (_hz : z ∈ Z) : MeasurableSet (A z) := by
        rw [show A z = _ ∩ G k t ρ z.1 z.2 from rfl, hG]
        exact (measurableSet_approachEvent ..).inter ((hstar z.1 z.2).1.inter (hGprev k t ρ z.1
          z.2).1)
      have hA'm (z : ℤ × ℤ) (_hz : z ∈ Z) : MeasurableSet (A' z) :=
        (measurableSet_approachEvent ..).inter (hGprev k t ρ z.1 z.2).1
      have hDm (z : ℤ × ℤ) (_hz : z ∈ Z) : MeasurableSet (D z) := measurableSet_forcedEvent ..
      have hTm (z : ℤ × ℤ) : Measurable (T z) := (Tc k t ρ z.1 z.2).measurable_toFun
      have hGm (z : ℤ × ℤ) (_hz : z ∈ Z) : MeasurableSet (Good z) :=
        hTm z (measurableSet_makeGood ..)
      have hW' : 1 ≤ scaleW μ (ρ * (L : ℕ)) t := by simpa only [r, Nat.cast_mul] using hW
      have hQ' : 0 < scaleR μ (ρ * (L : ℕ)) t := by simpa only [r, Nat.cast_mul] using hQ
      have hBand (z : ℤ × ℤ) : bandEdges μ t L ρ (b k t ρ) z.1 z.2 1 ⊆ box z :=
        approach_bandEdges_subset_boxEdges (by omega) (by norm_num) (zero_le_one.trans hW')
      have hDensity (z : ℤ × ℤ) (hz : z ∈ Z) :
          (Q.prod freshLaw).map (T z) ≤ ENNReal.ofReal CF • Q := by
        have hsub : bandEdges μ t L ρ (b k t ρ) z.1 z.2 1 ⊆ S :=
          (hBand z).trans (subset_iUnion₂_of_subset z hz (Subset.rfl))
        have hm := ((Tc k t ρ z.1 z.2).mono hsub).cond_map_le x
        rw [show Q.prod freshLaw = (Q₀.prod freshLaw).map (Prod.map R id) by
          simpa only [Q, Measure.map_id] using
            Measure.map_prod_map Q₀ freshLaw hRmeas measurable_id,
          Measure.map_map (hTm z) (hRmeas.prodMap measurable_id)]
        exact hm
      have hSuccess (z : ℤ × ℤ) (_hz : z ∈ Z) (ω : Config 1) (hω : ω ∈ A z) :
          (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | (ω, u) ∈ Good z} := by
        have hmem := hω.2
        rw [hG] at hmem
        exact (hstar z.1 z.2).2.2.2.2.2 ω hmem.1
      have hFin (J : Fin 2) : ∀ᵐ ω ∂Q,
          layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
          layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊥ := by
        have hm := measurable_layeredValue μ t L i₀ i₁ (f J) (g J)
        have hset : MeasurableSet {ω | layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
            layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊥} :=
          (measurableSet_eq_fun hm measurable_const).compl.inter
            (measurableSet_eq_fun hm measurable_const).compl
        exact (ae_map_iff hRmeas.aemeasurable hset).2 (hfin J)
      have hChange (z : ℤ × ℤ) (hz : z ∈ Z) : ∀ᵐ ω ∂Q, ∀ u, ω ∈ A z →
          (ω, u) ∈ Good z → T z (ω, u) ∈ D z ∧
          momentCount Z A ω ≤ K + momentCount Z A' (T z (ω, u)) := by
        filter_upwards [ae_all_iff.2 hFin] with ω hω
        intro u ha hgood
        let ω' := T z (ω, u)
        have hout : ∀ e ∉ bandEdges μ t L ρ (b k t ρ) z.1 z.2 1, ω' e = ω e :=
          (Tc k t ρ z.1 z.2).apply_of_notMem (ω, u)
        have hle : ∀ e, ω' e ≤ ω e := (hstar z.1 z.2).2.2.2.1 (ω, u)
        obtain ⟨hforce, _, hpersist⟩ := approachEvent_effect μ t ht L hL i₀ i₁ f g ρ (b k t ρ)
          hb hbρ C₀ (hgt k t ρ) Hmax hC₀ hQ' hW'
          (by simpa only [L, Nat.cast_mul, ← mul_assoc, show (2 * 100 : ℝ) = 200 by norm_num] using
            hh)
          (by simpa only [r, Nat.cast_mul] using hhH) z.1 z.2 (hwindow z hz).1 (hwindow z hz).2
          ω ω' hle hout hω ha.1 hgood
        refine ⟨hforce, ?_⟩
        let U := Z.filter fun w => ∃ e ∈ box w, e ∈ box z
        have hU : U.card ≤ 51 * Dstar := approach_card_boxes_meeting_box hL hρ₁
          (zero_lt_one.trans_le hW') Z
          (by simpa only [L, Nat.cast_mul] using hpack) z
        have hK : (U.card : ℝ≥0∞) ≤ K := Nat.cast_le.mpr hU
        refine (momentCount_le_add Z U A A' ω ω' ?_).trans
          (add_le_add_left hK _)
        intro w hw hwU hwA
        have htest : ω ∈ Gprev k t ρ w.1 w.2 := by
          have hmem := hwA.2
          rw [hG] at hmem
          exact hmem.2
        refine ⟨hpersist w.1 w.2 hwA.1, ((hGprev k t ρ w.1 w.2).2 ω' ω ?_).2 htest⟩
        intro e he
        apply hout
        intro heBand
        exact hwU (Finset.mem_filter.mpr ⟨hw, e, not_not.mp he, hBand z heBand⟩)
      have hMult (ω : Config 1) : momentCount Z D ω ≤ (M : ℝ≥0∞) := by
        rw [momentCount_eq_card]
        exact_mod_cast hM μ t L hL i₀ i₁ f g ρ hρ₁ hW' Z hwindow
          (by simpa only [L, Nat.cast_mul] using hpack) ω
      have hOld : ∫⁻ ω, momentCount Z A' ω ^ j ∂Q ≤ ENNReal.ofReal Cprev := by
        rw [lintegral_map ((momentCount_measurable Z A' hA'm).pow_const _) hRmeas]
        exact hprevMom i₀ i₁ Z hwindow hpack x f g hfin
      have hStep := moment_count_step Q Z A A' D hAm hA'm hDm Good hGm T
        (fun z _ => hTm z) (ENNReal.ofReal CF) K M j hDensity hSuccess hChange hMult
      have hShift := moment_shift_bound Q (momentCount_measurable Z A' hA'm) K
        (ENNReal.ofReal Cprev) j hOld
      rw [ENNReal.ofReal_toReal hBnd]
      change (∫⁻ ξ, momentCount Z A (R ξ) ^ (j + 1) ∂Q₀) ≤ Bnd
      rw [← lintegral_map ((momentCount_measurable Z A hAm).pow_const (j + 1)) hRmeas]
      exact hStep.trans ((mul_le_mul' le_rfl hShift).trans le_self_add)

open Classical in
/-- Proposition e:moment, conditional on the published band-change and scale growth results. -/
theorem approach_moment_of_useful_of_inputs
    (h_approach_make_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
          ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ) (Gstar : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1))
            (T : ∀ (k : ℕ) (t : ℝ) (ρ : ℕ) (κ y : ℤ), LocalChange (fun _ : Edge 1 => F)
              (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1) (ENNReal.ofReal CF)),
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
            ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
            1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
            2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
            hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
            ∀ κ y : ℤ,
              MeasurableSet (Gstar k t ρ κ y) ∧
              IsDeterminedOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 3)ᶜ (Gstar k t ρ κ y) ∧
              ENNReal.ofReal (1 - ξ) ≤ P (Gstar k t ρ κ y) ∧
              (T k t ρ κ y).IsDecreasing ∧
              (T k t ρ κ y).ReadsOutside (bandEdges μ t (k ^ 19) ρ (b k t ρ) κ y 1)ᶜ ∧
              ∀ ω ∈ Gstar k t ρ κ y, (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | MakeGood μ t (k ^ 19) ρ (b k t
                ρ) κ y
                (hgt k t ρ) Hmax M₀ ((T k t ρ κ y).toFun (ω, u))})
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP :
            IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ C₀ : ℝ, 10 ≤ C₀ → ∀ Dstar : ℕ, 1 ≤ Dstar → ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ ρ₀ : ℕ, ∃ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - ε) ≤ P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)),
        (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          Dstar) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator
            (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal C :=
  approach_moment_of_useful_of_inputs_core h_approach_make_of_useful h_scaleR_growth F hU P hP μ
    hμ

end FPPCurvature
