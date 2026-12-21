/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.BrownianGrid
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.CommonDrift
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The law of `rbmPosition` has no atoms (packet PK4d, step T4)

Every up-right path to time `t` collects the full drift of its rows, so removing the common drift
`(s / t) g` shifts `rbmPosition` by exactly `g`. Since `g` is Gaussian and independent of the
centred rows, the law of `rbmPosition` has no atoms. Hence the gap probabilities converge at every
threshold.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology

namespace KPZIdentification.RBM.TasepToRbm

open KPZIdentification.RBM.TasepLimit

/-- A common time-dependent shift of all rows shifts the grid recursion. -/
private theorem rbmGridPosition_add (x : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (n m : ℕ) :
    rbmGridPosition x (fun n m => g n m + φ m) n m = rbmGridPosition x g n m + (φ m - φ 0) := by
  induction n generalizing m with
  | zero =>
    simp only [rbmGridPosition]
    ring
  | succ n ih =>
    simp only [rbmGridPosition, ih]
    rw [← min_add_add_right]
    congr 1
    · ring
    · rw [Finset.apply_inf'_eq_inf'_comp _ (· + (φ m - φ 0))
        fun a b => (min_add_add_right a b _).symm]
      refine Finset.inf'_congr _ rfl fun j _ => ?_
      simp only [Function.comp_apply]
      ring

/-- The grid rows read off from centred rows. -/
private noncomputable def centeredGrid {N : ℕ} (t : ℝ≥0) (v : Fin N × Set.Iic t → ℝ)
    (M k m : ℕ) : ℝ :=
  if h : k < N ∧ t * m / M ≤ t then -v (⟨k, h.1⟩, ⟨t * m / M, h.2⟩) else 0

private theorem measurable_centeredGrid {N : ℕ} (t : ℝ≥0) (M k m : ℕ) :
    Measurable fun v : Fin N × Set.Iic t → ℝ => centeredGrid t v M k m := by
  unfold centeredGrid
  split_ifs
  · exact (measurable_pi_apply _).neg
  · exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℤ → Ω → C(ℝ, ℝ)}

omit [IsProbabilityMeasure μ] in
theorem aemeasurable_incrementPosition (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (x : ℕ → ℝ) (t : ℝ≥0) (N M n : ℕ) :
    AEMeasurable (fun ω => incrementPosition x
      (rowIncrement N M (brownianRow (fun j => W j ω) t M)) n) μ :=
  (continuous_incrementPosition x n).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun _ =>
      (aemeasurable_brownianRow hW t M _ _).sub (aemeasurable_brownianRow hW t M _ _))

omit [IsProbabilityMeasure μ] in
theorem aemeasurable_rbmPosition_succ (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    {X0 : ℕ → ℝ} (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    AEMeasurable (fun ω => rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1)) μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun M => aemeasurable_incrementPosition hW (fun k => X0 (k + 1)) t (n + 1) M n)
    (Eventually.of_forall fun ω =>
      tendsto_incrementPosition_brownian (fun j => W j ω) hX0 ht n.lt_succ_self)

omit [MeasurableSpace Ω] in
private theorem incrementPosition_centered (x : ℕ → ℝ) {t : ℝ≥0} (ht : 0 < t) (n : ℕ) {M : ℕ}
    (hM : 0 < M) (ω : Ω) :
    incrementPosition x (rowIncrement (n + 1) M (brownianRow (fun j => W j ω) t M)) n =
      incrementPosition x (rowIncrement (n + 1) M
        (centeredGrid t (fun p => centeredRow W (n + 1) t p ω) M)) n -
        rowAverage W (n + 1) t ω := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let φ : ℕ → ℝ := fun m => -(m / M * rowAverage W (n + 1) t ω)
  have hval (k : Fin (n + 1)) (m : ℕ) (hm : m ≤ M) :
      brownianRow (fun j => W j ω) t M k m =
        centeredGrid t (fun p => centeredRow W (n + 1) t p ω) M k m + φ m := by
    have hmt : t * m / M ≤ t := by
      rw [div_le_iff₀ (by exact_mod_cast hM)]
      have : (m : ℝ≥0) ≤ M := by exact_mod_cast hm
      gcongr
    simp only [centeredGrid, centeredRow, brownianRow, φ]
    rw [dite_eq_left ⟨k.isLt, hmt⟩]
    push_cast
    field_simp
    ring
  have hinc : rowIncrement (n + 1) M (brownianRow (fun j => W j ω) t M) =
      rowIncrement (n + 1) M (fun k m =>
        centeredGrid t (fun p => centeredRow W (n + 1) t p ω) M k m + φ m) := by
    funext p
    simp only [rowIncrement]
    rw [hval p.1 _ (by omega), hval p.1 _ (by omega)]
  rw [hinc, incrementPosition_rowIncrement _ _ n.lt_succ_self, rbmGridPosition_add,
    incrementPosition_rowIncrement _ _ n.lt_succ_self]
  simp only [φ, Nat.cast_zero, zero_div, zero_mul, neg_zero, sub_zero, div_self hM', one_mul]
  ring

/-- **No atoms**: each rescaled RBM position avoids every fixed level almost surely. -/
theorem measure_rbmPosition_eq_zero (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) {X0 : ℕ → ℝ} (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ≥0}
    (ht : 0 < t) (n : ℕ) (a : ℝ) :
    μ {ω | rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) = a} = 0 := by
  let x : ℕ → ℝ := fun k => X0 (k + 1)
  let g : Ω → ℝ := rowAverage W (n + 1) t
  let Φ : ℕ → (Fin (n + 1) × Set.Iic t → ℝ) → ℝ := fun M v =>
    incrementPosition x (rowIncrement (n + 1) M (centeredGrid t v M)) n
  let Q : (Fin (n + 1) × Set.Iic t → ℝ) → ℝ := fun v => limsup (fun M => Φ M v) atTop
  have hQ : Measurable Q := Measurable.limsup fun M =>
    (continuous_incrementPosition x n).measurable.comp
      (measurable_pi_iff.mpr fun _ =>
        (measurable_centeredGrid t M _ _).sub (measurable_centeredGrid t M _ _))
  let V : Ω → Fin (n + 1) × Set.Iic t → ℝ := fun ω p => centeredRow W (n + 1) t p ω
  have hpos (ω : Ω) : Q (V ω) = rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) + g ω := by
    refine Tendsto.limsup_eq ?_
    have h1 := (tendsto_incrementPosition_brownian (fun j => W j ω) hX0 ht
      n.lt_succ_self).add_const (g ω)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [incrementPosition_centered x ht n hM ω]
    exact sub_add_cancel _ _
  have hg : AEMeasurable g μ := by
    have h1 : AEMeasurable (fun ω => ∑ k : Fin (n + 1), W ((k : ℕ) + 1 : ℕ) ω (t : ℝ)) μ :=
      Finset.aemeasurable_fun_sum _ fun k _ => (hW ((k : ℕ) + 1 : ℕ)).1.aemeasurable t
    exact h1.const_mul _
  have hQV : AEMeasurable (Q ∘ V) μ := by
    have h1 : Q ∘ V = fun ω =>
        rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) + g ω := funext hpos
    rw [h1]
    exact (aemeasurable_rbmPosition_succ hW hX0 ht n).add hg
  have hindep : IndepFun (Q ∘ V) g μ :=
    (indepFun_centeredRow_rowAverage hW hind ht).comp hQ measurable_id
  have hB : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = a} :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  have hset : {ω | rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) = a} =
      (fun ω => ((Q ∘ V) ω, g ω)) ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, hpos, add_sub_cancel_right]
  rw [hset, ← Measure.map_apply_of_aemeasurable (hQV.prodMk hg) hB,
    (indepFun_iff_map_prod_eq_prod_map_map hQV hg).mp hindep, Measure.measure_prod_null hB]
  refine Eventually.of_forall fun q => ?_
  have h1 : Prod.mk q ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = a} = {q - a} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  change μ.map g (Prod.mk q ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = a}) = 0
  rw [h1]
  exact map_rowAverage_singleton hW hind n.succ_pos ht _

/-- Small balls around a level have small probability. -/
theorem eventually_measureReal_abs_sub_le (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) {X0 : ℕ → ℝ} (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ≥0}
    (ht : 0 < t) (n : ℕ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, μ.real {ω | |rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) - a| ≤
      1 / ((k : ℝ) + 1)} ≤ η := by
  have hm := aemeasurable_rbmPosition_succ hW hX0 ht n
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun k : ℕ => {ω | |rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) - a| ≤
      1 / ((k : ℝ) + 1)})
    (fun k => nullMeasurableSet_le (by fun_prop) aemeasurable_const)
    (fun k l hkl ω (hω : _ ≤ _) =>
      show _ ≤ _ from hω.trans (Nat.one_div_le_one_div hkl)) ⟨0, measure_ne_top _ _⟩
  have hinter : (⋂ k : ℕ, {ω | |rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) - a| ≤
      1 / ((k : ℝ) + 1)}) ⊆ {ω | rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) = a} := by
    intro ω hω
    have h1 : |rbmPosition (fun j => W j ω) X0 t.coe_nonneg (n + 1) - a| ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k => Set.mem_iInter.mp hω k
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  rw [measure_mono_null hinter (measure_rbmPosition_eq_zero hW hind hX0 ht n a)] at hlim
  filter_upwards [hlim.eventually_le_const (ENNReal.ofReal_pos.mpr hη)] with k hk
  exact ENNReal.toReal_le_of_le_ofReal hη.le hk

end KPZIdentification.RBM.TasepToRbm

end
