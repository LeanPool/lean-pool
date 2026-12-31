/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Sobolev
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Foldlem: Field -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Matrix

namespace PLaplace.Paper

private theorem field_reflection {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (y z : Fin (k + 1) → ℝ) :
    foldField Ω Ψ hΨ B (reflectLast y) z = reflectLast (foldField Ω Ψ hΨ B y (reflectLast z)) := by
  rcases lt_trichotomy (y (Fin.last k)) 0 with h | h | h
  · simp [foldField, h, h.not_gt, X4_reflectLast_last, X4_reflectLast_reflectLast]
  · have h0 : reflectLast (0 : Fin (k + 1) → ℝ) = 0 := X4_reflectLast_of_last_eq_zero rfl
    simp [foldField, h, X4_reflectLast_last, h0]
  · simp [foldField, h, h.not_gt, X4_reflectLast_last, X4_reflectLast_reflectLast]

private theorem reflection_pair {k : ℕ} (a z : Fin (k + 1) → ℝ) :
    dot (reflectLast a) z = dot a (reflectLast z) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  simp only [X4_reflectLast_apply]
  split_ifs <;> ring

private theorem reflection_len {k : ℕ} (z : Fin (k + 1) → ℝ) : len (reflectLast z) = len z := by
  unfold len
  rw [reflection_pair, X4_reflectLast_reflectLast]

private theorem chart_upper_mem {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {y : Fin (k + 1) → ℝ}
    (hy : y ∈ Ψ.source) (hpos : 0 < y (Fin.last k)) :
    Ψ y ∈ (Ω : Set (Fin (k + 1) → ℝ)) := by
  have h : Ψ y ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [← hΨ.2.2.1, ← hΨ.1]
    exact ⟨y, ⟨hy, hpos⟩, rfl⟩
  exact h.2

private theorem chart_ae_upper {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {L : NNReal} (hL : LipPair Ψ L L)
    {P : (Fin (k + 1) → ℝ) → Prop} (hP : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)), P x) :
    ∀ᵐ y ∂volume.restrict (↑(openBox (n := k + 1) (fun _ => -1) (fun _ => 1) ⊓ upperHalfSpace k)
      : Set (Fin (k + 1) → ℝ)), P (Ψ y) := by
  let Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ) := openBox (fun _ => -1) (fun _ => 1)
  have h := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hP
  have hω : ∀ᵐ x ∂volume.restrict Ψ.target, x ∈ (Ω : Set (Fin (k + 1) → ℝ)) → P x :=
    ae_restrict_of_ae h
  have hsub : (↑(Q ⊓ upperHalfSpace k) : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := by
    rw [hΨ.1]
    exact X4_Hp_subset Q
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (X3_ae_comp hL hω),
    ae_restrict_mem (X4_measurableSet_Hp Q)] with y h1 hy
  exact h1 (chart_upper_mem hΨ (hsub hy) (X4_mem_Hp.mp hy).2)

private theorem caratheodory_fold {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {L : NNReal} (hL : LipPair Ψ L L)
    {B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hB : IsCaratheodory Ω B) :
    IsCaratheodory (openBox (n := k + 1) (fun _ => -1) (fun _ => 1)) (foldField Ω Ψ hΨ B) := by
  let Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ) := openBox (fun _ => -1) (fun _ => 1)
  let μ : Measure (Fin (k + 1) → ℝ) := volume.restrict (↑(Q ⊓ upperHalfSpace k) : Set _)
  let J := chartJacobian Ψ
  let K := fun y => chartJacobian Ψ.symm (Ψ y)
  let Bs := foldField Ω Ψ hΨ B
  have hsym : reflectLast ⁻¹' (Q : Set (Fin (k + 1) → ℝ)) = Q := X8_reflect_box
  have hsub : (↑(Q ⊓ upperHalfSpace k) : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := by
    rw [hΨ.1]
    exact X4_Hp_subset Q
  have hj := (jacobian_inverse_ae hL).2.2
  have hJm (i j : Fin (k + 1)) : Measurable (fun y => J y i j) := (hj.1 i j).1
  have hKm (i j : Fin (k + 1)) : AEMeasurable (fun y => K y i j) μ :=
    (hj.1 i j).2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hKi : ∀ᵐ y ∂μ, (J y)⁻¹ = K y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hj.2] with y hy
    exact Matrix.inv_eq_left_inv hy.2.2.1
  have hBc : ∀ᵐ y ∂μ, Continuous (B (Ψ y)) := chart_ae_upper hΨ hL hB.2
  have hBmeas (z : Fin (k + 1) → ℝ) : AEMeasurable (fun y => B (Ψ y) z) μ := by
    let m := (hB.1 z).mk (fun x => B x z)
    refine (((hB.1 z).measurable_mk.comp_aemeasurable
      ((Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet).mono_measure
        (Measure.restrict_mono hsub le_rfl))) : AEMeasurable (fun y => m (Ψ y)) μ).congr ?_
    filter_upwards [chart_ae_upper hΨ hL (hB.1 z).ae_eq_mk] with y hy
    exact hy.symm
  have hD : Measurable (fun y => |(J y).det|) := by
    refine continuous_abs.measurable.comp ?_
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_fun_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => hJm _ _)
  have hM {G : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)} (hG : AEMeasurable G μ) :
      AEMeasurable (fun y => (K y).mulVec (G y)) μ := by
    refine AEMeasurable.of_eval fun i => ?_
    change AEMeasurable (fun y => ∑ j, K y i j * G y j) μ
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hKm i j).mul (hG.eval j)
  have hT (z : Fin (k + 1) → ℝ) :
      AEMeasurable (fun y => (K y).transpose.mulVec z) μ := by
    refine AEMeasurable.of_eval fun i => ?_
    change AEMeasurable (fun y => ∑ j, K y j i * z j) μ
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
      (hKm j i).mul (show AEMeasurable (fun _ : Fin (k + 1) → ℝ => z j) μ from aemeasurable_const)
  have hupper (z : Fin (k + 1) → ℝ) : AEMeasurable (fun y => Bs y z) μ := by
    have hc := (aestronglyMeasurable_comp_of_caratheodory hBmeas hBc (hT
        z).aestronglyMeasurable).aemeasurable
    refine (hD.aemeasurable.smul (hM hc)).congr ?_
    filter_upwards [hKi, ae_restrict_mem (X4_measurableSet_Hp Q)] with y hi hy
    have hpos := (X4_mem_Hp.mp hy).2
    simp only [Bs, foldField, ite_eq_left hpos]
    rw [hi]
    rfl
  have hupperc : ∀ᵐ y ∂μ, Continuous (Bs y) := by
    filter_upwards [hBc, ae_restrict_mem (X4_measurableSet_Hp Q)] with y hy hmem
    have hpos := (X4_mem_Hp.mp hmem).2
    have he : Bs y = (fun z => |(J y).det| • (J y)⁻¹.mulVec (B (Ψ y) ((J y)⁻¹.transpose.mulVec
        z))) := by
      funext z
      simp only [Bs, foldField, ite_eq_left hpos, J]
    rw [he]
    change Continuous (fun z => |(J y).det| •
      (J y)⁻¹.toLin' (B (Ψ y) ((J y)⁻¹.transpose.toLin' z)))
    exact (show Continuous (fun _ : Fin (k + 1) → ℝ => |(J y).det|) from continuous_const).smul
      (((J y)⁻¹.toLin'.continuous_of_finiteDimensional).comp
        (hy.comp (J y)⁻¹.transpose.toLin'.continuous_of_finiteDimensional))
  refine ⟨fun z => ?_, (X4_ae_split Q hsym).mpr ⟨hupperc, hupperc.mono fun y hy => ?_⟩⟩
  · rw [X4_restrict_eq Q hsym, aemeasurable_add_measure_iff]
    refine ⟨hupper z, ?_⟩
    rw [← (X4_mp_upper Q).map_eq, X4_measurableEmbedding.aemeasurable_map_iff]
    exact (X4_continuous_reflectLast.measurable.comp_aemeasurable (hupper (reflectLast z))).congr
      (Eventually.of_forall fun y => (field_reflection hΨ B y z).symm)
  · convert X4_continuous_reflectLast.comp (hy.comp X4_continuous_reflectLast) using 1
    funext z
    exact field_reflection hΨ B y z

-- At either half of the chart these are the two adjoint linear maps in the flux transform.
private theorem ae_field_transform {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {L : NNReal} (hL : LipPair Ψ L L)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓL : (L : ℝ) ≤ ℓ)
    (hdet : (k + 1).factorial * (L : ℝ) ^ (k + 1) ≤ ℓ)
    {P : (Fin (k + 1) → ℝ) → Prop} (hP : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)), P x) :
    ∀ᵐ y ∂volume.restrict (↑(openBox (n := k + 1) (fun _ => -1) (fun _ => 1))
      : Set (Fin (k + 1) → ℝ)),
      ∃ (x : Fin (k + 1) → ℝ), P x ∧ ∃ (d : ℝ),
        0 ≤ d ∧ d ≤ ℓ ∧ 1 ≤ ℓ * d ∧
        ∃ (S T : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)),
          (∀ z, len (S z) ≤ ℓ * len z) ∧ (∀ z, len (T z) ≤ ℓ * len z) ∧
          (∀ z, len z ≤ ℓ * len (T z)) ∧ (∀ a z, dot (S a) z = dot a (T z)) ∧
          ∀ B z, foldField Ω Ψ hΨ B y z = d • S (B x (T z)) := by
  let Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ) := openBox (fun _ => -1) (fun _ => 1)
  have hsym : reflectLast ⁻¹' (Q : Set (Fin (k + 1) → ℝ)) = Q := X8_reflect_box
  have hs : (↑(Q ⊓ upperHalfSpace k) : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := by
    rw [hΨ.1]
    exact X4_Hp_subset Q
  have hJ := ae_restrict_of_ae_restrict_of_subset hs (jacobian_inverse_ae hL).2.2.2
  have hdetInv := ae_restrict_of_ae_restrict_of_subset hs (X3_one_le_mul_abs_det hL)
  have hz : 0 ≤ ℓ := by linarith
  apply (X4_ae_split Q hsym).mpr
  have upper : ∀ᵐ y ∂volume.restrict (↑(Q ⊓ upperHalfSpace k) : Set _),
      ∃ (x : Fin (k + 1) → ℝ), P x ∧ ∃ (d : ℝ),
        0 ≤ d ∧ d ≤ ℓ ∧ 1 ≤ ℓ * d ∧
        ∃ (S T : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)),
          (∀ z, len (S z) ≤ ℓ * len z) ∧ (∀ z, len (T z) ≤ ℓ * len z) ∧
          (∀ z, len z ≤ ℓ * len (T z)) ∧ (∀ a z, dot (S a) z = dot a (T z)) ∧
          ∀ B z, foldField Ω Ψ hΨ B y z = d • S (B x (T z)) := by
    filter_upwards [chart_ae_upper hΨ hL hP, hJ, hdetInv,
      ae_restrict_mem (X4_measurableSet_Hp Q)] with y hy hJy hdInv hym
    let J := chartJacobian Ψ y
    let K := chartJacobian Ψ.symm (Ψ y)
    have hKJ : K * J = 1 := hJy.2.2.1
    have hJK : J * K = 1 := hJy.2.2.2.1
    have hK : J⁻¹ = K := Matrix.inv_eq_left_inv hKJ
    have hj : ∀ z, len (J.mulVec z) ≤ (L : ℝ) * len z := hJy.2.2.2.2.1
    have hk : ∀ z, len (K.mulVec z) ≤ (L : ℝ) * len z := hJy.2.2.2.2.2
    have hd : 1 ≤ (k + 1).factorial * (L : ℝ) ^ (k + 1) * |J.det| := hdInv
    have hpos := (X4_mem_Hp.mp hym).2
    refine ⟨Ψ y, hy, |J.det|, abs_nonneg _, (X3_abs_det_le hj).trans hdet,
      hd.trans (mul_le_mul_of_nonneg_right hdet (abs_nonneg _)),
      K.mulVecLin, K.transpose.mulVecLin, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun z => (hk z).trans (mul_le_mul_of_nonneg_right hℓL (len_nonneg _))
    · exact fun z => (X3_len_transpose_le L.coe_nonneg hk z).trans
        (mul_le_mul_of_nonneg_right hℓL (len_nonneg _))
    · intro z
      have he : J.transpose.mulVec (K.transpose.mulVec z) = z := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hKJ, Matrix.transpose_one,
            Matrix.one_mulVec]
      simpa only [Matrix.mulVecLin_apply, he] using (X3_len_transpose_le L.coe_nonneg hj
        (K.transpose.mulVec z)).trans (mul_le_mul_of_nonneg_right hℓL (len_nonneg _))
    · intro a z
      change ((K *ᵥ a) ⬝ᵥ z) = a ⬝ᵥ (Kᵀ *ᵥ z)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    · intro B z
      simp only [foldField, ite_eq_left hpos, Matrix.mulVecLin_apply, ← hK, J]
  refine ⟨upper, upper.mono fun y hy => ?_⟩
  obtain ⟨x, hx, d, hd, hdℓ, hdInv, S, T, hS, hT, hTi, hST, hB⟩ := hy
  let R := (x4ReflL k).toLinearMap
  have hR (z : Fin (k + 1) → ℝ) : R z = reflectLast z := X4_reflL_apply z
  refine ⟨x, hx, d, hd, hdℓ, hdInv, R.comp S, T.comp R, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    simpa only [LinearMap.comp_apply, hR, reflection_len] using hS z
  · intro z
    simpa only [LinearMap.comp_apply, hR, reflection_len] using hT (R z)
  · intro z
    simpa only [LinearMap.comp_apply, hR, reflection_len] using hTi (R z)
  · intro a z
    simp only [LinearMap.comp_apply, hR, reflection_pair, hST]
  · intro B z
    rw [field_reflection, ← hR, hB, map_smul]
    simp only [LinearMap.comp_apply, hR]

private theorem scaled_flux_mono {n : ℕ} {p ν ℓ d : ℝ} (hp : 0 ≤ p) (hν : 0 ≤ ν)
    (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hdInv : 1 ≤ ℓ * d)
    (S T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hTi : ∀ z, len z ≤ ℓ * len (T z)) (hST : ∀ a z, dot (S a) z = dot a (T z))
    (B : (Fin n → ℝ) → (Fin n → ℝ))
    (hB : ∀ a b, ν * len (a - b) ^ p ≤ dot (B a - B b) (a - b)) (a b : Fin n → ℝ) :
    (ν / ℓ ^ (p + 1)) * len (a - b) ^ p ≤
      dot (d • S (B (T a)) - d • S (B (T b))) (a - b) := by
  have he : dot (d • S (B (T a)) - d • S (B (T b))) (a - b) =
      d * dot (B (T a) - B (T b)) (T a - T b) := by
    rw [← smul_sub, ← map_sub]
    change (d • S (B (T a) - B (T b))) ⬝ᵥ (a - b) = _
    rw [smul_dotProduct]
    change d * dot (S (B (T a) - B (T b))) (a - b) = _
    rw [hST, map_sub]
  rw [he]
  have hlen := Real.rpow_le_rpow (len_nonneg _) (hTi (a - b)) hp
  rw [Real.mul_rpow hℓ.le (len_nonneg _), map_sub] at hlen
  have hscale : ν / ℓ ^ (p + 1) * ℓ ^ p ≤ d * ν := by
    rw [Real.rpow_add_one hℓ.ne']
    have hpos : 0 < ℓ ^ p := Real.rpow_pos_of_pos hℓ _
    calc
      ν / (ℓ ^ p * ℓ) * ℓ ^ p = ν / ℓ := by field_simp
      _ ≤ d * ν := by
        apply (div_le_iff₀ hℓ).mpr
        have h := mul_le_mul_of_nonneg_left hdInv hν
        nlinarith
  calc
    _ ≤ (ν / ℓ ^ (p + 1)) * (ℓ ^ p * len (T a - T b) ^ p) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (ν / ℓ ^ (p + 1) * ℓ ^ p) * len (T a - T b) ^ p := by ring
    _ ≤ (d * ν) * len (T a - T b) ^ p := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg
        (len_nonneg _) _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB (T a) (T b)) hd

private theorem centered_fold {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {L : NNReal} (hL : LipPair Ψ L L)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓL : (L : ℝ) ≤ ℓ)
    (hdet : (k + 1).factorial * (L : ℝ) ^ (k + 1) ≤ ℓ)
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < ((k + 1 : ℕ) : ℝ)}
    {B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hB : SatisfiesCenteredStructure Ω p hp hpn ν Λ B) :
    SatisfiesCenteredStructure (openBox (n := k + 1) (fun _ => -1) (fun _ => 1))
      p hp hpn (ν / ℓ ^ (p + 1) / 2) (Λ * (ℓ ^ (p + 1) + 2 * ℓ ^ (2 : ℝ)))
      (foldField Ω Ψ hΨ B) := by
  obtain ⟨hBc, hν, hν₁, hΛ, hB⟩ := hB
  have hℓp : 0 < ℓ := by linarith
  have hp₁ : 0 ≤ p - 1 := by linarith
  have hC : 1 ≤ ℓ ^ (p + 1) := Real.one_le_rpow hℓ (by linarith)
  have hνs : ν / ℓ ^ (p + 1) / 2 ≤ ν / ℓ ^ (p + 1) := by
    have h0 : 0 ≤ ν / ℓ ^ (p + 1) := by positivity
    linarith
  refine ⟨caratheodory_fold hΨ hL hBc, by positivity, ?_, ?_, ?_⟩
  · have hdiv : ν / ℓ ^ (p + 1) ≤ ν :=
      (div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right hν.le hC)
    exact hνs.trans (hdiv.trans hν₁)
  · apply hΛ.trans
    exact le_mul_of_one_le_right (zero_le_one.trans hΛ)
      (hC.trans (le_add_of_nonneg_right (by positivity)))
  · filter_upwards [ae_field_transform hΨ hL hℓ hℓL hdet hB] with y hy z a b
    obtain ⟨x, hx, d, hd, hdℓ, hdInv, S, T, hS, hT, hTi, hST, he⟩ := hy
    refine ⟨?_, ?_⟩
    · have hTz := Real.rpow_le_rpow (len_nonneg _) (hT z) hp₁
      rw [Real.mul_rpow hℓp.le (len_nonneg _)] at hTz
      have hpow : ℓ * (ℓ * ℓ ^ (p - 1)) = ℓ ^ (p + 1) := by
        rw [show p + 1 = 1 + (1 + (p - 1)) by ring, Real.rpow_add hℓp,
          Real.rpow_add hℓp, Real.rpow_one]
      calc
        len (foldField Ω Ψ hΨ B y z) = d * len (S (B x (T z))) := by
          rw [he, len_smul, abs_of_nonneg hd]
        _ ≤ ℓ * (ℓ * (Λ * (ℓ ^ (p - 1) * len z ^ (p - 1)))) := by
          apply (mul_le_mul hdℓ (hS _) (len_nonneg _) hℓp.le).trans
          gcongr
          exact (hx (T z) 0 0).1.trans (mul_le_mul_of_nonneg_left hTz (by linarith))
        _ = Λ * ℓ ^ (p + 1) * len z ^ (p - 1) := by
          rw [← hpow]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (len_nonneg _) _)
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
            (zero_le_one.trans hΛ)
    · rw [he B a, he B b]
      exact (mul_le_mul_of_nonneg_right hνs (Real.rpow_nonneg (len_nonneg _) _)).trans
        (scaled_flux_mono (by linarith) hν.le hℓp hd hdInv S T hTi hST (B x)
          (fun u v => (hx 0 u v).2) a b)

private theorem homogeneous_fold {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {L : NNReal} (hL : LipPair Ψ L L)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓL : (L : ℝ) ≤ ℓ)
    (hdet : (k + 1).factorial * (L : ℝ) ^ (k + 1) ≤ ℓ)
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < ((k + 1 : ℕ) : ℝ)}
    {hν : 0 < ν} {hνΛ : ν < Λ}
    {A : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hA : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hν' : 0 < ν / ℓ ^ (p + 1) / 2)
    (hνΛ' : ν / ℓ ^ (p + 1) / 2 < Λ * (ℓ ^ (p + 1) + 2 * ℓ ^ (2 : ℝ))) :
    SatisfiesHomogeneity (openBox (n := k + 1) (fun _ => -1) (fun _ => 1))
      p hp hpn (ν / ℓ ^ (p + 1) / 2) (Λ * (ℓ ^ (p + 1) + 2 * ℓ ^ (2 : ℝ))) hν' hνΛ'
      (foldField Ω Ψ hΨ A) := by
  have hℓp : 0 < ℓ := by linarith
  have hΛ : 0 ≤ Λ := by linarith
  have hp₂ : 0 ≤ p - 2 := by linarith
  have hνs : ν / ℓ ^ (p + 1) / 2 ≤ ν / ℓ ^ (p + 1) := by
    have h0 : 0 ≤ ν / ℓ ^ (p + 1) := by positivity
    linarith
  filter_upwards [ae_field_transform hΨ hL hℓ hℓL hdet hA] with y hy z a b t ht
  obtain ⟨x, hx, d, hd, hdℓ, hdInv, S, T, hS, hT, hTi, hST, he⟩ := hy
  simp only [he]
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hνs (Real.rpow_nonneg (len_nonneg _) _)).trans
      (scaled_flux_mono (by linarith) hν.le hℓp hd hdInv S T hTi hST (A x)
        (fun u v => (hx 0 u v 0 le_rfl).1) a b)
  · rw [map_smul, (hx (T z) 0 0 t ht).2.1, map_smul, smul_comm d]
  · have hs : len (T a) + len (T b) ≤ ℓ * (len a + len b) := by
      rw [mul_add]
      exact add_le_add (hT a) (hT b)
    have hsa := Real.rpow_le_rpow (add_nonneg (len_nonneg _) (len_nonneg _)) hs hp₂
    rw [Real.mul_rpow hℓp.le (add_nonneg (len_nonneg _) (len_nonneg _))] at hsa
    have hδ : len (T a - T b) ≤ ℓ * len (a - b) := by simpa only [map_sub] using hT (a - b)
    have hh := (hx 0 (T a) (T b) 0 le_rfl).2.2
    have hpow : ℓ * (ℓ * (ℓ ^ (p - 2) * ℓ)) = ℓ ^ (p + 1) := by
      rw [show p + 1 = 1 + (1 + ((p - 2) + 1)) by ring, Real.rpow_add hℓp,
        Real.rpow_add hℓp, Real.rpow_add hℓp, Real.rpow_one]
    rw [← smul_sub, ← map_sub, len_smul, abs_of_nonneg hd]
    calc
      _ ≤ ℓ * (ℓ * len (A x (T a) - A x (T b))) :=
        mul_le_mul hdℓ (hS _) (len_nonneg _) hℓp.le
      _ ≤ ℓ * (ℓ * (Λ * (ℓ ^ (p - 2) * (len a + len b) ^ (p - 2)) * (ℓ * len (a - b)))) := by
        gcongr
        exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsa hΛ) hδ (len_nonneg _)
          (mul_nonneg hΛ (mul_nonneg (by positivity)
            (Real.rpow_nonneg (add_nonneg (len_nonneg _) (len_nonneg _)) _))))
      _ = Λ * ℓ ^ (p + 1) * (len a + len b) ^ (p - 2) * len (a - b) := by
        rw [← hpow]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (len_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (add_nonneg (len_nonneg _)
            (len_nonneg _)) _)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hΛ

private theorem folded_rate_dini (ℓ p q : ℝ) (hℓ : 1 ≤ ℓ) (_hq : 0 ≤ q)
    (ω : ℝ → ℝ) (hω : AntitoneOn ω (Set.Ici 1))
    (hωn : ∀ r, 1 ≤ r → 0 ≤ ω r)
    (hI : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ q / r) < ⊤) :
    ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ((ℓ ^ (p + 1) * ω (max 1 (ℓ⁻¹ * r))) ^ q / r) < ⊤ := by
  let m := ℓ ^ (p + 1)
  let a := fun r : ℝ => ℓ⁻¹ * r
  let ω₁ := fun r : ℝ => ω (max 1 r)
  let g := fun r : ℝ => ENNReal.ofReal (ω₁ r ^ q / r)
  let f := fun r : ℝ => ENNReal.ofReal ((m * ω₁ (a r)) ^ q / r)
  have hpa : 0 < ℓ := by linarith
  have hω₁ : Antitone ω₁ := fun _ _ hab => hω (le_max_left _ _) (le_max_left _ _)
    (max_le_max le_rfl hab)
  have hgm : Measurable g := (hω₁.measurable.pow_const q |>.div measurable_id).ennreal_ofReal
  have hmg : (∫⁻ r in Set.Ioi (1 : ℝ), g r) < ⊤ := by
    refine (setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)).trans_lt hI
    rw [show g r = ENNReal.ofReal (ω (max 1 r) ^ q / r) from rfl, max_eq_right (le_of_lt hr)]
  have ha : Measurable a := measurable_const.mul measurable_id
  have hpre : a ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi ℓ := by
    ext r
    change 1 < ℓ⁻¹ * r ↔ ℓ < r
    rw [← div_eq_inv_mul, lt_div_iff₀ hpa, one_mul]
  have hm : (volume.restrict (Set.Ioi ℓ)).map a = (ENNReal.ofReal ℓ) • volume.restrict (Set.Ioi
      1) := by
    rw [← hpre, ← Measure.restrict_map ha measurableSet_Ioi]
    change (Measure.map (ℓ⁻¹ * ·) volume).restrict _ = _
    rw [Real.map_volume_mul_left (inv_ne_zero hpa.ne'), inv_inv, abs_of_pos hpa,
        Measure.restrict_smul]
  have hscaled :
      (∫⁻ r in Set.Ioi ℓ, ENNReal.ofReal (m ^ q) * g (a r)) < ⊤ := by
    have he := lintegral_map (μ := volume.restrict (Set.Ioi ℓ))
      (f := fun r => ENNReal.ofReal (m ^ q) * g r)
      (measurable_const.mul hgm) ha
    rw [← he, hm, lintegral_smul_measure,
      lintegral_const_mul _ hgm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmg)
  have hlarge : (∫⁻ r in Set.Ioi ℓ, f r) < ⊤ := by
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hscaled
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi ℓ))] with r hr
    have hr' : 0 < r := hpa.trans hr
    have hsmall : a r ≤ r := by
      have hInv : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
      exact (mul_le_mul_of_nonneg_right hInv hr'.le).trans_eq (one_mul _)
    have hp' : 0 < a r := mul_pos (inv_pos.mpr hpa) hr'
    have hnn : 0 ≤ ω₁ (a r) ^ q / a r := by
      exact div_nonneg (Real.rpow_nonneg (hωn _ (le_max_left ..)) _) hp'.le
    change ENNReal.ofReal ((m * ω₁ (a r)) ^ q / r) ≤ ENNReal.ofReal (m ^ q) *
      ENNReal.ofReal (ω₁ (a r) ^ q / a r)
    rw [Real.mul_rpow (by positivity : 0 ≤ m) (hωn _ (le_max_left ..)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ m ^ q), mul_div_assoc]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (hωn _ (le_max_left ..)) _) hp' hsmall) (by
          positivity)
  have hlow : (∫⁻ r in Set.Ioc (1 : ℝ) ℓ, f r) < ⊤ := by
    have hl : ∀ᵐ r ∂volume.restrict (Set.Ioc (1 : ℝ) ℓ),
        f r ≤ ENNReal.ofReal ((m * ω 1) ^ q) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (1 : ℝ) ℓ))]
          with r hr
      have htop : a r ≤ 1 := by
        change ℓ⁻¹ * r ≤ 1
        rw [← div_eq_inv_mul, div_le_iff₀ hpa, one_mul]
        exact hr.2
      change ENNReal.ofReal ((m * ω (max 1 (a r))) ^ q / r) ≤ _
      rw [max_eq_left htop]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_self _ hr.1.le
      exact Real.rpow_nonneg (mul_nonneg (by positivity) (hωn 1 le_rfl)) _
    apply (lintegral_mono_ae hl).trans_lt
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  change (∫⁻ r in Set.Ioi (1 : ℝ), f r) < ⊤
  rw [← Set.Ioc_union_Ioi_eq_Ioi hℓ]
  exact (lintegral_union_le f _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hlow, hlarge⟩)

/-- `foldlem#field`: folding preserves the centered structure
and the recession package, with the rescaled, boundedly extended Dini rate. -/
theorem foldlem.field {k : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ)) :
    let 𝒬 : TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
      openBox (n := k + 1) (fun _ => -1) (fun _ => 1)
    -- a centered field with recession rate with constants `ν, Λ`, decomposition `A, E`, rate `ω`
    let RecessionData : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) → (ν Λ : ℝ) →
        0 < ν → ν < Λ → ((Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) →
        ((Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) →
        ((Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) → (ℝ → ℝ) → Prop :=
      fun Q ν Λ hν hνΛ b A E rate =>
        SatisfiesCenteredStructure Q p hp hpn ν Λ b ∧
        (∀ x ∈ (Q : Set (Fin (k + 1) → ℝ)), ∀ z, b x z = A x z + E x z) ∧
        IsCaratheodory Q A ∧ IsCaratheodory Q E ∧
        SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A ∧
        BddAbove (rate '' Set.Ici 1) ∧ AntitoneOn rate (Set.Ici 1) ∧
        (∀ r : ℝ, 1 ≤ r → 0 ≤ rate r) ∧
        (∀ᵐ x ∂volume.restrict (Q : Set (Fin (k + 1) → ℝ)), ∀ z : Fin (k + 1) → ℝ, 1 ≤ len z →
          len (E x z) ≤ Λ + len z ^ (p - 1) * rate (len z)) ∧
        ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (rate r ^ conjExponent (k + 1) p hp hpn / r) < ⊤
    let chartBound : NNReal → ℝ :=
      fun L => max 1 (max (L : ℝ) ((k + 1).factorial * (L : ℝ) ^ (k + 1)))
    (∀ (ν Λ : ℝ) (L : NNReal), ∃ ν' Λ' : ℝ,
      ∀ (Ω' : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
        (Ψ' : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
        (hΨ' : IsBoundaryChart Ω' Ψ'), LipPair Ψ' L L →
        ∀ B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          SatisfiesCenteredStructure Ω' p hp hpn ν Λ B →
          SatisfiesCenteredStructure 𝒬 p hp hpn ν' Λ' (foldField Ω' Ψ' hΨ' B)) ∧
    (∀ (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (rate : ℝ → ℝ) (L : NNReal),
      let ℓ := chartBound L
      let rate' := fun r => ℓ ^ (p + 1) * rate (max 1 (ℓ⁻¹ * r))
      ∃ (ν' Λ' : ℝ) (hν' : 0 < ν') (hνΛ' : ν' < Λ'),
      ∀ (Ω' : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
        (Ψ' : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
        (hΨ' : IsBoundaryChart Ω' Ψ'), LipPair Ψ' L L →
        ∀ b A E : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          RecessionData Ω' ν Λ hν hνΛ b A E rate →
          RecessionData 𝒬 ν' Λ' hν' hνΛ' (foldField Ω' Ψ' hΨ' b) (foldField Ω' Ψ' hΨ' A)
            (foldField Ω' Ψ' hΨ' E) rate') := by
  intro Q RecessionData chartBound
  have hℓ₀ (L : NNReal) : 1 ≤ chartBound L := le_max_left _ _
  have hℓ₁ (L : NNReal) : (L : ℝ) ≤ chartBound L :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hℓ₂ (L : NNReal) : (k + 1).factorial * (L : ℝ) ^ (k + 1) ≤ chartBound L :=
    (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · intro ν Λ L
    let ℓ := chartBound L
    refine ⟨ν / ℓ ^ (p + 1) / 2, Λ * (ℓ ^ (p + 1) + 2 * ℓ ^ (2 : ℝ)), ?_⟩
    intro Ω Ψ hΨ hL B hB
    exact centered_fold hΨ hL (hℓ₀ L) (hℓ₁ L) (hℓ₂ L) hB
  · intro ν Λ hν hνΛ ω L ℓ ω'
    have hℓ : 1 ≤ ℓ := hℓ₀ L
    have hℓp : 0 < ℓ := by linarith
    have hΛ : 0 < Λ := hν.trans hνΛ
    have hp₁ : 0 ≤ p - 1 := by linarith
    let ν' := ν / ℓ ^ (p + 1) / 2
    let Λ' := Λ * (ℓ ^ (p + 1) + 2 * ℓ ^ (2 : ℝ))
    have hν' : 0 < ν' := by positivity
    have hνΛ' : ν' < Λ' := by
      have hC : 1 ≤ ℓ ^ (p + 1) := Real.one_le_rpow hℓ (by linarith)
      have hn : ν / ℓ ^ (p + 1) ≤ ν := (div_le_iff₀ (by positivity)).mpr
        (le_mul_of_one_le_right hν.le hC)
      have hL : Λ ≤ Λ' := by
        change Λ ≤ Λ * _
        exact le_mul_of_one_le_right hΛ.le (hC.trans (le_add_of_nonneg_right (by positivity)))
      exact (show ν' ≤ ν from (half_le_self (by positivity)).trans hn).trans_lt (hνΛ.trans_le hL)
    refine ⟨ν', Λ', hν', hνΛ', ?_⟩
    intro Ω Ψ hΨ hL b A E hdata
    obtain ⟨hb, hsum, hAc, hEc, hA, hωb, hωa, hωn, hE, hDini⟩ := hdata
    have hωzero : ∀ t, 0 ≤ ω (max 1 t) := fun _ => hωn _ (le_max_left _ _)
    have hωanti : Antitone (fun t => ω (max 1 t)) :=
      fun _ _ ht => hωa (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl ht)
    refine ⟨centered_fold hΨ hL hℓ (hℓ₁ L) (hℓ₂ L) hb, ?_,
      caratheodory_fold hΨ hL hAc, caratheodory_fold hΨ hL hEc,
      homogeneous_fold hΨ hL hℓ (hℓ₁ L) (hℓ₂ L) hA hν' hνΛ', ?_, ?_, ?_, ?_, ?_⟩
    · have hposSum (y z : Fin (k + 1) → ℝ) (hy : y ∈ Ψ.source) (hr : 0 < y (Fin.last k)) :
          foldField Ω Ψ hΨ b y z = foldField Ω Ψ hΨ A y z + foldField Ω Ψ hΨ E y z := by
        simp only [foldField, ite_eq_left hr, hsum _ (chart_upper_mem hΨ hy hr),
          Matrix.mulVec_add, smul_add]
      intro y hy z
      have hys : y ∈ Ψ.source := hΨ.1.symm ▸ hy
      rcases lt_trichotomy (y (Fin.last k)) 0 with hn | hz | hp
      · have hRy : reflectLast y ∈ Ψ.source := by
          rw [hΨ.1]
          change y ∈ reflectLast ⁻¹' (↑(openBox (n := k + 1) (fun _ => -1) (fun _ => 1))
            : Set (Fin (k + 1) → ℝ))
          rwa [X8_reflect_box]
        have hr : 0 < reflectLast y (Fin.last k) := by
          simpa [X4_reflectLast_last] using neg_pos.mpr hn
        have hR (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :
            foldField Ω Ψ hΨ B y z = reflectLast (foldField Ω Ψ hΨ B (reflectLast y)
                (reflectLast z)) := by
          simpa only [X4_reflectLast_reflectLast] using field_reflection hΨ B (reflectLast y) z
        rw [hR b, hR A, hR E, hposSum _ _ hRy hr]
        simp only [← X4_coe_reflL, map_add]
      · simp only [foldField, hz, lt_self_iff_false, ite_false, add_zero]
      · exact hposSum y z hys hp
    · obtain ⟨C, hC⟩ := hωb
      exact ⟨ℓ ^ (p + 1) * C, by
        rintro _ ⟨r, _, rfl⟩
        exact mul_le_mul_of_nonneg_left (hC ⟨_, le_max_left 1 _, rfl⟩) (by positivity)⟩
    · intro a _ b _ hab
      exact mul_le_mul_of_nonneg_left (hωanti (mul_le_mul_of_nonneg_left hab (by positivity)))
        (by positivity)
    · exact fun r _ => mul_nonneg (by positivity) (hωzero (ℓ⁻¹ * r))
    · have hA' : SatisfiesHomogeneity Ω p hp hpn (ν / 2) Λ (half_pos hν)
          ((half_lt_self hν).trans hνΛ) A := by
        filter_upwards [hA] with x hx z a b t ht
        exact ⟨(mul_le_mul_of_nonneg_right (half_le_self hν.le) (Real.rpow_nonneg (len_nonneg _)
            _)).trans
          (hx z a b t ht).1, (hx z a b t ht).2⟩
      have hsmall := ((fieldlem Ω p hp hpn ν Λ b hb).2.2.2 A E ω
        ⟨hsum, hAc, hEc, hA', hA.mono fun _ hx a b => (hx 0 a b 0 le_rfl).1,
          hωb, hωa, hωn, hE, hDini⟩).1
      have hglobal : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
          ∀ z, len (E x z) ≤ 2 * Λ + len z ^ (p - 1) * ω (max 1 (len z)) := by
        filter_upwards [hE, hsmall] with x hx hh z
        by_cases h : 1 ≤ len z
        · rw [max_eq_right h]
          exact (hx z h).trans (by linarith)
        · have hrp := Real.rpow_le_rpow (len_nonneg z) (le_of_not_ge h) hp₁
          rw [Real.one_rpow] at hrp
          have hnn : 0 ≤ len z ^ (p - 1) * ω (max 1 (len z)) := mul_nonneg (Real.rpow_nonneg
              (len_nonneg _) _) (hωzero _)
          exact ((hh.2.2 z).2.trans (mul_le_of_le_one_right (by positivity) hrp)).trans (by
              linarith)
      filter_upwards [ae_field_transform hΨ hL hℓ (hℓ₁ L) (hℓ₂ L) hglobal] with y hy z _
      obtain ⟨x, hx, d, hd, hdℓ, _, S, T, hS, hT, hTi, _, he⟩ := hy
      have hTz := Real.rpow_le_rpow (len_nonneg _) (hT z) hp₁
      rw [Real.mul_rpow hℓp.le (len_nonneg _)] at hTz
      have hlower : ℓ⁻¹ * len z ≤ len (T z) := by
        rw [← div_eq_inv_mul, div_le_iff₀ hℓp, mul_comm]
        exact hTi z
      have hprod :
          len (T z) ^ (p - 1) * ω (max 1 (len (T z))) ≤
          ℓ ^ (p - 1) * len z ^ (p - 1) * ω (max 1 (ℓ⁻¹ * len z)) :=
        mul_le_mul hTz (hωanti hlower) (hωzero _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (len_nonneg _) _))
      have hpow : ℓ * (ℓ * ℓ ^ (p - 1)) = ℓ ^ (p + 1) := by
        rw [show p + 1 = 1 + (1 + (p - 1)) by ring, Real.rpow_add hℓp,
          Real.rpow_add hℓp, Real.rpow_one]
      calc
        len (foldField Ω Ψ hΨ E y z) = d * len (S (E x (T z))) := by
          rw [he, len_smul, abs_of_nonneg hd]
        _ ≤ ℓ * (ℓ * (2 * Λ + ℓ ^ (p - 1) * len z ^ (p - 1) * ω (max 1 (ℓ⁻¹ * len z)))) := by
          apply (mul_le_mul hdℓ (hS _) (len_nonneg _) hℓp.le).trans
          gcongr
          exact (hx (T z)).trans (add_le_add_right hprod _)
        _ = Λ * (2 * ℓ ^ (2 : ℝ)) + len z ^ (p - 1) * ω' (len z) := by
          dsimp only [ω']
          rw [← hpow, Real.rpow_two]
          ring
        _ ≤ _ := by
          apply add_le_add_left
          change Λ * _ ≤ Λ * _
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hΛ.le
    · apply folded_rate_dini ℓ p _ hℓ _ ω hωa hωn hDini
      rw [show conjExponent (k + 1) p hp hpn = p / (p - 1) from rfl]
      positivity

end PLaplace.Paper

end
