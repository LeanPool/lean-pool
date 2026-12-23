/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Sobolev
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests

/-! # Foldlem: Pairing -/

public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace PLaplace.Paper

private theorem gradient_eq {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : HasWeakGradient D u G) (hH : HasWeakGradient D u H) :
    G =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] H := by
  have loc {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : HasWeakGradient D u V) (i : Fin n) :
      LocallyIntegrableOn (fun x => V x i) (D : Set (Fin n → ℝ)) volume := by
    refine (locallyIntegrableOn_iff D.isOpen.isLocallyClosed).mpr fun K hKD hK => ?_
    obtain ⟨χ, hχ, hχc, hχD, _, W, _, hKW, _, hχ1⟩ :=
      exists_smooth_cutoff_eq_one D.isOpen hK hKD
    have hi : IntegrableOn (fun x => V x i * χ x) (D : Set (Fin n → ℝ)) volume :=
      (hV i χ hχ hχc hχD).2.1
    refine (hi.mono_set hKD).congr_fun
      (fun x hx => by simp only [hχ1 x (hKW hx), mul_one]) hK.isClosed.measurableSet
  exact weakGradient_ae_eq (loc hG) (loc hH) fun i φ hφ hc hs =>
    neg_injective (((hG i φ hφ hc hs).2.2).symm.trans (hH i φ hφ hc hs).2.2)

private theorem pair_on_reflection {k : ℕ} (a b : Fin (k + 1) → ℝ) :
    dot (reflectLast a) (reflectLast b) = dot a b := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  simp only [X4_reflectLast_apply]
  split_ifs <;> simp

private theorem reflect_field {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (y z : Fin (k + 1) → ℝ) :
    foldField Ω Ψ hΨ B (reflectLast y) (reflectLast z) =
      reflectLast (foldField Ω Ψ hΨ B y z) := by
  rcases lt_trichotomy (y (Fin.last k)) 0 with h | h | h
  · simp [foldField, h, h.not_gt, X4_reflectLast_last, X4_reflectLast_reflectLast]
  · have h0 : reflectLast (0 : Fin (k + 1) → ℝ) = 0 := X4_reflectLast_of_last_eq_zero rfl
    simp [foldField, h, X4_reflectLast_last, h0]
  · simp [foldField, h, h.not_gt, X4_reflectLast_last, X4_reflectLast_reflectLast]

private theorem fold_restrict_upper {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {D H : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hD : (D : Set (Fin (k + 1) → ℝ)) = O ∩ (Ω : Set (Fin (k + 1) → ℝ)))
    (hH : (H : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    {L₁ L₂ : NNReal} (hLip : LipPair Ψ L₁ L₂) :
    ∃ T : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
      T.source = ↑(H ⊓ upperHalfSpace k) ∧ T.target = (D : Set (Fin (k + 1) → ℝ)) ∧
      (⇑T) = Ψ ∧ LipPair T L₁ L₂ ∧ T.source ⊆ Ψ.source := by
  let P := H ⊓ upperHalfSpace k
  have ht : (D : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.target := by
    rw [hD]
    exact fun _ hx => (hO.2.1 hx.1).1
  have hn {x : Fin (k + 1) → ℝ} (hx : x ∈ O) : 0 ≤ Ψ.symm x (Fin.last k) := by
    by_contra! h
    have hm := Ψ.map_target (hO.2.1 hx).1
    rw [hO.1.1] at hm
    have hbad : x ∈ Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
      rw [← hO.1.2.2.2.2]
      exact ⟨Ψ.symm x, ⟨hm, h⟩, Ψ.right_inv (hO.2.1 hx).1⟩
    exact hbad.2 (hO.2.1 hx).2
  have hP {y : Fin (k + 1) → ℝ} (hy : y ∈ P) : y ∈ Ψ.symm '' O := by
    obtain ⟨hy, hpos⟩ := X4_mem_Hp.mp hy
    rw [hH] at hy
    rcases hy with hy | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact hy
    · rw [X4_reflectLast_last] at hpos
      linarith [hn hx]
  have hs : (P : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hP hy
    exact Ψ.map_target (hO.2.1 hx).1
  have hI : Ψ.IsImage (P : Set (Fin (k + 1) → ℝ)) (D : Set (Fin (k + 1) → ℝ)) := by
    intro y hy
    rw [hD]
    constructor
    · intro hyD
      have hyΩ : Ψ y ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) := ⟨Ψ.map_source hy, hyD.2⟩
      rw [← hO.1.2.2.1] at hyΩ
      obtain ⟨z, hz, he⟩ := hyΩ
      rw [← hO.1.1] at hz
      have hz' := Ψ.injOn hz.1 hy he
      refine X4_mem_Hp.mpr ⟨?_, hz' ▸ hz.2⟩
      rw [hH]
      exact Or.inl ⟨Ψ y, hyD.1, Ψ.left_inv hy⟩
    · intro hyP
      obtain ⟨x, hx, he⟩ := hP hyP
      refine ⟨?_, ?_⟩
      · rwa [← he, Ψ.right_inv (hO.2.1 hx).1]
      · have hb : Ψ y ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) := by
          rw [← hO.1.2.2.1]
          exact ⟨y, ⟨hO.1.1 ▸ hy, (X4_mem_Hp.mp hyP).2⟩, rfl⟩
        exact hb.2
  have hsI : Ψ.source ∩ (P : Set (Fin (k + 1) → ℝ)) = P := Set.inter_eq_right.mpr hs
  have htI : Ψ.target ∩ (D : Set (Fin (k + 1) → ℝ)) = D := Set.inter_eq_right.mpr ht
  let T := hI.restr (by rw [hsI]; exact P.isOpen)
  refine ⟨T, hsI, htI, rfl, ⟨?_, ?_⟩, fun _ hy => hy.1⟩
  · exact
    fun x hx y hy => hLip.1 x hx.1 y hy.1
  · exact fun x hx y hy => hLip.2 x hx.1 y hy.1

private theorem chart_integrable_iff {k : ℕ}
    {T : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {L₁ L₂ : NNReal} (hT : LipPair T L₁ L₂) (f : (Fin (k + 1) → ℝ) → ℝ) :
    IntegrableOn f T.target volume ↔
      IntegrableOn (fun y => |(chartJacobian T y).det| * f (T y)) T.source volume := by
  obtain ⟨S, hSs, hSm, hSd, hSa, hTa⟩ := X2_exists_good_set hT
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSm
    (fun y hy => (hSd y hy).hasFDerivAt.hasFDerivWithinAt) (T.injOn.mono hSs) f
  simp only [smul_eq_mul] at h
  simp_rw [chartJacobian, X2_jacobian_det_eq]
  exact ⟨fun hf => ((h.mp (hf.congr_set_ae hTa.symm))).congr_set_ae hSa,
    fun hf => ((h.mpr (hf.congr_set_ae hSa.symm))).congr_set_ae hTa⟩

/-- `foldlem#pairing`: the paired flux has the Jacobian factor
on the upper half, is even under reflection, and its weighted integral doubles under folding. -/
theorem foldlem.pairing {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (OΩ OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hOΩ : (OΩ : Set (Fin (k + 1) → ℝ)) = O ∩ (Ω : Set (Fin (k + 1) → ℝ)))
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO) :
    let upper : Set (Fin (k + 1) → ℝ) := {y | 0 < y (Fin.last k)}
    ∀ (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
      (w φ : (Fin (k + 1) → ℝ) → ℝ) (Dw Dφ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)),
      MemSobolev OΩ 1 le_rfl w Dw → MemSobolev OΩ 1 le_rfl φ Dφ →
      ∀ DwΨ DφΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
        HasWeakGradient OΨ (foldFunction Ω Ψ O hO w) DwΨ →
        HasWeakGradient OΨ (foldFunction Ω Ψ O hO φ) DφΨ →
        let pairΨ : (Fin (k + 1) → ℝ) → ℝ := fun y =>
          dot (foldField Ω Ψ hO.1 B y (DwΨ y)) (DφΨ y)
        (∀ᵐ y ∂volume.restrict ((OΨ : Set (Fin (k + 1) → ℝ)) ∩ upper),
          pairΨ y = |(chartJacobian Ψ y).det| * dot (B (Ψ y) (Dw (Ψ y))) (Dφ (Ψ y))) ∧
        (∀ᵐ y ∂volume.restrict (OΨ : Set (Fin (k + 1) → ℝ)), pairΨ (reflectLast y) = pairΨ y) ∧
        ∀ f : (Fin (k + 1) → ℝ) → ℝ,
          AEMeasurable f (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ))) →
          (Integrable (fun y => foldFunction Ω Ψ O hO f y * pairΨ y)
              (volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))) ∨
            Integrable (fun x => f x * dot (B x (Dw x)) (Dφ x))
              (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ)))) →
          Integrable (fun y => foldFunction Ω Ψ O hO f y * pairΨ y)
              (volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))) ∧
            Integrable (fun x => f x * dot (B x (Dw x)) (Dφ x))
              (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ))) ∧
            ∫ y in (OΨ : Set (Fin (k + 1) → ℝ)), foldFunction Ω Ψ O hO f y * pairΨ y =
              2 * ∫ x in (OΩ : Set (Fin (k + 1) → ℝ)), f x * dot (B x (Dw x)) (Dφ x) := by
  intro upper B w φ Dw Dφ hw hφ DwΨ DφΨ hDw hDφ pairΨ
  classical
  let P := OΨ ⊓ upperHalfSpace k
  have hsym : reflectLast ⁻¹' (OΨ : Set (Fin (k + 1) → ℝ)) = OΨ := by
    ext y
    change reflectLast y ∈ (OΨ : Set (Fin (k + 1) → ℝ)) ↔ y ∈ (OΨ : Set (Fin (k + 1) → ℝ))
    rw [hOΨ]
    have hR : ∀ {z}, z ∈ foldedPatch Ω Ψ O hO → reflectLast z ∈ foldedPatch Ω Ψ O hO :=
      fun {z} hz => foldedPatch_reflect Ω Ψ O hO ▸ Set.mem_image_of_mem reflectLast hz
    exact ⟨fun hy => X4_reflectLast_reflectLast y ▸ hR hy, hR⟩
  obtain ⟨L₁, L₂, hL⟩ := hO.1.2.1
  obtain ⟨T, hTs, hTt, hTe, hTL, hsub⟩ := fold_restrict_upper hO hOΩ hOΨ hL
  obtain ⟨_, _, hfold⟩ := (foldlem.sobolev Ω Ψ O hO).1 1 le_rfl L₁ L₂
  obtain ⟨G, hG, _, hGJ, hGR⟩ := hfold Ω Ψ O hO hL OΩ OΨ hOΩ hOΨ w Dw hw
  obtain ⟨H, hH, _, hHJ, hHR⟩ := hfold Ω Ψ O hO hL OΩ OΨ hOΩ hOΨ φ Dφ hφ
  have hGa := gradient_eq hDw hG.2.2
  have hHa := gradient_eq hDφ hH.2.2
  have hPsub : (P : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := by
    rw [← hTs]
    exact hsub
  have hj := ae_restrict_of_ae_restrict_of_subset hPsub (jacobian_inverse_ae hL).2.2.2
  have hpair : ∀ᵐ y ∂volume.restrict (P : Set (Fin (k + 1) → ℝ)),
      pairΨ y = |(chartJacobian Ψ y).det| * dot (B (Ψ y) (Dw (Ψ y))) (Dφ (Ψ y)) := by
    filter_upwards [hGJ, hHJ, ae_restrict_of_ae_restrict_of_subset (X4_Hp_subset OΨ) hGa,
      ae_restrict_of_ae_restrict_of_subset (X4_Hp_subset OΨ) hHa, hj,
      ae_restrict_mem (X4_measurableSet_Hp OΨ)] with y h1 h2 h3 h4 hJ hy
    let J := chartJacobian Ψ y
    let K := chartJacobian Ψ.symm (Ψ y)
    have hKJ : K * J = 1 := hJ.2.2.1
    have hJK : J * K = 1 := hJ.2.2.2.1
    have hInv : J⁻¹ = K := Matrix.inv_eq_left_inv hKJ
    have hp := (X4_mem_Hp.mp hy).2
    have harg : K.transpose.mulVec (J.transpose.mulVec (Dw (Ψ y))) = Dw (Ψ y) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hJK, Matrix.transpose_one,
          Matrix.one_mulVec]
    change dot (foldField Ω Ψ hO.1 B y (DwΨ y)) (DφΨ y) = _
    rw [h3, h4, h1, h2]
    simp only [foldField, ite_eq_left hp]
    change dot (|J.det| • J⁻¹.mulVec (B (Ψ y) (J⁻¹.transpose.mulVec (J.transpose.mulVec (Dw (Ψ
        y))))))
      (J.transpose.mulVec (Dφ (Ψ y))) = _
    rw [hInv, harg]
    change (|J.det| • K.mulVec (B (Ψ y) (Dw (Ψ y)))) ⬝ᵥ (J.transpose.mulVec (Dφ (Ψ y))) = _
    rw [smul_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hJK, Matrix.one_mulVec]
    rfl
  have hpairR : ∀ᵐ y ∂volume.restrict (OΨ : Set (Fin (k + 1) → ℝ)),
      pairΨ (reflectLast y) = pairΨ y := by
    have hR (a b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
        (ha : a =ᵐ[volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))] b)
        (hb : ∀ᵐ y ∂volume.restrict (OΨ : Set (Fin (k + 1) → ℝ)),
          b (reflectLast y) = reflectLast (b y)) :
        ∀ᵐ y ∂volume.restrict (P : Set (Fin (k + 1) → ℝ)),
          a (reflectLast y) = reflectLast (a y) := by
      filter_upwards [(X4_ae_split OΨ hsym).mp ha |>.1, (X4_ae_split OΨ hsym).mp ha |>.2,
        (X4_ae_split OΨ hsym).mp hb |>.1] with y h1 h2 h3
      rw [h1, h2, h3]
    have hupper : ∀ᵐ y ∂volume.restrict (P : Set (Fin (k + 1) → ℝ)),
        pairΨ (reflectLast y) = pairΨ y := by
      filter_upwards [hR DwΨ G hGa hGR, hR DφΨ H hHa hHR] with y h1 h2
      change dot (foldField Ω Ψ hO.1 B (reflectLast y) (DwΨ (reflectLast y)))
        (DφΨ (reflectLast y)) = _
      rw [h1, h2, reflect_field hO.1, pair_on_reflection]
    exact (X4_ae_split OΨ hsym).mpr ⟨hupper, hupper.mono fun y hy => by
      rw [X4_reflectLast_reflectLast, hy]⟩
  refine ⟨hpair, hpairR, ?_⟩
  intro f _ hint
  let g : (Fin (k + 1) → ℝ) → ℝ := fun x => f x * dot (B x (Dw x)) (Dφ x)
  let F : (Fin (k + 1) → ℝ) → ℝ := fun y => foldFunction Ω Ψ O hO f y * pairΨ y
  have hF : F =ᵐ[volume.restrict (P : Set (Fin (k + 1) → ℝ))]
      (fun y => |(chartJacobian Ψ y).det| * g (Ψ y)) := by
    filter_upwards [hpair, ae_restrict_mem (X4_measurableSet_Hp OΨ)] with y hy hyP
    obtain ⟨hyO, hypos⟩ := X4_mem_Hp.mp hyP
    rw [hOΨ] at hyO
    simp only [F, foldFunction, ite_eq_left hyO, ite_eq_left hypos.le, hy, g]
    ring
  have hFR : (fun y => F (reflectLast y)) =ᵐ[volume.restrict (P : Set (Fin (k + 1) → ℝ))] F := by
    filter_upwards [(X4_ae_split OΨ hsym).mp hpairR |>.1,
      ae_restrict_mem (X4_measurableSet_Hp OΨ)] with y hy hyP
    obtain ⟨hyO, hypos⟩ := X4_mem_Hp.mp hyP
    have hyR : reflectLast y ∈ (OΨ : Set (Fin (k + 1) → ℝ)) := by
      change y ∈ reflectLast ⁻¹' (OΨ : Set (Fin (k + 1) → ℝ))
      rwa [hsym]
    rw [hOΨ] at hyR hyO
    have hyn : ¬ 0 ≤ reflectLast y (Fin.last k) := by
      rw [X4_reflectLast_last]
      linarith
    simp only [F, foldFunction, ite_eq_left hyO, ite_eq_left hyR, ite_eq_left hypos.le,
      ite_eq_right hyn, X4_reflectLast_reflectLast, hy]
  have hI : IntegrableOn g (OΩ : Set (Fin (k + 1) → ℝ)) volume ↔
      IntegrableOn F (P : Set (Fin (k + 1) → ℝ)) volume := by
    have he := chart_integrable_iff hTL g
    simp only [hTs, hTt] at he
    unfold chartJacobian at he hF
    rw [hTe] at he
    exact he.trans (integrableOn_congr_fun_ae hF.symm)
  have hI' : IntegrableOn F (OΨ : Set (Fin (k + 1) → ℝ)) volume ↔
      IntegrableOn F (P : Set (Fin (k + 1) → ℝ)) volume := by
    change Integrable F _ ↔ Integrable F _
    rw [X4_restrict_eq OΨ hsym, integrable_add_measure]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    exact ((X4_mp_upper OΨ).integrable_comp_emb X4_measurableEmbedding).mp (h.congr hFR.symm)
  have hg : IntegrableOn g (OΩ : Set (Fin (k + 1) → ℝ)) volume :=
    hint.elim (fun h => hI.mpr (hI'.mp h)) id
  have hFg := hI'.mpr (hI.mp hg)
  refine ⟨hFg, hg, ?_⟩
  have hgt : IntegrableOn g T.target volume := hTt.symm ▸ hg
  have he := (integral_chart hTL g hgt).2
  simp only [hTs, hTt, hTe] at he
  rw [X4_integral_split OΨ hsym hFg, integral_congr_ae hFR, ← two_mul]
  congr 1
  exact (integral_congr_ae hF).trans he.symm

end PLaplace.Paper

end
