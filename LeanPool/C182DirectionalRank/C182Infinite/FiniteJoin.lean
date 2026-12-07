/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Infinite.EigenAction
public import LeanPool.C182DirectionalRank.C182Infinite.RegularizedEnergy
public import LeanPool.C182DirectionalRank.C182Ratio.Normalized

/-! # Finite Join -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct CStarAlgebra Matrix ComplexOrder

namespace C182Infinite

open U22V C182Aperture C182Ratio C182TriadOp

section General

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  {ι I : Type*} [Fintype ι] [DecidableEq ι]

theorem logWeight_selfAdjoint (B : End H) : IsSelfAdjoint (logWeight B) := by
  have hc : IsSelfAdjoint (cfc (fun x : ℝ => Real.sqrt (logReg x)) B) := cfc_predicate _ _
  by_cases hb : IsSelfAdjoint B
  · exact (IsSelfAdjoint.commute_iff hc (hb.sub (IsSelfAdjoint.one (End H)))).mp
      (((Commute.refl B).cfc_real _).sub_right (Commute.one_right _))
  · simp [logWeight,cfc_apply_of_not_predicate B hb]

theorem logWeight_apply_eigenvector (B : End H) (hB : IsSelfAdjoint B)
    {v : H} (hv : v ≠ 0) {x : ℝ} (he : B v = x • v)
    (hs : ∀ y ∈ spectrum ℝ B, 0 < y) :
    logWeight B v = ((x-1) * Real.sqrt (logReg x)) • v := by
  have hf : ContinuousOn (fun y : ℝ => Real.sqrt (logReg y)) (spectrum ℝ B) := fun y hy =>
    (Real.continuous_sqrt.continuousAt.comp (logReg_continuousAt (hs y hy))).continuousWithinAt
  have hc := cfc_apply_eigenvector B hB hv he hf
  change (cfc (fun y : ℝ => Real.sqrt (logReg y)) B) ((B-1) v) = _
  have hd : (B-1) v = (x-1) • v := by
    rw [sub_apply,one_apply_eq_self,he,sub_smul,one_smul]
  rw [hd,map_smul_of_tower,hc,smul_smul]

omit [CompleteSpace F] in
theorem supportMatrix_mulVec_repr (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) (B : End H)
    (hB : ∀ x ∈ tagSupport p T, B x ∈ tagSupport p T) (v : tagSupport p T) :
    (supportMatrix p T B) *ᵥ ⇑((supportBasis p T).repr v) =
    ⇑((supportBasis p T).repr ⟨B v,hB v v.property⟩) := by
  let E := tagSupport p T
  let b := supportBasis p T
  let w := tagFrame p T
  have he : (v : H) = ∑ j, b.repr v j • w j := by
    have hv := congrArg (fun z : E => (z:H)) (b.sum_repr v).symm
    simpa only [Submodule.coe_sum,Submodule.coe_smul,supportBasis_val,b,w] using hv
  funext i
  have hi : ((b.repr ⟨B v,hB v v.property⟩) i) = ⟪w i,B v⟫_ℂ := by
    rw [OrthonormalBasis.repr_apply_apply]
    change ⟪(b i : H),B v⟫_ℂ = _
    rw [supportBasis_val]
  calc
    _ = ∑ j, ⟪w i,B (w j)⟫_ℂ * b.repr v j := rfl
    _ = ⟪w i,B (∑ j, b.repr v j • w j)⟫_ℂ := by
      simp only [map_sum,map_smul,inner_sum,inner_smul_right,mul_comm]
    _ = _ := by rw [← he,hi]

omit [CompleteSpace F] in
/-- Orthonormal basis on the tag support, transported from the Hermitian support matrix. -/
def supportEigenBasis (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (B : End H) (hB : (supportMatrix p T B).IsHermitian) :
    OrthonormalBasis (TagIndex p T) ℂ (tagSupport p T) :=
  hB.eigenvectorBasis.map (supportBasis p T).repr.symm

omit [CompleteSpace F] in
theorem supportEigenBasis_eqn (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (B : End H) (hp : ∀ x ∈ tagSupport p T, B x ∈ tagSupport p T)
    (hB : (supportMatrix p T B).IsHermitian) (i : TagIndex p T) :
    B (supportEigenBasis p T B hB i) = hB.eigenvalues i • (supportEigenBasis p T B hB i : H) := by
  let b := supportBasis p T
  let w := supportEigenBasis p T B hB i
  have hw : b.repr w = hB.eigenvectorBasis i := by
    simp [w,supportEigenBasis,b]
  have h := supportMatrix_mulVec_repr p T B hp w
  rw [hw,hB.mulVec_eigenvectorBasis] at h
  have hv : (⟨B w,hp w w.property⟩ : tagSupport p T) = hB.eigenvalues i • w := by
    apply b.repr.injective
    ext j
    have e := congrFun h.symm j
    have hs : b.repr (hB.eigenvalues i • w) = hB.eigenvalues i • b.repr w :=
      LinearMap.map_smul_of_tower b.repr.toLinearEquiv.toLinearMap _ _
    rw [hs,hw]
    exact e
  exact congrArg (fun v : tagSupport p T => (v : H)) hv

/-- Trace of a nonnegative square supported on the exact finite marked
subspace. Tonelli and finite Parseval prove this for every ambient basis. -/
theorem hsEnergy_on_finite_support (e : HilbertBasis I ℂ H) {E : Submodule ℂ H}
    {J : Type*} [Fintype J] (b : OrthonormalBasis J ℂ E) (W : End H)
    (hW : ∀ x : H, W x ∈ E) :
    hsEnergy e W = ∑ j, ENNReal.ofReal (‖W.adjoint (b j)‖^2) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b.toBasis
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  unfold hsEnergy
  have pf (i : I) :
      ENNReal.ofReal (‖W (e i)‖^2) =
        ∑' j, ENNReal.ofReal (‖⟪(b j : H),W (e i)⟫_ℂ‖^2) := by
    let v : E := ⟨W (e i),hW _⟩
    change ENNReal.ofReal (‖v‖^2) =
      ∑' j, ENNReal.ofReal (‖⟪b j,v⟫_ℂ‖^2)
    simpa only [OrthonormalBasis.coe_toHilbertBasis] using (extended_parseval b.toHilbertBasis
        v).symm
  simp_rw [pf,← adjoint_inner_left W]
  rw [tsum_comm,tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  have hj (i : I) : ‖⟪W.adjoint (b j),e i⟫_ℂ‖=‖⟪e i,W.adjoint (b j)⟫_ℂ‖ :=
    norm_inner_symm (𝕜:=ℂ) _ _
  simp_rw [hj,extended_parseval e]

theorem normalized_range_sub_one (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) (hn : ‖T.comp T.adjoint‖ < 1) (x : H) :
    (p.normalizedGram (T.comp T.adjoint)-1) x ∈ tagSupport p T := by
  let K := T.comp T.adjoint
  let L := p.blockInverseRoot K
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint T)
  have hl := preserves_of_commutes_support (tagSupport p T) L
    (blockInverseRoot_commutes_tagSupport p T)
  rw [p.normalizedGram_minus_one K (p.blockDeficiency_strict K hK hn)]
  apply hl
  change p.tagDiagonal K (L x) - K (L x) ∈ tagSupport p T
  apply Submodule.sub_mem
  · rw [MarkedBlocks.tagDiagonal,sum_apply]
    apply Submodule.sum_mem
    intro i _
    exact mark_preserves_tagSupport p T i (image_mem_tagSupport p T _)
  · exact image_mem_tagSupport p T _

theorem regularizedTrace_eq_supportTrace (e : HilbertBasis I ℂ H)
    (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (hn : ‖T.comp T.adjoint‖ < 1) :
    let K := T.comp T.adjoint
    let B := p.normalizedGram K
    let hB := frameMatrix_posDef (tagFrame p T) (tagFrame_orthonormal p T) B
      (p.normalizedGram_strict K (nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint T)) hn)
    regularizedTrace e B = ∑ i, let x := hB.isHermitian.eigenvalues i; x-1-Real.log x := by
  dsimp only
  let K := T.comp T.adjoint
  let B := p.normalizedGram K
  let E := tagSupport p T
  let J := E.starProjection
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint T)
  have hb := (p.normalizedGram_strict K hK hn).isSelfAdjoint
  let hM : (supportMatrix p T B).PosDef :=
    frameMatrix_posDef (tagFrame p T) (tagFrame_orthonormal p T) B (p.normalizedGram_strict K hK hn)
  let b := supportEigenBasis p T B hM.isHermitian
  have hJ : Commute J B :=
    ((blockInverseRoot_commutes_tagSupport p T).mul_right
      ((Commute.one_right J).sub_right (gram_commutes_supportProjection p T))).mul_right
      (blockInverseRoot_commutes_tagSupport p T)
  have hBE := preserves_of_commutes_support E B hJ
  let f (x : ℝ) := Real.sqrt (logReg x)
  have hw : ∀ v : H, logWeight B v ∈ E := fun v => by
    apply preserves_of_commutes_support E (cfc f B) (hJ.symm.cfc_real f).symm
    exact normalized_range_sub_one p T hn v
  have hp : ∀ x ∈ spectrum ℝ B, 0 < x := fun x hx =>
    (sub_pos.mpr hn).trans_le (normalized_spectrum_interval p K hK le_rfl hn hx).1
  change regularizedTrace e B = ∑ i, let x := hM.isHermitian.eigenvalues i; x-1-Real.log x
  unfold regularizedTrace
  rw [hsEnergy_on_finite_support e b _ hw,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  let x := hM.isHermitian.eigenvalues i
  have hv : ‖(b i : H)‖=1 := b.orthonormal.norm_eq_one i
  have hv' : (b i : H) ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hv
    norm_num at hv
  have hh := logWeight_apply_eigenvector B hb hv'
    (supportEigenBasis_eqn p T B hBE hM.isHermitian i) hp
  have hx : 0 < x := hM.eigenvalues_pos i
  rw [← ContinuousLinearMap.star_eq_adjoint,(logWeight_selfAdjoint B).star_eq,hh,norm_smul,hv,
      mul_one,
    Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (logReg_nonneg hx)]
  change (ENNReal.ofReal ((x-1)^2*logReg x)).toReal = x-1-Real.log x
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (logReg_nonneg hx)),mul_comm,
      logReg_mul_square hx]

end General

end C182Infinite
