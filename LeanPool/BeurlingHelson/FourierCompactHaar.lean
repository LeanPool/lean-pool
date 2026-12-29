/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactApproximation
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Haar measure and character Fourier basis on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactHaar
open MeasureTheory UnitAddTorus FourierCompactApproximation TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup Γ]

/-- Classical decidable equality on the index group. -/
local instance indexDecidableEq : DecidableEq Γ := Classical.decEq Γ

/-- The whole compact group as a compact set with nonempty interior. -/
def compactUniv : PositiveCompacts G := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
/-- The additive Haar measure normalized on the whole compact group. -/
def compactHaar : Measure G := Measure.addHaarMeasure compactUniv

instance : IsProbabilityMeasure (compactHaar : Measure G) :=
  ⟨Measure.addHaarMeasure_self⟩
instance : Measure.IsAddHaarMeasure (compactHaar : Measure G) := by
  unfold compactHaar
  infer_instance
instance : (compactHaar : Measure G).Regular := by
  unfold compactHaar
  infer_instance

variable (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ))

/-- The Fourier coefficient of `f` at `γ`, the Haar integral of the conjugate character times `f`.
-/
def haarCoeff (f : G → ℂ) (γ : Γ) : ℂ :=
  ∫ x, conj (charMap χ hc γ x)*f x ∂(compactHaar : Measure G)

omit [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem charMap_point_norm (γ : Γ) (x : G) : ‖charMap χ hc γ x‖=1 := Circle.norm_coe _

omit [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem charMap_norm (γ : Γ) : ‖charMap χ hc γ‖=1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr (fun x=>(charMap_point_norm χ hc γ x).le)
  · exact (charMap_point_norm χ hc γ 0).ge.trans ((charMap χ hc γ).norm_coe_le_norm 0)

omit [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem charMap_eval_mul (γ : Γ) (x y : G) :
    charMap χ hc γ (x+y)=charMap χ hc γ x*charMap χ hc γ y := by
  simp [charMap,AddCircle.toCircle_add]

omit [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem charMap_nontrivial (hi : Function.Injective χ) (γ : Γ) (hn : γ ≠ 0) :
    ∃ x, charMap χ hc γ x≠1 := by
  by_contra! h
  apply hn
  apply hi
  ext x
  have H := h x
  change ((AddCircle.toCircle (χ γ x):Circle):ℂ)=1 at H
  have He : AddCircle.toCircle (χ γ x)=1 := Circle.ext (by simpa using H)
  have hi' : Function.Injective (AddCircle.toCircle : UnitAddCircle→Circle) :=
    by
      intro u v he
      apply (AddCircle.homeomorphCircle (by norm_num : (1:ℝ)≠0)).injective
      simpa only [AddCircle.homeomorphCircle_apply] using he
  apply hi'
  simpa using He

theorem integral_charMap (hi : Function.Injective χ) (γ : Γ) :
    (∫ x,charMap χ hc γ x ∂(compactHaar : Measure G))=if γ=0 then 1 else 0 := by
  classical
  by_cases h : γ=0
  · subst γ
    simp [charMap_zero]
  · obtain ⟨y,hy⟩:=charMap_nontrivial χ hc hi γ h
    have hh := integral_add_right_eq_self (μ:=(compactHaar : Measure G)) (fun x=>charMap χ hc γ x) y
    have he : (fun x=>charMap χ hc γ (x+y))=fun x=>charMap χ hc γ x*charMap χ hc γ y :=
      funext (fun x=>charMap_eval_mul χ hc γ x y)
    rw [he,integral_mul_const] at hh
    have hz : (∫ x,charMap χ hc γ x ∂(compactHaar : Measure G))=0 := by
      by_contra hn
      exact hy (mul_left_cancel₀ hn (hh.trans (mul_one _).symm))
    simp [h,hz]

/-- The character indexed by `γ` as an element of `L^2` of Haar measure. -/
abbrev charLp (γ : Γ) : Lp ℂ 2 (compactHaar : Measure G) :=
  ContinuousMap.toLp (E:=ℂ) 2 compactHaar ℂ (charMap χ hc γ)

theorem orthonormal_charMap (hi : Function.Injective χ) : Orthonormal ℂ (charLp χ hc) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  change inner ℂ ((charMap χ hc a).toLp 2 compactHaar ℂ) ((charMap χ hc b).toLp 2 compactHaar ℂ)=_
  rw [ContinuousMap.inner_toLp]
  have he : (fun x=>charMap χ hc b x*conj (charMap χ hc a x))=
      fun x=>charMap χ hc (b-a) x := by
    funext x
    rw [sub_eq_add_neg,charMap_add,charMap_neg]
    simp
  rw [he,integral_charMap χ hc hi]
  by_cases h:a=b
  · simp [h]
  · simp [h,sub_ne_zero.mpr (Ne.symm h)]

theorem span_charLp_dense (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y) :
    (Submodule.span ℂ (Set.range (charLp χ hc))).topologicalClosure=⊤ := by
  have hh : (Submodule.span ℂ (Set.range (charMap χ hc))).topologicalClosure=⊤ := by
    apply SetLike.coe_injective
    exact (char_span_dense χ hc hsep).closure_eq
  have hd := (ContinuousMap.toLp_denseRange ℂ compactHaar ℂ
      (show (2:ℝ≥0∞)≠⊤ by simp)).topologicalClosure_map_submodule hh
  rw [Submodule.map_span] at hd
  have he : (⇑(ContinuousMap.toLp 2 compactHaar ℂ : C(G,ℂ)→L[ℂ] Lp ℂ 2 compactHaar)) '' Set.range
      (charMap χ hc) =
      Set.range (charLp χ hc) := by
    rw [←Set.range_comp]
    rfl
  change (Submodule.span ℂ ((⇑(ContinuousMap.toLp 2 compactHaar ℂ : C(G,
      ℂ)→L[ℂ] Lp ℂ 2 compactHaar)) '' Set.range (charMap χ hc))).topologicalClosure=⊤ at hd
  rwa [he] at hd

/-- The Hilbert basis of `L^2` of Haar measure formed by an injective, point-separating family of
characters. -/
def charHilbertBasis (hi : Function.Injective χ) (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y) :
    HilbertBasis Γ ℂ (Lp ℂ 2 (compactHaar : Measure G)) :=
  HilbertBasis.mk (orthonormal_charMap χ hc hi) (span_charLp_dense χ hc hsep).ge

theorem charBasis_repr_continuous (hi : Function.Injective χ)
    (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y) (f : C(G,ℂ)) (γ : Γ) :
    (charHilbertBasis χ hc hi hsep).repr (f.toLp 2 compactHaar ℂ) γ=haarCoeff χ hc f γ := by
  rw [HilbertBasis.repr_apply_apply]
  have he : (charHilbertBasis χ hc hi hsep) γ=charLp χ hc γ := congrFun (HilbertBasis.coe_mk _ _) γ
  rw [he]
  change inner ℂ ((charMap χ hc γ).toLp 2 compactHaar ℂ) (f.toLp 2 compactHaar ℂ)=_
  rw [ContinuousMap.inner_toLp]
  unfold haarCoeff
  simp only [mul_comm]

/-- Actual normalized Haar coefficient summability yields uniform convergence
to the original continuous compact-group function, not a supplied series. -/
theorem haar_series_uniform (hi : Function.Injective χ)
    (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y) (f : C(G,ℂ))
    (hs : Summable (fun γ=>‖haarCoeff χ hc f γ‖)) :
    HasSum (fun γ=>haarCoeff χ hc f γ • charMap χ hc γ) f := by
  let pol : Γ→C(G,ℂ) := fun γ=>haarCoeff χ hc f γ • charMap χ hc γ
  have hsum : Summable pol := Summable.of_norm (by
    unfold pol
    simpa only [norm_smul,charMap_norm χ hc,mul_one] using hs)
  let T : C(G,ℂ) →L[ℂ] Lp ℂ 2 compactHaar := ContinuousMap.toLp 2 compactHaar ℂ
  have hL := (charHilbertBasis χ hc hi hsep).hasSum_repr (T f)
  have h1 : ⇑(charHilbertBasis χ hc hi hsep)=charLp χ hc := HilbertBasis.coe_mk _ _
  have hL' : HasSum (T ∘ pol) (T f) := by
    convert hL using 1
    funext γ
    unfold pol
    rw [Function.comp_apply,map_smul,h1,charBasis_repr_continuous χ hc hi hsep]
  exact ContinuousMap.hasSum_of_hasSum_Lp hsum hL'

theorem haar_series_pointwise (hi : Function.Injective χ)
    (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y) (f : C(G,ℂ))
    (hs : Summable (fun γ=>‖haarCoeff χ hc f γ‖)) (x : G) :
    f x=∑' γ,haarCoeff χ hc f γ*charMap χ hc γ x := by
  have h := (ContinuousMap.evalCLM ℂ x).hasSum (haar_series_uniform χ hc hi hsep f hs)
  simpa only [ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul] using h.tsum_eq.symm

end FourierCompactHaar

end
end FourierBank
