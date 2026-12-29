/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCommonEigenline
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.CompactOpen

/-! # Eigencharacters separating moved points -/

@[expose] public section
namespace FourierBank
noncomputable section
open FourierCommonEigenline
open scoped InnerProductSpace
namespace FourierEigencharacter
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
/-- Eigenline-to-character adapter for an actual strongly continuous finite
dimensional unitary group action. -/
theorem character_separates_moved {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (U : G → W →ₗᵢ[ℂ] W)
    (hzero : ∀ v, U 0 v = v)
    (hadd : ∀ x y v, U (x + y) v = U x (U y v))
    (hcont : ∀ v, Continuous (fun x => U x v))
    (a : G) (hmoved : ∃ z, U a z ≠ z) :
    ∃ χ : G→ₜ+ AddCircle (1:ℝ), χ a≠0 := by
  classical
  have hc (x y:G) : Commute (U x).toLinearMap (U y).toLinearMap := by
    change (U x).toLinearMap*(U y).toLinearMap=(U y).toLinearMap*(U x).toLinearMap
    ext v
    change U x (U y v)=U y (U x v)
    rw [←hadd,←hadd,add_comm]
  obtain ⟨v,hv,hm,he⟩:=common_eigenline_moved U hc a hmoved
  let b : G→ℂ := fun x=>⟪v,U x v⟫_ℂ/⟪v,v⟫_ℂ
  have hb (x:G) : U x v=b x•v := by
    obtain ⟨α,hα⟩:=he x
    have hh : ⟪v,v⟫_ℂ≠0:=inner_self_ne_zero.mpr hv
    have H : b x=α := by
      unfold b
      rw [hα,inner_smul_right,mul_div_cancel_right₀ _ hh]
    rw [H,hα]
  have hnorm (x:G) : ‖b x‖=1 := by
    have H := congrArg (fun z:W=>‖z‖) (hb x)
    change ‖U x v‖=‖b x•v‖ at H
    rw [LinearIsometry.norm_map,norm_smul] at H
    have hn : ‖v‖≠0:=norm_ne_zero_iff.mpr hv
    exact mul_right_cancel₀ hn (by linarith)
  have hb0 : b 0=1 := by
    apply smul_left_injective ℂ hv
    change b 0 • v=1•v
    rw [←hb,hzero,one_smul]
  have hbadd (x y:G) : b (x+y)=b x*b y := by
    apply smul_left_injective ℂ hv
    change b (x+y) • v=(b x*b y)•v
    rw [←hb,hadd,hb y,map_smul,hb x,mul_comm (b x),mul_smul]
  have hbc : Continuous b := (continuous_const.inner (hcont v)).div_const _
  let z : G→Circle := fun x=>⟨b x,by change dist (b x) 0=1; simpa [dist_zero_right] using hnorm x⟩
  have hzc : Continuous z := hbc.subtype_mk _
  have hz0 : z 0=1:=Subtype.ext hb0
  have hzadd (x y:G) : z (x+y)=z x*z y:=Subtype.ext (hbadd x y)
  let e := AddCircle.homeomorphCircle (T:=1) one_ne_zero
  let χ : G→ₜ+ AddCircle (1:ℝ) :=
    {toFun:=fun x=>e.symm (z x)
     map_zero':=by
       apply e.injective
       rw [e.apply_symm_apply,hz0]
       simp [e,AddCircle.homeomorphCircle_apply]
     map_add':=by
       intro x y
       apply e.injective
       rw [e.apply_symm_apply,hzadd]
       have H (k : AddCircle (1:ℝ)) : e k=k.toCircle :=
           AddCircle.homeomorphCircle_apply one_ne_zero k
       rw [H,AddCircle.toCircle_add,←H,←H,e.apply_symm_apply,e.apply_symm_apply]
     continuous_toFun:=e.symm.continuous.comp hzc}
  refine ⟨χ,?_⟩
  intro H
  have He : z a=1:=by
    change e.symm (z a)=0 at H
    have hh:=congrArg e H
    rw [e.apply_symm_apply] at hh
    simpa [e,AddCircle.homeomorphCircle_apply] using hh
  have Hb : b a=1:=congrArg Subtype.val He
  apply hm
  rw [hb,Hb,one_smul]

end FourierEigencharacter

end
end FourierBank
