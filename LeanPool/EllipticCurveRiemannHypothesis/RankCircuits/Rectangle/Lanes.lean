/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Boot
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX NumberField

namespace Track

variable {K L J : Type} [Field K]

open scoped Classical in
def coeff (x : K) : 𝓞 K :=
  if h : IsIntegral ℤ x then ⟨x,h⟩ else 0

open scoped Classical in
theorem coe_coeff {x : K} (h : IsIntegral ℤ x) : (coeff x : K) = x := by
  simp [coeff, h]
  rfl

open scoped Classical in
def verts (A : Matrix J L K) := A.map coeff

variable [Fintype L]

open scoped Classical in
/-- The wire map corresponding to integral A. -/
def act (A : Matrix J L K) : (L → 𝓞 K) →+ (J → 𝓞 K) where
  toFun := (verts A).mulVec
  map_zero' := by simp
  map_add' := Matrix.mulVec_add _

open scoped Classical in
theorem coe_act {A : Matrix J L K} (h : Integral A) (x : L → 𝓞 K) :
    (fun j => (act A x j : K)) = A.mulVec (fun i => x i) := by
  funext j
  simp [act, verts, Matrix.mulVec, dotProduct, coe_coeff (h _ _)]

end Track

namespace Kit
variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
def coord (k : Kit K) (L : Type) : (L → 𝓞 K) ≃+ (L × Arch K → ℤ) where
  toFun x i := k.b.equivFun (x i.1) i.2
  invFun y i := k.b.equivFun.symm (fun j => y (i,j))
  left_inv x := funext fun i => k.b.equivFun.symm_apply_apply (x i)
  right_inv y := funext fun i => congrFun (k.b.equivFun.apply_symm_apply (fun j => y (i.1,j))) i.2
  map_add' _ _ := by ext; simp

end Kit

open scoped Classical in
abbrev Params.coords (z : Params) := z.L ×ᵢ z.k.arch

end OAI.NumberTheory.RankCircuits.Square
