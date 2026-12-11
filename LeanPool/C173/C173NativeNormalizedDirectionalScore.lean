/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeAffinePartition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! # Genuine normalized full-path directional score on the physical segment -/
@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace C173.Call47
open Call46 Pathwise

variable {ι : Type*} [Fintype ι]

/-- Real representative of the exact audited full-state B5 density,
with the actual two Gibbs partition functions. -/
def mixedFullStatePathDensityReal {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) (p : StatePath ι H) : ℝ :=
  (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp (mixedFullAction K₀ K T u H (extendPath hH p))

/-- The real unrestricted path density is measurable at fixed physical coefficients. -/
theorem measurable_mixedFullStatePathDensityReal {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) :
    Measurable (mixedFullStatePathDensityReal hH K₀ K T u) :=
  ((Real.continuous_exp.comp (continuous_mixedFullAction hH K₀ K T u)).const_mul
    (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T)).measurable

/-- No change of the B5 density when using its real representative. -/
theorem ofReal_mixedFullStatePathDensityReal {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) (p : StatePath ι H) :
    ENNReal.ofReal (mixedFullStatePathDensityReal hH K₀ K T u p) =
      mixedFullStatePathDensity hH K₀ K T u p := rfl

/-- The actual normalized full-state density has the affine first
derivative (R,[dot{\mathcal A}-dot Z/Z]) at each physical parameter.
The (2a) factor differentiates the exact squared affine displacement;
the partition derivative is obtained from its physical Gibbs integral. -/
theorem native_mixed_real_density_affine_hasDerivWithinAt {H : ℝ} (hH : 0 ≤ H)
    (p : StatePath ι H) (K₀ K D : ι → ι → ℝ) {T u du m : ℝ}
    (hT : 0 < T) (hm : 0 < m) {s : Set ℝ} (hs : Convex ℝ s) {a : ℝ} (ha : a ∈ s)
    (hCo : ∀ t ∈ s, ∀ x, m * radiusSq x ≤
      quarticPotential (fun _ ↦ u + t * du) 0 (affineStiffness K D t) x) :
    let Z := gibbsNormalizer (fun _ ↦ u + a * du) 0 (affineStiffness K D a) T
    let Zd := ∫ z, (-quarticPotential (fun _ ↦ du) 0 D z/T) *
       gibbsWeight (fun _ ↦ u + a * du) 0 (affineStiffness K D a) T z
    let x := extendPath hH p
    HasDerivWithinAt
      (fun t ↦ mixedFullStatePathDensityReal hH K₀ (affineStiffness K D t) T (u + t * du) p)
      (mixedFullStatePathDensityReal hH K₀ (affineStiffness K D a) T (u + a * du) p *
        (mixedActionLinearScore K₀ K D T u du H x + 2*a*mixedActionQuadraticScore D T du H x
          - Zd/Z)) s a := by
  let x := extendPath hH p
  let Z₀ := gibbsNormalizer 0 0 K₀ T
  let Z (t : ℝ) := gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T
  let Zd := ∫ z, (-quarticPotential (fun _ ↦ du) 0 D z/T) *
    gibbsWeight (fun _ ↦ u + a * du) 0 (affineStiffness K D a) T z
  let A (t : ℝ) := mixedFullAction K₀ (affineStiffness K D t) T (u + t * du) H x
  let L := mixedActionLinearScore K₀ K D T u du H x
  let Q := mixedActionQuadraticScore D T du H x
  have hZ : 0 < Z a ∧ HasDerivWithinAt Z Zd s a :=
    native_affine_partition_pos_and_derivative K D hT hm hs ha hCo
  have hRatio : HasDerivWithinAt (fun t ↦ Z₀/Z t) (-(Z₀*Zd)/(Z a)^2) s a := by
    simpa only [zero_mul, zero_sub] using
      (hasDerivWithinAt_const a s Z₀).fun_div hZ.2 hZ.1.ne'
  have hL : HasDerivWithinAt (fun t ↦ mixedFullAction K₀ K T u H x + t*L) L s a := by
    simpa only [id_eq, one_mul] using
      ((hasDerivWithinAt_id a s).mul_const L).const_add (mixedFullAction K₀ K T u H x)
  have hQ : HasDerivWithinAt (fun t ↦ t^2*Q) (2*a*Q) s a := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      ((hasDerivWithinAt_id a s).pow 2).mul_const Q
  have hAction : HasDerivWithinAt A (L+2*a*Q) s a :=
    (hL.add hQ).congr (fun t _ ↦ mixedFullAction_affine_exact hH p K₀ K D hT u du t)
      (mixedFullAction_affine_exact hH p K₀ K D hT u du a)
  have h := hRatio.fun_mul hAction.exp
  apply h.congr_deriv
  change (-(Z₀*Zd)/(Z a)^2)*Real.exp (A a) + (Z₀/Z a)*(Real.exp (A a)*(L+2*a*Q)) =
    (Z₀/Z a)*Real.exp (A a)*(L+2*a*Q - Zd/(Z a))
  field_simp [hZ.1.ne']
  ring

end C173.Call47
