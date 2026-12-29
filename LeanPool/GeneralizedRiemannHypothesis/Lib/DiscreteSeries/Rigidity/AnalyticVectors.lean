/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.ExpSurjective
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Rigidity.CasimirGrowth

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth). -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Matrix InnerProductSpace Fintype Norms.L2Operator Real Int


variable {n} [Fintype n] {M X H} [AddCommGroup M] [Module ℂ M] {ε} {l : @HCParam n ε} {ρ :
  GlModule n M} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H] {ϖ :
  USign ε →* X →L[ℂ] X} {ι B A} (hp : IsUnitaryRep A ϖ B) (hd : IsDerivedAction ϖ ι ρ)

/-- Analytic vectors: let λ have some gap, ρ satisfy `IsUnitaryCasimirGe` (invariant inner product,
Ω ≥ |λ|²−|ρ|² throughout), x be K-highest, c a scalar coefficient map with |c_g(v)| ≤ D‖v‖. If c_1
kills every M_s of `GlModule.filtration` x, then c_g(x) = 0 for all g. -/
lemma HCParam.IsKHighest.coeffMap_eq_zero [InnerProductSpace ℂ H] {ρ ν} {x : H} {D h} [l.HasGap h]
    (hx : l.IsKHighest ρ ν x) (i : IsUnitaryCasimirGe l ρ) {c : USign ε → _ →ₗ[ℂ] ℂ} (hd :
  ρ.IsCoeffMap c) (hb : ∀ g v,
  ‖c g v‖ ≤ D * ‖v‖) (hy : ∀ s, ∀ v ∈ ρ.filtration ε x s, c 1 v = 0) g : c g x = 0 := by
  obtain ⟨⟨R, r⟩, X, Y, rfl⟩ := Finite.exists_le (|ν ·|.toNat), exists_eq_expU_mul_expU g
  have k (Y : unitaryLie _) g (hy : ∀ s, ∀ v ∈ ρ.filtration ε x s, c g v = 0) :=
    let rec f (m s : ℕ) v (hv : v ∈ ρ.filtration ε x s) : ∀ t ∈ unitInterval, ‖c (g * expU (t • Y))
      v‖ ≤ exp (m * -exp (-exp 1 * ((card n + 1) ^ 4 * ‖Y.val‖ + 1) * t)) *
          (exp (R + 1 + s) * (|D| *
      ‖v‖ + 1)) := have ⟨p, q⟩ := hx.norm_apply_le_of_mem_filtration i (toNat_le.1 <| r ·) hv Y
      image_norm_le_of_norm_deriv_right_lt_deriv_boundary (HasDerivAt.continuousOn (by tauto))
      (fun t _ ↦ (hd ..).hasDerivWithinAt) (by
        simp only [zero_smul, expU_zero, mul_one, neg_mul, mul_zero, exp_zero, mul_neg,
          hy s v hv, norm_zero]
        positivity)
      (fun _ ↦ hasDerivAt_deriv_iff.2 (by fun_prop)) fun t ⟨a, b⟩ ↦ (fun u ↦ by
      grw [hb, le_abs_self D, lt_add_one (_ * _)] at u
      simp only [neg_mul, mul_neg, fieldLt, ← exp_add, exp_lt_one_iff, neg_add_lt_iff_lt_add,
        add_zero] at u
      have : s < m := by rify; grw [neg_nonpos.2, exp_zero] at u <;> bound
      grw [IsKHighest.coeffMap_eq_zero.f m _ _ p t ⟨a, b.le⟩, q]
      simp (disch := fun_prop) only [neg_mul, mul_neg, Nat.cast_add, Nat.cast_one, exp_add,
        deriv_fun_mul, _root_.deriv_exp, deriv.fun_neg', deriv_const', zero_mul,
        deriv_const_mul_id', zero_add, neg_neg, mul_zero, add_zero, deriv_fun_add, fieldLt]
      grw [← u, ← sub_nonneg]
      ring_nf
      bound) ∘ Eq.ge
    fun s v hv ↦ (summable_const_iff _).1 (.of_norm_bounded (.mul_right _
    (summable_exp_nat_mul_iff.2 (by
        simp only [neg_mul, mul_one, Left.neg_neg_iff]
        positivity)))
      (IsKHighest.coeffMap_eq_zero.f · s v hv 1 (by simp)))
  simpa using k Y _ (k X 1 hy) 0 _ ρ.self_mem_filtration

include hd in lemma IsDerivedAction.isCoeffMap [NormedSpace ℂ H] (φ : X →L[ℂ] H) :
  ρ.IsCoeffMap fun g ↦ (φ ∘L ϖ g).toLinearMap ∘ₗ ι := by
  intro _ Y v t
  convert! HasDerivAt.map_clm ((sub_self t ▸ hd Y v).comp_sub_const ..) (φ ∘L _)
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_comp,
    ContinuousLinearMap.coe_coe, Function.comp_apply, ContinuousLinearMap.comp_apply,
    rep_apply_apply, mul_assoc]
  rcongr
  simp [← exp_add_of_commute, ← add_smul, commute_iff_eq, smul_comm t]

include hp

/-- For a representation π on X with invariant positive definite hermitian form B as in
`IsUnitaryRep`, there are a complex inner product space H and a linear isomorphism j : X → H
with ⟨jx, jy⟩ = B(x,y). -/
lemma IsUnitaryRep.exists_innerProductSpace : ∃ (H : type_of% X) (_ : NormedAddCommGroup H) (_ :
  InnerProductSpace ℂ H) (j : X ≃ₗ[ℂ] H), (∀ x y, ⟪j x, j y⟫_ℂ = B x y) ∧ ∀ g x, ‖j (ϖ g x)‖ = ‖j
  x‖ := by
  let core : InnerProductSpace.Core ℂ X := {
    inner x y := B x y
    conj_inner_symm x y := hp.conj_symm y x
    re_inner_nonneg x := by by_cases hx : x = 0 <;> simp [hx, hp.pos, le_of_lt]
    add_left := by simp
    smul_left := by simp
    definite x hx := by_contra fun nonzero ↦ by simpa [hx] using hp.pos x nonzero
  }
  refine ⟨X, Core.toNormedAddCommGroup (cd := core), .ofCore _, 1, fun x y ↦ rfl, fun g x ↦ ?_⟩
  exact congrArg Real.sqrt (congrArg Complex.re (hp.invariant g x x))

lemma IsUnitaryRep.form_apply_eq_form_inv_apply g x y : B x (ϖ g y) =
  B (ϖ g⁻¹ x) y := by simp [← hp.invariant g⁻¹ x, rep_apply_apply]

include hd

lemma IsDerivedAction.form_E_eq_sign_mul a b v w : B (ι (ρ.E a b v)) (ι w) =
  (ε a * ε b).val * B (ι v) (ι (ρ.E b a w)) :=
  have k Y := (HasDerivAt.map_clm (hd Y v) (B _)).star.unique (by
    convert HasDerivAt.map_clm (hd (-Y) w) (B (ι v))
    simp only [hp.form_apply_eq_form_inv_apply, RCLike.star_def, hp.conj_symm, inv_inv, smul_neg]
    rcongr
    simp [← Matrix.exp_neg])
  have m z := k ⟨(z * ε b : ℂ) • single a b 1 - (star z * ε a) • single b a 1,
    ext (by simp [signMatrix]; grind)⟩; by rcases m (ε b), m (.I * ε b); simp_all
    [hp.conj_symm, -smul_single, mul_assoc, ← cast_mul]; grind [Complex.I_sq]

end GRH
