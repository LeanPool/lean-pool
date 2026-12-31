/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Germ
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.PsiSmooth
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.SmoothMatrices

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
(known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).

This file: Flensted-Jensen's function is a Casimir eigenfunction with value |λ|²−|ρ|². -/

@[expose] public section

namespace GRH

open Matrix Filter Norms.L2Operator ContinuousMap GlModule U HCParam
variable {n} [Fintype n] {ε h} {l : n → ℤ}

lemma exists_equiv_fin_lt_iff (hl : l.Injective) : ∃ e : Fin (Fintype.card n) ≃ n, ∀ a b,
  l (e a) < l (e b)
  ↔ a < b := ⟨_,
      fun _ _ ↦ lt_iff_lt_of_le_iff_le (@monoEquivOfFin n _ (.lift' l hl) _ rfl).map_rel_iff'⟩

private lemma casimirEvaluation {l : @HCParam n ε} [hg : l.HasGap h]
    (f : SmoothU ε C(maxCompactU ε, ℂ)) (g : USign ε) (k : maxCompactU ε)
    (weight : ∀ a b : n, l a ≤ l b → ∀ᶠ y in nhds g,
      ((rightDeriv ε C(maxCompactU ε, ℂ) ((k : GL n ℂ).val *
        Matrix.single a b 1 * ((k⁻¹ : maxCompactU ε) : GL n ℂ).val) f).val y) k =
        (if a = b then (paramAddRho l a : ℂ) else 0) * f.val y k) :
    (((rightDeriv ε C(maxCompactU ε, ℂ)).casimirK 1 f).val g) k =
      ((-l).compactForm.casimirKValue (paramAddRho l) : ℂ) * f.val g k := by
  let evaluation : SmoothU ε C(maxCompactU ε, ℂ) →ₗ[ℂ] Germ (nhds g) ℂ :=
    ⟨⟨fun u ↦ Germ.ofFun (evalCLM ℂ k ∘ u.val), by simp⟩, by tauto⟩
  obtain ⟨σ, action⟩ := (rightDeriv ε C(maxCompactU ε, ℂ)).onRange evaluation fun _ _ h ↦
    (rightDeriv_comp_clm (f' := 0) _ (Quotient.exact h.symm)).germ_eq.symm.trans (by simp)
  have highest : (-l).compactForm.IsKHighest (σ.adTwist k) (paramAddRho l)
      (evaluation.rangeRestrict f) := by
    refine .of_E_eq_smul fun a b _ order ↦ (action _ f).trans (Subtype.ext (Quot.sound ?_))
    exact (weight a b (neg_le_neg_iff.1 order)).mono fun _ hx ↦ by simpa using hx
  have := hg.neg.signs_one
  have identity : evaluation.rangeRestrict ((rightDeriv ε C(maxCompactU ε, ℂ)).casimirK 1 f) =
      ((-l).compactForm.casimirKValue (paramAddRho l) : ℂ) • evaluation.rangeRestrict f := by
    rw [← highest.casimirK_eq_smul, casimirK_one_adTwist]
    simp [casimir, action]
  exact congrArg (fun u : evaluation.range ↦ u.val.value) identity

private lemma fderiv_frozen_weight {l : HCParam (n := n) ε}
    (hl : l.HasGap h) {a : Matrix n n ℂ} {F : Matrix n n ℂ → C(maxCompactU ε, ℂ)} {y : USign ε}
    (k : maxCompactU ε)
    (hF : ∀ᶠ x : Matrix n n ℂ in nhds (y : Matrix n n ℂ), F x k =
      weightMinors l.lowestKType (a * k) * starRingEnd ℂ (weightMinors l.lowestKType k) /
        weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * (a⁻¹ * x) * k))
    (hF_diff : DifferentiableAt ℂ F y) (h_acc : (a⁻¹ * y).IsAccretive) {i j : n} (hij : l i ≤ l j) :
    fderiv ℂ F y ((y : Matrix n n ℂ) * ((k : Matrix n n ℂ) * single i j 1 * (k : GL n ℂ)⁻¹.val)) k =
      (if i = j then (paramAddRho l i : ℂ) else 0) * F y k := by
  -- Under `y ↦ c t = y * (k * t * k⁻¹)` with `t` triangular for `l` the integrand is multiplied by
  -- `diagChar (paramAddRho l) t`, because the argument of `weightMinors (-paramAddRho l)` is
  -- multiplied by `t` on the right.
  let c : Matrix n n ℂ → Matrix n n ℂ := fun t ↦ y * (k * t * (k : GL n ℂ)⁻¹.val)
  have h_equivariant : ∀ᶠ x : Matrix n n ℂ in nhds (y : Matrix n n ℂ), ∀ t ∈ blockDiagAlg 1,
      IsBorelMatrix (- -l) t → x = c t → F x k = diagChar (paramAddRho l) t * F y k := by
    filter_upwards [hF] with x hx t t_mem t_tri x_eq
    have h_arg :
        (k : Matrix n n ℂ)ᴴ * (a⁻¹ * c t) * k = (k : Matrix n n ℂ)ᴴ * (a⁻¹ * y) * k * t := by
      simp [c, mul_assoc, GeneralLinearGroup.det_ne_zero]
    rw [hx, hF.self_of_nhds, x_eq, h_arg,
      hl.isKDominant_neg_paramAddRho.weightMinors_mul_borel hl.injective
        (h_acc.conjTranspose_mul_mul (GeneralLinearGroup.det_ne_zero _)).det_ne_zero t_mem
        (by rwa [neg_neg] at t_tri)]
    simp [diagChar, field]
  -- Differentiate along `t = 1 + s • single i j 1`, which is triangular as `l i ≤ l j`.
  have h_direction (s : ℂ) : ↑y + s • c (single i j 1) = c (1 + s • single i j 1) := by
    simp [c, mul_add, add_mul, -smul_single]
  exact fderiv_eq_of_borel_equivariant 1 (f := evalCLM ℂ k ∘ F) (o := -l)
    ((evalCLM ℂ k).hasFDerivAt.comp _ hF_diff.hasFDerivAt) (neg_le_neg hij) rfl c h_equivariant
    h_direction

/-- For a parameter λ of gap h, the Casimir operator Ω = Σ E_ab E_ba, acting by right
derivatives, satisfies Ωψ_λ = (|λ|² − |ρ|²) ψ_λ.

Known result: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series. -/
lemma casimir_dsCoeffSmooth {l : @HCParam n ε} [hg : l.HasGap h] :
  (rightDeriv ε ℂ).casimirK 1 l.dsCoeffSmooth = (l.casimirValue : ℂ) • l.dsCoeffSmooth := by
  ext g; have ⟨_, hF, e⟩ := isAnalyticFamily_flenstedJensen g l analyticAt_const rfl
  obtain ⟨⟨_, d, e'⟩, _⟩ :=
    exists_contDiff_eventuallyEq hF.restrictScalars.contDiffAt, hg.neg.signs_one
  let f : SmoothU ε _ := ⟨_, ⟨_, d⟩, rfl⟩
  have ⟨L, ψ⟩ : ∃ L : StrongDual ℂ _, l.dsCoeffSmooth.val =ᶠ[_] L ∘ f.val :=
    ⟨l.lowestKType.kTypeNormSq⁻¹ • strongIntegral (haarK ε)
    (evalCLM ℂ), .mono (continuous_mat.tendsto _ (e.and (e'.and (tendsto_id.const_mul _
    (isAccretive_blockDiagPart_inv_mul g).2.setOf_mem_nhds)))) (by simp +contextual [f,
    strongIntegral_eval, dsCoeff_eq_flenstedJensen hg (blockDiagPart_mem g), flenstedJensen,
    field])⟩
  suffices ((rightDeriv ε C(_, ℂ)).casimirK 1 f).val g =
      ((-l).compactForm.casimirKValue (paramAddRho
    l) : ℂ) • f.val g by convert congr(L $this) <;> simp [casimir,
    (rightDeriv_comp_clm _ (rightDeriv_comp_clm _ ψ)).eq_of_nhds, ↓ψ.eq_of_nhds, casimirKValue,
    casimirValue, twoRho_neg, ← sub_eq_of_eq_add (two_mul_paramAddRho hg _)]; grind [twoRho]
  ext k
  refine casimirEvaluation (l := l) (h := h) f g k ?_
  intro a b order
  filter_upwards [continuous_mat.tendsto g
    ((e.and e').eventually_nhds.and (hF.congr e'.symm).eventually_analyticAt),
    ((continuous_mat.tendsto g).const_mul (blockDiagPart ε g)⁻¹)
      (isAccretive_blockDiagPart_inv_mul g).2.setOf_mem_nhds] with y hy accretive
  obtain ⟨hy, analytic⟩ := hy
  have hasDerivative := analytic.differentiableAt.hasFDerivAt
  let basisMatrix := (k : GL n ℂ).val * Matrix.single a b 1 *
    ((k⁻¹ : maxCompactU ε) : GL n ℂ).val
  have derivative := congr($(rightDeriv_eq_fderiv (f := f) hasDerivative
    (fun _ ↦ rfl) basisMatrix) k)
  refine derivative.trans (fderiv_frozen_weight hg k ?_ analytic.differentiableAt accretive order)
  exact hy.mono fun x facts ↦ by rw [facts.2, facts.1]

end GRH
