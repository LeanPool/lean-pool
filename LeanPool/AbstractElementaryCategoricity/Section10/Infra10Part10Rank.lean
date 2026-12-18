/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Card
public import LeanPool.AbstractElementaryCategoricity.Section10.ProductAxioms
public import LeanPool.AbstractElementaryCategoricity.Section10.GeomClosure

/-!
- result: Corollary 10.10 (No-growth and rank on the entire tail), rank clause
- source: source/openai-tex/build/sections/10-geometry.tex:598-605
- step: If H is a basis of P (M), the closure bound gives κ = |P (M)| = |cl_M (H)| ≤ |H| + λ₀.
  Since κ > λ ≥ λ₀, it follows that |H| = κ.
- excerpt: Moreover, for every pointed model M with ‖M‖ > λ, |P (M)| = rk(P (M)) = ‖M‖. ... Hence
  |P (M)| = κ. If H is a basis of P (M), the closure bound gives κ = |P (M)| = |cl_M(H)| ≤ |H| +
  λ₀. Since κ > λ ≥ λ₀, it follows that |H| = κ.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Corollary 10.10**, rank clause: above the threshold, every basis of `P(M)` (an independent
set whose closure is `P(M)`) has size `‖M‖`, given `|P(M)| = ‖M‖` there. -/
theorem infra_10_10_rank (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam)
    (hP : ∀ M : PointedModel K D, lam < Model.card M.M →
      #{x | InPointSet D M.M M.copy x} = Model.card M.M) :
    ∀ M : PointedModel K D, K.Mem M.M → lam < Model.card M.M → ∀ Q : Set M.M.carrier,
      (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
      {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
      #Q = Model.card M.M := by
  classical
  intro M hM hc Q hQ hspan
  have hcardM : D.lam0 ≤ Model.card M.M := (hlam.trans hc).le
  obtain ⟨-, hbound⟩ := infra_10_5_card K D hD M.M M.copy hM M.copy_strong hcardM hls0
  -- a basis consists of points
  have hQP : Q ⊆ {x | InPointSet D M.M M.copy x} := by
    intro q hq
    obtain ⟨ys, hys, hmem⟩ := hQ {q} (Set.finite_singleton q) (Set.singleton_subset_iff.mpr hq)
    exact hys.inP q ((hmem q).mp (Set.mem_singleton q))
  -- `P(M) = cl_M(H)`
  have hsub : {x | InPointSet D M.M M.copy x} ⊆ pointClosure D M.M M.copy Q := by
    intro x hx
    have hx' : x ∈ PointClosureOf (pointIndep D M.M M.copy) Q := hspan ▸ hx
    exact ⟨hx, hx'.2⟩
  -- κ = |P(M)| = |cl_M(H)| ≤ |H| + λ₀
  have hle1 : Model.card M.M ≤ #Q + D.lam0 := by
    rw [← hP M hc]
    exact (Cardinal.mk_le_mk_of_subset hsub).trans (hbound Q hQP)
  have hle2 : #Q ≤ Model.card M.M := by
    rw [← hP M hc]
    exact Cardinal.mk_le_mk_of_subset hQP
  refine le_antisymm hle2 (not_lt.mp fun hlt => ?_)
  -- since κ > λ ≥ λ₀, |H| = κ
  have hinf : ℵ₀ ≤ Model.card M.M :=
    ((isLSBound_ls K).1.trans hls0).trans hcardM
  exact absurd hle1 (not_le.mpr (Cardinal.add_lt_of_lt hinf hlt (hlam.trans hc)))

end
end AEC
