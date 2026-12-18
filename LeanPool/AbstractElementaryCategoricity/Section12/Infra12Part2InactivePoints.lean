/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5RelClosed
public import LeanPool.AbstractElementaryCategoricity.Section10.PointMatroid
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12ChSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.LargestActiveLabel

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: the point set of a vertex is the image of the point set of the vertex at its largest active
  lower label (pieces below t lie below that label; relative closedness, Theorem 10.5).
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a
  proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its
  largest active lower label, which is contained in u. Thus the map at u already gives all the
  comparisons in question."; 5196 "All these ranks are at least $\gamma $, so Corollary 10.10 shows
  that the same formula gives \(\|X_t\|\). It also shows that an inactive vertex equals $
  X\_{a\_L(t)}$."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the point-set hypothesis of Corollary 10.10's
  no-growth clause for the inclusion of the vertex at the largest active lower label.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_inactive_points (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    {t a : Finset (Fin n)} (ha : IsLargestActive L t a)
    (hcard : D.lam0 ≤ Model.card (X.vertex a)) :
    ∀ y, InPointSet D (X.vertex t) (PX.copy t) y ↔
      ∃ x, InPointSet D (X.vertex a) (PX.copy a) x ∧ X.le ha.2.1 x = y := by
  intro y
  constructor
  · intro hy
    have hy1 : y ∈ X.inP t := by
      rw [PX.inP_eq]
      exact hy
    rw [X.span_lower] at hy1
    have hind : X.indep t = pointIndep D (X.vertex t) (PX.copy t) :=
      funext fun S => propext (PX.indep_eq t S)
    rw [hind, pointClosureOf_pointIndep D hD _ _ (X.inK t)] at hy1
    have hsub : X.lower t ⊆ X.le ha.2.1 '' {x | InPointSet D (X.vertex a) (PX.copy a) x} := by
      rintro _ ⟨s, hs, hst, z, hz, rfl⟩
      have hsa : s ⊆ a := ha.2.2 s hs hst
      refine ⟨X.le hsa z, inPointSet_map D (X.le hsa) (X.le_strong hsa) (PX.copy_comm hsa)
        (PX.piece_inPoint hD hls0 hs hz), ?_⟩
      exact (congrArg (fun e => e z) (X.le_trans hsa ha.2.1)).symm
    have h' : InPointSet D (X.vertex t) (PX.copy t) y ∧
        InClosure (pointIndep D (X.vertex t) (PX.copy t)) (X.lower t) y := by
      simpa [pointClosure] using hy1
    have hy2 : y ∈ pointClosure D (X.vertex t) (PX.copy t)
        (X.le ha.2.1 '' {x | InPointSet D (X.vertex a) (PX.copy a) x}) := by
      simpa [pointClosure] using And.intro h'.1 (InClosure.mono hsub h'.2)
    have hct : D.lam0 ≤ Model.card (X.vertex t) :=
      hcard.trans (Cardinal.mk_le_of_injective (X.le ha.2.1).injective)
    exact infra_10_5_rel_closed K D hD (X.vertex t) (PX.copy t) (X.inK t) (PX.copy_strong t) hct
      hls0 (X.vertex a) (PX.copy a) (X.le ha.2.1) (X.inK a) (PX.copy_strong a) (X.le_strong _)
      (PX.copy_comm _) hcard hy2
  · rintro ⟨x, hx, rfl⟩
    exact inPointSet_map D (X.le ha.2.1) (X.le_strong _) (PX.copy_comm _) hx


end
end AEC
