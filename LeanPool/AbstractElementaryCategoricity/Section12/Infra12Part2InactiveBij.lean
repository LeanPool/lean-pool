/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2InactivePoints
public import LeanPool.AbstractElementaryCategoricity.Section10.Results

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: above Corollary 10.10's threshold, the inclusion of the vertex at the largest active lower
  label is a bijection (Corollary 10.10, no growth).
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a
  proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its
  largest active lower label, which is contained in u. Thus the map at u already gives all the
  comparisons in question."; 5196 "All these ranks are at least $\gamma $, so Corollary 10.10 shows
  that the same formula gives \(\|X_t\|\). It also shows that an inactive vertex equals $
  X\_{a\_L(t)}$."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): Corollary 10.10's identification of a vertex with
  the vertex at its largest active lower label (aec.tex 5196).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_inactive_bij (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (_PX : X.IsPointed D)
        {t a : Finset (Fin n)} (ha : IsLargestActive L t a),
        lam ≤ Model.card (X.vertex a) → Function.Bijective (X.le ha.2.1) := by
  obtain ⟨lam, hlam, hbij, -, -⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨lam, hlam, ?_⟩
  intro n L X PX t a ha hca
  exact hbij ⟨X.vertex a, PX.copy a, PX.copy_strong a, PX.copy_delta a⟩
    ⟨X.vertex t, PX.copy t, PX.copy_strong t, PX.copy_delta t⟩ (X.le ha.2.1) (X.le_strong _)
    (PX.copy_comm _) hca (infra_12_2_inactive_points K D hD hls0 PX ha (hlam.le.trans hca))


end
end AEC
