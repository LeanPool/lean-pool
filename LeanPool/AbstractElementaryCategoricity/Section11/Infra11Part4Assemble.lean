/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4ReplaceOne

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), first assertion
- excerpt: aec.tex 4356 "For each active s, choose any basis B_s of P(X_s) over D_s(X). Then the
  B_s form a witnessing partition for X."; 4360 "Applying this replacement at the finitely many
  active labels gives the first assertion and Equation (12) for the new partition."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_4_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} :
    Lemma114Replace D n L := by
  classical
  intro X PX hX B hB
  let RS : Finset (Finset (Fin n)) → ∀ s, s ∈ L → Set (X.vertex s).carrier :=
    fun S s hs => if s ∈ S then B s hs else X.piece s hs
  have key : ∀ S, X.IsWitnessingPartition (RS S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : RS ∅ = X.piece := by funext s hs; simp [RS]
      rw [this]; exact PX.piece_witnessing
    | insert a S haS ih =>
      by_cases ha : a ∈ L
      · have : RS (insert a S) = X.replacePiece (RS S) a (B a ha) := by
          funext s hs
          by_cases h : s = a
          · subst h; simp [RS, GeometricSystem.replacePiece]
          · simp [RS, GeometricSystem.replacePiece, h]
        rw [this]
        exact infra_11_4_replace_one K D hD hls0 X PX hX _ ih a ha _ (hB a ha)
      · have : RS (insert a S) = RS S := by
          funext s hs
          have h : s ≠ a := fun h => ha (h ▸ hs)
          simp [RS, h]
        rw [this]; exact ih
  have : RS Finset.univ = B := by funext s hs; simp [RS]
  rw [← this]; exact key _

end
end AEC
