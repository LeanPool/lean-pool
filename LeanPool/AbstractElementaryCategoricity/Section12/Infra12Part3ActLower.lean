/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.JointDiagram
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3VertexCard

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:102-104
- step: no upper test: every occurrence lies on a lower face (not containing the last axis k); the
  base isomorphism e on the lower top and the strong inclusions give equality.
- excerpt: aec.tex 4694 "If there is no upper test $ d^{-},$ the base isomorphism and the strong
  arrows already give equality, so this case cannot witness failure."; 4690 "All occurrences from
  the lower layer may be included in f"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): proved from `infra_12_3_vertex_card` (the
  lower top has the size of the top, so diagrams can be compared there): top ↔ lower top (strong
  inclusion), lower tops by the base isomorphism e = h at the lower top, lower top ↔ top of Y.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): case of `infra_12_3_active` on one more axis (shape
  `extendFamily m L Q`, Definition 11.1) in which no occurrence face contains the last axis.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_act_lower (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (_hL : Admissible m L) (_hQ : Q ⊆ L) (_hup : UpwardClosed L Q) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.val).carrier),
          (∀ i, Fin.last m ∉ (occ i).1.val) → h.JointDiagramAt SD occ := by
  obtain ⟨lam, hvc⟩ := infra_12_3_vertex_card K D hD hD0 hls0
  refine ⟨Order.succ lam, fun μ hμ X Y PX PY hX hY h hh α occ hlow σ hσ hσinf hXc hYc => ?_⟩
  have hlt : lam < μ := Order.succ_le_iff.mp hμ
  set cu : Finset (Fin (m + 1)) := castUp m Finset.univ with hcu_def
  have hcu : cu ≠ Finset.univ := castUp_ne_univ _
  have hsub : ∀ i, (occ i).1.val ⊆ cu := fun i j hj => by
    have hne : j ≠ Fin.last m := fun e => hlow i (e ▸ hj)
    exact Finset.mem_map.2 ⟨j.castPred hne, Finset.mem_univ _, Fin.castSucc_castPred j hne⟩
  have hXcu : SD.t σ ≤ Model.card (X.vertex cu) := by
    rw [hvc μ hlt X PX hX cu, ← hvc μ hlt X PX hX Finset.univ]; exact hXc
  have hYcu : SD.t σ ≤ Model.card (Y.vertex cu) := by
    rw [hvc μ hlt Y PY hY cu, ← hvc μ hlt Y PY hY Finset.univ]; exact hYc
  let a : α → (X.vertex cu).carrier := fun i => X.le (hsub i) (occ i).2
  let e := h.onFace cu hcu
  -- the lower list in the top of X versus the lower top
  have h1 := SD.symm hσ (X.inK cu) (X.inK _) hXcu hXc a _
    (SD.of_strong hσ (X.inK cu) (X.inK _) hXcu hXc a
      (fun i => X.le (Finset.subset_univ _) (occ i).2) (X.le (Finset.subset_univ cu)) hσinf
      (X.le_strong _) (fun i => infra_11_5_le_le X _ _ _ _))
  -- the base isomorphism of the lower tops
  have h2 := SD.of_strong hσ (X.inK cu) (Y.inK cu) hXcu hYcu a (fun i => e (a i))
    e.toEmbedding hσinf (h.onFace_strong cu hcu) (fun i => rfl)
  -- the strong inclusion of the lower top of Y
  have h3 := SD.of_strong hσ (Y.inK cu) (Y.inK _) hYcu hYc (fun i => e (a i))
    (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.val (occ i).1.property (occ i).2))
    (Y.le (Finset.subset_univ cu)) hσinf (Y.le_strong _) (fun i => by
      have hc := DFunLike.congr_fun (h.comm _ cu (occ i).1.property hcu (hsub i)) (occ i).2
      change e (X.le (hsub i) (occ i).2) = Y.le (hsub i) (h.onFace _ _ (occ i).2) at hc
      change Y.le (Finset.subset_univ cu) (e (X.le (hsub i) (occ i).2)) = _
      rw [hc]
      exact infra_11_5_le_le Y _ _ _ _)
  exact SD.trans hσ (X.inK _) (X.inK cu) (Y.inK _) hXc hXcu hYc _ a _ h1
    (SD.trans hσ (X.inK cu) (Y.inK cu) (Y.inK _) hXcu hYcu hYc a _ _ h2 h3)

end
end AEC
