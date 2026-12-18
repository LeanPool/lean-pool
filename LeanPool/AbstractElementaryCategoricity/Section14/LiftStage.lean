/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Repiece

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: We construct continuous chains of subsystems and compatible full system isomorphisms f_i.
- excerpt: We construct continuous chains of subsystems $ (U_{i^{−}}: i < δ), (U_{i^{+}}: i < δ), $
  and compatible full system isomorphisms $ f_{i}: U_{i^{−}} ≃ U_{i^{+}}. $ Every proper-face
  restriction of $ f_{i} $ is the given $ h_{t} $ on that subface. Their pieces are increasing
  subsets of the chosen global partitions. Nongrowing vertices are retained in full; all growing
  pieces at stage i have the same cardinality $ ρ_{i} < $ κ, at least γ.

A stage of the construction in the proof of Theorem 14.3 (aec.tex 5256–5258): pointed subsystems
`U⁻ = UX`, `U⁺ = UY` inside `X`, `Y` (arrows into the systems re-pieced by the fixed global
partitions `HX`, `HY` of Lemma 14.2), whose pieces are the selected parts `H_s ∩ P(U_s)` of the
fixed partitions (aec.tex 5322 "Put I_{s,-} = H_{s,-} ∩ P(U_{s,-})"), retaining every vertex of
size `< κ` and every nongrowing piece in full, with all growing pieces of one cardinality
`ρ ∈ [γ, κ)`, every vertex of size `< κ`, and the top map `f` of a full system isomorphism whose
proper-face restrictions are the given `h_t`. On proper faces the full isomorphism is the
restriction of `h_t` (the face ranges correspond, `face`), so only its top component is data.
INTERPRETATION (Dec 15): "the same cardinality ρ_i" is read for the growing pieces (`κ_s = κ`) on
both sides; the vertex bound `< κ` is the "proper stage" size check of aec.tex 5276–5282.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The subsystems `(U⁻, U⁺)` of a stage of the Theorem 14.3 construction, without the top map
(aec.tex 5256–5258; the output of Lemma 14.2 at a stage). -/
structure LiftCube {K : AbstractElementaryClass.{u}} (D : MinimalData K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (h : PrescribedBoundaryIso K X Y)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier) (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    {γ : Cardinal.{u}} (A : CardinalAssignment n L γ) (κ : Cardinal.{u}) where
  /-- The smaller geometric cube chosen in the first system. -/
  UX : GeometricSystem K n L
  /-- The smaller geometric cube chosen in the second system. -/
  UY : GeometricSystem K n L
  /-- The pointed data for the smaller cube on the first side. -/
  PUX : UX.IsPointed D
  /-- The pointed data for the smaller cube on the second side. -/
  PUY : UY.IsPointed D
  /-- The embedding of the first smaller cube into the first system with the chosen pieces. -/
  intoX : GeometricArrow K UX (X.repiece HX)
  /-- The embedding of the second smaller cube into the second system with the chosen pieces. -/
  intoY : GeometricArrow K UY (Y.repiece HY)
  ptX : ∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t
  ptY : ∀ t, (intoY.onVertex t).comp (PUY.copy t) = PY.copy t
  pieceX : ∀ s (hs : s ∈ L),
    intoX.onVertex s '' UX.piece s hs = HX s hs ∩ Set.range (intoX.onVertex s)
  pieceY : ∀ s (hs : s ∈ L),
    intoY.onVertex s '' UY.piece s hs = HY s hs ∩ Set.range (intoY.onVertex s)
  retainX : ∀ t, Model.card (X.vertex t) < κ → Function.Surjective (intoX.onVertex t)
  retainY : ∀ t, Model.card (Y.vertex t) < κ → Function.Surjective (intoY.onVertex t)
  retainPieceX : ∀ s (hs : s ∈ L), A.kappa s < κ → intoX.onVertex s '' UX.piece s hs = HX s hs
  retainPieceY : ∀ s (hs : s ∈ L), A.kappa s < κ → intoY.onVertex s '' UY.piece s hs = HY s hs
  face : ∀ s (ht : s ≠ Finset.univ),
    (h.onFace s ht).toEmbedding '' Set.range (intoX.onVertex s) = Set.range (intoY.onVertex s)
  /-- The common cardinal scale of the smaller cubes. -/
  rho : Cardinal.{u}
  rho_ge : γ ≤ rho
  rho_lt : rho < κ
  growX : ∀ s (hs : s ∈ L), A.kappa s = κ → #(UX.piece s hs) = rho
  growY : ∀ s (hs : s ∈ L), A.kappa s = κ → #(UY.piece s hs) = rho
  smallX : ∀ t, Model.card (UX.vertex t) < κ
  smallY : ∀ t, Model.card (UY.vertex t) < κ

/-- A stage `(U⁻, U⁺, f)` of the Theorem 14.3 construction (aec.tex 5256–5258). -/
structure LiftStage {K : AbstractElementaryClass.{u}} (D : MinimalData K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (h : PrescribedBoundaryIso K X Y)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier) (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    {γ : Cardinal.{u}} (A : CardinalAssignment n L γ) (κ : Cardinal.{u})
    extends LiftCube D PX PY h HX HY A κ where
  /-- The isomorphism between the two top vertex models of the lifted stage. -/
  top : (UX.vertex Finset.univ).carrier ≃[K.τ] (UY.vertex Finset.univ).carrier
  top_pt : ∀ a, top (PUX.copy Finset.univ a) = PUY.copy Finset.univ a
  top_face : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (UX.vertex s).carrier),
    intoY.onVertex Finset.univ (top (UX.le (Finset.subset_univ s) x)) =
      Y.le (Finset.subset_univ s) (h.onFace s hs (intoX.onVertex s x))

namespace LiftStage

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}

/-- Extension of stages: the subsystems increase on both sides and the top map of the later
stage extends the earlier one ("compatible full system isomorphisms", aec.tex 5256). -/
def Le (S T : LiftStage D PX PY h HX HY A κ) : Prop :=
  (∀ t, Set.range (S.intoX.onVertex t) ⊆ Set.range (T.intoX.onVertex t)) ∧
  (∀ t, Set.range (S.intoY.onVertex t) ⊆ Set.range (T.intoY.onVertex t)) ∧
  ∀ x, ∃ x', T.intoX.onVertex Finset.univ x' = S.intoX.onVertex Finset.univ x ∧
    T.intoY.onVertex Finset.univ (T.top x') = S.intoY.onVertex Finset.univ (S.top x)

end LiftStage

namespace LiftCube

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}

/-- The image in `X_s` of the piece of a cube at `s`. -/
def imgX (C : LiftCube D PX PY h HX HY A κ) (s : Finset (Fin n)) (hs : s ∈ L) :
    Set (X.vertex s).carrier :=
  C.intoX.onVertex s '' C.UX.piece s hs

/-- The image in `Y_s` of the piece of a cube at `s`. -/
def imgY (C : LiftCube D PX PY h HX HY A κ) (s : Finset (Fin n)) (hs : s ∈ L) :
    Set (Y.vertex s).carrier :=
  C.intoY.onVertex s '' C.UY.piece s hs

end LiftCube

end
end AEC
