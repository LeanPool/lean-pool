/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2Remaining
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3Remaining
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part4Remaining
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part5Remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_2_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
      (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
      (∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s) ∧
      (∀ t, X.inP t = PointClosureOf (X.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      PX.IsBasisPartition HX ∧ PY.IsBasisPartition HY ∧
      (∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs) ∧
      ∃ (UX UY : GeometricSystem K n L) (PUX : UX.IsPointed D) (PUY : UY.IsPointed D)
        (intoX : GeometricArrow K UX (X.repiece HX)) (intoY : GeometricArrow K UY (Y.repiece HY)),
        (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, (intoY.onVertex t).comp (PUY.copy t) = PY.copy t) ∧
        (∀ t, Function.Injective (intoX.onVertex t)) ∧
        (∀ t, Function.Injective (intoY.onVertex t)) ∧
        (∀ t x, x ∈ reqX t → ∃ y, intoX.onVertex t y = x) ∧
        (∀ t y, y ∈ reqY t → ∃ z, intoY.onVertex t z = y) ∧
        (∀ t, Model.card (X.vertex t) < κ → Function.Surjective (intoX.onVertex t)) ∧
        (∀ t, Model.card (Y.vertex t) < κ → Function.Surjective (intoY.onVertex t)) ∧
        (∀ s (hs : s ∈ L),
          intoX.onVertex s '' UX.piece s hs ⊆ HX s hs ∧
          intoY.onVertex s '' UY.piece s hs ⊆ HY s hs ∧
          (A.kappa s < κ →
            intoX.onVertex s '' UX.piece s hs = HX s hs ∧
            intoY.onVertex s '' UY.piece s hs = HY s hs) ∧
          (A.kappa s = κ → #(UX.piece s hs) = χ ∧ #(UY.piece s hs) = χ)) ∧
        (∀ s (ht : s ≠ Finset.univ),
          (h.onFace s ht).toEmbedding '' Set.range (intoX.onVertex s) =
            Set.range (intoY.onVertex s)) ∧
        ∀ (OldX OldY : GeometricSystem K n L) (POX : OldX.IsPointed D) (POY : OldY.IsPointed D)
          (oldX : GeometricArrow K OldX (X.repiece HX)) (oldY : GeometricArrow K OldY (Y.repiece
            HY)),
          (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, (oldY.onVertex t).comp (POY.copy t) = PY.copy t) →
          (∀ t, Model.card (OldX.vertex t) ≤ χ) →
          (∀ t, Model.card (OldY.vertex t) ≤ χ) →
          (∀ s (hs : s ∈ L), oldX.onVertex s '' OldX.piece s hs ⊆ HX s hs) →
          (∀ s (hs : s ∈ L), oldY.onVertex s '' OldY.piece s hs ⊆ HY s hs) →
          (∀ t x, x ∈ Set.range (oldX.onVertex t) → x ∈ reqX t) →
          (∀ t y, y ∈ Set.range (oldY.onVertex t) → y ∈ reqY t) →
          ∃ (keepX : GeometricArrow K OldX UX) (keepY : GeometricArrow K OldY UY),
            keepX.IsPointed POX PUX ∧ keepY.IsPointed POY PUY ∧
            (∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t) ∧
            (∀ t, (intoY.onVertex t).comp (keepY.onVertex t) = oldY.onVertex t) ∧
            ∀ s (hs : s ∈ L), A.kappa s = κ →
              ∃ freshX : Set (X.vertex s).carrier, ∃ freshY : Set (Y.vertex s).carrier,
                #freshX = χ ∧ #freshY = χ ∧
                freshX ⊆ intoX.onVertex s '' UX.piece s hs ∧
                freshY ⊆ intoY.onVertex s '' UY.piece s hs ∧
                (∀ a ∈ freshX, ∀ b, oldX.onVertex s b ≠ a) ∧
                (∀ a ∈ freshY, ∀ b, oldY.onVertex s b ≠ a) := by
  exact infra_14_2_remaining K D hD γ χ κ A X Y PX PY h hpt hassign htop hγ hls0 hγ0 hγΔ hγbasis
    hχ hχκ hmax hreach hsmall reqX reqY hreqX hreqY
/-- **Lemma 14.2** (Choosing subcubes with prescribed supports). Suppose two systems `X⁻` and
`X⁺` have the same cardinal assignment, and prescribed isomorphisms `hₜ` on their proper
faces. Suppose their top is active and put `κ = max κₛ` and `Q = {s ∈ L : κₛ = κ}`. One can
choose witnessing global basis partitions `(Hₛ⁻)` and `(Hₛ⁺)` such that `hₛ[Hₛ⁻] = Hₛ⁺` for
`s ∈ L` proper. Fix such partitions. Let `χ` be a cardinal with `γ ≤ χ < κ` which bounds all
`κₛ < κ`. Given at most `χ` requested elements in the finitely many vertices on both sides,
there are subsystems `U±` inside `X±` whose requested elements lie in the indicated vertices,
whose vertices of size `< κ` are retained in full, whose pieces equal `Hₛ` off `Q` and have
size `χ` on `Q`, and which satisfy `hₜ[Uₜ⁻] = Uₜ⁺` on every proper face. Old subsystems of
size at most `χ` whose pieces lie in these partitions can be included among the requests, and
then each `s ∈ Q` gains exactly `χ` fresh basis coordinates. The inclusions are system arrows.

**Statement (restated, grokbot_01, open):** all systems, the boundary isomorphism and all arrows
are pointed for the minimal type `D` (standing hypotheses added), and the chosen partitions
`HX`, `HY` are witnessing (they span `P` at every vertex). Without pointedness the subsystems
could be re-pieced copies of `X`, `Y` (a degenerate route via `GeometricSystem.repiece`).
`hγ : ℵ₀ ≤ γ` is Section 14's standing choice of `γ` (aec.tex: "Fix a common uniform level γ
from Theorem 13.5 ... In particular γ > λ₀"), as in `theorem_14_3`. `hγ0 : λ₀ < γ` is the
same standing choice ("In particular γ > λ₀"); the subcube construction needs it: "Their sizes
are at most χ: the LS bound, point, retained smaller vertices, and requested data all fit within
that cardinal" (the point `M₀` has size `λ₀`). `hγbasis` (interpretation, not a repair) is the
same standing choice of `γ` (aec.tex 5266: "Choose it strictly above the no-growth threshold λ of
Corollary 10.10 ... In every pointed model of cardinality at least γ, model cardinality equals the
cardinality of a basis of its point geometry"), in the form of Corollary 10.10's rank clause; the
subcube construction uses it through (16) to bound the retained smaller vertices by `χ`.
INTERPRETATION (Dec 15), the fixed-diagram threshold: `hγΔ : D.diagramBound ≤ γ`. aec.tex 5188
"Fix a common uniform level γ ... Choose it strictly above the no-growth threshold λ of Corollary
10.10, and above all fixed point and single-model thresholds." The pointed models carry the fixed
diagram ∆ (aec.tex 4017), compared as stable diagrams above `t(|M₀| + ℵ₀)`; `hγΔ` is the paper's
"above all fixed point ... thresholds", alongside the existing `hγ0` (γ > λ₀) and `hγbasis`
(Corollary 10.10). The subcubes of the proof have roots of size at least γ, so they carry ∆.
Audit (Dec 15): `hγΔ` cannot be removed by raising γ inside the proof. The cardinal χ is given
with `γ ≤ χ < κ`, and the subcubes `U±` must be pointed with spanning pieces of size at most χ
(Definition 11.1). A pointed model carries ∆ and so has size at least `D.diagramBound`
(`MinimalData.HasDiagram.card`), while Corollary 10.10 (`hγbasis`) makes the size of `U_a` the
size of a spanning basis, at most χ. If `γ ≤ χ < D.diagramBound ≤ κ` the conclusion is
unsatisfiable, so the statement is only true for the section's γ, which the paper fixes above
every fixed point threshold before stating the lemma (aec.tex 5188, quoted above). Like `hγ0` and
`hγbasis`, `hγΔ` is that standing choice of γ, not an extra assumption; Theorem 14.3 makes the
choice itself (`infra_14_3_remaining`).
-/
theorem lemma_14_2 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
      (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
      (∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s) ∧
      (∀ t, X.inP t = PointClosureOf (X.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      PX.IsBasisPartition HX ∧ PY.IsBasisPartition HY ∧
      (∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs) ∧
      ∃ (UX UY : GeometricSystem K n L) (PUX : UX.IsPointed D) (PUY : UY.IsPointed D)
        (intoX : GeometricArrow K UX (X.repiece HX)) (intoY : GeometricArrow K UY (Y.repiece HY)),
        (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, (intoY.onVertex t).comp (PUY.copy t) = PY.copy t) ∧
        (∀ t, Function.Injective (intoX.onVertex t)) ∧
        (∀ t, Function.Injective (intoY.onVertex t)) ∧
        (∀ t x, x ∈ reqX t → ∃ y, intoX.onVertex t y = x) ∧
        (∀ t y, y ∈ reqY t → ∃ z, intoY.onVertex t z = y) ∧
        (∀ t, Model.card (X.vertex t) < κ → Function.Surjective (intoX.onVertex t)) ∧
        (∀ t, Model.card (Y.vertex t) < κ → Function.Surjective (intoY.onVertex t)) ∧
        (∀ s (hs : s ∈ L),
          intoX.onVertex s '' UX.piece s hs ⊆ HX s hs ∧
          intoY.onVertex s '' UY.piece s hs ⊆ HY s hs ∧
          (A.kappa s < κ →
            intoX.onVertex s '' UX.piece s hs = HX s hs ∧
            intoY.onVertex s '' UY.piece s hs = HY s hs) ∧
          (A.kappa s = κ → #(UX.piece s hs) = χ ∧ #(UY.piece s hs) = χ)) ∧
        (∀ s (ht : s ≠ Finset.univ),
          (h.onFace s ht).toEmbedding '' Set.range (intoX.onVertex s) =
            Set.range (intoY.onVertex s)) ∧
        ∀ (OldX OldY : GeometricSystem K n L) (POX : OldX.IsPointed D) (POY : OldY.IsPointed D)
          (oldX : GeometricArrow K OldX (X.repiece HX)) (oldY : GeometricArrow K OldY (Y.repiece
            HY)),
          (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, (oldY.onVertex t).comp (POY.copy t) = PY.copy t) →
          (∀ t, Model.card (OldX.vertex t) ≤ χ) →
          (∀ t, Model.card (OldY.vertex t) ≤ χ) →
          (∀ s (hs : s ∈ L), oldX.onVertex s '' OldX.piece s hs ⊆ HX s hs) →
          (∀ s (hs : s ∈ L), oldY.onVertex s '' OldY.piece s hs ⊆ HY s hs) →
          (∀ t x, x ∈ Set.range (oldX.onVertex t) → x ∈ reqX t) →
          (∀ t y, y ∈ Set.range (oldY.onVertex t) → y ∈ reqY t) →
          ∃ (keepX : GeometricArrow K OldX UX) (keepY : GeometricArrow K OldY UY),
            keepX.IsPointed POX PUX ∧ keepY.IsPointed POY PUY ∧
            (∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t) ∧
            (∀ t, (intoY.onVertex t).comp (keepY.onVertex t) = oldY.onVertex t) ∧
            ∀ s (hs : s ∈ L), A.kappa s = κ →
              ∃ freshX : Set (X.vertex s).carrier, ∃ freshY : Set (Y.vertex s).carrier,
                #freshX = χ ∧ #freshY = χ ∧
                freshX ⊆ intoX.onVertex s '' UX.piece s hs ∧
                freshY ⊆ intoY.onVertex s '' UY.piece s hs ∧
                (∀ a ∈ freshX, ∀ b, oldX.onVertex s b ≠ a) ∧
                (∀ a ∈ freshY, ∀ b, oldY.onVertex s b ≠ a) :=
  infra_14_2_assemble K D hD γ χ κ A X Y PX PY h hpt hassign htop hγ hls0 hγ0 hγΔ hγbasis hχ hχκ
    hmax hreach hsmall reqX reqY hreqX hreqY
theorem infra_14_3_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))}, Admissible n L →
      ∀ (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        (∀ s (hs : s ∈ L), X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s) →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
            K.Strong e.toEmbedding ∧
            (∀ a, e (PX.copy Finset.univ a) = PY.copy Finset.univ a) ∧
            ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
              e (X.le (Finset.subset_univ s) x) =
                Y.le (Finset.subset_univ s) (h.onFace s hs x) := by
  exact infra_14_3_remaining K D hD hD0 hls0
/-- **Theorem 14.3** (Exact lifting at every larger cardinal). For every finite allowed shape
and every monotone assignment `(κ_s : s ∈ L)` of cardinals at least `γ`, any prescribed boundary
isomorphism between two systems with that assignment extends to an isomorphism of their tops.

**Statement (restated, honest form, open):** `γ` is the threshold produced by the construction
(existential), the systems are pointed for `D` and *have* the assignment
(`pieceRank s = A.kappa s`), the boundary isomorphism is pointed, and the top isomorphism is
pointed and extends `h` on every proper face. The former statement did not link `A` to `X`, `Y`
and was false for arbitrary systems (`AEC.Audit.theorem_14_3_arbitrary_false`). -/
theorem theorem_14_3 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))}, Admissible n L →
      ∀ (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        (∀ s (hs : s ∈ L), X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s) →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
            K.Strong e.toEmbedding ∧
            (∀ a, e (PX.copy Finset.univ a) = PY.copy Finset.univ a) ∧
            ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
              e (X.le (Finset.subset_univ s) x) =
                Y.le (Finset.subset_univ s) (h.onFace s hs x) :=
  infra_14_3_assemble K D hD hD0 hls0
theorem infra_14_4_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, ∀ κ, γ ≤ κ →
      ∀ M N : PointedModel K D, D.HasDiagram M.M M.copy → D.HasDiagram N.M N.copy →
        Model.card M.M = κ → Model.card N.M = κ →
        ∃ e : M.M.carrier ≃[K.τ] N.M.carrier,
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp M.copy = N.copy := by
  exact infra_14_4_remaining K D hD hD0 hls0
/-- **Corollary 14.4** (Pointed categoricity on a tail). Above a threshold `γ`, any two models
of a given cardinality that carry the fixed point pattern are pointedly isomorphic.

**Statement change:** now assumes the paper's standing hypothesis `CategoricalUnbounded K`.
The unconditional form is false (`AEC.Audit.Pred.corollary_14_4_unconditional_false`: sets with
a unary predicate, which are categorical in no infinite cardinal). grokbot_01: the product clauses
`D.ProductAxioms` of Definition 10.3 are now explicit. `LS(K) ≤ λ₀`: λ₀ is "a sufficiently
closed single-model level" (Proposition 10.2); the proof's basis of the point geometry and
Corollary 10.10 ("Its size is the model cardinality by Corollary 10.10") need Theorem 10.5's
setting.
INTERPRETATION (Dec 15): "any two models of cardinality κ carrying the fixed point pattern"
(aec.tex 5292). The fixed point pattern is a distinguished strong copy of M₀ whose enumeration has
the fixed diagram ∆ (aec.tex 4017, 5304), so both pointed models now carry
`D.HasDiagram M.M M.copy`. Without ∆ two strong copies of M₀ with different stable diagrams cannot
be matched by an isomorphism, and the former statement used the vacuous legacy `MinimalData.Delta`.
-/
theorem corollary_14_4 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, ∀ κ, γ ≤ κ →
      ∀ M N : PointedModel K D, D.HasDiagram M.M M.copy → D.HasDiagram N.M N.copy →
        Model.card M.M = κ → Model.card N.M = κ →
        ∃ e : M.M.carrier ≃[K.τ] N.M.carrier,
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp M.copy = N.copy :=
  infra_14_4_assemble K D hD hD0 hls0
theorem infra_14_5_assemble (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K := by
  exact infra_14_5_remaining K
/-- **Theorem 14.5** (Categoricity on a tail). An AEC categorical in unboundedly many cardinals
is categorical in every cardinal above some threshold, including existence of a model at each
such cardinal. -/
theorem theorem_14_5 (K : AbstractElementaryClass.{u}) :
    CategoricalUnbounded K → CategoricalOnTail K :=
  infra_14_5_assemble K

end
end AEC
