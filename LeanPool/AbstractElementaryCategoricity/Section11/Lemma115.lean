/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres

/-!
# Lemma 11.5: the two layers of a system on one more axis

aec.tex 4364 (Lemma 11.5): "If L' = L ∪ {s ∪ {k}: s ∈ Q}, splitting off the last axis identifies
a system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ
for s ∈ Q and is empty for s ∉ Q." Proof (4372): "put X_s = Z_s and Y_s = Z_{s∪{k}}. A partition
for Y is obtained by combining H_s with H_{s∪{k}} when s ∈ Q, and using H_s alone otherwise."

This file builds the two layers (`lowerLayer`, `upperLayer`) and the layer map. Their
pointedness, uniformity and the arrow property are `infra_11_5_split`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L Q : Set (Finset (Fin n))}

theorem castUp_mem_extendFamily {s : Finset (Fin n)} (hs : s ∈ L) :
    castUp n s ∈ extendFamily n L Q := Or.inl ⟨s, hs, rfl⟩

theorem withLast_mem_extendFamily {s : Finset (Fin n)} (hs : s ∈ Q) :
    withLast n s ∈ extendFamily n L Q := Or.inr ⟨s, hs, rfl⟩

theorem castUp_subset_withLast (s : Finset (Fin n)) : castUp n s ⊆ withLast n s :=
  Finset.subset_insert _ _

theorem castUp_subset_castUp_iff {s t : Finset (Fin n)} : castUp n s ⊆ castUp n t ↔ s ⊆ t :=
  ⟨fun h => by simpa [toOld_castUp] using toOld_mono h, castUp_mono⟩

theorem castUp_subset_withLast_iff {s t : Finset (Fin n)} : castUp n s ⊆ withLast n t ↔ s ⊆ t :=
  ⟨fun h => by simpa [toOld_castUp, toOld_withLast] using toOld_mono h,
    fun h => (castUp_mono h).trans (castUp_subset_withLast t)⟩

theorem withLast_subset_withLast_iff {s t : Finset (Fin n)} :
    withLast n s ⊆ withLast n t ↔ s ⊆ t :=
  ⟨fun h => by simpa [toOld_withLast] using toOld_mono h, withLast_mono⟩

theorem withLast_not_subset_castUp (s t : Finset (Fin n)) : ¬ withLast n s ⊆ castUp n t :=
  fun h => last_not_mem_castUp n t (h (last_mem_withLast n s))

/-- The lower layer `X_s = Z_s` of a system on one more axis (aec.tex 4372). -/
def GeometricSystem.lowerLayer (hL : Admissible n L)
    (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) : GeometricSystem K n L where
  admissible := hL
  level := Z.level
  vertex s := Z.vertex (castUp n s)
  inK s := Z.inK _
  le h := Z.le (castUp_mono h)
  le_strong h := Z.le_strong _
  le_refl s := Z.le_refl _
  le_trans h₁ h₂ := Z.le_trans _ _
  indep s := Z.indep (castUp n s)
  inP s := Z.inP (castUp n s)
  piece s hs := Z.piece (castUp n s) (castUp_mem_extendFamily hs)
  pieceRank s hs := Z.pieceRank (castUp n s) (castUp_mem_extendFamily hs)
  piece_card s hs := Z.piece_card _ _
  span t := by
    rw [Z.span (castUp n t)]
    congr 1
    ext y
    constructor
    · rintro ⟨u, hu, hut, z, hz, rfl⟩
      rcases mem_extendFamily.mp hu with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨s, hs, castUp_subset_castUp_iff.mp hut, z, hz, rfl⟩
      · exact absurd hut (withLast_not_subset_castUp s t)
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      exact ⟨castUp n s, castUp_mem_extendFamily hs, castUp_mono hst, z, hz, rfl⟩

/-- The upper piece at `s`: `H_s` combined with `H_{s∪{k}}` when `s ∈ Q` (aec.tex 4372). -/
def GeometricSystem.upperPiece (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
    (s : Finset (Fin n)) (hs : s ∈ L) : Set (Z.vertex (withLast n s)).carrier :=
  Z.le (castUp_subset_withLast s) '' Z.piece (castUp n s) (castUp_mem_extendFamily hs) ∪
    {y | ∃ hq : s ∈ Q, y ∈ Z.piece (withLast n s) (withLast_mem_extendFamily hq)}

/-- The complementary piece at `s`: `H_{s∪{k}}` for `s ∈ Q`, empty otherwise (aec.tex 4364). -/
def GeometricSystem.upperComplement (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
    (s : Finset (Fin n)) (_hs : s ∈ L) : Set (Z.vertex (withLast n s)).carrier :=
  {y | ∃ hq : s ∈ Q, y ∈ Z.piece (withLast n s) (withLast_mem_extendFamily hq)}

/-- The upper layer `Y_s = Z_{s∪{k}}` (aec.tex 4372). -/
def GeometricSystem.upperLayer (hL : Admissible n L) (hQ : Q ⊆ L)
    (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) : GeometricSystem K n L where
  admissible := hL
  level := Z.level
  vertex s := Z.vertex (withLast n s)
  inK s := Z.inK _
  le h := Z.le (withLast_mono h)
  le_strong h := Z.le_strong _
  le_refl s := Z.le_refl _
  le_trans h₁ h₂ := Z.le_trans _ _
  indep s := Z.indep (withLast n s)
  inP s := Z.inP (withLast n s)
  piece s hs := Z.upperPiece s hs
  pieceRank s hs := #(Z.upperPiece s hs)
  piece_card s hs := rfl
  span t := by
    rw [Z.span (withLast n t)]
    congr 1
    ext y
    constructor
    · rintro ⟨u, hu, hut, z, hz, rfl⟩
      rcases mem_extendFamily.mp hu with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
      · have hst := castUp_subset_withLast_iff.mp hut
        refine ⟨s, hs, hst, Z.le (castUp_subset_withLast s) z, Or.inl ⟨z, hz, rfl⟩, ?_⟩
        rw [← Language.Embedding.comp_apply, ← Z.le_trans]
      · have hst := withLast_subset_withLast_iff.mp hut
        exact ⟨s, hQ hq, hst, z, Or.inr ⟨hq, hz⟩, rfl⟩
    · rintro ⟨s, hs, hst, z, hz | ⟨hq, hz⟩, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hz
        refine ⟨castUp n s, castUp_mem_extendFamily hs,
          castUp_subset_withLast_iff.mpr hst, w, hw, ?_⟩
        rw [← Language.Embedding.comp_apply, ← Z.le_trans]
      · exact ⟨withLast n s, withLast_mem_extendFamily hq, withLast_mono hst, z, hz, rfl⟩

/-- The layer map `X_s = Z_s ≤ Z_{s∪{k}} = Y_s`. -/
def GeometricSystem.layerMap (hL : Admissible n L) (hQ : Q ⊆ L)
    (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) (s : Finset (Fin n)) :
    Language.Embedding K.τ ((Z.lowerLayer hL).vertex s).carrier
      ((Z.upperLayer hL hQ).vertex s).carrier :=
  Z.le (castUp_subset_withLast s)

/-- Composition of piece-preserving geometric arrows (used once pieces have been chosen,
Theorem 11.9(2)). Formerly stated as `lemma_11_5`. -/
theorem GeometricArrow.exists_comp (K : AbstractElementaryClass.{u}) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (X Y Z : GeometricSystem K n L) (f : GeometricArrow K X Y) (g : GeometricArrow K Y Z) :
    ∃ h : GeometricArrow K X Z,
      ∀ t, h.onVertex t = (g.onVertex t).comp (f.onVertex t) := by
  refine ⟨{
    onVertex := fun t => (g.onVertex t).comp (f.onVertex t)
    onVertex_strong := fun t =>
      K.strong_trans (f.onVertex t) (g.onVertex t) (f.onVertex_strong t) (g.onVertex_strong t)
    comm := by
      intro s t h
      ext x
      have hf := DFunLike.congr_fun (f.comm h) x
      have hg := DFunLike.congr_fun (g.comm h) (f.onVertex s x)
      simp only [Language.Embedding.comp_apply] at hf hg ⊢
      rw [hf]
      exact hg
    extends_piece := by
      intro s hs z hz
      obtain ⟨x, hx, hxz⟩ := hz
      have hxY : f.onVertex s x ∈ Y.piece s hs :=
        f.extends_piece s hs ⟨x, hx, rfl⟩
      have hzZ : g.onVertex s (f.onVertex s x) ∈ Z.piece s hs :=
        g.extends_piece s hs ⟨f.onVertex s x, hxY, rfl⟩
      simpa only [Language.Embedding.comp_apply] using hxz ▸ hzZ
    indep_image := by
      intro t S
      have himg :
          (fun x => (g.onVertex t).comp (f.onVertex t) x) '' S =
            g.onVertex t '' (f.onVertex t '' S) := by
        ext z
        simp [Set.mem_image, Language.Embedding.comp_apply]
      constructor
      · intro hS
        have hY : Y.indep t (f.onVertex t '' S) := (f.indep_image t S).mp hS
        have hZ : Z.indep t (g.onVertex t '' (f.onVertex t '' S)) :=
          (g.indep_image t _).mp hY
        simpa [himg] using hZ
      · intro hS
        have hZ : Z.indep t (g.onVertex t '' (f.onVertex t '' S)) := by
          simpa [himg] using hS
        exact (f.indep_image t S).mpr ((g.indep_image t _).mpr hZ)
  }, fun _ => rfl⟩
/-! ## The clauses of Lemma 11.5 at a level `μ`

aec.tex 4362–4364, Lemma 11.5 (Structural properties and the last-axis description): "Arrows
compose and satisfy coherence. Same-level chains of total size the level have unions in G_L, with
the common-upperbound clause also for arrows into a larger eligible level. Restriction to any
subset of axes preserves systems and arrows. If L' = L ∪ {s ∪ {k}: s ∈ Q}, splitting off the last
axis identifies a system of shape L' with an arrow X → Y in G_L such that the complementary piece
at s has size µ for s ∈ Q and is empty for s ∉ Q."

Objects of `G_L` at `µ` are pointed systems uniform at `µ` (4332); arrows are `PointedSystemMap`s
(4338). -/

/-- "Arrows compose" (aec.tex 4362). -/
def Lemma115Comp (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) :
    Prop :=
  ∀ (X Y Z : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (PZ : Z.IsPointed D), X.UniformAt μ →
    ∀ (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PZ),
      ∃ h : PointedSystemMap PX PZ, ∀ t, h.onVertex t = (g.onVertex t).comp (f.onVertex t)

/-- "and satisfy coherence" (aec.tex 4362; proof 4366 "suppose X ⊆ Y, and both embed by arrows in
Z. Independence over D_t(X) implies independence over D_t(Z), and hence over its subset D_t(Y).
Componentwise coherence is the AEC coherence axiom"). -/
def Lemma115Coherence (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n)))
    (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y Z : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (PZ : Z.IsPointed D), X.UniformAt μ →
    ∀ (f : PointedSystemMap PX PZ) (g : PointedSystemMap PY PZ)
      (i : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier),
      (∀ {s t : Finset (Fin n)} (h : s ⊆ t), (i t).comp (X.le h) = (Y.le h).comp (i s)) →
      (∀ t, (i t).comp (PX.copy t) = PY.copy t) →
      (∀ t, (g.onVertex t).comp (i t) = f.onVertex t) →
      ∃ h : PointedSystemMap PX PY, ∀ t, h.onVertex t = i t

/-- "Same-level chains of total size the level have unions in G_L, with the common-upperbound
clause also for arrows into a larger eligible level" (aec.tex 4362; proof 4368–4370). The chain is
indexed by a well-order of size at most `µ`; the union is uniform at `µ`, covered by the stages,
and maps by an arrow into any common upper bound, also at a larger level `ν ≥ µ`. -/
def Lemma115Union (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) :
    Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I], #I ≤ μ →
    ∀ (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D), (∀ i, (X i).UniformAt μ) →
    ∀ (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j)),
      (∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
        (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t)) →
      ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D) (g : ∀ i, PointedSystemMap (P i) PU),
        U.UniformAt μ ∧
        (∀ {i j : I} (hij : i ≤ j) t,
          ((g j).onVertex t).comp ((f hij).onVertex t) = (g i).onVertex t) ∧
        (∀ t (y : (U.vertex t).carrier), ∃ i x, (g i).onVertex t x = y) ∧
        ∀ ν, μ ≤ ν → ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.UniformAt ν →
          ∀ (h : ∀ i, PointedSystemMap (P i) PZ),
            (∀ {i j : I} (hij : i ≤ j) t,
              ((h j).onVertex t).comp ((f hij).onVertex t) = (h i).onVertex t) →
            ∃ v : PointedSystemMap PU PZ, ∀ i t,
              (v.onVertex t).comp ((g i).onVertex t) = (h i).onVertex t

/-- The labels of `L` inside the image of the axes `ι : Fin m ↪o Fin n`, read on `Fin m`. -/
def restrictFamily {m : ℕ} (ι : Fin m ↪o Fin n) (L : Set (Finset (Fin n))) :
    Set (Finset (Fin m)) :=
  {s | s.map ι.toEmbedding ∈ L}

/-- "Restriction to any subset of axes preserves systems and arrows" (aec.tex 4364; proof 4371
"On restricting to axes B ⊆ A, retain the pieces whose labels are contained in B. They are a
basis of P(X_B) and satisfy the required span identities. For a retained vertex all its proper
subsets are still retained; its relative independence test is therefore exactly the old test").
The subset `B` of the axes is the image of an order embedding `ι`, with the inherited order
(Lemma 11.2). -/
def Lemma115Restrict (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) :
    Prop :=
  ∀ {m : ℕ} (ι : Fin m ↪o Fin n), Admissible m (restrictFamily ι L) ∧
    ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
      ∃ (X' : GeometricSystem K m (restrictFamily ι L)) (PX' : X'.IsPointed D),
        X'.UniformAt μ ∧ (∀ s, X'.vertex s = X.vertex (s.map ι.toEmbedding)) ∧
        ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ →
          ∀ f : PointedSystemMap PX PY,
            ∃ (Y' : GeometricSystem K m (restrictFamily ι L)) (PY' : Y'.IsPointed D)
              (f' : PointedSystemMap PX' PY'), Y'.UniformAt μ ∧
              (∀ s, Y'.vertex s = Y.vertex (s.map ι.toEmbedding)) ∧
              ∀ s, HEq (f'.onVertex s) (f.onVertex (s.map ι.toEmbedding))

/-- "splitting off the last axis identifies a system of shape L' with an arrow X → Y in G_L such
that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q" (aec.tex 4364),
the direction system ↦ arrow (proof 4372 "put X_s = Z_s and Y_s = Z_{s∪{k}}. A partition for Y is
obtained by combining H_s with H_{s∪{k}} when s ∈ Q, and using H_s alone otherwise. These choices
extend the pieces of X, and their complements have the asserted sizes"). -/
def Lemma115Split (D : MinimalData K) (hL : Admissible n L) (hQ : Q ⊆ L) (μ : Cardinal.{u}) :
    Prop :=
  ∀ (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) (PZ : Z.IsPointed D), Z.UniformAt μ →
    ∃ (PX : (Z.lowerLayer hL).IsPointed D) (PY : (Z.upperLayer hL hQ).IsPointed D),
      (∀ t, PX.copy t = PZ.copy (castUp n t)) ∧ (∀ t, PY.copy t = PZ.copy (withLast n t)) ∧
      (Z.lowerLayer hL).UniformAt μ ∧ (Z.upperLayer hL hQ).UniformAt μ ∧
      ∃ f : GeometricArrow K (Z.lowerLayer hL) (Z.upperLayer hL hQ),
        (∀ s, f.onVertex s = Z.layerMap hL hQ s) ∧ f.IsPointed PX PY ∧
        IsPieceExtension f (fun s hs => Z.upperComplement s hs) ∧
        (∀ s (hs : s ∈ L), s ∈ Q → #(Z.upperComplement s hs) = μ) ∧
        (∀ s (hs : s ∈ L), s ∉ Q → Z.upperComplement s hs = ∅)

/-- The converse direction arrow ↦ system (aec.tex 4372 "Conversely, extend pieces of X to pieces
of Y along such an arrow, give the old pieces labels s and their complements labels s ∪ {k}, and
use X and Y as the two layers. The span identities give a system of shape L'"): the layers of the
glued system are identified with `X` and `Y` by vertexwise isomorphisms respecting inclusions,
copies, the arrow, the old pieces and the complements. -/
def Lemma115Glue (D : MinimalData K) (hL : Admissible n L) (hQ : Q ⊆ L) (μ : Cardinal.{u}) :
    Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∀ (f : GeometricArrow K X Y), f.IsPointed PX PY →
    ∀ (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier), IsPieceExtension f C →
      (∀ s (hs : s ∈ L), s ∈ Q → #(C s hs) = μ) → (∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) →
      ∃ (Z : GeometricSystem K (n + 1) (extendFamily n L Q)) (PZ : Z.IsPointed D),
        Z.UniformAt μ ∧
        ∃ (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
          (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier),
          (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
          (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
          (∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x)) ∧
          (∀ s c, a s (PX.copy s c) = PZ.copy (castUp n s) c) ∧
          (∀ s (hs : s ∈ L), a s '' X.piece s hs =
            Z.piece (castUp n s) (castUp_mem_extendFamily hs)) ∧
          (∀ s (hs : s ∈ L), b s '' C s hs = Z.upperComplement s hs)

/-- Splitting off the last axis is compatible with maps (aec.tex 4480 "This produces the desired
isomorphism of the two-layer systems by Lemma 11.5"): maps of the two layers commuting with the
layer arrows, carrying old pieces to old pieces and complements to complements, are the layers of
one map of systems of shape L'. Pieces are chosen (Theorem 11.9(2), aec.tex 4473 "Choose pieces of
X, extend them to pieces of Y and Z"), so the maps are `GeometricArrow`s. -/
def Lemma115Maps (hL : Admissible n L) (hQ : Q ⊆ L) : Prop :=
  ∀ (Z Z' : GeometricSystem K (n + 1) (extendFamily n L Q))
    (φ : GeometricArrow K (Z.lowerLayer hL) (Z'.lowerLayer hL))
    (g : GeometricArrow K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ)),
    (∀ s, (g.onVertex s).comp (Z.layerMap hL hQ s) = (Z'.layerMap hL hQ s).comp (φ.onVertex s)) →
    (∀ s (hs : s ∈ L), g.onVertex s '' Z.upperComplement s hs ⊆ Z'.upperComplement s hs) →
    ∃ h : GeometricArrow K Z Z',
      (∀ s, h.onVertex (castUp n s) = φ.onVertex s) ∧
      ∀ s, h.onVertex (withLast n s) = g.onVertex s

end
end AEC
