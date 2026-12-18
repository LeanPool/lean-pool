/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ReturnTree

/-!
# Nodes of the return tree (text.md:113-149)

A node records one branch world and one piece of the accumulator at the working level `μ`,
both placed in a single fixed object `Big` at a larger level `ν`, together with the boundary
map of the world into the accumulator piece and the carried copy of the differing parameter
list.

VARIATION FROM THE PAPER. The paper keeps one increasing accumulator of level `μ` shared by
all nodes. Here every accumulator piece is a level-`μ` subobject of the fixed level-`ν` object
`Big`, into which Corollary 6.7 places each enlargement. Nodes on different branches therefore
do not interact, a node is a function of the path leading to it, and the common accumulator of
all leaves is `Big`. The order `ReturnNode.le` records that a later node extends an earlier one
inside `Big`: the worlds and accumulator pieces increase, the boundary maps agree, and the
carried list is the same.
-/

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

theorem SystemArrow.comp_apply_of_eq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y Z : SystemObject K S} {f : SystemArrow K S X Y} {g : SystemArrow K S Y Z}
    {i : SystemArrow K S X Z} (h : f.comp g = i) (v : S.Vertex) (x : (X.obj v).carrier) :
    g.onVertex v (f.onVertex v x) = i.onVertex v x :=
  DFunLike.congr_fun (congrArg (fun z => z.onVertex v) h) x

theorem SystemArrow.eq_of_comp_apply {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y Z : SystemObject K S} (f f' : SystemArrow K S X Y) (g : SystemArrow K S Y Z)
    (h : ∀ v x, g.onVertex v (f.onVertex v x) = g.onVertex v (f'.onVertex v x)) : f = f' :=
  SystemArrow.ext fun v => Language.Embedding.ext fun x => (g.onVertex v).injective (h v x)

namespace CubeScheme

variable {K : AbstractElementaryClass.{u}} {n : ℕ}

/-- A node of the return tree: a branch world `W` and an accumulator piece `A` at level `μ`,
both placed in `Big`, the boundary map `q : ∂W → ∂A`, and the carried parameter list. -/
structure ReturnNode (C : CubeScheme K n) {μ ν : Cardinal.{u}} (hμ : μ ∈ C.W.eligible)
    (hν : ν ∈ C.W.eligible) (Big : C.W.Object ν hν) (β : Type u) where
  /-- The source object of the return comparison. -/
  W : C.W.Object μ hμ
  /-- The embedding of the return source into the ambient cube. -/
  ι : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ W) (C.W.asSystem hν Big)
  /-- The object to which the boundary is returned. -/
  A : C.W.Object μ hμ
  /-- The embedding of the return target into the ambient cube. -/
  a : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ A) (C.W.asSystem hν Big)
  /-- The comparison on proper faces of the return source and target. -/
  q : BoundaryMap K (C.faces hμ W) (C.faces hμ A)
  /-- The subset of occurrences tracked in the return source. -/
  f : β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ W)

variable {C : CubeScheme K n} {μ ν : Cardinal.{u}} {hμ : μ ∈ C.W.eligible}
  {hν : ν ∈ C.W.eligible} {Big : C.W.Object ν hν} {β : Type u}

namespace ReturnNode

/-- The invariant of a node: both placements are arrows, the boundary map preserves marks, and
the carried list has the diagram of the original parameter list. -/
def Valid (nd : ReturnNode C hμ hν Big β) {X : C.W.Object μ hμ}
    (f₀ : β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)) : Prop :=
  C.W.permitted (X := nd.W) (Y := Big) nd.ι ∧ C.W.permitted (X := nd.A) (Y := Big) nd.a ∧
    nd.q.PreservesMarks C ∧ C.W.DiagramEq (X := nd.W) (Y := X) nd.f f₀

/-- `nd'` extends `nd` inside `Big`. -/
def le (nd nd' : ReturnNode C hμ hν Big β) : Prop :=
  (∀ v x, ∃ y, nd'.ι.onVertex v y = nd.ι.onVertex v x) ∧
  (∀ v x, ∃ y, nd'.a.onVertex v y = nd.a.onVertex v x) ∧
  (∀ s (hs : IsProper s) x y, nd.ι.onVertex ⟨s⟩ x = nd'.ι.onVertex ⟨s⟩ y →
    nd.a.onVertex ⟨s⟩ (nd.q.onFace hs x) = nd'.a.onVertex ⟨s⟩ (nd'.q.onFace hs y)) ∧
  ∀ i, nd.ι.mapOcc (nd.f i) = nd'.ι.mapOcc (nd'.f i)

theorem le_refl (nd : ReturnNode C hμ hν Big β) : nd.le nd := by
  refine ⟨fun v x => ⟨x, rfl⟩, fun v x => ⟨x, rfl⟩, fun s hs x y hxy => ?_, fun i => rfl⟩
  rw [(nd.ι.onVertex ⟨s⟩).injective hxy]

theorem le_trans {nd nd' nd'' : ReturnNode C hμ hν Big β} (h : nd.le nd') (h' : nd'.le nd'') :
    nd.le nd'' := by
  refine ⟨fun v x => ?_, fun v x => ?_, fun s hs x z hxz => ?_,
    fun i => (h.2.2.2 i).trans (h'.2.2.2 i)⟩
  · obtain ⟨y, hy⟩ := h.1 v x
    obtain ⟨z, hz⟩ := h'.1 v y
    exact ⟨z, hz.trans hy⟩
  · obtain ⟨y, hy⟩ := h.2.1 v x
    obtain ⟨z, hz⟩ := h'.2.1 v y
    exact ⟨z, hz.trans hy⟩
  · obtain ⟨y, hy⟩ := h.1 ⟨s⟩ x
    exact (h.2.2.1 s hs x y hy.symm).trans (h'.2.2.1 s hs y z (hy.trans hxz))

/-- The world of an earlier node maps into the world of a later one, over `Big`. -/
theorem le.factor {nd nd' : ReturnNode C hμ hν Big β} (h : nd.le nd')
    (hp : C.W.permitted (X := nd.W) (Y := Big) nd.ι)
    (hp' : C.W.permitted (X := nd'.W) (Y := Big) nd'.ι) :
    ∃ k : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ nd.W) (C.W.asSystem hμ nd'.W),
      C.W.permitted (X := nd.W) (Y := nd'.W) k ∧ k.comp nd'.ι = nd.ι :=
  infra_79s_factorImage nd.ι nd'.ι hp hp' (fun x => by
    obtain ⟨y, hy⟩ := h.1 x.1 x.2
    exact ⟨⟨x.1, y⟩, congrArg (Sigma.mk x.1) hy.symm⟩)

/-- The accumulator piece of an earlier node maps into that of a later one, over `Big`. -/
theorem le.factorA {nd nd' : ReturnNode C hμ hν Big β} (h : nd.le nd')
    (hp : C.W.permitted (X := nd.A) (Y := Big) nd.a)
    (hp' : C.W.permitted (X := nd'.A) (Y := Big) nd'.a) :
    ∃ k : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ nd.A) (C.W.asSystem hμ nd'.A),
      C.W.permitted (X := nd.A) (Y := nd'.A) k ∧ k.comp nd'.a = nd.a :=
  infra_79s_factorImage nd.a nd'.a hp hp' (fun x => by
    obtain ⟨y, hy⟩ := h.2.1 x.1 x.2
    exact ⟨⟨x.1, y⟩, congrArg (Sigma.mk x.1) hy.symm⟩)

/-- The factor arrow between the worlds carries the carried list to the carried list. -/
theorem le.map_f {nd nd' : ReturnNode C hμ hν Big β} (h : nd.le nd')
    {k : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ nd.W) (C.W.asSystem hμ nd'.W)}
    (hk : k.comp nd'.ι = nd.ι) (i : β) : k.mapOcc (nd.f i) = nd'.f i := by
  apply nd'.ι.mapOcc_injective
  rw [← h.2.2.2 i, ← hk]
  rfl

/-- The factor arrow between the worlds commutes with the boundary maps into `Big`. -/
theorem le.push_eq {nd nd' : ReturnNode C hμ hν Big β} (h : nd.le nd')
    {k : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ nd.W) (C.W.asSystem hμ nd'.W)}
    (hk : k.comp nd'.ι = nd.ι)
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ nd.W)) (hp : IsProper o.1.down) :
    nd'.a.mapOcc (C.boundaryOcc nd'.A _ (nd'.q.onFace hp (k.mapOcc o).2)) =
      nd.a.mapOcc (C.boundaryOcc nd.A _ (nd.q.onFace hp o.2)) := by
  obtain ⟨⟨s⟩, x⟩ := o
  exact congrArg (Sigma.mk _) (h.2.2.1 s hp x (k.onVertex ⟨s⟩ x)
    (SystemArrow.comp_apply_of_eq hk ⟨s⟩ x).symm).symm

/-- The node carries a boundary copy of a test: a boundary list of its world whose joint
diagram with the carried list is `d`, sent by the boundary map to the fixed list `τ` of `Big`. -/
def Carries (nd : ReturnNode C hμ hν Big β) {ι : Type u} (Y : C.W.Object μ hμ)
    (d : ι ⊕ β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ Y))
    (τ : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big)) : Prop :=
  ∃ vc : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ nd.W),
    C.W.DiagramEq (X := nd.W) (Y := Y) (Sum.elim vc nd.f) d ∧
    ∀ i, ∃ hp : IsProper (vc i).1.down,
      nd.a.mapOcc (C.boundaryOcc nd.A _ (nd.q.onFace hp (vc i).2)) = τ i

/-- A carried test persists along the branch. -/
theorem Carries.mono {nd nd' : ReturnNode C hμ hν Big β} (h : nd.le nd')
    (hp : C.W.permitted (X := nd.W) (Y := Big) nd.ι)
    (hp' : C.W.permitted (X := nd'.W) (Y := Big) nd'.ι)
    {ι : Type u} (hι : #(ι ⊕ β) < μ) {Y : C.W.Object μ hμ}
    {d : ι ⊕ β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ Y)}
    {τ : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big)}
    (hc : nd.Carries Y d τ) : nd'.Carries Y d τ := by
  obtain ⟨k, hk, hkc⟩ := h.factor hp hp'
  obtain ⟨vc, hd, hτ⟩ := hc
  refine ⟨fun i => k.mapOcc (vc i), ?_, fun i => ?_⟩
  · have hpres := C.W.diagram_preserved nd.W nd'.W k hk (Sum.elim vc nd.f) hι hι
    have he : (fun i => (⟨(Sum.elim vc nd.f i).1,
          k.onVertex (Sum.elim vc nd.f i).1 (Sum.elim vc nd.f i).2⟩ :
          Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ nd'.W))) =
        Sum.elim (fun i => k.mapOcc (vc i)) nd'.f := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact h.map_f hkc i
    rw [he] at hpres
    exact C.W.diagram_trans _ _ _ _ _ _ (C.W.diagram_symm _ _ _ _ hpres) hd
  · obtain ⟨hpr, e⟩ := hτ i
    exact ⟨hpr, (h.push_eq hkc (vc i) hpr).trans e⟩

/-- A full arrow of the world into `Big` extending the boundary map reads the carried test and
the carried list jointly with diagram `d`. -/
theorem Carries.diagram {nd : ReturnNode C hμ hν Big β}
    {ι : Type u} (hι : #(ι ⊕ β) < μ) (hι' : #(ι ⊕ β) < ν) {Y : C.W.Object μ hμ}
    {d : ι ⊕ β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ Y)}
    {τ : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big)}
    (hc : nd.Carries Y d τ)
    (G : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ nd.W) (C.W.asSystem hν Big))
    (hG : C.W.permitted (X := nd.W) (Y := Big) G)
    (hGq : ∀ s (hs : IsProper s) x,
      G.onVertex ⟨s⟩ x = nd.a.onVertex ⟨s⟩ (nd.q.onFace hs x)) :
    C.W.DiagramEq (X := Big) (Y := Y) (Sum.elim τ (fun i => G.mapOcc (nd.f i))) d := by
  obtain ⟨vc, hd, hτ⟩ := hc
  have hpres := C.W.diagram_preserved nd.W Big G hG (Sum.elim vc nd.f) hι hι'
  have he : (fun i => (⟨(Sum.elim vc nd.f i).1,
        G.onVertex (Sum.elim vc nd.f i).1 (Sum.elim vc nd.f i).2⟩ :
        Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big))) =
      Sum.elim τ (fun i => G.mapOcc (nd.f i)) := by
    funext i
    cases i with
    | inl i =>
      obtain ⟨hpr, e⟩ := hτ i
      refine Eq.trans ?_ e
      have move : ∀ (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ nd.W))
          (hp : IsProper o.1.down),
          G.mapOcc o = nd.a.mapOcc (C.boundaryOcc nd.A _ (nd.q.onFace hp o.2)) := by
        rintro ⟨⟨s⟩, x⟩ hp
        exact congrArg (Sigma.mk _) (hGq s hp x)
      exact move (vc i) hpr
    | inr i => rfl
  rw [he] at hpres
  exact C.W.diagram_trans _ _ _ _ _ _ (C.W.diagram_symm _ _ _ _ hpres) hd

/-- The root: the base object as its own accumulator piece. -/
def root (X : C.W.Object μ hμ)
    (ι₀ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ X) (C.W.asSystem hν Big))
    (f₀ : β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)) :
    ReturnNode C hμ hν Big β :=
  ⟨X, ι₀, X, ι₀, C.boundaryMap (SystemArrow.refl _), f₀⟩

theorem root_valid (hC : C.IsMarked) (X : C.W.Object μ hμ)
    (ι₀ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ X) (C.W.asSystem hν Big))
    (hι₀ : C.W.permitted (X := X) (Y := Big) ι₀)
    (f₀ : β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)) :
    (root X ι₀ f₀).Valid f₀ :=
  ⟨hι₀, hι₀, C.boundaryMap_preservesMarks _
    ((hC.arrows _ _ _).1 (C.W.structural_iso X X _ (C.W.isStructIso_refl X))).2,
    C.W.diagram_refl X f₀⟩

/-- At a leaf, completion and Corollary 6.7 give a full arrow of the world into `Big`
extending its boundary map. -/
theorem complete_leaf (complete : C.BoundaryCompletionAt hμ)
    (hreal : ∀ (A B : C.W.Object μ hμ)
      (f : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ A) (C.W.asSystem hμ B))
      (i : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ A) (C.W.asSystem hν Big)),
      C.W.permitted (X := A) (Y := B) f → C.W.permitted (X := A) (Y := Big) i →
      ∃ g : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ B) (C.W.asSystem hν Big),
        C.W.permitted (X := B) (Y := Big) g ∧ f.comp g = i)
    (nd : ReturnNode C hμ hν Big β) {X : C.W.Object μ hμ}
    {f₀ : β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)} (hv : nd.Valid f₀) :
    ∃ G : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ nd.W) (C.W.asSystem hν Big),
      C.W.permitted (X := nd.W) (Y := Big) G ∧
      ∀ s (hs : IsProper s) x,
        G.onVertex ⟨s⟩ x = nd.a.onVertex ⟨s⟩ (nd.q.onFace hs x) := by
  obtain ⟨Z, f, g, hf, hg, hfg⟩ := complete nd.W nd.A nd.q hv.2.2.1
  obtain ⟨gB, hgB, hgBc⟩ := hreal nd.A Z g nd.a hg hv.2.1
  refine ⟨f.comp gB, C.W.comp _ _ hf hgB, fun s hs x => ?_⟩
  exact (congrArg (gB.onVertex ⟨s⟩) (hfg s hs x)).trans
    (SystemArrow.comp_apply_of_eq hgBc ⟨s⟩ _)

/-- **The split** (text.md:126-136). A valid node has a minus child, a copy of `Y`, and a plus
child, a copy of `Z`, each attached over the node by an isomorphism matching the carried list
with `f₀`. Completion and amalgamation enlarge the accumulator piece so that the two boundary
copies of the test `t` have one common image `τ`. -/
theorem split (hC : C.IsMarked) (complete : C.BoundaryCompletionAt hμ)
    (amalgam : General.AmalgamationAt C.W hμ)
    (hreal : ∀ (A B : C.W.Object μ hμ)
      (f : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ A) (C.W.asSystem hμ B))
      (i : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ A) (C.W.asSystem hν Big)),
      C.W.permitted (X := A) (Y := B) f → C.W.permitted (X := A) (Y := Big) i →
      ∃ g : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ B) (C.W.asSystem hν Big),
        C.W.permitted (X := B) (Y := Big) g ∧ f.comp g = i)
    {X Y Z : C.W.Object μ hμ}
    (a : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ X) (C.W.asSystem hμ Y))
    (b : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ X) (C.W.asSystem hμ Z))
    (ha : C.W.permitted (X := X) (Y := Y) a) (hb : C.W.permitted (X := X) (Y := Z) b)
    (h : BoundaryMap K (C.faces hμ Y) (C.faces hμ Z)) (hm : h.PreservesMarks C)
    (hover : ∀ s (hs : IsProper s) x, h.onFace hs (a.onVertex ⟨s⟩ x) = b.onVertex ⟨s⟩ x)
    {ι : Type u} (t : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ Y))
    (ht : ∀ i, IsProper (t i).1.down)
    (f₀ : β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)) (hβ : #β < μ)
    (nd : ReturnNode C hμ hν Big β) (hv : nd.Valid f₀) :
    ∃ (nd₀ nd₁ : ReturnNode C hμ hν Big β)
      (τ : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big)),
      nd₀.Valid f₀ ∧ nd₁.Valid f₀ ∧ nd.le nd₀ ∧ nd.le nd₁ ∧
      nd₀.Carries Y (Sum.elim t (fun j => a.mapOcc (f₀ j))) τ ∧
      nd₁.Carries Z (Sum.elim (fun i => C.boundaryOcc Z _ (h.onFace (ht i) (t i).2))
        (fun j => b.mapOcc (f₀ j))) τ := by
  obtain ⟨hι, hna, hq, hdiag⟩ := hv
  obtain ⟨k, hk, hkf⟩ := (C.W.diagram_iso nd.W X nd.f f₀ hβ).1 hdiag
  have hkp := C.W.structural_iso nd.W X k hk
  have hj0 := C.W.comp k a hkp ha
  have hj1 := C.W.comp k b hkp hb
  obtain ⟨A1, a01, g1, q0, ha01, hg1, hq0, hg1m, e0, e1, e2⟩ :=
    C.returnSplit hC complete amalgam nd.W Y Z nd.A (k.comp a) (k.comp b) hj1 h hm
      (fun s hs x => hover s hs (k.onVertex ⟨s⟩ x)) nd.q hq
  obtain ⟨a1, ha1, ha1c⟩ := hreal nd.A A1 a01 nd.a ha01 hna
  obtain ⟨ι0, hι0, hι0c⟩ := hreal nd.W Y (k.comp a) nd.ι hj0 hι
  obtain ⟨ι1, hι1, hι1c⟩ := hreal nd.W Z (k.comp b) nd.ι hj1 hι
  have hf0 : (fun j => (k.comp a).mapOcc (nd.f j)) = fun j => a.mapOcc (f₀ j) := by
    funext j
    rw [hkf j]
    rfl
  have hf1 : (fun j => (k.comp b).mapOcc (nd.f j)) = fun j => b.mapOcc (f₀ j) := by
    funext j
    rw [hkf j]
    rfl
  have hd0 : C.W.DiagramEq (X := Y) (Y := X) (fun j => (k.comp a).mapOcc (nd.f j)) f₀ :=
    C.W.diagram_trans _ _ _ _ _ _
      (C.W.diagram_symm _ _ _ _ (C.W.diagram_preserved nd.W Y (k.comp a) hj0 nd.f hβ hβ)) hdiag
  have hd1 : C.W.DiagramEq (X := Z) (Y := X) (fun j => (k.comp b).mapOcc (nd.f j)) f₀ :=
    C.W.diagram_trans _ _ _ _ _ _
      (C.W.diagram_symm _ _ _ _ (C.W.diagram_preserved nd.W Z (k.comp b) hj1 nd.f hβ hβ)) hdiag
  let nd₀ : ReturnNode C hμ hν Big β :=
    ⟨Y, ι0, A1, a1, q0, fun j => (k.comp a).mapOcc (nd.f j)⟩
  let nd₁ : ReturnNode C hμ hν Big β :=
    ⟨Z, ι1, A1, a1, C.boundaryMap g1, fun j => (k.comp b).mapOcc (nd.f j)⟩
  let τ : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big) := fun i =>
    a1.mapOcc (C.boundaryOcc A1 _ (g1.onVertex ⟨(t i).1.down⟩ (h.onFace (ht i) (t i).2)))
  have hle0 : nd.le nd₀ := by
    refine ⟨fun v x => ⟨_, SystemArrow.comp_apply_of_eq hι0c v x⟩,
      fun v x => ⟨_, SystemArrow.comp_apply_of_eq ha1c v x⟩, fun s hs x y hxy => ?_,
      fun i => (congrArg (fun z => z.mapOcc (nd.f i)) hι0c).symm⟩
    have hy : y = (k.comp a).onVertex ⟨s⟩ x :=
      (ι0.onVertex ⟨s⟩).injective (hxy.symm.trans (SystemArrow.comp_apply_of_eq hι0c ⟨s⟩ x).symm)
    subst hy
    exact (SystemArrow.comp_apply_of_eq ha1c ⟨s⟩ _).symm.trans
      (congrArg (a1.onVertex ⟨s⟩) (e0 s hs x).symm)
  have hle1 : nd.le nd₁ := by
    refine ⟨fun v x => ⟨_, SystemArrow.comp_apply_of_eq hι1c v x⟩,
      fun v x => ⟨_, SystemArrow.comp_apply_of_eq ha1c v x⟩, fun s hs x y hxy => ?_,
      fun i => (congrArg (fun z => z.mapOcc (nd.f i)) hι1c).symm⟩
    have hy : y = (k.comp b).onVertex ⟨s⟩ x :=
      (ι1.onVertex ⟨s⟩).injective (hxy.symm.trans (SystemArrow.comp_apply_of_eq hι1c ⟨s⟩ x).symm)
    subst hy
    exact (SystemArrow.comp_apply_of_eq ha1c ⟨s⟩ _).symm.trans
      (congrArg (a1.onVertex ⟨s⟩) (e1 s hs x).symm)
  refine ⟨nd₀, nd₁, τ, ⟨hι0, ha1, hq0, hd0⟩, ⟨hι1, ha1, hg1m, hd1⟩, hle0, hle1, ?_, ?_⟩
  · refine ⟨t, ?_, fun i => ⟨ht i, ?_⟩⟩
    · change C.W.DiagramEq (X := Y) (Y := Y)
        (Sum.elim t (fun j => (k.comp a).mapOcc (nd.f j))) _
      rw [hf0]
      exact C.W.diagram_refl _ _
    · exact congrArg (fun z => a1.mapOcc (C.boundaryOcc A1 _ z)) (e2 _ (ht i) (t i).2)
  · refine ⟨fun i => C.boundaryOcc Z _ (h.onFace (ht i) (t i).2), ?_, fun i => ⟨ht i, rfl⟩⟩
    change C.W.DiagramEq (X := Z) (Y := Z)
      (Sum.elim _ (fun j => (k.comp b).mapOcc (nd.f j))) _
    rw [hf1]
    exact C.W.diagram_refl _ _

/-- **Limits** (text.md:138-149). An increasing chain of valid nodes of length at most `μ` has
a valid upper bound: the unions of the worlds and of the accumulator pieces, placed in `Big`
by the common-upper-bound clause, with the boundary maps passing to the union. -/
theorem chain_union (hC : C.IsMarked) (hμν : μ ≤ ν) {X : C.W.Object μ hμ}
    (f₀ : β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X)) (hβ : #β < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I ≤ μ)
    (nd : I → ReturnNode C hμ hν Big β) (hv : ∀ i, (nd i).Valid f₀)
    (hmono : ∀ i j, i ≤ j → (nd i).le (nd j)) :
    ∃ U : ReturnNode C hμ hν Big β, U.Valid f₀ ∧ ∀ i, (nd i).le U := by
  classical
  have exW : ∀ i j (hij : i ≤ j), ∃ k : SystemArrow K (cubeShape.{u} n)
      (C.W.asSystem hμ (nd i).W) (C.W.asSystem hμ (nd j).W),
      C.W.permitted (X := (nd i).W) (Y := (nd j).W) k ∧ k.comp (nd j).ι = (nd i).ι :=
    fun i j hij => (hmono i j hij).factor (hv i).1 (hv j).1
  choose kW hkW hkWc using exW
  have exA : ∀ i j (hij : i ≤ j), ∃ k : SystemArrow K (cubeShape.{u} n)
      (C.W.asSystem hμ (nd i).A) (C.W.asSystem hμ (nd j).A),
      C.W.permitted (X := (nd i).A) (Y := (nd j).A) k ∧ k.comp (nd j).a = (nd i).a :=
    fun i j hij => (hmono i j hij).factorA (hv i).2.1 (hv j).2.1
  choose kA hkA hkAc using exA
  have idW : ∀ i, kW i i le_rfl = SystemArrow.refl _ := fun i =>
    SystemArrow.eq_of_comp_apply _ _ (nd i).ι
      (fun v x => SystemArrow.comp_apply_of_eq (hkWc i i le_rfl) v x)
  have idA : ∀ i, kA i i le_rfl = SystemArrow.refl _ := fun i =>
    SystemArrow.eq_of_comp_apply _ _ (nd i).a
      (fun v x => SystemArrow.comp_apply_of_eq (hkAc i i le_rfl) v x)
  have compW : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (kW i j hij).comp (kW j k hjk) = kW i k (hij.trans hjk) := fun i j k hij hjk =>
    SystemArrow.eq_of_comp_apply _ _ (nd k).ι (fun v x =>
      ((SystemArrow.comp_apply_of_eq (hkWc j k hjk) v _).trans
        (SystemArrow.comp_apply_of_eq (hkWc i j hij) v x)).trans
        (SystemArrow.comp_apply_of_eq (hkWc i k (hij.trans hjk)) v x).symm)
  have compA : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (kA i j hij).comp (kA j k hjk) = kA i k (hij.trans hjk) := fun i j k hij hjk =>
    SystemArrow.eq_of_comp_apply _ _ (nd k).a (fun v x =>
      ((SystemArrow.comp_apply_of_eq (hkAc j k hjk) v _).trans
        (SystemArrow.comp_apply_of_eq (hkAc i j hij) v x)).trans
        (SystemArrow.comp_apply_of_eq (hkAc i k (hij.trans hjk)) v x).symm)
  have hsize (O : I → C.W.Object μ hμ) (v : (cubeShape.{u} n).Vertex) :
      #(Σ i, ((C.W.asSystem hμ (O i)).obj v).carrier) ≤ μ := by
    rw [mk_sigma]
    calc
      Cardinal.sum (fun i => #((C.W.asSystem hμ (O i)).obj v).carrier) =
          Cardinal.sum (fun _ : I => μ) := by
            congr 1
            funext i
            exact C.W.vertex_card hμ (O i) v
      _ = #I * μ := Cardinal.sum_const' I μ
      _ ≤ μ * μ := mul_le_mul' hI le_rfl
      _ = μ := Cardinal.mul_eq_self (C.W.eligible_infinite μ hμ)
  obtain ⟨UW, inclW, hiW, hcW, hcovW, univW⟩ :=
    hC.package.1.union hμ I (fun i => (nd i).W) kW hkW idW compW (fun v =>
      ⟨Set.univ, by simpa only [Cardinal.mk_univ] using hsize (fun i => (nd i).W) v,
        fun i x => ⟨⟨i, x⟩, trivial, i, le_rfl, le_rfl, rfl⟩⟩)
  obtain ⟨ιU, hιU, hιUc⟩ := univW hν Big (fun i => (nd i).ι) (fun i => (hv i).1)
    (fun i j hij => hkWc i j hij) hμν
  obtain ⟨UA, inclA, hiA, hcA, hcovA, univA⟩ :=
    hC.package.1.union hμ I (fun i => (nd i).A) kA hkA idA compA (fun v =>
      ⟨Set.univ, by simpa only [Cardinal.mk_univ] using hsize (fun i => (nd i).A) v,
        fun i x => ⟨⟨i, x⟩, trivial, i, le_rfl, le_rfl, rfl⟩⟩)
  obtain ⟨aU, haU, haUc⟩ := univA hν Big (fun i => (nd i).a) (fun i => (hv i).2.1)
    (fun i j hij => hkAc i j hij) hμν
  obtain ⟨Q, hQ, hQc⟩ := C.boundaryMap_chain_lift hC (fun i => (nd i).W) kW idW compW UW UA
    inclW hiW hcW hcovW (fun i => (nd i).q.comp (C.boundaryMap (inclA i)))
    (fun i => (hv i).2.2.1.comp
      (C.boundaryMap_preservesMarks (inclA i) ((hC.arrows _ _ _).1 (hiA i)).2))
    (fun i j hij s hs x => by
      apply (aU.onVertex ⟨s⟩).injective
      exact ((SystemArrow.comp_apply_of_eq (haUc j) ⟨s⟩ _).trans
        ((hmono i j hij).2.2.1 s hs x _
          (SystemArrow.comp_apply_of_eq (hkWc i j hij) ⟨s⟩ x).symm).symm).trans
        (SystemArrow.comp_apply_of_eq (haUc i) ⟨s⟩ _).symm)
  let i₀ : I := Classical.arbitrary I
  let U : ReturnNode C hμ hν Big β :=
    ⟨UW, ιU, UA, aU, Q, fun j => (inclW i₀).mapOcc ((nd i₀).f j)⟩
  have hUf : ∀ i j, (nd i).ι.mapOcc ((nd i).f j) = ιU.mapOcc (U.f j) := by
    intro i j
    have h0 : ιU.mapOcc (U.f j) = (nd i₀).ι.mapOcc ((nd i₀).f j) :=
      congrArg (fun z => z.mapOcc ((nd i₀).f j)) (hιUc i₀)
    rw [h0]
    rcases le_total i i₀ with hi | hi
    · exact (hmono i i₀ hi).2.2.2 j
    · exact ((hmono i₀ i hi).2.2.2 j).symm
  refine ⟨U, ⟨hιU, haU, hQ, ?_⟩, fun i =>
    ⟨fun v x => ⟨_, SystemArrow.comp_apply_of_eq (hιUc i) v x⟩,
      fun v x => ⟨_, SystemArrow.comp_apply_of_eq (haUc i) v x⟩, fun s hs x y hxy => ?_, hUf i⟩⟩
  · exact C.W.diagram_trans _ _ _ _ _ _
      (C.W.diagram_symm _ _ _ _
        (C.W.diagram_preserved (nd i₀).W UW (inclW i₀) (hiW i₀) (nd i₀).f hβ hβ)) (hv i₀).2.2.2
  · have hy : y = (inclW i).onVertex ⟨s⟩ x :=
      (ιU.onVertex ⟨s⟩).injective
        (hxy.symm.trans (SystemArrow.comp_apply_of_eq (hιUc i) ⟨s⟩ x).symm)
    subst hy
    exact (SystemArrow.comp_apply_of_eq (haUc i) ⟨s⟩ _).symm.trans
      (congrArg (aU.onVertex ⟨s⟩) (hQc i s hs x).symm)

end ReturnNode

end CubeScheme
end AEC
