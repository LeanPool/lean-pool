/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.MarkLayout

/-!
# Gluing layer arrows into an arrow of the successor cube

Every vertex of the successor cube `D = C^b` is the image of exactly one vertex of exactly one
layer. A pair of layer arrows that commutes with the vertical inclusions of the two axis pairs
therefore defines an arrow of the actual `D`-systems, through the layer comparison isomorphisms.
For a `MarkedArrow` of the axis pairs that matches the marks by position this arrow is
`D`-permitted (`Increment.arrows`), and it is vertexwise bijective when the layer arrows are.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ}

namespace CubeScheme

variable {C : CubeScheme K n} {D : CubeScheme K (n + 1)}

theorem layerFace_injective {b b' : Bool} {s t : Set (Fin n)}
    (h : layerFace (n := n) b s = layerFace (n := n) b' t) : b = b' ∧ s = t := by
  refine ⟨?_, ?_⟩
  · have hm := congrArg (fun w => Fin.last n ∈ w) h
    have hnot : ∀ u : Set (Fin n), Fin.last n ∉ Fin.castSucc '' u := by
      rintro u ⟨x, -, hx⟩
      exact Fin.castSucc_ne_last x hx
    cases b <;> cases b' <;> simp only [layerFace, Bool.false_eq_true, ite_false, ite_true,
      eq_iff_iff] at hm
    · rfl
    · exact absurd (hm.mpr (Set.mem_insert _ _)) (hnot _)
    · exact absurd (hm.mp (Set.mem_insert _ _)) (hnot _)
    · rfl
  · have hp := congrArg (fun w => Fin.castSucc ⁻¹' w) h
    simpa only [castSucc_preimage_layerFace] using hp

open Classical in
theorem layerFace_side_base (t : Set (Fin (n + 1))) :
    layerFace (n := n) (decide (Fin.last n ∈ t)) (Fin.castSucc ⁻¹' t) = t := by
  classical
  by_cases hl : Fin.last n ∈ t
  · simp only [hl, decide_true, layerFace, ite_true]
    ext i
    induction i using Fin.lastCases with
    | last => simp [hl]
    | cast j => simp [Fin.castSucc_ne_last]
  · simp only [hl, decide_false, layerFace, Bool.false_eq_true, ite_false]
    ext i
    induction i using Fin.lastCases with
    | last => simp [hl, Fin.castSucc_ne_last]
    | cast j => simp

namespace Increment

variable {p : StationaryPrescription K _ C.W}

/-- The layer on side `b`: `false` is the lower layer, `true` the upper one. -/
def layer (step : Increment C D p) : (b : Bool) → Layer D C b
  | false => step.lower
  | true => step.upper

@[simp] theorem layer_false (step : Increment C D p) : step.layer false = step.lower := rfl
@[simp] theorem layer_true (step : Increment C D p) : step.layer true = step.upper := rfl

open Classical in
/-- The side of a vertex of the successor cube: whether it contains the new axis. -/
noncomputable def side (w : (cubeShape.{u} (n + 1)).Vertex) : Bool :=
  decide (Fin.last n ∈ w.down)

/-- The face of the previous cube under a vertex of the successor cube. -/
def base (w : (cubeShape.{u} (n + 1)).Vertex) : (cubeShape.{u} n).Vertex :=
  ⟨Fin.castSucc ⁻¹' w.down⟩

theorem layer_vmap_down (step : Increment C D p) (b : Bool) (s : (cubeShape.{u} n).Vertex) :
    ((step.layer b).vmap s).down = layerFace b s.down := by
  cases b
  · exact step.lower.face s.down
  · exact step.upper.face s.down

theorem layer_vmap_base (step : Increment C D p) (w : (cubeShape.{u} (n + 1)).Vertex) :
    (step.layer (side w)).vmap (base w) = w := by
  classical
  apply ULift.ext
  rw [layer_vmap_down]
  exact layerFace_side_base (n := n) w.down

theorem layer_vmap_inj (step : Increment C D p) {b b' : Bool}
    {s t : (cubeShape.{u} n).Vertex} (h : (step.layer b).vmap s = (step.layer b').vmap t) :
    b = b' ∧ s = t := by
  have h' := congrArg ULift.down h
  rw [layer_vmap_down, layer_vmap_down] at h'
  obtain ⟨hb, hs⟩ := layerFace_injective h'
  exact ⟨hb, ULift.ext hs⟩

theorem exists_layer_vmap (step : Increment C D p) (w : (cubeShape.{u} (n + 1)).Vertex) :
    ∃ b s, (step.layer b).vmap s = w :=
  ⟨_, _, step.layer_vmap_base w⟩

variable (step : Increment C D p)
variable {μ ν : Cardinal.{u}} {hμ : μ ∈ D.W.eligible} {hν : ν ∈ D.W.eligible}
variable {A : D.W.Object μ hμ} {B : D.W.Object ν hν}

/-- A family of layer arrows, one for each side. -/
abbrev LayerArrows (A : D.W.Object μ hμ) (B : D.W.Object ν hν) :=
  ∀ b : Bool, SystemArrow K (cubeShape.{u} n)
    (C.W.asSystem ((step.layer b).levels hμ) ((step.layer b).obj A))
    (C.W.asSystem ((step.layer b).levels hν) ((step.layer b).obj B))

/-- The map at a vertex `w`, read through the layer vertex `s` on side `b` with
`(layer b).vmap s = w`. -/
def glueAt (g : step.LayerArrows A B) (b : Bool) (s : (cubeShape.{u} n).Vertex)
    (w : (cubeShape.{u} (n + 1)).Vertex) (hw : (step.layer b).vmap s = w) :
    Language.Embedding K.τ ((D.W.asSystem hμ A).obj w).carrier
      ((D.W.asSystem hν B).obj w).carrier :=
  (embeddingOfEq (congrArg (D.W.asSystem hν B).obj hw)).comp
    (((step.layer b).iso B s).symm.toEmbedding.comp
      (((g b).onVertex s).comp
        (((step.layer b).iso A s).toEmbedding.comp
          (embeddingOfEq (congrArg (D.W.asSystem hμ A).obj hw.symm)))))


theorem glueAt_eq (g : step.LayerArrows A B) {b b' : Bool} {s s' : (cubeShape.{u} n).Vertex}
    (hw : (step.layer b').vmap s' = (step.layer b).vmap s) (x) :
    step.glueAt g b' s' _ hw x =
      ((step.layer b).iso B s).symm ((g b).onVertex s ((step.layer b).iso A s x)) := by
  obtain ⟨rfl, rfl⟩ := step.layer_vmap_inj hw
  rfl

/-- The vertex maps of the glued arrow. -/
noncomputable def glueVertex (g : step.LayerArrows A B) (w : (cubeShape.{u} (n + 1)).Vertex) :
    Language.Embedding K.τ ((D.W.asSystem hμ A).obj w).carrier
      ((D.W.asSystem hν B).obj w).carrier :=
  step.glueAt g (side w) (base w) w (step.layer_vmap_base w)

theorem glueVertex_apply (g : step.LayerArrows A B) (b : Bool) (s : (cubeShape.{u} n).Vertex)
    (x) :
    step.glueVertex g ((step.layer b).vmap s) x =
      ((step.layer b).iso B s).symm ((g b).onVertex s ((step.layer b).iso A s x)) :=
  step.glueAt_eq g (step.layer_vmap_base _) x

theorem glueVertex_strong (g : step.LayerArrows A B) (w : (cubeShape.{u} (n + 1)).Vertex) :
    K.Strong (step.glueVertex g w) := by
  obtain ⟨b, s, rfl⟩ := step.exists_layer_vmap w
  have heq : step.glueVertex g ((step.layer b).vmap s) =
      ((step.layer b).iso B s).symm.toEmbedding.comp
        (((g b).onVertex s).comp ((step.layer b).iso A s).toEmbedding) := by
    ext x
    exact step.glueVertex_apply g b s x
  rw [heq]
  exact K.strong_trans _ _
    (K.strong_trans _ _ (strong_of_equiv K ((step.layer b).iso A s)
      ((D.W.asSystem hμ A).inK _)) ((g b).onVertex_strong s))
    (strong_of_equiv K ((step.layer b).iso B s).symm
      ((C.W.asSystem ((step.layer b).levels hν) ((step.layer b).obj B)).inK s))


theorem layer_subset {b : Bool} {s t : (cubeShape.{u} n).Vertex}
    (h : ((step.layer b).vmap s).down ⊆ ((step.layer b).vmap t).down) : s.down ⊆ t.down := by
  rw [layer_vmap_down, layer_vmap_down] at h
  intro i hi
  have := h (show Fin.castSucc i ∈ layerFace b s.down by
    cases b <;> simp [layerFace, hi])
  cases b <;> simpa [layerFace, Fin.castSucc_ne_last] using this

theorem lower_subset_upper {s t : (cubeShape.{u} n).Vertex}
    (h : (step.lower.vmap s).down ⊆ (step.upper.vmap t).down) : s.down ⊆ t.down := by
  have h' : layerFace (n := n) false s.down ⊆ layerFace true t.down := by
    rw [← step.lower.face, ← step.upper.face]; exact h
  intro i hi
  have := h' (show Fin.castSucc i ∈ layerFace false s.down by simp [layerFace, hi])
  simpa [layerFace, Fin.castSucc_ne_last] using this

theorem not_upper_subset_lower {s t : (cubeShape.{u} n).Vertex}
    (h : (step.upper.vmap s).down ⊆ (step.lower.vmap t).down) : False := by
  have h' : layerFace (n := n) true s.down ⊆ layerFace false t.down := by
    rw [← step.upper.face, ← step.lower.face]; exact h
  have := h' (show Fin.last n ∈ layerFace true s.down by simp [layerFace])
  simp only [layerFace, Bool.false_eq_true, ite_false] at this
  obtain ⟨x, -, hx⟩ := this
  exact Fin.castSucc_ne_last x hx

/-- Within one layer, the glued maps commute with the edges of the successor cube. -/
theorem glueVertex_layer_edge (g : step.LayerArrows A B) (b : Bool) {s t : Set (Fin n)}
    (hst : s ⊆ t) (hd : ((step.layer b).vmap ⟨s⟩).down ⊆ ((step.layer b).vmap ⟨t⟩).down) (x) :
    step.glueVertex g ((step.layer b).vmap ⟨t⟩) ((D.faces hμ A).incl hd x) =
      (D.faces hν B).incl hd (step.glueVertex g ((step.layer b).vmap ⟨s⟩) x) := by
  refine (step.glueVertex_apply g b ⟨t⟩ _).trans ?_
  refine Eq.trans ?_ (congrArg ((D.faces hν B).incl hd) (step.glueVertex_apply g b ⟨s⟩ x)).symm
  apply ((step.layer b).iso B ⟨t⟩).injective
  have e1 := Language.Equiv.apply_symm_apply ((step.layer b).iso B ⟨t⟩)
    ((g b).onVertex ⟨t⟩ ((step.layer b).iso A ⟨t⟩ ((D.faces hμ A).incl hd x)))
  have e2 := (step.layer b).edge A hst x
  have e3 := DFunLike.congr_fun ((g b).comm (i := ⟨s⟩) (j := ⟨t⟩) hst)
    ((step.layer b).iso A ⟨s⟩ x)
  have e4 := (step.layer b).edge B hst
    (((step.layer b).iso B ⟨s⟩).symm ((g b).onVertex ⟨s⟩ ((step.layer b).iso A ⟨s⟩ x)))
  have e5 := Language.Equiv.apply_symm_apply ((step.layer b).iso B ⟨s⟩)
    ((g b).onVertex ⟨s⟩ ((step.layer b).iso A ⟨s⟩ x))
  exact e1.trans ((congrArg ((g b).onVertex ⟨t⟩) e2).trans
    (e3.trans ((congrArg ((C.faces _ ((step.layer b).obj B)).incl hst) e5).symm.trans e4.symm)))

/-- The vertical arrows of the axis pairs commute with the two layer arrows. -/
def VerticalComm (g : step.LayerArrows A B) : Prop :=
  ∀ (s : (cubeShape.{u} n).Vertex) (y),
    (g true).onVertex s ((step.axis A).incl.onVertex s y) =
      (step.axis B).incl.onVertex s ((g false).onVertex s y)

/-- Along a vertical edge, from the lower layer to the upper one, the glued maps commute. -/
theorem glueVertex_vertical (g : step.LayerArrows A B) (hv : step.VerticalComm g)
    (s : Set (Fin n)) (hd : (step.lower.vmap ⟨s⟩).down ⊆ (step.upper.vmap ⟨s⟩).down) (x) :
    step.glueVertex g (step.upper.vmap ⟨s⟩) ((D.faces hμ A).incl hd x) =
      (D.faces hν B).incl hd (step.glueVertex g (step.lower.vmap ⟨s⟩) x) := by
  refine (step.glueVertex_apply g true ⟨s⟩ _).trans ?_
  refine Eq.trans ?_
    (congrArg ((D.faces hν B).incl hd) (step.glueVertex_apply g false ⟨s⟩ x)).symm
  apply (step.upper.iso B ⟨s⟩).injective
  have e1 := Language.Equiv.apply_symm_apply (step.upper.iso B ⟨s⟩)
    ((g true).onVertex ⟨s⟩ (step.upper.iso A ⟨s⟩ ((D.faces hμ A).incl hd x)))
  have hA := (step.axis A).vertical s x
  have hB := (step.axis B).vertical s
    ((step.lower.iso B ⟨s⟩).symm ((g false).onVertex ⟨s⟩ (step.lower.iso A ⟨s⟩ x)))
  have e5 := Language.Equiv.apply_symm_apply (step.lower.iso B ⟨s⟩)
    ((g false).onVertex ⟨s⟩ (step.lower.iso A ⟨s⟩ x))
  exact e1.trans ((congrArg ((g true).onVertex ⟨s⟩) hA).trans ((hv ⟨s⟩ _).trans
    ((congrArg ((step.axis B).incl.onVertex ⟨s⟩) e5).symm.trans hB.symm)))

theorem glueVertex_comm (g : step.LayerArrows A B) (hv : step.VerticalComm g)
    {i j : (cubeShape.{u} (n + 1)).Vertex} (h : (cubeShape.{u} (n + 1)).specified i j) (x) :
    step.glueVertex g j ((D.W.asSystem hμ A).edge h x) =
      (D.W.asSystem hν B).edge h (step.glueVertex g i x) := by
  obtain ⟨b₁, s, rfl⟩ := step.exists_layer_vmap i
  obtain ⟨b₂, t, rfl⟩ := step.exists_layer_vmap j
  cases b₁ <;> cases b₂
  · exact step.glueVertex_layer_edge g false (step.layer_subset h) h x
  · have hst : s.down ⊆ t.down := step.lower_subset_upper h
    have hLU : (step.lower.vmap ⟨s.down⟩).down ⊆ (step.upper.vmap ⟨s.down⟩).down := by
      rw [step.lower.face, step.upper.face]; exact Set.subset_insert ..
    have hUU : (step.upper.vmap ⟨s.down⟩).down ⊆ (step.upper.vmap ⟨t.down⟩).down := by
      rw [step.upper.face, step.upper.face]
      simp only [layerFace, ite_true]
      exact Set.insert_subset_insert (Set.image_mono hst)
    have htrA := DFunLike.congr_fun (D.edge_trans hμ A hLU hUU) x
    have htrB := DFunLike.congr_fun (D.edge_trans hν B hLU hUU)
      (step.glueVertex g (step.lower.vmap s) x)
    refine (congrArg (step.glueVertex g (step.upper.vmap t)) htrA).trans ?_
    refine Eq.trans ?_ htrB.symm
    refine (step.glueVertex_layer_edge g true hst hUU _).trans ?_
    exact congrArg ((D.faces hν B).incl hUU) (step.glueVertex_vertical g hv s.down hLU x)
  · exact (step.not_upper_subset_lower h).elim
  · exact step.glueVertex_layer_edge g true (step.layer_subset h) h x

/-- The glued arrow of the successor cube. -/
noncomputable def glue (g : step.LayerArrows A B) (hv : step.VerticalComm g) :
    SystemArrow K _ (D.W.asSystem hμ A) (D.W.asSystem hν B) where
  onVertex := step.glueVertex g
  onVertex_strong := step.glueVertex_strong g
  comm h := by
    ext x
    exact step.glueVertex_comm g hv h x

theorem glue_lower (g : step.LayerArrows A B) (hv : step.VerticalComm g) (v x) :
    step.lower.iso B v ((step.glue g hv).onVertex (step.lower.vmap v) x) =
      (g false).onVertex v (step.lower.iso A v x) := by
  exact (congrArg (step.lower.iso B v) (step.glueVertex_apply g false v x)).trans
    (Language.Equiv.apply_symm_apply _ _)

theorem glue_upper (g : step.LayerArrows A B) (hv : step.VerticalComm g) (v x) :
    step.upper.iso B v ((step.glue g hv).onVertex (step.upper.vmap v) x) =
      (g true).onVertex v (step.upper.iso A v x) := by
  exact (congrArg (step.upper.iso B v) (step.glueVertex_apply g true v x)).trans
    (Language.Equiv.apply_symm_apply _ _)

/-- A marked arrow of the axis pairs, matching the marks by position, glues to a permitted
arrow of the successor cube. -/
theorem glue_permitted (a : MarkedArrow K _ C.W p (step.axis A).pair (step.axis B).pair)
    (ha : a.markMap = (p.arity _ (step.lower.obj A)).trans (p.arity _ (step.lower.obj B)).symm)
    (hv : step.VerticalComm (fun b => match b with | false => a.onX | true => a.onY)) :
    D.W.permitted (X := A) (Y := B)
      (step.glue (fun b => match b with | false => a.onX | true => a.onY) hv) :=
  (step.arrows A B _).mpr ⟨a, ha, fun v x => (step.glue_lower _ hv v x).symm,
    fun v x => (step.glue_upper _ hv v x).symm⟩

end Increment

end CubeScheme

end
end AEC
