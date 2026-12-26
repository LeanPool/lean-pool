/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence
public import LeanPool.AbstractElementaryCategoricity.Section4.Prop43BAF

/-!
# Partial matches for Proposition 7.5(2)

A forth step extends a matched bounded list by new points of the first all-dominated
object. A back step extends it by new points of the second.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Extend a matched bounded list by a bounded list from the first object. -/
def ForthStep (W : WorkingScheme K S) (T : Set Cardinal.{u})
    (hT : EligibleSubclass W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T)
    {X Y Y₂ : W.Object μ (hT.1 hμ)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (_hAll : AllDominated incl hincl bIdx b)
    (_hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (_hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
    #ι < μ → #κ < μ →
    SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
    ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _)

/-- Extend a matched bounded list by a bounded list from the second object. -/
def BackStep (W : WorkingScheme K S) (T : Set Cardinal.{u})
    (hT : EligibleSubclass W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T)
    {X Y Y₂ : W.Object μ (hT.1 hμ)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (_hb : #bIdx < μ)
    (_hAll : AllDominated incl hincl bIdx b)
    (_hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (_hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
    #ι < μ → #κ < μ →
    SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
    ∃ e : κ → Occurrence K S (W.asSystem _ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _)

/-- An increasing chain of partial matches, one relation per vertex, covering both objects,
the base arrow, and the bounded data. -/
structure CoveredChain (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)) where
  /-- The increasing sequence of graphs used to compare the two models at each vertex. -/
  R : (v : S.Vertex) → ℕ →
    Set (((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier)
  mono : ∀ v n, R v n ⊆ R v (n + 1)
  cd : ∀ v n, CommonDomain K.τ (R v n)
  tot : ∀ v (y : ((W.asSystem hμ Y).obj v).carrier), ∃ n z, (y, z) ∈ R v n
  surj : ∀ v (z : ((W.asSystem hμ Y₂).obj v).carrier), ∃ n y, (y, z) ∈ R v n
  base : ∀ v (x : ((W.asSystem hμ X).obj v).carrier), ∃ n,
    (incl.onVertex v x, incl₂.onVertex v x) ∈ R v n
  mark : ∀ i, ∃ (h : (b i).1 = (b₂ i).1) (n : ℕ),
    ((b i).2,
      cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) h.symm) (b₂ i).2) ∈
      R (b i).1 n
  /-- A matched pair is eventually matched after every specified arrow. -/
  intertwine : ∀ {i j} (h : S.specified i j)
    (x : ((W.asSystem hμ Y).obj i).carrier)
    (y : ((W.asSystem hμ Y₂).obj i).carrier),
    (∃ n, (x, y) ∈ R i n) →
    ∃ n, ((W.asSystem hμ Y).edge h x, (W.asSystem hμ Y₂).edge h y) ∈ R j n

/-- Pairs identified by two embeddings into one structure are a common-domain match. -/
theorem commonDomain_of_identified {L : Tau.{u}} {X Y T : Type u}
    [L.Structure X] [L.Structure Y] [L.Structure T]
    (f : X ↪[L] T) (g : Y ↪[L] T) {ι : Type u}
    (xs : ι → X) (ys : ι → Y) (h : ∀ i, f (xs i) = g (ys i)) :
    CommonDomain L (Set.range fun i => (xs i, ys i)) := by
  classical
  let sX := Language.Substructure.closure L (Set.range xs)
  let sY := Language.Substructure.closure L (Set.range ys)
  have him : (f '' Set.range xs) = (g '' Set.range ys) := by
    ext t
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨ys i, ⟨i, rfl⟩, (h i).symm⟩
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨xs i, ⟨i, rfl⟩, h i⟩
  have hsub : sX.map f.toHom = sY.map g.toHom := by
    simpa [sX, sY, Language.Substructure.map_closure] using congrArg
      (Language.Substructure.closure L) him
  let eX := f.substructureEquivMap sX
  let eY := g.substructureEquivMap sY
  have hle : sX.map f.toHom ≤ sY.map g.toHom := le_of_eq hsub
  let across : (sX.map f.toHom) ↪[L] (sY.map g.toHom) :=
    Language.Substructure.inclusion hle
  let e : sX ↪[L] sY :=
    eY.symm.toEmbedding.comp (across.comp eX.toEmbedding)
  refine ⟨sX, inferInstance, sX.subtype, sY.subtype.comp e, ?_⟩
  intro p hp
  rcases hp with ⟨i, rfl⟩
  have hx : xs i ∈ sX := Language.Substructure.subset_closure ⟨i, rfl⟩
  have hy : ys i ∈ sY := Language.Substructure.subset_closure ⟨i, rfl⟩
  refine ⟨⟨xs i, hx⟩, rfl, ?_⟩
  have himage : (eY ⟨ys i, hy⟩ : T) = (eX ⟨xs i, hx⟩ : T) := by
    rw [Language.Embedding.substructureEquivMap_apply,
      Language.Embedding.substructureEquivMap_apply, h]
  have hmem : eY ⟨ys i, hy⟩ = across (eX ⟨xs i, hx⟩) := by
    apply Subtype.ext
    have hfun := congrFun (Language.Substructure.coe_inclusion hle) (eX ⟨xs i, hx⟩)
    have hval : ((Set.inclusion hle (eX ⟨xs i, hx⟩)) : T) = (eX ⟨xs i, hx⟩ : T) := rfl
    calc (eY ⟨ys i, hy⟩ : T)
        = (eX ⟨xs i, hx⟩ : T) := himage
      _ = ((Set.inclusion hle (eX ⟨xs i, hx⟩)) : T) := hval.symm
      _ = (across (eX ⟨xs i, hx⟩) : T) := congrArg Subtype.val hfun.symm
  have hback : e ⟨xs i, hx⟩ = ⟨ys i, hy⟩ := by
    apply eY.injective
    change eY (eY.symm (across (eX ⟨xs i, hx⟩))) = eY ⟨ys i, hy⟩
    rw [Language.Equiv.apply_symm_apply, hmem]
  simp only [Language.Embedding.comp_apply, Language.Substructure.subtype_apply]
  rw [hback]

/-- Matched occurrences of one Galois type sit at the same vertex. -/
theorem sameGalois_vertex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {ι : Type u}
    (xs : ι → Occurrence K S (W.asSystem hμ Y))
    (ys : ι → Occurrence K S (W.asSystem hμ Y₂))
    (h : SameGaloisType (asTuple incl hincl xs) (asTuple incl₂ hincl₂ ys)
      (Equiv.refl ι) (Equiv.refl ι))
    (i : ι) : (xs i).1 = (ys i).1 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hval⟩
  exact (Sigma.ext_iff.mp (hval i)).1

/-- At each vertex, the pairs of a Galois match are a common-domain relation. -/
theorem sameGalois_vertex_commonDomain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {ι : Type u}
    (xs : ι → Occurrence K S (W.asSystem hμ Y))
    (ys : ι → Occurrence K S (W.asSystem hμ Y₂))
    (h : SameGaloisType (asTuple incl hincl xs) (asTuple incl₂ hincl₂ ys)
      (Equiv.refl ι) (Equiv.refl ι))
    (v : S.Vertex) :
    CommonDomain K.τ
      (Set.range fun i : {k : ι // (xs k).1 = v} =>
        (cast (congrArg (fun w => ((W.asSystem hμ Y).obj w).carrier) i.property) (xs i.val).2,
         cast (congrArg (fun w => ((W.asSystem hμ Y₂).obj w).carrier)
            ((sameGalois_vertex incl hincl incl₂ hincl₂ xs ys h i.val).symm.trans i.property))
          (ys i.val).2)) := by
  classical
  have hG := h
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  apply commonDomain_of_identified (f1.onVertex v) (f2.onVertex v)
  intro i
  have hv := hval i.val
  obtain ⟨hv1, hv2⟩ := Sigma.ext_iff.mp hv
  have castL (w : S.Vertex) (hw : w = v)
      (x : ((W.asSystem hμ Y).obj w).carrier) :
      (f1.onVertex v)
          (cast (congrArg (fun u => ((W.asSystem hμ Y).obj u).carrier) hw) x) =
        cast (congrArg (fun u => ((W.asSystem hρ top).obj u).carrier) hw)
          ((f1.onVertex w) x) := by
    cases hw
    rfl
  have castR (w : S.Vertex) (hw : w = v)
      (x : ((W.asSystem hμ Y₂).obj w).carrier) :
      (f2.onVertex v)
          (cast (congrArg (fun u => ((W.asSystem hμ Y₂).obj u).carrier) hw) x) =
        cast (congrArg (fun u => ((W.asSystem hρ top).obj u).carrier) hw)
          ((f2.onVertex w) x) := by
    cases hw
    rfl
  have hys : (ys i.val).1 = v :=
    (sameGalois_vertex incl hincl incl₂ hincl₂ xs ys hG i.val).symm.trans i.property
  have hL := castL (xs i.val).1 i.property (xs i.val).2
  have hR := castR (ys i.val).1 hys (ys i.val).2
  have htop : cast (congrArg (fun u => ((W.asSystem hρ top).obj u).carrier) i.property)
        ((f1.onVertex (xs i.val).1) (xs i.val).2) =
      cast (congrArg (fun u => ((W.asSystem hρ top).obj u).carrier) hys)
        ((f2.onVertex (ys i.val).1) (ys i.val).2) := by
    apply eq_of_heq
    exact (cast_heq _ _).trans (hv2.trans (cast_heq _ _).symm)
  exact hL.trans (htop.trans hR.symm)

/-- One Galois-matched list at each finite stage. Forth and back build it; the covered chain
reads the common domain, the exhaustion, and the one-step arrow images off it. -/
structure MatchSchedule (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)) where
  /-- The coordinate type of the matching row at a given round. -/
  γ : ℕ → Type u
  /-- The row chosen in the first system. -/
  c : ∀ n, γ n → Occurrence K S (W.asSystem hμ Y)
  /-- The corresponding row chosen in the second system. -/
  c₂ : ∀ n, γ n → Occurrence K S (W.asSystem hμ Y₂)
  preserve : ∀ n (k : bIdx ⊕ γ n), ∃ k',
    seqJoint b (c (n + 1)) k' = seqJoint b (c n) k ∧
    seqJoint b₂ (c₂ (n + 1)) k' = seqJoint b₂ (c₂ n) k
  gal : ∀ n, SameGaloisType
    (asTuple incl hincl (seqJoint b (c n)))
    (asTuple incl₂ hincl₂ (seqJoint b₂ (c₂ n)))
    (Equiv.refl _) (Equiv.refl _)
  coverY : ∀ o : Occurrence K S (W.asSystem hμ Y), ∃ n k, seqJoint b (c n) k = o
  coverY₂ : ∀ o : Occurrence K S (W.asSystem hμ Y₂), ∃ n k, seqJoint b₂ (c₂ n) k = o
  coverX : ∀ v (x : ((W.asSystem hμ X).obj v).carrier), ∃ n k,
    seqJoint b (c n) k = ⟨v, incl.onVertex v x⟩ ∧
    seqJoint b₂ (c₂ n) k = ⟨v, incl₂.onVertex v x⟩
  edge : ∀ n (k : bIdx ⊕ γ n) {i j} (hs : S.specified i j)
    (hk : (seqJoint b (c n) k).1 = i),
    ∃ k',
      seqJoint b (c (n + 1)) k' =
        ⟨j, (W.asSystem hμ Y).edge hs
          (cast (congrArg (fun w => ((W.asSystem hμ Y).obj w).carrier) hk)
            (seqJoint b (c n) k).2)⟩ ∧
      seqJoint b₂ (c₂ (n + 1)) k' =
        ⟨j, (W.asSystem hμ Y₂).edge hs
          (cast (congrArg (fun w => ((W.asSystem hμ Y₂).obj w).carrier)
              ((sameGalois_vertex incl hincl incl₂ hincl₂
                (seqJoint b (c n)) (seqJoint b₂ (c₂ n)) (gal n) k).symm.trans hk))
            (seqJoint b₂ (c₂ n) k).2)⟩

/-- The pairs at one vertex of one stage. -/
def MatchSchedule.pairs {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    {incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {hincl : W.permitted (X := X) (Y := Y) incl}
    {incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂)}
    {hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂}
    {bIdx : Type u}
    {b : bIdx → Occurrence K S (W.asSystem hμ Y)}
    {b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)}
    (M : MatchSchedule W incl hincl incl₂ hincl₂ b b₂)
    (v : S.Vertex) (n : ℕ) :
    Set (((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier) :=
  Set.range fun i : {k : bIdx ⊕ M.γ n // (seqJoint b (M.c n) k).1 = v} =>
    (cast (congrArg (fun w => ((W.asSystem hμ Y).obj w).carrier) i.property)
        (seqJoint b (M.c n) i.val).2,
     cast (congrArg (fun w => ((W.asSystem hμ Y₂).obj w).carrier)
        ((sameGalois_vertex incl hincl incl₂ hincl₂
          (seqJoint b (M.c n)) (seqJoint b₂ (M.c₂ n)) (M.gal n) i.val).symm.trans i.property))
        (seqJoint b₂ (M.c₂ n) i.val).2)

/-- Turn the compatible matches into a covered chain of comparison graphs. -/
noncomputable def MatchSchedule.toCoveredChain {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    {incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {hincl : W.permitted (X := X) (Y := Y) incl}
    {incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂)}
    {hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂}
    {bIdx : Type u}
    {b : bIdx → Occurrence K S (W.asSystem hμ Y)}
    {b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂)}
    (M : MatchSchedule W incl hincl incl₂ hincl₂ b b₂) :
    CoveredChain W incl incl₂ b b₂ where
  R := M.pairs
  mono := by
    intro v n p hp
    rcases hp with ⟨i, rfl⟩
    obtain ⟨k', hk, hk₂⟩ := M.preserve n i.val
    have hv' : (seqJoint b (M.c (n + 1)) k').1 = v := by
      rw [hk]; exact i.property
    refine ⟨⟨k', hv'⟩, ?_⟩
    apply Prod.ext
    · obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp hk
      apply eq_of_heq
      exact (cast_heq _ _).trans (h2.trans (cast_heq _ _).symm)
    · obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp hk₂
      apply eq_of_heq
      exact (cast_heq _ _).trans (h2.trans (cast_heq _ _).symm)
  cd := fun v n =>
    sameGalois_vertex_commonDomain incl hincl incl₂ hincl₂
      (seqJoint b (M.c n)) (seqJoint b₂ (M.c₂ n)) (M.gal n) v
  tot := by
    intro v y
    obtain ⟨n, k, hk⟩ := M.coverY ⟨v, y⟩
    obtain ⟨hv, he⟩ := Sigma.ext_iff.mp hk
    refine ⟨n, cast (congrArg (fun w => ((W.asSystem hμ Y₂).obj w).carrier)
        ((sameGalois_vertex incl hincl incl₂ hincl₂ _ _ (M.gal n) k).symm.trans hv))
        (seqJoint b₂ (M.c₂ n) k).2,
      ⟨⟨k, hv⟩, ?_⟩⟩
    apply Prod.ext
    · apply eq_of_heq
      exact (cast_heq _ _).trans he
    · rfl
  surj := by
    intro v z
    obtain ⟨n, k, hk⟩ := M.coverY₂ ⟨v, z⟩
    have hv : (seqJoint b (M.c n) k).1 = v := by
      rw [sameGalois_vertex incl hincl incl₂ hincl₂ _ _ (M.gal n) k]
      exact (Sigma.ext_iff.mp hk).1
    obtain ⟨hv2, he⟩ := Sigma.ext_iff.mp hk
    refine ⟨n,
      cast (congrArg (fun w => ((W.asSystem hμ Y).obj w).carrier) hv)
        (seqJoint b (M.c n) k).2,
      ⟨⟨k, hv⟩, ?_⟩⟩
    apply Prod.ext
    · rfl
    · apply eq_of_heq
      exact (cast_heq _ _).trans he
  base := by
    intro v x
    obtain ⟨n, k, hk, hk₂⟩ := M.coverX v x
    have hv : (seqJoint b (M.c n) k).1 = v := by
      rw [hk]
    refine ⟨n, ⟨⟨k, hv⟩, ?_⟩⟩
    apply Prod.ext
    · obtain ⟨_, he⟩ := Sigma.ext_iff.mp hk
      apply eq_of_heq
      exact (cast_heq _ _).trans he
    · obtain ⟨_, he⟩ := Sigma.ext_iff.mp hk₂
      apply eq_of_heq
      exact (cast_heq _ _).trans he
  mark := by
    intro i
    have hv := sameGalois_vertex incl hincl incl₂ hincl₂
      (seqJoint b (M.c 0)) (seqJoint b₂ (M.c₂ 0)) (M.gal 0) (Sum.inl i)
    have hb : seqJoint b (M.c 0) (Sum.inl i) = b i := rfl
    have hb₂ : seqJoint b₂ (M.c₂ 0) (Sum.inl i) = b₂ i := rfl
    rw [hb, hb₂] at hv
    refine ⟨hv, 0, ⟨⟨Sum.inl i, by simp [hb]⟩, ?_⟩⟩
    apply Prod.ext
    · rfl
    · rfl
  intertwine := by
    intro i j hs x y hex
    rcases hex with ⟨n, hn⟩
    rcases hn with ⟨k, hk⟩
    obtain ⟨k', hY, hY₂⟩ := M.edge n k.val hs k.property
    have hv : (seqJoint b (M.c (n + 1)) k').1 = j := by
      rw [hY]
    have hx : x =
        cast (congrArg (fun w => ((W.asSystem hμ Y).obj w).carrier) k.property)
          (seqJoint b (M.c n) k.val).2 := by
      simpa using (congrArg Prod.fst hk).symm
    have hy : y =
        cast (congrArg (fun w => ((W.asSystem hμ Y₂).obj w).carrier)
          ((sameGalois_vertex incl hincl incl₂ hincl₂
            (seqJoint b (M.c n)) (seqJoint b₂ (M.c₂ n)) (M.gal n) k.val).symm.trans k.property))
          (seqJoint b₂ (M.c₂ n) k.val).2 := by
      simpa using (congrArg Prod.snd hk).symm
    refine ⟨n + 1, ⟨⟨k', hv⟩, ?_⟩⟩
    apply Prod.ext
    · obtain ⟨_, he⟩ := Sigma.ext_iff.mp hY
      apply eq_of_heq
      exact (cast_heq _ _).trans (he.trans (heq_of_eq (congrArg ((W.asSystem hμ Y).edge hs)
        hx).symm))
    · obtain ⟨_, he⟩ := Sigma.ext_iff.mp hY₂
      apply eq_of_heq
      exact (cast_heq _ _).trans (he.trans (heq_of_eq (congrArg ((W.asSystem hμ Y₂).edge hs)
        hy).symm))

end
end AEC
