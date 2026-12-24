/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part8Defs
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedPresentation
public import LeanPool.AbstractElementaryCategoricity.Section9.IteratedIncrement
import LeanPool.AbstractElementaryCategoricity.Audit.FreeFromVacuous

/-! # The named singleton prescription

Lemma 10.8 supplies and identifies majority-prescribed points at each named object.
Here these levelwise statements give a stationary, tied singleton on the entire named
working scheme, including its mixed arrows. Changing the term template does not affect
the construction. -/

@[expose] public section

namespace AEC.NamedMajority

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]

local notation "P" => singleModelDataOfCategorical K

/-- Canonically ordered singleton coordinates in the universe of the models. -/
abbrev Idx := ULift.{u} (Fin 1)

/-- Fixed names and the eligible subclass on which the prescription is used. -/
structure Frame (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] where
  /-- The size of the fixed model used in the named majority construction. -/
  κ : Cardinal.{u}
  hκ : κ ∈ (singleModelDataOfCategorical K).scheme.eligible
  /-- The model containing the named initial data. -/
  G : SMObject K κ
  /-- The index type of the named tuple. -/
  η : Type u
  /-- The named occurrences in the chosen model. -/
  d : η → G.model.carrier
  /-- The eligible levels used for moving the named data to the majority scheme. -/
  T : Set Cardinal.{u}
  hT : EligibleSubclass (singleModelDataOfCategorical K).scheme.eligible T
  hη : #η < κ
  htail : ∀ μ ∈ T, κ ≤ μ
  hclosed : ∀ μ ∈ T, LamClosedLevel K μ
  /-- The order template on the one-vertex majority scheme. -/
  F : TermTemplate K oneVertexShape

namespace Frame

variable (C : Frame K)

/-- The named scheme with the caller's choice of term template. -/
noncomputable abbrev W : WorkingScheme K oneVertexShape :=
  ((P).scheme.namedWorkingScheme (hμ0 := C.hκ) C.G (fun j => C.G.occ (C.d j)) C.T C.hT
    C.hη C.htail (fun μ h => (C.hclosed μ h).1.le)).withTemplate C.F

variable {ι : Type u}

/-- The existence and nonalgebraicity part of the levelwise input from 10.8. -/
def Supply (D : MinimalData K) (τ : Cardinal.{u}) (ix : ι → C.η) : Prop :=
  ∀ μ (hμ : μ ∈ C.T) (X : C.W.Object μ hμ),
    ∃ (N : Model K.τ) (g : X.base.model.carrier ↪[K.τ] N.carrier) (b : N.carrier),
      K.Mem N ∧ Model.card N = μ ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧
      MajorityPrescribed K D.lam0 τ (fun i => (X.names (ix i)).2) g b

/-- The levelwise uniqueness input, in the strong-amalgam form of 10.8. -/
def Unique (D : MinimalData K) (τ : Cardinal.{u}) (ix : ι → C.η) : Prop :=
  ∀ μ (hμ : μ ∈ C.T) (X : C.W.Object μ hμ) (N₁ N₂ : Model K.τ)
    (g₁ : X.base.model.carrier ↪[K.τ] N₁.carrier) (g₂ : X.base.model.carrier ↪[K.τ] N₂.carrier)
    (b₁ : N₁.carrier) (b₂ : N₂.carrier),
    K.Mem N₁ → K.Mem N₂ → Model.card N₁ = μ → Model.card N₂ = μ →
    K.Strong g₁ → K.Strong g₂ →
    MajorityPrescribed K D.lam0 τ (fun i => (X.names (ix i)).2) g₁ b₁ →
    MajorityPrescribed K D.lam0 τ (fun i => (X.names (ix i)).2) g₂ b₂ →
    ∃ (N : Model K.τ) (j₁ : N₁.carrier ↪[K.τ] N.carrier) (j₂ : N₂.carrier ↪[K.τ] N.carrier),
      K.Mem N ∧ K.Strong j₁ ∧ K.Strong j₂ ∧ Model.card N = μ ∧
      j₁ b₁ = j₂ b₂ ∧ ∀ x, j₁ (g₁ x) = j₂ (g₂ x)

/-- Name the target of an underlying strong map by the images of the source names. -/
def image {μ ν : Cardinal.{u}} {hμ : μ ∈ C.T} (hν : ν ∈ C.T)
    (X : C.W.Object μ hμ) (Y : SMObject K ν) (f : SystemArrow K oneVertexShape X.base.system
      Y.system) :
    C.W.Object ν hν where
  base := Y
  names j := f.mapOcc (X.names j)
  realizes := (P).scheme.diagram_trans C.G X.base Y _ _ _ X.realizes
    ((P).scheme.diagram_preserved (hμ := C.hT.1 hμ) (hν := C.hT.1 hν) X.base Y f trivial X.names
      (C.hη.trans_le (C.htail μ hμ)) (C.hη.trans_le (C.htail ν hν)))

/-- Code the actual model `B`, its base map `g`, and its point `b` in the named scheme.
The host chart is `SMObject.ofModelEquiv B hB hc`; the inclusion is that chart after `g`. -/
noncomputable def tuple {μ : Cardinal.{u}} (hμ : μ ∈ C.T) (X : C.W.Object μ hμ)
    (B : Model K.τ) (hB : K.Mem B) (hc : Model.card B = μ)
    (g : X.base.model.carrier ↪[K.τ] B.carrier) (hg : K.Strong g) (b : B.carrier) :
    TupleOver K oneVertexShape C.W hμ X :=
  let Y := SMObject.ofModel B hB hc
  let e := SMObject.ofModelEquiv B hB hc
  let f : SystemArrow K oneVertexShape X.base.system Y.system :=
    oneVertexArrow (e.toEmbedding.comp g) (K.strong_trans _ _ hg (strong_of_equiv K e hB))
  ⟨μ, hμ, C.image hμ X Y f, f, ⟨trivial, fun _ => rfl⟩, Idx, fun _ => Y.occ (e b)⟩

private def forget {μ : Cardinal.{u}} {hμ : μ ∈ C.T} {X : C.W.Object μ hμ}
    (t : TupleOver K oneVertexShape C.W hμ X) :
    TupleOver K oneVertexShape (P).scheme (C.hT.1 hμ) X.base :=
  ⟨t.ν, C.hT.1 t.hν, t.host.base, t.incl, trivial, t.idx, t.val⟩

/-- An unnamed amalgam can be enlarged to `T` and named from either leg: the two
choices agree because the legs commute on the base, which contains all the names. -/
private theorem reflect {μ : Cardinal.{u}} {hμ : μ ∈ C.T} {X : C.W.Object μ hμ}
    {a b : TupleOver K oneVertexShape C.W hμ X} {α : Type u} (ea : a.idx ≃ α) (eb : b.idx ≃ α)
    (h : SameGaloisType (C.forget a) (C.forget b) ea eb) : SameGaloisType a b ea eb := by
  obtain ⟨ρ, hρ, Z, i, j, _, _, comm, vals⟩ := h
  obtain ⟨l, hlt, hl⟩ := C.hT.2.1 (Order.succ ρ)
  obtain ⟨Z', k, _⟩ := (P).scheme.liftBase (P).isWorkingPackage hρ (C.hT.1 hl)
    ((Order.lt_succ ρ).trans_le hlt) Z
  let i' := i.comp k
  let j' := j.comp k
  let H := C.image hl a.host Z' i'
  refine ⟨l, hl, H, i', j', ⟨trivial, fun _ => rfl⟩, ⟨trivial, ?_⟩, ?_, ?_⟩
  · intro s
    change i'.mapOcc (a.host.names s) = j'.mapOcc (b.host.names s)
    rw [a.incl_arrow.2 s, b.incl_arrow.2 s]
    exact congrArg k.mapOcc <| congrArg (fun (v : _ ↪[K.τ] _) =>
      (⟨(X.names s).1, v (X.names s).2⟩ : Occurrence K oneVertexShape Z.system))
        (comm (X.names s).1)
  · intro v
    ext x
    exact congrArg (k.onVertex v) (DFunLike.congr_fun (comm v) x)
  · exact fun s => congrArg k.mapOcc (vals s)

private noncomputable def raw {μ ν : Cardinal.{u}} {hμ : μ ∈ (P).eligible} (hν : ν ∈ (P).eligible)
    (X : SMObject K μ) (B : Model K.τ) (hB : K.Mem B) (hc : Model.card B = ν)
    (g : X.model.carrier ↪[K.τ] B.carrier) (hg : K.Strong g) (b : B.carrier) :
    TupleOver K oneVertexShape (P).scheme hμ X :=
  let Y := SMObject.ofModel B hB hc
  let e := SMObject.ofModelEquiv B hB hc
  ⟨ν, hν, Y, oneVertexArrow (e.toEmbedding.comp g) (K.strong_trans _ _ hg (strong_of_equiv K e hB)),
    trivial, Idx, fun _ => Y.occ (e b)⟩

/-- Transport an actual amalgam across the three coding charts. -/
private theorem raw_amalgam {μ ν₁ ν₂ ρ : Cardinal.{u}} {hμ : μ ∈ (P).eligible}
    {hν₁ : ν₁ ∈ (P).eligible} {hν₂ : ν₂ ∈ (P).eligible} {X : SMObject K μ}
    {B₁ B₂ : Model K.τ} {h₁ : K.Mem B₁} {h₂ : K.Mem B₂}
    {hc₁ : Model.card B₁ = ν₁} {hc₂ : Model.card B₂ = ν₂}
    {g₁ : X.model.carrier ↪[K.τ] B₁.carrier} {g₂ : X.model.carrier ↪[K.τ] B₂.carrier}
    {hg₁ : K.Strong g₁} {hg₂ : K.Strong g₂} {b₁ : B₁.carrier} {b₂ : B₂.carrier}
    (hρ : ρ ∈ (P).eligible) (N : Model K.τ) (hN : K.Mem N) (hc : Model.card N = ρ)
    (j₁ : B₁.carrier ↪[K.τ] N.carrier) (j₂ : B₂.carrier ↪[K.τ] N.carrier)
    (hj₁ : K.Strong j₁) (hj₂ : K.Strong j₂)
    (hv : j₁ b₁ = j₂ b₂) (hx : ∀ x, j₁ (g₁ x) = j₂ (g₂ x)) :
    SameGaloisType (raw (hμ := hμ) hν₁ X B₁ h₁ hc₁ g₁ hg₁ b₁)
      (raw hν₂ X B₂ h₂ hc₂ g₂ hg₂ b₂) (Equiv.refl Idx) (Equiv.refl Idx) := by
  let c := SMObject.ofModelEquiv N hN hc
  let c₁ := SMObject.ofModelEquiv B₁ h₁ hc₁
  let c₂ := SMObject.ofModelEquiv B₂ h₂ hc₂
  have hs := strong_of_equiv K c hN
  let push {B : Model K.τ} (hB : K.Mem B) {ν} (hcB : Model.card B = ν)
      (j : B.carrier ↪[K.τ] N.carrier) (hj : K.Strong j) :
      SystemArrow K oneVertexShape (SMObject.ofModel B hB hcB).system (SMObject.ofModel N hN
        hc).system :=
    let e := SMObject.ofModelEquiv B hB hcB
    oneVertexArrow (c.toEmbedding.comp (j.comp e.symm.toEmbedding))
      (K.strong_trans _ _ (K.strong_trans _ _ (strong_of_equiv K e.symm (SMObject.ofModel B hB
        hcB).mem)
        hj) hs)
  refine ⟨ρ, hρ, SMObject.ofModel N hN hc, push h₁ hc₁ j₁ hj₁, push h₂ hc₂ j₂ hj₂,
    trivial, trivial, ?_, ?_⟩
  · intro v
    ext x
    change c (j₁ (c₁.symm (c₁ (g₁ x)))) = c (j₂ (c₂.symm (c₂ (g₂ x))))
    simp only [Language.Equiv.symm_apply_apply]
    exact congrArg c (hx x)
  · intro i
    apply congrArg (SMObject.ofModel N hN hc).occ
    change c (j₁ (c₁.symm (c₁ b₁))) = c (j₂ (c₂.symm (c₂ b₂)))
    simp only [Language.Equiv.symm_apply_apply, hv]

variable {D : MinimalData K} {τ : Cardinal.{u}} {ix : ι → C.η}

/-- Restrict the large host to a section of size `μ` containing the base image and
the point. Apply levelwise uniqueness there, then compose *unnamed* Galois types. -/
private theorem raw_mixed (hD0 : D.LamClosed) (hbase : D.lam0 ≤ C.κ)
    (unique : C.Unique D τ ix) {μ ν : Cardinal.{u}} {hμ : μ ∈ C.T} {hν : ν ∈ C.T}
    (X : C.W.Object μ hμ) {N₁ N₂ : Model K.τ} {h₁ : K.Mem N₁} {h₂ : K.Mem N₂}
    {hc₁ : Model.card N₁ = μ} {hc₂ : Model.card N₂ = ν}
    {g₁ : X.base.model.carrier ↪[K.τ] N₁.carrier} {g₂ : X.base.model.carrier ↪[K.τ] N₂.carrier}
    {hg₁ : K.Strong g₁} {hg₂ : K.Strong g₂} {b₁ : N₁.carrier} {b₂ : N₂.carrier}
    (hp₁ : MajorityPrescribed K D.lam0 τ (fun i => (X.names (ix i)).2) g₁ b₁)
    (hp₂ : MajorityPrescribed K D.lam0 τ (fun i => (X.names (ix i)).2) g₂ b₂) :
    SameGaloisType (raw (hμ := C.hT.1 hμ) (C.hT.1 hμ) X.base N₁ h₁ hc₁ g₁ hg₁ b₁)
      (raw (C.hT.1 hν) X.base N₂ h₂ hc₂ g₂ hg₂ b₂) (Equiv.refl Idx) (Equiv.refl Idx) := by
  have cl := C.hclosed μ hμ
  have hμN₂ : μ ≤ Model.card N₂ := X.base.card ▸ Cardinal.mk_le_of_injective g₂.injective
  have hsz : #(Set.range g₂ ∪ {b₂} : Set N₂.carrier) ≤ μ := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le cl.1.le
      (Cardinal.mk_range_le.trans X.base.card.le) ?_)
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_le_aleph0.trans cl.1.le
  obtain ⟨S, j, hS, hj, hcS, cov⟩ := exists_strong_hull_exact_card K μ cl.closedLevel.ls_lt.le
    cl.1.le N₂ h₂ hμN₂ _ hsz
  have cover : ∀ x, ∃ y, j y = g₂ x := fun x => cov _ (Or.inl ⟨x, rfl⟩)
  let k := factorEmbedding g₂ j cover
  have hk : K.Strong k := strongFactorEmbedding g₂ j hg₂ hj cover
  obtain ⟨b, hb⟩ := cov b₂ (Or.inr rfl)
  have hμ₀ := hbase.trans (C.htail μ hμ)
  have hp : MajorityPrescribed K D.lam0 τ (fun i => (X.names (ix i)).2) k b := by
    apply (MajorityPrescribed.map_iff hD0 j hj hS h₂ (hcS ▸ hμ₀) (hμ₀.trans hμN₂)).mp
    exact (show j.comp k = g₂ from factorEmbedding_comp g₂ j cover).symm ▸ hb.symm ▸ hp₂
  obtain ⟨N, j₁, jS, hN, hj₁, hjS, hcN, hv, hx⟩ :=
    unique μ hμ X N₁ S g₁ k b₁ b h₁ hS hc₁ hcS hg₁ hk hp₁ hp
  let a := raw (hμ := C.hT.1 hμ) (C.hT.1 hμ) X.base N₁ h₁ hc₁ g₁ hg₁ b₁
  let s := raw (hμ := C.hT.1 hμ) (C.hT.1 hμ) X.base S hS hcS k hk b
  let z := raw (hμ := C.hT.1 hμ) (C.hT.1 hν) X.base N₂ h₂ hc₂ g₂ hg₂ b₂
  have h₁S : SameGaloisType a s (Equiv.refl Idx) (Equiv.refl Idx) :=
    raw_amalgam (C.hT.1 hμ) N hN hcN j₁ jS hj₁ hjS hv hx
  have hS₂ : SameGaloisType s z (Equiv.refl Idx) (Equiv.refl Idx) :=
    raw_amalgam (C.hT.1 hν) N₂ h₂ hc₂ j (Language.Embedding.refl _ _) hj (K.strong_refl _ h₂)
      hb (factorEmbedding_apply g₂ j cover)
  exact infra_612_galois_trans_cross_level_left_base h₁S hS₂ ℵ₀ le_rfl cl.1
    (Cardinal.mk_le_aleph0 (α := Idx)) (cl.2.2.1 ℵ₀ le_rfl cl.1).1 rfl rfl

omit [CategoricalUnbounded K] in
/-- A moved query admits *some* arrow carrying it entry by entry: take a small section
through the query and use homogeneity at the source level. Restriction along that arrow
compares the two joint diagrams, even if the original arrow did not carry the query. -/
private theorem tied_of_along {S : SystemShape.{u}} {W : WorkingScheme K S}
    (v : S.Vertex) (down : HasMixedDownward W) {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {X : W.Object μ hμ} {Y : W.Object ν hν}
    {a : TupleOver K S W hμ X} {b : TupleOver K S W hν Y} (e : a.idx ≃ b.idx)
    (ha : a.ν = μ) (hb : b.ν = ν) (hidx : #a.idx < μ)
    (along : ∀ (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
      (hg : W.permitted X Y g), SameGaloisType a (b.restrict g hg) e (Equiv.refl _))
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) :
    General.IsTiedFreeMixed f a b e := by
  intro seq β Z Z0 hlen _ hβ move
  have hμν : μ ≤ ν := by
    rw [← W.vertex_card hμ X v, ← W.vertex_card hν Y v]
    exact Cardinal.mk_le_of_injective (f.onVertex v).injective
  have hne : Nonempty seq.κIndex := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact (zero_le.trans_lt hlen).ne'
  obtain ⟨i⟩ := hne
  have d : W.DiagramEq X Y Z0 Z :=
    W.diagramEq_precomp X Y _ _ Sum.inr Sum.inr_injective (move i)
  obtain ⟨U, j, hj, cover⟩ := down.downward hν hμ Y β Z hμν hβ.le
  choose V hV using cover
  have dj := W.diagram_preserved U Y j hj V hβ (hβ.trans_le hμν)
  have dU : W.DiagramEq U Y V Z := (funext hV) ▸ dj
  obtain ⟨k, hk, hmatch⟩ := (W.diagram_iso X U Z0 V hβ).mp
    (W.diagram_trans X Y U _ _ _ d (W.diagram_symm U Y _ _ dU))
  let g := k.comp j
  have hg := W.comp k j (W.structural_iso X U k hk) hj
  have hz (s) : Z s = g.mapOcc (Z0 s) := (hV s).trans (congrArg j.mapOcc (hmatch s))
  have H := (along g hg).symm.unswap_refl.symm
  have hs := WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite μ hμ) hidx hβ
  have J := infra_79s_diagramEq_of_sameGalois H Z0 (hs.trans_le ha.ge)
    ((hs.trans_le hμν).trans_le hb.ge)
  refine infra_79s_dEq_transport J (Equiv.refl _) (by rintro (s | t) <;> rfl) ?_
  rintro (s | t)
  · rfl
  · exact congrArg b.incl.mapOcc (hz t)

/-- The bundled output retains a concrete representative for every prescribed realization. -/
structure Result (D : MinimalData K) (τ : Cardinal.{u}) (ix : ι → C.η) where
  /-- The stationary prescription assigned to the resulting named scheme. -/
  p : StationaryPrescription K oneVertexShape C.W
  one : p.n = 1
  commutes : p.CommutesWithIso
  tied : p.TiedAlongGeneral
  fresh : p.AddsNewEntry
  compare : ∀ μ (hμ : μ ∈ C.T) (X : C.W.Object μ hμ)
    (B : Model K.τ) (hB : K.Mem B) (hc : Model.card B = μ)
    (g : X.base.model.carrier ↪[K.τ] B.carrier) (hg : K.Strong g) (b : B.carrier),
    MajorityPrescribed K D.lam0 τ (fun i => (X.names (ix i)).2) g b →
    SameGaloisType (p.assign hμ X) (C.tuple hμ X B hB hc g hg b)
      ((p.arity hμ X).trans ((finCongr one).trans Equiv.ulift.symm)) (Equiv.refl Idx)

/-- The two levelwise clauses of 10.8 yield the named stationary prescription. -/
theorem exists_result (hW : IsWorkingPackage C.W) (hD0 : D.LamClosed) (hbase : D.lam0 ≤ C.κ)
    (supply : C.Supply D τ ix) (unique : C.Unique D τ ix) : Nonempty (C.Result D τ ix) := by
  classical
  choose N g b hN hc hg outside hp using supply
  let a {μ} (hμ : μ ∈ C.T) (X : C.W.Object μ hμ) :=
    C.tuple hμ X (N μ hμ X) (hN μ hμ X) (hc μ hμ X) (g μ hμ X) (hg μ hμ X) (b μ hμ X)
  have along {μ ν} {hμ : μ ∈ C.T} {hν : ν ∈ C.T} (X : C.W.Object μ hμ) (Y : C.W.Object ν hν)
      (f : SystemArrow K oneVertexShape (C.W.asSystem hμ X) (C.W.asSystem hν Y))
      (hf : C.W.permitted X Y f) :
      SameGaloisType (a hμ X) ((a hν Y).restrict f hf) (Equiv.refl Idx) (Equiv.refl Idx) := by
    let m := f.onVertex PUnit.unit
    have hn (i) : m (X.names (ix i)).2 = (Y.names (ix i)).2 :=
      congrArg Y.base.val (hf.2 (ix i)).symm
    have hp₂ := MajorityPrescribed.comp m hn (hp ν hν Y)
    apply C.reflect
    exact C.raw_mixed hD0 hbase unique X (hν := hν) (hc₁ := hc μ hμ X) (hc₂ := hc ν hν Y)
      (hg₁ := hg μ hμ X) (hg₂ := K.strong_trans _ _ (f.onVertex_strong _) (hg ν hν Y))
      (hp μ hμ X) hp₂
  let p : StationaryPrescription K oneVertexShape C.W :=
    { n := 1
      assign := a
      arity := fun _ _ => Equiv.ulift
      assign_level := fun _ _ => rfl
      along := fun {μ ν hμ hν X Y} f hf =>
        ⟨Equiv.refl Idx, (Audit.isFreeLift_iff_sameGaloisType_restrict _ _ f hf _).2 (along X Y f
          hf)⟩ }
  refine ⟨⟨p, rfl, fun X Y f hf _ => along X Y f hf, ?_, ?_, ?_⟩⟩
  · intro μ ν hμ hν X Y f hf
    refine ⟨along X Y f hf, ?_⟩
    exact tied_of_along PUnit.unit hW.2.1 (Equiv.refl Idx) (a := a hμ X) (b := a hν Y) rfl rfl
      ((Cardinal.lt_aleph0_of_finite Idx).trans_le (C.W.eligible_infinite μ hμ)) (along X Y) f
  · intro μ hμ X
    refine ⟨⟨0⟩, ?_⟩
    rintro ⟨x, hx⟩
    let e := SMObject.ofModelEquiv (N μ hμ X) (hN μ hμ X) (hc μ hμ X)
    exact outside μ hμ X x.2 (e.injective (congrArg (a hμ X).host.base.val hx))
  · intro μ hμ X B hB hcB gB hgB bB hpB
    obtain ⟨M, j, jB, hM, hj, hjB, hcM, hv, hx⟩ :=
      unique μ hμ X _ B _ gB _ bB (hN μ hμ X) hB (hc μ hμ X) hcB (hg μ hμ X) hgB (hp μ hμ X) hpB
    apply C.reflect
    exact raw_amalgam (hg₁ := hg μ hμ X) (hg₂ := hgB) (C.hT.1 hμ) M hM hcM j jB hj hjB hv hx

/-- Choose the named prescription together with its comparison, stationarity and freshness. -/
noncomputable def build (hW : IsWorkingPackage C.W) (hD0 : D.LamClosed) (hbase : D.lam0 ≤ C.κ)
    (supply : C.Supply D τ ix) (unique : C.Unique D τ ix) : C.Result D τ ix :=
  Classical.choice (C.exists_result hW hD0 hbase supply unique)

end Frame
end AEC.NamedMajority
