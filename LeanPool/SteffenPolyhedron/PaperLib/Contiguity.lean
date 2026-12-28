/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/Contiguity.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.SimplicialFiltration
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Simplicial Contiguity, Categorical Products, Pullbacks, and Strong Homotopy Type

Combinatorial homotopy theory for `PreAbstractSimplicialComplex` and
`PreAbstractSimplicialComplex.SimplicialMap`: active vertices, finiteness, edge adjacency,
connectedness, preimage complexes, simplicial contiguity and contiguity classes, categorical
products and pullbacks, strong homotopy equivalence, and strong collapsibility (Spanier, Kozlov,
Barmak--Minian, Fernández-Ternero et al.).

Unlike the ordered (staircase) product `PreAbstractSimplicialComplex.orderedProd` in
`TauCeti.AlgebraicTopology.SimplicialComplex.Product`—which equips both vertex types with linear
orders and restricts faces to coordinatewise chains—the **categorical product**
`PreAbstractSimplicialComplex.categoricalProd` requires no vertex ordering: a nonempty finite set
`σ` of pairs is a face of `K.categoricalProd L` iff `σ.image Prod.fst ∈ K` and
`σ.image Prod.snd ∈ L`. It is the genuine categorical product in the category of simplicial
complexes and simplicial maps, yielding coordinatewise contiguity characterizations
(`areContiguous_prodMk_iff`, `sameContiguityClass_prodMk_iff`).

## Main declarations

- `PreAbstractSimplicialComplex.vertices`, `PreAbstractSimplicialComplex.IsFinite`,
  `PreAbstractSimplicialComplex.isFinite_iff_faces_finite`, `PreAbstractSimplicialComplex.Adj`,
  `PreAbstractSimplicialComplex.IsConnected`, `PreAbstractSimplicialComplex.IsCone.isConnected`.
- `PreAbstractSimplicialComplex.SimplicialMap.const`, `PreAbstractSimplicialComplex.comap`,
  `PreAbstractSimplicialComplex.SimplicialMap.comapMap`,
  `PreAbstractSimplicialComplex.SimplicialMap.image_eq_of_eqOn`.
- `PreAbstractSimplicialComplex.AreContiguous`, `PreAbstractSimplicialComplex.SameContiguityClass`,
  `PreAbstractSimplicialComplex.sameContiguityClass_iff_eqvGen`,
  `PreAbstractSimplicialComplex.AreContiguous.of_isCone`,
  `PreAbstractSimplicialComplex.areContiguous_const_iff`,
  `PreAbstractSimplicialComplex.sameContiguityClass_const_iff`.
- `PreAbstractSimplicialComplex.categoricalProd`, `PreAbstractSimplicialComplex.SimplicialMap.fst`,
  `SimplicialMap.snd`, `SimplicialMap.prodMk`, `SimplicialMap.prodMap`, `SimplicialMap.diag`,
  `SimplicialMap.relDiag`, `SimplicialMap.prodSwap`, `PreAbstractSimplicialComplex.pullback`,
  `PreAbstractSimplicialComplex.pullbackFst`, `PreAbstractSimplicialComplex.pullbackSnd`,
  `PreAbstractSimplicialComplex.pullbackLift`, `PreAbstractSimplicialComplex.pullbackLiftOn`.
- `PreAbstractSimplicialComplex.IsStrongHomotopyEquiv`,
  `PreAbstractSimplicialComplex.SameStrongHomotopyType`,
  `PreAbstractSimplicialComplex.IsStronglyCollapsible`,
  `PreAbstractSimplicialComplex.isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex`.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

private theorem reflTransGen_symm {ι : Type*} {r : ι → ι → Prop}
    (hsym : ∀ ⦃a b⦄, r a b → r b a) {a b : ι} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (hsym hbc)

/-! ### Vertices, finiteness, edge adjacency, and connectedness -/

section VerticesAndFiniteness

variable {α β : Type*} {K L : PreAbstractSimplicialComplex α}

/-- The set of active vertices of `K`, i.e., those `v : α` with `{v} ∈ K`. -/
def vertices (K : PreAbstractSimplicialComplex α) : Set α := {v | ({v} : Finset α) ∈ K}

theorem vertices_def (K : PreAbstractSimplicialComplex α) :
    K.vertices = {v | ({v} : Finset α) ∈ K} := rfl
@[simp, grind =] theorem mem_vertices {v : α} : v ∈ K.vertices ↔ ({v} : Finset α) ∈ K := Iff.rfl
/-- Every vertex appearing in a face of `K` belongs to `K.vertices`. -/
theorem mem_vertices_of_mem {σ : Finset α} {v : α} (hσ : σ ∈ K) (hv : v ∈ σ) :
    v ∈ K.vertices := singleton_mem_of_mem hσ hv
theorem vertices_mono (h : K ≤ L) : K.vertices ⊆ L.vertices := fun _ hv ↦ h hv
@[simp] theorem vertices_bot : (⊥ : PreAbstractSimplicialComplex α).vertices = ∅ := rfl
@[simp] theorem vertices_ofVertex (v : α) : (ofVertex v).vertices = {v} := by
  ext x; simp [mem_vertices]
/-- A complex has no active vertices iff it is the empty complex `⊥`. -/
theorem vertices_eq_empty_iff : K.vertices = ∅ ↔ K = ⊥ := by
  refine ⟨fun h ↦ le_antisymm (fun σ hσ ↦ ?_) bot_le, fun h ↦ h ▸ vertices_bot⟩
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have hv' : v ∈ K.vertices := mem_vertices_of_mem hσ hv
  rw [h] at hv'; exact False.elim hv'
/-- A complex has an active vertex iff it is nonempty (`K ≠ ⊥`). -/
theorem vertices_nonempty_iff : K.vertices.Nonempty ↔ K ≠ ⊥ := by
  rw [Set.nonempty_iff_ne_empty, not_iff_not, vertices_eq_empty_iff]
/-- A simplicial map sends active vertices of its domain to active vertices of its codomain. -/
theorem SimplicialMap.map_mem_vertices [DecidableEq β] {M : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K M) {v : α} (hv : v ∈ K.vertices) : f v ∈ M.vertices := by
  simpa [mem_vertices] using f.map_face hv

/-- A pre-abstract simplicial complex is finite when its active vertex set is finite. -/
def IsFinite (K : PreAbstractSimplicialComplex α) : Prop := K.vertices.Finite

theorem isFinite_def (K : PreAbstractSimplicialComplex α) :
    K.IsFinite ↔ K.vertices.Finite := Iff.rfl
/-- A complex has finitely many active vertices iff it has finitely many faces. -/
theorem isFinite_iff_faces_finite : K.IsFinite ↔ K.faces.Finite := by
  refine ⟨fun hV ↦ hV.toFinset.powerset.finite_toSet.subset fun σ hσ ↦ ?_,
    fun hF ↦ hF.preimage (f := fun v : α ↦ ({v} : Finset α)) Finset.singleton_injective.injOn⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  exact fun v hv ↦ hV.mem_toFinset.mpr (mem_vertices_of_mem hσ hv)
theorem IsFinite.mono (h : L ≤ K) (hK : K.IsFinite) : L.IsFinite := hK.subset (vertices_mono h)
theorem isFinite_of_finite [Finite α] (K : PreAbstractSimplicialComplex α) : K.IsFinite :=
  Set.toFinite K.vertices
@[simp] theorem isFinite_bot : (⊥ : PreAbstractSimplicialComplex α).IsFinite := by
  simp [isFinite_def]

end VerticesAndFiniteness

section AdjAndConnected

variable {α β : Type*} [DecidableEq α] {K : PreAbstractSimplicialComplex α}

/-- Two vertices `u, v` are adjacent (or equal at an active vertex) in `K` when `{u, v} ∈ K`. -/
def Adj (K : PreAbstractSimplicialComplex α) (u v : α) : Prop := ({u, v} : Finset α) ∈ K

@[simp, grind =] theorem adj_iff {u v : α} : K.Adj u v ↔ ({u, v} : Finset α) ∈ K := Iff.rfl
theorem Adj.symm {u v : α} (h : K.Adj u v) : K.Adj v u := by rw [adj_iff, Finset.pair_comm]; exact h
theorem Adj.refl_of_mem_vertices {v : α} (hv : v ∈ K.vertices) : K.Adj v v := by
  simpa [adj_iff, mem_vertices] using hv
theorem Adj.left_mem_vertices {u v : α} (h : K.Adj u v) : u ∈ K.vertices :=
  mem_vertices_of_mem h (Finset.mem_insert_self u {v})
theorem Adj.right_mem_vertices {u v : α} (h : K.Adj u v) : v ∈ K.vertices :=
  h.symm.left_mem_vertices
/-- Simplicial maps preserve edge adjacency. -/
theorem SimplicialMap.map_adj [DecidableEq β] {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) {u v : α} (h : K.Adj u v) : L.Adj (f u) (f v) := by
  simpa [adj_iff, Finset.image_insert, Finset.image_singleton] using f.map_face h

/-- A complex is connected when it has an active vertex and any two active vertices are joined
by a finite edge path. -/
def IsConnected (K : PreAbstractSimplicialComplex α) : Prop :=
  K.vertices.Nonempty ∧ ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, Relation.ReflTransGen K.Adj u v

theorem isConnected_iff :
    K.IsConnected ↔
      K.vertices.Nonempty ∧
        ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, Relation.ReflTransGen K.Adj u v := Iff.rfl
theorem IsConnected.vertices_nonempty (h : K.IsConnected) : K.vertices.Nonempty := h.1
theorem IsConnected.ne_bot (h : K.IsConnected) : K ≠ ⊥ := vertices_nonempty_iff.mp h.1
/-- Every cone is connected. -/
theorem IsCone.isConnected {v : α} (h : K.IsCone v) : K.IsConnected :=
  ⟨⟨v, h.apex_mem⟩, fun _ hu _ hw ↦
    (Relation.ReflTransGen.single (Adj.symm (h.insert_mem hu))).trans
      (Relation.ReflTransGen.single (h.insert_mem hw))⟩

end AdjAndConnected

/-! ### Constant maps, preimage complexes, and agreement on active vertices -/

section MapHelpers

variable {α β γ : Type*}
variable {K K' : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
variable {P : PreAbstractSimplicialComplex γ}

/-- The constant simplicial map sending every vertex to an active vertex `v` of `L`. -/
def SimplicialMap.const [DecidableEq β] (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (v : β) (hv : ({v} : Finset β) ∈ L) :
    SimplicialMap K L where
  toFun := fun _ ↦ v
  map_face' := fun _ hσ ↦ by rw [Finset.image_const (K.isRelLowerSet_faces hσ).1]; exact hv

@[simp] theorem SimplicialMap.coe_const [DecidableEq β] (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (v : β) (hv : ({v} : Finset β) ∈ L) :
    ⇑(SimplicialMap.const K L v hv) = fun _ ↦ v := rfl
@[simp] theorem SimplicialMap.const_apply [DecidableEq β] (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (v : β) (hv : ({v} : Finset β) ∈ L) (x : α) :
    SimplicialMap.const K L v hv x = v := rfl

/-- The preimage complex `K.comap f`: a finite set `σ` is a face iff `σ.image f ∈ K`. -/
def comap [DecidableEq β] (K : PreAbstractSimplicialComplex β) (f : α → β) :
    PreAbstractSimplicialComplex α where
  faces := {σ | σ.image f ∈ K}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces hσ).1, fun _ hτσ hτ ↦
      (K.isRelLowerSet_faces hσ).2 (Finset.image_subset_image hτσ)
        (Finset.image_nonempty.mpr hτ)⟩

theorem comap_def [DecidableEq β] (K : PreAbstractSimplicialComplex β) (f : α → β) :
    (K.comap f).faces = {σ | σ.image f ∈ K} := rfl
@[simp, grind =] theorem mem_comap [DecidableEq β] {f : α → β} {σ : Finset α} :
    σ ∈ L.comap f ↔ σ.image f ∈ L := Iff.rfl
theorem comap_mono [DecidableEq β] {L₁ L₂ : PreAbstractSimplicialComplex β}
    (h : L₁ ≤ L₂) (f : α → β) : L₁.comap f ≤ L₂.comap f := fun _ hσ ↦ h hσ
@[simp] theorem comap_id [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    K.comap _root_.id = K := SetLike.ext fun _ ↦ by simp
@[simp] theorem comap_comp [DecidableEq β] [DecidableEq γ] (P : PreAbstractSimplicialComplex γ)
    (g : β → γ) (f : α → β) : (P.comap g).comap f = P.comap (g ∘ f) :=
  SetLike.ext fun _ ↦ by simp [Finset.image_image]

/-- The canonical simplicial map from a preimage complex `L.comap f` to `L`. -/
def SimplicialMap.comapMap [DecidableEq β] (L : PreAbstractSimplicialComplex β) (f : α → β) :
    SimplicialMap (L.comap f) L := ⟨f, fun _ hσ ↦ hσ⟩

@[simp] theorem SimplicialMap.coe_comapMap [DecidableEq β] (L : PreAbstractSimplicialComplex β)
    (f : α → β) : ⇑(SimplicialMap.comapMap L f) = f := rfl
@[simp] theorem SimplicialMap.comapMap_apply [DecidableEq β] (L : PreAbstractSimplicialComplex β)
    (f : α → β) (x : α) : SimplicialMap.comapMap L f x = f x := rfl

/-- Two simplicial maps agreeing on `K.vertices` have identical images on every face of `K`. -/
theorem SimplicialMap.image_eq_of_eqOn [DecidableEq β] {f g : SimplicialMap K L}
    (h : Set.EqOn f g K.vertices) {σ : Finset α} (hσ : σ ∈ K) : σ.image f = σ.image g :=
  Finset.image_congr fun _ hx ↦ h (mem_vertices_of_mem hσ hx)
/-- Vertex-set agreement of simplicial maps is preserved under composition. -/
theorem SimplicialMap.eqOn_comp [DecidableEq β] [DecidableEq γ]
    {f₁ f₂ : SimplicialMap K L} {g₁ g₂ : SimplicialMap L P}
    (hf : Set.EqOn f₁ f₂ K.vertices) (hg : Set.EqOn g₁ g₂ L.vertices) :
    Set.EqOn (g₁.comp f₁) (g₂.comp f₂) K.vertices := fun _ hv ↦ by
  simp only [SimplicialMap.comp_apply]; rw [hf hv]; exact hg (f₂.map_mem_vertices hv)
/-- Vertex-set agreement restricts to any subcomplex. -/
theorem SimplicialMap.eqOn_domainRestrict [DecidableEq β] (hK : K' ≤ K)
    {f g : SimplicialMap K L} (h : Set.EqOn f g K.vertices) :
    Set.EqOn (f.domainRestrict hK) (g.domainRestrict hK) K'.vertices := fun _ hv ↦ by
  simpa using h (vertices_mono hK hv)

end MapHelpers

/-! ### Contiguity and contiguity classes -/

section Contiguity

variable {α β γ : Type*} [DecidableEq β]
variable {K K' : PreAbstractSimplicialComplex α} {L L' : PreAbstractSimplicialComplex β}
variable {P : PreAbstractSimplicialComplex γ}

/-- Two simplicial maps `f, g : SimplicialMap K L` are **contiguous** when for every face `σ ∈ K`,
the union `σ.image f ∪ σ.image g` is a face of `L`. -/
def AreContiguous (f g : SimplicialMap K L) : Prop :=
  ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f ∪ σ.image g ∈ L

theorem areContiguous_iff {f g : SimplicialMap K L} :
    AreContiguous f g ↔ ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f ∪ σ.image g ∈ L := Iff.rfl
theorem AreContiguous.refl (f : SimplicialMap K L) : AreContiguous f f :=
  fun _ hσ ↦ by simpa using f.map_face hσ
theorem AreContiguous.symm {f g : SimplicialMap K L} (h : AreContiguous f g) :
    AreContiguous g f := fun _ hσ ↦ by rw [Finset.union_comm]; exact h hσ
theorem AreContiguous.of_eqOn {f g : SimplicialMap K L} (h : Set.EqOn f g K.vertices) :
    AreContiguous f g := fun _ hσ ↦ by
  rw [SimplicialMap.image_eq_of_eqOn h hσ, Finset.union_idempotent]; exact g.map_face hσ
theorem AreContiguous.congr_eqOn {f₁ f₂ g₁ g₂ : SimplicialMap K L}
    (hf : Set.EqOn f₁ f₂ K.vertices) (hg : Set.EqOn g₁ g₂ K.vertices)
    (h : AreContiguous f₁ g₁) : AreContiguous f₂ g₂ := fun _ hσ ↦ by
  rw [← SimplicialMap.image_eq_of_eqOn hf hσ, ← SimplicialMap.image_eq_of_eqOn hg hσ]; exact h hσ
theorem AreContiguous.comp_left [DecidableEq γ] (h : SimplicialMap L P)
    {f g : SimplicialMap K L} (hfg : AreContiguous f g) :
    AreContiguous (h.comp f) (h.comp g) := fun _ hσ ↦ by
  simpa [Finset.image_union, Finset.image_image] using h.map_face (hfg hσ)
theorem AreContiguous.comp_right [DecidableEq γ] {g₁ g₂ : SimplicialMap L P}
    (hg : AreContiguous g₁ g₂) (f : SimplicialMap K L) :
    AreContiguous (g₁.comp f) (g₂.comp f) := fun _ hσ ↦ by
  simpa [Finset.image_image] using hg (f.map_face hσ)
/-- Simultaneous composition of contiguous pairs produces a contiguous pair. -/
theorem AreContiguous.comp [DecidableEq γ] {g₁ g₂ : SimplicialMap L P}
    {f₁ f₂ : SimplicialMap K L} (hg : AreContiguous g₁ g₂) (hf : AreContiguous f₁ f₂) :
    AreContiguous (g₁.comp f₁) (g₂.comp f₂) := fun _ hσ ↦ by
  refine (P.isRelLowerSet_faces (hg (hf hσ))).2 (Finset.union_subset ?_ ?_)
    (((K.isRelLowerSet_faces hσ).1.image _).mono Finset.subset_union_left)
  · rw [SimplicialMap.coe_comp, ← Finset.image_image]
    exact (Finset.image_subset_image Finset.subset_union_left).trans Finset.subset_union_left
  · rw [SimplicialMap.coe_comp, ← Finset.image_image]
    exact (Finset.image_subset_image Finset.subset_union_right).trans Finset.subset_union_right
theorem AreContiguous.domainRestrict (hK : K' ≤ K) {f g : SimplicialMap K L}
    (h : AreContiguous f g) : AreContiguous (f.domainRestrict hK) (g.domainRestrict hK) :=
  fun _ hσ ↦ by simpa using h (hK hσ)
theorem AreContiguous.codomainExtend (hL : L ≤ L') {f g : SimplicialMap K L}
    (h : AreContiguous f g) : AreContiguous (f.codomainExtend hL) (g.codomainExtend hL) :=
  fun _ hσ ↦ by
    rw [SimplicialMap.coe_codomainExtend, SimplicialMap.coe_codomainExtend]; exact hL (h hσ)
/-- Every simplicial map into a cone with apex `v` is contiguous to the constant map at `v`. -/
theorem AreContiguous.of_isCone {v : β} (hL : L.IsCone v) (f : SimplicialMap K L) :
    AreContiguous f (SimplicialMap.const K L v hL.apex_mem) := fun _ hσ ↦ by
  rw [SimplicialMap.coe_const, Finset.image_const (K.isRelLowerSet_faces hσ).1 v,
    Finset.union_singleton]
  exact hL.insert_mem (f.map_face hσ)
/-- On a nonempty domain, constant maps at `u` and `v` are contiguous iff `L.Adj u v`. -/
theorem areContiguous_const_iff (hK : K.vertices.Nonempty) {u v : β}
    (hu : u ∈ L.vertices) (hv : v ∈ L.vertices) :
    AreContiguous (SimplicialMap.const K L u (mem_vertices.mp hu))
      (SimplicialMap.const K L v (mem_vertices.mp hv)) ↔ L.Adj u v := by
  refine ⟨fun h ↦ ?_, fun huv _ hσ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hK
    simpa [adj_iff, Finset.image_singleton, Finset.singleton_union] using h hx
  · have hne := (K.isRelLowerSet_faces hσ).1
    rw [SimplicialMap.coe_const, SimplicialMap.coe_const,
      Finset.image_const hne u, Finset.image_const hne v, Finset.singleton_union]
    exact huv

/-- Two simplicial maps lie in the **same contiguity class** when connected by a finite chain of
contiguous simplicial maps. -/
def SameContiguityClass (f g : SimplicialMap K L) : Prop :=
  Relation.ReflTransGen AreContiguous f g

theorem sameContiguityClass_def {f g : SimplicialMap K L} :
    SameContiguityClass f g ↔ Relation.ReflTransGen AreContiguous f g := Iff.rfl
theorem SameContiguityClass.refl (f : SimplicialMap K L) : SameContiguityClass f f :=
  Relation.ReflTransGen.refl
theorem SameContiguityClass.of_areContiguous {f g : SimplicialMap K L} (h : AreContiguous f g) :
    SameContiguityClass f g := Relation.ReflTransGen.single h
theorem SameContiguityClass.trans {f g h : SimplicialMap K L}
    (h₁ : SameContiguityClass f g) (h₂ : SameContiguityClass g h) : SameContiguityClass f h :=
  Relation.ReflTransGen.trans h₁ h₂
theorem SameContiguityClass.symm {f g : SimplicialMap K L} (h : SameContiguityClass f g) :
    SameContiguityClass g f := reflTransGen_symm (fun _ _ ↦ AreContiguous.symm) h
/-- Because contiguity is symmetric, `SameContiguityClass` coincides with `Relation.EqvGen`. -/
theorem sameContiguityClass_iff_eqvGen {f g : SimplicialMap K L} :
    SameContiguityClass f g ↔ Relation.EqvGen AreContiguous f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact .refl _
    | tail _ hbc ih => exact ih.trans _ _ _ (.rel _ _ hbc)
  · induction h with
    | rel _ _ hab => exact .of_areContiguous hab
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem SameContiguityClass.of_eqOn {f g : SimplicialMap K L} (h : Set.EqOn f g K.vertices) :
    SameContiguityClass f g := .of_areContiguous (.of_eqOn h)
theorem SameContiguityClass.congr_eqOn {f₁ f₂ g₁ g₂ : SimplicialMap K L}
    (hf : Set.EqOn f₁ f₂ K.vertices) (hg : Set.EqOn g₁ g₂ K.vertices)
    (h : SameContiguityClass f₁ g₁) : SameContiguityClass f₂ g₂ :=
  (SameContiguityClass.of_eqOn hf.symm).trans (h.trans (.of_eqOn hg))
theorem SameContiguityClass.comp_left [DecidableEq γ] (h : SimplicialMap L P)
    {f g : SimplicialMap K L} (hfg : SameContiguityClass f g) :
    SameContiguityClass (h.comp f) (h.comp g) :=
  Relation.ReflTransGen.lift (fun k : SimplicialMap K L ↦ h.comp k)
    (fun _ _ hab ↦ AreContiguous.comp_left h hab) _ _ hfg
theorem SameContiguityClass.comp_right [DecidableEq γ] {g₁ g₂ : SimplicialMap L P}
    (hg : SameContiguityClass g₁ g₂) (f : SimplicialMap K L) :
    SameContiguityClass (g₁.comp f) (g₂.comp f) :=
  Relation.ReflTransGen.lift (fun g : SimplicialMap L P ↦ g.comp f)
    (fun _ _ hab ↦ AreContiguous.comp_right hab f) _ _ hg
theorem SameContiguityClass.comp [DecidableEq γ] {g₁ g₂ : SimplicialMap L P}
    {f₁ f₂ : SimplicialMap K L} (hg : SameContiguityClass g₁ g₂)
    (hf : SameContiguityClass f₁ f₂) : SameContiguityClass (g₁.comp f₁) (g₂.comp f₂) :=
  (hf.comp_left g₁).trans (hg.comp_right f₂)
theorem SameContiguityClass.domainRestrict (hK : K' ≤ K) {f g : SimplicialMap K L}
    (h : SameContiguityClass f g) :
    SameContiguityClass (f.domainRestrict hK) (g.domainRestrict hK) :=
  Relation.ReflTransGen.lift (fun k : SimplicialMap K L ↦ k.domainRestrict hK)
    (fun _ _ hab ↦ AreContiguous.domainRestrict hK hab) _ _ h
theorem SameContiguityClass.codomainExtend (hL : L ≤ L') {f g : SimplicialMap K L}
    (h : SameContiguityClass f g) :
    SameContiguityClass (f.codomainExtend hL) (g.codomainExtend hL) :=
  Relation.ReflTransGen.lift (fun k : SimplicialMap K L ↦ k.codomainExtend hL)
    (fun _ _ hab ↦ AreContiguous.codomainExtend hL hab) _ _ h

private theorem reflTransGen_adj_apply_of_sameContiguityClass {f g : SimplicialMap K L}
    (h : SameContiguityClass f g) {x : α} (hx : x ∈ K.vertices) :
    Relation.ReflTransGen L.Adj (f x) (g x) :=
  Relation.ReflTransGen.lift (fun k : SimplicialMap K L ↦ k x)
    (fun _ _ hab ↦ by simpa [adj_iff, Finset.image_singleton, Finset.singleton_union] using hab hx)
    _ _ h

/-- On a nonempty domain, constant maps at `u` and `v` lie in the same contiguity class iff `u`
and `v` lie in the same edge-connected component of the codomain. -/
theorem sameContiguityClass_const_iff (hK : K.vertices.Nonempty) {u v : β}
    (hu : u ∈ L.vertices) (hv : v ∈ L.vertices) :
    SameContiguityClass (SimplicialMap.const K L u (mem_vertices.mp hu))
      (SimplicialMap.const K L v (mem_vertices.mp hv)) ↔ Relation.ReflTransGen L.Adj u v := by
  refine ⟨fun h ↦ ?_, fun hpath ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hK
    simpa using reflTransGen_adj_apply_of_sameContiguityClass h hx
  · induction hpath with
    | refl => exact .refl _
    | @tail b c _ hbc ih =>
      have hb : b ∈ L.vertices := hbc.left_mem_vertices
      exact (ih hb).trans (.of_areContiguous ((areContiguous_const_iff hK hb hv).mpr hbc))

/-- Any two constant simplicial maps into a connected complex lie in the same contiguity class. -/
theorem SameContiguityClass.const_of_isConnected (hL : L.IsConnected) {u v : β}
    (hu : u ∈ L.vertices) (hv : v ∈ L.vertices) :
    SameContiguityClass (SimplicialMap.const K L u (mem_vertices.mp hu))
      (SimplicialMap.const K L v (mem_vertices.mp hv)) := by
  by_cases hK : K.vertices.Nonempty
  · exact (sameContiguityClass_const_iff hK hu hv).mpr (hL.2 u hu v hv)
  · exact .of_eqOn fun x hx ↦ False.elim (hK ⟨x, hx⟩)

end Contiguity

/-! ### Categorical products and pullbacks -/

section CategoricalProduct

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β]
variable {K K' : PreAbstractSimplicialComplex α} {L L' : PreAbstractSimplicialComplex β}

/-- The categorical product `K.categoricalProd L` of two pre-abstract simplicial complexes: a
finite set `σ : Finset (α × β)` is a face iff both `σ.image Prod.fst ∈ K` and
`σ.image Prod.snd ∈ L`. Unlike `orderedProd`, no vertex ordering or chain condition is imposed. -/
def categoricalProd (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : PreAbstractSimplicialComplex (α × β) where
  faces := {σ | σ.image Prod.fst ∈ K ∧ σ.image Prod.snd ∈ L}
  isRelLowerSet_faces := fun {_} ⟨hK, hL⟩ ↦
    ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces hK).1, fun _ hτσ hτ ↦
      ⟨(K.isRelLowerSet_faces hK).2 (Finset.image_subset_image hτσ) (Finset.image_nonempty.mpr hτ),
       (L.isRelLowerSet_faces hL).2 (Finset.image_subset_image hτσ) (Finset.image_nonempty.mpr hτ)⟩⟩

theorem categoricalProd_def (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    (K.categoricalProd L).faces = {σ | σ.image Prod.fst ∈ K ∧ σ.image Prod.snd ∈ L} := rfl
@[simp, grind =] theorem mem_categoricalProd {σ : Finset (α × β)} :
    σ ∈ K.categoricalProd L ↔ σ.image Prod.fst ∈ K ∧ σ.image Prod.snd ∈ L := Iff.rfl
@[simp] theorem vertices_categoricalProd (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    (K.categoricalProd L).vertices = K.vertices ×ˢ L.vertices := by ext ⟨a, b⟩; simp [mem_vertices]
theorem categoricalProd_mono (hK : K ≤ K') (hL : L ≤ L') :
    K.categoricalProd L ≤ K'.categoricalProd L' := fun _ ⟨h₁, h₂⟩ ↦ ⟨hK h₁, hL h₂⟩
@[simp] theorem categoricalProd_bot_left (L : PreAbstractSimplicialComplex β) :
    (⊥ : PreAbstractSimplicialComplex α).categoricalProd L = ⊥ := by
  rw [← vertices_eq_empty_iff, vertices_categoricalProd, vertices_bot, Set.empty_prod]
@[simp] theorem categoricalProd_bot_right (K : PreAbstractSimplicialComplex α) :
    K.categoricalProd (⊥ : PreAbstractSimplicialComplex β) = ⊥ := by
  rw [← vertices_eq_empty_iff, vertices_categoricalProd, vertices_bot, Set.prod_empty]
/-- The categorical product of finite complexes is finite. -/
theorem IsFinite.categoricalProd (hK : K.IsFinite) (hL : L.IsFinite) :
    (K.categoricalProd L).IsFinite := by
  rw [isFinite_def, vertices_categoricalProd]; exact hK.prod hL
/-- The categorical product of connected complexes is connected. -/
theorem IsConnected.categoricalProd (hK : K.IsConnected) (hL : L.IsConnected) :
    (K.categoricalProd L).IsConnected := by
  refine ⟨by rw [vertices_categoricalProd]; exact hK.1.prod hL.1, ?_⟩
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂
  rw [vertices_categoricalProd, Set.mem_prod] at h₁ h₂
  have hfst : Relation.ReflTransGen (K.categoricalProd L).Adj (u₁, v₁) (u₂, v₁) :=
    Relation.ReflTransGen.lift (fun a : α ↦ (a, v₁)) (fun a a' haa' ↦
      ⟨by simpa [Finset.image_insert, Finset.image_singleton] using haa',
       by simpa [Finset.image_insert, Finset.image_singleton] using h₁.2⟩)
      _ _ (hK.2 u₁ h₁.1 u₂ h₂.1)
  have hsnd : Relation.ReflTransGen (K.categoricalProd L).Adj (u₂, v₁) (u₂, v₂) :=
    Relation.ReflTransGen.lift (fun b : β ↦ (u₂, b)) (fun b b' hbb' ↦
      ⟨by simpa [Finset.image_insert, Finset.image_singleton] using h₂.1,
       by simpa [Finset.image_insert, Finset.image_singleton] using hbb'⟩)
      _ _ (hL.2 v₁ h₁.2 v₂ h₂.2)
  exact hfst.trans hsnd
/-- The categorical product of cones is a cone at the pair of apices. -/
theorem IsCone.categoricalProd {u : α} {v : β} (hK : K.IsCone u) (hL : L.IsCone v) :
    (K.categoricalProd L).IsCone (u, v) where
  apex_mem := ⟨by simpa using hK.apex_mem, by simpa using hL.apex_mem⟩
  insert_mem _ hσ :=
    ⟨by simpa [Finset.image_insert] using hK.insert_mem hσ.1,
     by simpa [Finset.image_insert] using hL.insert_mem hσ.2⟩

namespace SimplicialMap

/-- First projection from a categorical product. -/
def fst (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    SimplicialMap (K.categoricalProd L) K := ⟨Prod.fst, fun _ hσ ↦ hσ.1⟩
/-- Second projection from a categorical product. -/
def snd (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    SimplicialMap (K.categoricalProd L) L := ⟨Prod.snd, fun _ hσ ↦ hσ.2⟩
/-- Pairing of two simplicial maps into a categorical product. -/
def prodMk {M : PreAbstractSimplicialComplex γ}
    (f : SimplicialMap M K) (g : SimplicialMap M L) :
    SimplicialMap M (K.categoricalProd L) where
  toFun := fun x ↦ (f x, g x)
  map_face' := fun _ hσ ↦
    ⟨by simpa [Finset.image_image, Function.comp_def] using f.map_face hσ,
     by simpa [Finset.image_image, Function.comp_def] using g.map_face hσ⟩
/-- Product of two simplicial maps acting coordinatewise on a categorical product. -/
def prodMap [DecidableEq γ] [DecidableEq δ]
    {P : PreAbstractSimplicialComplex γ} {P' : PreAbstractSimplicialComplex δ}
    (f : SimplicialMap K P) (g : SimplicialMap L P') :
    SimplicialMap (K.categoricalProd L) (P.categoricalProd P') :=
  prodMk (f.comp (fst K L)) (g.comp (snd K L))
/-- The diagonal simplicial map `K → K.categoricalProd K`. -/
def diag (K : PreAbstractSimplicialComplex α) : SimplicialMap K (K.categoricalProd K) :=
  prodMk (id K) (id K)
/-- The relative diagonal simplicial map `L → K.categoricalProd L` for a subcomplex `L ≤ K`. -/
def relDiag {L K : PreAbstractSimplicialComplex α} (hLK : L ≤ K) :
    SimplicialMap L (K.categoricalProd L) := prodMk (inclusion hLK) (id L)
/-- The symmetry simplicial map swapping the two factors of a categorical product. -/
def prodSwap (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    SimplicialMap (K.categoricalProd L) (L.categoricalProd K) := prodMk (snd K L) (fst K L)

section ProdSimp
variable (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
@[simp] theorem coe_fst : ⇑(fst K L) = Prod.fst := rfl
@[simp] theorem fst_apply (p : α × β) : fst K L p = p.1 := rfl
@[simp] theorem coe_snd : ⇑(snd K L) = Prod.snd := rfl
@[simp] theorem snd_apply (p : α × β) : snd K L p = p.2 := rfl
@[simp] theorem coe_prodSwap : ⇑(prodSwap K L) = Prod.swap := rfl
@[simp] theorem prodSwap_apply (p : α × β) : prodSwap K L p = (p.2, p.1) := rfl
@[simp] theorem prodSwap_comp_prodSwap :
    (prodSwap L K).comp (prodSwap K L) = id (K.categoricalProd L) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp
end ProdSimp

@[simp] theorem coe_prodMk {M : PreAbstractSimplicialComplex γ}
    (f : SimplicialMap M K) (g : SimplicialMap M L) : ⇑(prodMk f g) = fun x ↦ (f x, g x) := rfl
@[simp] theorem prodMk_apply {M : PreAbstractSimplicialComplex γ}
    (f : SimplicialMap M K) (g : SimplicialMap M L) (x : γ) : prodMk f g x = (f x, g x) := rfl
@[simp] theorem coe_prodMap [DecidableEq γ] [DecidableEq δ]
    {P : PreAbstractSimplicialComplex γ} {P' : PreAbstractSimplicialComplex δ}
    (f : SimplicialMap K P) (g : SimplicialMap L P') :
    ⇑(prodMap f g) = Prod.map f g := by funext ⟨_, _⟩; simp [prodMap]
@[simp] theorem prodMap_apply [DecidableEq γ] [DecidableEq δ]
    {P : PreAbstractSimplicialComplex γ} {P' : PreAbstractSimplicialComplex δ}
    (f : SimplicialMap K P) (g : SimplicialMap L P') (p : α × β) :
    prodMap f g p = (f p.1, g p.2) := by simp [prodMap]
@[simp] theorem coe_diag (K : PreAbstractSimplicialComplex α) :
    ⇑(diag K) = fun x ↦ (x, x) := by funext _; simp [diag]
@[simp] theorem diag_apply (K : PreAbstractSimplicialComplex α) (x : α) :
    diag K x = (x, x) := by simp [diag]
@[simp] theorem coe_relDiag {L K : PreAbstractSimplicialComplex α} (hLK : L ≤ K) :
    ⇑(relDiag hLK) = fun x ↦ (x, x) := by funext _; simp [relDiag]
@[simp] theorem relDiag_apply {L K : PreAbstractSimplicialComplex α} (hLK : L ≤ K) (x : α) :
    relDiag hLK x = (x, x) := by simp [relDiag]
@[simp] theorem fst_comp_prodMk {M : PreAbstractSimplicialComplex γ}
    (f : SimplicialMap M K) (g : SimplicialMap M L) : (fst K L).comp (prodMk f g) = f :=
  DFunLike.ext _ _ fun _ ↦ by simp
@[simp] theorem snd_comp_prodMk {M : PreAbstractSimplicialComplex γ}
    (f : SimplicialMap M K) (g : SimplicialMap M L) : (snd K L).comp (prodMk f g) = g :=
  DFunLike.ext _ _ fun _ ↦ by simp
@[simp] theorem prodMk_fst_snd (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    prodMk (fst K L) (snd K L) = id (K.categoricalProd L) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp
@[simp] theorem prodMap_comp_prodMk [DecidableEq γ] [DecidableEq δ] {ε : Type*}
    {P : PreAbstractSimplicialComplex γ} {P' : PreAbstractSimplicialComplex δ}
    {M : PreAbstractSimplicialComplex ε} (f : SimplicialMap K P) (g : SimplicialMap L P')
    (h₁ : SimplicialMap M K) (h₂ : SimplicialMap M L) :
    (prodMap f g).comp (prodMk h₁ h₂) = prodMk (f.comp h₁) (g.comp h₂) :=
  DFunLike.ext _ _ fun _ ↦ by simp
@[simp] theorem fst_comp_diag (K : PreAbstractSimplicialComplex α) :
    (fst K K).comp (diag K) = id K := fst_comp_prodMk (id K) (id K)
@[simp] theorem snd_comp_diag (K : PreAbstractSimplicialComplex α) :
    (snd K K).comp (diag K) = id K := snd_comp_prodMk (id K) (id K)
@[simp] theorem fst_comp_relDiag {L K : PreAbstractSimplicialComplex α} (hLK : L ≤ K) :
    (fst K L).comp (relDiag hLK) = inclusion hLK := fst_comp_prodMk (inclusion hLK) (id L)
@[simp] theorem snd_comp_relDiag {L K : PreAbstractSimplicialComplex α} (hLK : L ≤ K) :
    (snd K L).comp (relDiag hLK) = id L := snd_comp_prodMk (inclusion hLK) (id L)
@[simp] theorem prodMap_id (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    prodMap (id K) (id L) = id (K.categoricalProd L) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp
theorem prodMap_comp [DecidableEq γ] [DecidableEq δ] {α' β' : Type*}
    [DecidableEq α'] [DecidableEq β']
    {P : PreAbstractSimplicialComplex γ} {P' : PreAbstractSimplicialComplex δ}
    {Q : PreAbstractSimplicialComplex α'} {Q' : PreAbstractSimplicialComplex β'}
    (f₂ : SimplicialMap P Q) (g₂ : SimplicialMap P' Q')
    (f₁ : SimplicialMap K P) (g₁ : SimplicialMap L P') :
    (prodMap f₂ g₂).comp (prodMap f₁ g₁) = prodMap (f₂.comp f₁) (g₂.comp g₁) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp

end SimplicialMap

/-- Two paired maps into a categorical product are contiguous iff their coordinates are. -/
theorem areContiguous_prodMk_iff {M : PreAbstractSimplicialComplex γ}
    {f₁ f₂ : SimplicialMap M K} {g₁ g₂ : SimplicialMap M L} :
    AreContiguous (SimplicialMap.prodMk f₁ g₁) (SimplicialMap.prodMk f₂ g₂) ↔
      AreContiguous f₁ f₂ ∧ AreContiguous g₁ g₂ := by
  simp only [areContiguous_iff, mem_categoricalProd, Finset.image_union, Finset.image_image]
  refine ⟨fun h ↦ ⟨fun _ hσ ↦ by simpa [Function.comp_def] using (h hσ).1,
    fun _ hσ ↦ by simpa [Function.comp_def] using (h hσ).2⟩,
    fun ⟨hf, hg⟩ _ hσ ↦
      ⟨by simpa [Function.comp_def] using hf hσ, by simpa [Function.comp_def] using hg hσ⟩⟩
/-- Two paired maps into a categorical product lie in the same contiguity class iff their
coordinates do. -/
theorem sameContiguityClass_prodMk_iff {M : PreAbstractSimplicialComplex γ}
    {f₁ f₂ : SimplicialMap M K} {g₁ g₂ : SimplicialMap M L} :
    SameContiguityClass (SimplicialMap.prodMk f₁ g₁) (SimplicialMap.prodMk f₂ g₂) ↔
      SameContiguityClass f₁ f₂ ∧ SameContiguityClass g₁ g₂ := by
  refine ⟨fun h ↦ ⟨by simpa using h.comp_left (SimplicialMap.fst K L),
    by simpa using h.comp_left (SimplicialMap.snd K L)⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  have h₁ := Relation.ReflTransGen.lift (fun f : SimplicialMap M K ↦ SimplicialMap.prodMk f g₁)
    (fun _ _ hab ↦ areContiguous_prodMk_iff.mpr ⟨hab, .refl g₁⟩) _ _ hf
  have h₂ := Relation.ReflTransGen.lift (fun g : SimplicialMap M L ↦ SimplicialMap.prodMk f₂ g)
    (fun _ _ hab ↦ areContiguous_prodMk_iff.mpr ⟨.refl f₂, hab⟩) _ _ hg
  exact h₁.trans h₂

private theorem prodMk_fst_snd_comp {M : PreAbstractSimplicialComplex γ}
    (h : SimplicialMap M (K.categoricalProd L)) :
    SimplicialMap.prodMk ((SimplicialMap.fst K L).comp h) ((SimplicialMap.snd K L).comp h) = h :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Two maps into a categorical product are contiguous iff their projections are contiguous. -/
theorem areContiguous_to_categoricalProd_iff {M : PreAbstractSimplicialComplex γ}
    {h₁ h₂ : SimplicialMap M (K.categoricalProd L)} :
    AreContiguous h₁ h₂ ↔
      AreContiguous ((SimplicialMap.fst K L).comp h₁) ((SimplicialMap.fst K L).comp h₂) ∧
      AreContiguous ((SimplicialMap.snd K L).comp h₁) ((SimplicialMap.snd K L).comp h₂) := by
  conv_lhs => rw [← prodMk_fst_snd_comp h₁, ← prodMk_fst_snd_comp h₂]
  exact areContiguous_prodMk_iff
/-- Two maps into a categorical product lie in the same contiguity class iff their projections
do. -/
theorem sameContiguityClass_to_categoricalProd_iff {M : PreAbstractSimplicialComplex γ}
    {h₁ h₂ : SimplicialMap M (K.categoricalProd L)} :
    SameContiguityClass h₁ h₂ ↔
      SameContiguityClass ((SimplicialMap.fst K L).comp h₁) ((SimplicialMap.fst K L).comp h₂) ∧
      SameContiguityClass ((SimplicialMap.snd K L).comp h₁) ((SimplicialMap.snd K L).comp h₂) := by
  conv_lhs => rw [← prodMk_fst_snd_comp h₁, ← prodMk_fst_snd_comp h₂]
  exact sameContiguityClass_prodMk_iff

end CategoricalProduct

section Pullback

variable {α' β γ δ : Type*} [DecidableEq α'] [DecidableEq β] [DecidableEq γ]
variable {K' : PreAbstractSimplicialComplex α'} {L : PreAbstractSimplicialComplex β}
variable {E : PreAbstractSimplicialComplex γ} {M : PreAbstractSimplicialComplex δ}

/-- The categorical pullback of `f : SimplicialMap K' L` and `p : SimplicialMap E L` over `L`. -/
def pullback (f : SimplicialMap K' L) (p : SimplicialMap E L) :
    PreAbstractSimplicialComplex {q : α' × γ // f q.1 = p q.2} where
  faces := {σ | σ.image (Prod.fst ∘ Subtype.val) ∈ K' ∧ σ.image (Prod.snd ∘ Subtype.val) ∈ E}
  isRelLowerSet_faces := fun {_} ⟨hK', hE⟩ ↦
    ⟨Finset.image_nonempty.mp (K'.isRelLowerSet_faces hK').1, fun _ hτσ hτ ↦
      ⟨(K'.isRelLowerSet_faces hK').2 (Finset.image_subset_image hτσ)
        (Finset.image_nonempty.mpr hτ),
       (E.isRelLowerSet_faces hE).2 (Finset.image_subset_image hτσ)
        (Finset.image_nonempty.mpr hτ)⟩⟩

@[simp, grind =] theorem mem_pullback {f : SimplicialMap K' L} {p : SimplicialMap E L}
    {σ : Finset {q : α' × γ // f q.1 = p q.2}} :
    σ ∈ pullback f p ↔
      σ.image (Prod.fst ∘ Subtype.val) ∈ K' ∧ σ.image (Prod.snd ∘ Subtype.val) ∈ E := Iff.rfl

section PullbackMaps
variable (f : SimplicialMap K' L) (p : SimplicialMap E L)

theorem pullback_def :
    (pullback f p).faces =
      {σ | σ.image (Prod.fst ∘ Subtype.val) ∈ K' ∧ σ.image (Prod.snd ∘ Subtype.val) ∈ E} := rfl
/-- First projection out of a simplicial pullback. -/
def pullbackFst : SimplicialMap (pullback f p) K' := ⟨Prod.fst ∘ Subtype.val, fun _ hσ ↦ hσ.1⟩
/-- Second projection out of a simplicial pullback. -/
def pullbackSnd : SimplicialMap (pullback f p) E := ⟨Prod.snd ∘ Subtype.val, fun _ hσ ↦ hσ.2⟩
@[simp] theorem coe_pullbackFst : ⇑(pullbackFst f p) = Prod.fst ∘ Subtype.val := rfl
@[simp] theorem pullbackFst_apply (q : {q : α' × γ // f q.1 = p q.2}) :
    pullbackFst f p q = q.1.1 := rfl
@[simp] theorem coe_pullbackSnd : ⇑(pullbackSnd f p) = Prod.snd ∘ Subtype.val := rfl
@[simp] theorem pullbackSnd_apply (q : {q : α' × γ // f q.1 = p q.2}) :
    pullbackSnd f p q = q.1.2 := rfl
/-- The pullback square commutes strictly. -/
theorem comp_pullbackFst_eq_comp_pullbackSnd :
    f.comp (pullbackFst f p) = p.comp (pullbackSnd f p) :=
  DFunLike.ext _ _ fun q ↦ by simpa using q.2

variable (g₁ : SimplicialMap M K') (g₂ : SimplicialMap M E)

/-- Strict universal-property lift into a simplicial pullback when `f.comp g₁ = p.comp g₂`. -/
def pullbackLift (h : f.comp g₁ = p.comp g₂) : SimplicialMap M (pullback f p) where
  toFun := fun x ↦ ⟨(g₁ x, g₂ x), by simpa using DFunLike.congr_fun h x⟩
  map_face' := fun _ hσ ↦
    ⟨by simpa [Finset.image_image, Function.comp_def] using g₁.map_face hσ,
     by simpa [Finset.image_image, Function.comp_def] using g₂.map_face hσ⟩
@[simp] theorem pullbackLift_apply (h : f.comp g₁ = p.comp g₂) (x : δ) :
    pullbackLift f p g₁ g₂ h x = ⟨(g₁ x, g₂ x), by simpa using DFunLike.congr_fun h x⟩ := rfl
@[simp] theorem pullbackFst_comp_pullbackLift (h : f.comp g₁ = p.comp g₂) :
    (pullbackFst f p).comp (pullbackLift f p g₁ g₂ h) = g₁ := DFunLike.ext _ _ fun _ ↦ by simp
@[simp] theorem pullbackSnd_comp_pullbackLift (h : f.comp g₁ = p.comp g₂) :
    (pullbackSnd f p).comp (pullbackLift f p g₁ g₂ h) = g₂ := DFunLike.ext _ _ fun _ ↦ by simp

/-- Lift into a simplicial pullback from agreement of `f ∘ g₁` and `p ∘ g₂` on `M.vertices`. -/
noncomputable def pullbackLiftOn (h : Set.EqOn (f ∘ g₁) (p ∘ g₂) M.vertices)
    (hne : Nonempty {q : α' × γ // f q.1 = p q.2}) : SimplicialMap M (pullback f p) where
  toFun := fun x ↦ @dite _ (x ∈ M.vertices) (Classical.propDecidable _)
    (fun hx ↦ ⟨(g₁ x, g₂ x), h hx⟩) (fun _ ↦ Classical.choice hne)
  map_face' := fun σ hσ ↦ by
    rw [mem_pullback, Finset.image_image, Finset.image_image]
    refine ⟨?_, ?_⟩
    · convert g₁.map_face hσ using 1
      exact Finset.image_congr fun _ hx ↦ by simp [Function.comp_apply, mem_vertices_of_mem hσ hx]
    · convert g₂.map_face hσ using 1
      exact Finset.image_congr fun _ hx ↦ by simp [Function.comp_apply, mem_vertices_of_mem hσ hx]
theorem pullbackLiftOn_apply_of_mem_vertices (h : Set.EqOn (f ∘ g₁) (p ∘ g₂) M.vertices)
    (hne : Nonempty {q : α' × γ // f q.1 = p q.2}) {x : δ} (hx : x ∈ M.vertices) :
    pullbackLiftOn f p g₁ g₂ h hne x = ⟨(g₁ x, g₂ x), h hx⟩ := by
  change @dite _ (x ∈ M.vertices) (Classical.propDecidable _) _ _ = _; simp [hx]
theorem eqOn_pullbackFst_comp_pullbackLiftOn (h : Set.EqOn (f ∘ g₁) (p ∘ g₂) M.vertices)
    (hne : Nonempty {q : α' × γ // f q.1 = p q.2}) :
    Set.EqOn ((pullbackFst f p).comp (pullbackLiftOn f p g₁ g₂ h hne)) g₁ M.vertices :=
  fun _ hx ↦ by simp [pullbackLiftOn_apply_of_mem_vertices f p g₁ g₂ h hne hx]
theorem eqOn_pullbackSnd_comp_pullbackLiftOn (h : Set.EqOn (f ∘ g₁) (p ∘ g₂) M.vertices)
    (hne : Nonempty {q : α' × γ // f q.1 = p q.2}) :
    Set.EqOn ((pullbackSnd f p).comp (pullbackLiftOn f p g₁ g₂ h hne)) g₂ M.vertices :=
  fun _ hx ↦ by simp [pullbackLiftOn_apply_of_mem_vertices f p g₁ g₂ h hne hx]

end PullbackMaps

/-- The pullback of simplicial maps from finite complexes is finite. -/
theorem IsFinite.pullback {f : SimplicialMap K' L} {p : SimplicialMap E L}
    (hK' : K'.IsFinite) (hE : E.IsFinite) :
    (PreAbstractSimplicialComplex.pullback f p).IsFinite := by
  rw [isFinite_def]
  have hsub : Subtype.val '' (PreAbstractSimplicialComplex.pullback f p).vertices ⊆
      K'.vertices ×ˢ E.vertices := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_vertices, mem_pullback] at hq
    exact ⟨by simpa [mem_vertices] using hq.1, by simpa [mem_vertices] using hq.2⟩
  exact ((hK'.prod hE).subset hsub).of_finite_image Subtype.val_injective.injOn

end Pullback

/-! ### Strong homotopy equivalence and strong collapsibility -/

section StrongHomotopy

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- A simplicial map `f : SimplicialMap K L` is a **strong homotopy equivalence** when there
exists `g : SimplicialMap L K` with `g.comp f` and `f.comp g` in the contiguity classes of
`SimplicialMap.id K` and `SimplicialMap.id L`, respectively. -/
def IsStrongHomotopyEquiv (f : SimplicialMap K L) : Prop :=
  ∃ g : SimplicialMap L K,
    SameContiguityClass (g.comp f) (SimplicialMap.id K) ∧
    SameContiguityClass (f.comp g) (SimplicialMap.id L)

theorem isStrongHomotopyEquiv_iff {f : SimplicialMap K L} :
    IsStrongHomotopyEquiv f ↔
      ∃ g : SimplicialMap L K,
        SameContiguityClass (g.comp f) (SimplicialMap.id K) ∧
        SameContiguityClass (f.comp g) (SimplicialMap.id L) := Iff.rfl
theorem isStrongHomotopyEquiv_id (K : PreAbstractSimplicialComplex α) :
    IsStrongHomotopyEquiv (SimplicialMap.id K) :=
  ⟨SimplicialMap.id K, by simp [SameContiguityClass.refl], by simp [SameContiguityClass.refl]⟩
/-- The composition of strong homotopy equivalences is a strong homotopy equivalence. -/
theorem IsStrongHomotopyEquiv.comp [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    {g : SimplicialMap L P} {f : SimplicialMap K L}
    (hg : IsStrongHomotopyEquiv g) (hf : IsStrongHomotopyEquiv f) :
    IsStrongHomotopyEquiv (g.comp f) := by
  obtain ⟨g', hgg'₁, hgg'₂⟩ := hg; obtain ⟨f', hff'₁, hff'₂⟩ := hf
  refine ⟨f'.comp g', ?_, ?_⟩
  · exact (show SameContiguityClass ((f'.comp g').comp (g.comp f))
      (f'.comp ((SimplicialMap.id L).comp f)) by
      simpa [SimplicialMap.comp_assoc] using (hgg'₁.comp_right f).comp_left f').trans
      (by simpa using hff'₁)
  · exact (show SameContiguityClass ((g.comp f).comp (f'.comp g'))
      (g.comp ((SimplicialMap.id L).comp g')) by
      simpa [SimplicialMap.comp_assoc] using (hff'₂.comp_right g').comp_left g).trans
      (by simpa using hgg'₂)
theorem IsStrongHomotopyEquiv.of_sameContiguityClass {f f' : SimplicialMap K L}
    (hf : IsStrongHomotopyEquiv f) (h : SameContiguityClass f f') :
    IsStrongHomotopyEquiv f' := by
  obtain ⟨g, hgf, hfg⟩ := hf
  exact ⟨g, (h.symm.comp_left g).trans hgf, (h.symm.comp_right g).trans hfg⟩
/-- The categorical product of strong homotopy equivalences is a strong homotopy equivalence. -/
theorem IsStrongHomotopyEquiv.prodMap [DecidableEq γ] {δ : Type*} [DecidableEq δ]
    {P : PreAbstractSimplicialComplex γ} {P' : PreAbstractSimplicialComplex δ}
    {f : SimplicialMap K P} {g : SimplicialMap L P'}
    (hf : IsStrongHomotopyEquiv f) (hg : IsStrongHomotopyEquiv g) :
    IsStrongHomotopyEquiv (SimplicialMap.prodMap f g) := by
  obtain ⟨f', hf'₁, hf'₂⟩ := hf; obtain ⟨g', hg'₁, hg'₂⟩ := hg
  refine ⟨SimplicialMap.prodMap f' g', ?_, ?_⟩
  · rw [SimplicialMap.prodMap_comp, ← SimplicialMap.prodMap_id]
    exact sameContiguityClass_prodMk_iff.mpr
      ⟨hf'₁.comp_right (SimplicialMap.fst K L), hg'₁.comp_right (SimplicialMap.snd K L)⟩
  · rw [SimplicialMap.prodMap_comp, ← SimplicialMap.prodMap_id]
    exact sameContiguityClass_prodMk_iff.mpr
      ⟨hf'₂.comp_right (SimplicialMap.fst P P'), hg'₂.comp_right (SimplicialMap.snd P P')⟩

/-- Two complexes have the **same strong homotopy type** when there is a strong homotopy
equivalence between them. -/
def SameStrongHomotopyType (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : Prop :=
  ∃ f : SimplicialMap K L, IsStrongHomotopyEquiv f

theorem sameStrongHomotopyType_iff :
    SameStrongHomotopyType K L ↔ ∃ f : SimplicialMap K L, IsStrongHomotopyEquiv f := Iff.rfl
theorem sameStrongHomotopyType_refl (K : PreAbstractSimplicialComplex α) :
    SameStrongHomotopyType K K := ⟨SimplicialMap.id K, isStrongHomotopyEquiv_id K⟩
theorem SameStrongHomotopyType.symm (h : SameStrongHomotopyType K L) :
    SameStrongHomotopyType L K := by obtain ⟨f, g, hgf, hfg⟩ := h; exact ⟨g, f, hfg, hgf⟩
theorem SameStrongHomotopyType.trans [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    (h₁ : SameStrongHomotopyType K L) (h₂ : SameStrongHomotopyType L P) :
    SameStrongHomotopyType K P := by
  obtain ⟨f, hf⟩ := h₁; obtain ⟨g, hg⟩ := h₂; exact ⟨g.comp f, hg.comp hf⟩
/-- Strong homotopy type is compatible with categorical products. -/
theorem SameStrongHomotopyType.categoricalProd [DecidableEq γ] {δ : Type*} [DecidableEq δ]
    {K' : PreAbstractSimplicialComplex γ} {L' : PreAbstractSimplicialComplex δ}
    (hK : SameStrongHomotopyType K K') (hL : SameStrongHomotopyType L L') :
    SameStrongHomotopyType (K.categoricalProd L) (K'.categoricalProd L') := by
  obtain ⟨f, hf⟩ := hK; obtain ⟨g, hg⟩ := hL; exact ⟨SimplicialMap.prodMap f g, hf.prodMap hg⟩

/-- A complex is **strongly collapsible** when its identity map lies in the contiguity class of
a constant map to one of its active vertices. -/
def IsStronglyCollapsible (K : PreAbstractSimplicialComplex α) : Prop :=
  ∃ (v : α) (hv : v ∈ K.vertices),
    SameContiguityClass (SimplicialMap.id K) (SimplicialMap.const K K v (mem_vertices.mp hv))

theorem isStronglyCollapsible_iff :
    K.IsStronglyCollapsible ↔
      ∃ (v : α) (hv : v ∈ K.vertices),
        SameContiguityClass (SimplicialMap.id K)
          (SimplicialMap.const K K v (mem_vertices.mp hv)) := Iff.rfl
/-- A complex is strongly collapsible iff it has the same strong homotopy type as `ofVertex ()`. -/
theorem isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex :
    K.IsStronglyCollapsible ↔ SameStrongHomotopyType K (ofVertex ()) := by
  constructor
  · rintro ⟨v, hv, hid⟩
    let f : SimplicialMap K (ofVertex ()) := SimplicialMap.const K (ofVertex ()) () (by simp)
    let g : SimplicialMap (ofVertex ()) K :=
      SimplicialMap.const (ofVertex ()) K v (mem_vertices.mp hv)
    refine ⟨f, g, ?_, ?_⟩
    · rw [show g.comp f = SimplicialMap.const K K v (mem_vertices.mp hv) from
        DFunLike.ext _ _ fun _ ↦ by simp [f, g]]; exact hid.symm
    · rw [show f.comp g = SimplicialMap.id (ofVertex ()) from
        DFunLike.ext _ _ fun ⟨⟩ ↦ by simp [f, g]]; exact .refl _
  · rintro ⟨f, g, hgf, _⟩
    have hv : g () ∈ K.vertices := g.map_mem_vertices (by simp)
    rw [show g.comp f = SimplicialMap.const K K (g ()) (mem_vertices.mp hv) from
      DFunLike.ext _ _ fun _ ↦ by simp] at hgf
    exact ⟨g (), hv, hgf.symm⟩
/-- Every cone is strongly collapsible. -/
theorem IsCone.isStronglyCollapsible {v : α} (h : K.IsCone v) : K.IsStronglyCollapsible :=
  ⟨v, h.apex_mem, .of_areContiguous (AreContiguous.of_isCone h (SimplicialMap.id K))⟩
/-- Every strongly collapsible complex is connected. -/
theorem IsStronglyCollapsible.isConnected (h : K.IsStronglyCollapsible) : K.IsConnected := by
  obtain ⟨v, hv, hid⟩ := h
  refine ⟨⟨v, hv⟩, fun u hu w hw ↦ ?_⟩
  have huv : Relation.ReflTransGen K.Adj u v := by
    simpa using reflTransGen_adj_apply_of_sameContiguityClass hid hu
  have hwv : Relation.ReflTransGen K.Adj w v := by
    simpa using reflTransGen_adj_apply_of_sameContiguityClass hid hw
  exact huv.trans (reflTransGen_symm (fun _ _ ↦ Adj.symm) hwv)
/-- The categorical product of strongly collapsible complexes is strongly collapsible. -/
theorem IsStronglyCollapsible.categoricalProd (hK : K.IsStronglyCollapsible)
    (hL : L.IsStronglyCollapsible) : (K.categoricalProd L).IsStronglyCollapsible := by
  obtain ⟨u, hu, hKu⟩ := hK; obtain ⟨v, hv, hLv⟩ := hL
  have huv : (u, v) ∈ (K.categoricalProd L).vertices := by
    rw [vertices_categoricalProd]; exact ⟨hu, hv⟩
  refine ⟨(u, v), huv, ?_⟩
  rw [show SimplicialMap.id (K.categoricalProd L) =
        SimplicialMap.prodMk ((SimplicialMap.id K).comp (SimplicialMap.fst K L))
          ((SimplicialMap.id L).comp (SimplicialMap.snd K L)) from
        DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp,
      show SimplicialMap.const (K.categoricalProd L) (K.categoricalProd L) (u, v)
          (mem_vertices.mp huv) =
        SimplicialMap.prodMk
          ((SimplicialMap.const K K u (mem_vertices.mp hu)).comp (SimplicialMap.fst K L))
          ((SimplicialMap.const L L v (mem_vertices.mp hv)).comp (SimplicialMap.snd K L)) from
        DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp]
  exact sameContiguityClass_prodMk_iff.mpr
    ⟨hKu.comp_right (SimplicialMap.fst K L), hLv.comp_right (SimplicialMap.snd K L)⟩
/-- Strong collapsibility is invariant under strong homotopy equivalence. -/
theorem IsStronglyCollapsible.of_sameStrongHomotopyType (hK : K.IsStronglyCollapsible)
    (hKL : SameStrongHomotopyType K L) : L.IsStronglyCollapsible :=
  isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex.mpr
    (hKL.symm.trans (isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex.mp hK))

end StrongHomotopy

/-! ### Non-vacuity and separation witnesses on nontrivial carriers -/

section Witnesses

/-- Every singleton on `Fin 2` is a face of the discrete two-point complex. -/
theorem singleton_mem_simplexBoundary_univ_fin_two (i : Fin 2) :
    ({i} : Finset (Fin 2)) ∈ simplexBoundary (Finset.univ : Finset (Fin 2)) :=
  singleton_mem_simplexBoundary.mpr ⟨Finset.mem_univ i, by fin_cases i <;> decide⟩
/-- The single-vertex complex on `ℕ` is finite. -/
theorem isFinite_ofVertex_nat : (ofVertex (0 : ℕ)).IsFinite := by
  rw [isFinite_def, vertices_ofVertex]; exact Set.finite_singleton 0
/-- The full pre-abstract simplicial complex on `ℕ` is not finite. -/
theorem not_isFinite_top_nat : ¬ (⊤ : PreAbstractSimplicialComplex ℕ).IsFinite := by
  rw [isFinite_def, show (⊤ : PreAbstractSimplicialComplex ℕ).vertices = Set.univ from
    Set.eq_univ_iff_forall.mpr fun n ↦ Finset.singleton_nonempty n]
  exact Set.infinite_univ
/-- The two vertices of the standard `1`-simplex on `Fin 2` are adjacent. -/
theorem adj_simplex_univ_fin_two : (simplex (Finset.univ : Finset (Fin 2))).Adj 0 1 :=
  mem_simplex.mpr ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩
/-- The two vertices of the discrete two-point complex on `Fin 2` are not adjacent. -/
theorem not_adj_simplexBoundary_univ_fin_two :
    ¬ (simplexBoundary (Finset.univ : Finset (Fin 2))).Adj 0 1 := fun h ↦
  self_notMem_simplexBoundary ((show ({(0 : Fin 2), 1} : Finset (Fin 2)) = Finset.univ by decide) ▸
    adj_iff.mp h)

private theorem eq_of_reflTransGen_adj_simplexBoundary_fin_two {u v : Fin 2}
    (h : Relation.ReflTransGen (simplexBoundary (Finset.univ : Finset (Fin 2))).Adj u v) :
    u = v := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    fin_cases b <;> fin_cases c
    · rfl
    · exact False.elim (not_adj_simplexBoundary_univ_fin_two hbc)
    · exact False.elim (not_adj_simplexBoundary_univ_fin_two hbc.symm)
    · rfl

/-- The standard `1`-simplex on `Fin 2` is strongly collapsible. -/
theorem isStronglyCollapsible_simplex_univ_fin_two :
    (simplex (Finset.univ : Finset (Fin 2))).IsStronglyCollapsible :=
  (isCone_simplex (Finset.mem_univ (0 : Fin 2))).isStronglyCollapsible
/-- The standard `1`-simplex on `Fin 2` is connected. -/
theorem isConnected_simplex_univ_fin_two :
    (simplex (Finset.univ : Finset (Fin 2))).IsConnected :=
  isStronglyCollapsible_simplex_univ_fin_two.isConnected
/-- The discrete two-point complex on `Fin 2` is not connected. -/
theorem not_isConnected_simplexBoundary_univ_fin_two :
    ¬ (simplexBoundary (Finset.univ : Finset (Fin 2))).IsConnected := fun h ↦
  absurd (eq_of_reflTransGen_adj_simplexBoundary_fin_two
    (h.2 0 (singleton_mem_simplexBoundary_univ_fin_two 0) 1
      (singleton_mem_simplexBoundary_univ_fin_two 1))) (by decide)
/-- The discrete two-point complex on `Fin 2` is not strongly collapsible. -/
theorem not_isStronglyCollapsible_simplexBoundary_univ_fin_two :
    ¬ (simplexBoundary (Finset.univ : Finset (Fin 2))).IsStronglyCollapsible :=
  fun h ↦ not_isConnected_simplexBoundary_univ_fin_two h.isConnected
/-- The standard `1`-simplex on `Fin 2` has the same strong homotopy type as `ofVertex ()`. -/
theorem sameStrongHomotopyType_simplex_univ_fin_two :
    SameStrongHomotopyType (simplex (Finset.univ : Finset (Fin 2))) (ofVertex ()) :=
  isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex.mp
    isStronglyCollapsible_simplex_univ_fin_two
/-- The discrete two-point complex on `Fin 2` does not have the strong homotopy type of
`ofVertex ()`. -/
theorem not_sameStrongHomotopyType_simplexBoundary_univ_fin_two :
    ¬ SameStrongHomotopyType (simplexBoundary (Finset.univ : Finset (Fin 2))) (ofVertex ()) := by
  rw [← isStronglyCollapsible_iff_sameStrongHomotopyType_ofVertex]
  exact not_isStronglyCollapsible_simplexBoundary_univ_fin_two
/-- The constant maps at `0` and `1` on the standard `1`-simplex on `Fin 2` are contiguous. -/
theorem areContiguous_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    AreContiguous
      (SimplicialMap.const K K 0 (singleton_mem_simplex.mpr (Finset.mem_univ 0)))
      (SimplicialMap.const K K 1 (singleton_mem_simplex.mpr (Finset.mem_univ 1))) :=
  (areContiguous_const_iff isConnected_simplex_univ_fin_two.vertices_nonempty
    (singleton_mem_simplex.mpr (Finset.mem_univ 0))
    (singleton_mem_simplex.mpr (Finset.mem_univ 1))).mpr adj_simplex_univ_fin_two
/-- The constant maps at `0` and `1` on the standard `1`-simplex on `Fin 2` lie in the same
contiguity class. -/
theorem sameContiguityClass_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    SameContiguityClass
      (SimplicialMap.const K K 0 (singleton_mem_simplex.mpr (Finset.mem_univ 0)))
      (SimplicialMap.const K K 1 (singleton_mem_simplex.mpr (Finset.mem_univ 1))) :=
  .of_areContiguous areContiguous_const_simplex_univ_fin_two
/-- The constant maps at `0` and `1` on the discrete two-point complex on `Fin 2` do not lie in
the same contiguity class. -/
theorem not_sameContiguityClass_const_simplexBoundary_fin_two :
    let D := simplexBoundary (Finset.univ : Finset (Fin 2))
    ¬ SameContiguityClass
      (SimplicialMap.const D D 0 (singleton_mem_simplexBoundary_univ_fin_two 0))
      (SimplicialMap.const D D 1 (singleton_mem_simplexBoundary_univ_fin_two 1)) := fun h ↦
  absurd (eq_of_reflTransGen_adj_simplexBoundary_fin_two
    ((sameContiguityClass_const_iff ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0⟩
      (singleton_mem_simplexBoundary_univ_fin_two 0)
      (singleton_mem_simplexBoundary_univ_fin_two 1)).mp h)) (by decide)
/-- The constant maps at `0` and `1` on the discrete two-point complex on `Fin 2` are not
contiguous. -/
theorem not_areContiguous_const_simplexBoundary_fin_two :
    let D := simplexBoundary (Finset.univ : Finset (Fin 2))
    ¬ AreContiguous
      (SimplicialMap.const D D 0 (singleton_mem_simplexBoundary_univ_fin_two 0))
      (SimplicialMap.const D D 1 (singleton_mem_simplexBoundary_univ_fin_two 1)) :=
  fun h ↦ not_sameContiguityClass_const_simplexBoundary_fin_two (.of_areContiguous h)
/-- The constant map at `0` on the discrete two-point complex on `Fin 2` is not a strong homotopy
equivalence. -/
theorem not_isStrongHomotopyEquiv_const_simplexBoundary_fin_two :
    let D := simplexBoundary (Finset.univ : Finset (Fin 2))
    ¬ IsStrongHomotopyEquiv
      (SimplicialMap.const D D 0 (singleton_mem_simplexBoundary_univ_fin_two 0)) := by
  intro D ⟨g, hgf, _⟩
  have hv : g 0 ∈ D.vertices := g.map_mem_vertices (singleton_mem_simplexBoundary_univ_fin_two 0)
  rw [show g.comp (SimplicialMap.const D D 0 (singleton_mem_simplexBoundary_univ_fin_two 0)) =
      SimplicialMap.const D D (g 0) (mem_vertices.mp hv) from
      DFunLike.ext _ _ fun _ ↦ by simp] at hgf
  exact not_isStronglyCollapsible_simplexBoundary_univ_fin_two ⟨g 0, hv, hgf.symm⟩

end Witnesses

end PreAbstractSimplicialComplex
