/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/LocallyInjective.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.CliqueComplex
public import Mathlib.Algebra.Order.Group.End
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# Locally Injective Simplicial Maps, Automorphisms, and Finite Rigid Sets

This module develops locally injective simplicial maps, simplicial equivalences and automorphism
groups, pointwise stabilizers, and finite rigid subsets of simplicial precomplexes, together with
their specialization to Whitney clique complexes of simple graphs, including detectable
non-adjacency preservation and finite/unique determination propagation under graph automorphisms.

## Main declarations

- `PreAbstractSimplicialComplex.induceOn`: full subcomplex supported on a vertex subset on the
  ambient vertex type.
- `PreAbstractSimplicialComplex.IsLocallyInjective`: local injectivity on every vertex closed star,
  characterized via face-injectivity on closed stars and implying facewise injectivity.
- `PreAbstractSimplicialComplex.SimplicialEquiv`, `PreAbstractSimplicialComplex.SimplicialAut`:
  bundled simplicial equivalences (`EquivLike`) and the simplicial automorphism group.
- `PreAbstractSimplicialComplex.SimplicialAut.pointwiseStabilizer`,
  `PreAbstractSimplicialComplex.IsFiniteRigidSet`: pointwise stabilizers and finite rigid sets with
  uniqueness of extensions up to the pointwise stabilizer.
- `SimpleGraph.Aut`, `SimpleGraph.Iso.toCliqueComplexEquiv`,
  `SimpleGraph.Aut.toCliqueComplexAut`: graph automorphisms and the canonical `MulEquiv` with
  automorphisms of the Whitney clique complex.
- `SimpleGraph.IsLocallyInjectiveOn`, `SimpleGraph.isLocallyInjectiveOn_iff_exists_simplicialMap`:
  locally injective vertex maps on a graph subset and equivalence with locally injective simplicial
  maps on the restricted clique complex.
- `SimpleGraph.determinedSet`, `SimpleGraph.IsFillingSet`, `SimpleGraph.IsAlmostFillingSet`,
  `SimpleGraph.UniquelyDetermines`, `SimpleGraph.IsDetectableNonAdj`: determination sets, filling
  and almost-filling subsets, unique determination, detectable non-adjacency, and equivariance.
- `SimpleGraph.isDetectableNonAdj_map_of_isLocallyInjectiveOn`,
  `SimpleGraph.mem_determinedSet_image_of_eqOn`, `SimpleGraph.apply_eq_of_uniquelyDetermines`:
  detectable non-adjacency preservation in clique-free graphs and determination propagation.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

section Restrict

variable {α : Type*}

/-- The full subcomplex `K.induceOn X` of a simplicial precomplex `K` on the ambient vertex type
`α`, whose faces are the faces of `K` contained in `X`. -/
def induceOn (K : PreAbstractSimplicialComplex α) (X : Set α) :
    PreAbstractSimplicialComplex α where
  faces := {σ : Finset α | σ ∈ K ∧ (σ : Set α) ⊆ X}
  isRelLowerSet_faces := fun {_} ⟨hσK, hσX⟩ ↦
    ⟨(K.isRelLowerSet_faces hσK).1, fun _ hτσ hτne ↦
      ⟨(K.isRelLowerSet_faces hσK).2 hτσ hτne, (Finset.coe_subset.mpr hτσ).trans hσX⟩⟩

lemma induceOn_def (K : PreAbstractSimplicialComplex α) (X : Set α) :
    K.induceOn X =
      { faces := {σ : Finset α | σ ∈ K ∧ (σ : Set α) ⊆ X}
        isRelLowerSet_faces := fun {_} ⟨hσK, hσX⟩ ↦
          ⟨(K.isRelLowerSet_faces hσK).1, fun _ hτσ hτne ↦
            ⟨(K.isRelLowerSet_faces hσK).2 hτσ hτne, (Finset.coe_subset.mpr hτσ).trans hσX⟩⟩ } :=
  rfl

lemma mem_induceOn_iff {K : PreAbstractSimplicialComplex α} {X : Set α}
    {σ : Finset α} : σ ∈ K.induceOn X ↔ σ ∈ K ∧ (σ : Set α) ⊆ X := Iff.rfl

/-- Restricting a precomplex to a vertex subset yields a subcomplex of `K`. -/
theorem induceOn_le (K : PreAbstractSimplicialComplex α) (X : Set α) : K.induceOn X ≤ K :=
  fun _ hσ ↦ hσ.1

/-- Restricting a precomplex to `Set.univ` leaves it unchanged. -/
theorem induceOn_univ (K : PreAbstractSimplicialComplex α) : K.induceOn Set.univ = K :=
  SetLike.ext fun _ ↦ by simp [mem_induceOn_iff]

end Restrict

section LocallyInjective

variable {α β γ : Type*}

/-- A vertex `w` belongs to some face of `closedStar K {v}` iff `{v, w}` is a face of `K`. -/
theorem mem_closedStar_singleton_vertices_iff [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {v w : α} :
    (∃ σ ∈ closedStar K {v}, w ∈ σ) ↔ ({v, w} : Finset α) ∈ K := by
  constructor
  · rintro ⟨σ, hσ, hw⟩
    refine (K.isRelLowerSet_faces (mem_closedStar.mp hσ).2).2 ?_ (Finset.insert_nonempty v {w})
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right σ (Finset.mem_singleton_self v),
        Finset.singleton_subset_iff.mpr (Finset.mem_union_left {v} hw)⟩
  · intro hvw
    refine ⟨{w}, mem_closedStar_nonempty.mpr ⟨Finset.singleton_nonempty w, ?_⟩,
      Finset.mem_singleton_self w⟩
    have heq : ({w} : Finset α) ∪ {v} = {v, w} := by ext x; simp [or_comm]
    rwa [heq]

/-- A simplicial map `f : SimplicialMap K L` is **locally injective** if for every vertex `v` with
`{v} ∈ K`, `f` is injective on the vertex set of `closedStar K {v}`. -/
def IsLocallyInjective [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) : Prop :=
  ∀ v : α, ({v} : Finset α) ∈ K →
    Set.InjOn f {w : α | ∃ σ ∈ closedStar K {v}, w ∈ σ}

lemma isLocallyInjective_def [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) :
    IsLocallyInjective f =
      (∀ v : α, ({v} : Finset α) ∈ K →
        Set.InjOn f {w : α | ∃ σ ∈ closedStar K {v}, w ∈ σ}) := rfl

@[simp, grind =] lemma isLocallyInjective_iff [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f : SimplicialMap K L} :
    IsLocallyInjective f ↔
      ∀ v : α, ({v} : Finset α) ∈ K →
        Set.InjOn f {w : α | ∃ σ ∈ closedStar K {v}, w ∈ σ} := Iff.rfl

/-- A simplicial map `f` is locally injective iff `Finset.image f` is injective on the faces of
`closedStar K {v}` for every vertex `v` with `{v} ∈ K`. -/
theorem isLocallyInjective_iff_injOn_closedStar_faces [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f : SimplicialMap K L} :
    IsLocallyInjective f ↔
      ∀ v : α, ({v} : Finset α) ∈ K →
        Set.InjOn (Finset.image f) (closedStar K {v}).faces := by
  constructor
  · intro hf v hv σ hσ τ hτ himg
    refine Finset.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rcases Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem f hw) with ⟨u, hu, hfu⟩
      rwa [← hf v hv ⟨τ, hτ, hu⟩ ⟨σ, hσ, hw⟩ hfu]
    · rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem f hw) with ⟨u, hu, hfu⟩
      rwa [← hf v hv ⟨σ, hσ, hu⟩ ⟨τ, hτ, hw⟩ hfu]
  · intro hface v hv w₁ hw₁ w₂ hw₂ hfeq
    have hsing : ∀ {w : α}, (∃ σ ∈ closedStar K {v}, w ∈ σ) →
        ({w} : Finset α) ∈ (closedStar K {v}).faces := fun {w} hw ↦ by
      refine mem_closedStar_nonempty.mpr ⟨Finset.singleton_nonempty w, ?_⟩
      have heq : ({w} : Finset α) ∪ {v} = {v, w} := by ext x; simp [or_comm]
      rw [heq]; exact mem_closedStar_singleton_vertices_iff.mp hw
    exact Finset.singleton_injective
      (hface v hv (hsing hw₁) (hsing hw₂) (by simp [hfeq]))

/-- A locally injective simplicial map is injective on every face `σ ∈ K`. -/
theorem IsLocallyInjective.injOn_face [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f : SimplicialMap K L} (hf : IsLocallyInjective f) {σ : Finset α} (hσ : σ ∈ K) :
    Set.InjOn f (σ : Set α) := by
  intro u hu w hw hfeq
  have hσstar : σ ∈ closedStar K {u} := mem_closedStar.mpr
    ⟨hσ, by rwa [Finset.union_singleton, Finset.insert_eq_of_mem hu]⟩
  exact hf u (singleton_mem_of_mem hσ hu) ⟨σ, hσstar, hu⟩ ⟨σ, hσstar, hw⟩ hfeq

/-- A locally injective simplicial map preserves the cardinality of every face `σ ∈ K`. -/
theorem IsLocallyInjective.card_image_eq [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f : SimplicialMap K L} (hf : IsLocallyInjective f) {σ : Finset α} (hσ : σ ∈ K) :
    (σ.image f).card = σ.card :=
  Finset.card_image_of_injOn (hf.injOn_face hσ)

/-- Every globally injective simplicial map is locally injective. -/
theorem IsLocallyInjective.of_injective [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f : SimplicialMap K L} (hf : Function.Injective f) : IsLocallyInjective f :=
  fun _ _ ↦ hf.injOn

/-- The identity simplicial map is locally injective. -/
theorem isLocallyInjective_id [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    IsLocallyInjective (SimplicialMap.id K) :=
  IsLocallyInjective.of_injective (by rw [SimplicialMap.coe_id]; exact Function.injective_id)

/-- The composition of two locally injective simplicial maps is locally injective. -/
theorem IsLocallyInjective.comp [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {M : PreAbstractSimplicialComplex γ}
    {g : SimplicialMap L M} {f : SimplicialMap K L}
    (hg : IsLocallyInjective g) (hf : IsLocallyInjective f) :
    IsLocallyInjective (g.comp f) := by
  intro v hv w₁ hw₁ w₂ hw₂ hgf
  have hfv : ({f v} : Finset β) ∈ L := by simpa using f.map_face hv
  have hmap : ∀ {w : α}, (∃ σ ∈ closedStar K {v}, w ∈ σ) →
      ∃ τ ∈ closedStar L {f v}, f w ∈ τ := fun hw ↦ by
    rw [mem_closedStar_singleton_vertices_iff]
    simpa [Finset.image_insert] using f.map_face (mem_closedStar_singleton_vertices_iff.mp hw)
  rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply] at hgf
  exact hf v hv hw₁ hw₂ (hg (f v) hfv (hmap hw₁) (hmap hw₂) hgf)

end LocallyInjective

section SimplicialEquivAndAut

variable {α β γ : Type*}
variable {K : PreAbstractSimplicialComplex α}
variable {L : PreAbstractSimplicialComplex β}
variable {M : PreAbstractSimplicialComplex γ}

/-- A simplicial equivalence between pre-abstract simplicial complexes is a bijection on ambient
vertex types preserving and reflecting faces. -/
@[ext]
structure SimplicialEquiv (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) where
  /-- The underlying bijection on ambient vertex types. -/
  toEquiv : α ≃ β
  /-- A finite set of vertices is a face of `K` iff its image under `toEquiv` is a face of `L`. -/
  map_mem_iff' : ∀ σ : Finset α, σ.map toEquiv.toEmbedding ∈ L ↔ σ ∈ K

namespace SimplicialEquiv

/-- `SimplicialEquiv` is an `EquivLike` (and hence `FunLike`) type of bijections. -/
instance : EquivLike (SimplicialEquiv K L) α β where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

@[simp] lemma coe_toEquiv (e : SimplicialEquiv K L) : ⇑e.toEquiv = e := rfl

/-- A simplicial equivalence preserves and reflects faces via `Finset.map`. -/
@[simp, grind =] theorem map_mem_iff (e : SimplicialEquiv K L) (σ : Finset α) :
    σ.map e.toEquiv.toEmbedding ∈ L ↔ σ ∈ K := e.map_mem_iff' σ

/-- Over `[DecidableEq β]`, a simplicial equivalence preserves and reflects faces via
`Finset.image`. -/
@[simp, grind =] theorem image_mem_iff [DecidableEq β] (e : SimplicialEquiv K L) (σ : Finset α) :
    σ.image e ∈ L ↔ σ ∈ K := by
  rw [← e.map_mem_iff σ, Finset.map_eq_image]; rfl

/-- The identity simplicial equivalence on `K`. -/
def refl (K : PreAbstractSimplicialComplex α) : SimplicialEquiv K K where
  toEquiv := Equiv.refl α
  map_mem_iff' σ := by simp

@[simp, grind =] lemma refl_apply (x : α) : refl K x = x := rfl

/-- The inverse of a simplicial equivalence. -/
def symm (e : SimplicialEquiv K L) : SimplicialEquiv L K where
  toEquiv := e.toEquiv.symm
  map_mem_iff' τ := by
    rw [← e.map_mem_iff]
    have hmap : (τ.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding = τ := by
      ext y; simp
    rw [hmap]

@[simp, grind =] lemma symm_apply_apply (e : SimplicialEquiv K L) (x : α) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (e : SimplicialEquiv K L) (y : β) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] lemma symm_symm (e : SimplicialEquiv K L) : e.symm.symm = e :=
  SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)

/-- Composition of simplicial equivalences, applying `e₁` followed by `e₂`. -/
def trans (e₁ : SimplicialEquiv K L) (e₂ : SimplicialEquiv L M) : SimplicialEquiv K M where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mem_iff' σ := by
    rw [← e₁.map_mem_iff, ← e₂.map_mem_iff, Finset.map_map]; rfl

@[simp, grind =] lemma trans_apply (e₁ : SimplicialEquiv K L) (e₂ : SimplicialEquiv L M) (x : α) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Coerce a simplicial equivalence to a simplicial map. -/
def toSimplicialMap [DecidableEq β] (e : SimplicialEquiv K L) : SimplicialMap K L where
  toFun := e
  map_face' σ hσ := (e.image_mem_iff σ).mpr hσ

lemma toSimplicialMap_def [DecidableEq β] (e : SimplicialEquiv K L) :
    e.toSimplicialMap = { toFun := e, map_face' := fun σ hσ ↦ (e.image_mem_iff σ).mpr hσ } := rfl

@[simp, grind =] lemma toSimplicialMap_apply [DecidableEq β] (e : SimplicialEquiv K L) (x : α) :
    e.toSimplicialMap x = e x := rfl

/-- Every simplicial equivalence induces a locally injective simplicial map. -/
theorem isLocallyInjective_toSimplicialMap [DecidableEq α] [DecidableEq β]
    (e : SimplicialEquiv K L) : IsLocallyInjective e.toSimplicialMap :=
  IsLocallyInjective.of_injective (EquivLike.injective e)

end SimplicialEquiv

/-- The automorphism group carrier of a simplicial precomplex `K`. -/
abbrev SimplicialAut (K : PreAbstractSimplicialComplex α) := SimplicialEquiv K K

/-- Group structure on `SimplicialAut K` under composition `(f * g) x = f (g x)`. -/
instance (K : PreAbstractSimplicialComplex α) : Group (SimplicialAut K) where
  one := SimplicialEquiv.refl K
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
  one_mul _ := SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
  mul_one _ := SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
  inv_mul_cancel f := SimplicialEquiv.ext (Equiv.ext f.symm_apply_apply)

namespace SimplicialAut

lemma one_def : (1 : SimplicialAut K) = SimplicialEquiv.refl K := rfl
lemma mul_def (f g : SimplicialAut K) : f * g = g.trans f := rfl
lemma inv_def (f : SimplicialAut K) : f⁻¹ = f.symm := rfl

@[simp, grind =] lemma one_apply (x : α) : (1 : SimplicialAut K) x = x := rfl
@[simp, grind =] lemma mul_apply (f g : SimplicialAut K) (x : α) : (f * g) x = f (g x) := rfl
@[simp] lemma inv_apply_self (f : SimplicialAut K) (x : α) : f⁻¹ (f x) = x := f.symm_apply_apply x
@[simp] lemma apply_inv_self (f : SimplicialAut K) (x : α) : f (f⁻¹ x) = x := f.apply_symm_apply x

/-- The pointwise stabilizer of a vertex subset `X` in `SimplicialAut K`. -/
def pointwiseStabilizer (K : PreAbstractSimplicialComplex α) (X : Set α) :
    Subgroup (SimplicialAut K) where
  carrier := {f : SimplicialAut K | ∀ x ∈ X, f x = x}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg x hx := by rw [mul_apply, hg x hx, hf x hx]
  inv_mem' {f} hf x hx := by
    calc f⁻¹ x = f⁻¹ (f x) := congrArg (fun y ↦ f⁻¹ y) (hf x hx).symm
      _ = x := inv_apply_self f x

lemma pointwiseStabilizer_def (K : PreAbstractSimplicialComplex α) (X : Set α) :
    (pointwiseStabilizer K X : Set (SimplicialAut K)) = {f | ∀ x ∈ X, f x = x} := rfl

@[simp, grind =] lemma mem_pointwiseStabilizer_iff {X : Set α} {f : SimplicialAut K} :
    f ∈ pointwiseStabilizer K X ↔ ∀ x ∈ X, f x = x := Iff.rfl

/-- The pointwise stabilizer of `Set.univ` is the trivial subgroup `⊥`. -/
@[simp] theorem pointwiseStabilizer_univ (K : PreAbstractSimplicialComplex α) :
    pointwiseStabilizer K Set.univ = ⊥ := by
  ext f
  simp only [mem_pointwiseStabilizer_iff, Set.mem_univ, forall_true_left, Subgroup.mem_bot]
  exact ⟨fun h ↦ SimplicialEquiv.ext (Equiv.ext h), fun h x ↦ by rw [h, one_apply]⟩

end SimplicialAut

/-- A subset `X` of ambient vertices is a **finite rigid set** of `K` if `X` is finite, its
pointwise stabilizer in `SimplicialAut K` is finite, and every locally injective simplicial map
from `K.induceOn X` into `K` extends to a global automorphism in `SimplicialAut K`. -/
def IsFiniteRigidSet [DecidableEq α] (K : PreAbstractSimplicialComplex α) (X : Set α) : Prop :=
  X.Finite ∧ (SimplicialAut.pointwiseStabilizer K X : Set (SimplicialAut K)).Finite ∧
    ∀ φ : SimplicialMap (K.induceOn X) K, IsLocallyInjective φ →
      ∃ f : SimplicialAut K, ∀ x ∈ X, f x = φ x

lemma isFiniteRigidSet_def [DecidableEq α] (K : PreAbstractSimplicialComplex α) (X : Set α) :
    IsFiniteRigidSet K X =
      (X.Finite ∧ (SimplicialAut.pointwiseStabilizer K X : Set (SimplicialAut K)).Finite ∧
        ∀ φ : SimplicialMap (K.induceOn X) K, IsLocallyInjective φ →
          ∃ f : SimplicialAut K, ∀ x ∈ X, f x = φ x) := rfl

@[simp, grind =] lemma isFiniteRigidSet_iff [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {X : Set α} :
    IsFiniteRigidSet K X ↔
      X.Finite ∧ (SimplicialAut.pointwiseStabilizer K X : Set (SimplicialAut K)).Finite ∧
        ∀ φ : SimplicialMap (K.induceOn X) K, IsLocallyInjective φ →
          ∃ f : SimplicialAut K, ∀ x ∈ X, f x = φ x := Iff.rfl

/-- Uniqueness of extensions up to `pointwiseStabilizer K X`: if `f, g : SimplicialAut K` agree
with `φ` on `X`, then `f⁻¹ * g ∈ pointwiseStabilizer K X` and `g = f * (f⁻¹ * g)`. -/
theorem inv_mul_mem_pointwiseStabilizer_of_eqOn {X : Set α} {φ : α → α}
    {f g : SimplicialAut K} (hf : ∀ x ∈ X, f x = φ x) (hg : ∀ x ∈ X, g x = φ x) :
    f⁻¹ * g ∈ SimplicialAut.pointwiseStabilizer K X ∧ g = f * (f⁻¹ * g) := by
  refine ⟨fun x hx ↦ ?_, (mul_inv_cancel_left f g).symm⟩
  rw [SimplicialAut.mul_apply, hg x hx, ← hf x hx, SimplicialAut.inv_apply_self]

end SimplicialEquivAndAut

end PreAbstractSimplicialComplex

namespace SimpleGraph

section CliqueComplexAut

variable {α β : Type*}

/-- The automorphism group of a simple graph `G`, defined as self-isomorphisms `G ≃g G`. -/
abbrev Aut (G : SimpleGraph α) := G ≃g G

/-- Restricting `G.cliqueComplex.toPreAbstractSimplicialComplex` to `X` gives
`G.supportedCliqueComplex X`. -/
theorem restrict_cliqueComplex_toPre (G : SimpleGraph α) (X : Set α) :
    G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X = G.supportedCliqueComplex X := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_induceOn_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_cliqueComplex_iff, mem_supportedCliqueComplex_iff]
  tauto

/-- A graph isomorphism `e : G ≃g H` induces a simplicial equivalence between Whitney clique
complexes. -/
def Iso.toCliqueComplexEquiv {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      G.cliqueComplex.toPreAbstractSimplicialComplex
      H.cliqueComplex.toPreAbstractSimplicialComplex where
  toEquiv := e.toEquiv
  map_mem_iff' σ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_cliqueComplex_iff, mem_cliqueComplex_iff, Finset.map_nonempty]
    refine and_congr_right fun _ ↦ ?_
    rw [Finset.coe_map]
    refine ⟨fun hcl u hu v hv hne ↦
      e.map_adj_iff.mp (hcl ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne hne)), ?_⟩
    rintro hcl _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact e.map_adj_iff.mpr (hcl hu hv fun h ↦ hne (congrArg e h))

lemma Iso.toCliqueComplexEquiv_def {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    e.toCliqueComplexEquiv.toEquiv = e.toEquiv := rfl

@[simp, grind =] lemma Iso.toCliqueComplexEquiv_apply {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (x : α) : e.toCliqueComplexEquiv x = e x := rfl

/-- Recover a graph isomorphism `G ≃g H` from a simplicial equivalence between Whitney clique
complexes. -/
def Iso.ofCliqueComplexEquiv {G : SimpleGraph α} {H : SimpleGraph β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      G.cliqueComplex.toPreAbstractSimplicialComplex
      H.cliqueComplex.toPreAbstractSimplicialComplex) : G ≃g H where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    classical
    by_cases huv : u = v
    · subst huv; simp
    · have hne : e u ≠ e v := (EquivLike.injective e).ne huv
      have hpair : ({u, v} : Finset α).map e.toEquiv.toEmbedding = {e u, e v} := by ext y; simp
      have hmem := e.map_mem_iff ({u, v} : Finset α)
      rw [hpair, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_cliqueComplex_iff, mem_cliqueComplex_iff] at hmem
      simpa [Finset.insert_nonempty, isClique_pair, huv, hne] using hmem

@[simp, grind =] lemma Iso.ofCliqueComplexEquiv_apply {G : SimpleGraph α} {H : SimpleGraph β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      G.cliqueComplex.toPreAbstractSimplicialComplex
      H.cliqueComplex.toPreAbstractSimplicialComplex) (x : α) :
    Iso.ofCliqueComplexEquiv e x = e x := rfl

/-- Canonical group isomorphism between `G.Aut` and automorphisms of the Whitney clique complex
`G.cliqueComplex.toPreAbstractSimplicialComplex`. -/
def Aut.toCliqueComplexAut (G : SimpleGraph α) :
    G.Aut ≃* PreAbstractSimplicialComplex.SimplicialAut
      G.cliqueComplex.toPreAbstractSimplicialComplex where
  toFun e := e.toCliqueComplexEquiv
  invFun e := Iso.ofCliqueComplexEquiv e
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := PreAbstractSimplicialComplex.SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := PreAbstractSimplicialComplex.SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)

lemma Aut.toCliqueComplexAut_def (G : SimpleGraph α) (e : G.Aut) :
    Aut.toCliqueComplexAut G e = e.toCliqueComplexEquiv := rfl

@[simp, grind =] lemma Aut.toCliqueComplexAut_apply (G : SimpleGraph α) (e : G.Aut) (x : α) :
    Aut.toCliqueComplexAut G e x = e x := rfl

@[simp, grind =] lemma Aut.toCliqueComplexAut_symm_apply (G : SimpleGraph α)
    (e : PreAbstractSimplicialComplex.SimplicialAut G.cliqueComplex.toPreAbstractSimplicialComplex)
    (x : α) : (Aut.toCliqueComplexAut G).symm e x = e x := rfl

end CliqueComplexAut

section LocallyInjectiveOn

variable {α : Type*}

/-- A vertex map `φ : α → α` is **locally injective on `X`** in `G` if it preserves adjacency on
`X` and is injective on `{w ∈ X | w = v ∨ G.Adj v w}` for every `v ∈ X`. -/
def IsLocallyInjectiveOn (G : SimpleGraph α) (X : Set α) (φ : α → α) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → G.Adj (φ x) (φ y)) ∧
    ∀ v ∈ X, Set.InjOn φ {w ∈ X | w = v ∨ G.Adj v w}

lemma isLocallyInjectiveOn_def (G : SimpleGraph α) (X : Set α) (φ : α → α) :
    G.IsLocallyInjectiveOn X φ =
      ((∀ x ∈ X, ∀ y ∈ X, G.Adj x y → G.Adj (φ x) (φ y)) ∧
        ∀ v ∈ X, Set.InjOn φ {w ∈ X | w = v ∨ G.Adj v w}) := rfl

@[simp, grind =] lemma isLocallyInjectiveOn_iff {G : SimpleGraph α} {X : Set α} {φ : α → α} :
    G.IsLocallyInjectiveOn X φ ↔
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → G.Adj (φ x) (φ y)) ∧
        ∀ v ∈ X, Set.InjOn φ {w ∈ X | w = v ∨ G.Adj v w} := Iff.rfl

/-- Every graph automorphism is locally injective on every vertex subset `X`. -/
theorem IsLocallyInjectiveOn.of_aut {G : SimpleGraph α} (f : G.Aut) (X : Set α) :
    G.IsLocallyInjectiveOn X f :=
  ⟨fun _ _ _ _ hadj ↦ f.map_adj_iff.mpr hadj, fun _ _ ↦ f.injective.injOn⟩

/-- Local injectivity on `X` restricts to any subset `Y ⊆ X`. -/
theorem IsLocallyInjectiveOn.mono {G : SimpleGraph α} {X Y : Set α} {φ : α → α}
    (h : G.IsLocallyInjectiveOn X φ) (hYX : Y ⊆ X) : G.IsLocallyInjectiveOn Y φ := by
  refine ⟨fun x hx y hy hadj ↦ h.1 x (hYX hx) y (hYX hy) hadj, fun v hv ↦ ?_⟩
  exact (h.2 v (hYX hv)).mono fun _ hmem ↦ And.intro (hYX hmem.1) hmem.2

private theorem closedStar_restrict_cliqueComplex_vertices [DecidableEq α]
    (G : SimpleGraph α) (X : Set α) {v : α} (hv : v ∈ X) :
    {w : α | ∃ σ ∈ PreAbstractSimplicialComplex.closedStar
      (G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X) {v}, w ∈ σ} =
      {w ∈ X | w = v ∨ G.Adj v w} := by
  ext w
  rw [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_closedStar_singleton_vertices_iff,
    PreAbstractSimplicialComplex.mem_induceOn_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_cliqueComplex_iff, Set.mem_ofPred_eq]
  simp only [Finset.insert_nonempty, true_and, Finset.coe_insert, Finset.coe_singleton,
    Set.insert_subset_iff, Set.singleton_subset_iff, isClique_pair, hv, true_and]
  by_cases hwv : w = v
  · subst hwv; simp [hv]
  · simp [hwv, Ne.symm hwv, and_comm]

/-- A map `φ` satisfying `G.IsLocallyInjectiveOn X φ` induces a simplicial map from the restricted
clique complex to `G.cliqueComplex`. -/
def IsLocallyInjectiveOn.toSimplicialMap [DecidableEq α] {G : SimpleGraph α} {X : Set α}
    {φ : α → α} (h : G.IsLocallyInjectiveOn X φ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X)
      G.cliqueComplex.toPreAbstractSimplicialComplex where
  toFun := φ
  map_face' σ hσ := by
    rw [PreAbstractSimplicialComplex.mem_induceOn_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff]
    refine ⟨hσ.1.1.image φ, fun y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    exact h.1 x₁ (hσ.2 hx₁) x₂ (hσ.2 hx₂) (hσ.1.2 hx₁ hx₂ fun heq ↦ hne (congrArg φ heq))

@[simp, grind =] lemma IsLocallyInjectiveOn.toSimplicialMap_apply [DecidableEq α]
    {G : SimpleGraph α} {X : Set α} {φ : α → α} (h : G.IsLocallyInjectiveOn X φ) (x : α) :
    h.toSimplicialMap x = φ x := rfl

/-- A simplicial map on the restricted clique complex is locally injective iff its underlying
vertex function satisfies `G.IsLocallyInjectiveOn X`. -/
theorem isLocallyInjective_simplicialMap_iff_isLocallyInjectiveOn [DecidableEq α]
    {G : SimpleGraph α} {X : Set α}
    (ψ : PreAbstractSimplicialComplex.SimplicialMap
      (G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X)
      G.cliqueComplex.toPreAbstractSimplicialComplex) :
    PreAbstractSimplicialComplex.IsLocallyInjective ψ ↔ G.IsLocallyInjectiveOn X ψ := by
  constructor
  · intro hψ
    refine ⟨fun x hx y hy hadj ↦ ?_, fun v hv ↦ ?_⟩
    · have hxy : ({x, y} : Finset α) ∈
          G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X := by
        rw [PreAbstractSimplicialComplex.mem_induceOn_iff,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff]
        exact ⟨⟨Finset.insert_nonempty x {y}, by simp [hadj]⟩,
          by simp [Set.insert_subset_iff, hx, hy]⟩
      have hface := ψ.map_face hxy
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_cliqueComplex_iff] at hface
      have hne : ψ x ≠ ψ y :=
        (hψ.injOn_face hxy).ne (Finset.mem_insert_self x {y})
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hadj.ne
      exact hface.2 (Finset.mem_image_of_mem ψ (Finset.mem_insert_self x {y}))
        (Finset.mem_image_of_mem ψ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hne
    · have hvK : ({v} : Finset α) ∈
          G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X := by
        rw [PreAbstractSimplicialComplex.mem_induceOn_iff,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff]
        exact ⟨⟨Finset.singleton_nonempty v, by simp⟩, by simp [hv]⟩
      rw [← closedStar_restrict_cliqueComplex_vertices G X hv]
      exact hψ v hvK
  · intro hφ v hvK
    have hv : v ∈ X := (PreAbstractSimplicialComplex.mem_induceOn_iff.mp hvK).2
      (Finset.mem_singleton_self v)
    rw [closedStar_restrict_cliqueComplex_vertices G X hv]
    exact hφ.2 v hv

/-- `G.IsLocallyInjectiveOn X φ` holds iff `φ` is the underlying function of a locally injective
simplicial map from `G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X` into
`G.cliqueComplex.toPreAbstractSimplicialComplex`. -/
theorem isLocallyInjectiveOn_iff_exists_simplicialMap [DecidableEq α]
    {G : SimpleGraph α} {X : Set α} {φ : α → α} :
    G.IsLocallyInjectiveOn X φ ↔
      ∃ ψ : PreAbstractSimplicialComplex.SimplicialMap
        (G.cliqueComplex.toPreAbstractSimplicialComplex.induceOn X)
        G.cliqueComplex.toPreAbstractSimplicialComplex,
        ⇑ψ = φ ∧ PreAbstractSimplicialComplex.IsLocallyInjective ψ :=
  ⟨fun h ↦ ⟨h.toSimplicialMap, rfl,
      (isLocallyInjective_simplicialMap_iff_isLocallyInjectiveOn h.toSimplicialMap).mpr h⟩,
    fun ⟨ψ, hcoe, hψ⟩ ↦ hcoe ▸ (isLocallyInjective_simplicialMap_iff_isLocallyInjectiveOn ψ).mp hψ⟩

end LocallyInjectiveOn

section DeterminationAndDetectableNonAdj

variable {α β : Type*}

/-- The set of vertices of `G` adjacent to every vertex in `A`. -/
def determinedSet (G : SimpleGraph α) (A : Set α) : Set α := {γ | ∀ a ∈ A, G.Adj γ a}

lemma determinedSet_def (G : SimpleGraph α) (A : Set α) :
    G.determinedSet A = {γ | ∀ a ∈ A, G.Adj γ a} := rfl

@[simp, grind =] lemma mem_determinedSet_iff {G : SimpleGraph α} {A : Set α} {γ : α} :
    γ ∈ G.determinedSet A ↔ ∀ a ∈ A, G.Adj γ a := Iff.rfl

/-- `A` is a **filling set** of `G` if every vertex `γ` has a distinct non-adjacent vertex in
`A`. -/
def IsFillingSet (G : SimpleGraph α) (A : Set α) : Prop :=
  ∀ γ : α, ∃ a ∈ A, γ ≠ a ∧ ¬ G.Adj γ a

lemma isFillingSet_def (G : SimpleGraph α) (A : Set α) :
    G.IsFillingSet A = ∀ γ : α, ∃ a ∈ A, γ ≠ a ∧ ¬ G.Adj γ a := rfl

@[simp, grind =] lemma isFillingSet_iff {G : SimpleGraph α} {A : Set α} :
    G.IsFillingSet A ↔ ∀ γ : α, ∃ a ∈ A, γ ≠ a ∧ ¬ G.Adj γ a := Iff.rfl

/-- Every filling set has empty determination set. -/
theorem IsFillingSet.determinedSet_eq_empty {G : SimpleGraph α} {A : Set α}
    (h : G.IsFillingSet A) : G.determinedSet A = ∅ := by
  ext γ
  simp only [mem_determinedSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨a, ha, _, hnadj⟩ := h γ
  exact ⟨a, ha, hnadj⟩

/-- `A` is an **almost-filling set** of `G` if only finitely many vertices are equal or adjacent to
every vertex of `A`. -/
def IsAlmostFillingSet (G : SimpleGraph α) (A : Set α) : Prop :=
  {β : α | ∀ a ∈ A, β = a ∨ G.Adj β a}.Finite

lemma isAlmostFillingSet_def (G : SimpleGraph α) (A : Set α) :
    G.IsAlmostFillingSet A = {β : α | ∀ a ∈ A, β = a ∨ G.Adj β a}.Finite := rfl

@[simp, grind =] lemma isAlmostFillingSet_iff {G : SimpleGraph α} {A : Set α} :
    G.IsAlmostFillingSet A ↔ {β : α | ∀ a ∈ A, β = a ∨ G.Adj β a}.Finite := Iff.rfl

/-- Every filling set is almost filling, since no vertex is equal or adjacent to all of `A`. -/
theorem IsFillingSet.isAlmostFillingSet {G : SimpleGraph α} {A : Set α}
    (h : G.IsFillingSet A) : G.IsAlmostFillingSet A := by
  have hempty : {β : α | ∀ a ∈ A, β = a ∨ G.Adj β a} = ∅ := by
    ext β
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hβ
    obtain ⟨a, ha, hne, hnadj⟩ := h β
    exact (hβ a ha).elim hne hnadj
  rw [isAlmostFillingSet_iff, hempty]
  exact Set.finite_empty

/-- Every almost-filling set has a finite determination set. -/
theorem IsAlmostFillingSet.finite_determinedSet {G : SimpleGraph α} {A : Set α}
    (h : G.IsAlmostFillingSet A) : (G.determinedSet A).Finite :=
  h.subset fun _ hβ a ha ↦ Or.inr (hβ a ha)

/-- A finite set is almost filling iff its determination set is finite. -/
theorem isAlmostFillingSet_iff_finite_determinedSet_of_finite {G : SimpleGraph α} {A : Set α}
    (hAfin : A.Finite) : G.IsAlmostFillingSet A ↔ (G.determinedSet A).Finite := by
  refine ⟨IsAlmostFillingSet.finite_determinedSet, fun hdet ↦ (hAfin.union hdet).subset ?_⟩
  intro β hβ
  by_cases hβA : β ∈ A
  · exact Or.inl hβA
  · exact Or.inr fun a ha ↦ (hβ a ha).resolve_left fun heq ↦ hβA (heq ▸ ha)

/-- In a `k`-clique-free graph, a set is almost filling iff its determination set is finite. -/
theorem isAlmostFillingSet_iff_finite_determinedSet_of_cliqueFree {G : SimpleGraph α} {A : Set α}
    {k : ℕ} (hfree : G.CliqueFree k) : G.IsAlmostFillingSet A ↔ (G.determinedSet A).Finite := by
  refine ⟨IsAlmostFillingSet.finite_determinedSet, fun hdet ↦ ?_⟩
  have hcl : G.IsClique ({β ∈ A | ∀ a ∈ A, β = a ∨ G.Adj β a}) := fun x hx y hy hne ↦
    (hx.2 y hy.1).resolve_left hne
  have hSfin : ({β ∈ A | ∀ a ∈ A, β = a ∨ G.Adj β a}).Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, ht_card⟩ := (Set.Infinite.exists_subset_card_eq hinf k)
    exact hfree t ⟨hcl.subset ht_sub, ht_card⟩
  refine (hSfin.union hdet).subset fun β hβ ↦ ?_
  by_cases hβA : β ∈ A
  · exact Or.inl ⟨hβA, hβ⟩
  · exact Or.inr fun a ha ↦ (hβ a ha).resolve_left fun heq ↦ hβA (heq ▸ ha)

/-- `A` **uniquely determines** `β` in `G` if `β` is the unique vertex adjacent to all of `A`. -/
def UniquelyDetermines (G : SimpleGraph α) (A : Set α) (β : α) : Prop := G.determinedSet A = {β}

lemma uniquelyDetermines_def (G : SimpleGraph α) (A : Set α) (β : α) :
    G.UniquelyDetermines A β = (G.determinedSet A = {β}) := rfl

@[simp, grind =] lemma uniquelyDetermines_iff {G : SimpleGraph α} {A : Set α} {β : α} :
    G.UniquelyDetermines A β ↔ G.determinedSet A = {β} := Iff.rfl

/-- Every finite set that uniquely determines a vertex is almost filling. -/
theorem UniquelyDetermines.isAlmostFillingSet {G : SimpleGraph α} {A : Set α} {β : α}
    (h : G.UniquelyDetermines A β) (hAfin : A.Finite) : G.IsAlmostFillingSet A :=
  (isAlmostFillingSet_iff_finite_determinedSet_of_finite hAfin).mpr (h ▸ Set.finite_singleton β)

/-- In a `k`-clique-free graph, any set that uniquely determines a vertex is almost filling. -/
theorem UniquelyDetermines.isAlmostFillingSet_of_cliqueFree {G : SimpleGraph α} {A : Set α} {β : α}
    {k : ℕ} (h : G.UniquelyDetermines A β) (hfree : G.CliqueFree k) : G.IsAlmostFillingSet A :=
  (isAlmostFillingSet_iff_finite_determinedSet_of_cliqueFree hfree).mpr (h ▸ Set.finite_singleton β)

/-- Distinct non-adjacent vertices `α₀, β₀ ∈ X` are **detectably non-adjacent** of size `ξ` in `X`
if they belong to `ξ`-cliques `Pα, Pβ ⊆ X` sharing all other vertices. -/
def IsDetectableNonAdj (G : SimpleGraph α) (X : Set α) (ξ : ℕ) (α₀ β₀ : α) : Prop :=
  α₀ ∈ X ∧ β₀ ∈ X ∧ α₀ ≠ β₀ ∧ ¬ G.Adj α₀ β₀ ∧
    ∃ Pα Pβ : Finset α,
      (Pα : Set α) ⊆ X ∧ (Pβ : Set α) ⊆ X ∧
      G.IsNClique ξ Pα ∧ G.IsNClique ξ Pβ ∧
      α₀ ∈ Pα ∧ β₀ ∈ Pβ ∧
      ∀ γ, (γ ∈ Pα ∧ γ ≠ α₀) ↔ (γ ∈ Pβ ∧ γ ≠ β₀)

lemma isDetectableNonAdj_def (G : SimpleGraph α) (X : Set α) (ξ : ℕ) (α₀ β₀ : α) :
    G.IsDetectableNonAdj X ξ α₀ β₀ =
      (α₀ ∈ X ∧ β₀ ∈ X ∧ α₀ ≠ β₀ ∧ ¬ G.Adj α₀ β₀ ∧
        ∃ Pα Pβ : Finset α,
          (Pα : Set α) ⊆ X ∧ (Pβ : Set α) ⊆ X ∧
          G.IsNClique ξ Pα ∧ G.IsNClique ξ Pβ ∧
          α₀ ∈ Pα ∧ β₀ ∈ Pβ ∧
          ∀ γ, (γ ∈ Pα ∧ γ ≠ α₀) ↔ (γ ∈ Pβ ∧ γ ≠ β₀)) := rfl

/-- Over `[DecidableEq α]`, the shared-vertex condition in `IsDetectableNonAdj` is equivalent to
`Pα.erase α₀ = Pβ.erase β₀`. -/
theorem isDetectableNonAdj_iff_erase [DecidableEq α]
    {G : SimpleGraph α} {X : Set α} {ξ : ℕ} {α₀ β₀ : α} :
    G.IsDetectableNonAdj X ξ α₀ β₀ ↔
      α₀ ∈ X ∧ β₀ ∈ X ∧ α₀ ≠ β₀ ∧ ¬ G.Adj α₀ β₀ ∧
        ∃ Pα Pβ : Finset α,
          (Pα : Set α) ⊆ X ∧ (Pβ : Set α) ⊆ X ∧
          G.IsNClique ξ Pα ∧ G.IsNClique ξ Pβ ∧
          α₀ ∈ Pα ∧ β₀ ∈ Pβ ∧ Pα.erase α₀ = Pβ.erase β₀ := by
  rw [isDetectableNonAdj_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp [Finset.ext_iff, Finset.mem_erase, and_comm]

/-- In a `(ξ + 1)`-clique-free graph with `2 ≤ ξ`, a locally injective map on `X` sends any
detectably non-adjacent pair in `X` to a distinct, non-adjacent, detectably non-adjacent pair in
`φ '' X`. -/
theorem isDetectableNonAdj_map_of_isLocallyInjectiveOn {G : SimpleGraph α} {X : Set α} {ξ : ℕ}
    {φ : α → α} {α₀ β₀ : α} (hξ : 2 ≤ ξ) (hfree : G.CliqueFree (ξ + 1))
    (hφ : G.IsLocallyInjectiveOn X φ) (hdet : G.IsDetectableNonAdj X ξ α₀ β₀) :
    φ α₀ ≠ φ β₀ ∧ ¬ G.Adj (φ α₀) (φ β₀) ∧ G.IsDetectableNonAdj (φ '' X) ξ (φ α₀) (φ β₀) := by
  classical
  obtain ⟨hαX, hβX, hne, _, Pα, Pβ, hPαX, hPβX, hPα, hPβ, hαP, hβP, herase⟩ :=
    isDetectableNonAdj_iff_erase.mp hdet
  have hcard_er : (Pα.erase α₀).card = ξ - 1 := by
    rw [Finset.card_erase_of_mem hαP, hPα.card_eq]
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < (Pα.erase α₀).card)
  have hγ₀α : γ₀ ≠ α₀ ∧ γ₀ ∈ Pα := Finset.mem_erase.mp hγ₀
  have hγ₀β : γ₀ ≠ β₀ ∧ γ₀ ∈ Pβ := Finset.mem_erase.mp (herase ▸ hγ₀)
  have hφne : φ α₀ ≠ φ β₀ := (hφ.2 γ₀ (hPαX hγ₀α.2)).ne
    ⟨hαX, Or.inr (hPα.isClique hγ₀α.2 hαP hγ₀α.1)⟩
    ⟨hβX, Or.inr (hPβ.isClique hγ₀β.2 hβP hγ₀β.1)⟩ hne
  have hinj_cl : ∀ {P : Finset α}, (P : Set α) ⊆ X → G.IsClique (P : Set α) →
      Set.InjOn φ (P : Set α) := fun hPX hcl u hu v hv hfeq ↦ by
    by_contra huv
    exact (hφ.1 u (hPX hu) v (hPX hv) (hcl hu hv huv)).ne hfeq
  have hQ_cl : ∀ {P : Finset α}, (P : Set α) ⊆ X → G.IsNClique ξ P →
      G.IsNClique ξ (P.image φ) := fun hPX hP ↦
    ⟨fun y₁ hy₁ y₂ hy₂ hneq ↦ by
      rcases Finset.mem_image.mp hy₁ with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨v, hv, rfl⟩
      exact hφ.1 u (hPX hu) v (hPX hv) (hP.isClique hu hv fun h ↦ hneq (congrArg φ h)),
     by rw [Finset.card_image_of_injOn (hinj_cl hPX hP.isClique), hP.card_eq]⟩
  have hQα : G.IsNClique ξ (Pα.image φ) := hQ_cl hPαX hPα
  have hQβ : G.IsNClique ξ (Pβ.image φ) := hQ_cl hPβX hPβ
  have hQ_erase : (Pα.image φ).erase (φ α₀) = (Pβ.image φ).erase (φ β₀) := by
    have himg_er : ∀ {P : Finset α} {x : α}, (P : Set α) ⊆ X → G.IsClique (P : Set α) →
        x ∈ P → (P.image φ).erase (φ x) = (P.erase x).image φ := fun hPX hcl hx ↦ by
      ext y; simp only [Finset.mem_erase, Finset.mem_image]
      exact ⟨fun ⟨hyne, u, hu, h⟩ ↦ ⟨u, ⟨fun hux ↦ hyne (h ▸ congrArg φ hux), hu⟩, h⟩,
        fun ⟨u, ⟨hux, hu⟩, h⟩ ↦ ⟨h ▸ (hinj_cl hPX hcl).ne hu hx hux, u, hu, h⟩⟩
    rw [himg_er hPαX hPα.isClique hαP, himg_er hPβX hPβ.isClique hβP, herase]
  have hφnadj : ¬ G.Adj (φ α₀) (φ β₀) := by
    intro hadj
    have hnotmem : φ β₀ ∉ Pα.image φ := fun hmem ↦ by
      have hmem' : φ β₀ ∈ (Pβ.image φ).erase (φ β₀) :=
        hQ_erase ▸ Finset.mem_erase.mpr ⟨hφne.symm, hmem⟩
      exact (Finset.mem_erase.mp hmem').1 rfl
    refine hfree (insert (φ β₀) (Pα.image φ)) ⟨?_, by
      rw [Finset.card_insert_of_notMem hnotmem, hQα.card_eq]⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · by_cases hyα : y = φ α₀
      · subst hyα; exact hadj.symm
      · have hyβ : y ∈ (Pβ.image φ).erase (φ β₀) :=
          hQ_erase ▸ Finset.mem_erase.mpr ⟨hyα, hy⟩
        exact hQβ.isClique (Finset.mem_image_of_mem φ hβP) (Finset.mem_erase.mp hyβ).2 hxy
    · by_cases hxα : x = φ α₀
      · subst hxα; exact hadj
      · have hxβ : x ∈ (Pβ.image φ).erase (φ β₀) :=
          hQ_erase ▸ Finset.mem_erase.mpr ⟨hxα, hx⟩
        exact hQβ.isClique (Finset.mem_erase.mp hxβ).2 (Finset.mem_image_of_mem φ hβP) hxy
    · exact hQα.isClique hx hy hxy
  refine ⟨hφne, hφnadj, isDetectableNonAdj_iff_erase.mpr
    ⟨⟨α₀, hαX, rfl⟩, ⟨β₀, hβX, rfl⟩, hφne, hφnadj, Pα.image φ, Pβ.image φ, ?_, ?_,
      hQα, hQβ, Finset.mem_image_of_mem φ hαP, Finset.mem_image_of_mem φ hβP, hQ_erase⟩⟩
  · rw [Finset.coe_image]; exact Set.image_mono hPαX
  · rw [Finset.coe_image]; exact Set.image_mono hPβX

/-- If a locally injective map `φ` on `X` agrees with `f : G.Aut` on `A ⊆ X`, then `φ` maps any
vertex in `G.determinedSet A ∩ X` into `f '' G.determinedSet A`. -/
theorem mem_determinedSet_image_of_eqOn {G : SimpleGraph α} {A B X : Set α} {φ : α → α} {β : α}
    (hB : G.determinedSet A = B) (hAX : A ⊆ X) (hβ : β ∈ B ∩ X)
    (hφ : G.IsLocallyInjectiveOn X φ) (f : G.Aut) (heq : ∀ a ∈ A, φ a = f a) :
    φ β ∈ f '' B := by
  refine ⟨f.symm (φ β), ?_, f.apply_symm_apply (φ β)⟩
  rw [← hB, mem_determinedSet_iff]
  intro a ha
  have hadj : G.Adj (φ β) (f a) := by
    rw [← heq a ha]
    exact hφ.1 β hβ.2 a (hAX ha) ((mem_determinedSet_iff.mp (hB.symm ▸ hβ.1)) a ha)
  exact f.map_adj_iff.mp (by rwa [f.apply_symm_apply])

/-- If `A ⊆ X` uniquely determines `β ∈ X` and a locally injective map `φ` on `X` agrees with
`f : G.Aut` on `A`, then `φ β = f β`. -/
theorem apply_eq_of_uniquelyDetermines {G : SimpleGraph α} {A X : Set α} {φ : α → α} {β : α}
    (hdet : G.UniquelyDetermines A β) (hAX : A ⊆ X) (hβX : β ∈ X)
    (hφ : G.IsLocallyInjectiveOn X φ) (f : G.Aut) (heq : ∀ a ∈ A, φ a = f a) :
    φ β = f β := by
  simpa using mem_determinedSet_image_of_eqOn hdet hAX ⟨Set.mem_singleton β, hβX⟩ hφ f heq

/-- Graph isomorphisms are equivariant with respect to `determinedSet`. -/
theorem Iso.determinedSet_image {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (A : Set α) :
    H.determinedSet (e '' A) = e '' G.determinedSet A := by
  ext y; simp only [mem_determinedSet_iff, Set.mem_image]
  refine ⟨fun hy ↦ ⟨e.symm y, fun a ha ↦ e.map_adj_iff.mp
      (by rw [e.apply_symm_apply]; exact hy (e a) ⟨a, ha, rfl⟩), e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ _ ⟨a, ha, hae⟩ ↦ by rw [← hxy, ← hae]; exact e.map_adj_iff.mpr (hx a ha)⟩

/-- Graph isomorphisms preserve and reflect filling sets. -/
theorem Iso.isFillingSet_image_iff {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    (A : Set α) : H.IsFillingSet (e '' A) ↔ G.IsFillingSet A := by
  simp only [isFillingSet_iff, Set.mem_image]
  refine ⟨fun h γ ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, hne, hnadj⟩ := h (e γ)
    exact ⟨a, ha, fun heq ↦ hne (congrArg e heq), fun hadj ↦ hnadj (e.map_adj_iff.mpr hadj)⟩
  · obtain ⟨a, ha, hne, hnadj⟩ := h (e.symm y)
    refine ⟨e a, ⟨a, ha, rfl⟩, fun heq ↦ hne (e.symm_apply_eq.mpr heq), fun hadj ↦ hnadj ?_⟩
    exact e.map_adj_iff.mp (by rwa [e.apply_symm_apply])

/-- Graph isomorphisms preserve and reflect almost-filling sets. -/
theorem Iso.isAlmostFillingSet_image_iff {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    (A : Set α) : H.IsAlmostFillingSet (e '' A) ↔ G.IsAlmostFillingSet A := by
  have himg : {y : β | ∀ b ∈ e '' A, y = b ∨ H.Adj y b} =
      e '' {x : α | ∀ a ∈ A, x = a ∨ G.Adj x a} := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, fun a ha ↦ ?_, e.apply_symm_apply y⟩
      rcases hy (e a) ⟨a, ha, rfl⟩ with rfl | hadj
      · exact Or.inl (e.symm_apply_apply a)
      · exact Or.inr (e.map_adj_iff.mp (by rwa [e.apply_symm_apply]))
    · rintro ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩
      rcases hx a ha with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr (e.map_adj_iff.mpr hadj)
  rw [isAlmostFillingSet_iff, isAlmostFillingSet_iff, himg, Set.finite_image_iff e.injective.injOn]

/-- Graph isomorphisms preserve and reflect unique determination. -/
theorem Iso.uniquelyDetermines_image_iff {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    (A : Set α) (x : α) : H.UniquelyDetermines (e '' A) (e x) ↔ G.UniquelyDetermines A x := by
  rw [uniquelyDetermines_iff, uniquelyDetermines_iff, e.determinedSet_image, ← Set.image_singleton]
  exact ⟨fun h ↦ Set.image_injective.mpr e.injective h, fun h ↦ congrArg (e '' ·) h⟩

private theorem Iso.isDetectableNonAdj_image {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    {X : Set α} {ξ : ℕ} {α₀ β₀ : α} (h : G.IsDetectableNonAdj X ξ α₀ β₀) :
    H.IsDetectableNonAdj (e '' X) ξ (e α₀) (e β₀) := by
  obtain ⟨hαX, hβX, hne, hnadj, Pα, Pβ, hPαX, hPβX, hPα, hPβ, hαP, hβP, hsh⟩ := h
  have hmap_cl : ∀ (P : Finset α), G.IsNClique ξ P →
      H.IsNClique ξ (P.map e.toEquiv.toEmbedding) := fun P hP ↦
    ⟨fun y₁ hy₁ y₂ hy₂ hne' ↦ by
      rw [Finset.mem_coe, Finset.mem_map] at hy₁ hy₂
      rcases hy₁ with ⟨u, hu, rfl⟩; rcases hy₂ with ⟨v, hv, rfl⟩
      exact e.map_adj_iff.mpr (hP.isClique hu hv fun heq ↦ hne' (congrArg e heq)),
     by rw [Finset.card_map, hP.card_eq]⟩
  refine ⟨⟨α₀, hαX, rfl⟩, ⟨β₀, hβX, rfl⟩, e.injective.ne hne,
    fun hadj ↦ hnadj (e.map_adj_iff.mp hadj),
    Pα.map e.toEquiv.toEmbedding, Pβ.map e.toEquiv.toEmbedding,
    by rw [Finset.coe_map]; exact Set.image_mono hPαX,
    by rw [Finset.coe_map]; exact Set.image_mono hPβX,
    hmap_cl Pα hPα, hmap_cl Pβ hPβ,
    Finset.mem_map.mpr ⟨α₀, hαP, rfl⟩, Finset.mem_map.mpr ⟨β₀, hβP, rfl⟩, fun y ↦ ?_⟩
  have hmem : ∀ (P : Finset α), y ∈ P.map e.toEquiv.toEmbedding ↔ e.symm y ∈ P := fun P ↦ by
    rw [Finset.mem_map]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ by rw [← hay]; simpa using ha,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [hmem Pα, hmem Pβ, show y ≠ e α₀ ↔ e.symm y ≠ α₀ from not_congr e.symm_apply_eq.symm,
    show y ≠ e β₀ ↔ e.symm y ≠ β₀ from not_congr e.symm_apply_eq.symm]
  exact hsh (e.symm y)

/-- Graph isomorphisms preserve and reflect detectable non-adjacency. -/
theorem Iso.isDetectableNonAdj_image_iff {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    (X : Set α) (ξ : ℕ) (α₀ β₀ : α) :
    H.IsDetectableNonAdj (e '' X) ξ (e α₀) (e β₀) ↔ G.IsDetectableNonAdj X ξ α₀ β₀ := by
  refine ⟨fun h ↦ ?_, e.isDetectableNonAdj_image⟩
  have h' := e.symm.isDetectableNonAdj_image h
  have hX : e.symm '' (e '' X) = X := by
    ext x; simp [Set.mem_image]
  simpa [hX] using h'

end DeterminationAndDetectableNonAdj

section Witnesses

/-- Positive witness: the identity on `cycleGraph 5` is locally injective on `Set.univ`. -/
theorem isLocallyInjectiveOn_cycleGraph_five_id :
    (cycleGraph 5).IsLocallyInjectiveOn Set.univ id :=
  IsLocallyInjectiveOn.of_aut (Iso.refl : (cycleGraph 5).Aut) Set.univ

/-- Negative witness: folding `cycleGraph 4` onto `{0, 1}` preserves adjacency yet fails local
injectivity at `1`. -/
theorem not_isLocallyInjectiveOn_cycleGraph_four_fold :
    ¬ (cycleGraph 4).IsLocallyInjectiveOn Set.univ
      (fun i : Fin 4 ↦ if i.val % 2 = 0 then 0 else 1) := by
  intro h
  have heq : (0 : Fin 4) = 2 :=
    h.2 1 (Set.mem_univ 1) ⟨Set.mem_univ 0, Or.inr (by decide)⟩
      ⟨Set.mem_univ 2, Or.inr (by decide)⟩ (by decide)
  exact absurd heq (by decide)

/-- Positive witness: `0` and `2` are detectably non-adjacent of size `2` in `cycleGraph 4`. -/
theorem isDetectableNonAdj_cycleGraph_four :
    (cycleGraph 4).IsDetectableNonAdj Set.univ 2 0 2 := by
  refine isDetectableNonAdj_iff_erase.mpr
    ⟨Set.mem_univ _, Set.mem_univ _, by decide, by decide, {0, 1}, {2, 1},
      Set.subset_univ _, Set.subset_univ _,
      ⟨fun u hu v hv hne ↦ by revert u v hu hv hne; decide, by decide⟩,
      ⟨fun u hu v hv hne ↦ by revert u v hu hv hne; decide, by decide⟩,
      by decide, by decide, by decide⟩

/-- Negative witness: adjacent vertices `0` and `1` are not detectably non-adjacent in
`cycleGraph 4`. -/
theorem not_isDetectableNonAdj_cycleGraph_four_adj :
    ¬ (cycleGraph 4).IsDetectableNonAdj Set.univ 2 0 1 := fun h ↦ h.2.2.2.1 (by decide)

/-- Positive witness: `Set.univ` is a filling set of `cycleGraph 4`. -/
theorem isFillingSet_cycleGraph_four_univ :
    (cycleGraph 4).IsFillingSet Set.univ := fun γ ↦ by
  refine ⟨γ + 2, Set.mem_univ _, ?_, ?_⟩ <;> (revert γ; decide)

/-- Negative witness: `{0, 2}` is not a filling set of `cycleGraph 4` (since `1` is adjacent to
both `0` and `2`). -/
theorem not_isFillingSet_cycleGraph_four_pair :
    ¬ (cycleGraph 4).IsFillingSet ({0, 2} : Set (Fin 4)) := by
  intro h
  obtain ⟨a, ha, _, hnadj⟩ := h 1
  rcases ha with rfl | rfl <;> exact hnadj (by decide)

/-- Positive witness: `{0, 2}` is an almost-filling set of `cycleGraph 4` (and is not filling). -/
theorem isAlmostFillingSet_cycleGraph_four_pair :
    (cycleGraph 4).IsAlmostFillingSet ({0, 2} : Set (Fin 4)) :=
  Set.toFinite _

/-- Negative witness: `{0}` is not an almost-filling set of the complete graph `⊤` on `ℕ`. -/
theorem not_isAlmostFillingSet_top_nat_singleton :
    ¬ (⊤ : SimpleGraph ℕ).IsAlmostFillingSet ({0} : Set ℕ) := by
  intro h
  have huniv : ({β : ℕ | ∀ a ∈ ({0} : Set ℕ), β = a ∨ (⊤ : SimpleGraph ℕ).Adj β a}) = Set.univ := by
    ext n; simp [em]
  rw [isAlmostFillingSet_iff, huniv] at h
  exact Set.infinite_univ h

/-- Positive witness: `{0, 2}` uniquely determines `1` in `cycleGraph 5`. -/
theorem uniquelyDetermines_cycleGraph_five :
    (cycleGraph 5).UniquelyDetermines ({0, 2} : Set (Fin 5)) 1 := by
  ext γ
  simp only [mem_determinedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  revert γ; decide

/-- Negative witness: `{0, 2}` does not uniquely determine `1` in `cycleGraph 4`. -/
theorem not_uniquelyDetermines_cycleGraph_four :
    ¬ (cycleGraph 4).UniquelyDetermines ({0, 2} : Set (Fin 4)) 1 := by
  intro h
  have h3 : (3 : Fin 4) ∈ (cycleGraph 4).determinedSet ({0, 2} : Set (Fin 4)) := by
    intro a ha; rcases ha with rfl | rfl <;> decide
  rw [h] at h3
  exact absurd (Set.mem_singleton_iff.mp h3) (by decide)

/-- Positive witness: `Set.univ` is a finite rigid set of the full precomplex on `Fin 3`. -/
theorem isFiniteRigidSet_top_fin_three :
    PreAbstractSimplicialComplex.IsFiniteRigidSet
      (⊤ : PreAbstractSimplicialComplex (Fin 3)) Set.univ := by
  refine ⟨Set.finite_univ, ?_, fun φ hφ ↦ ?_⟩
  · rw [PreAbstractSimplicialComplex.SimplicialAut.pointwiseStabilizer_univ]
    exact Set.finite_singleton 1
  · have hinj : Function.Injective φ := fun u v huv ↦ by
      have h0 : ({0} : Finset (Fin 3)) ∈
          (⊤ : PreAbstractSimplicialComplex (Fin 3)).induceOn Set.univ :=
        ⟨Finset.singleton_nonempty 0, Set.subset_univ _⟩
      have hstar : ∀ w : Fin 3, ∃ σ ∈ PreAbstractSimplicialComplex.closedStar
          ((⊤ : PreAbstractSimplicialComplex (Fin 3)).induceOn Set.univ) {0}, w ∈ σ := fun w ↦ by
        rw [PreAbstractSimplicialComplex.mem_closedStar_singleton_vertices_iff]
        exact ⟨Finset.insert_nonempty 0 {w}, Set.subset_univ _⟩
      exact hφ 0 h0 (hstar u) (hstar v) huv
    let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
    exact ⟨⟨e, fun _ ↦ Finset.map_nonempty⟩, fun _ _ ↦ rfl⟩

/-- Negative witness: `{0, 2}` is not a finite rigid set of `(cycleGraph 4).cliqueComplex`. -/
theorem not_isFiniteRigidSet_cycleGraph_four_pair :
    ¬ PreAbstractSimplicialComplex.IsFiniteRigidSet
      (cycleGraph 4).cliqueComplex.toPreAbstractSimplicialComplex ({0, 2} : Set (Fin 4)) := by
  intro ⟨_, _, hext⟩
  let φfun : Fin 4 → Fin 4 := fun i ↦ if i = 2 then 1 else 0
  have hloc : (cycleGraph 4).IsLocallyInjectiveOn ({0, 2} : Set (Fin 4)) φfun := by
    refine ⟨fun x hx y hy hadj ↦ ?_, fun v hv w₁ hw₁ w₂ hw₂ _ ↦ ?_⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact absurd hadj (by decide)
    · have hmem : ∀ {w : Fin 4}, w ∈ ({w ∈ ({0, 2} : Set (Fin 4)) |
          w = v ∨ (cycleGraph 4).Adj v w}) → w = v := fun hw ↦ by
        rcases hv with rfl | rfl <;> rcases hw.1 with h1 | h1 <;> rcases hw.2 with h2 | h2
        all_goals subst h1; first | exact h2 | exact absurd h2 (by decide)
      exact (hmem hw₁).trans (hmem hw₂).symm
  obtain ⟨f, hf⟩ := hext hloc.toSimplicialMap
    ((isLocallyInjective_simplicialMap_iff_isLocallyInjectiveOn hloc.toSimplicialMap).mpr hloc)
  let g : (cycleGraph 4).Aut := (Aut.toCliqueComplexAut (cycleGraph 4)).symm f
  have hadj : (cycleGraph 4).Adj (g 0) (g 2) := by
    change (cycleGraph 4).Adj (f 0) (f 2)
    rw [hf 0 (Or.inl rfl), hf 2 (Or.inr rfl)]
    simp only [IsLocallyInjectiveOn.toSimplicialMap_apply, φfun]
    decide
  exact absurd (g.map_adj_iff.mp hadj) (by decide)

end Witnesses

end SimpleGraph
