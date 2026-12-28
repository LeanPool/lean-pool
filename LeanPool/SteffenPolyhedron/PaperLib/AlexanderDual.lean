/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Topology/ComplementPolyhedralProduct/AlexanderDual.lean`.
Modified for Lean Pool: module paths. -/
module

public import Mathlib.Order.UpperLower.Principal
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Combinatorial Alexander Duality on Set Ideals and Simplicial Complexes

This module develops combinatorial Alexander duality on downward-closed subset families
`LowerSet (Set ι)` over arbitrary index types `ι` and on simplicial complexes
(`PreAbstractSimplicialComplex ι` and `AbstractSimplicialComplex ι`).

On `LowerSet (Set ι)`, `LowerSet.alexanderDual` consists of subsets whose complement is absent from
the family; it forms an involutive order anti-isomorphism (`LowerSet.alexanderDualOrderIso`)
exchanging `⊥` with `⊤`, suprema with infima, and the disjoint-sum join `LowerSet.sumJoin` with
`LowerSet.sumCojoin`, while stabilizing cones (`sumJoin` with `⊤`). Via the order-embedding
`PreAbstractSimplicialComplex.faceIdeal`, `PreAbstractSimplicialComplex.alexanderDual` is defined
without finiteness or decidability assumptions, specializes on `[Fintype ι]` to the complement
characterization, satisfies biduality iff `Finset.univ ∉ K`, sends `simplexBoundary Finset.univ` to
`⊥`, and admits self-dual and non-self-dual complexes on `Fin 3`.

## Main declarations

- `LowerSet.alexanderDual`, `LowerSet.alexanderDualOrderIso`: combinatorial Alexander dual on
  `LowerSet (Set ι)` and bundled order isomorphism `LowerSet (Set ι) ≃o (LowerSet (Set ι))ᵒᵈ`.
- `LowerSet.sumJoin`, `LowerSet.sumCojoin`, `LowerSet.alexanderDual_sumJoin`,
  `LowerSet.alexanderDual_sumCojoin`, `LowerSet.alexanderDual_sumJoin_top_right`,
  `LowerSet.alexanderDual_sumJoin_top_left`: join and cojoin on `Set (α ⊕ β)`, De Morgan Alexander
  duality, and cone stability.
- `PreAbstractSimplicialComplex.faceIdeal`, `AbstractSimplicialComplex.faceIdeal`,
  `PreAbstractSimplicialComplex.faceIdeal_join`, `AbstractSimplicialComplex.faceIdeal_join`:
  the face ideal of a simplicial complex and compatibility with simplicial joins.
- `PreAbstractSimplicialComplex.alexanderDual`,
  `PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff`,
  `PreAbstractSimplicialComplex.faceIdeal_alexanderDual`,
  `PreAbstractSimplicialComplex.alexanderDual_alexanderDual_eq_self_iff`,
  `PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff`,
  `PreAbstractSimplicialComplex.coe_faceIdeal_simplexBoundary_univ`,
  `PreAbstractSimplicialComplex.alexanderDual_simplexBoundary_univ`,
  `AbstractSimplicialComplex.simplexBoundaryUniv`: Alexander dual of a pre-abstract simplicial
  complex, finite complement criterion, biduality, and full-simplex boundary complex and dual.
- `AbstractSimplicialComplex.mem_faceIdeal_bot_fin_three_iff`,
  `AbstractSimplicialComplex.alexanderDual_faceIdeal_bot_fin_three`,
  `AbstractSimplicialComplex.alexanderDual_bot_fin_three`,
  `AbstractSimplicialComplex.alexanderDual_simplexBoundary_univ_fin_three_ne_self`,
  `AbstractSimplicialComplex.alexanderDual_faceIdeal_simplexBoundary_univ_fin_three_ne_self`,
  `AbstractSimplicialComplex.exists_alexanderDual_eq_self_fin_three`,
  `AbstractSimplicialComplex.exists_alexanderDual_ne_self_fin_three`: self-dual `0`-skeleton and
  non-self-dual simplex boundary witnesses on `Fin 3`.

## Source correspondence

- `\label{sec:complement_polyhedral_product}`: `LowerSet.alexanderDual`, `LowerSet.sumJoin`,
  `LowerSet.sumCojoin`, `PreAbstractSimplicialComplex.faceIdeal`,
  `PreAbstractSimplicialComplex.alexanderDual`, `AbstractSimplicialComplex.faceIdeal`
- `\label{subsec:alexander_duality}`: `LowerSet.alexanderDual`, `LowerSet.alexanderDualOrderIso`,
  `PreAbstractSimplicialComplex.faceIdeal`, `PreAbstractSimplicialComplex.alexanderDual`,
  `AbstractSimplicialComplex.faceIdeal`
- `\label{def:alexander_dual}`: `LowerSet.alexanderDual`, `LowerSet.mem_alexanderDual_iff`,
  `LowerSet.notMem_alexanderDual_iff`, `LowerSet.sumJoin`, `LowerSet.mem_sumJoin_iff`,
  `LowerSet.sumJoin_mono`, `LowerSet.sumCojoin`, `LowerSet.mem_sumCojoin_iff`,
  `LowerSet.sumCojoin_mono`, `PreAbstractSimplicialComplex.faceIdeal`,
  `PreAbstractSimplicialComplex.mem_faceIdeal_iff`,
  `PreAbstractSimplicialComplex.empty_mem_faceIdeal`,
  `PreAbstractSimplicialComplex.faceIdeal_ne_bot`,
  `PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff`,
  `PreAbstractSimplicialComplex.alexanderDual`,
  `PreAbstractSimplicialComplex.mem_alexanderDual_iff`,
  `PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff`,
  `AbstractSimplicialComplex.faceIdeal`, `AbstractSimplicialComplex.mem_faceIdeal_iff`,
  `AbstractSimplicialComplex.coe_mem_faceIdeal_iff`
- `\label{thm:alexander_dual_involution_and_lattice}`: `LowerSet.alexanderDual_alexanderDual`,
  `LowerSet.alexanderDual_involutive`, `LowerSet.alexanderDual_bijective`,
  `LowerSet.alexanderDual_inj`, `LowerSet.alexanderDual_antitone`,
  `LowerSet.alexanderDual_le_alexanderDual_iff`, `LowerSet.alexanderDualOrderIso`,
  `LowerSet.univ_mem_iff_eq_top`, `LowerSet.empty_mem_iff_ne_bot`, `LowerSet.alexanderDual_bot`,
  `LowerSet.alexanderDual_top`, `LowerSet.empty_mem_alexanderDual_iff`,
  `LowerSet.alexanderDual_eq_bot_iff`, `LowerSet.alexanderDual_eq_top_iff`,
  `LowerSet.alexanderDual_sup`, `LowerSet.alexanderDual_inf`, `LowerSet.alexanderDual_iSup`,
  `LowerSet.alexanderDual_iInf`, `LowerSet.alexanderDual_iic_empty_of_unique`,
  `LowerSet.alexanderDual_sumJoin`, `LowerSet.alexanderDual_sumCojoin`,
  `LowerSet.sumCojoin_bot_right`, `LowerSet.sumCojoin_bot_left`,
  `LowerSet.alexanderDual_sumJoin_top_right`, `LowerSet.alexanderDual_sumJoin_top_left`,
  `PreAbstractSimplicialComplex.faceIdeal_mono`,
  `PreAbstractSimplicialComplex.faceIdeal_le_faceIdeal_iff`,
  `PreAbstractSimplicialComplex.faceIdeal_injective`, `PreAbstractSimplicialComplex.faceIdeal_inj`,
  `PreAbstractSimplicialComplex.faceIdeal_bot`, `PreAbstractSimplicialComplex.faceIdeal_top`,
  `PreAbstractSimplicialComplex.faceIdeal_inf`, `PreAbstractSimplicialComplex.faceIdeal_join`,
  `PreAbstractSimplicialComplex.alexanderDual_antitone`,
  `PreAbstractSimplicialComplex.univ_notMem_alexanderDual`,
  `PreAbstractSimplicialComplex.faceIdeal_alexanderDual`,
  `PreAbstractSimplicialComplex.alexanderDual_alexanderDual_eq_self_iff`,
  `PreAbstractSimplicialComplex.alexanderDual_alexanderDual_of_univ_notMem`,
  `PreAbstractSimplicialComplex.faceIdeal_simplexBoundary_univ_alexanderDual`,
  `PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff`,
  `PreAbstractSimplicialComplex.coe_faceIdeal_simplexBoundary_univ`,
  `PreAbstractSimplicialComplex.singleton_mem_simplexBoundary_univ`,
  `PreAbstractSimplicialComplex.alexanderDual_simplexBoundary_univ`,
  `AbstractSimplicialComplex.faceIdeal_join`,
  `AbstractSimplicialComplex.simplexBoundaryUniv`,
  `AbstractSimplicialComplex.simplexBoundaryUniv_def`,
  `AbstractSimplicialComplex.simplexBoundaryUniv_toPreAbstractSimplicialComplex`,
  `AbstractSimplicialComplex.mem_simplexBoundaryUniv_iff`,
  `AbstractSimplicialComplex.faceIdeal_simplexBoundaryUniv`
- `\label{prop:concrete_witnesses}`: `AbstractSimplicialComplex.mem_faceIdeal_bot_fin_three_iff`,
  `AbstractSimplicialComplex.alexanderDual_faceIdeal_bot_fin_three`,
  `AbstractSimplicialComplex.alexanderDual_bot_fin_three`,
  `AbstractSimplicialComplex.alexanderDual_simplexBoundary_univ_fin_three_ne_self`,
  `AbstractSimplicialComplex.alexanderDual_faceIdeal_simplexBoundary_univ_fin_three_ne_self`,
  `AbstractSimplicialComplex.exists_alexanderDual_eq_self_fin_three`,
  `AbstractSimplicialComplex.exists_alexanderDual_ne_self_fin_three`
-/

@[expose] public section

namespace LowerSet

section SetIdeal

variable {ι : Type*}

/-- Combinatorial Alexander dual of `F : LowerSet (Set ι)`, with carrier `{S : Set ι | Sᶜ ∉ F}`. -/
def alexanderDual (F : LowerSet (Set ι)) : LowerSet (Set ι) :=
  ⟨{S : Set ι | Sᶜ ∉ F}, fun _ _ hTS hS hT ↦ hS (F.lower (Set.compl_subset_compl.mpr hTS) hT)⟩

lemma alexanderDual_def (F : LowerSet (Set ι)) :
    F.alexanderDual =
      ⟨{S : Set ι | Sᶜ ∉ F},
        fun _ _ hTS hS hT ↦ hS (F.lower (Set.compl_subset_compl.mpr hTS) hT)⟩ := rfl

@[simp] lemma coe_alexanderDual (F : LowerSet (Set ι)) :
    (F.alexanderDual : Set (Set ι)) = {S : Set ι | Sᶜ ∉ F} := rfl

/-- A subset `S` belongs to `F.alexanderDual` if and only if `Sᶜ ∉ F`. -/
@[simp, grind =] lemma mem_alexanderDual_iff {F : LowerSet (Set ι)} {S : Set ι} :
    S ∈ F.alexanderDual ↔ Sᶜ ∉ F := Iff.rfl

/-- A subset `S` is outside `F.alexanderDual` if and only if `Sᶜ ∈ F`. -/
lemma notMem_alexanderDual_iff {F : LowerSet (Set ι)} {S : Set ι} :
    S ∉ F.alexanderDual ↔ Sᶜ ∈ F := not_not

/-- Combinatorial Alexander duality on `LowerSet (Set ι)` is an involution. -/
@[simp] theorem alexanderDual_alexanderDual (F : LowerSet (Set ι)) :
    F.alexanderDual.alexanderDual = F :=
  SetLike.ext fun _ ↦ by simp

/-- `LowerSet.alexanderDual` is involutive on `LowerSet (Set ι)`. -/
theorem alexanderDual_involutive : Function.Involutive (alexanderDual (ι := ι)) :=
  alexanderDual_alexanderDual

/-- `LowerSet.alexanderDual` is bijective on `LowerSet (Set ι)`. -/
theorem alexanderDual_bijective : Function.Bijective (alexanderDual (ι := ι)) :=
  alexanderDual_involutive.bijective

/-- Two subset lower sets have equal Alexander duals if and only if they are equal. -/
@[simp] theorem alexanderDual_inj {F G : LowerSet (Set ι)} :
    F.alexanderDual = G.alexanderDual ↔ F = G :=
  alexanderDual_bijective.injective.eq_iff

/-- `LowerSet.alexanderDual` reverses inclusion of subset lower sets. -/
theorem alexanderDual_antitone : Antitone (alexanderDual (ι := ι)) :=
  fun _ _ h _ hS hG ↦ hS (h hG)

/-- Inclusion of Alexander duals reverses inclusion of the original subset lower sets. -/
@[simp] theorem alexanderDual_le_alexanderDual_iff {F G : LowerSet (Set ι)} :
    F.alexanderDual ≤ G.alexanderDual ↔ G ≤ F :=
  ⟨fun h ↦ by simpa using alexanderDual_antitone h, fun h ↦ alexanderDual_antitone h⟩

/-- Combinatorial Alexander duality bundled as `LowerSet (Set ι) ≃o (LowerSet (Set ι))ᵒᵈ`. -/
def alexanderDualOrderIso : LowerSet (Set ι) ≃o (LowerSet (Set ι))ᵒᵈ where
  toFun F := OrderDual.toDual F.alexanderDual
  invFun F := (OrderDual.ofDual F).alexanderDual
  left_inv := alexanderDual_alexanderDual
  right_inv F := congrArg OrderDual.toDual (alexanderDual_alexanderDual (OrderDual.ofDual F))
  map_rel_iff' := alexanderDual_le_alexanderDual_iff

lemma alexanderDualOrderIso_def :
    (alexanderDualOrderIso (ι := ι)) =
      { toFun := fun F ↦ OrderDual.toDual F.alexanderDual
        invFun := fun F ↦ (OrderDual.ofDual F).alexanderDual
        left_inv := alexanderDual_alexanderDual
        right_inv := fun F ↦
          congrArg OrderDual.toDual (alexanderDual_alexanderDual (OrderDual.ofDual F))
        map_rel_iff' := alexanderDual_le_alexanderDual_iff } := rfl

@[simp, grind =] lemma alexanderDualOrderIso_apply (F : LowerSet (Set ι)) :
    alexanderDualOrderIso F = OrderDual.toDual F.alexanderDual := rfl

@[simp, grind =] lemma alexanderDualOrderIso_symm_apply (F : (LowerSet (Set ι))ᵒᵈ) :
    alexanderDualOrderIso.symm F = (OrderDual.ofDual F).alexanderDual := rfl

/-- The full subset `Set.univ` belongs to `F` if and only if `F = ⊤`. -/
@[simp] theorem univ_mem_iff_eq_top {F : LowerSet (Set ι)} :
    (Set.univ : Set ι) ∈ F ↔ F = ⊤ :=
  ⟨fun h ↦ SetLike.ext fun S ↦ ⟨fun _ ↦ LowerSet.mem_top, fun _ ↦ F.lower (Set.subset_univ S) h⟩,
    fun h ↦ h ▸ LowerSet.mem_top⟩

/-- The empty subset `∅` belongs to `F` if and only if `F ≠ ⊥`. -/
@[simp] theorem empty_mem_iff_ne_bot {F : LowerSet (Set ι)} :
    (∅ : Set ι) ∈ F ↔ F ≠ ⊥ := by
  refine ⟨fun h hbot ↦ LowerSet.notMem_bot (hbot ▸ h), fun h ↦ ?_⟩
  obtain ⟨S, hS⟩ := LowerSet.coe_nonempty.mpr h
  exact F.lower (Set.empty_subset S) hS

/-- The Alexander dual of `⊥` is `⊤`. -/
@[simp] theorem alexanderDual_bot : (⊥ : LowerSet (Set ι)).alexanderDual = ⊤ :=
  SetLike.ext fun _ ↦ by simp

/-- The Alexander dual of `⊤` is `⊥`. -/
@[simp] theorem alexanderDual_top : (⊤ : LowerSet (Set ι)).alexanderDual = ⊥ :=
  SetLike.ext fun _ ↦ by simp

/-- The empty subset belongs to `F.alexanderDual` if and only if `F ≠ ⊤`. -/
@[simp high] theorem empty_mem_alexanderDual_iff {F : LowerSet (Set ι)} :
    (∅ : Set ι) ∈ F.alexanderDual ↔ F ≠ ⊤ := by
  rw [mem_alexanderDual_iff, Set.compl_empty, ne_eq, univ_mem_iff_eq_top]

/-- `F.alexanderDual = ⊥` holds if and only if `F = ⊤`. -/
@[simp] theorem alexanderDual_eq_bot_iff {F : LowerSet (Set ι)} :
    F.alexanderDual = ⊥ ↔ F = ⊤ := by
  rw [← alexanderDual_top, alexanderDual_inj]

/-- `F.alexanderDual = ⊤` holds if and only if `F = ⊥`. -/
@[simp] theorem alexanderDual_eq_top_iff {F : LowerSet (Set ι)} :
    F.alexanderDual = ⊤ ↔ F = ⊥ := by
  rw [← alexanderDual_bot, alexanderDual_inj]

/-- Alexander duality turns binary suprema (`⊔`) into infima (`⊓`). -/
@[simp] theorem alexanderDual_sup (F G : LowerSet (Set ι)) :
    (F ⊔ G).alexanderDual = F.alexanderDual ⊓ G.alexanderDual :=
  SetLike.ext fun _ ↦ by simp [not_or]

/-- Alexander duality turns binary infima (`⊓`) into suprema (`⊔`). -/
@[simp] theorem alexanderDual_inf (F G : LowerSet (Set ι)) :
    (F ⊓ G).alexanderDual = F.alexanderDual ⊔ G.alexanderDual := by
  rw [← alexanderDual_inj, alexanderDual_alexanderDual, alexanderDual_sup,
    alexanderDual_alexanderDual, alexanderDual_alexanderDual]

/-- Alexander duality turns indexed suprema (`⨆`) into indexed infima (`⨅`). -/
@[simp] theorem alexanderDual_iSup {κ : Sort*} (F : κ → LowerSet (Set ι)) :
    (⨆ k, F k).alexanderDual = ⨅ k, (F k).alexanderDual :=
  SetLike.ext fun _ ↦ by simp

/-- Alexander duality turns indexed infima (`⨅`) into indexed suprema (`⨆`). -/
@[simp] theorem alexanderDual_iInf {κ : Sort*} (F : κ → LowerSet (Set ι)) :
    (⨅ k, F k).alexanderDual = ⨆ k, (F k).alexanderDual := by
  rw [← alexanderDual_inj, alexanderDual_alexanderDual, alexanderDual_iSup]
  simp

/-- Over a singleton index type `[Unique ι]`, the principal lower set `{∅}` is self-dual. -/
@[simp] theorem alexanderDual_iic_empty_of_unique [Unique ι] :
    (LowerSet.Iic (∅ : Set ι)).alexanderDual = LowerSet.Iic (∅ : Set ι) := by
  refine SetLike.ext fun S ↦ ?_
  simp only [mem_alexanderDual_iff, mem_Iic_iff, Set.subset_empty_iff]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ?_, fun h hc ↦ ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hy ?_
    simpa [Unique.eq_default x, Unique.eq_default y] using hx
  · have hmem : (default : ι) ∈ Sᶜ := by simp [h]
    rw [hc] at hmem
    exact hmem

end SetIdeal

section SumJoinCojoin

variable {α β : Type*}

/-- Join of `F : LowerSet (Set α)` and `G : LowerSet (Set β)` on `Set (α ⊕ β)`. -/
def sumJoin (F : LowerSet (Set α)) (G : LowerSet (Set β)) : LowerSet (Set (α ⊕ β)) :=
  ⟨{S : Set (α ⊕ β) | Sum.inl ⁻¹' S ∈ F ∧ Sum.inr ⁻¹' S ∈ G},
    fun _ _ hTS hS ↦ ⟨F.lower (Set.preimage_mono hTS) hS.1, G.lower (Set.preimage_mono hTS) hS.2⟩⟩

lemma sumJoin_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    F.sumJoin G =
      ⟨{S : Set (α ⊕ β) | Sum.inl ⁻¹' S ∈ F ∧ Sum.inr ⁻¹' S ∈ G},
        fun _ _ hTS hS ↦
          ⟨F.lower (Set.preimage_mono hTS) hS.1, G.lower (Set.preimage_mono hTS) hS.2⟩⟩ := rfl

@[simp] lemma coe_sumJoin (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (F.sumJoin G : Set (Set (α ⊕ β))) =
      {S : Set (α ⊕ β) | Sum.inl ⁻¹' S ∈ F ∧ Sum.inr ⁻¹' S ∈ G} := rfl

/-- Membership in `F.sumJoin G` holds iff both summand preimages lie in `F` and `G`. -/
@[simp, grind =] lemma mem_sumJoin_iff {F : LowerSet (Set α)} {G : LowerSet (Set β)}
    {S : Set (α ⊕ β)} :
    S ∈ F.sumJoin G ↔ Sum.inl ⁻¹' S ∈ F ∧ Sum.inr ⁻¹' S ∈ G := Iff.rfl

/-- `LowerSet.sumJoin` is monotone in both arguments. -/
theorem sumJoin_mono {F F' : LowerSet (Set α)} {G G' : LowerSet (Set β)}
    (hF : F ≤ F') (hG : G ≤ G') : F.sumJoin G ≤ F'.sumJoin G' :=
  fun _ hS ↦ ⟨hF hS.1, hG hS.2⟩

/-- Cojoin of `F : LowerSet (Set α)` and `G : LowerSet (Set β)` on `Set (α ⊕ β)`. -/
def sumCojoin (F : LowerSet (Set α)) (G : LowerSet (Set β)) : LowerSet (Set (α ⊕ β)) :=
  ⟨{S : Set (α ⊕ β) | Sum.inl ⁻¹' S ∈ F ∨ Sum.inr ⁻¹' S ∈ G},
    fun _ _ hTS hS ↦ hS.imp (F.lower (Set.preimage_mono hTS)) (G.lower (Set.preimage_mono hTS))⟩

lemma sumCojoin_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    F.sumCojoin G =
      ⟨{S : Set (α ⊕ β) | Sum.inl ⁻¹' S ∈ F ∨ Sum.inr ⁻¹' S ∈ G},
        fun _ _ hTS hS ↦
          hS.imp (F.lower (Set.preimage_mono hTS)) (G.lower (Set.preimage_mono hTS))⟩ := rfl

@[simp] lemma coe_sumCojoin (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (F.sumCojoin G : Set (Set (α ⊕ β))) =
      {S : Set (α ⊕ β) | Sum.inl ⁻¹' S ∈ F ∨ Sum.inr ⁻¹' S ∈ G} := rfl

/-- Membership in `F.sumCojoin G` holds iff either summand preimage lies in `F` or `G`. -/
@[simp, grind =] lemma mem_sumCojoin_iff {F : LowerSet (Set α)} {G : LowerSet (Set β)}
    {S : Set (α ⊕ β)} :
    S ∈ F.sumCojoin G ↔ Sum.inl ⁻¹' S ∈ F ∨ Sum.inr ⁻¹' S ∈ G := Iff.rfl

/-- `LowerSet.sumCojoin` is monotone in both arguments. -/
theorem sumCojoin_mono {F F' : LowerSet (Set α)} {G G' : LowerSet (Set β)}
    (hF : F ≤ F') (hG : G ≤ G') : F.sumCojoin G ≤ F'.sumCojoin G' :=
  fun _ hS ↦ hS.imp (fun h ↦ hF h) (fun h ↦ hG h)

/-- De Morgan join-cojoin duality: `(F.sumJoin G).alexanderDual` equals the cojoin of the duals. -/
@[simp] theorem alexanderDual_sumJoin (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (F.sumJoin G).alexanderDual = F.alexanderDual.sumCojoin G.alexanderDual := by
  refine SetLike.ext fun S ↦ ?_
  by_cases h : (Sum.inl ⁻¹' S)ᶜ ∈ F <;> simp [h]

/-- De Morgan cojoin-join duality: `(F.sumCojoin G).alexanderDual` equals the join of the duals. -/
@[simp] theorem alexanderDual_sumCojoin (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (F.sumCojoin G).alexanderDual = F.alexanderDual.sumJoin G.alexanderDual :=
  SetLike.ext fun _ ↦ by simp [not_or]

/-- Cojoining with `⊥` on the right coincides with joining with `⊤` on the right. -/
@[simp] theorem sumCojoin_bot_right (F : LowerSet (Set α)) :
    F.sumCojoin (⊥ : LowerSet (Set β)) = F.sumJoin (⊤ : LowerSet (Set β)) :=
  SetLike.ext fun _ ↦ by simp

/-- Cojoining with `⊥` on the left coincides with joining with `⊤` on the left. -/
@[simp] theorem sumCojoin_bot_left (G : LowerSet (Set β)) :
    (⊥ : LowerSet (Set α)).sumCojoin G = (⊤ : LowerSet (Set α)).sumJoin G :=
  SetLike.ext fun _ ↦ by simp

/-- Cone stability on the right: Alexander duality commutes with joining with `⊤` on the right. -/
@[simp high] theorem alexanderDual_sumJoin_top_right (F : LowerSet (Set α)) :
    (F.sumJoin (⊤ : LowerSet (Set β))).alexanderDual =
      F.alexanderDual.sumJoin (⊤ : LowerSet (Set β)) := by
  rw [alexanderDual_sumJoin, alexanderDual_top, sumCojoin_bot_right]

/-- Cone stability on the left: Alexander duality commutes with joining with `⊤` on the left. -/
@[simp high] theorem alexanderDual_sumJoin_top_left (G : LowerSet (Set β)) :
    ((⊤ : LowerSet (Set α)).sumJoin G).alexanderDual =
      (⊤ : LowerSet (Set α)).sumJoin G.alexanderDual := by
  rw [alexanderDual_sumJoin, alexanderDual_top, sumCojoin_bot_left]

end SumJoinCojoin

end LowerSet

namespace PreAbstractSimplicialComplex

section General

variable {ι : Type*}

/-- Face ideal of `K : PreAbstractSimplicialComplex ι` as a lower set of subsets of `ι`, consisting
of all subsets `S` every nonempty finite subset of which is a face of `K`. -/
def faceIdeal (K : PreAbstractSimplicialComplex ι) : LowerSet (Set ι) :=
  ⟨{S : Set ι | ∀ ⦃σ : Finset ι⦄, σ.Nonempty → (σ : Set ι) ⊆ S → σ ∈ K},
    fun _ _ hTS hS _ hσ hσT ↦ hS hσ (hσT.trans hTS)⟩

lemma faceIdeal_def (K : PreAbstractSimplicialComplex ι) :
    K.faceIdeal =
      ⟨{S : Set ι | ∀ ⦃σ : Finset ι⦄, σ.Nonempty → (σ : Set ι) ⊆ S → σ ∈ K},
        fun _ _ hTS hS _ hσ hσT ↦ hS hσ (hσT.trans hTS)⟩ := rfl

@[simp] lemma coe_faceIdeal (K : PreAbstractSimplicialComplex ι) :
    (K.faceIdeal : Set (Set ι)) =
      {S : Set ι | ∀ ⦃σ : Finset ι⦄, σ.Nonempty → (σ : Set ι) ⊆ S → σ ∈ K} := rfl

/-- Membership in `K.faceIdeal` holds iff every nonempty finite subset of `S` belongs to `K`. -/
@[simp, grind =] lemma mem_faceIdeal_iff {K : PreAbstractSimplicialComplex ι} {S : Set ι} :
    S ∈ K.faceIdeal ↔ ∀ ⦃σ : Finset ι⦄, σ.Nonempty → (σ : Set ι) ⊆ S → σ ∈ K := Iff.rfl

/-- The empty subset always belongs to `K.faceIdeal`. -/
@[simp high] lemma empty_mem_faceIdeal (K : PreAbstractSimplicialComplex ι) :
    (∅ : Set ι) ∈ K.faceIdeal :=
  fun _ ⟨_, hx⟩ hsub ↦ (hsub hx).elim

/-- The face ideal of any `PreAbstractSimplicialComplex` is distinct from `⊥`. -/
theorem faceIdeal_ne_bot (K : PreAbstractSimplicialComplex ι) : K.faceIdeal ≠ ⊥ :=
  LowerSet.empty_mem_iff_ne_bot.mp K.empty_mem_faceIdeal

/-- The coercion of `σ : Finset ι` belongs to `K.faceIdeal` iff `σ = ∅` or `σ ∈ K`. -/
@[simp high] theorem coe_mem_faceIdeal_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    (σ : Set ι) ∈ K.faceIdeal ↔ σ = ∅ ∨ σ ∈ K := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases σ.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (mem_faceIdeal_iff.mp h hne Set.Subset.rfl)
  · rintro (rfl | hσ)
    · simp
    · exact mem_faceIdeal_iff.mpr fun _ hτ hτσ ↦
        (K.isRelLowerSet_faces hσ).2 (Finset.coe_subset.mp hτσ) hτ

/-- `PreAbstractSimplicialComplex.faceIdeal` is monotone. -/
theorem faceIdeal_mono : Monotone (faceIdeal (ι := ι)) :=
  fun _ _ hKL _ hS _ hσ hsub ↦ hKL (hS hσ hsub)

/-- Inclusion of face ideals characterizes subcomplex inclusion. -/
@[simp] theorem faceIdeal_le_faceIdeal_iff {K L : PreAbstractSimplicialComplex ι} :
    K.faceIdeal ≤ L.faceIdeal ↔ K ≤ L := by
  refine ⟨fun h σ hσ ↦ ?_, fun h ↦ faceIdeal_mono h⟩
  have hmem : (σ : Set ι) ∈ L.faceIdeal := h (coe_mem_faceIdeal_iff.mpr (Or.inr hσ))
  rcases coe_mem_faceIdeal_iff.mp hmem with rfl | hL
  · exact ((K.isRelLowerSet_faces hσ).1.ne_empty rfl).elim
  · exact hL

/-- `PreAbstractSimplicialComplex.faceIdeal` is injective. -/
theorem faceIdeal_injective : Function.Injective (faceIdeal (ι := ι)) :=
  fun _ _ h ↦ le_antisymm (faceIdeal_le_faceIdeal_iff.mp h.le) (faceIdeal_le_faceIdeal_iff.mp h.ge)

/-- Two pre-abstract simplicial complexes have equal face ideals iff they are equal. -/
@[simp] theorem faceIdeal_inj {K L : PreAbstractSimplicialComplex ι} :
    K.faceIdeal = L.faceIdeal ↔ K = L :=
  faceIdeal_injective.eq_iff

/-- The face ideal of `⊥` is the principal lower set `{∅}`. -/
@[simp] theorem faceIdeal_bot :
    (⊥ : PreAbstractSimplicialComplex ι).faceIdeal = LowerSet.Iic (∅ : Set ι) := by
  refine SetLike.ext fun S ↦ ?_
  simp only [mem_faceIdeal_iff, LowerSet.mem_Iic_iff, Set.subset_empty_iff]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun h ↦ ?_⟩
  · exact h (Finset.singleton_nonempty x) (by simpa using hx)
  · subst h
    exact fun _ ⟨_, hx⟩ hsub ↦ (hsub hx).elim

/-- The face ideal of `⊤` is `⊤`. -/
@[simp] theorem faceIdeal_top : (⊤ : PreAbstractSimplicialComplex ι).faceIdeal = ⊤ :=
  LowerSet.univ_mem_iff_eq_top.mp (mem_faceIdeal_iff.mpr fun _ hσ _ ↦ hσ)

/-- The face ideal of `K ⊓ L` is `K.faceIdeal ⊓ L.faceIdeal`. -/
@[simp] theorem faceIdeal_inf (K L : PreAbstractSimplicialComplex ι) :
    (K ⊓ L).faceIdeal = K.faceIdeal ⊓ L.faceIdeal := by
  refine SetLike.ext fun S ↦ ?_
  simp only [LowerSet.mem_inf_iff, mem_faceIdeal_iff, mem_inf]
  exact ⟨fun h ↦ ⟨fun _ hσ hsub ↦ (h hσ hsub).1, fun _ hσ hsub ↦ (h hσ hsub).2⟩,
    fun ⟨hK, hL⟩ _ hσ hsub ↦ ⟨hK hσ hsub, hL hσ hsub⟩⟩

/-- The face ideal of `K.join L` is `K.faceIdeal.sumJoin L.faceIdeal`. -/
@[simp] theorem faceIdeal_join {α β : Type*} (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    (K.join L).faceIdeal = K.faceIdeal.sumJoin L.faceIdeal := by
  refine SetLike.ext fun S ↦ ?_
  rw [LowerSet.mem_sumJoin_iff]
  refine ⟨fun hS ↦ ⟨mem_faceIdeal_iff.mpr fun σ hσ hsub ↦ ?_,
      mem_faceIdeal_iff.mpr fun σ hσ hsub ↦ ?_⟩,
    fun ⟨hK, hL⟩ ↦ mem_faceIdeal_iff.mpr fun τ hτ hsub ↦ ?_⟩
  · have hmem : σ.disjSum (∅ : Finset β) ∈ K.join L := by
      refine mem_faceIdeal_iff.mp hS ?_ fun x hx ↦ ?_
      · rw [Finset.disjSum_empty]
        exact hσ.map
      · rw [Finset.mem_coe, Finset.disjSum_empty, Finset.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact hsub ha
    exact ((disjSum_mem_join_iff.mp hmem).2.1).resolve_left hσ.ne_empty
  · have hmem : (∅ : Finset α).disjSum σ ∈ K.join L := by
      refine mem_faceIdeal_iff.mp hS ?_ fun x hx ↦ ?_
      · rw [Finset.empty_disjSum]
        exact hσ.map
      · rw [Finset.mem_coe, Finset.empty_disjSum, Finset.mem_map] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact hsub hb
    exact ((disjSum_mem_join_iff.mp hmem).2.2).resolve_left hσ.ne_empty
  · refine mem_join_iff.mpr ⟨hτ, coe_mem_faceIdeal_iff.mp ?_, coe_mem_faceIdeal_iff.mp ?_⟩
    · exact K.faceIdeal.lower (fun _ ha ↦ hsub (Finset.mem_toLeft.mp ha)) hK
    · exact L.faceIdeal.lower (fun _ hb ↦ hsub (Finset.mem_toRight.mp hb)) hL

/-- Combinatorial Alexander dual of `K : PreAbstractSimplicialComplex ι`, whose faces are the
nonempty finite subsets `σ` with `(σ : Set ι) ∈ K.faceIdeal.alexanderDual`. -/
def alexanderDual (K : PreAbstractSimplicialComplex ι) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ (σ : Set ι) ∈ K.faceIdeal.alexanderDual}
  isRelLowerSet_faces := fun {_} ⟨hσ, hmem⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, K.faceIdeal.alexanderDual.lower (Finset.coe_subset.mpr hτσ) hmem⟩⟩

lemma alexanderDual_def (K : PreAbstractSimplicialComplex ι) :
    K.alexanderDual =
      { faces := {σ : Finset ι | σ.Nonempty ∧ (σ : Set ι) ∈ K.faceIdeal.alexanderDual}
        isRelLowerSet_faces := fun {_} ⟨hσ, hmem⟩ ↦
          ⟨hσ, fun _ hτσ hτ ↦
            ⟨hτ, K.faceIdeal.alexanderDual.lower (Finset.coe_subset.mpr hτσ) hmem⟩⟩ } := rfl

/-- `σ ∈ K.alexanderDual` holds iff `σ` is nonempty and `(σ : Set ι)ᶜ ∉ K.faceIdeal`. -/
@[simp, grind =] lemma mem_alexanderDual_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.alexanderDual ↔ σ.Nonempty ∧ (σ : Set ι)ᶜ ∉ K.faceIdeal := Iff.rfl

/-- `PreAbstractSimplicialComplex.alexanderDual` is antitone under subcomplex inclusion. -/
theorem alexanderDual_antitone : Antitone (alexanderDual (ι := ι)) :=
  fun _ _ hKL _ ⟨hσ, hmem⟩ ↦ ⟨hσ, fun h ↦ hmem (faceIdeal_mono hKL h)⟩

end General

section Fintype

variable {ι : Type*} [Fintype ι]

/-- Over a finite vertex type with decidable equality, `σ ∈ K.alexanderDual` holds iff `σ` is
nonempty, `σ ≠ Finset.univ`, and `σᶜ ∉ K`. -/
theorem mem_alexanderDual_compl_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {σ : Finset ι} :
    σ ∈ K.alexanderDual ↔ σ.Nonempty ∧ σ ≠ Finset.univ ∧ σᶜ ∉ K := by
  rw [mem_alexanderDual_iff, ← Finset.coe_compl, coe_mem_faceIdeal_iff, not_or,
    Finset.compl_eq_empty_iff]

/-- The full vertex set `Finset.univ` is never a face of `K.alexanderDual`. -/
@[simp high] theorem univ_notMem_alexanderDual (K : PreAbstractSimplicialComplex ι) :
    (Finset.univ : Finset ι) ∉ K.alexanderDual := by
  intro h
  have hmem := (mem_alexanderDual_iff.mp h).2
  rw [Finset.coe_univ, Set.compl_univ] at hmem
  exact hmem K.empty_mem_faceIdeal

/-- Over a nonempty finite vertex type, if `Finset.univ ∉ K`, then
`K.alexanderDual.faceIdeal = K.faceIdeal.alexanderDual`. -/
theorem faceIdeal_alexanderDual [Nonempty ι] {K : PreAbstractSimplicialComplex ι}
    (hK : (Finset.univ : Finset ι) ∉ K) :
    K.alexanderDual.faceIdeal = K.faceIdeal.alexanderDual := by
  classical
  refine SetLike.ext fun S ↦ ?_
  rw [← Set.coe_toFinset S, coe_mem_faceIdeal_iff, mem_alexanderDual_compl_iff,
    LowerSet.mem_alexanderDual_iff, ← Finset.coe_compl, coe_mem_faceIdeal_iff, not_or,
    Finset.compl_eq_empty_iff]
  rcases S.toFinset.eq_empty_or_nonempty with h_emp | h_ne
  · rw [h_emp]
    simp [Finset.univ_nonempty.ne_empty.symm, hK]
  · simp [h_ne, h_ne.ne_empty]

/-- Over a finite vertex type, `K.alexanderDual.alexanderDual = K` holds iff `Finset.univ ∉ K`. -/
@[simp] theorem alexanderDual_alexanderDual_eq_self_iff {K : PreAbstractSimplicialComplex ι} :
    K.alexanderDual.alexanderDual = K ↔ (Finset.univ : Finset ι) ∉ K := by
  refine ⟨fun h ↦ h ▸ univ_notMem_alexanderDual K.alexanderDual, fun hK ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with h_emp | h_ne
  · refine SetLike.ext fun σ ↦ ?_
    exact ⟨fun h ↦
        (h_emp.false (K.alexanderDual.alexanderDual.isRelLowerSet_faces h).1.choose).elim,
      fun h ↦ (h_emp.false (K.isRelLowerSet_faces h).1.choose).elim⟩
  · apply faceIdeal_injective
    rw [faceIdeal_alexanderDual (univ_notMem_alexanderDual K), faceIdeal_alexanderDual hK,
      LowerSet.alexanderDual_alexanderDual]

/-- Over a finite vertex type, `K.alexanderDual.alexanderDual = K` whenever `Finset.univ ∉ K`. -/
theorem alexanderDual_alexanderDual_of_univ_notMem {K : PreAbstractSimplicialComplex ι}
    (hK : (Finset.univ : Finset ι) ∉ K) :
    K.alexanderDual.alexanderDual = K :=
  alexanderDual_alexanderDual_eq_self_iff.mpr hK

/-- Over a nonempty finite vertex type, the dual of `(simplexBoundary Finset.univ).faceIdeal`
is `LowerSet.Iic (∅ : Set ι)`. -/
@[simp] theorem faceIdeal_simplexBoundary_univ_alexanderDual [Nonempty ι] :
    (simplexBoundary (Finset.univ : Finset ι)).faceIdeal.alexanderDual =
      LowerSet.Iic (∅ : Set ι) := by
  classical
  refine SetLike.ext fun S ↦ ?_
  rw [LowerSet.mem_alexanderDual_iff, LowerSet.mem_Iic_iff, Set.subset_empty_iff,
    ← Set.coe_toFinset Sᶜ, coe_mem_faceIdeal_iff, mem_simplexBoundary, Finset.ssubset_univ_iff]
  rcases Sᶜ.toFinset.eq_empty_or_nonempty with h_emp | h_ne
  · have hSc : Sᶜ = ∅ := by rw [← Set.coe_toFinset Sᶜ, h_emp, Finset.coe_empty]
    have hS : S = Set.univ := Set.compl_empty_iff.mp hSc
    rw [h_emp]
    simp [hS, Set.univ_nonempty.ne_empty]
  · simp only [h_ne.ne_empty, h_ne, true_and, false_or, not_ne_iff]
    rw [← Finset.coe_inj, Set.coe_toFinset, Finset.coe_univ, Set.compl_univ_iff]

/-- Over a nonempty finite vertex type, a subset `S` belongs to the face ideal of
`simplexBoundary Finset.univ` if and only if `S ≠ Set.univ`. -/
@[simp high] theorem mem_faceIdeal_simplexBoundary_univ_iff [Nonempty ι] {S : Set ι} :
    S ∈ (simplexBoundary (Finset.univ : Finset ι)).faceIdeal ↔ S ≠ Set.univ := by
  rw [← compl_compl S, ← LowerSet.notMem_alexanderDual_iff,
    faceIdeal_simplexBoundary_univ_alexanderDual, LowerSet.mem_Iic_iff, Set.subset_empty_iff,
    ne_eq, Set.compl_univ_iff]

/-- Over a nonempty finite vertex type, the carrier of `(simplexBoundary Finset.univ).faceIdeal`
is the complement of `{Set.univ}` in `Set ι`. -/
theorem coe_faceIdeal_simplexBoundary_univ [Nonempty ι] :
    ((simplexBoundary (Finset.univ : Finset ι)).faceIdeal : Set (Set ι)) =
      ({Set.univ} : Set (Set ι))ᶜ := by
  refine Set.ext fun S ↦ ?_
  rw [SetLike.mem_coe, mem_faceIdeal_simplexBoundary_univ_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]

/-- Over a nontrivial finite vertex type, every singleton `{v}` belongs to
`simplexBoundary Finset.univ`. -/
theorem singleton_mem_simplexBoundary_univ [Nontrivial ι] (v : ι) :
    ({v} : Finset ι) ∈ simplexBoundary (Finset.univ : Finset ι) :=
  singleton_mem_simplexBoundary.mpr ⟨Finset.mem_univ v, (Finset.singleton_ne_univ v).symm⟩

/-- The Alexander dual of `simplexBoundary Finset.univ` on a finite vertex type is `⊥`. -/
@[simp] theorem alexanderDual_simplexBoundary_univ :
    (simplexBoundary (Finset.univ : Finset ι)).alexanderDual = ⊥ := by
  refine SetLike.ext fun σ ↦ ⟨fun h ↦ ?_, False.elim⟩
  obtain ⟨⟨x, hx⟩, hmem⟩ := h
  have : Nonempty ι := ⟨x⟩
  have hsub : (σ : Set ι) ∈ LowerSet.Iic (∅ : Set ι) := by
    rwa [← faceIdeal_simplexBoundary_univ_alexanderDual]
  exact hsub hx

end Fintype

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section FaceIdeal

variable {ι : Type*}

/-- Face ideal of `K : AbstractSimplicialComplex ι`, via its underlying precomplex. -/
def faceIdeal (K : AbstractSimplicialComplex ι) : LowerSet (Set ι) :=
  K.toPreAbstractSimplicialComplex.faceIdeal

lemma faceIdeal_def (K : AbstractSimplicialComplex ι) :
    K.faceIdeal = K.toPreAbstractSimplicialComplex.faceIdeal := rfl

@[simp] lemma coe_faceIdeal (K : AbstractSimplicialComplex ι) :
    (K.faceIdeal : Set (Set ι)) =
      {S : Set ι | ∀ ⦃σ : Finset ι⦄, σ.Nonempty → (σ : Set ι) ⊆ S → σ ∈ K} := rfl

/-- Membership in `K.faceIdeal` holds iff every nonempty finite subset of `S` belongs to `K`. -/
@[simp, grind =] lemma mem_faceIdeal_iff {K : AbstractSimplicialComplex ι} {S : Set ι} :
    S ∈ K.faceIdeal ↔ ∀ ⦃σ : Finset ι⦄, σ.Nonempty → (σ : Set ι) ⊆ S → σ ∈ K := Iff.rfl

/-- The coercion of `σ : Finset ι` belongs to `K.faceIdeal` iff `σ = ∅` or `σ ∈ K`. -/
@[simp high] theorem coe_mem_faceIdeal_iff {K : AbstractSimplicialComplex ι} {σ : Finset ι} :
    (σ : Set ι) ∈ K.faceIdeal ↔ σ = ∅ ∨ σ ∈ K :=
  K.toPreAbstractSimplicialComplex.coe_mem_faceIdeal_iff

/-- The face ideal of `K.join L` is `K.faceIdeal.sumJoin L.faceIdeal`. -/
@[simp] theorem faceIdeal_join {α β : Type*} (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) :
    (K.join L).faceIdeal = K.faceIdeal.sumJoin L.faceIdeal := by
  rw [faceIdeal_def, join_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.faceIdeal_join, ← faceIdeal_def, ← faceIdeal_def]

end FaceIdeal

section SimplexBoundaryUniv

variable (ι : Type*) [Fintype ι] [Nontrivial ι]

/-- The boundary of the full simplex on a nontrivial finite vertex type `ι` as an
`AbstractSimplicialComplex ι`, whose faces are the nonempty proper subsets of `Finset.univ`. -/
def simplexBoundaryUniv : AbstractSimplicialComplex ι :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex ι
    (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset ι))
    PreAbstractSimplicialComplex.singleton_mem_simplexBoundary_univ

lemma simplexBoundaryUniv_def :
    simplexBoundaryUniv ι =
      PreAbstractSimplicialComplex.toAbstractSimplicialComplex ι
        (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset ι))
        PreAbstractSimplicialComplex.singleton_mem_simplexBoundary_univ := rfl

/-- The underlying precomplex of `simplexBoundaryUniv ι` is
`PreAbstractSimplicialComplex.simplexBoundary Finset.univ`. -/
@[simp] theorem simplexBoundaryUniv_toPreAbstractSimplicialComplex :
    (simplexBoundaryUniv ι).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset ι) := rfl

/-- The face ideal of `simplexBoundaryUniv ι` coincides with that of
`PreAbstractSimplicialComplex.simplexBoundary Finset.univ`. -/
@[simp] theorem faceIdeal_simplexBoundaryUniv :
    (simplexBoundaryUniv ι).faceIdeal =
      (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset ι)).faceIdeal := rfl

end SimplexBoundaryUniv

section MemSimplexBoundaryUniv

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- A finite set `σ` is a face of `simplexBoundaryUniv ι` iff `σ` is nonempty and
`σ ⊂ Finset.univ`. -/
@[simp, grind =] theorem mem_simplexBoundaryUniv_iff {σ : Finset ι} :
    σ ∈ simplexBoundaryUniv ι ↔ σ.Nonempty ∧ σ ⊂ Finset.univ := by
  rw [← mem_toPreAbstractSimplicialComplex, simplexBoundaryUniv_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_simplexBoundary]

end MemSimplexBoundaryUniv

section ConcreteWitnesses

/-- On `Fin 3`, a subset `S` belongs to `(⊥ : AbstractSimplicialComplex (Fin 3)).faceIdeal` iff
`(Set.toFinite S).toFinset.card ≤ 1`. -/
theorem mem_faceIdeal_bot_fin_three_iff {S : Set (Fin 3)} :
    S ∈ (⊥ : AbstractSimplicialComplex (Fin 3)).faceIdeal ↔
      (Set.toFinite S).toFinset.card ≤ 1 := by
  have hmem : S ∈ (⊥ : AbstractSimplicialComplex (Fin 3)).faceIdeal ↔
      ((Set.toFinite S).toFinset : Set (Fin 3)) ∈
        (⊥ : AbstractSimplicialComplex (Fin 3)).faceIdeal := by
    rw [Set.Finite.coe_toFinset]
  rw [hmem, coe_mem_faceIdeal_iff, TauCeti.AbstractSimplicialComplex.mem_bot]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (h | ⟨v, h⟩) <;> simp [h]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · exact Or.inr (Finset.card_eq_one.mp h1)

/-- The underlying precomplex of `⊥ : AbstractSimplicialComplex (Fin 3)` (three disjoint vertices)
is equal to its own combinatorial Alexander dual. -/
theorem alexanderDual_bot_fin_three :
    (⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.alexanderDual =
      (⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff, mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_bot, mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_bot]
  refine ⟨fun ⟨hnon, hne_univ, hnot_compl⟩ ↦ ?_, ?_⟩
  · have hpos : 0 < σ.card := Finset.card_pos.mpr hnon
    have hlt : σ.card < 3 := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
    have hc : σᶜ.card ≠ 1 := mt Finset.card_eq_one.mp hnot_compl
    rw [Finset.card_compl, Fintype.card_fin] at hc
    exact Finset.card_eq_one.mp (by omega)
  · rintro ⟨v, rfl⟩
    refine ⟨Finset.singleton_nonempty v, ?_, ?_⟩
    · intro hu
      have hc := congrArg Finset.card hu
      simp at hc
    · rintro ⟨w, hw⟩
      have hc := congrArg Finset.card hw
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Finset.card_singleton] at hc
      omega

/-- The face ideal of `⊥ : AbstractSimplicialComplex (Fin 3)` (three isolated vertices) is equal
to its own combinatorial Alexander dual. -/
theorem alexanderDual_faceIdeal_bot_fin_three :
    (⊥ : AbstractSimplicialComplex (Fin 3)).faceIdeal.alexanderDual =
      (⊥ : AbstractSimplicialComplex (Fin 3)).faceIdeal := by
  rw [faceIdeal_def, ← PreAbstractSimplicialComplex.faceIdeal_alexanderDual,
    alexanderDual_bot_fin_three]
  rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_bot]
  rintro ⟨v, hv⟩
  have hc := congrArg Finset.card hv
  simp at hc

/-- On `Fin 3`, `PreAbstractSimplicialComplex.simplexBoundary Finset.univ` is distinct from its
combinatorial Alexander dual. -/
theorem alexanderDual_simplexBoundary_univ_fin_three_ne_self :
    (PreAbstractSimplicialComplex.simplexBoundary
      (Finset.univ : Finset (Fin 3))).alexanderDual ≠
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3)) := by
  rw [PreAbstractSimplicialComplex.alexanderDual_simplexBoundary_univ]
  intro h
  have hmem : ({0} : Finset (Fin 3)) ∈
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3)) :=
    PreAbstractSimplicialComplex.singleton_mem_simplexBoundary_univ 0
  rw [← h] at hmem
  exact hmem

/-- On `Fin 3`, the face ideal of `simplexBoundaryUniv (Fin 3)` is distinct from its
combinatorial Alexander dual. -/
theorem alexanderDual_faceIdeal_simplexBoundary_univ_fin_three_ne_self :
    (simplexBoundaryUniv (Fin 3)).faceIdeal.alexanderDual ≠
      (simplexBoundaryUniv (Fin 3)).faceIdeal := by
  rw [faceIdeal_simplexBoundaryUniv,
    PreAbstractSimplicialComplex.faceIdeal_simplexBoundary_univ_alexanderDual]
  intro h
  have hmem : ({0} : Set (Fin 3)) ∈
      (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3))).faceIdeal := by
    rw [PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff]
    intro hu
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hu.symm ▸ Set.mem_univ 1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  rw [← h, LowerSet.mem_Iic_iff, Set.subset_empty_iff] at hmem
  exact Set.singleton_ne_empty 0 hmem

/-- There exists a `PreAbstractSimplicialComplex (Fin 3)` equal to its own Alexander dual. -/
theorem exists_alexanderDual_eq_self_fin_three :
    ∃ K : PreAbstractSimplicialComplex (Fin 3), K.alexanderDual = K :=
  ⟨(⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex,
    alexanderDual_bot_fin_three⟩

/-- There exists a `PreAbstractSimplicialComplex (Fin 3)` distinct from its Alexander dual. -/
theorem exists_alexanderDual_ne_self_fin_three :
    ∃ K : PreAbstractSimplicialComplex (Fin 3), K.alexanderDual ≠ K :=
  ⟨PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3)),
    alexanderDual_simplexBoundary_univ_fin_three_ne_self⟩

end ConcreteWitnesses

end AbstractSimplicialComplex
