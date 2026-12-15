/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Preorder.Finite

/-!
# Abstract data for the base construction in Proposition 1 of Chiba–Przymusiński–Rudin

This file sets up the second half of the proof of Proposition 1 of K. Chiba,
T. C. Przymusiński and M. E. Rudin, *Normality of product spaces and Morita's conjectures*,
Topology Appl. 22 (1986), 19–32. In the paper, a separating open set in the product of `Y` with
a Bing-type space yields, for every finite partial function `σ`, an open set `V σ ⊆ Y`, and for
every point `x` of an open set `U` a chosen `σ` with `x ∈ V σ ⊆ U` that is minimal for `x`. The
paper then states two facts about these sets (a closure fact for indices of bounded size, and,
under the hypothesis that closures commute with increasing `ω₁`-unions, countability of the
minimal indices of each point), and from them builds a σ-locally finite base of `Y`.

Here we record exactly what the base construction uses as the structure `CprBaseData Y S`, where
`S` is any preordered type of indices in which each index has finitely many predecessors. We then
prove the ingredients used by the construction: the enumeration of the minimal indices of each
point, the sets `O(j)` (`CprBaseData.lower`) and `W_ij(y)` (`CprBaseData.nbhd`) with the key
property (K) of the paper's proof (`CprBaseData.mem_V_of_mem_nbhd`), the refinement lemma that
turns paracompactness and "open sets are `F_σ`" into countably many locally finite refinements
(`Refiner`, `Refiner.nonempty`), and a criterion for local finiteness of a family of families
(`locallyFinite_of_fibres`). The construction itself is in `Prop1Base`.

## Main definitions

* `TopologyByExample.Morita.IsMinSig`: `σ` is a minimal index of `x`.
* `TopologyByExample.Morita.CprBaseData`: the abstract data.
* `TopologyByExample.Morita.CprBaseData.enum`: an enumeration of the minimal indices of a point.
* `TopologyByExample.Morita.CprBaseData.lower`, `CprBaseData.nbhd`: the sets `O(j)`, `W_ij(y)`.
* `TopologyByExample.Morita.Refiner`: a choice of locally finite refinements of every family.

## References

The arguments follow the proof of Proposition 1 in the paper cited above (pp. 25–28), with the
details the paper leaves out supplied by us; nothing here is claimed to be new. The refinement
lemma and the local-finiteness criterion are standard.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample.Morita

variable {Y : Type*} [TopologicalSpace Y] {S : Type*} [Preorder S]

/-- `σ` is a *minimal index* of `x` for the family `V`: `x ∈ V σ`, and `x ∉ V τ` for every
`τ < σ`. -/
def IsMinSig (V : S → Set Y) (x : Y) (σ : S) : Prop :=
  x ∈ V σ ∧ ∀ τ < σ, x ∉ V τ

/-- The data used by the base construction in the proof of Proposition 1 of Chiba–Przymusiński–
Rudin. The indices `S` (finite partial functions in the paper) are preordered by extension, and
each index has finitely many predecessors. Each index `σ` has an open set `V σ` and a size `size σ`
(the size of the domain, in the paper). For every point `x` of an open set `U` there is a chosen
index `sig x U` that is minimal for `x` with `V (sig x U) ⊆ U` (the paper's Fact (3)). If every
pair `(x, U)` of a family `Q` has `x ∈ U` open, `size (sig x U) ≤ n` and `y ∉ U`, then `y` is not
in the closure of the union of the `V (sig x U)` (the paper's Fact (4)). Finally, every point has
countably many minimal indices (the paper's Claim). -/
structure CprBaseData (Y : Type*) [TopologicalSpace Y] (S : Type*) [Preorder S] where
  /-- The size of an index. -/
  size : S → ℕ
  /-- The open set of an index. -/
  V : S → Set Y
  /-- Each `V σ` is open. -/
  isOpen_V : ∀ σ, IsOpen (V σ)
  /-- Each index has finitely many predecessors. -/
  finite_le : ∀ σ : S, {τ : S | τ ≤ σ}.Finite
  /-- The chosen index of a point of an open set. -/
  sig : Y → Set Y → S
  /-- Fact (3)(a): the chosen index is minimal for the point. -/
  isMinSig_sig : ∀ x U, IsOpen U → x ∈ U → IsMinSig V x (sig x U)
  /-- Fact (3)(b): the open set of the chosen index lies in the given open set. -/
  V_sig_subset : ∀ x U, IsOpen U → x ∈ U → V (sig x U) ⊆ U
  /-- Fact (4): indices of bounded size of open sets missing `y` stay away from `y`. -/
  not_mem_closure : ∀ (n : ℕ) (y : Y) (Q : Set (Y × Set Y)),
    (∀ q ∈ Q, q.1 ∈ q.2 ∧ IsOpen q.2 ∧ size (sig q.1 q.2) ≤ n ∧ y ∉ q.2) →
    y ∉ closure (⋃ q ∈ Q, V (sig q.1 q.2))
  /-- The Claim: each point has countably many minimal indices. -/
  countable : ∀ y, {σ | IsMinSig V y σ}.Countable

namespace CprBaseData

variable (D : CprBaseData Y S)

/-- A point of `V σ` has a minimal index below `σ`. -/
theorem exists_isMinSig_le {y : Y} {σ : S} (h : y ∈ D.V σ) :
    ∃ τ ≤ σ, IsMinSig D.V y τ := by
  have hfin : {τ | τ ≤ σ ∧ y ∈ D.V τ}.Finite :=
    (D.finite_le σ).subset fun τ hτ ↦ hτ.1
  obtain ⟨τ, ⟨hτσ, hyτ⟩, hmin⟩ := hfin.exists_minimal ⟨σ, le_rfl, h⟩
  refine ⟨τ, hτσ, hyτ, fun τ' hτ' hyτ' ↦ ?_⟩
  exact hτ'.not_ge (hmin ⟨hτ'.le.trans hτσ, hyτ'⟩ hτ'.le)

/-- The minimal indices of a point form a nonempty countable set, hence a range of a sequence. -/
theorem exists_enum (y : Y) : ∃ f : ℕ → S, {σ | IsMinSig D.V y σ} = range f :=
  (D.countable y).exists_eq_range ⟨_, D.isMinSig_sig y univ isOpen_univ (mem_univ y)⟩

/-- An enumeration `i ↦ σ_{iy}` of the minimal indices of `y` (repetitions allowed). -/
noncomputable def enum (y : Y) : ℕ → S :=
  (D.exists_enum y).choose

/-- Each enumerated index is minimal. -/
theorem isMinSig_enum (y : Y) (i : ℕ) : IsMinSig D.V y (D.enum y i) := by
  have := (D.exists_enum y).choose_spec
  exact (this.symm ▸ mem_range_self i : D.enum y i ∈ {σ | IsMinSig D.V y σ})

/-- Each minimal index is enumerated. -/
theorem exists_enum_eq {y : Y} {σ : S} (h : IsMinSig D.V y σ) : ∃ i, D.enum y i = σ := by
  have := (D.exists_enum y).choose_spec
  exact (this ▸ h : σ ∈ range (D.enum y))

/-- A point lies in the open set of each of its enumerated indices. -/
theorem mem_V_enum (y : Y) (i : ℕ) : y ∈ D.V (D.enum y i) :=
  (D.isMinSig_enum y i).1

/-- The set `O(j)`: the union of the `V (sig x U)` over the open sets `U ⊆ O`, the points
`x ∈ U` and indices of size at most `j`. -/
def lower (O : Set Y) (j : ℕ) : Set Y :=
  ⋃ x, ⋃ (U : Set Y), ⋃ (_ : x ∈ U ∧ IsOpen U ∧ U ⊆ O ∧ D.size (D.sig x U) ≤ j), D.V (D.sig x U)

/-- A point `p` of `V σ` lies in `(V σ)(j)` for `j` the size of `sig p (V σ)`. -/
theorem mem_lower_self {p : Y} {σ : S} (hp : p ∈ D.V σ) :
    p ∈ D.lower (D.V σ) (D.size (D.sig p (D.V σ))) :=
  mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨D.V σ, mem_iUnion.2 ⟨⟨hp, D.isOpen_V σ, subset_rfl, le_rfl⟩,
    (D.isMinSig_sig p _ (D.isOpen_V σ) hp).1⟩⟩⟩

/-- The set `W_ij(y)`: `V σ_{iy}` minus the closure of the union of the sets `(V σ_{ix})(j)` over
the points `x` with `y ∉ V σ_{ix}`. -/
noncomputable def nbhd (i j : ℕ) (y : Y) : Set Y :=
  D.V (D.enum y i) \ closure (⋃ x, ⋃ (_ : y ∉ D.V (D.enum x i)), D.lower (D.V (D.enum x i)) j)

/-- `W_ij(y)` is open. -/
theorem isOpen_nbhd (i j : ℕ) (y : Y) : IsOpen (D.nbhd i j y) :=
  (D.isOpen_V _).sdiff isClosed_closure

/-- `W_ij(y)` contains `y`: this is where Fact (4) is used. -/
theorem mem_nbhd_self (i j : ℕ) (y : Y) : y ∈ D.nbhd i j y := by
  refine ⟨D.mem_V_enum y i, fun hy ↦ ?_⟩
  set Q : Set (Y × Set Y) := {q | q.1 ∈ q.2 ∧ IsOpen q.2 ∧ D.size (D.sig q.1 q.2) ≤ j ∧
    ∃ x, q.2 ⊆ D.V (D.enum x i) ∧ y ∉ D.V (D.enum x i)}
  refine D.not_mem_closure j y Q (fun q hq ↦ ?_) (closure_mono ?_ hy)
  · obtain ⟨h1, h2, h3, x, hx, hyx⟩ := hq
    exact ⟨h1, h2, h3, fun hyq ↦ hyx (hx hyq)⟩
  · simp only [lower, iUnion_subset_iff]
    intro x hyx x' U ⟨hx'U, hU, hUO, hsize⟩ z hz
    exact mem_iUnion₂.2 ⟨(x', U), ⟨hx'U, hU, hsize, x, hUO, hyx⟩, hz⟩

/-- **Property (K).** If `p ∈ (V σ_{ip})(j)` and `p ∈ W_ij(y)`, then `y ∈ V σ_{ip}`. -/
theorem mem_V_of_mem_nbhd {i j : ℕ} {p y : Y} (hp : p ∈ D.lower (D.V (D.enum p i)) j)
    (hpy : p ∈ D.nbhd i j y) : y ∈ D.V (D.enum p i) := by
  by_contra hy
  exact hpy.2 (subset_closure (mem_iUnion₂.2 ⟨p, hy, hp⟩))

end CprBaseData

/-- A choice, for every family `G` of subsets of `Y` indexed by `Y`, of countably many locally
finite families of open sets refining the interiors of the `G x` member by member and covering
their union. -/
structure Refiner (Y : Type*) [TopologicalSpace Y] where
  /-- The `j`-th refinement of the family `G`, indexed like `G`. -/
  R : (Y → Set Y) → ℕ → Y → Set Y
  /-- The refinements consist of open sets. -/
  isOpen : ∀ G j x, IsOpen (R G j x)
  /-- Each refinement is locally finite. -/
  locallyFinite : ∀ G j, LocallyFinite (R G j)
  /-- Each member lies in the interior of the corresponding member of `G`. -/
  subset : ∀ G j x, R G j x ⊆ interior (G x)
  /-- Together the refinements cover the union of the interiors. -/
  iUnion_eq : ∀ G, ⋃ j, ⋃ x, R G j x = ⋃ x, interior (G x)

/-- **Lemma R.** In a paracompact space in which every open set is a countable union of closed
sets, every family of open sets has countably many locally finite open refinements, indexed like
the family, that together cover its union. -/
theorem exists_locallyFinite_refinements [ParacompactSpace Y]
    (hFσ : ∀ U : Set Y, IsOpen U → ∃ C : ℕ → Set Y, (∀ n, IsClosed (C n)) ∧ ⋃ n, C n = U)
    {ι : Type*} (G : ι → Set Y) (hG : ∀ x, IsOpen (G x)) :
    ∃ R : ℕ → ι → Set Y, (∀ j x, IsOpen (R j x)) ∧ (∀ j, LocallyFinite (R j)) ∧
      (∀ j x, R j x ⊆ G x) ∧ ⋃ j, ⋃ x, R j x = ⋃ x, G x := by
  obtain ⟨C, hC, hCU⟩ := hFσ _ (isOpen_iUnion hG)
  have key : ∀ j, ∃ v : Option ι → Set Y, (∀ a, IsOpen (v a)) ∧ ⋃ a, v a = univ ∧
      LocallyFinite v ∧ ∀ a, v a ⊆ Option.elim a (C j)ᶜ G := fun j ↦ by
    refine precise_refinement _ (fun a ↦ ?_) (eq_univ_of_forall fun z ↦ ?_)
    · cases a with
      | none => exact (hC j).isOpen_compl
      | some x => exact hG x
    · by_cases hz : z ∈ C j
      · obtain ⟨x, hx⟩ := mem_iUnion.1 (hCU ▸ mem_iUnion.2 ⟨j, hz⟩ : z ∈ ⋃ x, G x)
        exact mem_iUnion.2 ⟨some x, hx⟩
      · exact mem_iUnion.2 ⟨none, hz⟩
  choose v hvo hvc hvlf hvsub using key
  refine ⟨fun j x ↦ v j (some x), fun j x ↦ hvo j _,
    fun j ↦ (hvlf j).comp_injective (Option.some_injective ι), fun j x ↦ hvsub j (some x), ?_⟩
  refine (iUnion_subset fun j ↦ iUnion_subset fun x ↦
    (hvsub j (some x)).trans (subset_iUnion G x)).antisymm fun z hz ↦ ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hCU.symm ▸ hz : z ∈ ⋃ n, C n)
  obtain ⟨a, ha⟩ := mem_iUnion.1 ((hvc j).symm ▸ mem_univ z : z ∈ ⋃ a, v j a)
  cases a with
  | none => exact absurd hj (hvsub j none ha)
  | some x => exact mem_iUnion₂.2 ⟨j, x, ha⟩

/-- Under paracompactness and "open sets are `F_σ`", a `Refiner` exists. -/
theorem Refiner.nonempty [ParacompactSpace Y]
    (hFσ : ∀ U : Set Y, IsOpen U → ∃ C : ℕ → Set Y, (∀ n, IsClosed (C n)) ∧ ⋃ n, C n = U) :
    Nonempty (Refiner Y) := by
  choose R hRo hRlf hRsub hRU using fun G : Y → Set Y ↦
    exists_locallyFinite_refinements hFσ (fun x ↦ interior (G x)) fun _ ↦ isOpen_interior
  exact ⟨⟨R, hRo, hRlf, hRsub, hRU⟩⟩

/-- A family `F` is locally finite if each member lies in a member `f (φ k)` of a locally finite
family `f`, and for each `a` the nonempty members `F k` with `φ k = a` form a locally finite
family. -/
theorem locallyFinite_of_fibres {ι κ : Type*} {f : ι → Set Y} {F : κ → Set Y}
    (hf : LocallyFinite f) (φ : κ → ι) (hφ : ∀ k, F k ⊆ f (φ k))
    (hfib : ∀ a, LocallyFinite fun k : {k // φ k = a ∧ (F k).Nonempty} ↦ F k) :
    LocallyFinite F := by
  intro p
  obtain ⟨t, ht, htf⟩ := hf p
  choose u hu hfin using fun a ↦ hfib a p
  refine ⟨t ∩ ⋂ a ∈ htf.toFinset, u a,
    inter_mem ht ((Finset.iInter_mem_sets _).2 fun a _ ↦ hu a), ?_⟩
  refine (htf.biUnion fun a _ ↦ (hfin a).image fun k ↦ k.val).subset ?_
  rintro k ⟨z, hzF, hzt, hzu⟩
  have ha : φ k ∈ {a | (f a ∩ t).Nonempty} := ⟨z, hφ k hzF, hzt⟩
  exact mem_iUnion₂.2 ⟨φ k, ha, ⟨k, rfl, z, hzF⟩,
    ⟨z, hzF, mem_iInter₂.1 hzu _ (htf.mem_toFinset.2 ha)⟩, rfl⟩

end TopologyByExample.Morita
