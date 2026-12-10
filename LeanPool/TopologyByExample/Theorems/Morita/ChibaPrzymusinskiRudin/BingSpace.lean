/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Data.Set.Card
public import LeanPool.TopologyByExample.Theorems.Morita.PerfectlyNormalProd

/-!
# A modified Bing space over an arbitrary label set

For a type `P` of labels, `BingCPR P` is a variant of Bing's Example G built over `P`. Put
`T = Set P`. Each label `p` gives the function `f_p : T → Bool` with `f_p A = true` exactly when
`p ∈ A`. The points of `BingCPR P` are the labels (standing for the functions `f_p`) together with
the finite partial functions `σ` from `T` to `Bool` (the type `BingCPR.Sig P`). For such a `σ`,
the set `basic σ` consists of the labels whose function extends `σ` and of the finite partial
functions extending `σ`. The finite partial functions are isolated points, and the sets
`basic σ` containing `point p` form a neighbourhood base at `point p`.

We prove that two basic sets meet exactly when their partial functions agree on their common
domain, in which case the intersection is the basic set of the union; that the set of labels is
closed and discrete; that the space is completely normal; and, for infinite `P`, that it is `T₁`
and perfectly normal. By Morita's theorem its product with every metrizable space is then normal.

For normality we separate two separated sets `s`, `t` by means of the set of points taking the
value `true` at the coordinate `S = {p | point p ∈ s}`, which is clopen; for perfect normality we
write every set as a countable intersection of open sets, using that the labels, and for each `n`
the finite partial functions with domain of size at most `n`, form closed discrete sets.

## Main definitions

* `TopologyByExample.Morita.BingCPR`: the space, with constructors `point` and `fin`.
* `TopologyByExample.Morita.BingCPR.Sig`: finite partial functions from `Set P` to `Bool`.
* `TopologyByExample.Morita.BingCPR.basic`: the basic open set of a finite partial function.
* `TopologyByExample.Morita.BingCPR.restrict`: the restriction of `f_p` to a finite set.

## Main results

* `TopologyByExample.Morita.BingCPR.nhds_point_basis`: the neighbourhood base at a label.
* `TopologyByExample.Morita.BingCPR.basic_inter_nonempty_iff`, `basic_inter`: compatibility.
* `TopologyByExample.Morita.BingCPR.isClosed_range_point`: the labels form a closed discrete set.
* Instances `CompletelyNormalSpace`, and for infinite `P`, `T1Space` and `PerfectlyNormalSpace`.
* `TopologyByExample.Morita.BingCPR.normalSpace_prod_metrizable`: for infinite `P`, the product
  with every metrizable space is normal.

## References

* R. H. Bing, *Metrization of topological spaces*, Canad. J. Math. 3 (1951), 175–186, Example G.
* K. Chiba, T. C. Przymusiński and M. E. Rudin, *Normality of product spaces and Morita's
  conjectures*, Topology Appl. 22 (1986), 19–32: the proof of Proposition 1 uses this modified
  form of Bing's space and states its perfect normality without proof. The proofs here are our
  own; nothing in them is claimed to be new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.Morita

namespace BingCPR

/-- Finite partial functions from `Set P` to `Bool`, encoded as `Option`-valued functions with
finite domain. -/
@[ext] structure Sig (P : Type) where
  /-- The value at each coordinate, `none` off the domain. -/
  toFun : Set P → Option Bool
  /-- The domain is finite. -/
  finite_dom : {A | toFun A ≠ none}.Finite

end BingCPR

/-- The modified Bing space over the label set `P`: labels together with finite partial
functions from `Set P` to `Bool`. -/
inductive BingCPR (P : Type) where
  /-- The point `f_p` of a label `p`. -/
  | point : P → BingCPR P
  /-- An isolated point given by a finite partial function. -/
  | fin : BingCPR.Sig P → BingCPR P

namespace BingCPR

variable {P : Type}

/-! ### Finite partial functions -/

namespace Sig

/-- The domain of a finite partial function. -/
def dom (σ : Sig P) : Set (Set P) := {A | σ.toFun A ≠ none}

/-- The domain as a finset. -/
def domFinset (σ : Sig P) : Finset (Set P) := σ.finite_dom.toFinset

/-- Membership in the domain finset. -/
theorem mem_domFinset {σ : Sig P} {A : Set P} : A ∈ σ.domFinset ↔ σ.toFun A ≠ none :=
  Set.Finite.mem_toFinset _

/-- A coordinate with a value lies in the domain. -/
theorem mem_domFinset_of_eq_some {σ : Sig P} {A : Set P} {b : Bool}
    (h : σ.toFun A = some b) : A ∈ σ.domFinset :=
  mem_domFinset.2 (by simp [h])

/-- Extension of finite partial functions: `σ ≤ τ` when `τ` extends `σ`. -/
instance : LE (Sig P) := ⟨fun σ τ ↦ ∀ A b, σ.toFun A = some b → τ.toFun A = some b⟩

/-- Unfolding extension. -/
theorem le_def {σ τ : Sig P} : σ ≤ τ ↔ ∀ A b, σ.toFun A = some b → τ.toFun A = some b :=
  Iff.rfl

/-- Extension is a preorder. -/
instance : Preorder (Sig P) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ A b h := h₂ A b (h₁ A b h)

/-- Two finite partial functions are compatible when they agree on their common domain. -/
def Compatible (σ γ : Sig P) : Prop :=
  ∀ A b c, σ.toFun A = some b → γ.toFun A = some c → b = c

/-- The union of two finite partial functions (the left one wins off compatibility). -/
def union (σ γ : Sig P) : Sig P where
  toFun A := (σ.toFun A).or (γ.toFun A)
  finite_dom := by
    refine (σ.finite_dom.union γ.finite_dom).subset fun A hA ↦ ?_
    change (σ.toFun A).or (γ.toFun A) ≠ none at hA
    change σ.toFun A ≠ none ∨ γ.toFun A ≠ none
    cases h : σ.toFun A with
    | none => rw [h, Option.none_or] at hA; exact Or.inr hA
    | some b => exact Or.inl (by simp)

/-- The union extends its left part. -/
theorem le_union_left (σ γ : Sig P) : σ ≤ union σ γ := fun A b h ↦ by
  simp [union, h]

/-- For compatible partial functions, the union extends its right part. -/
theorem le_union_right {σ γ : Sig P} (h : Compatible σ γ) : γ ≤ union σ γ := fun A c hc ↦ by
  simp only [union]
  cases hs : σ.toFun A with
  | none => simp [hc]
  | some b => simp [h A b c hs hc]

end Sig

open Classical in
/-- The value `f_p A` of the function of a label: `true` exactly when `p ∈ A`. -/
def ind (p : P) (A : Set P) : Bool := decide (p ∈ A)

/-- `f_p A` is `true` exactly when `p ∈ A`. -/
@[simp] theorem ind_eq_true {p : P} {A : Set P} : ind p A = true ↔ p ∈ A := by
  simp [ind]

/-- `f_p A` is `false` exactly when `p ∉ A`. -/
@[simp] theorem ind_eq_false {p : P} {A : Set P} : ind p A = false ↔ p ∉ A := by
  simp [ind]

/-- Two labels have the same value at `A` when they lie in `A` together. -/
theorem ind_eq_ind_iff {p q : P} {A : Set P} : ind q A = ind p A ↔ (q ∈ A ↔ p ∈ A) := by
  cases h : ind p A <;> simp_all

open Classical in
/-- The restriction of `f_p` to a finite set `D` of coordinates. -/
def restrict (p : P) (D : Finset (Set P)) : Sig P where
  toFun A := if A ∈ D then some (ind p A) else none
  finite_dom := D.finite_toSet.subset fun A hA ↦ by
    by_contra h
    exact hA (by simp [Finset.mem_coe.not.1 h])

/-- The restriction on its domain. -/
theorem restrict_toFun_of_mem {p : P} {D : Finset (Set P)} {A : Set P} (hA : A ∈ D) :
    (restrict p D).toFun A = some (ind p A) := by
  simp [restrict, hA]

/-- The restriction off its domain. -/
theorem restrict_toFun_of_notMem {p : P} {D : Finset (Set P)} {A : Set P} (hA : A ∉ D) :
    (restrict p D).toFun A = none := by
  simp [restrict, hA]

/-- A value of a restriction comes from its domain and is the value of `f_p`. -/
theorem restrict_toFun_eq_some {p : P} {D : Finset (Set P)} {A : Set P} {b : Bool}
    (h : (restrict p D).toFun A = some b) : A ∈ D ∧ ind p A = b := by
  by_cases hA : A ∈ D
  · rw [restrict_toFun_of_mem hA] at h
    exact ⟨hA, Option.some_injective _ h⟩
  · rw [restrict_toFun_of_notMem hA] at h
    cases h

/-- Restricting to a larger set extends the restriction. -/
theorem restrict_mono (p : P) {D D' : Finset (Set P)} (h : D ⊆ D') :
    restrict p D ≤ restrict p D' := fun A b hb ↦ by
  obtain ⟨hA, rfl⟩ := restrict_toFun_eq_some hb
  exact restrict_toFun_of_mem (h hA)

/-! ### Points and basic sets -/

/-- The value of a point at a coordinate: `f_p A` for a label, `σ A` for a partial function. -/
def val : BingCPR P → Set P → Option Bool
  | point p, A => some (ind p A)
  | fin τ, A => τ.toFun A

/-- The basic set of `σ`: the points extending `σ`. -/
def basic (σ : Sig P) : Set (BingCPR P) := {x | ∀ A b, σ.toFun A = some b → x.val A = some b}

/-- Membership in a basic set. -/
theorem mem_basic {σ : Sig P} {x : BingCPR P} :
    x ∈ basic σ ↔ ∀ A b, σ.toFun A = some b → x.val A = some b := Iff.rfl

/-- A label lies in `basic σ` when `f_p` extends `σ`. -/
theorem point_mem_basic {σ : Sig P} {p : P} :
    point p ∈ basic σ ↔ ∀ A b, σ.toFun A = some b → ind p A = b := by
  simp [mem_basic, val]

/-- A partial function lies in `basic σ` when it extends `σ`. -/
theorem fin_mem_basic {σ τ : Sig P} : fin τ ∈ basic σ ↔ σ ≤ τ := Iff.rfl

/-- Extending the partial function shrinks the basic set. -/
theorem basic_anti {σ τ : Sig P} (h : σ ≤ τ) : basic τ ⊆ basic σ :=
  fun _ hx A b hb ↦ hx A b (h A b hb)

/-- A label lies in the basic set of the restriction of `f_p` to `D` when it lies in the same
members of `D` as `p`. -/
theorem point_mem_basic_restrict {p q : P} {D : Finset (Set P)} :
    point q ∈ basic (restrict p D) ↔ ∀ A ∈ D, (q ∈ A ↔ p ∈ A) := by
  simp only [point_mem_basic]
  constructor
  · intro h A hA
    exact ind_eq_ind_iff.1 (h A _ (restrict_toFun_of_mem hA))
  · intro h A b hb
    obtain ⟨hA, rfl⟩ := restrict_toFun_eq_some hb
    exact ind_eq_ind_iff.2 (h A hA)

/-- A label lies in the basic set of each of its restrictions. -/
theorem point_mem_basic_restrict_self (p : P) (D : Finset (Set P)) :
    point p ∈ basic (restrict p D) :=
  point_mem_basic_restrict.2 fun _ _ ↦ Iff.rfl

/-- A partial function in the basic set of a restriction to `D` is defined on `D`. -/
theorem fin_mem_basic_restrict {p : P} {D : Finset (Set P)} {τ : Sig P}
    (h : fin τ ∈ basic (restrict p D)) {A : Set P} (hA : A ∈ D) : τ.toFun A ≠ none := by
  have : τ.toFun A = some (ind p A) := h A _ (restrict_toFun_of_mem hA)
  simp [this]

/-- The points of the basic set of a restriction of `f_p` agree with `f_p` on its domain. -/
theorem val_of_mem_basic_restrict {p : P} {D : Finset (Set P)} {x : BingCPR P}
    (h : x ∈ basic (restrict p D)) {A : Set P} (hA : A ∈ D) :
    x.val A = some (ind p A) :=
  h A _ (restrict_toFun_of_mem hA)

/-- A label lying in `basic σ` lies in the basic set of its own restriction to `dom σ`, which is
contained in `basic σ`. -/
theorem basic_restrict_dom_subset {σ : Sig P} {p : P} (h : point p ∈ basic σ) :
    basic (restrict p σ.domFinset) ⊆ basic σ := by
  apply basic_anti
  intro A b hb
  rw [restrict_toFun_of_mem (Sig.mem_domFinset_of_eq_some hb), point_mem_basic.1 h A b hb]

/-- Labels in the basic set of a restriction of `f_p` have the same restriction. -/
theorem restrict_eq_of_mem {p q : P} {D : Finset (Set P)}
    (h : point q ∈ basic (restrict p D)) : restrict q D = restrict p D := by
  ext A : 2
  by_cases hA : A ∈ D
  · rw [restrict_toFun_of_mem hA, restrict_toFun_of_mem hA,
      ind_eq_ind_iff.2 (point_mem_basic_restrict.1 h A hA)]
  · rw [restrict_toFun_of_notMem hA, restrict_toFun_of_notMem hA]

/-! ### The topology -/

/-- The prescribed basic neighbourhoods, indexed by finite sets of coordinates. -/
def nb : BingCPR P → Finset (Set P) → Set (BingCPR P)
  | point p, D => basic (restrict p D)
  | fin τ, _ => {fin τ}

/-- Each prescribed neighbourhood contains its centre. -/
theorem mem_nb_self (x : BingCPR P) (D : Finset (Set P)) : x ∈ nb x D := by
  cases x with
  | point p => exact point_mem_basic_restrict_self p D
  | fin τ => exact mem_singleton _

/-- Enlarging the set of coordinates shrinks a prescribed neighbourhood. -/
theorem nb_anti (x : BingCPR P) {D D' : Finset (Set P)} (h : D ⊆ D') : nb x D' ⊆ nb x D := by
  cases x with
  | point p => exact basic_anti (restrict_mono p h)
  | fin τ => exact subset_rfl

/-- A prescribed neighbourhood centred at one of its points lies inside it. -/
theorem nb_trans {x y : BingCPR P} {D : Finset (Set P)} (hy : y ∈ nb x D) :
    nb y D ⊆ nb x D := by
  cases x with
  | point p =>
    cases y with
    | point q =>
      change basic (restrict q D) ⊆ basic (restrict p D)
      rw [restrict_eq_of_mem hy]
    | fin τ => exact singleton_subset_iff.2 hy
  | fin τ =>
    obtain rfl : y = fin τ := hy
    exact subset_rfl

/-- The prescribed neighbourhood filter. -/
def neighbourhoods (x : BingCPR P) : Filter (BingCPR P) := ⨅ D : Finset (Set P), 𝓟 (nb x D)

/-- The prescribed neighbourhoods form a directed family. -/
theorem basis_filter (x : BingCPR P) :
    (neighbourhoods x).HasBasis (fun _ ↦ True) (nb x) := by
  classical
  apply hasBasis_iInf_principal
  intro D D'
  exact ⟨D ∪ D', nb_anti x Finset.subset_union_left, nb_anti x Finset.subset_union_right⟩

/-- The topology of the modified Bing space. -/
instance : TopologicalSpace (BingCPR P) := .mkOfNhds neighbourhoods

/-- The prescribed neighbourhoods form a neighbourhood base at every point. -/
theorem nhds_basis (x : BingCPR P) : (𝓝 x).HasBasis (fun _ ↦ True) (nb x) := by
  have he : 𝓝 x = neighbourhoods x := nhds_mkOfNhds_of_hasBasis basis_filter
    (fun x D _ ↦ mem_nb_self x D) (fun x D _ ↦ (basis_filter x).eventually_iff.2
      ⟨D, trivial, fun y hy ↦ (basis_filter y).mem_iff.2 ⟨D, trivial, nb_trans hy⟩⟩) x
  exact he ▸ basis_filter x

/-- The restrictions of `f_p` to finite sets give a neighbourhood base at `point p`. -/
theorem nhds_point_basis_restrict (p : P) :
    (𝓝 (point p)).HasBasis (fun _ ↦ True) (fun D ↦ basic (restrict p D)) :=
  nhds_basis (point p)

/-- The basic sets containing `point p` form a neighbourhood base at `point p`. -/
theorem nhds_point_basis (p : P) :
    (𝓝 (point p)).HasBasis (fun σ : Sig P ↦ point p ∈ basic σ) basic :=
  (nhds_point_basis_restrict p).to_hasBasis
    (fun D _ ↦ ⟨restrict p D, point_mem_basic_restrict_self p D, subset_rfl⟩)
    (fun σ h ↦ ⟨σ.domFinset, trivial, basic_restrict_dom_subset h⟩)

/-- Every finite partial function is an isolated point. -/
theorem isOpen_singleton_fin (τ : Sig P) : IsOpen ({fin τ} : Set (BingCPR P)) :=
  isOpen_iff_mem_nhds.2 fun _ hy ↦ (nhds_basis _).mem_iff.2 ⟨∅, trivial, by
    obtain rfl := hy
    exact subset_rfl⟩

/-- A set is open as soon as it is a neighbourhood of each of its labels. -/
theorem isOpen_of_point {s : Set (BingCPR P)}
    (hs : ∀ p, point p ∈ s → ∃ σ, point p ∈ basic σ ∧ basic σ ⊆ s) : IsOpen s := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  cases x with
  | point p =>
    obtain ⟨σ, hp, hσ⟩ := hs p hx
    refine ⟨interior (basic σ), interior_subset.trans hσ, isOpen_interior, ?_⟩
    exact mem_interior_iff_mem_nhds.2 ((nhds_point_basis p).mem_of_mem hp)
  | fin τ => exact ⟨{fin τ}, singleton_subset_iff.2 hx, isOpen_singleton_fin τ, rfl⟩

/-- A set is closed as soon as each label outside it has a basic neighbourhood missing it. -/
theorem isClosed_of_point {s : Set (BingCPR P)}
    (hs : ∀ p, point p ∉ s → ∃ σ, point p ∈ basic σ ∧ Disjoint (basic σ) s) : IsClosed s :=
  isOpen_compl_iff.1 <| isOpen_of_point fun p hp ↦
    (hs p hp).imp fun _ h ↦ ⟨h.1, subset_compl_iff_disjoint_right.2 h.2⟩

/-- Every basic set is open. -/
theorem isOpen_basic (σ : Sig P) : IsOpen (basic σ) :=
  isOpen_of_point fun _ h ↦ ⟨σ, h, subset_rfl⟩

/-- Any set of finite partial functions is open. -/
theorem isOpen_of_disjoint_range_point {s : Set (BingCPR P)} (hs : Disjoint s (range point)) :
    IsOpen s :=
  isOpen_of_point fun p hp ↦ absurd (mem_range_self p) (disjoint_left.1 hs hp)

/-! ### Compatibility -/

/-- Two basic sets meet exactly when their partial functions are compatible. -/
theorem basic_inter_nonempty_iff {σ γ : Sig P} :
    (basic σ ∩ basic γ).Nonempty ↔ σ.Compatible γ := by
  constructor
  · rintro ⟨x, hσ, hγ⟩ A b c hb hc
    exact Option.some_injective _ ((hσ A b hb).symm.trans (hγ A c hc))
  · intro h
    exact ⟨fin (σ.union γ), Sig.le_union_left σ γ, Sig.le_union_right h⟩

/-- For compatible partial functions, the union lies in both basic sets. -/
theorem fin_union_mem_inter {σ γ : Sig P} (h : σ.Compatible γ) :
    fin (σ.union γ) ∈ basic σ ∩ basic γ :=
  ⟨Sig.le_union_left σ γ, Sig.le_union_right h⟩

/-- For compatible partial functions, the intersection of the basic sets is the basic set of the
union. -/
theorem basic_inter {σ γ : Sig P} (h : σ.Compatible γ) :
    basic σ ∩ basic γ = basic (σ.union γ) := by
  refine Subset.antisymm (fun x hx A b hb ↦ ?_)
    (subset_inter (basic_anti (Sig.le_union_left σ γ)) (basic_anti (Sig.le_union_right h)))
  simp only [Sig.union] at hb
  cases hs : σ.toFun A with
  | none => rw [hs, Option.none_or] at hb; exact hx.2 A b hb
  | some b' =>
    rw [hs, Option.some_or] at hb
    exact hx.1 A b (hs.trans hb)

/-! ### The labels form a closed discrete set -/

/-- The basic set of `{ {p} ↦ true }` contains no label other than `p`. -/
theorem point_mem_basic_restrict_singleton {p q : P} :
    point q ∈ basic (restrict p { {p} }) ↔ q = p := by
  rw [point_mem_basic_restrict]
  simp

/-- Every set of labels is closed. -/
theorem isClosed_of_subset_range_point {s : Set (BingCPR P)} (hs : s ⊆ range point) :
    IsClosed s := by
  refine isClosed_of_point fun p hp ↦ ⟨restrict p { {p} }, point_mem_basic_restrict_self _ _, ?_⟩
  refine disjoint_left.2 fun x hx hxs ↦ ?_
  obtain ⟨q, rfl⟩ := hs hxs
  rw [point_mem_basic_restrict_singleton.1 hx] at hxs
  exact hp hxs

/-- The set of labels is closed. -/
theorem isClosed_range_point : IsClosed (range (point : P → BingCPR P)) :=
  isClosed_of_subset_range_point subset_rfl

/-- The labels form a discrete subspace: a basic set meets them in one point. -/
theorem basic_restrict_singleton_inter_range_point (p : P) :
    basic (restrict p { {p} }) ∩ range point = {point p} := by
  ext x
  constructor
  · rintro ⟨hx, q, rfl⟩
    rw [point_mem_basic_restrict_singleton.1 hx, mem_singleton_iff]
  · rintro rfl
    exact ⟨point_mem_basic_restrict_self _ _, mem_range_self p⟩

/-- `point` is injective. -/
theorem point_injective : Function.Injective (point : P → BingCPR P) :=
  fun _ _ h ↦ BingCPR.point.inj h

/-! ### Complete normality -/

/-- The points taking the value `true` at the coordinate `S`. -/
def yes (S : Set P) : Set (BingCPR P) := {x | x.val S = some true}

/-- A label takes the value `true` at `S` exactly when it lies in `S`. -/
theorem point_mem_yes {p : P} {S : Set P} : point p ∈ yes S ↔ p ∈ S := by
  simp [yes, val]

/-- The set of points taking the value `true` at a coordinate is clopen. -/
theorem isClopen_yes (S : Set P) : IsClopen (yes S : Set (BingCPR P)) := by
  constructor
  · apply isOpen_compl_iff.1
    refine isOpen_of_point fun p hp ↦ ⟨restrict p {S}, point_mem_basic_restrict_self _ _, ?_⟩
    intro x hx hxy
    have h1 := val_of_mem_basic_restrict hx (Finset.mem_singleton_self S)
    have hpS : p ∉ S := fun h ↦ hp (point_mem_yes.2 h)
    rw [hxy] at h1
    simp [hpS] at h1
  · refine isOpen_of_point fun p hp ↦ ⟨restrict p {S}, point_mem_basic_restrict_self _ _, ?_⟩
    intro x hx
    have h1 := val_of_mem_basic_restrict hx (Finset.mem_singleton_self S)
    change x.val S = some true
    rw [h1]
    simpa using point_mem_yes.1 hp

/-- The modified Bing space is completely normal. -/
instance : CompletelyNormalSpace (BingCPR P) := by
  refine ⟨fun {s t} hst hts ↦ SeparatedNhds.disjoint_nhdsSet ?_⟩
  let H : Set (BingCPR P) := yes (point ⁻¹' s)
  have hH : IsClopen H := isClopen_yes _
  have hd : Disjoint s t := hst.mono_left subset_closure
  refine ⟨(H \ closure t) ∪ (s \ range point), (Hᶜ \ closure s) ∪ (t \ range point),
    (hH.isOpen.sdiff isClosed_closure).union
      (isOpen_of_disjoint_range_point disjoint_sdiff_left),
    (hH.isClosed.isOpen_compl.sdiff isClosed_closure).union
      (isOpen_of_disjoint_range_point disjoint_sdiff_left), ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨point_mem_yes.2 hx, disjoint_left.1 hts hx⟩
    · exact Or.inr ⟨hx, h⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨fun hh ↦ disjoint_left.1 hd (point_mem_yes.1 hh) hx,
        disjoint_left.1 hst.symm hx⟩
    · exact Or.inr ⟨hx, h⟩
  · apply disjoint_left.2
    intro x h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact h₂.1 h₁.1
    · exact h₁.2 (subset_closure h₂.1)
    · exact h₂.2 (subset_closure h₁.1)
    · exact disjoint_left.1 hd h₁.1 h₂.1

/-! ### Infinite label sets: `T₁` and perfect normality -/

section Infinite

variable [Infinite P]

/-- For infinite `P`, the set of coordinates is infinite. -/
instance : Infinite (Set P) :=
  Infinite.of_injective (fun p : P ↦ ({p} : Set P)) singleton_injective

/-- For infinite `P` the modified Bing space is `T₁`. -/
instance : T1Space (BingCPR P) := by
  refine ⟨fun x ↦ isClosed_of_point fun p hp ↦ ?_⟩
  cases x with
  | point q =>
    refine ⟨restrict p { {p} }, point_mem_basic_restrict_self _ _, disjoint_singleton_right.2 ?_⟩
    intro h
    rw [point_mem_basic_restrict_singleton.1 h] at hp
    exact hp rfl
  | fin τ =>
    classical
    obtain ⟨A, hA⟩ := τ.finite_dom.infinite_compl.nonempty
    refine ⟨restrict p (insert A τ.domFinset), point_mem_basic_restrict_self _ _,
      disjoint_singleton_right.2 fun h ↦ ?_⟩
    exact hA (fin_mem_basic_restrict h (Finset.mem_insert_self _ _))

/-- The finite partial functions whose domain has at most `n` elements. -/
def level (n : ℕ) : Set (BingCPR P) := {x | ∃ τ : Sig P, x = fin τ ∧ τ.dom.ncard ≤ n}

/-- Every set of finite partial functions with domains of bounded size is closed. -/
theorem isClosed_of_subset_level {n : ℕ} {s : Set (BingCPR P)} (hs : s ⊆ level n) :
    IsClosed s := by
  refine isClosed_of_point fun p _ ↦ ?_
  obtain ⟨D, hD⟩ := Infinite.exists_subset_card_eq (Set P) (n + 1)
  refine ⟨restrict p D, point_mem_basic_restrict_self _ _, disjoint_left.2 fun x hx hxs ↦ ?_⟩
  obtain ⟨τ, rfl, hτ⟩ := hs hxs
  have hsub : (D : Set (Set P)) ⊆ τ.dom := fun A hA ↦ fin_mem_basic_restrict hx hA
  have := Set.ncard_le_ncard hsub τ.finite_dom
  rw [Set.ncard_coe_finset, hD] at this
  omega

/-- For infinite `P`, every subset of the modified Bing space is a countable intersection of open
sets. -/
theorem isGδ_set (s : Set (BingCPR P)) : IsGδ s := by
  let F (n : ℕ) := (sᶜ ∩ range point) ∪ (sᶜ ∩ level n)
  have hc (n : ℕ) : IsClosed (F n) :=
    (isClosed_of_subset_range_point inter_subset_right).union
      (isClosed_of_subset_level inter_subset_right)
  have he : s = ⋂ n, (F n)ᶜ := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.2 fun _ h ↦ h.elim (fun h ↦ h.1 hx) (fun h ↦ h.1 hx)
    · intro hx
      by_contra hxs
      cases x with
      | point p => exact mem_iInter.1 hx 0 (Or.inl ⟨hxs, mem_range_self p⟩)
      | fin τ => exact mem_iInter.1 hx τ.dom.ncard (Or.inr ⟨hxs, τ, rfl, le_rfl⟩)
  rw [he]
  exact IsGδ.iInter_of_isOpen fun n ↦ (hc n).isOpen_compl

/-- For infinite `P` the modified Bing space is perfectly normal. -/
instance : PerfectlyNormalSpace (BingCPR P) where
  closed_gdelta := fun {_} _ ↦ isGδ_set _

/-- For infinite `P`, the modified Bing space is a test space for Morita's conjecture M(b): its
product with every metrizable space is normal. -/
theorem normalSpace_prod_metrizable (M : Type*) [TopologicalSpace M] [MetrizableSpace M] :
    NormalSpace (BingCPR P × M) :=
  normalSpace_prod_of_perfectlyNormal_of_metrizable (BingCPR P) M

end Infinite

end BingCPR

end TopologyByExample.Morita
