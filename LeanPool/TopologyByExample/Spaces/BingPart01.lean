/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Separation.GDelta
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Bing's Examples G and H and derived spaces (part 1)

Consolidated module combining the following components:
- `BingExampleG`: Bing's Example G and Michael's closed subspace
- `BingCylinders`: An infinite compatible family of binary cylinders
- `BingCoverObstructions`: Covering obstructions in Bing's space and Michael's subspace
- `BingHBasic`: Bing's Example H
- `BingHSeparation`: Separation and perfectness of Bing's Example H
- `BingHCovers`: Covering obstructions in Bing's Example H
- `BingHProfile`: Local bases, cardinality and countable coverings of Example H
- `BingHObstructions`: Discrete sets and two open colours in Example H
- `BingExampleH`: Reader-facing assertions for Bing's Example H

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Bing's Example G and Michael's closed subspace -/

noncomputable section
open Set Filter TopologicalSpace Topology
open scoped Topology Cardinal
namespace TopologyByExample.BingExampleG

/-- A coordinate in Bing's binary cube. -/
abbrev Coord := Set ℝ

/-- The full binary cube, represented by the set of coordinates taking value one. -/
@[ext] structure Space where
  /-- The coordinates at which this point takes value one. -/
  support : Set Coord

/-- The principal evaluation at a real number. -/
def point (r : ℝ) : Space := ⟨{q | r ∈ q}⟩

/-- Distinct real labels give distinct principal evaluations. -/
theorem point_injective : Function.Injective point := by
  intro r s h
  have he := congrArg (fun x : Space ↦ ({r} : Coord) ∈ x.support) h
  exact (show s = r by simpa [point] using he).symm

/-- Every principal evaluation has uncountably many nonzero coordinates. -/
theorem not_countable_support_point (r : ℝ) : ¬ (point r).support.Countable := by
  intro h
  have hf : Function.Injective (fun a : ℝ ↦ ({r, a} : Coord)) := by
    intro a b he
    rcases pair_eq_pair_iff.1 he with he | he <;> grind
  have hh := h.preimage hf
  have he : (fun a : ℝ ↦ ({r, a} : Coord)) ⁻¹' (point r).support = univ := by
    ext x
    simp [point]
  exact not_countable_univ (he ▸ hh)

/-- A finite-coordinate cylinder, with coordinates equal to those of its centre. -/
def cyl (x : Space) (f : Finset Coord) : Set Space :=
  {y | ∀ q ∈ f, q ∈ y.support ↔ q ∈ x.support}

/-- A vector belongs to each cylinder centred at it. -/
theorem mem_cyl_self (x : Space) (f : Finset Coord) : x ∈ cyl x f := fun _ _ ↦ Iff.rfl

/-- Specifying more coordinates makes the cylinder smaller. -/
theorem cyl_anti {x : Space} {f g : Finset Coord} (h : f ⊆ g) : cyl x g ⊆ cyl x f :=
  fun _ hy q hq ↦ hy q (h hq)

/-- Agreement on the same finite coordinates is transitive. -/
theorem cyl_trans {x y z : Space} {f : Finset Coord} (hy : y ∈ cyl x f) (hz : z ∈ cyl y f) :
    z ∈ cyl x f := fun q hq ↦ (hz q hq).trans (hy q hq)

/-- The basic neighbourhoods are cylinders at principal points, and singletons elsewhere. -/
def basic (x : Space) (f : Finset Coord) : Set Space := by
  classical exact if x ∈ range point then cyl x f else {x}

/-- Principal points retain their finite-coordinate cylinders. -/
theorem basic_point (r : ℝ) (f : Finset Coord) : basic (point r) f = cyl (point r) f := by
  simp [basic]

/-- Every nonprincipal point has a singleton basic neighbourhood. -/
theorem basic_other {x : Space} (h : x ∉ range point) (f : Finset Coord) :
    basic x f = {x} := by simp [basic, h]

/-- Each basic neighbourhood contains its centre. -/
theorem mem_basic_self (x : Space) (f : Finset Coord) : x ∈ basic x f := by
  classical
  by_cases h : x ∈ range point <;> simp [basic, h, mem_cyl_self]

/-- Every basic neighbourhood lies in its corresponding cylinder. -/
theorem basic_subset_cyl (x : Space) (f : Finset Coord) : basic x f ⊆ cyl x f := by
  classical
  by_cases h : x ∈ range point <;> simp [basic, h, mem_cyl_self]

private theorem basic_anti (x : Space) {f g : Finset Coord} (h : f ⊆ g) :
    basic x g ⊆ basic x f := by
  classical
  by_cases hx : x ∈ range point <;> simp [basic, hx, cyl_anti h]

private theorem basic_trans {x y z : Space} {f : Finset Coord} (hy : y ∈ basic x f)
    (hz : z ∈ basic y f) : z ∈ basic x f := by
  classical
  by_cases hx : x ∈ range point
  · simp only [basic, hx, ↓reduceIte] at hy ⊢
    exact cyl_trans hy (basic_subset_cyl y f hz)
  · have he : y = x := by simpa [basic_other hx] using hy
    exact he ▸ hz

/-- The filter generated by the basic neighbourhoods of a point. -/
def neighbourhoods (x : Space) : Filter Space := ⨅ f : Finset Coord, 𝓟 (basic x f)

private theorem basis_filter (x : Space) :
    (neighbourhoods x).HasBasis (fun _ ↦ True) (basic x) := by
  classical
  apply hasBasis_iInf_principal
  exact fun f g ↦ ⟨f ∪ g, basic_anti x Finset.subset_union_left,
    basic_anti x Finset.subset_union_right⟩

instance : TopologicalSpace Space := .mkOfNhds neighbourhoods

/-- The specified basic sets form the neighbourhood basis. -/
theorem nhds_basis (x : Space) : (𝓝 x).HasBasis (fun _ ↦ True) (basic x) := by
  have he : 𝓝 x = neighbourhoods x := nhds_mkOfNhds_of_hasBasis basis_filter
    (fun a f _ ↦ mem_basic_self a f) (fun a f _ ↦ (basis_filter a).eventually_iff.2
      ⟨f, trivial, fun b hb ↦ (basis_filter b).mem_iff.2 ⟨f, trivial, fun _ ↦ basic_trans hb⟩⟩) x
  exact he ▸ basis_filter x

/-- Principal points have the finite-coordinate neighbourhood basis. -/
theorem nhds_point (r : ℝ) : (𝓝 (point r)).HasBasis (fun _ ↦ True) (cyl (point r)) := by
  rw [← show basic (point r) = cyl (point r) from funext (basic_point r)]
  exact nhds_basis _

/-- Nonprincipal points are isolated. -/
theorem isOpen_singleton_of_not_principal {x : Space} (hx : x ∉ range point) :
    IsOpen ({x} : Set Space) := by
  apply isOpen_iff_mem_nhds.2
  intro y hy
  obtain rfl : y = x := hy
  exact (nhds_basis _).mem_iff.2 ⟨∅, trivial, (basic_other (x := _) hx ∅).le⟩

/-- Every set of nonprincipal points is open. -/
theorem isOpen_of_disjoint_principals {s : Set Space} (hs : Disjoint s (range point)) :
    IsOpen s := by
  apply isOpen_iff_forall_mem_open.2
  exact fun x hx ↦ ⟨{x}, singleton_subset_iff.2 hx,
    isOpen_singleton_of_not_principal (Set.disjoint_left.1 hs hx), rfl⟩

/-- The principal evaluations form a closed set. -/
theorem isClosed_principals : IsClosed (range point) :=
  isOpen_compl_iff.1 (isOpen_of_disjoint_principals disjoint_compl_left)

/-- Every finite-coordinate cylinder is clopen. -/
theorem isClopen_cyl (x : Space) (f : Finset Coord) : IsClopen (cyl x f) := by
  constructor
  · apply isOpen_compl_iff.1
    apply isOpen_iff_mem_nhds.2
    intro y hy
    refine (nhds_basis y).mem_iff.2 ⟨f, trivial, fun z hz hzc ↦ hy ?_⟩
    exact fun q hq ↦ ((basic_subset_cyl y f hz q hq).symm).trans (hzc q hq)
  · apply isOpen_iff_mem_nhds.2
    exact fun y hy ↦ (nhds_basis y).mem_iff.2
      ⟨f, trivial, fun _ hz ↦ cyl_trans hy (basic_subset_cyl y f hz)⟩

/-- The clopen set of vectors whose value at the specified coordinate is one. -/
def yes (q : Coord) : Set Space := {x | q ∈ x.support}

/-- The positive cylinder at one coordinate is clopen. -/
theorem isClopen_yes (q : Coord) : IsClopen (yes q) := by
  have he : cyl ⟨{q}⟩ {q} = yes q := by ext x; simp [cyl, yes]
  exact he ▸ isClopen_cyl _ _

instance : T1Space Space := ⟨fun x ↦ by
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro y hy
  have hne : y.support ≠ x.support := fun h ↦ hy (Space.ext h)
  obtain ⟨q, hq⟩ := Set.ext_iff.not.1 hne |> Classical.not_forall.mp
  refine (nhds_basis y).mem_iff.2 ⟨{q}, trivial, fun z hz he ↦ hq ?_⟩
  obtain rfl : z = x := he
  exact (basic_subset_cyl y {q} hz q (by simp)).symm⟩

instance : ZeroDimensionalSpace Space := by
  apply zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.2
  apply isTopologicalBasis_of_isOpen_of_nhds (s := {s : Set Space | IsClopen s})
    (fun _ h ↦ h.2)
  intro x U hx hU
  obtain ⟨f, -, hf⟩ := (nhds_basis x).mem_iff.1 (hU.mem_nhds hx)
  refine ⟨basic x f, ?_, mem_basic_self x f, hf⟩
  by_cases h : x ∈ range point
  · obtain ⟨r, rfl⟩ := h
    rw [basic_point]
    exact isClopen_cyl _ _
  · rw [basic_other h]
    exact ⟨isClosed_singleton, isOpen_singleton_of_not_principal h⟩

/-- The principal evaluations form a discrete subspace. -/
theorem isDiscrete_principals : IsDiscrete (range point) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  rintro _ ⟨r, rfl⟩
  refine ⟨yes {r}, (isClopen_yes _).isOpen, ?_⟩
  ext x
  constructor
  · rintro ⟨h, s, rfl⟩
    exact congrArg point (show s = r from h)
  · rintro rfl
    exact ⟨rfl, mem_range_self _⟩

/-- Michael's closed subspace of Bing's Example G. -/
abbrev Michael := {x : Space // x ∈ range point ∨ x.support.Finite}

/-- Michael’s finite-support extension of the principal set is closed. -/
theorem isClosed_michael : IsClosed {x : Space | x ∈ range point ∨ x.support.Finite} := by
  apply isOpen_compl_iff.1 (isOpen_of_disjoint_principals ?_)
  exact Set.disjoint_left.2 fun _ h hp ↦ h (Or.inl hp)

end TopologyByExample.BingExampleG
end

/-! ## An infinite compatible family of binary cylinders -/

noncomputable section
open Set
namespace TopologyByExample.BingExampleG

private theorem disjoint_sequence {ι α : Type*} {s : Set ι} (hs : s.Infinite) (f : ι → Finset α)
    (h : ∀ q, ({i ∈ s | q ∈ f i}).Finite) :
    ∃ g : ℕ → ι, (∀ n, g n ∈ s) ∧ Function.Injective g ∧
      ∀ m n, m ≠ n → Disjoint (f (g m)) (f (g n)) := by
  classical
  let R := fun i j ↦ i ≠ j ∧ Disjoint (f i) (f j)
  have hR (t : Finset ι) (_ : ∀ i ∈ t, i ∈ s) : ∃ j ∈ s, ∀ i ∈ t, R i j := by
    let B := ⋃ i ∈ (t : Set ι), ⋃ q ∈ (f i : Set α), {j ∈ s | q ∈ f j}
    have hB : B.Finite := t.finite_toSet.biUnion fun i _ ↦ (f i).finite_toSet.biUnion fun q _ ↦ h q
    obtain ⟨j, hj, hj'⟩ := hs.exists_notMem_finite (t.finite_toSet.union hB)
    refine ⟨j, hj, fun i hi ↦ ⟨fun he ↦ hj' (Or.inl (he ▸ hi)), ?_⟩⟩
    exact Finset.disjoint_left.2 fun q hqi hqj ↦ hj'
      (Or.inr (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨q, hqi, hj, hqj⟩⟩))
  obtain ⟨g, hg, hrel⟩ := exists_seq_of_forall_finset_exists (· ∈ s) R hR
  have hp {m n : ℕ} (hmn : m ≠ n) : R (g m) (g n) := by
    rcases hmn.lt_or_gt with hlt | hgt
    · exact hrel m n hlt
    · exact ⟨(hrel n m hgt).1.symm, (hrel n m hgt).2.symm⟩
  exact ⟨g, hg, fun _ _ he ↦ by_contra fun hn ↦ (hp hn).1 he, fun _ _ hn ↦ (hp hn).2⟩

/-- Infinitely many binary specifications of bounded finite size admit a common extension. -/
theorem compatible_of_bounded {ι α : Type*} (a : ι → Set α) (n : ℕ) {s : Set ι}
    (hs : s.Infinite) (f : ι → Finset α) (hf : ∀ i ∈ s, (f i).card ≤ n) :
    ∃ x : Set α, {i ∈ s | ∀ q ∈ f i, q ∈ x ↔ q ∈ a i}.Infinite := by
  classical
  induction n generalizing s f with
  | zero =>
    refine ⟨∅, hs.mono fun i hi ↦ ⟨hi, ?_⟩⟩
    have he := Finset.card_eq_zero.1 (Nat.le_zero.mp (hf i hi))
    simp [he]
  | succ n ih =>
    by_cases h : ∃ q, ({i ∈ s | q ∈ f i}).Infinite
    · obtain ⟨q, hq⟩ := h
      let W := {i ∈ s | q ∈ f i}
      let P := {i | q ∈ a i}
      have H : (W ∩ P).Infinite ∨ (W \ P).Infinite := infinite_union.1
        (show ((W ∩ P) ∪ (W \ P)).Infinite by simpa [inter_union_sdiff] using hq)
      suffices step : ∀ T : Set ι, T.Infinite → T ⊆ W →
          (∀ i ∈ T, q ∈ a i) ∨ (∀ i ∈ T, q ∉ a i) →
          ∃ x : Set α, {i ∈ s | ∀ p ∈ f i, p ∈ x ↔ p ∈ a i}.Infinite by
        rcases H with H | H
        · exact step _ H inter_subset_left (Or.inl fun _ hi ↦ hi.2)
        · exact step _ H sdiff_subset (Or.inr fun _ hi ↦ hi.2)
      intro T hT hTW hc
      obtain ⟨y, hy⟩ := ih hT (fun i ↦ (f i).erase q) fun i hi ↦ by
        have he := Finset.card_erase_add_one (hTW hi).2
        have hn := hf i (hTW hi).1
        omega
      rcases hc with hc | hc
      · refine ⟨insert q y, Set.Infinite.mono
          (s := {i ∈ T | ∀ p ∈ (f i).erase q, p ∈ y ↔ p ∈ a i}) ?_ hy⟩
        intro i hi
        refine ⟨(hTW hi.1).1, fun p hp ↦ ?_⟩
        by_cases he : p = q
        · subst p
          simp [hc i hi.1]
        · simpa [he] using hi.2 p (Finset.mem_erase.2 ⟨he, hp⟩)
      · refine ⟨y \ {q}, Set.Infinite.mono
          (s := {i ∈ T | ∀ p ∈ (f i).erase q, p ∈ y ↔ p ∈ a i}) ?_ hy⟩
        intro i hi
        refine ⟨(hTW hi.1).1, fun p hp ↦ ?_⟩
        by_cases he : p = q
        · subst p
          simp [hc i hi.1]
        · simpa [he] using hi.2 p (Finset.mem_erase.2 ⟨he, hp⟩)
    · push Not at h
      obtain ⟨g, hg, hgi, hgd⟩ := disjoint_sequence hs f h
      let x := {q | ∃ k : ℕ, q ∈ f (g k) ∧ q ∈ a (g k)}
      refine ⟨x, (infinite_range_of_injective hgi).mono ?_⟩
      rintro _ ⟨k, rfl⟩
      refine ⟨hg k, fun q hq ↦ ⟨?_, fun h ↦ ⟨k, hq, h⟩⟩⟩
      rintro ⟨l, hl, ha⟩
      by_cases he : k = l
      · exact he ▸ ha
      · exact (Finset.disjoint_left.1 (hgd k l he) hq hl).elim

/-- Some vector belongs to infinitely many of the chosen cylinders at principal points. -/
theorem infinite_cylinders (f : ℝ → Finset Coord) :
    ∃ x : Space, {r | x ∈ cyl (point r) (f r)}.Infinite := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ({r | (f r).card = n}).Infinite := by
    by_contra! h
    have hc := countable_iUnion fun n ↦ (h n).countable
    apply not_countable_univ (α := ℝ)
    exact hc.mono fun r _ ↦ mem_iUnion.2 ⟨(f r).card, rfl⟩
  obtain ⟨x, hx⟩ := compatible_of_bounded (fun r ↦ (point r).support) n hn f
    (fun _ h ↦ le_of_eq h)
  refine ⟨⟨x⟩, Set.Infinite.mono (s := {r | (f r).card = n ∧
    ∀ q ∈ f r, q ∈ x ↔ q ∈ (point r).support}) ?_ hx⟩
  exact fun _ h ↦ h.2

end TopologyByExample.BingExampleG
end

/-! ## Covering obstructions in Bing's space and Michael's subspace -/

noncomputable section
open Set Filter TopologicalSpace Topology
open scoped Topology
namespace TopologyByExample.BingExampleG

/-- The principal point in Michael's closed subspace. -/
def mPoint (r : ℝ) : Michael := ⟨point r, Or.inl (mem_range_self _)⟩

/-- The principal labelling remains injective in Michael’s subspace. -/
theorem mPoint_injective : Function.Injective mPoint := fun _ _ h ↦
  point_injective (congrArg Subtype.val h)

/-- Principal neighbourhoods in Michael’s subspace are restricted cylinders. -/
theorem nhds_mPoint (r : ℝ) : (𝓝 (mPoint r)).HasBasis (fun _ ↦ True)
    (fun f ↦ Subtype.val ⁻¹' cyl (point r) f) := by
  rw [mPoint, nhds_subtype_eq_comap]
  exact (nhds_point r).comap _

private def separatingCover {X : Type*} [TopologicalSpace X] (e : ℝ → X) : Set (Set X) :=
  {u | IsOpen u ∧ (e ⁻¹' u).Subsingleton}

private theorem covers {X : Type*} [TopologicalSpace X] (e : ℝ → X) (g : X → Space)
    (hg : Continuous g) (he : ∀ r, g (e r) = point r) : ⋃₀ separatingCover e = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : g x ∈ range point
  · obtain ⟨r, hr⟩ := hx
    refine mem_sUnion.2 ⟨g ⁻¹' yes {r}, ⟨(isClopen_yes _).isOpen.preimage hg, ?_⟩, ?_⟩
    · intro a ha b hb
      have h (t : ℝ) (ht : t ∈ e ⁻¹' (g ⁻¹' yes {r})) : t = r := by
        change g (e t) ∈ yes {r} at ht
        rwa [he] at ht
      exact (h a ha).trans (h b hb).symm
    · change g x ∈ yes {r}
      rw [← hr]
      rfl
  · refine mem_sUnion.2 ⟨g ⁻¹' (range point)ᶜ,
      ⟨isClosed_principals.isOpen_compl.preimage hg, ?_⟩, hx⟩
    intro a ha _ _
    exact (ha ⟨a, (he a).symm⟩).elim

private theorem choose_refinement {X : Type*} [TopologicalSpace X] {e : ℝ → X}
    {V : Set (Set X)} (hcover : ⋃₀ V = univ)
    (href : ∀ v ∈ V, ∃ u ∈ separatingCover e, v ⊆ u) :
    ∃ k : ℝ → V, Function.Injective k ∧ ∀ r, e r ∈ (k r).val := by
  classical
  have h (r : ℝ) : ∃ v : V, e r ∈ v.val := by
    obtain ⟨v, hv, hrv⟩ := mem_sUnion.1 (hcover ▸ mem_univ (e r))
    exact ⟨⟨v, hv⟩, hrv⟩
  choose k hk using h
  refine ⟨k, fun r s he ↦ ?_, hk⟩
  obtain ⟨u, hu, hsub⟩ := href _ (k r).property
  exact hu.2 (hsub (hk r)) (hsub (he.symm ▸ hk s))

/-- Bing's full space is not metacompact. -/
theorem not_metacompactSpace : ¬ MetacompactSpace Space := by
  intro h
  obtain ⟨V, ho, hc, hf, hr⟩ := h.pointFinite_refinement (separatingCover point)
    (fun _ h ↦ h.1) (covers point id continuous_id fun _ ↦ rfl)
  obtain ⟨k, hk, hkm⟩ := choose_refinement hc hr
  have hb (r : ℝ) := (nhds_point r).mem_iff.1 ((ho _ (k r).property).mem_nhds (hkm r))
  choose f _ hfsub using hb
  obtain ⟨x, hx⟩ := infinite_cylinders f
  exact hx (((hf x).preimage hk.injOn).subset fun r hr ↦ hfsub r hr)

/-- Truncating a vector to a finite set of coordinates gives a member of Michael's subspace. -/
def truncate (x : Space) (f : Finset Coord) : Michael :=
  ⟨⟨x.support ∩ ↑f⟩, Or.inr (f.finite_toSet.subset inter_subset_right)⟩

/-- Truncation preserves all coordinates in the specified finite set. -/
theorem truncate_mem_cyl (x : Space) {f g : Finset Coord} (hf : f ⊆ g) :
    (truncate x g).val ∈ cyl x f := fun _ hq ↦ ⟨And.left, fun h ↦ ⟨h, hf hq⟩⟩

/-- Michael's subspace is not paracompact. -/
theorem michael_not_paracompactSpace : ¬ ParacompactSpace Michael := by
  classical
  intro h
  obtain ⟨V, ho, hc, hf, hr⟩ := paracompactSpace_iff_sets.1 h (separatingCover mPoint)
    (fun _ h ↦ h.1) (covers mPoint Subtype.val continuous_subtype_val fun _ ↦ rfl)
  obtain ⟨k, hk, hkm⟩ := choose_refinement hc hr
  have hl (r : ℝ) := hf.exists_mem_basis (nhds_mPoint r)
  choose l _ hlfin using hl
  have hb (r : ℝ) := (nhds_mPoint r).mem_iff.1 ((ho _ (k r).property).mem_nhds (hkm r))
  choose b _ hbsub using hb
  let f := fun r ↦ l r ∪ b r
  obtain ⟨x, hx⟩ := infinite_cylinders f
  obtain ⟨r, hrx⟩ := hx.nonempty
  apply hx
  refine ((hlfin r).preimage hk.injOn).subset ?_
  intro s hsx
  let y := truncate x (f r ∪ f s)
  have hr' : y.val ∈ cyl (point r) (f r) :=
    cyl_trans hrx (truncate_mem_cyl x Finset.subset_union_left)
  have hs' : y.val ∈ cyl (point s) (f s) :=
    cyl_trans hsx (truncate_mem_cyl x Finset.subset_union_right)
  exact ⟨y, hbsub s (cyl_anti Finset.subset_union_right hs'),
    cyl_anti Finset.subset_union_left hr'⟩

/-- Michael's space has an open cover with no point-star refinement. -/
theorem michael_not_fullyT4Space : ¬ FullyT4Space Michael := by
  classical
  intro h
  obtain ⟨V, ho, hc, hs⟩ := h.pointStar_refinement (separatingCover mPoint)
    (fun _ h ↦ h.1) (covers mPoint Subtype.val continuous_subtype_val fun _ ↦ rfl)
  have hchoose (r : ℝ) : ∃ v ∈ V, mPoint r ∈ v :=
    mem_sUnion.1 (hc ▸ mem_univ _)
  choose v hv hrv using hchoose
  have hb (r : ℝ) := (nhds_mPoint r).mem_iff.1 ((ho _ (hv r)).mem_nhds (hrv r))
  choose f _ hf using hb
  obtain ⟨x, hx⟩ := infinite_cylinders f
  obtain ⟨r, hr, s, hsx, hrs⟩ := hx.nontrivial
  let y := truncate x (f r ∪ f s)
  have hyr : y ∈ v r := hf r (cyl_trans hr (truncate_mem_cyl x Finset.subset_union_left))
  have hys : y ∈ v s := hf s (cyl_trans hsx (truncate_mem_cyl x Finset.subset_union_right))
  obtain ⟨u, hu, hsub⟩ := hs y
  exact hrs (hu.2 (hsub _ (hv r) hyr (hrv r)) (hsub _ (hv s) hys (hrv s)))

end TopologyByExample.BingExampleG
end

/-! ## Bing's Example H -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.BingExampleH

/-- A coordinate is a subset of the real label set. -/
abbrev Coord := Set ℝ

/-- The natural-valued function carrier of Example H. -/
@[ext] structure Space where
  /-- The value at each subset of the label set. -/
  value : Coord → ℕ

/-- The distinguished membership evaluation at a real label. -/
def point (r : ℝ) : Space := by
  classical
  exact ⟨fun q ↦ if r ∈ q then 1 else 0⟩

/-- The value at the empty coordinate distinguishes principal points from high functions. -/
theorem point_empty (r : ℝ) : (point r).value ∅ = 0 := by simp [point]

/-- Distinct labels give distinct distinguished points. -/
theorem point_injective : Function.Injective point := by
  classical
  intro r s h
  have he := congrArg (fun x : Space ↦ x.value {r}) h
  by_contra hrs
  simp [point, Ne.symm hrs] at he

instance : Nonempty Space := ⟨point 0⟩
instance : Infinite Space := Infinite.of_injective point point_injective
instance : Nontrivial Space := inferInstance

/-- Uniformly high functions with a specified finite parity pattern. -/
def tail (x : Space) (r : Finset Coord) (n : ℕ) : Set Space :=
  {y | (∀ q, n + 1 < y.value q) ∧ ∀ q ∈ r, y.value q % 2 = x.value q % 2}

/-- The distinguished centre together with its high finite-parity tail. -/
def spike (x : Space) (r : Finset Coord) (n : ℕ) : Set Space := {x} ∪ tail x r n

/-- A tail contains no distinguished point. -/
theorem not_point_mem_tail (x : Space) (r : Finset Coord) (n : ℕ) (p : ℝ) :
    point p ∉ tail x r n := by
  intro h
  have := h.1 ∅
  rw [point_empty] at this
  omega

/-- Only the centre of a spike can be distinguished. -/
theorem point_mem_spike_iff (x : Space) (r : Finset Coord) (n : ℕ) (p : ℝ) :
    point p ∈ spike x r n ↔ point p = x := by
  simp only [spike, mem_union, mem_singleton_iff, not_point_mem_tail, or_false]

/-- Basic neighbourhoods retain the spikes only at distinguished points. -/
def basic (x : Space) (a : Finset Coord × ℕ) : Set Space := by
  classical
  exact if x ∈ range point then spike x a.1 a.2 else {x}

/-- A distinguished point has the prescribed spike neighbourhoods. -/
theorem basic_point (p : ℝ) (a : Finset Coord × ℕ) :
    basic (point p) a = spike (point p) a.1 a.2 := by simp [basic]

/-- An ordinary point has singleton basic neighbourhoods. -/
theorem basic_other {x : Space} (hx : x ∉ range point) (a : Finset Coord × ℕ) :
    basic x a = {x} := by simp [basic, hx]

/-- Each basic neighbourhood contains its centre. -/
theorem mem_basic_self (x : Space) (a : Finset Coord × ℕ) : x ∈ basic x a := by
  classical
  by_cases hx : x ∈ range point <;> simp [basic, hx, spike]

/-- Increasing the finite specification and the height shrinks a basic neighbourhood. -/
theorem basic_anti (x : Space) {a b : Finset Coord × ℕ}
    (hr : a.1 ⊆ b.1) (hn : a.2 ≤ b.2) : basic x b ⊆ basic x a := by
  classical
  by_cases hx : x ∈ range point
  · simp only [basic, hx, ↓reduceIte, spike]
    apply union_subset_union_right
    exact fun y hy ↦ ⟨fun q ↦ lt_of_le_of_lt (Nat.add_le_add_right hn 1) (hy.1 q),
      fun q hq ↦ hy.2 q (hr hq)⟩
  · simp only [basic, hx, ↓reduceIte, subset_refl]

/-- The same basic set can be centred at any of its points without leaving it. -/
theorem basic_trans {x y : Space} {a : Finset Coord × ℕ}
    (hy : y ∈ basic x a) : basic y a ⊆ basic x a := by
  classical
  by_cases hx : x ∈ range point
  · have hb : basic x a = spike x a.1 a.2 := by simp only [basic, ite_eq_left hx]
    rw [hb] at hy ⊢
    by_cases hyp : y ∈ range point
    · obtain ⟨p, rfl⟩ := hyp
      have he := (point_mem_spike_iff x a.1 a.2 p).1 hy
      rw [he, hb]
    · rw [basic_other hyp]
      exact singleton_subset_iff.2 hy
  · rw [basic_other hx] at hy ⊢
    obtain rfl : y = x := hy
    rw [basic_other hx]

/-- The specified neighbourhood filter. -/
def neighbourhoods (x : Space) : Filter Space :=
  ⨅ a : Finset Coord × ℕ, 𝓟 (basic x a)

/-- Finite coordinate unions and maximum heights make the basic family directed. -/
theorem basis_filter (x : Space) :
    (neighbourhoods x).HasBasis (fun _ ↦ True) (basic x) := by
  classical
  apply hasBasis_iInf_principal
  intro a b
  exact ⟨(a.1 ∪ b.1, max a.2 b.2),
    basic_anti x Finset.subset_union_left (le_max_left _ _),
    basic_anti x Finset.subset_union_right (le_max_right _ _)⟩

instance : TopologicalSpace Space := .mkOfNhds neighbourhoods

/-- The explicit neighbourhood basis at every point. -/
theorem nhds_basis (x : Space) : (𝓝 x).HasBasis (fun _ ↦ True) (basic x) := by
  have he : 𝓝 x = neighbourhoods x := nhds_mkOfNhds_of_hasBasis basis_filter
    (fun x a _ ↦ mem_basic_self x a) (fun x a _ ↦ (basis_filter x).eventually_iff.2
      ⟨a, trivial, fun y hy ↦ (basis_filter y).mem_iff.2 ⟨a, trivial, basic_trans hy⟩⟩) x
  exact he ▸ basis_filter x

/-- Distinguished points have the spike neighbourhood basis. -/
theorem nhds_point (p : ℝ) : (𝓝 (point p)).HasBasis (fun _ ↦ True)
    (fun a : Finset Coord × ℕ ↦ spike (point p) a.1 a.2) := by
  rw [← show basic (point p) = (fun a ↦ spike (point p) a.1 a.2) from funext (basic_point p)]
  exact nhds_basis (point p)

/-- All basic neighbourhoods are open. -/
theorem isOpen_basic (x : Space) (a : Finset Coord × ℕ) : IsOpen (basic x a) := by
  apply isOpen_iff_mem_nhds.2
  exact fun y hy ↦ (nhds_basis y).mem_iff.2 ⟨a, trivial, basic_trans hy⟩

/-- Every nondistinguished point is isolated. -/
theorem isOpen_singleton_of_not_principal {x : Space} (hx : x ∉ range point) :
    IsOpen ({x} : Set Space) :=
  basic_other hx (∅, 0) ▸ isOpen_basic x (∅, 0)

/-- Any set of nondistinguished points is open. -/
theorem isOpen_of_disjoint_principals {s : Set Space} (hs : Disjoint s (range point)) :
    IsOpen s := by
  apply isOpen_iff_forall_mem_open.2
  intro x hx
  exact ⟨{x}, singleton_subset_iff.2 hx,
    isOpen_singleton_of_not_principal (disjoint_left.1 hs hx), rfl⟩

/-- The distinguished point set is closed. -/
theorem isClosed_principals : IsClosed (range point) :=
  isOpen_compl_iff.1 (isOpen_of_disjoint_principals disjoint_compl_left)

/-- Every subset of the distinguished point set is closed. -/
theorem isClosed_point_image (s : Set ℝ) : IsClosed (point '' s) := by
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro x hx
  by_cases hxp : x ∈ range point
  · obtain ⟨p, rfl⟩ := hxp
    refine (nhds_point p).mem_iff.2 ⟨(∅, 0), trivial, ?_⟩
    intro y hy hys
    obtain ⟨q, hq, rfl⟩ := hys
    exact hx ⟨q, hq, (point_mem_spike_iff _ _ _ _).1 hy⟩
  · refine (nhds_basis x).mem_iff.2 ⟨(∅, 0), trivial, ?_⟩
    rw [basic_other hxp]
    exact singleton_subset_iff.2 hx

end TopologyByExample.BingExampleH
end

/-! ## Separation and perfectness of Bing's Example H -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.BingExampleH

/-- A basic neighbourhood preserves every specified parity coordinate. -/
theorem basic_parity (x : Space) (a : Finset Coord × ℕ) {y : Space}
    (hy : y ∈ basic x a) {q : Coord} (hq : q ∈ a.1) : y.value q % 2 = x.value q % 2 := by
  classical
  by_cases hx : x ∈ range point
  · rw [basic, ite_eq_left hx] at hy
    rcases hy with he | hy
    · exact congrArg (fun z : Space ↦ z.value q % 2) he
    · exact hy.2 q hq
  · rw [basic_other hx] at hy
    exact congrArg (fun z : Space ↦ z.value q % 2) hy

/-- Every fixed parity coordinate is clopen. -/
theorem isClopen_parity (q : Coord) (k : ℕ) : IsClopen {x : Space | x.value q % 2 = k} := by
  classical
  constructor
  · apply isOpen_compl_iff.1
    apply isOpen_iff_mem_nhds.2
    intro x hx
    refine (nhds_basis x).mem_iff.2 ⟨({q}, 0), trivial, ?_⟩
    intro y hy he
    exact hx ((basic_parity x ({q}, 0) hy (Finset.mem_singleton_self q)).symm.trans he)
  · apply isOpen_iff_mem_nhds.2
    intro x hx
    refine (nhds_basis x).mem_iff.2 ⟨({q}, 0), trivial, ?_⟩
    intro y hy
    exact (basic_parity x ({q}, 0) hy (Finset.mem_singleton_self q)).trans hx

/-- The clopen set whose parity at a label subset is one. -/
def yes (q : Coord) : Set Space := {x | x.value q % 2 = 1}

/-- The parity-one coordinate set is clopen. -/
theorem isClopen_yes (q : Coord) : IsClopen (yes q) := isClopen_parity q 1

@[simp]
theorem point_mem_yes (r : ℝ) (q : Coord) : point r ∈ yes q ↔ r ∈ q := by
  classical
  by_cases h : r ∈ q <;> simp [yes, point, h]

instance : CompletelyNormalSpace Space := by
  refine ⟨fun {s t} hst hts ↦ SeparatedNhds.disjoint_nhdsSet ?_⟩
  let H := yes (point ⁻¹' s)
  have hH : IsClopen H := isClopen_yes _
  have hd : Disjoint s t := hst.mono_left subset_closure
  refine ⟨(H \ closure t) ∪ (s \ range point), (Hᶜ \ closure s) ∪ (t \ range point),
    (hH.isOpen.sdiff isClosed_closure).union (isOpen_of_disjoint_principals disjoint_sdiff_left),
    (hH.isClosed.isOpen_compl.sdiff isClosed_closure).union
      (isOpen_of_disjoint_principals disjoint_sdiff_left), ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨(point_mem_yes _ _).2 hx, disjoint_left.1 hts hx⟩
    · exact Or.inr ⟨hx, h⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨fun hh ↦ disjoint_left.1 hd ((point_mem_yes _ _).1 hh) hx,
        disjoint_left.1 hst.symm hx⟩
    · exact Or.inr ⟨hx, h⟩
  · apply disjoint_left.2
    intro x h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact h₂.1 h₁.1
    · exact h₁.2 (subset_closure h₂.1)
    · exact h₂.2 (subset_closure h₁.1)
    · exact disjoint_left.1 hd h₁.1 h₂.1

instance : T1Space Space := by
  refine ⟨fun x ↦ ?_⟩
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro y hy
  by_cases hyp : y ∈ range point
  · obtain ⟨p, rfl⟩ := hyp
    refine (nhds_point p).mem_iff.2 ⟨(∅, x.value ∅), trivial, ?_⟩
    intro z hz hzx
    obtain rfl : z = x := hzx
    rcases hz with he | hh
    · exact hy he.symm
    · have := hh.1 ∅
      omega
  · refine (nhds_basis y).mem_iff.2 ⟨(∅, 0), trivial, ?_⟩
    rw [basic_other hyp]
    exact singleton_subset_iff.2 hy

/-- The distinguished evaluations are a discrete subspace. -/
theorem isDiscrete_principals : IsDiscrete (range point) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  rintro _ ⟨p, rfl⟩
  refine ⟨basic (point p) (∅, 0), isOpen_basic _ _, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, q, rfl⟩
    rw [basic_point] at hx
    exact (point_mem_spike_iff _ _ _ _).1 hx
  · rintro rfl
    exact ⟨mem_basic_self _ _, mem_range_self p⟩

/-- A bounded empty-coordinate height level, excluding distinguished points. -/
def level (n : ℕ) : Set Space := {x | x ∉ range point ∧ x.value ∅ ≤ n}

/-- A height level consists of isolated points. -/
theorem isDiscrete_level (n : ℕ) : IsDiscrete (level n) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  intro x hx
  exact ⟨{x}, isOpen_singleton_of_not_principal hx.1,
    inter_eq_left.2 (singleton_subset_iff.2 hx)⟩

/-- A height level is closed. -/
theorem isClosed_level (n : ℕ) : IsClosed (level n) := by
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro x hx
  by_cases hxp : x ∈ range point
  · obtain ⟨p, rfl⟩ := hxp
    refine (nhds_point p).mem_iff.2 ⟨(∅, n), trivial, ?_⟩
    intro y hy hyl
    rcases hy with he | hh
    · exact hyl.1 (he ▸ mem_range_self p)
    · have := hh.1 ∅
      have := hyl.2
      omega
  · refine (nhds_basis x).mem_iff.2 ⟨(∅, 0), trivial, ?_⟩
    rw [basic_other hxp]
    exact singleton_subset_iff.2 hx

/-- Every subset of Example H is a countable intersection of open sets. -/
theorem isGδ_set (s : Set Space) : IsGδ s := by
  let F (n : ℕ) := (sᶜ ∩ range point) ∪ (sᶜ ∩ level n)
  have hc (n : ℕ) : IsClosed (F n) :=
    (isClosed_of_subset_discrete_closed inter_subset_right isDiscrete_principals
      isClosed_principals).union
      (isClosed_of_subset_discrete_closed inter_subset_right
        (isDiscrete_level n) (isClosed_level n))
  have he : s = ⋂ n, (F n)ᶜ := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.2 fun _ h ↦ h.elim (fun h ↦ h.1 hx) (fun h ↦ h.1 hx)
    · intro hx
      by_contra hxs
      by_cases hxp : x ∈ range point
      · exact mem_iInter.1 hx 0 (Or.inl ⟨hxs, hxp⟩)
      · exact mem_iInter.1 hx (x.value ∅) (Or.inr ⟨hxs, hxp, le_rfl⟩)
  rw [he]
  exact IsGδ.iInter_of_isOpen fun n ↦ (hc n).isOpen_compl

instance : PerfectlyNormalSpace Space where
  closed_gdelta := fun {_} _ ↦ isGδ_set _

instance : ScatteredSpace Space := by
  apply scatteredSpace_iff_exists_isolated.2
  intro s hs
  by_cases h : s ⊆ range point
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨U, hU, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 isDiscrete_principals x (h hx)
    have hxU : x ∈ U := (show x ∈ U ∩ range point from he ▸ mem_singleton x).1
    exact ⟨x, hx, U, hU.mem_nhds hxU, he ▸ inter_subset_inter_right _ h⟩
  · obtain ⟨x, hx, hM⟩ := not_subset.1 h
    exact ⟨x, hx, {x}, (isOpen_singleton_of_not_principal hM).mem_nhds rfl, inter_subset_left⟩

end TopologyByExample.BingExampleH
end

/-! ## Covering obstructions in Bing's Example H -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.BingExampleH

/-- Lift a binary pattern above a fixed finite height. -/
def liftBinary (s : Set Coord) (n : ℕ) : Space := by
  classical
  exact ⟨fun q ↦ 2 * (n + 2) + if q ∈ s then 1 else 0⟩

/-- Every coordinate of a lifted pattern exceeds the required height. -/
theorem liftBinary_high (s : Set Coord) (n : ℕ) (q : Coord) :
    n + 1 < (liftBinary s n).value q := by
  classical
  dsimp [liftBinary]
  split_ifs <;> omega

open Classical in
/-- The lift has the prescribed parity at every coordinate. -/
theorem liftBinary_parity (s : Set Coord) (n : ℕ) (q : Coord) :
    (liftBinary s n).value q % 2 = if q ∈ s then 1 else 0 := by
  classical
  by_cases h : q ∈ s <;> simp [liftBinary, h, Nat.add_mod]

/-- A lifted pattern is never distinguished. -/
theorem liftBinary_not_principal (s : Set Coord) (n : ℕ) :
    liftBinary s n ∉ range point := by
  rintro ⟨p, hp⟩
  have h := liftBinary_high s n ∅
  rw [← hp, point_empty] at h
  omega

/-- Infinitely many chosen distinguished neighbourhoods have a common point. -/
theorem infinite_spikes (f : ℝ → Finset Coord) (height : ℝ → ℕ) :
    ∃ x : Space, {p | x ∈ spike (point p) (f p) (height p)}.Infinite := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : ℕ × ℕ, ({p | ((f p).card, height p) = a}).Infinite := by
    by_contra! h
    have hc := countable_iUnion fun a ↦ (h a).countable
    apply not_countable_univ (α := ℝ)
    exact hc.mono fun p _ ↦ mem_iUnion.2 ⟨((f p).card, height p), rfl⟩
  obtain ⟨s, hs⟩ := BingExampleG.compatible_of_bounded
    (fun p ↦ (BingExampleG.point p).support) a.1 ha f
    (fun p hp ↦ (congrArg Prod.fst hp).le)
  refine ⟨liftBinary s a.2, hs.mono ?_⟩
  intro p hp
  apply Or.inr
  constructor
  · intro q
    rw [show height p = a.2 from congrArg Prod.snd hp.1]
    exact liftBinary_high s a.2 q
  · intro q hq
    rw [liftBinary_parity]
    have hq' : q ∈ s ↔ p ∈ q := hp.2 q hq
    by_cases h : p ∈ q <;> simp [point, h, hq']

/-- The distinguished singleton family is discrete. -/
theorem isDiscreteFamily_points : IsDiscreteFamily (fun p : ℝ ↦ ({point p} : Set Space)) := by
  apply isDiscreteFamily_of_pairwiseDisjoint_of_isClosed_biUnion
  · intro p q hpq
    exact disjoint_singleton.2 (fun he ↦ hpq (point_injective he))
  · intro J
    convert isClosed_point_image J using 1
    ext x
    simp only [mem_iUnion, mem_singleton_iff, mem_image, exists_prop]
    exact exists_congr fun p ↦ and_congr_right fun _ ↦ eq_comm

/-- Example H is not collectionwise normal. -/
theorem not_collectionwiseNormalSpace : ¬CollectionwiseNormalSpace Space := by
  intro h
  let := h
  obtain ⟨U, hUo, hU, hUU⟩ := CollectionwiseNormalSpace.disjoint_open_expansion
    (fun p : ℝ ↦ ({point p} : Set Space)) (fun _ ↦ isClosed_singleton) isDiscreteFamily_points
  have hb (p : ℝ) := (nhds_point p).mem_iff.1 ((hUo p).mem_nhds (hU p rfl))
  choose a _ ha using hb
  obtain ⟨x, hx⟩ := infinite_spikes (fun p ↦ (a p).1) (fun p ↦ (a p).2)
  obtain ⟨p, hp, q, hq, hpq⟩ := hx.nontrivial
  exact disjoint_left.1 (hUU hpq) (ha p hp) (ha q hq)

/-- Open sets meeting at most one distinguished point. -/
def separatingCover : Set (Set Space) := {U | IsOpen U ∧ (point ⁻¹' U).Subsingleton}

/-- The separating open sets cover Example H. -/
theorem sUnion_separatingCover : ⋃₀ separatingCover = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨U, hUo, hxU, hU⟩ := isDiscreteFamily_points x
  refine mem_sUnion.2 ⟨U, ⟨hUo, ?_⟩, hxU⟩
  intro p hp q hq
  exact hU p q ⟨point p, hp, rfl⟩ ⟨point q, hq, rfl⟩

/-- Example H is not metacompact. -/
theorem not_metacompactSpace : ¬MetacompactSpace Space := by
  classical
  intro h
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := h.pointFinite_refinement separatingCover
    (fun _ h ↦ h.1) sUnion_separatingCover
  have hchoose (p : ℝ) : ∃ v : V, point p ∈ v.val := by
    obtain ⟨v, hv, hpv⟩ := mem_sUnion.1 (hV ▸ mem_univ (point p))
    exact ⟨⟨v, hv⟩, hpv⟩
  choose k hk using hchoose
  have hki : Function.Injective k := by
    intro p q he
    obtain ⟨U, hU, hsub⟩ := hVU _ (k p).property
    exact hU.2 (hsub (hk p)) (hsub (he.symm ▸ hk q))
  have hb (p : ℝ) := (nhds_point p).mem_iff.1
    ((hVo _ (k p).property).mem_nhds (hk p))
  choose a _ ha using hb
  obtain ⟨x, hx⟩ := infinite_spikes (fun p ↦ (a p).1) (fun p ↦ (a p).2)
  exact hx (((hVf x).preimage hki.injOn).subset fun p hp ↦ ha p hp)

/-- The failure of collectionwise normality excludes open point-star refinements. -/
theorem not_fullyT4Space : ¬FullyT4Space Space := by
  intro h
  let := h
  exact not_collectionwiseNormalSpace inferInstance

end TopologyByExample.BingExampleH
end

/-! ## Local bases, cardinality and countable coverings of Example H -/

noncomputable section
open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample.BingExampleH

/-- A spike specifying its centre's singleton coordinate is clopen. -/
theorem isClopen_spike (p : ℝ) (f : Finset Coord) (n : ℕ) (hp : ({p} : Coord) ∈ f) :
    IsClopen (spike (point p) f n) := by
  have ho : IsOpen (spike (point p) f n) := basic_point p (f, n) ▸ isOpen_basic _ _
  have hsub : spike (point p) f n ⊆ yes {p} := by
    intro x hx
    have he := basic_parity (point p) (f, n) (by rwa [basic_point]) hp
    have ht : (point p).value {p} % 2 = 1 := (point_mem_yes p {p}).2 rfl
    exact he.trans ht
  refine ⟨isOpen_compl_iff.1 ?_, ho⟩
  apply isOpen_iff_mem_nhds.2
  intro x hx
  by_cases hxp : x ∈ range point
  · obtain ⟨q, rfl⟩ := hxp
    have hqp : q ≠ p := fun he ↦ hx (Or.inl (congrArg point he))
    have hq : point q ∈ (yes {p})ᶜ := by simpa using hqp
    exact mem_of_superset ((isClopen_yes _).isClosed.isOpen_compl.mem_nhds hq)
      (compl_subset_compl.2 hsub)
  · exact mem_of_superset ((isOpen_singleton_of_not_principal hxp).mem_nhds rfl)
      (singleton_subset_iff.2 hx)

instance : ZeroDimensionalSpace Space := by
  classical
  apply zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.2
  apply isTopologicalBasis_of_isOpen_of_nhds (s := {s : Set Space | IsClopen s})
    (fun _ h ↦ h.2)
  intro x U hx hU
  obtain ⟨a, -, ha⟩ := (nhds_basis x).mem_iff.1 (hU.mem_nhds hx)
  by_cases hxp : x ∈ range point
  · obtain ⟨p, rfl⟩ := hxp
    let b : Finset Coord × ℕ := (insert {p} a.1, a.2)
    refine ⟨basic (point p) b, ?_, mem_basic_self _ _, ?_⟩
    · rw [basic_point]
      exact isClopen_spike p _ _ (Finset.mem_insert_self _ _)
    · exact (basic_anti _ (a := a) (b := b) (Finset.subset_insert _ _) le_rfl).trans ha
  · exact ⟨{x}, ⟨isClosed_singleton, isOpen_singleton_of_not_principal hxp⟩, rfl,
      singleton_subset_iff.2 hx⟩

instance : HasIsolatedPoint Space :=
  ⟨⟨liftBinary ∅ 0, isOpen_singleton_of_not_principal (liftBinary_not_principal ∅ 0)⟩⟩

/-- Countably many finite parity restrictions cannot form a local basis. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology Space := by
  classical
  intro h
  let := h
  obtain ⟨U, hU⟩ := (𝓝 (point 0)).exists_antitone_basis
  have hb (n : ℕ) := (nhds_point 0).mem_iff.1 (hU.mem n)
  choose a _ ha using hb
  have hc : (⋃ n, ((a n).1 : Set Coord)).Countable :=
    countable_iUnion fun n ↦ (a n).1.finite_toSet.countable
  obtain ⟨q, hq, hqf⟩ : ∃ q ∈ (BingExampleG.point 0).support,
      q ∉ ⋃ n, ((a n).1 : Set Coord) := by
    by_contra hn
    push Not at hn
    exact BingExampleG.not_countable_support_point 0 (hc.mono hn)
  have hn : yes q ∈ 𝓝 (point 0) :=
    (isClopen_yes q).isOpen.mem_nhds ((point_mem_yes 0 q).2 hq)
  obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.1 hn
  let s := (BingExampleG.point 0).support ∩ ((a n).1 : Set Coord)
  let x := liftBinary s (a n).2
  have hx : x ∈ spike (point 0) (a n).1 (a n).2 := by
    refine Or.inr ⟨liftBinary_high s (a n).2, ?_⟩
    intro r hr
    change (liftBinary s (a n).2).value r % 2 = _
    rw [liftBinary_parity]
    by_cases h : (0 : ℝ) ∈ r <;> simp [s, BingExampleG.point, hr, point, h]
  have hxy := hn (ha n hx)
  have hqn : q ∉ (a n).1 := fun h ↦ hqf (mem_iUnion.2 ⟨n, h⟩)
  have hqs : q ∉ s := fun h ↦ hqn h.2
  change (liftBinary s (a n).2).value q % 2 = 1 at hxy
  rw [liftBinary_parity, ite_eq_right hqs] at hxy
  exact Nat.zero_ne_one hxy

/-- The closed discrete layers, with the distinguished points as the first layer. -/
def closedLayer : ℕ → Set Space
  | 0 => range point
  | n + 1 => level n

/-- Every layer is closed. -/
theorem isClosed_closedLayer (n : ℕ) : IsClosed (closedLayer n) := by
  cases n
  · exact isClosed_principals
  · exact isClosed_level _

/-- Every layer is a discrete subspace. -/
theorem isDiscrete_closedLayer (n : ℕ) : IsDiscrete (closedLayer n) := by
  cases n
  · exact isDiscrete_principals
  · exact isDiscrete_level _

/-- The closed discrete layers cover the space. -/
theorem iUnion_closedLayer : (⋃ n, closedLayer n) = Set.univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hxp : x ∈ range point
  · exact mem_iUnion.2 ⟨0, hxp⟩
  · exact mem_iUnion.2 ⟨x.value ∅ + 1, hxp, le_rfl⟩

instance : CountablyMetacompactSpace Space :=
  countablyMetacompactSpace_of_countable_closed_cover closedLayer isClosed_closedLayer
    iUnion_closedLayer (fun n ↦ by
      let : DiscreteTopology (closedLayer n) :=
        isDiscrete_iff_discreteTopology.1 (isDiscrete_closedLayer n)
      infer_instance)

instance : CountablyParacompactSpace Space :=
  countablyParacompactSpace_of_normal_countablyMetacompact

/-- The exact cardinality of Example H. -/
theorem cardinality : #Space = 2 ^ ((2 : Cardinal) ^ 𝔠) := by
  let e : Space ≃ (Coord → ℕ) := ⟨Space.value, Space.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : #Space = (ℵ₀ : Cardinal) ^ ((2 : Cardinal) ^ 𝔠) := by
    simpa only [mk_arrow, mk_nat, Coord, mk_set, mk_real, lift_id] using mk_congr e
  rw [he]
  apply le_antisymm
  · calc
      ℵ₀ ^ (2 ^ 𝔠) ≤ 𝔠 ^ (2 ^ 𝔠) := power_le_power_right aleph0_le_continuum
      _ = ((2 : Cardinal) ^ ℵ₀) ^ ((2 : Cardinal) ^ 𝔠) := by rw [two_power_aleph0]
      _ = (2 : Cardinal) ^ (ℵ₀ * ((2 : Cardinal) ^ 𝔠)) := power_mul.symm
      _ = (2 : Cardinal) ^ ((2 : Cardinal) ^ 𝔠) := by
        rw [mul_eq_right (aleph0_le_continuum.trans (cantor _).le)
          (aleph0_le_continuum.trans (cantor _).le) (by simp)]
  · exact power_le_power_right (by simp)

/-- Example H exceeds the power set of the continuum. -/
theorem not_cardinality_atMost : ¬#Space ≤ 2 ^ 𝔠 := by
  rw [cardinality]
  exact (cantor _).not_ge

end TopologyByExample.BingExampleH
end

/-! ## Discrete sets and two open colours in Example H -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.BingExampleH

/-- The binary lift remembers its entire support. -/
theorem liftBinary_injective (n : ℕ) : Function.Injective (fun s ↦ liftBinary s n) := by
  classical
  intro s t he
  ext q
  have h := congrArg (fun x : Space ↦ x.value q % 2) he
  rw [liftBinary_parity, liftBinary_parity] at h
  by_cases hs : q ∈ s <;> by_cases ht : q ∈ t <;> simp_all

/-- There are uncountably many pairwise disjoint nonempty open singleton sets. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set Space), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  intro h
  let e : ℝ → Space := fun p ↦ liftBinary {({p} : Coord)} 0
  have he : Function.Injective e := by
    intro p q hpq
    exact singleton_injective (singleton_injective ((liftBinary_injective 0) hpq))
  let f : ℝ → Set Space := fun p ↦ {e p}
  have hf : Function.Injective f := fun _ _ hh ↦ he (singleton_injective hh)
  have hc := h (range f) (by
    rintro _ ⟨p, rfl⟩
    exact ⟨isOpen_singleton_of_not_principal (liftBinary_not_principal _ _),
      singleton_nonempty _⟩) (by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    exact disjoint_singleton.2 (fun he ↦ hpq (congrArg singleton he)))
  exact not_countable_univ (countable_of_injective_of_countable_image hf.injOn
    (by simpa only [image_univ] using hc))

/-- The uncountable closed discrete distinguished set excludes Lindelöfness. -/
theorem not_lindelofSpace : ¬LindelofSpace Space := by
  intro h
  let := h
  have hc := isClosed_principals.isLindelof.countable_of_isDiscrete isDiscrete_principals
  have hc' := hc.preimage point_injective
  exact not_countable_univ (by simpa only [preimage_range] using hc')

/-- A high function of either prescribed empty-coordinate colour. -/
def colouredLift (p : ℝ) (n b : ℕ) : Space := by
  classical
  exact ⟨fun q ↦ 4 * (n + 2) + 2 * b + if p ∈ q then 1 else 0⟩

/-- Both colours realise every finite parity specification at their labelled point. -/
theorem colouredLift_mem_tail (p : ℝ) (n b : ℕ) (f : Finset Coord) :
    colouredLift p n b ∈ tail (point p) f n := by
  classical
  constructor
  · intro q
    dsimp [colouredLift]
    split_ifs <;> omega
  · intro q _
    by_cases h : p ∈ q <;> norm_num [colouredLift, point, h, Nat.add_mod, Nat.mul_mod]

/-- The high lift is not distinguished. -/
theorem colouredLift_not_principal (p : ℝ) (n b : ℕ) :
    colouredLift p n b ∉ range point := by
  rintro ⟨q, hq⟩
  have h := (colouredLift_mem_tail p n b ∅).1 ∅
  rw [← hq, point_empty] at h
  omega

/-- Isolated points of the specified empty-coordinate residue. -/
def colour (b : ℕ) : Set Space := {x | x ∉ range point ∧ x.value ∅ % 4 = 2 * b}

/-- Each colour is open because all its points are isolated. -/
theorem isOpen_colour (b : ℕ) : IsOpen (colour b) :=
  isOpen_of_disjoint_principals (disjoint_left.2 fun _ h hp ↦ h.1 hp)

/-- The two colours are disjoint. -/
theorem disjoint_colours : Disjoint (colour 0) (colour 1) := by
  apply disjoint_left.2
  intro x hx hy
  have hx' := hx.2
  have hy' := hy.2
  omega

/-- The high lift belongs to its specified colour. -/
theorem colouredLift_mem_colour (p : ℝ) (n b : ℕ) (hb : b < 2) :
    colouredLift p n b ∈ colour b := by
  refine ⟨colouredLift_not_principal p n b, ?_⟩
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl <;> norm_num [colouredLift, Nat.add_mod, Nat.mul_mod]

/-- Every distinguished point lies in the closure of either colour. -/
theorem point_mem_closure_colour (p : ℝ) (b : ℕ) (hb : b < 2) :
    point p ∈ closure (colour b) := by
  apply (mem_closure_iff_nhds_basis (nhds_point p)).2
  intro a _
  exact ⟨colouredLift p a.2 b, colouredLift_mem_colour p a.2 b hb,
    Or.inr (colouredLift_mem_tail p a.2 b a.1)⟩

/-- Example H is not extremally disconnected. -/
theorem not_extremallyDisconnected : ¬ExtremallyDisconnected Space := by
  intro h
  let := h
  exact disjoint_left.1
    (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen disjoint_colours
      (isOpen_colour 0) (isOpen_colour 1))
    (point_mem_closure_colour 0 0 (by decide)) (point_mem_closure_colour 0 1 (by decide))

end TopologyByExample.BingExampleH
end

/-! ## Reader-facing assertions for Bing's Example H -/

section
open Set

namespace TopologyByExample.BingExampleH

/-- The displayed height levels form a countable closed discrete cover. -/
theorem closed_discrete_cover :
    (∀ n, IsClosed (closedLayer n)) ∧ (∀ n, IsDiscrete (closedLayer n)) ∧
      (⋃ n, closedLayer n) = univ :=
  ⟨isClosed_closedLayer, isDiscrete_closedLayer, iUnion_closedLayer⟩

end TopologyByExample.BingExampleH
end
