/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Prime.Infinite
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.DomainTheoryCore

/-!
# Canonical non-Hausdorff and domain-theory spaces

This file defines eleven canonical non-Hausdorff and domain-theory topological spaces (all living
in `Type`) and establishes their profiles across the properties of the non-Hausdorff topology and
domain theory study:

1. `TopologyByExample.NatUpperSpace`: `ℕ` with the Alexandrov (upper-set) topology of `≤`.
2. `TopologyByExample.NatTopScottSpace`: `WithTop ℕ` (`ℕ ∪ {∞}`) with the Scott topology.
3. `TopologyByExample.RealScottSpace`: `ℝ` with the upper-ray Scott topology.
4. `TopologyByExample.UnitIntervalScottSpace`: `[0, 1]` with the upper-ray Scott topology.
5. `TopologyByExample.OmegaOneSuccScottSpace`: `ω₁ + 1` (`WithTop OmegaOne`) with the Scott
   topology.
6. `TopologyByExample.PowerNatScottSpace`: `𝒫(ℕ)` with the Scott topology.
7. `TopologyByExample.SpecIntSpace`: `Spec ℤ` (primes plus a generic point) with the Zariski
   topology.
8. `TopologyByExample.CantorTwoOriginsSpace`: Cantor space `ℕ → Bool` with two origins.
9. `TopologyByExample.AlmostDisjointNoetherianNat`: a countable $T_1$ Noetherian space on
   `List Bool` whose proper closed sets are finite unions of points and infinite branches.
10. `TopologyByExample.JohnstoneDcpoSpace`: Johnstone's 1981 non-sober dcpo `ℕ × (ℕ ∪ {∞})` with
    its Scott topology.
11. `TopologyByExample.NonCoherentAlexandrovSpace`: `Bool ⊕ ℕ` with two incomparable minimal
    elements below `ℕ` in the Alexandrov topology.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ### Shared helper lemmas -/

private theorem isSaturated_of_t1Space {X : Type*} [TopologicalSpace X] [T1Space X] (S : Set X) :
    IsSaturated S :=
  isSaturated_iff_forall_specLE.2 fun a ha b hab ↦ by
    have hEq : a = b := by simpa [SpecLE] using hab
    exact hEq ▸ ha

private theorem not_kcSpace_of_not_t1Space {X : Type*} [TopologicalSpace X] (h : ¬T1Space X) :
    ¬KCSpace X := fun hkc ↦
  h ⟨fun x ↦ hkc.isClosed_of_isCompact {x} isCompact_singleton⟩

private theorem not_t2Space_of_not_t1Space {X : Type*} [TopologicalSpace X] (h : ¬T1Space X) :
    ¬T2Space X := fun _ ↦ h inferInstance

private theorem not_zeroDimensionalSpace_of_clopen_eq {X : Type*} [TopologicalSpace X]
    (hcl : ∀ C : Set X, IsClopen C → C = ∅ ∨ C = univ)
    {U : Set X} (hU : IsOpen U) {x : X} (hxU : x ∈ U) (hUnu : U ≠ univ) :
    ¬ZeroDimensionalSpace X := fun hzd ↦ by
  have hb := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 hzd
  obtain ⟨C, hCcl, hxC, hCU⟩ := hb.exists_subset_of_mem_open hxU hU
  rcases hcl C hCcl with rfl | rfl
  · exact hxC
  · exact hUnu (univ_subset_iff.1 hCU)

private theorem locallyCompactSpace_of_prespectralSpace {X : Type*} [TopologicalSpace X]
    [PrespectralSpace X] : LocallyCompactSpace X where
  local_compact_nhds x n hn := by
    obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
    obtain ⟨K, ⟨hKopen, hKcomp⟩, hxK, hKU⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxU hU
    exact ⟨K, hKopen.mem_nhds hxK, hKU.trans hUn, hKcomp⟩

private theorem not_countable_nat_to_bool : ¬Countable (ℕ → Bool) := fun h ↦ by
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n ↦ !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hnn := congrFun hn n
  cases hfn : f n n <;> simp [g, hfn] at hnn

/-! ### 1. `NatUpperSpace` -/

/-- `ℕ` with the Alexandrov (upper-set) topology of `≤`: open sets are `∅` and `{k | n ≤ k}`. -/
@[ext]
structure NatUpperSpace : Type where
  /-- The underlying natural number. -/
  val : ℕ

namespace NatUpperSpace

instance : TopologicalSpace NatUpperSpace where
  IsOpen U := U = ∅ ∨ ∃ n : ℕ, U = {x : NatUpperSpace | n ≤ x.val}
  isOpen_univ := Or.inr ⟨0, by ext x; simp⟩
  isOpen_inter s t hs ht := by
    rcases hs with rfl | ⟨m, rfl⟩
    · exact Or.inl (empty_inter t)
    · rcases ht with rfl | ⟨n, rfl⟩
      · exact Or.inl (inter_empty _)
      · refine Or.inr ⟨max m n, ?_⟩
        ext x
        simp [max_le_iff]
  isOpen_sUnion S hS := by
    classical
    by_cases hne : (⋃₀ S).Nonempty
    · have hex : ∃ n : ℕ, (⟨n⟩ : NatUpperSpace) ∈ ⋃₀ S := by
        obtain ⟨⟨n⟩, hn⟩ := hne
        exact ⟨n, hn⟩
      let m := Nat.find hex
      have hm : (⟨m⟩ : NatUpperSpace) ∈ ⋃₀ S := Nat.find_spec hex
      have hmin : ∀ k : ℕ, (⟨k⟩ : NatUpperSpace) ∈ ⋃₀ S → m ≤ k := fun k hk ↦ Nat.find_min' hex hk
      refine Or.inr ⟨m, ?_⟩
      ext ⟨k⟩
      constructor
      · intro hk
        exact hmin k hk
      · intro hmk
        obtain ⟨U, hUS, hmU⟩ := hm
        rcases hS U hUS with rfl | ⟨n, rfl⟩
        · exact hmU.elim
        · exact ⟨{x | n ≤ x.val}, hUS, le_trans (show n ≤ m from hmU) hmk⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)

/-- `NatUpperSpace` is nonempty. -/
instance instNonempty : Nonempty NatUpperSpace := ⟨⟨0⟩⟩

/-- Characterisation of open sets in `NatUpperSpace`. -/
theorem isOpen_iff {U : Set NatUpperSpace} :
    IsOpen U ↔ U = ∅ ∨ ∃ n : ℕ, U = {x : NatUpperSpace | n ≤ x.val} := Iff.rfl

/-- Open sets in `NatUpperSpace` are precisely upward-closed sets under `≤`. -/
theorem isOpen_iff_upper {U : Set NatUpperSpace} :
    IsOpen U ↔ ∀ x ∈ U, ∀ y : NatUpperSpace, x.val ≤ y.val → y ∈ U := by
  constructor
  · rintro (rfl | ⟨n, rfl⟩) x hx y hxy
    · exact hx.elim
    · exact le_trans hx hxy
  · intro hup
    classical
    by_cases hne : U.Nonempty
    · have hex : ∃ n : ℕ, (⟨n⟩ : NatUpperSpace) ∈ U := by
        obtain ⟨⟨n⟩, hn⟩ := hne
        exact ⟨n, hn⟩
      refine Or.inr ⟨Nat.find hex, ?_⟩
      ext ⟨k⟩
      exact ⟨fun hk ↦ Nat.find_min' hex hk, fun hle ↦ hup _ (Nat.find_spec hex) ⟨k⟩ hle⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)

/-- The specialisation order of `NatUpperSpace` is `≤` on `ℕ`. -/
theorem specLE_iff {x y : NatUpperSpace} : SpecLE x y ↔ x.val ≤ y.val := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    exact h {z | x.val ≤ z.val} (Or.inr ⟨x.val, rfl⟩) (show x.val ≤ x.val from le_rfl)
  · intro hxy U hU hxU
    exact isOpen_iff_upper.1 hU x hxU y hxy

/-- `NatUpperSpace` is $T_0$. -/
instance instT0Space : T0Space NatUpperSpace :=
  (t0Space_iff_inseparable NatUpperSpace).2 fun x y hxy ↦ by
    have h1 : x.val ≤ y.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes)
    have h2 : y.val ≤ x.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes)
    exact NatUpperSpace.ext (le_antisymm h1 h2)

/-- `NatUpperSpace` is Alexandrov-discrete. -/
instance instAlexandrovDiscrete : AlexandrovDiscrete NatUpperSpace where
  isOpen_sInter S hS := by
    rw [isOpen_iff_upper]
    intro x hx y hxy U hUS
    exact isOpen_iff_upper.1 (hS U hUS) x (hx U hUS) y hxy

/-- `NatUpperSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace NatUpperSpace where
  isOpen_iff_isScottOpenSpec U := by
    constructor
    · intro hU
      refine ⟨IsOpen.isSaturated hU, fun D hDne _ s hs hsU ↦ ?_⟩
      classical
      have hfin : (NatUpperSpace.val '' D).Finite := by
        refine (Set.finite_Iic s.val).subset ?_
        rintro _ ⟨d, hd, rfl⟩
        exact specLE_iff.1 (hs.1 d hd)
      have hne : (NatUpperSpace.val '' D).Nonempty := hDne.image _
      let m := hfin.toFinset.max' (hfin.toFinset_nonempty.2 hne)
      have hm_mem : m ∈ NatUpperSpace.val '' D :=
        hfin.mem_toFinset.1 (Finset.max'_mem _ _)
      obtain ⟨d₀, hd₀D, hd₀eq⟩ := hm_mem
      have hsd₀ : s.val ≤ d₀.val := by
        have hub : ∀ d ∈ D, SpecLE d d₀ := fun d hd ↦ by
          rw [specLE_iff, hd₀eq]
          exact Finset.le_max' _ d.val (hfin.mem_toFinset.2 ⟨d, hd, rfl⟩)
        exact specLE_iff.1 (hs.2 d₀ hub)
      exact ⟨d₀, hd₀D, isOpen_iff_upper.1 hU s hsU d₀ hsd₀⟩
    · rintro ⟨hsat, _⟩
      rw [isOpen_iff_upper]
      intro x hx y hxy
      exact isSaturated_iff_forall_specLE.1 hsat x hx y (specLE_iff.2 hxy)

/-- `NatUpperSpace` is Noetherian. -/
instance instNoetherianSpace : NoetherianSpace NatUpperSpace := by
  rw [noetherianSpace_iff_isCompact]
  intro s
  classical
  by_cases hne : s.Nonempty
  · have hex : ∃ n : ℕ, (⟨n⟩ : NatUpperSpace) ∈ s := by
      obtain ⟨⟨n⟩, hn⟩ := hne
      exact ⟨n, hn⟩
    let m := Nat.find hex
    have hm : (⟨m⟩ : NatUpperSpace) ∈ s := Nat.find_spec hex
    refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hm)
    refine ⟨{i}, fun x hx ↦ mem_biUnion (Finset.mem_singleton_self i) ?_⟩
    exact isOpen_iff_upper.1 (hU i) ⟨m⟩ hi x (Nat.find_min' hex hx)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact isCompact_empty

/-- `NatUpperSpace` is countable. -/
instance instCountable : Countable NatUpperSpace :=
  Function.Injective.countable (f := NatUpperSpace.val) fun _ _ h ↦ NatUpperSpace.ext h

/-- `NatUpperSpace` is infinite (not finite). -/
theorem not_finite : ¬Finite NatUpperSpace := by
  rw [not_finite_iff_infinite]
  exact Infinite.of_injective (fun n : ℕ ↦ (⟨n⟩ : NatUpperSpace)) fun _ _ h ↦ congrArg val h

/-- `NatUpperSpace` is not a $d$-space. -/
theorem not_dSpace : ¬DSpace NatUpperSpace := fun _ ↦
  not_finite finite_of_noetherian_of_alexandrov_of_dSpace

/-- `NatUpperSpace` is not a Baire space. -/
theorem not_baireSpace : ¬BaireSpace NatUpperSpace := fun hb ↦ by
  let f : ℕ → Set NatUpperSpace := fun n ↦ {x | n ≤ x.val}
  have hopen : ∀ n, IsOpen (f n) := fun n ↦ Or.inr ⟨n, rfl⟩
  have hdense : ∀ n, Dense (f n) := fun n ↦ by
    rw [dense_iff_inter_open]
    rintro U (rfl | ⟨m, rfl⟩) hUne
    · exact (hUne.ne_empty rfl).elim
    · exact ⟨⟨max m n⟩, le_max_left m n, le_max_right m n⟩
  have hinter : (⋂ n, f n) = ∅ := by
    ext ⟨k⟩
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, f]
    exact ⟨k + 1, Nat.not_succ_le_self k⟩
  have hd := hb.baire_property f hopen hdense
  rw [hinter] at hd
  have : (⟨0⟩ : NatUpperSpace) ∈ closure (∅ : Set NatUpperSpace) := hd ⟨0⟩
  simp at this

/-- `NatUpperSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space NatUpperSpace := fun _ ↦ by
  have h01 : SpecLE (⟨0⟩ : NatUpperSpace) ⟨1⟩ := specLE_iff.2 (Nat.zero_le 1)
  simp [SpecLE] at h01

/-- `NatUpperSpace` is $T_D$. -/
instance instTDSpace : TDSpace NatUpperSpace := tdSpace_of_alexandrovDiscrete

/-- `NatUpperSpace` is a $B$-space. -/
instance instBSpace : BSpace NatUpperSpace := bSpace_of_alexandrovDiscrete

/-- `NatUpperSpace` is a $C$-space. -/
instance instCSpace : CSpace NatUpperSpace := cSpace_of_bSpace

/-- `NatUpperSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace NatUpperSpace :=
  locallyCompactSpace_of_cSpace

/-- `NatUpperSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace NatUpperSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `NatUpperSpace` has a basis of compact open sets. -/
instance instPrespectralSpace : PrespectralSpace NatUpperSpace := prespectralSpace_of_bSpace

/-- `NatUpperSpace` is coherent. -/
instance instCoherentSpace : CoherentSpace NatUpperSpace := coherentSpace_of_noetherianSpace

/-- `NatUpperSpace` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology NatUpperSpace :=
  secondCountableTopology_of_countable_of_cSpace

/-- `NatUpperSpace` is not well-filtered. -/
theorem not_wellFilteredSpace : ¬WellFilteredSpace NatUpperSpace := fun _ ↦
  not_dSpace dSpace_of_wellFilteredSpace

/-- `NatUpperSpace` is not sober. -/
theorem not_soberSpace : ¬SoberSpace NatUpperSpace := fun _ ↦
  not_wellFilteredSpace wellFilteredSpace_of_soberSpace

/-- `NatUpperSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace NatUpperSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `NatUpperSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space NatUpperSpace := not_t2Space_of_not_t1Space not_t1Space

/-- `NatUpperSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace NatUpperSpace := by
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_)
    (show IsOpen {x : NatUpperSpace | 1 ≤ x.val} from Or.inr ⟨1, rfl⟩)
    (show (⟨1⟩ : NatUpperSpace) ∈ {x | 1 ≤ x.val} from show (1 : ℕ) ≤ 1 from le_rfl) ?_
  · rcases hC.2 with rfl | ⟨n, rfl⟩
    · exact Or.inl rfl
    · right
      have h0 : (⟨0⟩ : NatUpperSpace) ∈ {x : NatUpperSpace | n ≤ x.val} := by
        have hle : SpecLE (⟨0⟩ : NatUpperSpace) ⟨n⟩ := specLE_iff.2 (Nat.zero_le n)
        exact hC.1.closure_subset_iff.2 (singleton_subset_iff.2 (show n ≤ n from le_rfl)) hle
      ext ⟨k⟩
      exact ⟨fun _ ↦ trivial, fun _ ↦ le_trans h0 (Nat.zero_le k)⟩
  · intro hEq
    have : (⟨0⟩ : NatUpperSpace) ∈ ({x : NatUpperSpace | 1 ≤ x.val} : Set NatUpperSpace) := by
      rw [hEq]; trivial
    exact Nat.not_succ_le_zero 0 this

end NatUpperSpace

/-! ### 2. `NatTopScottSpace` -/

/-- `ℕ ∪ {∞}` (`WithTop ℕ`) with the Scott topology: open sets are `∅` and `{x | n ≤ x}`. -/
@[ext]
structure NatTopScottSpace : Type where
  /-- The underlying element of `WithTop ℕ` (`⊤` represents `∞`). -/
  val : WithTop ℕ

namespace NatTopScottSpace

instance : TopologicalSpace NatTopScottSpace where
  IsOpen U := U = ∅ ∨ ∃ n : ℕ, U = {x : NatTopScottSpace | (n : WithTop ℕ) ≤ x.val}
  isOpen_univ := Or.inr ⟨0, by ext x; simp⟩
  isOpen_inter s t hs ht := by
    rcases hs with rfl | ⟨m, rfl⟩
    · exact Or.inl (empty_inter t)
    · rcases ht with rfl | ⟨n, rfl⟩
      · exact Or.inl (inter_empty _)
      · refine Or.inr ⟨max m n, ?_⟩
        ext x
        cases hx : x.val with
        | top => simp [hx]
        | coe k =>
          simp only [mem_inter_iff, mem_ofPred_eq, hx]
          exact ⟨fun ⟨h1, h2⟩ ↦ WithTop.coe_le_coe.2 (max_le (WithTop.coe_le_coe.1 h1)
              (WithTop.coe_le_coe.1 h2)),
            fun h ↦ ⟨WithTop.coe_le_coe.2 (le_of_max_le_left (WithTop.coe_le_coe.1 h)),
              WithTop.coe_le_coe.2 (le_of_max_le_right (WithTop.coe_le_coe.1 h))⟩⟩
  isOpen_sUnion S hS := by
    classical
    by_cases hne : ∃ n : ℕ, ∃ U ∈ S, U = {x : NatTopScottSpace | (n : WithTop ℕ) ≤ x.val}
    · let m := Nat.find hne
      obtain ⟨U₀, hU₀S, hU₀eq⟩ := Nat.find_spec hne
      refine Or.inr ⟨m, ?_⟩
      ext x
      constructor
      · rintro ⟨U, hUS, hxU⟩
        rcases hS U hUS with hUeq | ⟨n, hUeq⟩
        · rw [hUeq] at hxU
          exact hxU.elim
        · have hmn : m ≤ n := Nat.find_min' hne ⟨U, hUS, hUeq⟩
          rw [hUeq] at hxU
          exact le_trans (WithTop.coe_le_coe.2 hmn) hxU
      · intro hmx
        exact ⟨U₀, hU₀S, hU₀eq.symm ▸ hmx⟩
    · refine Or.inl ?_
      ext x
      simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hUS hxU
      rcases hS U hUS with hUeq | ⟨n, hUeq⟩
      · rw [hUeq] at hxU
        exact hxU
      · exact hne ⟨n, U, hUS, hUeq⟩

/-- `NatTopScottSpace` is nonempty. -/
instance instNonempty : Nonempty NatTopScottSpace := ⟨⟨⊤⟩⟩

/-- Characterisation of open sets in `NatTopScottSpace`. -/
theorem isOpen_iff {U : Set NatTopScottSpace} :
    IsOpen U ↔ U = ∅ ∨ ∃ n : ℕ, U = {x : NatTopScottSpace | (n : WithTop ℕ) ≤ x.val} := Iff.rfl

/-- The specialisation order of `NatTopScottSpace` is `≤` on `WithTop ℕ`. -/
theorem specLE_iff {x y : NatTopScottSpace} : SpecLE x y ↔ x.val ≤ y.val := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    cases hy : y.val with
    | top => exact le_top
    | coe m =>
      cases hx : x.val with
      | top =>
        have hmem : y ∈ {z : NatTopScottSpace | ((m + 1 : ℕ) : WithTop ℕ) ≤ z.val} :=
          h _ (Or.inr ⟨m + 1, rfl⟩) (by simp [hx])
        simp only [mem_ofPred_eq, hy] at hmem
        exact (Nat.not_succ_le_self m (Nat.cast_le.1 hmem)).elim
      | coe k =>
        have hmem : y ∈ {z : NatTopScottSpace | (k : WithTop ℕ) ≤ z.val} :=
          h _ (Or.inr ⟨k, rfl⟩) (by simp [hx])
        simpa [hy] using hmem
  · intro hxy U hU hxU
    rcases hU with rfl | ⟨n, rfl⟩
    · exact hxU.elim
    · exact le_trans hxU hxy

/-- `NatTopScottSpace` is $T_0$. -/
instance instT0Space : T0Space NatTopScottSpace :=
  (t0Space_iff_inseparable NatTopScottSpace).2 fun x y hxy ↦ by
    have h1 : x.val ≤ y.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes)
    have h2 : y.val ≤ x.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes)
    exact NatTopScottSpace.ext (le_antisymm h1 h2)

/-- `NatTopScottSpace` is a $B$-space. -/
instance instBSpace : BSpace NatTopScottSpace where
  exists_open_saturation U hU x hx := by
    rcases hU with rfl | ⟨n, rfl⟩
    · exact hx.elim
    · have hsat : saturation ({⟨(n : WithTop ℕ)⟩} : Set NatTopScottSpace) =
          {z : NatTopScottSpace | (n : WithTop ℕ) ≤ z.val} := by
        ext z
        simp [saturation_singleton_eq, specLE_iff]
      refine ⟨⟨(n : WithTop ℕ)⟩, show (n : WithTop ℕ) ≤ (n : WithTop ℕ) from le_rfl, ?_, ?_⟩
      · rw [hsat]; exact Or.inr ⟨n, rfl⟩
      · rw [hsat]; exact hx

/-- `NatTopScottSpace` is a $d$-space. -/
instance instDSpace : DSpace NatTopScottSpace where
  t0 := inferInstance
  exists_lub_and_mem_closure D hDne _ := by
    classical
    by_cases htop : (⟨⊤⟩ : NatTopScottSpace) ∈ D
    · refine ⟨⟨⊤⟩, ⟨fun d _ ↦ specLE_iff.2 le_top, fun u hu ↦ hu ⟨⊤⟩ htop⟩, subset_closure htop⟩
    · by_cases hbdd : ∃ M : ℕ, ∀ d ∈ D, d.val ≤ (M : WithTop ℕ)
      · obtain ⟨M, hM⟩ := hbdd
        let S : Set ℕ := {k : ℕ | (⟨(k : WithTop ℕ)⟩ : NatTopScottSpace) ∈ D}
        have hSfin : S.Finite := (Set.finite_Iic M).subset fun k hk ↦ by
          have := hM ⟨(k : WithTop ℕ)⟩ hk
          simpa using this
        have hSne : S.Nonempty := by
          obtain ⟨⟨d⟩, hd⟩ := hDne
          cases d with
          | top => exact (htop hd).elim
          | coe k => exact ⟨k, hd⟩
        let m := hSfin.toFinset.max' (hSfin.toFinset_nonempty.2 hSne)
        have hmD : (⟨(m : WithTop ℕ)⟩ : NatTopScottSpace) ∈ D :=
          hSfin.mem_toFinset.1 (Finset.max'_mem _ _)
        refine ⟨⟨(m : WithTop ℕ)⟩, ⟨fun d hd ↦ ?_, fun u hu ↦ hu _ hmD⟩, subset_closure hmD⟩
        cases hdval : d.val with
        | top => exact (htop (NatTopScottSpace.ext hdval ▸ hd)).elim
        | coe k =>
          have hkS : k ∈ S := by
            change (⟨(k : WithTop ℕ)⟩ : NatTopScottSpace) ∈ D
            exact NatTopScottSpace.ext hdval ▸ hd
          rw [specLE_iff, hdval]
          exact WithTop.coe_le_coe.2 (Finset.le_max' _ k (hSfin.mem_toFinset.2 hkS))
      · push Not at hbdd
        refine ⟨⟨⊤⟩, ⟨fun d _ ↦ specLE_iff.2 le_top, fun u hu ↦ ?_⟩, ?_⟩
        · cases huval : u.val with
          | top => exact specLE_iff.2 (huval ▸ le_rfl)
          | coe m =>
            obtain ⟨d, hdD, hdm⟩ := hbdd m
            have hdu : d.val ≤ (m : WithTop ℕ) := by
              have := specLE_iff.1 (hu d hdD)
              simpa [huval] using this
            exact (not_lt_of_ge hdu hdm).elim
        · rw [mem_closure_iff]
          rintro U (rfl | ⟨n, rfl⟩) htopU
          · exact htopU.elim
          · obtain ⟨d, hdD, hdn⟩ := hbdd n
            exact ⟨d, le_of_lt hdn, hdD⟩

/-- `NatTopScottSpace` is Noetherian. -/
instance instNoetherianSpace : NoetherianSpace NatTopScottSpace := by
  rw [noetherianSpace_iff_isCompact]
  intro s
  classical
  by_cases hex : ∃ n : ℕ, (⟨(n : WithTop ℕ)⟩ : NatTopScottSpace) ∈ s
  · let m := Nat.find hex
    have hm : (⟨(m : WithTop ℕ)⟩ : NatTopScottSpace) ∈ s := Nat.find_spec hex
    refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hm)
    rcases hU i with hUi | ⟨n, hUi⟩
    · exact (hUi ▸ hi).elim
    · refine ⟨{i}, fun x hx ↦ mem_biUnion (Finset.mem_singleton_self i) ?_⟩
      rw [hUi] at hi ⊢
      have hi' : (n : WithTop ℕ) ≤ (m : WithTop ℕ) := hi
      change (n : WithTop ℕ) ≤ x.val
      cases hxval : x.val with
      | top => exact le_top
      | coe k =>
        have hmk : m ≤ k := Nat.find_min' hex (NatTopScottSpace.ext hxval ▸ hx)
        exact le_trans hi' (WithTop.coe_le_coe.2 hmk)
  · have hsub : s ⊆ {⟨⊤⟩} := fun x hx ↦ by
      cases hxval : x.val with
      | top => exact NatTopScottSpace.ext hxval
      | coe k => exact (hex ⟨k, NatTopScottSpace.ext hxval ▸ hx⟩).elim
    exact ((finite_singleton _).subset hsub).isCompact

/-- `NatTopScottSpace` is countable. -/
instance instCountable : Countable NatTopScottSpace :=
  Function.Injective.countable (f := NatTopScottSpace.val) fun _ _ h ↦ NatTopScottSpace.ext h

/-- `NatTopScottSpace` is infinite (not finite). -/
theorem not_finite : ¬Finite NatTopScottSpace := by
  rw [not_finite_iff_infinite]
  exact Infinite.of_injective (fun n : ℕ ↦ (⟨(n : WithTop ℕ)⟩ : NatTopScottSpace)) fun _ _ h ↦
    Nat.cast_injective (congrArg val h)

/-- `NatTopScottSpace` is not $T_D$: the top point `{∞}` is not locally closed. -/
theorem not_tdSpace : ¬TDSpace NatTopScottSpace := fun h ↦ by
  obtain ⟨U, F, hU, hF, hEq⟩ := h.isLocallyClosed_singleton ⟨⊤⟩
  have htop : (⟨⊤⟩ : NatTopScottSpace) ∈ U ∩ F := hEq.symm ▸ mem_singleton _
  rcases hU with rfl | ⟨n, rfl⟩
  · exact htop.1
  · have hnU : (⟨(n : WithTop ℕ)⟩ : NatTopScottSpace) ∈
        {x : NatTopScottSpace | (n : WithTop ℕ) ≤ x.val} :=
      show (n : WithTop ℕ) ≤ (n : WithTop ℕ) from le_rfl
    have hnF : (⟨(n : WithTop ℕ)⟩ : NatTopScottSpace) ∈ F :=
      closure_minimal (singleton_subset_iff.2 htop.2) hF (specLE_iff.2 le_top)
    have hmem : (⟨(n : WithTop ℕ)⟩ : NatTopScottSpace) ∈ ({⟨⊤⟩} : Set NatTopScottSpace) :=
      hEq ▸ ⟨hnU, hnF⟩
    have hval : (n : WithTop ℕ) = ⊤ := congrArg val (mem_singleton_iff.1 hmem)
    exact WithTop.coe_ne_top hval

/-- `NatTopScottSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete NatTopScottSpace := fun _ ↦
  not_tdSpace tdSpace_of_alexandrovDiscrete

/-- `NatTopScottSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space NatTopScottSpace := fun _ ↦
  not_tdSpace tdSpace_of_t1Space

/-- `NatTopScottSpace` is a $C$-space. -/
instance instCSpace : CSpace NatTopScottSpace := cSpace_of_bSpace

/-- `NatTopScottSpace` is sober. -/
instance instSoberSpace : SoberSpace NatTopScottSpace := soberSpace_of_cSpace_of_dSpace

/-- `NatTopScottSpace` is well-filtered. -/
instance instWellFilteredSpace : WellFilteredSpace NatTopScottSpace :=
  wellFilteredSpace_of_soberSpace

/-- `NatTopScottSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace NatTopScottSpace :=
  scottTopologySpace_of_cSpace_of_dSpace

/-- `NatTopScottSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace NatTopScottSpace :=
  locallyCompactSpace_of_cSpace

/-- `NatTopScottSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace NatTopScottSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `NatTopScottSpace` has a basis of compact open sets. -/
instance instPrespectralSpace : PrespectralSpace NatTopScottSpace := prespectralSpace_of_bSpace

/-- `NatTopScottSpace` is coherent. -/
instance instCoherentSpace : CoherentSpace NatTopScottSpace := coherentSpace_of_noetherianSpace

/-- `NatTopScottSpace` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology NatTopScottSpace :=
  secondCountableTopology_of_countable_of_cSpace

/-- `NatTopScottSpace` is a Baire space. -/
instance instBaireSpace : BaireSpace NatTopScottSpace := baireSpace_of_locallyCompact_of_sober

/-- `NatTopScottSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace NatTopScottSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `NatTopScottSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space NatTopScottSpace := not_t2Space_of_not_t1Space not_t1Space

/-- `NatTopScottSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace NatTopScottSpace := by
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_)
    (show IsOpen {x : NatTopScottSpace | (1 : WithTop ℕ) ≤ x.val} from Or.inr ⟨1, rfl⟩)
    (show (⟨⊤⟩ : NatTopScottSpace) ∈ {x | (1 : WithTop ℕ) ≤ x.val} from
      show (1 : WithTop ℕ) ≤ ⊤ from le_top) ?_
  · rcases hC.2 with rfl | ⟨n, rfl⟩
    · exact Or.inl rfl
    · right
      have htop : (⟨⊤⟩ : NatTopScottSpace) ∈ {x : NatTopScottSpace | (n : WithTop ℕ) ≤ x.val} :=
        show (n : WithTop ℕ) ≤ ⊤ from le_top
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦
        hC.1.closure_subset_iff.2 (singleton_subset_iff.2 htop) (specLE_iff.2 le_top)⟩
  · intro hEq
    have : (⟨(0 : WithTop ℕ)⟩ : NatTopScottSpace) ∈
        ({x : NatTopScottSpace | (1 : WithTop ℕ) ≤ x.val} : Set NatTopScottSpace) := by
      rw [hEq]; trivial
    simp at this

end NatTopScottSpace

/-! ### 3. `RealScottSpace` -/

/-- `ℝ` with the upper-ray Scott topology: open sets are `∅`, `univ`, and `{x | a < x}`. -/
@[ext]
structure RealScottSpace : Type where
  /-- The underlying real number. -/
  val : ℝ

namespace RealScottSpace

instance : TopologicalSpace RealScottSpace where
  IsOpen U := U = ∅ ∨ U = univ ∨ ∃ a : ℝ, U = {x : RealScottSpace | a < x.val}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | ⟨a, rfl⟩
    · exact Or.inl (empty_inter t)
    · simpa [univ_inter] using ht
    · rcases ht with rfl | rfl | ⟨b, rfl⟩
      · exact Or.inl (inter_empty _)
      · simpa [inter_univ] using Or.inr (Or.inr ⟨a, rfl⟩)
      · refine Or.inr (Or.inr ⟨max a b, ?_⟩)
        ext x
        simp [max_lt_iff]
  isOpen_sUnion S hS := by
    by_cases huniv : univ ∈ S
    · exact Or.inr (Or.inl (univ_subset_iff.1 (subset_sUnion_of_mem huniv)))
    · let A : Set ℝ := {a : ℝ | {x : RealScottSpace | a < x.val} ∈ S}
      by_cases hAne : A.Nonempty
      · by_cases hbdd : BddBelow A
        · refine Or.inr (Or.inr ⟨sInf A, ?_⟩)
          ext x
          constructor
          · rintro ⟨U, hUS, hxU⟩
            rcases hS U hUS with rfl | rfl | ⟨a, rfl⟩
            · exact hxU.elim
            · exact (huniv hUS).elim
            · exact lt_of_le_of_lt (csInf_le hbdd hUS) hxU
          · intro hlt
            obtain ⟨a, haA, hax⟩ := (csInf_lt_iff hbdd hAne).1 hlt
            exact ⟨{z | a < z.val}, haA, hax⟩
        · refine Or.inr (Or.inl ?_)
          ext x
          simp only [mem_sUnion, mem_univ, iff_true]
          have : ¬ (∀ a ∈ A, x.val ≤ a) := fun h ↦ hbdd ⟨x.val, h⟩
          push Not at this
          obtain ⟨a, haA, hax⟩ := this
          exact ⟨{z | a < z.val}, haA, hax⟩
      · refine Or.inl ?_
        ext x
        simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro U hUS hxU
        rcases hS U hUS with rfl | rfl | ⟨a, rfl⟩
        · exact hxU
        · exact huniv hUS
        · exact hAne ⟨a, hUS⟩

/-- `RealScottSpace` is nonempty. -/
instance instNonempty : Nonempty RealScottSpace := ⟨⟨0⟩⟩

/-- Characterisation of open sets in `RealScottSpace`. -/
theorem isOpen_iff {U : Set RealScottSpace} :
    IsOpen U ↔ U = ∅ ∨ U = univ ∨ ∃ a : ℝ, U = {x : RealScottSpace | a < x.val} := Iff.rfl

/-- The specialisation order of `RealScottSpace` is `≤` on `ℝ`. -/
theorem specLE_iff {x y : RealScottSpace} : SpecLE x y ↔ x.val ≤ y.val := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ {z : RealScottSpace | y.val < z.val} :=
      h _ (Or.inr (Or.inr ⟨y.val, rfl⟩)) hlt
    exact lt_irrefl y.val hmem
  · intro hxy U hU hxU
    rcases hU with rfl | rfl | ⟨a, rfl⟩
    · exact hxU.elim
    · trivial
    · exact lt_of_lt_of_le hxU hxy

/-- `RealScottSpace` is $T_0$. -/
instance instT0Space : T0Space RealScottSpace :=
  (t0Space_iff_inseparable RealScottSpace).2 fun x y hxy ↦ by
    have h1 : x.val ≤ y.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes)
    have h2 : y.val ≤ x.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes)
    exact RealScottSpace.ext (le_antisymm h1 h2)

/-- `RealScottSpace` is a $C$-space. -/
instance instCSpace : CSpace RealScottSpace where
  exists_mem_interior_saturation U hU x hx := by
    rcases hU with rfl | rfl | ⟨a, rfl⟩
    · exact hx.elim
    · refine ⟨⟨x.val - 1⟩, trivial, mem_interior.2 ⟨{z | x.val - 1 < z.val}, ?_,
        Or.inr (Or.inr ⟨x.val - 1, rfl⟩), by change x.val - 1 < x.val; linarith⟩⟩
      intro z hz
      rw [saturation_singleton_eq]
      exact specLE_iff.2 (le_of_lt hz)
    · have hax : a < x.val := hx
      refine ⟨⟨(a + x.val) / 2⟩, by change a < (a + x.val) / 2; linarith,
        mem_interior.2 ⟨{z | (a + x.val) / 2 < z.val}, ?_,
          Or.inr (Or.inr ⟨(a + x.val) / 2, rfl⟩), by change (a + x.val) / 2 < x.val; linarith⟩⟩
      intro z hz
      rw [saturation_singleton_eq]
      exact specLE_iff.2 (le_of_lt hz)

/-- `RealScottSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace RealScottSpace where
  isOpen_iff_isScottOpenSpec U := by
    constructor
    · intro hU
      refine ⟨IsOpen.isSaturated hU, fun D hDne _ s hs hsU ↦ ?_⟩
      rcases hU with rfl | rfl | ⟨a, rfl⟩
      · exact hsU.elim
      · obtain ⟨d, hd⟩ := hDne
        exact ⟨d, hd, trivial⟩
      · by_contra hno
        rw [Set.not_nonempty_iff_eq_empty] at hno
        have hub : ∀ d ∈ D, SpecLE d ⟨a⟩ := fun d hd ↦ by
          rw [specLE_iff]
          by_contra hlt
          push Not at hlt
          exact eq_empty_iff_forall_notMem.1 hno d ⟨hd, hlt⟩
        have hsa : s.val ≤ a := specLE_iff.1 (hs.2 ⟨a⟩ hub)
        exact not_lt_of_ge hsa hsU
    · rintro ⟨hsat, hdir⟩
      by_cases hne : U.Nonempty
      · let A : Set ℝ := RealScottSpace.val '' U
        have hAne : A.Nonempty := hne.image _
        by_cases hbdd : BddBelow A
        · let a := sInf A
          have ha_not : (⟨a⟩ : RealScottSpace) ∉ U := by
            intro haU
            let D : Set RealScottSpace := {z | z.val < a}
            have hDne : D.Nonempty := ⟨⟨a - 1⟩, by change a - 1 < a; linarith⟩
            have hDdir : DirectedOn SpecLE D := fun x hx y hy ↦
              ⟨⟨max x.val y.val⟩, max_lt (show x.val < a from hx) (show y.val < a from hy),
                specLE_iff.2 (le_max_left _ _), specLE_iff.2 (le_max_right _ _)⟩
            have hDlub : IsSpecLUB D ⟨a⟩ :=
              ⟨fun d hd ↦ specLE_iff.2 (le_of_lt hd), fun u hu ↦ by
                rw [specLE_iff]
                by_contra hlt
                push Not at hlt
                have hmem : (⟨(u.val + a) / 2⟩ : RealScottSpace) ∈ D := by
                  change (u.val + a) / 2 < a; linarith
                have := specLE_iff.1 (hu _ hmem)
                linarith⟩
            obtain ⟨d, hdD, hdU⟩ := hdir D hDne hDdir ⟨a⟩ hDlub haU
            exact not_lt_of_ge (csInf_le hbdd ⟨d, hdU, rfl⟩) hdD
          refine Or.inr (Or.inr ⟨a, ?_⟩)
          ext x
          constructor
          · intro hxU
            have hle : a ≤ x.val := csInf_le hbdd ⟨x, hxU, rfl⟩
            exact lt_of_le_of_ne hle fun hEq ↦ ha_not (RealScottSpace.ext hEq ▸ hxU)
          · intro hax
            obtain ⟨r, ⟨y, hyU, rfl⟩, hry⟩ := (csInf_lt_iff hbdd hAne).1 hax
            exact isSaturated_iff_forall_specLE.1 hsat y hyU x (specLE_iff.2 (le_of_lt hry))
        · refine Or.inr (Or.inl ?_)
          ext x
          simp only [mem_univ, iff_true]
          have : ¬ (∀ r ∈ A, x.val ≤ r) := fun h ↦ hbdd ⟨x.val, h⟩
          push Not at this
          obtain ⟨r, ⟨y, hyU, rfl⟩, hyx⟩ := this
          exact isSaturated_iff_forall_specLE.1 hsat y hyU x (specLE_iff.2 (le_of_lt hyx))
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)

/-- Every nonempty compact subset of `RealScottSpace` has a minimum element. -/
private theorem exists_min_of_isCompact {K : Set RealScottSpace} (hK : IsCompact K)
    (hKne : K.Nonempty) : ∃ m ∈ K, ∀ x ∈ K, m.val ≤ x.val := by
  by_contra hno
  push Not at hno
  have hcov : K ⊆ ⋃ y ∈ K, {z : RealScottSpace | y.val < z.val} := fun x hx ↦ by
    obtain ⟨y, hyK, hyx⟩ := hno x hx
    exact mem_iUnion₂.2 ⟨y, hyK, hyx⟩
  obtain ⟨F, hFK, hFfin, hFcov⟩ :=
    hK.elim_finite_subcover_image (fun y _ ↦ Or.inr (Or.inr ⟨y.val, rfl⟩)) hcov
  have hFne : F.Nonempty := by
    obtain ⟨x, hxK⟩ := hKne
    obtain ⟨y, hyF, _⟩ := mem_iUnion₂.1 (hFcov hxK)
    exact ⟨y, hyF⟩
  let m := (hFfin.image RealScottSpace.val).toFinset.min'
    ((hFfin.image RealScottSpace.val).toFinset_nonempty.2 (hFne.image _))
  have hm_mem : m ∈ RealScottSpace.val '' F :=
    (hFfin.image RealScottSpace.val).mem_toFinset.1 (Finset.min'_mem _ _)
  obtain ⟨y₀, hy₀F, hy₀eq⟩ := hm_mem
  obtain ⟨y₁, hy₁F, hy₁lt⟩ := mem_iUnion₂.1 (hFcov (hFK hy₀F))
  have hle : m ≤ y₁.val :=
    Finset.min'_le _ y₁.val ((hFfin.image RealScottSpace.val).mem_toFinset.2 ⟨y₁, hy₁F, rfl⟩)
  rw [← hy₀eq] at hle
  exact not_lt_of_ge hle hy₁lt

/-- `RealScottSpace` is coherent. -/
instance instCoherentSpace : CoherentSpace RealScottSpace where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    by_cases hne : (K₁ ∩ K₂).Nonempty
    · obtain ⟨m₁, hm₁, hmin₁⟩ := exists_min_of_isCompact hK₁ (hne.mono inter_subset_left)
      obtain ⟨m₂, hm₂, hmin₂⟩ := exists_min_of_isCompact hK₂ (hne.mono inter_subset_right)
      have hEq : K₁ ∩ K₂ = saturation ({⟨max m₁.val m₂.val⟩} : Set RealScottSpace) := by
        ext x
        simp only [mem_inter_iff, saturation_singleton_eq, mem_ofPred_eq, specLE_iff]
        constructor
        · rintro ⟨hx₁, hx₂⟩
          exact max_le (hmin₁ x hx₁) (hmin₂ x hx₂)
        · intro hmax
          exact ⟨isSaturated_iff_forall_specLE.1 hS₁ m₁ hm₁ x
              (specLE_iff.2 (le_of_max_le_left hmax)),
            isSaturated_iff_forall_specLE.1 hS₂ m₂ hm₂ x
              (specLE_iff.2 (le_of_max_le_right hmax))⟩
      rw [hEq]
      exact isCompact_saturation_singleton _
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact isCompact_empty

/-- `RealScottSpace` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology RealScottSpace := by
  let ℬ : Set (Set RealScottSpace) := range fun q : ℚ ↦ {z : RealScottSpace | (q : ℝ) < z.val}
  have hℬbasis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦ ?_
    · rintro _ ⟨q, rfl⟩
      exact Or.inr (Or.inr ⟨(q : ℝ), rfl⟩)
    · rcases hU with rfl | rfl | ⟨a, rfl⟩
      · exact hx.elim
      · obtain ⟨q, hq⟩ := exists_rat_lt x.val
        exact ⟨{z | (q : ℝ) < z.val}, ⟨q, rfl⟩, hq, subset_univ _⟩
      · obtain ⟨q, haq, hqx⟩ := exists_rat_btwn (show a < x.val from hx)
        exact ⟨{z | (q : ℝ) < z.val}, ⟨q, rfl⟩, hqx, fun z hz ↦ lt_trans haq hz⟩
  exact ⟨⟨ℬ, countable_range _, hℬbasis.eq_generateFrom⟩⟩

/-- `RealScottSpace` is not a $d$-space. -/
theorem not_dSpace : ¬DSpace RealScottSpace := fun h ↦ by
  have hdir : DirectedOn SpecLE (univ : Set RealScottSpace) := fun x _ y _ ↦
    ⟨⟨max x.val y.val⟩, trivial, specLE_iff.2 (le_max_left _ _), specLE_iff.2 (le_max_right _ _)⟩
  obtain ⟨s, hs, _⟩ := h.exists_lub_and_mem_closure univ ⟨⟨0⟩, trivial⟩ hdir
  have hle : s.val + 1 ≤ s.val := specLE_iff.1 (hs.1 ⟨s.val + 1⟩ trivial)
  linarith

/-- `RealScottSpace` is not a $B$-space. -/
theorem not_bSpace : ¬BSpace RealScottSpace := fun h ↦ by
  obtain ⟨y, _, hopen, _⟩ := h.exists_open_saturation univ isOpen_univ ⟨0⟩ trivial
  have hsat : saturation ({y} : Set RealScottSpace) = {z | y.val ≤ z.val} := by
    ext z; simp [saturation_singleton_eq, specLE_iff]
  rw [hsat] at hopen
  rcases hopen with hEq | hEq | ⟨a, hEq⟩
  · have : y ∈ (∅ : Set RealScottSpace) := hEq ▸ show y.val ≤ y.val from le_rfl
    exact this
  · have : (⟨y.val - 1⟩ : RealScottSpace) ∈ {z : RealScottSpace | y.val ≤ z.val} := by
      rw [hEq]; trivial
    change y.val ≤ y.val - 1 at this
    linarith
  · have hay : a < y.val := by
      have : y ∈ {z : RealScottSpace | a < z.val} := hEq ▸ show y.val ≤ y.val from le_rfl
      exact this
    have hmem : (⟨(a + y.val) / 2⟩ : RealScottSpace) ∈ {z : RealScottSpace | y.val ≤ z.val} := by
      rw [hEq]
      change a < (a + y.val) / 2
      linarith
    change y.val ≤ (a + y.val) / 2 at hmem
    linarith

/-- `RealScottSpace` does not have a basis of compact open sets (`¬PrespectralSpace`). -/
theorem not_prespectralSpace : ¬PrespectralSpace RealScottSpace := fun h ↦ by
  obtain ⟨K, ⟨hKopen, hKcomp⟩, h0K, _⟩ :=
    h.isTopologicalBasis.exists_subset_of_mem_open (show (⟨0⟩ : RealScottSpace) ∈ univ from trivial)
      isOpen_univ
  obtain ⟨m, hmK, hmin⟩ := exists_min_of_isCompact hKcomp ⟨⟨0⟩, h0K⟩
  rcases hKopen with rfl | rfl | ⟨a, rfl⟩
  · exact hmK
  · have := hmin ⟨m.val - 1⟩ trivial
    change m.val ≤ m.val - 1 at this
    linarith
  · have hm' : (⟨(a + m.val) / 2⟩ : RealScottSpace) ∈ {z : RealScottSpace | a < z.val} := by
      change a < (a + m.val) / 2
      linarith [show a < m.val from hmK]
    have := hmin _ hm'
    change m.val ≤ (a + m.val) / 2 at this
    linarith [show a < m.val from hmK]

/-- `RealScottSpace` is not compact. -/
theorem not_compactSpace : ¬CompactSpace RealScottSpace := fun h ↦ by
  obtain ⟨m, _, hmin⟩ := exists_min_of_isCompact h.isCompact_univ ⟨⟨0⟩, trivial⟩
  have := hmin ⟨m.val - 1⟩ trivial
  change m.val ≤ m.val - 1 at this
  linarith

/-- `RealScottSpace` is not $T_D$. -/
theorem not_tdSpace : ¬TDSpace RealScottSpace := fun _ ↦
  have : AlexandrovDiscrete RealScottSpace := alexandrovDiscrete_of_tdSpace_of_cSpace
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `RealScottSpace` is uncountable. -/
theorem not_countable : ¬Countable RealScottSpace := fun _ ↦ by
  have hR : Countable ℝ :=
    Function.Injective.countable (f := fun r : ℝ ↦ (⟨r⟩ : RealScottSpace)) fun _ _ heq ↦
      congrArg val heq
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2 hR)

/-- `RealScottSpace` is not a Baire space. -/
theorem not_baireSpace : ¬BaireSpace RealScottSpace := fun hb ↦ by
  let f : ℕ → Set RealScottSpace := fun n ↦ {x | (n : ℝ) < x.val}
  have hopen : ∀ n, IsOpen (f n) := fun n ↦ Or.inr (Or.inr ⟨(n : ℝ), rfl⟩)
  have hdense : ∀ n, Dense (f n) := fun n ↦ by
    rw [dense_iff_inter_open]
    rintro U (rfl | rfl | ⟨a, rfl⟩) hUne
    · exact (hUne.ne_empty rfl).elim
    · exact ⟨⟨(n : ℝ) + 1⟩, trivial, by change (n : ℝ) < (n : ℝ) + 1; linarith⟩
    · exact ⟨⟨max a (n : ℝ) + 1⟩,
        by change a < max a (n : ℝ) + 1; linarith [le_max_left a (n : ℝ)],
        by change (n : ℝ) < max a (n : ℝ) + 1; linarith [le_max_right a (n : ℝ)]⟩
  have hinter : (⋂ n, f n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, f]
    obtain ⟨n, hn⟩ := exists_nat_gt x.val
    exact ⟨n, not_lt_of_ge (le_of_lt hn)⟩
  have hd := hb.baire_property f hopen hdense
  rw [hinter] at hd
  have : (⟨0⟩ : RealScottSpace) ∈ closure (∅ : Set RealScottSpace) := hd ⟨0⟩
  simp at this

/-- `RealScottSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space RealScottSpace := fun _ ↦ not_tdSpace tdSpace_of_t1Space

/-- `RealScottSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace RealScottSpace :=
  locallyCompactSpace_of_cSpace

/-- `RealScottSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace RealScottSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `RealScottSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete RealScottSpace := fun _ ↦
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `RealScottSpace` is not well-filtered. -/
theorem not_wellFilteredSpace : ¬WellFilteredSpace RealScottSpace := fun _ ↦
  not_dSpace dSpace_of_wellFilteredSpace

/-- `RealScottSpace` is not sober. -/
theorem not_soberSpace : ¬SoberSpace RealScottSpace := fun _ ↦
  not_wellFilteredSpace wellFilteredSpace_of_soberSpace

/-- `RealScottSpace` is not Noetherian. -/
theorem not_noetherianSpace : ¬NoetherianSpace RealScottSpace := fun _ ↦
  not_compactSpace inferInstance

/-- `RealScottSpace` is not finite. -/
theorem not_finite : ¬Finite RealScottSpace := fun _ ↦ not_countable inferInstance

/-- `RealScottSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace RealScottSpace := fun _ ↦
  not_prespectralSpace prespectralSpace_of_zeroDimensional_of_locallyCompact

/-- `RealScottSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace RealScottSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `RealScottSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space RealScottSpace := not_t2Space_of_not_t1Space not_t1Space

end RealScottSpace

/-! ### 4. `UnitIntervalScottSpace` -/

/-- The unit interval `[0, 1]` with the upper-ray Scott topology: open sets are `∅`, `univ`, and
`{x | a < x}`. -/
@[ext]
structure UnitIntervalScottSpace : Type where
  /-- The underlying point of `[0, 1]`. -/
  val : Set.Icc (0 : ℝ) 1

namespace UnitIntervalScottSpace

instance : TopologicalSpace UnitIntervalScottSpace where
  IsOpen U := U = ∅ ∨ U = univ ∨ ∃ a : ℝ, U = {x : UnitIntervalScottSpace | a < x.val.val}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | ⟨a, rfl⟩
    · exact Or.inl (empty_inter t)
    · simpa [univ_inter] using ht
    · rcases ht with rfl | rfl | ⟨b, rfl⟩
      · exact Or.inl (inter_empty _)
      · simpa [inter_univ] using Or.inr (Or.inr ⟨a, rfl⟩)
      · refine Or.inr (Or.inr ⟨max a b, ?_⟩)
        ext x
        simp [max_lt_iff]
  isOpen_sUnion S hS := by
    by_cases huniv : univ ∈ S
    · exact Or.inr (Or.inl (univ_subset_iff.1 (subset_sUnion_of_mem huniv)))
    · let A : Set ℝ := {a : ℝ | {x : UnitIntervalScottSpace | a < x.val.val} ∈ S}
      by_cases hAne : A.Nonempty
      · by_cases hbdd : BddBelow A
        · refine Or.inr (Or.inr ⟨sInf A, ?_⟩)
          ext x
          constructor
          · rintro ⟨U, hUS, hxU⟩
            rcases hS U hUS with rfl | rfl | ⟨a, rfl⟩
            · exact hxU.elim
            · exact (huniv hUS).elim
            · exact lt_of_le_of_lt (csInf_le hbdd hUS) hxU
          · intro hlt
            obtain ⟨a, haA, hax⟩ := (csInf_lt_iff hbdd hAne).1 hlt
            exact ⟨{z | a < z.val.val}, haA, hax⟩
        · refine Or.inr (Or.inl ?_)
          ext x
          simp only [mem_sUnion, mem_univ, iff_true]
          have : ¬ (∀ a ∈ A, x.val.val ≤ a) := fun h ↦ hbdd ⟨x.val.val, h⟩
          push Not at this
          obtain ⟨a, haA, hax⟩ := this
          exact ⟨{z | a < z.val.val}, haA, hax⟩
      · refine Or.inl ?_
        ext x
        simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro U hUS hxU
        rcases hS U hUS with rfl | rfl | ⟨a, rfl⟩
        · exact hxU
        · exact huniv hUS
        · exact hAne ⟨a, hUS⟩

/-- The bottom point `0` of `UnitIntervalScottSpace`. -/
def zero : UnitIntervalScottSpace := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-- The top point `1` of `UnitIntervalScottSpace`. -/
def one : UnitIntervalScottSpace := ⟨⟨1, zero_le_one, le_rfl⟩⟩

/-- `UnitIntervalScottSpace` is nonempty. -/
instance instNonempty : Nonempty UnitIntervalScottSpace := ⟨zero⟩

/-- Characterisation of open sets in `UnitIntervalScottSpace`. -/
theorem isOpen_iff {U : Set UnitIntervalScottSpace} :
    IsOpen U ↔ U = ∅ ∨ U = univ ∨ ∃ a : ℝ, U = {x : UnitIntervalScottSpace | a < x.val.val} :=
  Iff.rfl

/-- The specialisation order of `UnitIntervalScottSpace` is `≤` on `[0, 1]`. -/
theorem specLE_iff {x y : UnitIntervalScottSpace} : SpecLE x y ↔ x.val.val ≤ y.val.val := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ {z : UnitIntervalScottSpace | y.val.val < z.val.val} :=
      h _ (Or.inr (Or.inr ⟨y.val.val, rfl⟩)) hlt
    exact lt_irrefl y.val.val hmem
  · intro hxy U hU hxU
    rcases hU with rfl | rfl | ⟨a, rfl⟩
    · exact hxU.elim
    · trivial
    · exact lt_of_lt_of_le hxU hxy

/-- `UnitIntervalScottSpace` is $T_0$. -/
instance instT0Space : T0Space UnitIntervalScottSpace :=
  (t0Space_iff_inseparable UnitIntervalScottSpace).2 fun x y hxy ↦ by
    have h1 : x.val.val ≤ y.val.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes)
    have h2 : y.val.val ≤ x.val.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes)
    exact UnitIntervalScottSpace.ext (Subtype.ext (le_antisymm h1 h2))

/-- `UnitIntervalScottSpace` is a $C$-space. -/
instance instCSpace : CSpace UnitIntervalScottSpace where
  exists_mem_interior_saturation U hU x hx := by
    have hsat0 : saturation ({zero} : Set UnitIntervalScottSpace) = univ := by
      ext z
      simp only [saturation_singleton_eq, mem_ofPred_eq, specLE_iff, mem_univ, iff_true]
      exact z.val.property.1
    rcases hU with rfl | rfl | ⟨a, rfl⟩
    · exact hx.elim
    · exact ⟨zero, trivial, by rw [hsat0, interior_univ]; trivial⟩
    · by_cases ha0 : a < 0
      · exact ⟨zero, ha0, by rw [hsat0, interior_univ]; trivial⟩
      · push Not at ha0
        have hax : a < x.val.val := hx
        let y : UnitIntervalScottSpace :=
          ⟨⟨(a + x.val.val) / 2, by linarith, by linarith [x.val.property.2]⟩⟩
        refine ⟨y, by change a < (a + x.val.val) / 2; linarith,
          mem_interior.2 ⟨{z | y.val.val < z.val.val}, ?_,
            Or.inr (Or.inr ⟨y.val.val, rfl⟩), by change (a + x.val.val) / 2 < x.val.val; linarith⟩⟩
        intro z hz
        rw [saturation_singleton_eq]
        exact specLE_iff.2 (le_of_lt hz)

/-- `UnitIntervalScottSpace` is a $d$-space. -/
instance instDSpace : DSpace UnitIntervalScottSpace where
  t0 := inferInstance
  exists_lub_and_mem_closure D hDne _ := by
    let A : Set ℝ := (fun x : UnitIntervalScottSpace ↦ x.val.val) '' D
    have hAne : A.Nonempty := hDne.image _
    have hAbdd : BddAbove A := ⟨1, by rintro _ ⟨d, _, rfl⟩; exact d.val.property.2⟩
    have hs0 : 0 ≤ sSup A := by
      obtain ⟨d, hd⟩ := hDne
      exact le_trans d.val.property.1 (le_csSup hAbdd ⟨d, hd, rfl⟩)
    have hs1 : sSup A ≤ 1 := csSup_le hAne (by rintro _ ⟨d, _, rfl⟩; exact d.val.property.2)
    let s : UnitIntervalScottSpace := ⟨⟨sSup A, hs0, hs1⟩⟩
    refine ⟨s, ⟨fun d hd ↦ specLE_iff.2 (le_csSup hAbdd ⟨d, hd, rfl⟩),
      fun u hu ↦ specLE_iff.2 (csSup_le hAne fun r hr ↦ ?_)⟩, ?_⟩
    · obtain ⟨d, hd, rfl⟩ := hr
      exact specLE_iff.1 (hu d hd)
    · rw [mem_closure_iff]
      rintro U (rfl | rfl | ⟨a, rfl⟩) hsU
      · exact hsU.elim
      · obtain ⟨d, hd⟩ := hDne
        exact ⟨d, trivial, hd⟩
      · obtain ⟨r, ⟨d, hd, rfl⟩, har⟩ := (lt_csSup_iff hAbdd hAne).1 hsU
        exact ⟨d, har, hd⟩

/-- `UnitIntervalScottSpace` is compact. -/
instance instCompactSpace : CompactSpace UnitIntervalScottSpace where
  isCompact_univ := by
    have hsat0 : saturation ({zero} : Set UnitIntervalScottSpace) = univ := by
      ext z
      simp only [saturation_singleton_eq, mem_ofPred_eq, specLE_iff, mem_univ, iff_true]
      exact z.val.property.1
    rw [← hsat0]
    exact isCompact_saturation_singleton zero

/-- Every nonempty compact subset of `UnitIntervalScottSpace` has a minimum element. -/
private theorem exists_min_of_isCompact {K : Set UnitIntervalScottSpace} (hK : IsCompact K)
    (hKne : K.Nonempty) : ∃ m ∈ K, ∀ x ∈ K, m.val.val ≤ x.val.val := by
  by_contra hno
  push Not at hno
  have hcov : K ⊆ ⋃ y ∈ K, {z : UnitIntervalScottSpace | y.val.val < z.val.val} := fun x hx ↦ by
    obtain ⟨y, hyK, hyx⟩ := hno x hx
    exact mem_iUnion₂.2 ⟨y, hyK, hyx⟩
  obtain ⟨F, hFK, hFfin, hFcov⟩ :=
    hK.elim_finite_subcover_image (fun y _ ↦ Or.inr (Or.inr ⟨y.val.val, rfl⟩)) hcov
  have hFne : F.Nonempty := by
    obtain ⟨x, hxK⟩ := hKne
    obtain ⟨y, hyF, _⟩ := mem_iUnion₂.1 (hFcov hxK)
    exact ⟨y, hyF⟩
  let toR : UnitIntervalScottSpace → ℝ := fun x ↦ x.val.val
  let m := (hFfin.image toR).toFinset.min' ((hFfin.image toR).toFinset_nonempty.2 (hFne.image _))
  have hm_mem : m ∈ toR '' F := (hFfin.image toR).mem_toFinset.1 (Finset.min'_mem _ _)
  obtain ⟨y₀, hy₀F, hy₀eq⟩ := hm_mem
  obtain ⟨y₁, hy₁F, hy₁lt⟩ := mem_iUnion₂.1 (hFcov (hFK hy₀F))
  have hle : m ≤ y₁.val.val :=
    Finset.min'_le _ y₁.val.val ((hFfin.image toR).mem_toFinset.2 ⟨y₁, hy₁F, rfl⟩)
  rw [← hy₀eq] at hle
  exact not_lt_of_ge hle hy₁lt

/-- `UnitIntervalScottSpace` is coherent. -/
instance instCoherentSpace : CoherentSpace UnitIntervalScottSpace where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    by_cases hne : (K₁ ∩ K₂).Nonempty
    · obtain ⟨m₁, hm₁, hmin₁⟩ := exists_min_of_isCompact hK₁ (hne.mono inter_subset_left)
      obtain ⟨m₂, hm₂, hmin₂⟩ := exists_min_of_isCompact hK₂ (hne.mono inter_subset_right)
      let m : UnitIntervalScottSpace :=
        ⟨⟨max m₁.val.val m₂.val.val, le_max_of_le_left m₁.val.property.1,
          max_le m₁.val.property.2 m₂.val.property.2⟩⟩
      have hEq : K₁ ∩ K₂ = saturation ({m} : Set UnitIntervalScottSpace) := by
        ext x
        simp only [mem_inter_iff, saturation_singleton_eq, mem_ofPred_eq, specLE_iff]
        constructor
        · rintro ⟨hx₁, hx₂⟩
          exact max_le (hmin₁ x hx₁) (hmin₂ x hx₂)
        · intro hmax
          exact ⟨isSaturated_iff_forall_specLE.1 hS₁ m₁ hm₁ x
              (specLE_iff.2 (le_of_max_le_left hmax)),
            isSaturated_iff_forall_specLE.1 hS₂ m₂ hm₂ x
              (specLE_iff.2 (le_of_max_le_right hmax))⟩
      rw [hEq]
      exact isCompact_saturation_singleton m
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact isCompact_empty

/-- `UnitIntervalScottSpace` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology UnitIntervalScottSpace := by
  let ℬ : Set (Set UnitIntervalScottSpace) :=
    range fun q : ℚ ↦ {z : UnitIntervalScottSpace | (q : ℝ) < z.val.val}
  have hℬbasis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦ ?_
    · rintro _ ⟨q, rfl⟩
      exact Or.inr (Or.inr ⟨(q : ℝ), rfl⟩)
    · rcases hU with rfl | rfl | ⟨a, rfl⟩
      · exact hx.elim
      · obtain ⟨q, hq⟩ := exists_rat_lt x.val.val
        exact ⟨{z | (q : ℝ) < z.val.val}, ⟨q, rfl⟩, hq, subset_univ _⟩
      · obtain ⟨q, haq, hqx⟩ := exists_rat_btwn (show a < x.val.val from hx)
        exact ⟨{z | (q : ℝ) < z.val.val}, ⟨q, rfl⟩, hqx, fun z hz ↦ lt_trans haq hz⟩
  exact ⟨⟨ℬ, countable_range _, hℬbasis.eq_generateFrom⟩⟩

/-- `UnitIntervalScottSpace` is not a $B$-space. -/
theorem not_bSpace : ¬BSpace UnitIntervalScottSpace := fun h ↦ by
  let U : Set UnitIntervalScottSpace := {z | (0 : ℝ) < z.val.val}
  obtain ⟨y, hyU, hopen, _⟩ :=
    h.exists_open_saturation U (Or.inr (Or.inr ⟨0, rfl⟩)) one (show (0 : ℝ) < 1 from zero_lt_one)
  have hy0 : (0 : ℝ) < y.val.val := hyU
  have hsat : saturation ({y} : Set UnitIntervalScottSpace) = {z | y.val.val ≤ z.val.val} := by
    ext z; simp [saturation_singleton_eq, specLE_iff]
  rw [hsat] at hopen
  rcases hopen with hEq | hEq | ⟨a, hEq⟩
  · have : y ∈ (∅ : Set UnitIntervalScottSpace) := hEq ▸ show y.val.val ≤ y.val.val from le_rfl
    exact this
  · have : zero ∈ {z : UnitIntervalScottSpace | y.val.val ≤ z.val.val} := by
      rw [hEq]; trivial
    exact not_lt_of_ge this hy0
  · have ha0 : 0 ≤ a := by
      by_contra hlt
      push Not at hlt
      have : zero ∈ {z : UnitIntervalScottSpace | y.val.val ≤ z.val.val} := by
        rw [hEq]; exact hlt
      exact not_lt_of_ge this hy0
    have hay : a < y.val.val := by
      have : y ∈ {z : UnitIntervalScottSpace | a < z.val.val} :=
        hEq ▸ show y.val.val ≤ y.val.val from le_rfl
      exact this
    let w : UnitIntervalScottSpace :=
      ⟨⟨(a + y.val.val) / 2, by linarith, by linarith [y.val.property.2]⟩⟩
    have hmem : w ∈ {z : UnitIntervalScottSpace | y.val.val ≤ z.val.val} := by
      rw [hEq]
      change a < (a + y.val.val) / 2
      linarith
    change y.val.val ≤ (a + y.val.val) / 2 at hmem
    linarith

/-- `UnitIntervalScottSpace` does not have a basis of compact open sets (`¬PrespectralSpace`). -/
theorem not_prespectralSpace : ¬PrespectralSpace UnitIntervalScottSpace := fun h ↦ by
  let U : Set UnitIntervalScottSpace := {z | (0 : ℝ) < z.val.val}
  obtain ⟨K, ⟨hKopen, hKcomp⟩, h1K, hKU⟩ :=
    h.isTopologicalBasis.exists_subset_of_mem_open
      (show one ∈ U from show (0 : ℝ) < 1 from zero_lt_one)
      (Or.inr (Or.inr ⟨0, rfl⟩))
  obtain ⟨m, hmK, hmin⟩ := exists_min_of_isCompact hKcomp ⟨one, h1K⟩
  have hm0 : (0 : ℝ) < m.val.val := hKU hmK
  rcases hKopen with rfl | rfl | ⟨a, rfl⟩
  · exact hmK
  · have : zero ∈ U := hKU trivial
    exact lt_irrefl (0 : ℝ) this
  · have ha0 : 0 ≤ a := by
      by_contra hlt
      push Not at hlt
      exact lt_irrefl (0 : ℝ) (hKU (show a < zero.val.val from hlt))
    let w : UnitIntervalScottSpace :=
      ⟨⟨(a + m.val.val) / 2, by linarith,
        by linarith [m.val.property.2, show a < m.val.val from hmK]⟩⟩
    have hwK : w ∈ {z : UnitIntervalScottSpace | a < z.val.val} := by
      change a < (a + m.val.val) / 2
      linarith [show a < m.val.val from hmK]
    have := hmin w hwK
    change m.val.val ≤ (a + m.val.val) / 2 at this
    linarith [show a < m.val.val from hmK]

/-- `UnitIntervalScottSpace` is not $T_D$. -/
theorem not_tdSpace : ¬TDSpace UnitIntervalScottSpace := fun _ ↦
  have : AlexandrovDiscrete UnitIntervalScottSpace := alexandrovDiscrete_of_tdSpace_of_cSpace
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `UnitIntervalScottSpace` is uncountable. -/
theorem not_countable : ¬Countable UnitIntervalScottSpace := fun _ ↦ by
  have hIoo : (Ioo (0 : ℝ) 1).Countable := by
    let f : Ioo (0 : ℝ) 1 → UnitIntervalScottSpace := fun x ↦
      ⟨⟨x.val, le_of_lt x.property.1, le_of_lt x.property.2⟩⟩
    have hfinj : Function.Injective f := fun x y heq ↦
      Subtype.ext (by simpa [f] using congrArg (fun z : UnitIntervalScottSpace ↦ z.val.val) heq)
    have : Countable (Ioo (0 : ℝ) 1) := Function.Injective.countable hfinj
    exact Set.to_countable _
  have hle := hIoo.le_aleph0
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- `UnitIntervalScottSpace` is not Noetherian. -/
theorem not_noetherianSpace : ¬NoetherianSpace UnitIntervalScottSpace := fun _ ↦
  not_bSpace bSpace_of_noetherian_of_cSpace

/-- `UnitIntervalScottSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space UnitIntervalScottSpace := fun _ ↦ not_tdSpace tdSpace_of_t1Space

/-- `UnitIntervalScottSpace` is sober. -/
instance instSoberSpace : SoberSpace UnitIntervalScottSpace := soberSpace_of_cSpace_of_dSpace

/-- `UnitIntervalScottSpace` is well-filtered. -/
instance instWellFilteredSpace : WellFilteredSpace UnitIntervalScottSpace :=
  wellFilteredSpace_of_soberSpace

/-- `UnitIntervalScottSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace UnitIntervalScottSpace :=
  scottTopologySpace_of_cSpace_of_dSpace

/-- `UnitIntervalScottSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace UnitIntervalScottSpace :=
  locallyCompactSpace_of_cSpace

/-- `UnitIntervalScottSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace UnitIntervalScottSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `UnitIntervalScottSpace` is a Baire space. -/
instance instBaireSpace : BaireSpace UnitIntervalScottSpace :=
  baireSpace_of_locallyCompact_of_sober

/-- `UnitIntervalScottSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete UnitIntervalScottSpace := fun _ ↦
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `UnitIntervalScottSpace` is not finite. -/
theorem not_finite : ¬Finite UnitIntervalScottSpace := fun _ ↦ not_countable inferInstance

/-- `UnitIntervalScottSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace UnitIntervalScottSpace := fun _ ↦
  not_prespectralSpace prespectralSpace_of_zeroDimensional_of_locallyCompact

/-- `UnitIntervalScottSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace UnitIntervalScottSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `UnitIntervalScottSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space UnitIntervalScottSpace := not_t2Space_of_not_t1Space not_t1Space

end UnitIntervalScottSpace

/-! ### 5. `OmegaOneSuccScottSpace` -/

/-- `ω₁ + 1` (`WithTop OmegaOne`) with the Scott topology: open sets are `∅`, `univ`, and
`{α | β < α}` for `β : OmegaOne`. -/
@[ext]
structure OmegaOneSuccScottSpace : Type where
  /-- The underlying element of `WithTop OmegaOne` (`⊤` represents `ω₁`). -/
  val : WithTop OmegaOne

namespace OmegaOneSuccScottSpace

instance : TopologicalSpace OmegaOneSuccScottSpace where
  IsOpen U :=
    U = ∅ ∨ U = univ ∨
      ∃ b : OmegaOne, U = {x : OmegaOneSuccScottSpace | (b : WithTop OmegaOne) < x.val}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl | ⟨a, rfl⟩
    · exact Or.inl (empty_inter t)
    · simpa [univ_inter] using ht
    · rcases ht with rfl | rfl | ⟨b, rfl⟩
      · exact Or.inl (inter_empty _)
      · simpa [inter_univ] using Or.inr (Or.inr ⟨a, rfl⟩)
      · refine Or.inr (Or.inr ⟨max a b, ?_⟩)
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq]
        rw [WithTop.coe_max, max_lt_iff]
  isOpen_sUnion S hS := by
    by_cases huniv : univ ∈ S
    · exact Or.inr (Or.inl (univ_subset_iff.1 (subset_sUnion_of_mem huniv)))
    · let A : Set OmegaOne :=
        {b : OmegaOne | {x : OmegaOneSuccScottSpace | (b : WithTop OmegaOne) < x.val} ∈ S}
      by_cases hAne : A.Nonempty
      · let b₀ := WellFounded.min wellFounded_lt A hAne
        have hb₀A : b₀ ∈ A := WellFounded.min_mem wellFounded_lt A hAne
        have hb₀le : ∀ b ∈ A, b₀ ≤ b := fun b hb ↦
          not_lt.1 (WellFounded.not_lt_min wellFounded_lt A hb)
        refine Or.inr (Or.inr ⟨b₀, ?_⟩)
        ext x
        constructor
        · rintro ⟨U, hUS, hxU⟩
          rcases hS U hUS with rfl | rfl | ⟨b, rfl⟩
          · exact hxU.elim
          · exact (huniv hUS).elim
          · exact lt_of_le_of_lt (WithTop.coe_le_coe.2 (hb₀le b hUS)) hxU
        · intro hlt
          exact ⟨{z | (b₀ : WithTop OmegaOne) < z.val}, hb₀A, hlt⟩
      · refine Or.inl ?_
        ext x
        simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro U hUS hxU
        rcases hS U hUS with rfl | rfl | ⟨b, rfl⟩
        · exact hxU
        · exact huniv hUS
        · exact hAne ⟨b, hUS⟩

/-- `OmegaOneSuccScottSpace` is nonempty. -/
instance instNonempty : Nonempty OmegaOneSuccScottSpace := ⟨⟨⊤⟩⟩

/-- Characterisation of open sets in `OmegaOneSuccScottSpace`. -/
theorem isOpen_iff {U : Set OmegaOneSuccScottSpace} :
    IsOpen U ↔ U = ∅ ∨ U = univ ∨
      ∃ b : OmegaOne, U = {x : OmegaOneSuccScottSpace | (b : WithTop OmegaOne) < x.val} := Iff.rfl

/-- The specialisation order of `OmegaOneSuccScottSpace` is `≤` on `WithTop OmegaOne`. -/
theorem specLE_iff {x y : OmegaOneSuccScottSpace} : SpecLE x y ↔ x.val ≤ y.val := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    cases hy : y.val with
    | top => exact not_lt_of_ge (hy ▸ le_top) hlt
    | coe b =>
      have hmem : y ∈ {z : OmegaOneSuccScottSpace | (b : WithTop OmegaOne) < z.val} :=
        h _ (Or.inr (Or.inr ⟨b, rfl⟩)) (hy ▸ hlt)
      exact lt_irrefl (b : WithTop OmegaOne) (hy ▸ hmem)
  · intro hxy U hU hxU
    rcases hU with rfl | rfl | ⟨b, rfl⟩
    · exact hxU.elim
    · trivial
    · exact lt_of_lt_of_le hxU hxy

/-- `OmegaOneSuccScottSpace` is $T_0$. -/
instance instT0Space : T0Space OmegaOneSuccScottSpace :=
  (t0Space_iff_inseparable OmegaOneSuccScottSpace).2 fun x y hxy ↦ by
    have h1 : x.val ≤ y.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes)
    have h2 : y.val ≤ x.val := specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes)
    exact OmegaOneSuccScottSpace.ext (le_antisymm h1 h2)

/-- `OmegaOneSuccScottSpace` is a $B$-space. -/
instance instBSpace : BSpace OmegaOneSuccScottSpace where
  exists_open_saturation U hU x hx := by
    rcases hU with rfl | rfl | ⟨b, rfl⟩
    · exact hx.elim
    · have hsat : saturation ({⟨(⊥ : OmegaOne)⟩} : Set OmegaOneSuccScottSpace) = univ := by
        ext z
        simp only [saturation_singleton_eq, mem_ofPred_eq, specLE_iff, mem_univ, iff_true]
        cases hz : z.val with
        | top => exact le_top
        | coe c => exact WithTop.coe_le_coe.2 bot_le
      exact ⟨⟨(⊥ : OmegaOne)⟩, trivial, by rw [hsat]; exact isOpen_univ, by rw [hsat]; trivial⟩
    · let y : OmegaOneSuccScottSpace := ⟨((Order.succ b : OmegaOne) : WithTop OmegaOne)⟩
      have hsat : saturation ({y} : Set OmegaOneSuccScottSpace) =
          {z : OmegaOneSuccScottSpace | (b : WithTop OmegaOne) < z.val} := by
        ext z
        simp only [saturation_singleton_eq, mem_ofPred_eq, specLE_iff, y]
        cases hz : z.val with
        | top => simp
        | coe c =>
          simp only [WithTop.coe_le_coe, WithTop.coe_lt_coe]
          exact Order.succ_le_iff
      refine ⟨y, show (b : WithTop OmegaOne) < ((Order.succ b : OmegaOne) : WithTop OmegaOne) from
          WithTop.coe_lt_coe.2 (Order.lt_succ b), ?_, ?_⟩
      · rw [hsat]; exact Or.inr (Or.inr ⟨b, rfl⟩)
      · rw [hsat]; exact hx

/-- `OmegaOneSuccScottSpace` is a $d$-space. -/
instance instDSpace : DSpace OmegaOneSuccScottSpace where
  t0 := inferInstance
  exists_lub_and_mem_closure D hDne _ := by
    by_cases htop : (⟨⊤⟩ : OmegaOneSuccScottSpace) ∈ D
    · refine ⟨⟨⊤⟩, ⟨fun d _ ↦ specLE_iff.2 le_top, fun u hu ↦ hu ⟨⊤⟩ htop⟩, subset_closure htop⟩
    · let A : Set OmegaOne :=
        {a : OmegaOne | (⟨(a : WithTop OmegaOne)⟩ : OmegaOneSuccScottSpace) ∈ D}
      have hAne : A.Nonempty := by
        obtain ⟨⟨d⟩, hd⟩ := hDne
        cases d with
        | top => exact (htop hd).elim
        | coe a => exact ⟨a, hd⟩
      by_cases hbdd : BddAbove A
      · let s : OmegaOneSuccScottSpace := ⟨((sSup A : OmegaOne) : WithTop OmegaOne)⟩
        refine ⟨s, ⟨fun d hd ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
        · cases hdval : d.val with
          | top => exact (htop (OmegaOneSuccScottSpace.ext hdval ▸ hd)).elim
          | coe a =>
            have haA : a ∈ A := by
              change (⟨(a : WithTop OmegaOne)⟩ : OmegaOneSuccScottSpace) ∈ D
              exact OmegaOneSuccScottSpace.ext hdval ▸ hd
            rw [specLE_iff, hdval]
            exact WithTop.coe_le_coe.2 (le_csSup hbdd haA)
        · cases huval : u.val with
          | top => exact specLE_iff.2 (huval ▸ le_top)
          | coe c =>
            rw [specLE_iff, huval]
            change ((sSup A : OmegaOne) : WithTop OmegaOne) ≤ (c : WithTop OmegaOne)
            rw [WithTop.coe_le_coe]
            refine csSup_le hAne fun a haA ↦ ?_
            have := specLE_iff.1 (hu ⟨(a : WithTop OmegaOne)⟩ haA)
            simpa [huval] using this
        · rw [mem_closure_iff]
          rintro U (rfl | rfl | ⟨b, rfl⟩) hsU
          · exact hsU.elim
          · obtain ⟨d, hd⟩ := hDne
            exact ⟨d, trivial, hd⟩
          · have hbs : b < sSup A :=
              WithTop.coe_lt_coe.1 (show (b : WithTop OmegaOne) < s.val from hsU)
            obtain ⟨a, haA, hba⟩ := (lt_csSup_iff hbdd hAne).1 hbs
            exact ⟨⟨(a : WithTop OmegaOne)⟩, WithTop.coe_lt_coe.2 hba, haA⟩
      · refine ⟨⟨⊤⟩, ⟨fun d _ ↦ specLE_iff.2 le_top, fun u hu ↦ ?_⟩, ?_⟩
        · cases huval : u.val with
          | top => exact specLE_iff.2 (huval ▸ le_rfl)
          | coe c =>
            exfalso
            apply hbdd
            refine ⟨c, fun a haA ↦ ?_⟩
            have := specLE_iff.1 (hu ⟨(a : WithTop OmegaOne)⟩ haA)
            simpa [huval] using this
        · rw [mem_closure_iff]
          rintro U (rfl | rfl | ⟨b, rfl⟩) htopU
          · exact htopU.elim
          · obtain ⟨d, hd⟩ := hDne
            exact ⟨d, trivial, hd⟩
          · have : ¬ (∀ a ∈ A, a ≤ b) := fun h ↦ hbdd ⟨b, h⟩
            push Not at this
            obtain ⟨a, haA, hba⟩ := this
            exact ⟨⟨(a : WithTop OmegaOne)⟩, WithTop.coe_lt_coe.2 hba, haA⟩

/-- `OmegaOneSuccScottSpace` is Noetherian. -/
instance instNoetherianSpace : NoetherianSpace OmegaOneSuccScottSpace := by
  rw [noetherianSpace_iff_isCompact]
  intro s
  by_cases hne : s.Nonempty
  · let A : Set (WithTop OmegaOne) := OmegaOneSuccScottSpace.val '' s
    have hAne : A.Nonempty := hne.image _
    let m := WellFounded.min wellFounded_lt A hAne
    have hmA : m ∈ A := WellFounded.min_mem wellFounded_lt A hAne
    obtain ⟨x₀, hx₀s, hx₀eq⟩ := hmA
    refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx₀s)
    refine ⟨{i}, fun x hx ↦ mem_biUnion (Finset.mem_singleton_self i) ?_⟩
    have hle : x₀.val ≤ x.val := by
      rw [hx₀eq]
      exact not_lt.1 (WellFounded.not_lt_min wellFounded_lt A ⟨x, hx, rfl⟩)
    exact specLE_iff_forall_isOpen.1 (specLE_iff.2 hle) (U i) (hU i) hi
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact isCompact_empty

/-- `OmegaOneSuccScottSpace` is not first countable (at the top point `ω₁`). -/
theorem not_firstCountableTopology : ¬FirstCountableTopology OmegaOneSuccScottSpace := fun h ↦ by
  have := h.nhds_generated_countable (⟨⊤⟩ : OmegaOneSuccScottSpace)
  obtain ⟨V, hVbasis⟩ := Filter.exists_antitone_basis (𝓝 (⟨⊤⟩ : OmegaOneSuccScottSpace))
  have hstep : ∀ n : ℕ, ∃ b : OmegaOne,
      {x : OmegaOneSuccScottSpace | (b : WithTop OmegaOne) < x.val} ⊆ V n := fun n ↦ by
    obtain ⟨U, hUV, hUopen, htopU⟩ := mem_nhds_iff.1 (hVbasis.mem n)
    rcases hUopen with rfl | rfl | ⟨b, rfl⟩
    · exact htopU.elim
    · exact ⟨⊥, (subset_univ _).trans hUV⟩
    · exact ⟨b, hUV⟩
  choose b hb using hstep
  obtain ⟨c, hc⟩ := OmegaOne.bddAbove_of_countable (countable_range b)
  let c' := Order.succ c
  let W : Set OmegaOneSuccScottSpace := {x | (c' : WithTop OmegaOne) < x.val}
  have hWopen : IsOpen W := Or.inr (Or.inr ⟨c', rfl⟩)
  have hWnhds : W ∈ 𝓝 (⟨⊤⟩ : OmegaOneSuccScottSpace) :=
    hWopen.mem_nhds (WithTop.coe_lt_top c')
  obtain ⟨n, hn⟩ := hVbasis.mem_iff.1 hWnhds
  have hbn : b n < c' := lt_of_le_of_lt (hc ⟨n, rfl⟩) (Order.lt_succ c)
  have hc'mem : (⟨(c' : WithTop OmegaOne)⟩ : OmegaOneSuccScottSpace) ∈ W :=
    hn (hb n (WithTop.coe_lt_coe.2 hbn))
  exact lt_irrefl (c' : WithTop OmegaOne) hc'mem

/-- `OmegaOneSuccScottSpace` is uncountable. -/
theorem not_countable : ¬Countable OmegaOneSuccScottSpace := fun h ↦ by
  have : Countable OmegaOne :=
    Function.Injective.countable (f := fun a : OmegaOne ↦
      (⟨(a : WithTop OmegaOne)⟩ : OmegaOneSuccScottSpace)) fun _ _ heq ↦
        WithTop.coe_injective (congrArg val heq)
  exact not_countable_iff.2 OmegaOne.instUncountable inferInstance

/-- `OmegaOneSuccScottSpace` is not $T_D$ (the singleton `{ω₁}` is not locally closed). -/
theorem not_tdSpace : ¬TDSpace OmegaOneSuccScottSpace := fun h ↦ by
  obtain ⟨U, F, hU, hF, hEq⟩ := h.isLocallyClosed_singleton ⟨⊤⟩
  have htop : (⟨⊤⟩ : OmegaOneSuccScottSpace) ∈ U ∩ F := hEq.symm ▸ mem_singleton _
  have hex : ∃ a : OmegaOne, (⟨(a : WithTop OmegaOne)⟩ : OmegaOneSuccScottSpace) ∈ U := by
    rcases hU with rfl | rfl | ⟨b, rfl⟩
    · exact htop.1.elim
    · exact ⟨⊥, trivial⟩
    · exact ⟨Order.succ b, WithTop.coe_lt_coe.2 (Order.lt_succ b)⟩
  obtain ⟨a, haU⟩ := hex
  have haF : (⟨(a : WithTop OmegaOne)⟩ : OmegaOneSuccScottSpace) ∈ F :=
    closure_minimal (singleton_subset_iff.2 htop.2) hF (specLE_iff.2 le_top)
  have hmem : (⟨(a : WithTop OmegaOne)⟩ : OmegaOneSuccScottSpace) ∈
      ({⟨⊤⟩} : Set OmegaOneSuccScottSpace) := hEq ▸ ⟨haU, haF⟩
  exact WithTop.coe_ne_top (congrArg val (mem_singleton_iff.1 hmem))

/-- `OmegaOneSuccScottSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space OmegaOneSuccScottSpace := fun _ ↦ not_tdSpace tdSpace_of_t1Space

/-- `OmegaOneSuccScottSpace` is a $C$-space. -/
instance instCSpace : CSpace OmegaOneSuccScottSpace := cSpace_of_bSpace

/-- `OmegaOneSuccScottSpace` is sober. -/
instance instSoberSpace : SoberSpace OmegaOneSuccScottSpace := soberSpace_of_cSpace_of_dSpace

/-- `OmegaOneSuccScottSpace` is well-filtered. -/
instance instWellFilteredSpace : WellFilteredSpace OmegaOneSuccScottSpace :=
  wellFilteredSpace_of_soberSpace

/-- `OmegaOneSuccScottSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace OmegaOneSuccScottSpace :=
  scottTopologySpace_of_cSpace_of_dSpace

/-- `OmegaOneSuccScottSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace OmegaOneSuccScottSpace :=
  locallyCompactSpace_of_cSpace

/-- `OmegaOneSuccScottSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace OmegaOneSuccScottSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `OmegaOneSuccScottSpace` has a basis of compact open sets. -/
instance instPrespectralSpace : PrespectralSpace OmegaOneSuccScottSpace :=
  prespectralSpace_of_bSpace

/-- `OmegaOneSuccScottSpace` is coherent. -/
instance instCoherentSpace : CoherentSpace OmegaOneSuccScottSpace :=
  coherentSpace_of_noetherianSpace

/-- `OmegaOneSuccScottSpace` is a Baire space. -/
instance instBaireSpace : BaireSpace OmegaOneSuccScottSpace :=
  baireSpace_of_locallyCompact_of_sober

/-- `OmegaOneSuccScottSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete OmegaOneSuccScottSpace := fun _ ↦
  not_tdSpace tdSpace_of_alexandrovDiscrete

/-- `OmegaOneSuccScottSpace` is not second countable. -/
theorem not_secondCountableTopology : ¬SecondCountableTopology OmegaOneSuccScottSpace := fun _ ↦
  not_firstCountableTopology inferInstance

/-- `OmegaOneSuccScottSpace` is not finite. -/
theorem not_finite : ¬Finite OmegaOneSuccScottSpace := fun _ ↦ not_countable inferInstance

/-- `OmegaOneSuccScottSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace OmegaOneSuccScottSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `OmegaOneSuccScottSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space OmegaOneSuccScottSpace := not_t2Space_of_not_t1Space not_t1Space

/-- `OmegaOneSuccScottSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace OmegaOneSuccScottSpace := by
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_)
    (show IsOpen {x : OmegaOneSuccScottSpace | ((⊥ : OmegaOne) : WithTop OmegaOne) < x.val} from
      Or.inr (Or.inr ⟨⊥, rfl⟩))
    (show (⟨⊤⟩ : OmegaOneSuccScottSpace) ∈
      {x | ((⊥ : OmegaOne) : WithTop OmegaOne) < x.val} from WithTop.coe_lt_top ⊥) ?_
  · rcases hC.2 with rfl | rfl | ⟨b, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · right
      have htop : (⟨⊤⟩ : OmegaOneSuccScottSpace) ∈
          {x : OmegaOneSuccScottSpace | (b : WithTop OmegaOne) < x.val} := WithTop.coe_lt_top b
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦
        hC.1.closure_subset_iff.2 (singleton_subset_iff.2 htop) (specLE_iff.2 le_top)⟩
  · intro hEq
    have hmem : (⟨(⊥ : OmegaOne)⟩ : OmegaOneSuccScottSpace) ∈
        ({x : OmegaOneSuccScottSpace | ((⊥ : OmegaOne) : WithTop OmegaOne) < x.val} :
          Set OmegaOneSuccScottSpace) := by rw [hEq]; trivial
    exact lt_irrefl ((⊥ : OmegaOne) : WithTop OmegaOne) hmem

end OmegaOneSuccScottSpace

/-! ### 6. `PowerNatScottSpace` -/

/-- The power set `𝒫(ℕ)` equipped with the Scott topology generated by `{A | ↑F ⊆ A}` for
`F : Finset ℕ`. -/
@[ext]
structure PowerNatScottSpace : Type where
  /-- The underlying subset of `ℕ`. -/
  val : Set ℕ

namespace PowerNatScottSpace

instance : TopologicalSpace PowerNatScottSpace where
  IsOpen U :=
    ∀ A ∈ U, ∃ F : Finset ℕ, (F : Set ℕ) ⊆ A.val ∧ ∀ B : PowerNatScottSpace, (F : Set ℕ) ⊆ B.val →
      B ∈ U
  isOpen_univ _ _ := ⟨∅, by simp, fun _ _ ↦ trivial⟩
  isOpen_inter s t hs ht A hA := by
    classical
    obtain ⟨F₁, hF₁A, hF₁s⟩ := hs A hA.1
    obtain ⟨F₂, hF₂A, hF₂t⟩ := ht A hA.2
    refine ⟨F₁ ∪ F₂, ?_, fun B hB ↦ ?_⟩
    · rw [Finset.coe_union]
      exact union_subset hF₁A hF₂A
    · rw [Finset.coe_union] at hB
      exact ⟨hF₁s B (subset_union_left.trans hB), hF₂t B (subset_union_right.trans hB)⟩
  isOpen_sUnion S hS A hA := by
    obtain ⟨U, hUS, hAU⟩ := hA
    obtain ⟨F, hFA, hFU⟩ := hS U hUS A hAU
    exact ⟨F, hFA, fun B hB ↦ ⟨U, hUS, hFU B hB⟩⟩

/-- `PowerNatScottSpace` is nonempty. -/
instance instNonempty : Nonempty PowerNatScottSpace := ⟨⟨∅⟩⟩

/-- Every basic upper set `{B | ↑F ⊆ B.val}` is open in `PowerNatScottSpace`. -/
theorem isOpen_finset_upper (F : Finset ℕ) :
    IsOpen {B : PowerNatScottSpace | (F : Set ℕ) ⊆ B.val} :=
  fun _ hA ↦ ⟨F, hA, fun _ hB ↦ hB⟩

/-- The specialisation order of `PowerNatScottSpace` is `⊆` on `Set ℕ`. -/
theorem specLE_iff {A B : PowerNatScottSpace} : SpecLE A B ↔ A.val ⊆ B.val := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h n hnA
    have hmem := h {C | (({n} : Finset ℕ) : Set ℕ) ⊆ C.val} (isOpen_finset_upper {n})
      (by simpa using hnA)
    simpa using hmem
  · intro hAB U hU hAU
    obtain ⟨F, hFA, hFU⟩ := hU A hAU
    exact hFU B (hFA.trans hAB)

/-- `PowerNatScottSpace` is $T_0$. -/
instance instT0Space : T0Space PowerNatScottSpace :=
  (t0Space_iff_inseparable PowerNatScottSpace).2 fun A B hAB ↦ by
    have h1 : A.val ⊆ B.val := specLE_iff.1 (specLE_iff_specializes.2 hAB.symm.specializes)
    have h2 : B.val ⊆ A.val := specLE_iff.1 (specLE_iff_specializes.2 hAB.specializes)
    exact PowerNatScottSpace.ext (Subset.antisymm h1 h2)

/-- `PowerNatScottSpace` is a $B$-space. -/
instance instBSpace : BSpace PowerNatScottSpace where
  exists_open_saturation U hU A hAU := by
    obtain ⟨F, hFA, hFU⟩ := hU A hAU
    have hsat : saturation ({⟨(F : Set ℕ)⟩} : Set PowerNatScottSpace) =
        {B : PowerNatScottSpace | (F : Set ℕ) ⊆ B.val} := by
      ext B
      simp [saturation_singleton_eq, specLE_iff]
    refine ⟨⟨(F : Set ℕ)⟩, hFU ⟨(F : Set ℕ)⟩ Subset.rfl, ?_, ?_⟩
    · rw [hsat]; exact isOpen_finset_upper F
    · rw [hsat]; exact hFA

/-- `PowerNatScottSpace` is a $d$-space. -/
instance instDSpace : DSpace PowerNatScottSpace where
  t0 := inferInstance
  exists_lub_and_mem_closure D hDne hDdir := by
    let S : PowerNatScottSpace := ⟨⋃ A ∈ D, A.val⟩
    refine ⟨S, ⟨fun A hAD ↦ specLE_iff.2 (subset_biUnion_of_mem hAD),
      fun u hu ↦ specLE_iff.2 (iUnion₂_subset fun A hAD ↦ specLE_iff.1 (hu A hAD))⟩, ?_⟩
    rw [mem_closure_iff]
    intro U hU hSU
    obtain ⟨F, hFS, hFU⟩ := hU S hSU
    have hbound : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ S.val → ∃ B ∈ D, (s : Set ℕ) ⊆ B.val := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨A₀, hA₀⟩ := hDne
        exact ⟨A₀, hA₀, by simp⟩
      | @insert n s _ ih =>
        intro hs
        have hns : n ∈ S.val := hs (Finset.mem_coe.2 (Finset.mem_insert_self n s))
        obtain ⟨A₁, hA₁D, hnA₁⟩ := mem_iUnion₂.1 hns
        obtain ⟨A₂, hA₂D, hsA₂⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert n s)).trans hs)
        obtain ⟨B, hBD, h1B, h2B⟩ := hDdir A₁ hA₁D A₂ hA₂D
        refine ⟨B, hBD, ?_⟩
        rw [Finset.coe_insert]
        exact insert_subset (specLE_iff.1 h1B hnA₁) (hsA₂.trans (specLE_iff.1 h2B))
    obtain ⟨B, hBD, hFB⟩ := hbound F hFS
    exact ⟨B, hFU B hFB, hBD⟩

/-- `PowerNatScottSpace` is compact. -/
instance instCompactSpace : CompactSpace PowerNatScottSpace where
  isCompact_univ := by
    have hsat : saturation ({⟨∅⟩} : Set PowerNatScottSpace) = univ := by
      ext B
      simp [saturation_singleton_eq, specLE_iff]
    rw [← hsat]
    exact isCompact_saturation_singleton (⟨∅⟩ : PowerNatScottSpace)

/-- `PowerNatScottSpace` is coherent (every Scott-compact saturated set is closed in the Cantor
topology on `ℕ → Bool`). -/
instance instCoherentSpace : CoherentSpace PowerNatScottSpace where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    let ofFun : (ℕ → Bool) → PowerNatScottSpace := fun f ↦ ⟨{n : ℕ | f n = true}⟩
    have hcont : Continuous ofFun := by
      rw [continuous_def]
      intro U hU
      rw [isOpen_iff_forall_mem_open]
      intro f hf
      obtain ⟨F, hFf, hFU⟩ := hU (ofFun f) hf
      let W : Set (ℕ → Bool) := ⋂ n ∈ F, {g : ℕ → Bool | g n = true}
      refine ⟨W, fun g hg ↦ hFU (ofFun g) fun n hnF ↦ ?_, ?_, ?_⟩
      · exact mem_iInter₂.1 hg n hnF
      · exact isOpen_biInter_finset fun n _ ↦
          show IsOpen ((fun g : ℕ → Bool ↦ g n) ⁻¹' ({true} : Set Bool)) from
            (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply n)
      · exact mem_iInter₂.2 fun n hnF ↦ hFf hnF
    have hclosed : ∀ K : Set PowerNatScottSpace, IsCompact K → IsSaturated K →
        IsClosed (ofFun ⁻¹' K) := fun K hK hS ↦ by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro f hf
      have hcov : K ⊆ ⋃ n ∈ (ofFun f).valᶜ, {C : PowerNatScottSpace | n ∈ C.val} := by
        intro B hBK
        have hnot : ¬ (B.val ⊆ (ofFun f).val) := fun hsub ↦
          hf (isSaturated_iff_forall_specLE.1 hS B hBK (ofFun f) (specLE_iff.2 hsub))
        rw [not_subset] at hnot
        obtain ⟨n, hnB, hnf⟩ := hnot
        exact mem_iUnion₂.2 ⟨n, hnf, hnB⟩
      have hopen_sing : ∀ n : ℕ, IsOpen {C : PowerNatScottSpace | n ∈ C.val} := fun n ↦ by
        convert isOpen_finset_upper {n} using 1
        ext C
        simp
      obtain ⟨Fset, hFsub, hFfin, hFcov⟩ :=
        hK.elim_finite_subcover_image (fun n _ ↦ hopen_sing n) hcov
      let F : Finset ℕ := hFfin.toFinset
      let W : Set (ℕ → Bool) := ⋂ n ∈ F, {g : ℕ → Bool | g n = false}
      refine ⟨W, fun g hg hgK ↦ ?_, ?_, ?_⟩
      · obtain ⟨n, hnFset, hng⟩ := mem_iUnion₂.1 (hFcov hgK)
        have hfalse : g n = false := mem_iInter₂.1 hg n (hFfin.mem_toFinset.2 hnFset)
        have htrue : g n = true := hng
        exact Bool.false_ne_true (hfalse.symm.trans htrue)
      · exact isOpen_biInter_finset fun n _ ↦
          show IsOpen ((fun g : ℕ → Bool ↦ g n) ⁻¹' ({false} : Set Bool)) from
            (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply n)
      · refine mem_iInter₂.2 fun n hnF ↦ ?_
        have hnottrue : f n ≠ true := hFsub (hFfin.mem_toFinset.1 hnF)
        change f n = false
        cases hfn : f n with
        | false => rfl
        | true => exact (hnottrue hfn).elim
    have hcomp_pre : IsCompact (ofFun ⁻¹' (K₁ ∩ K₂)) :=
      ((hclosed K₁ hK₁ hS₁).inter (hclosed K₂ hK₂ hS₂)).isCompact
    have hsurj : Function.Surjective ofFun := fun A ↦ by
      classical
      refine ⟨fun n ↦ decide (n ∈ A.val), ?_⟩
      ext n
      simp [ofFun]
    rw [← hsurj.image_preimage (K₁ ∩ K₂)]
    exact hcomp_pre.image hcont

/-- `PowerNatScottSpace` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology PowerNatScottSpace := by
  let ℬ : Set (Set PowerNatScottSpace) :=
    range fun F : Finset ℕ ↦ {B : PowerNatScottSpace | (F : Set ℕ) ⊆ B.val}
  have hℬbasis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun A U hAU hU ↦ ?_
    · rintro _ ⟨F, rfl⟩
      exact isOpen_finset_upper F
    · obtain ⟨F, hFA, hFU⟩ := hU A hAU
      exact ⟨{B | (F : Set ℕ) ⊆ B.val}, ⟨F, rfl⟩, hFA, hFU⟩
  exact ⟨⟨ℬ, countable_range _, hℬbasis.eq_generateFrom⟩⟩

/-- `PowerNatScottSpace` is uncountable. -/
theorem not_countable : ¬Countable PowerNatScottSpace := fun h ↦ by
  have : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun f : ℕ → Bool ↦
      (⟨{n | f n = true}⟩ : PowerNatScottSpace)) fun f g heq ↦ by
        funext n
        have hiff : f n = true ↔ g n = true :=
          Set.ext_iff.1 (congrArg val heq) n
        cases hf : f n <;> cases hg : g n <;> simp_all
  exact not_countable_nat_to_bool this

/-- `PowerNatScottSpace` is not Noetherian. -/
theorem not_noetherianSpace : ¬NoetherianSpace PowerNatScottSpace := fun _ ↦
  not_countable countable_of_noetherian_of_secondCountable_of_t0

/-- `PowerNatScottSpace` is not $T_D$ (the top point `{univ}` is not locally closed). -/
theorem not_tdSpace : ¬TDSpace PowerNatScottSpace := fun h ↦ by
  obtain ⟨U, F, hU, hF, hEq⟩ := h.isLocallyClosed_singleton ⟨univ⟩
  have huniv : (⟨univ⟩ : PowerNatScottSpace) ∈ U ∩ F := hEq.symm ▸ mem_singleton _
  obtain ⟨F₀, _, hF₀U⟩ := hU ⟨univ⟩ huniv.1
  have hmemU : (⟨(F₀ : Set ℕ)⟩ : PowerNatScottSpace) ∈ U := hF₀U ⟨(F₀ : Set ℕ)⟩ Subset.rfl
  have hmemF : (⟨(F₀ : Set ℕ)⟩ : PowerNatScottSpace) ∈ F :=
    closure_minimal (singleton_subset_iff.2 huniv.2) hF (specLE_iff.2 (subset_univ _))
  have hmem : (⟨(F₀ : Set ℕ)⟩ : PowerNatScottSpace) ∈ ({⟨univ⟩} : Set PowerNatScottSpace) :=
    hEq ▸ ⟨hmemU, hmemF⟩
  have hset : (F₀ : Set ℕ) = univ := congrArg val (mem_singleton_iff.1 hmem)
  exact infinite_univ (hset ▸ F₀.finite_toSet)

/-- `PowerNatScottSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space PowerNatScottSpace := fun _ ↦ not_tdSpace tdSpace_of_t1Space

/-- `PowerNatScottSpace` is a $C$-space. -/
instance instCSpace : CSpace PowerNatScottSpace := cSpace_of_bSpace

/-- `PowerNatScottSpace` is sober. -/
instance instSoberSpace : SoberSpace PowerNatScottSpace := soberSpace_of_cSpace_of_dSpace

/-- `PowerNatScottSpace` is well-filtered. -/
instance instWellFilteredSpace : WellFilteredSpace PowerNatScottSpace :=
  wellFilteredSpace_of_soberSpace

/-- `PowerNatScottSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace PowerNatScottSpace :=
  scottTopologySpace_of_cSpace_of_dSpace

/-- `PowerNatScottSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace PowerNatScottSpace :=
  locallyCompactSpace_of_cSpace

/-- `PowerNatScottSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace PowerNatScottSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `PowerNatScottSpace` has a basis of compact open sets. -/
instance instPrespectralSpace : PrespectralSpace PowerNatScottSpace := prespectralSpace_of_bSpace

/-- `PowerNatScottSpace` is a Baire space. -/
instance instBaireSpace : BaireSpace PowerNatScottSpace := baireSpace_of_locallyCompact_of_sober

/-- `PowerNatScottSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete PowerNatScottSpace := fun _ ↦
  not_tdSpace tdSpace_of_alexandrovDiscrete

/-- `PowerNatScottSpace` is not finite. -/
theorem not_finite : ¬Finite PowerNatScottSpace := fun _ ↦ not_countable inferInstance

/-- `PowerNatScottSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace PowerNatScottSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `PowerNatScottSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space PowerNatScottSpace := not_t2Space_of_not_t1Space not_t1Space

/-- `PowerNatScottSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace PowerNatScottSpace := by
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_)
    (isOpen_finset_upper {0})
    (show (⟨univ⟩ : PowerNatScottSpace) ∈ {B | (({0} : Finset ℕ) : Set ℕ) ⊆ B.val} by simp) ?_
  · by_cases hne : C.Nonempty
    · right
      obtain ⟨A, hAC⟩ := hne
      have huniv : (⟨univ⟩ : PowerNatScottSpace) ∈ C :=
        specLE_iff_forall_isOpen.1 (specLE_iff.2 (subset_univ A.val)) C hC.2 hAC
      ext B
      exact ⟨fun _ ↦ trivial, fun _ ↦
        hC.1.closure_subset_iff.2 (singleton_subset_iff.2 huniv) (specLE_iff.2 (subset_univ _))⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
  · intro hEq
    have : (⟨∅⟩ : PowerNatScottSpace) ∈
        ({B : PowerNatScottSpace | (({0} : Finset ℕ) : Set ℕ) ⊆ B.val} :
          Set PowerNatScottSpace) := by rw [hEq]; trivial
    simp at this

end PowerNatScottSpace

/-! ### 7. `SpecIntSpace` -/

/-- `Spec ℤ` with the Zariski topology: `none` is the generic point `(0)`, `some p` is a prime
ideal `(p)`, and nonempty open sets are cofinite sets containing `none`. -/
@[ext]
structure SpecIntSpace : Type where
  /-- The underlying point (`none` for the generic point, `some p` for a prime `p`). -/
  val : Option {p : ℕ // Nat.Prime p}

namespace SpecIntSpace

instance : TopologicalSpace SpecIntSpace where
  IsOpen U := U = ∅ ∨ ((⟨none⟩ : SpecIntSpace) ∈ U ∧ Uᶜ.Finite)
  isOpen_univ := Or.inr ⟨trivial, by simp⟩
  isOpen_inter s t hs ht := by
    rcases hs with rfl | ⟨hs0, hsfin⟩
    · exact Or.inl (empty_inter t)
    · rcases ht with rfl | ⟨ht0, htfin⟩
      · exact Or.inl (inter_empty _)
      · refine Or.inr ⟨⟨hs0, ht0⟩, ?_⟩
        rw [compl_inter]
        exact hsfin.union htfin
  isOpen_sUnion S hS := by
    by_cases hne : (⋃₀ S).Nonempty
    · obtain ⟨x, U, hUS, hxU⟩ := hne
      rcases hS U hUS with rfl | ⟨hU0, hUfin⟩
      · exact hxU.elim
      · refine Or.inr ⟨⟨U, hUS, hU0⟩,
          hUfin.subset (compl_subset_compl.2 (subset_sUnion_of_mem hUS))⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)

/-- `SpecIntSpace` is nonempty. -/
instance instNonempty : Nonempty SpecIntSpace := ⟨⟨none⟩⟩

/-- Characterisation of open sets in `SpecIntSpace`. -/
theorem isOpen_iff {U : Set SpecIntSpace} :
    IsOpen U ↔ U = ∅ ∨ ((⟨none⟩ : SpecIntSpace) ∈ U ∧ Uᶜ.Finite) := Iff.rfl

/-- Characterisation of closed sets in `SpecIntSpace`. -/
theorem isClosed_iff {F : Set SpecIntSpace} :
    IsClosed F ↔ F = univ ∨ ((⟨none⟩ : SpecIntSpace) ∉ F ∧ F.Finite) := by
  rw [← isOpen_compl_iff, isOpen_iff, compl_empty_iff, mem_compl_iff, compl_compl]

/-- The specialisation order of `SpecIntSpace`: `x ≤ y ↔ x = y ∨ y = ⟨none⟩`. -/
theorem specLE_iff {x y : SpecIntSpace} : SpecLE x y ↔ x = y ∨ y = ⟨none⟩ := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hopen : IsOpen ({y}ᶜ : Set SpecIntSpace) :=
      Or.inr ⟨fun heq ↦ hnot.2 (mem_singleton_iff.1 heq).symm, by simp⟩
    exact h _ hopen hnot.1 rfl
  · rintro (rfl | rfl) U hU hxU
    · exact hxU
    · rcases hU with rfl | ⟨h0, _⟩
      · exact hxU.elim
      · exact h0

/-- `SpecIntSpace` is $T_0$. -/
instance instT0Space : T0Space SpecIntSpace :=
  (t0Space_iff_inseparable SpecIntSpace).2 fun x y hxy ↦ by
    have h1 := specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes)
    have h2 := specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes)
    rcases h1 with rfl | rfl
    · rfl
    · rcases h2 with rfl | rfl <;> rfl

/-- `SpecIntSpace` is sober. -/
instance instSoberSpace : SoberSpace SpecIntSpace where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    rcases isClosed_iff.1 hFcl with rfl | ⟨h0F, hFfin⟩
    · refine ⟨⟨none⟩, subset_antisymm (subset_univ _) fun x _ ↦ ?_⟩
      exact specLE_iff.2 (Or.inr rfl)
    · obtain ⟨x, hxF⟩ := hFirr.nonempty
      refine ⟨x, subset_antisymm (closure_minimal (singleton_subset_iff.2 hxF) hFcl) ?_⟩
      have hxsing_cl : IsClosed ({x} : Set SpecIntSpace) :=
        isClosed_iff.2 (Or.inr ⟨fun h ↦ h0F (mem_singleton_iff.1 h ▸ hxF), finite_singleton x⟩)
      have hdiff_cl : IsClosed (F \ {x}) :=
        isClosed_iff.2 (Or.inr ⟨fun h ↦ h0F h.1, hFfin.subset sdiff_subset⟩)
      have hcov : F ⊆ {x} ∪ (F \ {x}) := fun y hy ↦ by
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨hy, hyx⟩
      rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible)
        {x} (F \ {x}) hxsing_cl hdiff_cl hcov with h1 | h2
      · exact h1.trans subset_closure
      · exact ((h2 hxF).2 rfl).elim

/-- `SpecIntSpace` is Noetherian. -/
instance instNoetherianSpace : NoetherianSpace SpecIntSpace := by
  rw [noetherianSpace_iff_isCompact]
  intro s
  classical
  by_cases hne : s.Nonempty
  · refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
    obtain ⟨x₀, hx₀s⟩ := hne
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov hx₀s)
    rcases hU i₀ with hUi₀ | ⟨_, hfin⟩
    · exact (hUi₀ ▸ hi₀).elim
    · have hrem_fin : (s \ U i₀).Finite := hfin.subset fun y hy ↦ hy.2
      have hchoose : ∀ y : ↥(s \ U i₀), ∃ i, y.val ∈ U i := fun y ↦ mem_iUnion.1 (hcov y.property.1)
      choose idx hidx using hchoose
      let t : Finset _ := insert i₀ (hrem_fin.toFinset.attach.image fun y ↦
        idx ⟨y.val, hrem_fin.mem_toFinset.1 y.property⟩)
      refine ⟨t, fun y hy ↦ ?_⟩
      by_cases hyi₀ : y ∈ U i₀
      · exact mem_biUnion (Finset.mem_insert_self i₀ _) hyi₀
      · have hyrem : y ∈ s \ U i₀ := ⟨hy, hyi₀⟩
        refine mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨⟨y, hrem_fin.mem_toFinset.2 hyrem⟩, Finset.mem_attach _ _, rfl⟩)) ?_
        exact hidx ⟨y, hyrem⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact isCompact_empty

/-- `SpecIntSpace` is countable. -/
instance instCountable : Countable SpecIntSpace :=
  Function.Injective.countable (f := SpecIntSpace.val) fun _ _ h ↦ SpecIntSpace.ext h

/-- `SpecIntSpace` is infinite (there are infinitely many primes). -/
theorem not_finite : ¬Finite SpecIntSpace := by
  rw [not_finite_iff_infinite]
  have hinf : {p : ℕ | Nat.Prime p}.Infinite := Set.infinite_of_forall_exists_gt fun n ↦ by
    obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp, hnp⟩
  have : Infinite {p : ℕ // Nat.Prime p} := hinf.to_subtype
  exact Infinite.of_injective (fun p : {p : ℕ // Nat.Prime p} ↦ (⟨some p⟩ : SpecIntSpace))
    fun _ _ h ↦ Option.some_injective _ (congrArg val h)

/-- `SpecIntSpace` is second countable (it has only countably many open sets). -/
instance instSecondCountableTopology : SecondCountableTopology SpecIntSpace := by
  let ℬ : Set (Set SpecIntSpace) :=
    insert ∅ (range fun F : Finset {p : ℕ // Nat.Prime p} ↦
      ((fun p ↦ (⟨some p⟩ : SpecIntSpace)) '' (F : Set {p : ℕ // Nat.Prime p}))ᶜ)
  have hℬcnt : ℬ.Countable := (countable_range _).insert ∅
  have hℬeq : ℬ = {U : Set SpecIntSpace | IsOpen U} := by
    ext U
    constructor
    · rintro (rfl | ⟨F, rfl⟩)
      · exact isOpen_empty (X := SpecIntSpace)
      · refine Or.inr ⟨?_, ?_⟩
        · rintro ⟨p, _, hp⟩
          exact Option.some_ne_none p (congrArg val hp)
        · rw [compl_compl]
          exact F.finite_toSet.image _
    · rintro (rfl | ⟨h0U, hUfin⟩)
      · exact Or.inl rfl
      · right
        have hsub : Uᶜ ⊆ range (fun p : {p : ℕ // Nat.Prime p} ↦ (⟨some p⟩ : SpecIntSpace)) := by
          intro x hx
          cases hxval : x.val with
          | none => exact (hx (SpecIntSpace.ext hxval ▸ h0U)).elim
          | some p => exact ⟨p, SpecIntSpace.ext hxval.symm⟩
        let f : {p : ℕ // Nat.Prime p} → SpecIntSpace := fun p ↦ ⟨some p⟩
        have hfinj : Function.Injective f := fun _ _ h ↦
          Option.some_injective _ (congrArg val h)
        let S : Set {p : ℕ // Nat.Prime p} := f ⁻¹' Uᶜ
        have hSfin : S.Finite := hUfin.preimage hfinj.injOn
        refine ⟨hSfin.toFinset, ?_⟩
        ext x
        simp only [mem_compl_iff, mem_image, Finset.mem_coe, hSfin.mem_toFinset, mem_preimage, S, f]
        constructor
        · intro h
          by_contra hxU
          obtain ⟨p, hp⟩ := hsub hxU
          have hpU : (⟨some p⟩ : SpecIntSpace) ∉ U := by
            dsimp only at hp
            rwa [hp]
          exact h ⟨p, hpU, hp⟩
        · rintro hxU ⟨p, hp, rfl⟩
          exact hp hxU
  have hℬbasis : IsTopologicalBasis ℬ := by
    rw [hℬeq]
    exact isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h) fun _ U hx hU ↦ ⟨U, hU, hx, Subset.rfl⟩
  exact ⟨⟨ℬ, hℬcnt, hℬbasis.eq_generateFrom⟩⟩

/-- `SpecIntSpace` is not a $C$-space. -/
theorem not_cSpace : ¬CSpace SpecIntSpace := fun h ↦ by
  obtain ⟨y, _, hmem⟩ := h.exists_mem_interior_saturation univ isOpen_univ ⟨none⟩ trivial
  obtain ⟨U, hUsat, hUopen, h0U⟩ := mem_interior.1 hmem
  have hsat_fin : (saturation ({y} : Set SpecIntSpace)).Finite := by
    have hsub : saturation ({y} : Set SpecIntSpace) ⊆ {y, ⟨none⟩} := by
      intro z hz
      rw [saturation_singleton_eq, mem_ofPred_eq, specLE_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact ((finite_singleton _).insert y).subset hsub
  rcases hUopen with rfl | ⟨_, hUcomp_fin⟩
  · exact h0U
  · have huniv_fin : (univ : Set SpecIntSpace).Finite := by
      rw [← union_compl_self U]
      exact (hsat_fin.subset hUsat).union hUcomp_fin
    exact not_finite (Set.finite_univ_iff.1 huniv_fin)

/-- `SpecIntSpace` does not have the Scott topology of its specialisation order. -/
theorem not_scottTopologySpace : ¬ScottTopologySpace SpecIntSpace := fun h ↦ by
  have hscott : IsScottOpenSpec ({⟨none⟩} : Set SpecIntSpace) := by
    refine ⟨isSaturated_iff_forall_specLE.2 fun x hx y hxy ↦ ?_,
      fun D hDne hDdir s hs hsmem ↦ ?_⟩
    · rw [mem_singleton_iff] at hx
      subst hx
      rcases specLE_iff.1 hxy with rfl | rfl <;> rfl
    · rw [mem_singleton_iff] at hsmem
      subst hsmem
      by_cases h0D : (⟨none⟩ : SpecIntSpace) ∈ D
      · exact ⟨⟨none⟩, h0D, rfl⟩
      · obtain ⟨d, hdD⟩ := hDne
        have hub : ∀ e ∈ D, SpecLE e d := fun e heD ↦ by
          obtain ⟨u, huD, hdu, heu⟩ := hDdir d hdD e heD
          have hu_ne : u ≠ ⟨none⟩ := fun hEq ↦ h0D (hEq ▸ huD)
          have hdu_eq : d = u := (specLE_iff.1 hdu).resolve_right hu_ne
          have heu_eq : e = u := (specLE_iff.1 heu).resolve_right hu_ne
          rw [heu_eq, ← hdu_eq]
          exact specLE_refl d
        have h0d := specLE_iff.1 (hs.2 d hub)
        rcases h0d with hEq | hEq
        · exact (h0D (hEq ▸ hdD)).elim
        · exact (h0D (hEq ▸ hdD)).elim
  have hopen : IsOpen ({⟨none⟩} : Set SpecIntSpace) :=
    (h.isOpen_iff_isScottOpenSpec {⟨none⟩}).2 hscott
  rcases hopen with hEq | ⟨_, hfin⟩
  · have : (⟨none⟩ : SpecIntSpace) ∈ (∅ : Set SpecIntSpace) := hEq ▸ rfl
    exact this
  · have huniv_fin : (univ : Set SpecIntSpace).Finite := by
      rw [← union_compl_self ({⟨none⟩} : Set SpecIntSpace)]
      exact (finite_singleton _).union hfin
    exact not_finite (Set.finite_univ_iff.1 huniv_fin)

/-- `SpecIntSpace` is not $T_D$ (the generic point `{none}` is not locally closed). -/
theorem not_tdSpace : ¬TDSpace SpecIntSpace := fun h ↦ by
  obtain ⟨U, F, hU, hF, hEq⟩ := h.isLocallyClosed_singleton ⟨none⟩
  have h0UF : (⟨none⟩ : SpecIntSpace) ∈ U ∩ F := hEq.symm ▸ mem_singleton _
  have hFuniv : F = univ := by
    rcases isClosed_iff.1 hF with rfl | ⟨h0F, _⟩
    · rfl
    · exact (h0F h0UF.2).elim
  rw [hFuniv, inter_univ] at hEq
  have hopen : IsOpen ({⟨none⟩} : Set SpecIntSpace) := hEq ▸ hU
  rcases hopen with hEmp | ⟨_, hfin⟩
  · have : (⟨none⟩ : SpecIntSpace) ∈ (∅ : Set SpecIntSpace) := hEmp ▸ rfl
    exact this
  · have huniv_fin : (univ : Set SpecIntSpace).Finite := by
      rw [← union_compl_self ({⟨none⟩} : Set SpecIntSpace)]
      exact (finite_singleton _).union hfin
    exact not_finite (Set.finite_univ_iff.1 huniv_fin)

/-- `SpecIntSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space SpecIntSpace := fun _ ↦ not_tdSpace tdSpace_of_t1Space

/-- `SpecIntSpace` is well-filtered. -/
instance instWellFilteredSpace : WellFilteredSpace SpecIntSpace :=
  wellFilteredSpace_of_soberSpace

/-- `SpecIntSpace` is a $d$-space. -/
instance instDSpace : DSpace SpecIntSpace := dSpace_of_wellFilteredSpace

/-- `SpecIntSpace` is coherent. -/
instance instCoherentSpace : CoherentSpace SpecIntSpace := coherentSpace_of_noetherianSpace

/-- `SpecIntSpace` has a basis of compact open sets (every open set is compact). -/
instance instPrespectralSpace : PrespectralSpace SpecIntSpace where
  isTopologicalBasis :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun _ U hx hU ↦
      ⟨U, ⟨hU, NoetherianSpace.isCompact U⟩, hx, Subset.rfl⟩

/-- `SpecIntSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace SpecIntSpace :=
  locallyCompactSpace_of_prespectralSpace

/-- `SpecIntSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace SpecIntSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `SpecIntSpace` is a Baire space. -/
instance instBaireSpace : BaireSpace SpecIntSpace := baireSpace_of_locallyCompact_of_sober

/-- `SpecIntSpace` is not a $B$-space. -/
theorem not_bSpace : ¬BSpace SpecIntSpace := fun _ ↦ not_cSpace cSpace_of_bSpace

/-- `SpecIntSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete SpecIntSpace := fun _ ↦
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `SpecIntSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace SpecIntSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `SpecIntSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space SpecIntSpace := not_t2Space_of_not_t1Space not_t1Space

/-- `SpecIntSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace SpecIntSpace := by
  have h2prime : Nat.Prime 2 := Nat.prime_two
  let p2 : SpecIntSpace := ⟨some ⟨2, h2prime⟩⟩
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_)
    (show IsOpen ({p2}ᶜ : Set SpecIntSpace) from
      Or.inr ⟨fun h ↦ Option.some_ne_none _ (congrArg val (mem_singleton_iff.1 h).symm), by simp⟩)
    (show (⟨none⟩ : SpecIntSpace) ∈ ({p2}ᶜ : Set SpecIntSpace) from
      fun h ↦ Option.some_ne_none _ (congrArg val (mem_singleton_iff.1 h).symm)) ?_
  · rcases hC.2 with rfl | ⟨h0C, _⟩
    · exact Or.inl rfl
    · rcases isClosed_iff.1 hC.1 with rfl | ⟨h0not, _⟩
      · exact Or.inr rfl
      · exact (h0not h0C).elim
  · intro hEq
    have : p2 ∈ ({p2}ᶜ : Set SpecIntSpace) := by rw [hEq]; trivial
    exact this rfl

end SpecIntSpace

/-! ### 8. `CantorTwoOriginsSpace` -/

/-- Cantor space `ℕ → Bool` with two origins: `some f` for `f : ℕ → Bool` and a second origin
`none` sharing punctured neighbourhoods with `some (fun _ ↦ false)`. -/
@[ext]
structure CantorTwoOriginsSpace : Type where
  /-- The underlying point (`some f` for the first copy, `none` for the second origin). -/
  val : Option (ℕ → Bool)

namespace CantorTwoOriginsSpace

/-- The origin sequence `fun _ ↦ false` in `ℕ → Bool`. -/
def zeroSeq : ℕ → Bool := fun _ ↦ false

/-- Embedding of the first copy of Cantor space `ℕ → Bool`. -/
def ι₁ (f : ℕ → Bool) : CantorTwoOriginsSpace := ⟨some f⟩

/-- Embedding of the second copy of Cantor space `ℕ → Bool`, mapping `zeroSeq` to `none`. -/
noncomputable def ι₂ (f : ℕ → Bool) : CantorTwoOriginsSpace :=
  by classical exact if f = zeroSeq then ⟨none⟩ else ⟨some f⟩

private theorem ι₁_injective : Function.Injective ι₁ := fun _ _ h ↦
  Option.some_injective _ (congrArg val h)

private theorem ι₂_injective : Function.Injective ι₂ := by
  classical
  intro f g h
  simp only [ι₂] at h
  by_cases hf : f = zeroSeq <;> by_cases hg : g = zeroSeq
  · exact hf.trans hg.symm
  · simp [hf, hg] at h
  · simp [hf, hg] at h
  · simp only [hf, hg, ↓reduceIte] at h
    exact Option.some_injective _ (congrArg val h)

noncomputable instance : TopologicalSpace CantorTwoOriginsSpace where
  IsOpen U := IsOpen (ι₁ ⁻¹' U) ∧ IsOpen (ι₂ ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter _ _ hs ht := ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩
  isOpen_sUnion _ hS :=
    ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU ↦ (hS U hU).1,
     by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU ↦ (hS U hU).2⟩

/-- `CantorTwoOriginsSpace` is nonempty. -/
instance instNonempty : Nonempty CantorTwoOriginsSpace := ⟨⟨none⟩⟩

/-- A set in `CantorTwoOriginsSpace` is open iff its preimages under `ι₁` and `ι₂` are open. -/
theorem isOpen_iff {U : Set CantorTwoOriginsSpace} :
    IsOpen U ↔ IsOpen (ι₁ ⁻¹' U) ∧ IsOpen (ι₂ ⁻¹' U) := Iff.rfl

/-- `ι₁` is continuous. -/
theorem continuous_ι₁ : Continuous ι₁ := continuous_def.2 fun _ hU ↦ hU.1

/-- `ι₂` is continuous. -/
theorem continuous_ι₂ : Continuous ι₂ := continuous_def.2 fun _ hU ↦ hU.2

/-- `ι₁` is an open map. -/
theorem isOpenMap_ι₁ : IsOpenMap ι₁ := by
  classical
  intro V hV
  rw [isOpen_iff]
  refine ⟨by rwa [preimage_image_eq V ι₁_injective], ?_⟩
  have hpre : ι₂ ⁻¹' (ι₁ '' V) = V \ {zeroSeq} := by
    ext f
    simp only [mem_preimage, mem_image, Set.mem_sdiff, mem_singleton_iff, ι₁, ι₂]
    by_cases hf : f = zeroSeq
    · simp [hf]
    · simp [hf]
  rw [hpre]
  exact hV.sdiff isClosed_singleton

/-- `ι₂` is an open map. -/
theorem isOpenMap_ι₂ : IsOpenMap ι₂ := by
  classical
  intro V hV
  rw [isOpen_iff]
  refine ⟨?_, by rwa [preimage_image_eq V ι₂_injective]⟩
  have hpre : ι₁ ⁻¹' (ι₂ '' V) = V \ {zeroSeq} := by
    ext f
    simp only [mem_preimage, mem_image, Set.mem_sdiff, mem_singleton_iff, ι₁, ι₂]
    by_cases hf : f = zeroSeq
    · subst hf
      simp only [not_true_eq_false, and_false, iff_false, not_exists, not_and]
      intro g _
      by_cases hg : g = zeroSeq
      · simp [hg]
      · intro hEq
        simp only [hg, ↓reduceIte, CantorTwoOriginsSpace.mk.injEq, Option.some.injEq] at hEq
    · constructor
      · rintro ⟨g, hgV, hEq⟩
        by_cases hg : g = zeroSeq
        · simp [hg] at hEq
        · simp only [hg, ↓reduceIte, CantorTwoOriginsSpace.mk.injEq, Option.some.injEq] at hEq
          exact ⟨hEq ▸ hgV, hf⟩
      · rintro ⟨hfV, _⟩
        exact ⟨f, hfV, by simp [hf]⟩
  rw [hpre]
  exact hV.sdiff isClosed_singleton

/-- `ι₁` is an open embedding. -/
theorem isOpenEmbedding_ι₁ : IsOpenEmbedding ι₁ :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_ι₁ ι₁_injective isOpenMap_ι₁

/-- `ι₂` is an open embedding. -/
theorem isOpenEmbedding_ι₂ : IsOpenEmbedding ι₂ :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_ι₂ ι₂_injective isOpenMap_ι₂

private theorem range_ι₁_union_range_ι₂ : range ι₁ ∪ range ι₂ = univ := by
  classical
  ext ⟨x⟩
  simp only [mem_union, mem_range, mem_univ, iff_true]
  cases x with
  | none => exact Or.inr ⟨zeroSeq, by simp [ι₂]⟩
  | some f => exact Or.inl ⟨f, rfl⟩

/-- Every open neighbourhood of `zeroSeq` in `ℕ → Bool` contains a point different from
`zeroSeq`. -/
private theorem exists_ne_zeroSeq_mem {V : Set (ℕ → Bool)} (hV : IsOpen V) (h0 : zeroSeq ∈ V) :
    ∃ f ∈ V, f ≠ zeroSeq := by
  have hmem : V ∈ 𝓝 zeroSeq := hV.mem_nhds h0
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hmem
  let k : ℕ := hIfin.toFinset.sup id + 1
  let f : ℕ → Bool := fun n ↦ decide (n = k)
  have hf_ne : f ≠ zeroSeq := fun hEq ↦ by
    have : f k = zeroSeq k := congrFun hEq k
    simp [f, zeroSeq] at this
  have hf_mem : f ∈ V := by
    apply hsub
    intro i hi
    have hiF : i ∈ hIfin.toFinset := hIfin.mem_toFinset.2 hi
    have hik : i ≠ k := Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hiF))
    have hfi : f i = zeroSeq i := by simp [f, zeroSeq, hik]
    rw [hfi]
    exact mem_of_mem_nhds (ht i)
  exact ⟨f, hf_mem, hf_ne⟩

/-- `CantorTwoOriginsSpace` is $T_1$. -/
instance instT1Space : T1Space CantorTwoOriginsSpace where
  t1 x := by
    rw [← isOpen_compl_iff, isOpen_iff]
    constructor
    · have hfin : (ι₁ ⁻¹' ({x} : Set CantorTwoOriginsSpace)).Subsingleton :=
        subsingleton_singleton.preimage ι₁_injective
      rw [preimage_compl, isOpen_compl_iff]
      exact hfin.finite.isClosed
    · have hfin : (ι₂ ⁻¹' ({x} : Set CantorTwoOriginsSpace)).Subsingleton :=
        subsingleton_singleton.preimage ι₂_injective
      rw [preimage_compl, isOpen_compl_iff]
      exact hfin.finite.isClosed

/-- `CantorTwoOriginsSpace` is compact. -/
instance instCompactSpace : CompactSpace CantorTwoOriginsSpace where
  isCompact_univ := by
    rw [← range_ι₁_union_range_ι₂]
    exact (isCompact_range continuous_ι₁).union (isCompact_range continuous_ι₂)

/-- `CantorTwoOriginsSpace` is sober (it is covered by two Hausdorff open sets). -/
instance instSoberSpace : SoberSpace CantorTwoOriginsSpace where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    have hstep : ∀ {ι : (ℕ → Bool) → CantorTwoOriginsSpace}, IsOpenEmbedding ι →
        (F ∩ range ι).Nonempty → ∃ x, IsGenericPoint x F := fun {ι} hι hne ↦ by
      have hpre_irr : IsIrreducible (ι ⁻¹' F) := by
        refine ⟨?_, ?_⟩
        · obtain ⟨_, hyF, ⟨f, rfl⟩⟩ := hne
          exact ⟨f, hyF⟩
        · intro U V hU hV hFU hFV
          obtain ⟨y, hyF, ⟨f, hfU, rfl⟩, ⟨g, hgV, hgEq⟩⟩ := hFirr.isPreirreducible (ι '' U)
            (ι '' V) (hι.isOpenMap U hU) (hι.isOpenMap V hV)
            (by obtain ⟨f, hfF, hfU⟩ := hFU; exact ⟨ι f, hfF, f, hfU, rfl⟩)
            (by obtain ⟨g, hgF, hgV⟩ := hFV; exact ⟨ι g, hgF, g, hgV, rfl⟩)
          have hfg : g = f := hι.injective hgEq
          exact ⟨f, hyF, hfU, hfg ▸ hgV⟩
      have hsub : (ι ⁻¹' F).Subsingleton := by
        intro f hf g hg
        by_contra hfg
        obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hfg
        obtain ⟨h, _, hhU, hhV⟩ :=
          hpre_irr.isPreirreducible U V hU hV ⟨f, hf, hfU⟩ ⟨g, hg, hgV⟩
        exact Set.disjoint_left.1 hdisj hhU hhV
      obtain ⟨f₀, hf₀⟩ := hpre_irr.nonempty
      refine ⟨ι f₀, subset_antisymm (closure_minimal (singleton_subset_iff.2 hf₀) hFcl) ?_⟩
      intro y hyF
      rw [closure_singleton]
      by_contra hne_y
      have hopenW : IsOpen ({ι f₀}ᶜ : Set CantorTwoOriginsSpace) :=
        isClosed_singleton.isOpen_compl
      obtain ⟨z, hzF, hzW, ⟨g, rfl⟩⟩ := hFirr.isPreirreducible ({ι f₀}ᶜ) (range ι)
        hopenW hι.isOpen_range ⟨y, hyF, hne_y⟩ hne
      have hgf₀ : g = f₀ := hsub hzF hf₀
      exact hzW (hgf₀ ▸ rfl)
    obtain ⟨x, hxF⟩ := hFirr.nonempty
    have hxmem : x ∈ range ι₁ ∪ range ι₂ := by rw [range_ι₁_union_range_ι₂]; trivial
    rcases hxmem with hx1 | hx2
    · exact hstep isOpenEmbedding_ι₁ ⟨x, hxF, hx1⟩
    · exact hstep isOpenEmbedding_ι₂ ⟨x, hxF, hx2⟩

/-- `CantorTwoOriginsSpace` has a basis of compact open sets (`PrespectralSpace`). -/
instance instPrespectralSpace : PrespectralSpace CantorTwoOriginsSpace where
  isTopologicalBasis := by
    have hclopen := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1
      (inferInstance : ZeroDimensionalSpace (ℕ → Bool))
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x U hxU hU ↦ ?_
    have hxmem : x ∈ range ι₁ ∪ range ι₂ := by rw [range_ι₁_union_range_ι₂]; trivial
    rcases hxmem with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · obtain ⟨C, hCcl, hfC, hCU⟩ := hclopen.exists_subset_of_mem_open hxU hU.1
      refine ⟨ι₁ '' C, ⟨isOpenMap_ι₁ C hCcl.2, hCcl.1.isCompact.image continuous_ι₁⟩,
        ⟨f, hfC, rfl⟩, ?_⟩
      rintro _ ⟨g, hgC, rfl⟩
      exact hCU hgC
    · obtain ⟨C, hCcl, hfC, hCU⟩ := hclopen.exists_subset_of_mem_open hxU hU.2
      refine ⟨ι₂ '' C, ⟨isOpenMap_ι₂ C hCcl.2, hCcl.1.isCompact.image continuous_ι₂⟩,
        ⟨f, hfC, rfl⟩, ?_⟩
      rintro _ ⟨g, hgC, rfl⟩
      exact hCU hgC

/-- `CantorTwoOriginsSpace` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology CantorTwoOriginsSpace := by
  obtain ⟨ℬ, hℬcnt, _, hℬbasis⟩ := exists_countable_basis (ℕ → Bool)
  let ℬ' : Set (Set CantorTwoOriginsSpace) :=
    ((fun B ↦ ι₁ '' B) '' ℬ) ∪ ((fun B ↦ ι₂ '' B) '' ℬ)
  have hℬ'cnt : ℬ'.Countable := (hℬcnt.image _).union (hℬcnt.image _)
  have hℬ'basis : IsTopologicalBasis ℬ' := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hxU hU ↦ ?_
    · rintro _ (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · exact isOpenMap_ι₁ B (hℬbasis.isOpen hB)
      · exact isOpenMap_ι₂ B (hℬbasis.isOpen hB)
    · have hxmem : x ∈ range ι₁ ∪ range ι₂ := by rw [range_ι₁_union_range_ι₂]; trivial
      rcases hxmem with ⟨f, rfl⟩ | ⟨f, rfl⟩
      · obtain ⟨B, hB, hfB, hBU⟩ := hℬbasis.exists_subset_of_mem_open hxU hU.1
        refine ⟨ι₁ '' B, Or.inl ⟨B, hB, rfl⟩, ⟨f, hfB, rfl⟩, ?_⟩
        rintro _ ⟨g, hgB, rfl⟩
        exact hBU hgB
      · obtain ⟨B, hB, hfB, hBU⟩ := hℬbasis.exists_subset_of_mem_open hxU hU.2
        refine ⟨ι₂ '' B, Or.inr ⟨B, hB, rfl⟩, ⟨f, hfB, rfl⟩, ?_⟩
        rintro _ ⟨g, hgB, rfl⟩
        exact hBU hgB
  exact ⟨⟨ℬ', hℬ'cnt, hℬ'basis.eq_generateFrom⟩⟩

/-- The two origins `⟨some zeroSeq⟩` and `⟨none⟩` cannot be separated by disjoint open sets. -/
private theorem not_disjoint_open_origins {U V : Set CantorTwoOriginsSpace}
    (hU : IsOpen U) (hV : IsOpen V) (h1 : (⟨some zeroSeq⟩ : CantorTwoOriginsSpace) ∈ U)
    (h2 : (⟨none⟩ : CantorTwoOriginsSpace) ∈ V) : ¬Disjoint U V := by
  classical
  intro hdisj
  have h0U : zeroSeq ∈ ι₁ ⁻¹' U := h1
  have h0V : zeroSeq ∈ ι₂ ⁻¹' V := by
    change ι₂ zeroSeq ∈ V
    simpa [ι₂] using h2
  obtain ⟨f, ⟨hfU, hfV⟩, hf_ne⟩ := exists_ne_zeroSeq_mem (hU.1.inter hV.2) ⟨h0U, h0V⟩
  have hf_in_U : (⟨some f⟩ : CantorTwoOriginsSpace) ∈ U := hfU
  have hf_in_V : (⟨some f⟩ : CantorTwoOriginsSpace) ∈ V := by
    have : ι₂ f ∈ V := hfV
    simpa [ι₂, hf_ne] using this
  exact Set.disjoint_left.1 hdisj hf_in_U hf_in_V

/-- `CantorTwoOriginsSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space CantorTwoOriginsSpace := fun _ ↦ by
  have hne : (⟨some zeroSeq⟩ : CantorTwoOriginsSpace) ≠ ⟨none⟩ := fun h ↦
    Option.some_ne_none zeroSeq (congrArg val h)
  obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := t2_separation hne
  exact not_disjoint_open_origins hU hV h1 h2 hdisj

/-- `CantorTwoOriginsSpace` is not KC (`range ι₁` is compact but not closed). -/
theorem not_kcSpace : ¬KCSpace CantorTwoOriginsSpace := fun h ↦ by
  have hcomp : IsCompact (range ι₁) := isCompact_range continuous_ι₁
  have hcl : IsClosed (range ι₁) := h.isClosed_of_isCompact (range ι₁) hcomp
  have hnot : (⟨none⟩ : CantorTwoOriginsSpace) ∉ range ι₁ := by
    rintro ⟨f, hf⟩
    exact Option.some_ne_none f (congrArg val hf)
  have hdisj : Disjoint (range ι₁) (range ι₁)ᶜ := disjoint_compl_right
  exact not_disjoint_open_origins isOpenEmbedding_ι₁.isOpen_range hcl.isOpen_compl
    ⟨zeroSeq, rfl⟩ hnot hdisj

/-- `CantorTwoOriginsSpace` is not coherent (`range ι₁ ∩ range ι₂` is not compact). -/
theorem not_coherentSpace : ¬CoherentSpace CantorTwoOriginsSpace := fun h ↦ by
  have hcomp : IsCompact (range ι₁ ∩ range ι₂) :=
    h.isCompact_inter (range ι₁) (range ι₂)
      (isCompact_range continuous_ι₁) (isSaturated_of_t1Space _)
      (isCompact_range continuous_ι₂) (isSaturated_of_t1Space _)
  have hpre : ι₁ ⁻¹' (range ι₁ ∩ range ι₂) = ({zeroSeq}ᶜ : Set (ℕ → Bool)) := by
    classical
    ext f
    simp only [mem_preimage, mem_inter_iff, mem_range, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, g, hg⟩ rfl
      by_cases hgz : g = zeroSeq
      · simp [ι₁, ι₂, hgz] at hg
      · simp only [ι₁, ι₂, hgz, ↓reduceIte, CantorTwoOriginsSpace.mk.injEq, Option.some.injEq] at hg
    · intro hf
      exact ⟨⟨f, rfl⟩, ⟨f, by simp [ι₁, ι₂, hf]⟩⟩
  have hsub_comp : IsCompact ({zeroSeq}ᶜ : Set (ℕ → Bool)) := by
    rw [← hpre]
    exact isOpenEmbedding_ι₁.isInducing.isCompact_preimage' hcomp
      (inter_subset_left.trans Subset.rfl)
  have hcl : IsClosed ({zeroSeq}ᶜ : Set (ℕ → Bool)) := hsub_comp.isClosed
  have hopen0 : IsOpen ({zeroSeq} : Set (ℕ → Bool)) := by
    simpa [compl_compl] using hcl.isOpen_compl
  obtain ⟨f, hf, hf_ne⟩ := exists_ne_zeroSeq_mem hopen0 rfl
  exact hf_ne (mem_singleton_iff.1 hf)

/-- `CantorTwoOriginsSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace CantorTwoOriginsSpace := fun h ↦ by
  have hclopen := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 h
  obtain ⟨C, hCcl, h1C, hCr⟩ := hclopen.exists_subset_of_mem_open
    (show (⟨some zeroSeq⟩ : CantorTwoOriginsSpace) ∈ range ι₁ from ⟨zeroSeq, rfl⟩)
    isOpenEmbedding_ι₁.isOpen_range
  have h2not : (⟨none⟩ : CantorTwoOriginsSpace) ∉ C := fun h2C ↦ by
    obtain ⟨f, hf⟩ := hCr h2C
    exact Option.some_ne_none f (congrArg val hf)
  exact not_disjoint_open_origins hCcl.2 hCcl.1.isOpen_compl h1C h2not disjoint_compl_right

/-- `CantorTwoOriginsSpace` is not discrete at `⟨some zeroSeq⟩`. -/
private theorem not_isOpen_singleton_origin :
    ¬IsOpen ({(⟨some zeroSeq⟩ : CantorTwoOriginsSpace)} : Set CantorTwoOriginsSpace) := fun h ↦ by
  have hopen0 : IsOpen ({zeroSeq} : Set (ℕ → Bool)) := by
    have hpre : ι₁ ⁻¹' ({⟨some zeroSeq⟩} : Set CantorTwoOriginsSpace) = {zeroSeq} := by
      ext f
      simp [ι₁]
    rw [← hpre]
    exact h.1
  obtain ⟨f, hf, hf_ne⟩ := exists_ne_zeroSeq_mem hopen0 rfl
  exact hf_ne (mem_singleton_iff.1 hf)

/-- `CantorTwoOriginsSpace` is not a $C$-space. -/
theorem not_cSpace : ¬CSpace CantorTwoOriginsSpace := fun h ↦ by
  obtain ⟨y, hyU, hmem⟩ := h.exists_mem_interior_saturation univ isOpen_univ ⟨some zeroSeq⟩ trivial
  have hsat : saturation ({y} : Set CantorTwoOriginsSpace) = {y} := isSaturated_of_t1Space {y}
  rw [hsat] at hmem
  have hy_eq : (⟨some zeroSeq⟩ : CantorTwoOriginsSpace) = y := interior_subset hmem
  rw [← hy_eq] at hmem
  obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_interior.1 hmem
  have hEq : U = {⟨some zeroSeq⟩} := subset_antisymm hUsub (singleton_subset_iff.2 h0U)
  exact not_isOpen_singleton_origin (hEq ▸ hUopen)

/-- `CantorTwoOriginsSpace` does not have the Scott topology of its specialisation order. -/
theorem not_scottTopologySpace : ¬ScottTopologySpace CantorTwoOriginsSpace := fun h ↦ by
  have : TDSpace CantorTwoOriginsSpace := tdSpace_of_t1Space
  have : AlexandrovDiscrete CantorTwoOriginsSpace := alexandrovDiscrete_of_tdSpace_of_scott
  have : BSpace CantorTwoOriginsSpace := bSpace_of_alexandrovDiscrete
  exact not_cSpace cSpace_of_bSpace

/-- `CantorTwoOriginsSpace` is uncountable. -/
theorem not_countable : ¬Countable CantorTwoOriginsSpace := fun _ ↦
  not_countable_nat_to_bool (Function.Injective.countable ι₁_injective)

/-- `CantorTwoOriginsSpace` is not Noetherian. -/
theorem not_noetherianSpace : ¬NoetherianSpace CantorTwoOriginsSpace := fun _ ↦
  not_countable countable_of_noetherian_of_secondCountable_of_t0

/-- `CantorTwoOriginsSpace` is $T_D$. -/
instance instTDSpace : TDSpace CantorTwoOriginsSpace := tdSpace_of_t1Space

/-- `CantorTwoOriginsSpace` is a $d$-space. -/
instance instDSpace : DSpace CantorTwoOriginsSpace := dSpace_of_t1Space

/-- `CantorTwoOriginsSpace` is well-filtered. -/
instance instWellFilteredSpace : WellFilteredSpace CantorTwoOriginsSpace :=
  wellFilteredSpace_of_soberSpace

/-- `CantorTwoOriginsSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace CantorTwoOriginsSpace :=
  locallyCompactSpace_of_prespectralSpace

/-- `CantorTwoOriginsSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace CantorTwoOriginsSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `CantorTwoOriginsSpace` is a Baire space. -/
instance instBaireSpace : BaireSpace CantorTwoOriginsSpace :=
  baireSpace_of_locallyCompact_of_sober

/-- `CantorTwoOriginsSpace` is not a $B$-space. -/
theorem not_bSpace : ¬BSpace CantorTwoOriginsSpace := fun _ ↦ not_cSpace cSpace_of_bSpace

/-- `CantorTwoOriginsSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete CantorTwoOriginsSpace := fun _ ↦
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `CantorTwoOriginsSpace` is not finite. -/
theorem not_finite : ¬Finite CantorTwoOriginsSpace := fun _ ↦ not_countable inferInstance

end CantorTwoOriginsSpace

/-! ### 9. `AlmostDisjointNoetherianNat` -/

/-- A countable $T_1$ Noetherian space on `List Bool` whose proper closed sets are finite unions
of points and infinite branches `branch f = {List.ofFn (Fin n ↦ f i) | n : ℕ}` for `f : ℕ → Bool`.
Since distinct branches have finite intersection, arbitrary intersections of closed sets reduce to
finite sub-intersections, giving both the closed-set axioms and Noetherianity; meanwhile the
uncountably many branches obstruct first countability. -/
@[ext]
structure AlmostDisjointNoetherianNat : Type where
  /-- The underlying finite binary sequence. -/
  val : List Bool

namespace AlmostDisjointNoetherianNat

/-- The infinite branch of finite prefixes of `f : ℕ → Bool`. -/
def branch (f : ℕ → Bool) : Set AlmostDisjointNoetherianNat :=
  range fun n : ℕ ↦ ⟨List.ofFn fun i : Fin n ↦ f i⟩

private theorem branch_infinite (f : ℕ → Bool) : (branch f).Infinite := by
  refine Set.infinite_range_of_injective fun m n hEq ↦ ?_
  have hlen := congrArg (fun x : AlmostDisjointNoetherianNat ↦ x.val.length) hEq
  simpa using hlen

private theorem branch_inter_finite {f g : ℕ → Bool} (hfg : f ≠ g) :
    (branch f ∩ branch g).Finite := by
  have hex : ∃ k : ℕ, f k ≠ g k := by
    by_contra h
    push Not at h
    exact hfg (funext h)
  obtain ⟨k, hk⟩ := hex
  refine ((Set.finite_Iic k).image
    (fun n : ℕ ↦ (⟨List.ofFn fun i : Fin n ↦ f i⟩ : AlmostDisjointNoetherianNat))).subset ?_
  rintro x ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
  have hlen : n = m := by
    have := congrArg (fun z : AlmostDisjointNoetherianNat ↦ z.val.length) hn
    simpa using this
  subst hlen
  have hnk : n ≤ k := by
    by_contra hlt
    push Not at hlt
    have hget := congrArg (fun z : AlmostDisjointNoetherianNat ↦ z.val[k]?) hn
    simp [hlt] at hget
    exact hk hget.symm
  exact ⟨n, hnk, rfl⟩

/-- Proper closed sets are finite unions of points and branches; the whole space is also closed. -/
def IsClosedPred (C : Set AlmostDisjointNoetherianNat) : Prop :=
  C = univ ∨ ∃ (F : Set AlmostDisjointNoetherianNat) (S : Finset (ℕ → Bool)),
    F.Finite ∧ C = F ∪ ⋃ f ∈ S, branch f

private theorem branch_inter_closed_finite_of_not_mem {F : Set AlmostDisjointNoetherianNat}
    (hF : F.Finite) {S : Finset (ℕ → Bool)} {g : ℕ → Bool} (hg : g ∉ S) :
    (branch g ∩ (F ∪ ⋃ f ∈ S, branch f)).Finite := by
  rw [inter_union_distrib_left]
  refine (hF.subset inter_subset_right).union ?_
  rw [inter_iUnion₂]
  exact S.finite_toSet.biUnion fun f hf ↦ branch_inter_finite fun hEq ↦ hg (hEq ▸ hf)

private theorem not_branch_subset_of_not_mem {F : Set AlmostDisjointNoetherianNat}
    (hF : F.Finite) {S : Finset (ℕ → Bool)} {g : ℕ → Bool} (hg : g ∉ S) :
    ¬ (branch g ⊆ F ∪ ⋃ f ∈ S, branch f) := fun hsub ↦ by
  have hEq : branch g ∩ (F ∪ ⋃ f ∈ S, branch f) = branch g := inter_eq_left.2 hsub
  exact branch_infinite g (hEq ▸ branch_inter_closed_finite_of_not_mem hF hg)

/-- Every intersection of sets satisfying `IsClosedPred` equals a finite sub-intersection and
satisfies `IsClosedPred`. -/
theorem sInter_closedPred_finite_sub {𝒞 : Set (Set AlmostDisjointNoetherianNat)}
    (h𝒞 : ∀ C ∈ 𝒞, IsClosedPred C) :
    IsClosedPred (⋂₀ 𝒞) ∧ ∃ ℱ ⊆ 𝒞, ℱ.Finite ∧ ⋂₀ ℱ = ⋂₀ 𝒞 := by
  classical
  by_cases hall : ∀ C ∈ 𝒞, C = univ
  · have hEq : ⋂₀ 𝒞 = univ := by
      ext x
      simp only [mem_sInter, mem_univ, iff_true]
      intro C hC
      rw [hall C hC]
      trivial
    exact ⟨Or.inl hEq, ∅, empty_subset 𝒞, finite_empty, by simp [hEq]⟩
  · push Not at hall
    obtain ⟨C₀, hC₀𝒞, hC₀ne⟩ := hall
    obtain ⟨F₀, S₀, hF₀fin, hC₀eq⟩ := (h𝒞 C₀ hC₀𝒞).resolve_left hC₀ne
    let S₁ : Finset (ℕ → Bool) := S₀.filter fun f ↦ ∀ C ∈ 𝒞, branch f ⊆ C
    let S₂ : Finset (ℕ → Bool) := S₀.filter fun f ↦ ¬ (∀ C ∈ 𝒞, branch f ⊆ C)
    have hmiss : ∀ f : S₂, ∃ C ∈ 𝒞, ¬ (branch f.val ⊆ C) := fun f ↦ by
      have hf := (Finset.mem_filter.1 f.property).2
      push Not at hf
      exact hf
    choose C_f hC_f𝒞 hC_fmiss using hmiss
    let ℱ₁ : Set (Set AlmostDisjointNoetherianNat) :=
      insert C₀ (range fun f : S₂ ↦ C_f f)
    have hℱ₁sub : ℱ₁ ⊆ 𝒞 := insert_subset hC₀𝒞 (range_subset_iff.2 hC_f𝒞)
    have hℱ₁fin : ℱ₁.Finite := (finite_range _).insert C₀
    have hrem_fin : (⋂₀ ℱ₁ \ ⋃ f ∈ S₁, branch f).Finite := by
      have hsub : ⋂₀ ℱ₁ \ ⋃ f ∈ S₁, branch f ⊆ F₀ ∪ ⋃ f : S₂, (branch f.val ∩ C_f f) := by
        intro x ⟨hxℱ₁, hxnotS₁⟩
        have hxC₀ : x ∈ F₀ ∪ ⋃ f ∈ S₀, branch f := hC₀eq ▸ hxℱ₁ C₀ (mem_insert C₀ _)
        rcases hxC₀ with hxF₀ | hxS₀
        · exact Or.inl hxF₀
        · obtain ⟨f, hfS₀, hxf⟩ := mem_iUnion₂.1 hxS₀
          by_cases hfS₁ : f ∈ S₁
          · exact (hxnotS₁ (mem_iUnion₂.2 ⟨f, hfS₁, hxf⟩)).elim
          · have hfS₂ : f ∈ S₂ :=
              Finset.mem_filter.2 ⟨hfS₀, fun hall' ↦ hfS₁ (Finset.mem_filter.2 ⟨hfS₀, hall'⟩)⟩
            have hxCf : x ∈ C_f ⟨f, hfS₂⟩ :=
              hxℱ₁ (C_f ⟨f, hfS₂⟩) (mem_insert_of_mem _ ⟨⟨f, hfS₂⟩, rfl⟩)
            exact Or.inr (mem_iUnion.2 ⟨⟨f, hfS₂⟩, hxf, hxCf⟩)
      refine (hF₀fin.union (finite_iUnion fun f : S₂ ↦ ?_)).subset hsub
      rcases h𝒞 (C_f f) (hC_f𝒞 f) with hEq | ⟨F', S', hF'fin, hEq⟩
      · exact (hC_fmiss f (hEq.symm ▸ subset_univ _)).elim
      · have hfnot : f.val ∉ S' := fun hmem ↦
          hC_fmiss f (hEq.symm ▸ subset_union_of_subset_right (subset_biUnion_of_mem hmem) F')
        rw [hEq]
        exact branch_inter_closed_finite_of_not_mem hF'fin hfnot
    have hS₁sub : (⋃ f ∈ S₁, branch f) ⊆ ⋂₀ 𝒞 := by
      intro x hx C hC
      obtain ⟨f, hfS₁, hxf⟩ := mem_iUnion₂.1 hx
      exact (Finset.mem_filter.1 hfS₁).2 C hC hxf
    have hdiff_fin : (⋂₀ ℱ₁ \ ⋂₀ 𝒞).Finite :=
      hrem_fin.subset (sdiff_subset_sdiff_right hS₁sub)
    have hchoose_pt : ∀ x : ↥(⋂₀ ℱ₁ \ ⋂₀ 𝒞), ∃ C ∈ 𝒞, x.val ∉ C := fun x ↦ by
      have hx := x.property.2
      rw [mem_sInter] at hx
      push Not at hx
      exact hx
    choose C_x hC_x𝒞 hC_xnot using hchoose_pt
    let ℱ : Set (Set AlmostDisjointNoetherianNat) := ℱ₁ ∪ range C_x
    have hℱsub : ℱ ⊆ 𝒞 := union_subset hℱ₁sub (range_subset_iff.2 hC_x𝒞)
    have hℱfin : ℱ.Finite := by
      have : Finite ↥(⋂₀ ℱ₁ \ ⋂₀ 𝒞) := hdiff_fin.to_subtype
      exact hℱ₁fin.union (finite_range C_x)
    have hℱeq : ⋂₀ ℱ = ⋂₀ 𝒞 := by
      refine subset_antisymm ?_ (sInter_subset_sInter hℱsub)
      intro x hxℱ
      by_contra hxnot
      have hxℱ₁ : x ∈ ⋂₀ ℱ₁ := fun C hC ↦ hxℱ C (Or.inl hC)
      have hxCx : x ∈ C_x ⟨x, hxℱ₁, hxnot⟩ := hxℱ _ (Or.inr ⟨⟨x, hxℱ₁, hxnot⟩, rfl⟩)
      exact hC_xnot ⟨x, hxℱ₁, hxnot⟩ hxCx
    have hFstar_fin : (⋂₀ 𝒞 \ ⋃ f ∈ S₁, branch f).Finite :=
      hrem_fin.subset (sdiff_subset_sdiff_left (sInter_subset_sInter hℱ₁sub))
    have hEq_closed : ⋂₀ 𝒞 = (⋂₀ 𝒞 \ ⋃ f ∈ S₁, branch f) ∪ ⋃ f ∈ S₁, branch f :=
      (sdiff_union_of_subset hS₁sub).symm
    exact ⟨Or.inr ⟨⋂₀ 𝒞 \ ⋃ f ∈ S₁, branch f, S₁, hFstar_fin, hEq_closed⟩, ℱ, hℱsub, hℱfin, hℱeq⟩

instance : TopologicalSpace AlmostDisjointNoetherianNat where
  IsOpen U := IsClosedPred Uᶜ
  isOpen_univ := Or.inr ⟨∅, ∅, finite_empty, by simp⟩
  isOpen_inter s t hs ht := by
    classical
    rw [compl_inter]
    rcases hs with h1 | ⟨F₁, S₁, hF₁, h1⟩
    · exact Or.inl (by rw [h1, univ_union])
    · rcases ht with h2 | ⟨F₂, S₂, hF₂, h2⟩
      · exact Or.inl (by rw [h2, union_univ])
      · refine Or.inr ⟨F₁ ∪ F₂, S₁ ∪ S₂, hF₁.union hF₂, ?_⟩
        rw [h1, h2]
        ext x
        simp only [mem_union, mem_iUnion, Finset.mem_union]
        constructor
        · rintro ((hx | ⟨f, hf, hxf⟩) | (hx | ⟨f, hf, hxf⟩))
          · exact Or.inl (Or.inl hx)
          · exact Or.inr ⟨f, Or.inl hf, hxf⟩
          · exact Or.inl (Or.inr hx)
          · exact Or.inr ⟨f, Or.inr hf, hxf⟩
        · rintro ((hx | hx) | ⟨f, hf | hf, hxf⟩)
          · exact Or.inl (Or.inl hx)
          · exact Or.inr (Or.inl hx)
          · exact Or.inl (Or.inr ⟨f, hf, hxf⟩)
          · exact Or.inr (Or.inr ⟨f, hf, hxf⟩)
  isOpen_sUnion S hS := by
    rw [compl_sUnion, sInter_image]
    have hmem : ∀ C ∈ (compl '' S), IsClosedPred C := by
      rintro _ ⟨U, hUS, rfl⟩
      exact hS U hUS
    simpa [sInter_image] using (sInter_closedPred_finite_sub hmem).1

/-- `AlmostDisjointNoetherianNat` is nonempty. -/
instance instNonempty : Nonempty AlmostDisjointNoetherianNat := ⟨⟨[]⟩⟩

/-- Characterisation of closed sets in `AlmostDisjointNoetherianNat`. -/
theorem isClosed_iff {C : Set AlmostDisjointNoetherianNat} :
    IsClosed C ↔ C = univ ∨ ∃ (F : Set AlmostDisjointNoetherianNat) (S : Finset (ℕ → Bool)),
      F.Finite ∧ C = F ∪ ⋃ f ∈ S, branch f := by
  rw [← isOpen_compl_iff]
  change IsClosedPred Cᶜᶜ ↔ _
  rw [compl_compl]
  rfl

/-- `AlmostDisjointNoetherianNat` is $T_1$. -/
instance instT1Space : T1Space AlmostDisjointNoetherianNat where
  t1 x := isClosed_iff.2 (Or.inr ⟨{x}, ∅, finite_singleton x, by simp⟩)

/-- `AlmostDisjointNoetherianNat` is Noetherian (every open set is compact because every
intersection of closed sets equals a finite sub-intersection). -/
instance instNoetherianSpace : NoetherianSpace AlmostDisjointNoetherianNat := by
  rw [noetherianSpace_iff_opens]
  intro O
  refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
  classical
  let 𝒞 : Set (Set AlmostDisjointNoetherianNat) := range fun i ↦ (U i)ᶜ
  have h𝒞 : ∀ C ∈ 𝒞, IsClosedPred C := by
    rintro _ ⟨i, rfl⟩
    exact isClosed_iff.1 (hU i).isClosed_compl
  obtain ⟨_, ℱ, hℱsub, hℱfin, hℱeq⟩ := sInter_closedPred_finite_sub h𝒞
  have hchoose : ∀ C : ℱ, ∃ i, (U i)ᶜ = C.val := fun C ↦ hℱsub C.property
  choose idx hidx using hchoose
  let t : Finset _ := hℱfin.toFinset.attach.image fun C ↦
    idx ⟨C.val, hℱfin.mem_toFinset.1 C.property⟩
  refine ⟨t, fun x hxO ↦ ?_⟩
  by_contra hxnot
  have hxInterℱ : x ∈ ⋂₀ ℱ := fun C hCℱ ↦ by
    let i := idx ⟨C, hCℱ⟩
    have hi_mem : i ∈ t := Finset.mem_image.2
      ⟨⟨C, hℱfin.mem_toFinset.2 hCℱ⟩, Finset.mem_attach _ _, rfl⟩
    have hxi : x ∉ U i := fun h ↦ hxnot (mem_biUnion hi_mem h)
    have hCi : (U i)ᶜ = C := hidx ⟨C, hCℱ⟩
    exact hCi ▸ hxi
  rw [hℱeq] at hxInterℱ
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov hxO)
  exact hxInterℱ (U i)ᶜ ⟨i, rfl⟩ hxi

/-- `AlmostDisjointNoetherianNat` is countable. -/
instance instCountable : Countable AlmostDisjointNoetherianNat :=
  Function.Injective.countable (f := AlmostDisjointNoetherianNat.val)
    fun _ _ h ↦ AlmostDisjointNoetherianNat.ext h

/-- `AlmostDisjointNoetherianNat` is infinite (not finite). -/
theorem not_finite : ¬Finite AlmostDisjointNoetherianNat := by
  rw [not_finite_iff_infinite]
  exact Infinite.of_injective
    (fun n : ℕ ↦ (⟨List.replicate n false⟩ : AlmostDisjointNoetherianNat)) fun m n hEq ↦ by
      have hlen := congrArg (fun x : AlmostDisjointNoetherianNat ↦ x.val.length) hEq
      simpa using hlen

/-- `AlmostDisjointNoetherianNat` is not well-filtered (cofinite sets form a filtered family of
compact saturated sets with empty intersection). -/
theorem not_wellFilteredSpace : ¬WellFilteredSpace AlmostDisjointNoetherianNat := fun h ↦ by
  let 𝒦 : Set (Set AlmostDisjointNoetherianNat) := {K | Kᶜ.Finite}
  have h𝒦ne : 𝒦.Nonempty := ⟨univ, by simp [𝒦]⟩
  have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := fun K₁ hK₁ K₂ hK₂ ↦
    ⟨K₁ ∩ K₂, by simpa [𝒦, compl_inter] using hK₁.union hK₂,
      inter_subset_left, inter_subset_right⟩
  have h𝒦prop : ∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K := fun K _ ↦
    ⟨NoetherianSpace.isCompact K, isSaturated_of_t1Space K⟩
  have hinter : ⋂₀ 𝒦 ⊆ (∅ : Set AlmostDisjointNoetherianNat) := fun x hx ↦
    hx ({x}ᶜ) (by simp [𝒦]) rfl
  obtain ⟨K, hK𝒦, hKempty⟩ :=
    h.exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦prop ∅ isOpen_empty hinter
  have hKeq : K = ∅ := subset_empty_iff.1 hKempty
  have huniv_fin : (univ : Set AlmostDisjointNoetherianNat).Finite := by
    have : Kᶜ.Finite := hK𝒦
    simpa [hKeq] using this
  exact not_finite (Set.finite_univ_iff.1 huniv_fin)

/-- `AlmostDisjointNoetherianNat` is not sober. -/
theorem not_soberSpace : ¬SoberSpace AlmostDisjointNoetherianNat := fun _ ↦
  not_wellFilteredSpace wellFilteredSpace_of_soberSpace

/-- `AlmostDisjointNoetherianNat` is not first countable (at `⟨[true]⟩`). -/
theorem not_firstCountableTopology :
    ¬FirstCountableTopology AlmostDisjointNoetherianNat := fun h ↦ by
  let x₁ : AlmostDisjointNoetherianNat := ⟨[true]⟩
  have := h.nhds_generated_countable x₁
  obtain ⟨V, hVbasis⟩ := Filter.exists_antitone_basis (𝓝 x₁)
  have hstep : ∀ n : ℕ, ∃ (F : Set AlmostDisjointNoetherianNat) (S : Finset (ℕ → Bool)),
      F.Finite ∧ (F ∪ ⋃ f ∈ S, branch f)ᶜ ⊆ V n := fun n ↦ by
    obtain ⟨U, hUV, hUopen, hx₁U⟩ := mem_nhds_iff.1 (hVbasis.mem n)
    rcases isClosed_iff.1 hUopen.isClosed_compl with hEq | ⟨F, S, hFfin, hEq⟩
    · have : x₁ ∈ (univ : Set AlmostDisjointNoetherianNat) := trivial
      rw [← hEq] at this
      exact (this hx₁U).elim
    · refine ⟨F, S, hFfin, ?_⟩
      rw [← hEq, compl_compl]
      exact hUV
  choose F S hFfin hsub using hstep
  let used : Set (ℕ → Bool) := ⋃ n : ℕ, (S n : Set (ℕ → Bool))
  have hused_cnt : used.Countable := countable_iUnion fun n ↦ (S n).countable_toSet
  let prep : (ℕ → Bool) → (ℕ → Bool) := fun h k ↦ match k with | 0 => false | m + 1 => h m
  have hprep_inj : Function.Injective prep := fun h₁ h₂ hEq ↦ funext fun m ↦
    congrFun hEq (m + 1)
  have hex_g : ∃ g : ℕ → Bool, g 0 = false ∧ g ∉ used := by
    by_contra hall
    push Not at hall
    have hpre_sub : (univ : Set (ℕ → Bool)) ⊆ prep ⁻¹' used := fun h _ ↦ hall (prep h) rfl
    have hcnt : (univ : Set (ℕ → Bool)).Countable :=
      (hused_cnt.preimage hprep_inj).mono hpre_sub
    exact not_countable_nat_to_bool (Set.countable_univ_iff.1 hcnt)
  obtain ⟨g, hg0, hg_not⟩ := hex_g
  have hbranch_cl : IsClosed (branch g) :=
    isClosed_iff.2 (Or.inr ⟨∅, {g}, finite_empty, by simp⟩)
  have hx₁_not : x₁ ∉ branch g := by
    rintro ⟨n, hn⟩
    have hlen : n = 1 := by
      have := congrArg (fun z : AlmostDisjointNoetherianNat ↦ z.val.length) hn
      simpa [x₁] using this
    subst hlen
    have hhead := congrArg (fun z : AlmostDisjointNoetherianNat ↦ z.val[0]?) hn
    simp [x₁, hg0] at hhead
  have hWnhds : (branch g)ᶜ ∈ 𝓝 x₁ := hbranch_cl.isOpen_compl.mem_nhds hx₁_not
  obtain ⟨n, hn⟩ := hVbasis.mem_iff.1 hWnhds
  have hg_notSn : g ∉ S n := fun hmem ↦ hg_not (mem_iUnion.2 ⟨n, hmem⟩)
  have hnot_sub : ¬ (branch g ⊆ F n ∪ ⋃ f ∈ S n, branch f) :=
    not_branch_subset_of_not_mem (hFfin n) hg_notSn
  rw [not_subset] at hnot_sub
  obtain ⟨y, hybg, hynot⟩ := hnot_sub
  exact (hn (hsub n hynot)) hybg

/-- `AlmostDisjointNoetherianNat` is not second countable. -/
theorem not_secondCountableTopology : ¬SecondCountableTopology AlmostDisjointNoetherianNat :=
  fun _ ↦ not_firstCountableTopology inferInstance

/-- `AlmostDisjointNoetherianNat` is not a Baire space. -/
theorem not_baireSpace : ¬BaireSpace AlmostDisjointNoetherianNat := fun _ ↦
  not_finite finite_of_countable_of_t1_of_noetherian_of_baire

/-- `AlmostDisjointNoetherianNat` is $T_D$. -/
instance instTDSpace : TDSpace AlmostDisjointNoetherianNat := tdSpace_of_t1Space

/-- `AlmostDisjointNoetherianNat` is a $d$-space. -/
instance instDSpace : DSpace AlmostDisjointNoetherianNat := dSpace_of_t1Space

/-- `AlmostDisjointNoetherianNat` is not a $C$-space. -/
theorem not_cSpace : ¬CSpace AlmostDisjointNoetherianNat := fun _ ↦
  have : AlexandrovDiscrete AlmostDisjointNoetherianNat := alexandrovDiscrete_of_tdSpace_of_cSpace
  not_finite finite_of_noetherian_of_alexandrov_of_dSpace

/-- `AlmostDisjointNoetherianNat` does not have the Scott topology of its specialisation order. -/
theorem not_scottTopologySpace : ¬ScottTopologySpace AlmostDisjointNoetherianNat := fun _ ↦
  have : AlexandrovDiscrete AlmostDisjointNoetherianNat :=
    alexandrovDiscrete_of_tdSpace_of_scott
  not_finite finite_of_noetherian_of_alexandrov_of_dSpace

/-- `AlmostDisjointNoetherianNat` is not KC. -/
theorem not_kcSpace : ¬KCSpace AlmostDisjointNoetherianNat := fun _ ↦
  not_finite finite_of_noetherian_of_kcSpace

/-- `AlmostDisjointNoetherianNat` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space AlmostDisjointNoetherianNat := fun _ ↦
  not_kcSpace kcSpace_of_t2Space

/-- `AlmostDisjointNoetherianNat` is coherent. -/
instance instCoherentSpace : CoherentSpace AlmostDisjointNoetherianNat :=
  coherentSpace_of_noetherianSpace

/-- `AlmostDisjointNoetherianNat` has a basis of compact open sets. -/
instance instPrespectralSpace : PrespectralSpace AlmostDisjointNoetherianNat where
  isTopologicalBasis :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun _ U hx hU ↦
      ⟨U, ⟨hU, NoetherianSpace.isCompact U⟩, hx, Subset.rfl⟩

/-- `AlmostDisjointNoetherianNat` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace AlmostDisjointNoetherianNat :=
  locallyCompactSpace_of_prespectralSpace

/-- `AlmostDisjointNoetherianNat` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace AlmostDisjointNoetherianNat :=
  coreCompactSpace_of_locallyCompactSpace

/-- `AlmostDisjointNoetherianNat` is not a $B$-space. -/
theorem not_bSpace : ¬BSpace AlmostDisjointNoetherianNat := fun _ ↦ not_cSpace cSpace_of_bSpace

/-- `AlmostDisjointNoetherianNat` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete AlmostDisjointNoetherianNat := fun _ ↦
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `AlmostDisjointNoetherianNat` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace AlmostDisjointNoetherianNat := by
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_)
    (isClosed_singleton (x := (⟨[]⟩ : AlmostDisjointNoetherianNat))).isOpen_compl
    (show (⟨[true]⟩ : AlmostDisjointNoetherianNat) ∈ ({⟨[]⟩}ᶜ : Set AlmostDisjointNoetherianNat) by
      simp) ?_
  · rcases isClosed_iff.1 hC.1 with rfl | ⟨F₁, S₁, hF₁, hCeq⟩
    · exact Or.inr rfl
    · rcases isClosed_iff.1 hC.2.isClosed_compl with hcompl | ⟨F₂, S₂, hF₂, hCceq⟩
      · exact Or.inl (compl_univ_iff.1 hcompl)
      · exfalso
        classical
        have hex : ∃ g : ℕ → Bool, g ∉ S₁ ∪ S₂ := by
          by_contra hall
          push Not at hall
          have hcnt : (univ : Set (ℕ → Bool)).Countable :=
            (S₁ ∪ S₂).countable_toSet.mono fun g _ ↦ hall g
          exact not_countable_nat_to_bool (Set.countable_univ_iff.1 hcnt)
        obtain ⟨g, hg⟩ := hex
        have hcov : branch g ⊆ (F₁ ∪ F₂) ∪ ⋃ f ∈ (S₁ ∪ S₂), branch f := by
          intro x _
          have hx : x ∈ C ∪ Cᶜ := by simp
          rcases hx with hxC | hxCc
          · rw [hCeq] at hxC
            rcases hxC with hxF₁ | hxS₁
            · exact Or.inl (Or.inl hxF₁)
            · obtain ⟨f, hfS₁, hxf⟩ := mem_iUnion₂.1 hxS₁
              exact Or.inr (mem_iUnion₂.2 ⟨f, Finset.mem_union_left _ hfS₁, hxf⟩)
          · rw [hCceq] at hxCc
            rcases hxCc with hxF₂ | hxS₂
            · exact Or.inl (Or.inr hxF₂)
            · obtain ⟨f, hfS₂, hxf⟩ := mem_iUnion₂.1 hxS₂
              exact Or.inr (mem_iUnion₂.2 ⟨f, Finset.mem_union_right _ hfS₂, hxf⟩)
        exact not_branch_subset_of_not_mem (hF₁.union hF₂) hg hcov
  · intro hEq
    have : (⟨[]⟩ : AlmostDisjointNoetherianNat) ∈ ({⟨[]⟩}ᶜ : Set AlmostDisjointNoetherianNat) := by
      rw [hEq]; trivial
    exact this rfl

end AlmostDisjointNoetherianNat

/-! ### 10. `JohnstoneDcpoSpace` -/

/-- Johnstone's 1981 dcpo `ℕ × (ℕ ∪ {∞})` equipped with its Scott topology: a countable $d$-space
with the Scott topology that is neither well-filtered nor sober nor core-compact. -/
@[ext]
structure JohnstoneDcpoSpace : Type where
  /-- Column index in `ℕ`. -/
  m : ℕ
  /-- Row index in `WithTop ℕ` (`⊤` represents `∞`). -/
  n : WithTop ℕ

namespace JohnstoneDcpoSpace

/-- Johnstone's partial order on `ℕ × WithTop ℕ`. -/
def jle (x y : JohnstoneDcpoSpace) : Prop :=
  (x.m = y.m ∧ x.n ≤ y.n) ∨ (y.n = ⊤ ∧ ∃ k : ℕ, x.n = (k : WithTop ℕ) ∧ k ≤ y.m)

private theorem jle_refl (x : JohnstoneDcpoSpace) : jle x x := Or.inl ⟨rfl, le_rfl⟩

private theorem jle_antisymm {x y : JohnstoneDcpoSpace} (hxy : jle x y) (hyx : jle y x) :
    x = y := by
  rcases hxy with ⟨hm, hn⟩ | ⟨hyn, k, hxn, _⟩
  · rcases hyx with ⟨_, hn'⟩ | ⟨hxn, k, hyn, _⟩
    · exact JohnstoneDcpoSpace.ext hm (le_antisymm hn hn')
    · rw [hxn, hyn] at hn
      exact (WithTop.not_top_le_coe k hn).elim
  · rcases hyx with ⟨_, hn'⟩ | ⟨_, a, hyn', _⟩
    · rw [hyn, hxn] at hn'
      exact (WithTop.not_top_le_coe k hn').elim
    · rw [hyn] at hyn'
      exact (WithTop.top_ne_coe hyn').elim

private theorem jle_trans {x y z : JohnstoneDcpoSpace} (hxy : jle x y) (hyz : jle y z) :
    jle x z := by
  rcases hxy with ⟨hm1, hn1⟩ | ⟨hyn, k, hxn, hkm⟩
  · rcases hyz with ⟨hm2, hn2⟩ | ⟨hzn, k, hyn, hkm⟩
    · exact Or.inl ⟨hm1.trans hm2, le_trans hn1 hn2⟩
    · cases hxn : x.n with
      | top =>
        rw [hxn, hyn] at hn1
        exact (WithTop.not_top_le_coe k hn1).elim
      | coe a =>
        rw [hxn, hyn] at hn1
        have hle : a ≤ k := WithTop.coe_le_coe.1 hn1
        exact Or.inr ⟨hzn, a, hxn, le_trans hle hkm⟩
  · rcases hyz with ⟨hm2, hn2⟩ | ⟨_, a, hyn', _⟩
    · have hzn : z.n = ⊤ := top_unique (hyn ▸ hn2)
      exact Or.inr ⟨hzn, k, hxn, hm2 ▸ hkm⟩
    · rw [hyn] at hyn'
      exact (WithTop.top_ne_coe hyn').elim

private theorem jle_top_iff {m : ℕ} {y : JohnstoneDcpoSpace} :
    jle ⟨m, ⊤⟩ y ↔ y = ⟨m, ⊤⟩ := by
  constructor
  · rintro (⟨hm, hn⟩ | ⟨_, k, hk, _⟩)
    · exact JohnstoneDcpoSpace.ext hm.symm (top_unique hn)
    · exact (WithTop.top_ne_coe hk).elim
  · rintro rfl
    exact jle_refl _

instance : TopologicalSpace JohnstoneDcpoSpace where
  IsOpen U :=
    (∀ x ∈ U, ∀ y, jle x y → y ∈ U) ∧
    (∀ m : ℕ, (⟨m, ⊤⟩ : JohnstoneDcpoSpace) ∈ U → ∃ N : ℕ, ∀ k ≥ N,
      (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ U)
  isOpen_univ := ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨0, fun _ _ ↦ trivial⟩⟩
  isOpen_inter s t hs ht :=
    ⟨fun x hx y hxy ↦ ⟨hs.1 x hx.1 y hxy, ht.1 x hx.2 y hxy⟩,
      fun m hm ↦ by
        obtain ⟨N₁, hN₁⟩ := hs.2 m hm.1
        obtain ⟨N₂, hN₂⟩ := ht.2 m hm.2
        exact ⟨max N₁ N₂, fun k hk ↦ ⟨hN₁ k (le_of_max_le_left hk), hN₂ k (le_of_max_le_right hk)⟩⟩⟩
  isOpen_sUnion S hS :=
    ⟨fun x ⟨U, hUS, hxU⟩ y hxy ↦ ⟨U, hUS, (hS U hUS).1 x hxU y hxy⟩,
      fun m ⟨U, hUS, hmU⟩ ↦ by
        obtain ⟨N, hN⟩ := (hS U hUS).2 m hmU
        exact ⟨N, fun k hk ↦ ⟨U, hUS, hN k hk⟩⟩⟩

/-- `JohnstoneDcpoSpace` is nonempty. -/
instance instNonempty : Nonempty JohnstoneDcpoSpace := ⟨⟨0, ⊤⟩⟩

/-- Characterisation of open sets in `JohnstoneDcpoSpace`. -/
theorem isOpen_iff {U : Set JohnstoneDcpoSpace} :
    IsOpen U ↔ (∀ x ∈ U, ∀ y, jle x y → y ∈ U) ∧
      (∀ m : ℕ, (⟨m, ⊤⟩ : JohnstoneDcpoSpace) ∈ U → ∃ N : ℕ, ∀ k ≥ N,
        (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ U) := Iff.rfl

/-- The specialisation order of `JohnstoneDcpoSpace` coincides with `jle`. -/
theorem specLE_iff {x y : JohnstoneDcpoSpace} : SpecLE x y ↔ jle x y := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    let U : Set JohnstoneDcpoSpace := {z | ¬ jle z y}
    have hUopen : IsOpen U := by
      refine ⟨fun a ha b hab hby ↦ ha (jle_trans hab hby), fun m hm ↦ ?_⟩
      have hne : y ≠ ⟨m, ⊤⟩ := fun hEq ↦ hm (jle_top_iff.2 hEq)
      by_cases hym : y.m = m
      · cases hyval : y.n with
        | top => exact (hne (JohnstoneDcpoSpace.ext hym hyval)).elim
        | coe a =>
          refine ⟨a + 1, fun k hk hle ↦ ?_⟩
          rcases hle with ⟨_, hka⟩ | ⟨hyt, _, _, _⟩
          · rw [hyval] at hka
            exact Nat.not_succ_le_self a (le_trans hk (WithTop.coe_le_coe.1 hka))
          · rw [hyval] at hyt
            exact WithTop.coe_ne_top hyt
      · refine ⟨y.m + 1, fun k hk hle ↦ ?_⟩
        rcases hle with ⟨hmEq, _⟩ | ⟨_, a, hka, hay⟩
        · exact hym hmEq.symm
        · have hak : a = k := WithTop.coe_injective hka.symm
          exact Nat.not_succ_le_self y.m (le_trans hk (hak ▸ hay))
    by_contra hnot
    exact h U hUopen hnot (jle_refl y)
  · intro hxy U hU hxU
    exact hU.1 x hxU y hxy

/-- `JohnstoneDcpoSpace` is $T_0$. -/
instance instT0Space : T0Space JohnstoneDcpoSpace :=
  (t0Space_iff_inseparable JohnstoneDcpoSpace).2 fun _ _ hxy ↦
    jle_antisymm (specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes))
      (specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes))

/-- `JohnstoneDcpoSpace` is a $d$-space. -/
instance instDSpace : DSpace JohnstoneDcpoSpace where
  t0 := inferInstance
  exists_lub_and_mem_closure D hDne hDdir := by
    by_cases hmax : ∃ s ∈ D, ∀ d ∈ D, jle d s
    · obtain ⟨s, hsD, hsmax⟩ := hmax
      exact ⟨s, ⟨fun d hd ↦ specLE_iff.2 (hsmax d hd), fun u hu ↦ hu s hsD⟩, subset_closure hsD⟩
    · have hno_top : ∀ d ∈ D, d.n ≠ ⊤ := fun d hd hdn ↦ by
        apply hmax
        refine ⟨d, hd, fun e he ↦ ?_⟩
        obtain ⟨u, huD, hdu, heu⟩ := hDdir d hd e he
        have hdu' : jle d u := specLE_iff.1 hdu
        have hdeq : d = ⟨d.m, ⊤⟩ := JohnstoneDcpoSpace.ext rfl hdn
        have hueq : u = d := by
          rw [hdeq] at hdu' ⊢
          exact jle_top_iff.1 hdu'
        exact hueq ▸ specLE_iff.1 heu
      obtain ⟨d₀, hd₀D⟩ := hDne
      have hsame_col : ∀ d ∈ D, d.m = d₀.m := fun d hd ↦ by
        obtain ⟨u, huD, hd₀u, hdu⟩ := hDdir d₀ hd₀D d hd
        have hun : u.n ≠ ⊤ := hno_top u huD
        have h1 : d₀.m = u.m := ((specLE_iff.1 hd₀u).resolve_right fun h ↦ hun h.1).1
        have h2 : d.m = u.m := ((specLE_iff.1 hdu).resolve_right fun h ↦ hun h.1).1
        exact h2.trans h1.symm
      have hcofinal : ∀ N : ℕ, ∃ k ≥ N, (⟨d₀.m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ D := by
        intro N
        by_contra hno
        push Not at hno
        classical
        let S : Set ℕ := {k : ℕ | (⟨d₀.m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ D}
        have hSfin : S.Finite := (Set.finite_Iio N).subset fun k hk ↦ by
          by_contra hge
          exact hno k (not_lt.1 hge) hk
        have hSne : S.Nonempty := by
          cases hd₀n : d₀.n with
          | top => exact (hno_top d₀ hd₀D hd₀n).elim
          | coe k =>
            have hEq : d₀ = ⟨d₀.m, (k : WithTop ℕ)⟩ := JohnstoneDcpoSpace.ext rfl hd₀n
            exact ⟨k, by
              change (⟨d₀.m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ D
              exact hEq ▸ hd₀D⟩
        let kmax := hSfin.toFinset.max' (hSfin.toFinset_nonempty.2 hSne)
        have hkmaxD : (⟨d₀.m, (kmax : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ D :=
          hSfin.mem_toFinset.1 (Finset.max'_mem _ _)
        apply hmax
        refine ⟨⟨d₀.m, (kmax : WithTop ℕ)⟩, hkmaxD, fun d hd ↦ ?_⟩
        have hdm : d.m = d₀.m := hsame_col d hd
        cases hdn : d.n with
        | top => exact (hno_top d hd hdn).elim
        | coe k =>
          have hEq : d = ⟨d₀.m, (k : WithTop ℕ)⟩ := JohnstoneDcpoSpace.ext hdm hdn
          have hkS : k ∈ S := by
            change (⟨d₀.m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ D
            exact hEq ▸ hd
          have hkle : k ≤ kmax := Finset.le_max' _ k (hSfin.mem_toFinset.2 hkS)
          exact Or.inl ⟨hdm, by rw [hdn]; exact WithTop.coe_le_coe.2 hkle⟩
      refine ⟨⟨d₀.m, ⊤⟩, ⟨fun d hd ↦ specLE_iff.2 (Or.inl ⟨hsame_col d hd, le_top⟩),
        fun u hu ↦ ?_⟩, ?_⟩
      · obtain ⟨k, hk, hkD⟩ := hcofinal (u.m + 1)
        have hku : jle ⟨d₀.m, (k : WithTop ℕ)⟩ u := specLE_iff.1 (hu _ hkD)
        have hcol : d₀.m = u.m := by
          rcases hku with ⟨hm, _⟩ | ⟨_, a, hka, hau⟩
          · exact hm
          · have hak : a = k := WithTop.coe_injective hka.symm
            exact (Nat.not_succ_le_self u.m (le_trans hk (hak ▸ hau))).elim
        have hun_top : u.n = ⊤ := by
          cases huval : u.n with
          | top => rfl
          | coe a =>
            obtain ⟨k', hk', hk'D⟩ := hcofinal (max (u.m + 1) (a + 1))
            have hku' : jle ⟨d₀.m, (k' : WithTop ℕ)⟩ u := specLE_iff.1 (hu _ hk'D)
            rcases hku' with ⟨_, hle⟩ | ⟨hyt, _, _, _⟩
            · rw [huval] at hle
              exact (Nat.not_succ_le_self a
                (le_trans (le_of_max_le_right hk') (WithTop.coe_le_coe.1 hle))).elim
            · rw [huval] at hyt
              exact (WithTop.coe_ne_top hyt).elim
        exact specLE_iff.2 (Or.inl ⟨hcol, hun_top ▸ le_rfl⟩)
      · rw [mem_closure_iff]
        intro U hU htopU
        obtain ⟨N, hN⟩ := hU.2 d₀.m htopU
        obtain ⟨k, hk, hkD⟩ := hcofinal N
        exact ⟨⟨d₀.m, (k : WithTop ℕ)⟩, hN k hk, hkD⟩

/-- `JohnstoneDcpoSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace JohnstoneDcpoSpace where
  isOpen_iff_isScottOpenSpec U := by
    constructor
    · intro hU
      refine ⟨IsOpen.isSaturated hU, fun D hDne hDdir s hs hsU ↦ ?_⟩
      obtain ⟨s', hs', hs'cl⟩ := DSpace.exists_lub_and_mem_closure D hDne hDdir
      have hEq : s = s' := hs.eq hs'
      rw [hEq] at hsU
      obtain ⟨d, hdU, hdD⟩ := mem_closure_iff.1 hs'cl U hU hsU
      exact ⟨d, hdD, hdU⟩
    · rintro ⟨hsat, hdir⟩
      refine ⟨fun x hx y hxy ↦ isSaturated_iff_forall_specLE.1 hsat x hx y (specLE_iff.2 hxy),
        fun m hmU ↦ ?_⟩
      let D : Set JohnstoneDcpoSpace := range fun k : ℕ ↦ ⟨m, (k : WithTop ℕ)⟩
      have hDne : D.Nonempty := ⟨⟨m, (0 : WithTop ℕ)⟩, 0, rfl⟩
      have hDdir : DirectedOn SpecLE D := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact ⟨⟨m, ((max a b : ℕ) : WithTop ℕ)⟩, ⟨max a b, rfl⟩,
          specLE_iff.2 (Or.inl ⟨rfl, Nat.cast_le.2 (le_max_left a b)⟩),
          specLE_iff.2 (Or.inl ⟨rfl, Nat.cast_le.2 (le_max_right a b)⟩)⟩
      have hDlub : IsSpecLUB D ⟨m, ⊤⟩ := by
        refine ⟨by rintro _ ⟨k, rfl⟩; exact specLE_iff.2 (Or.inl ⟨rfl, le_top⟩), fun u hu ↦ ?_⟩
        have hku := specLE_iff.1 (hu ⟨m, ((u.m + 1 : ℕ) : WithTop ℕ)⟩ ⟨u.m + 1, rfl⟩)
        have hcol : m = u.m := by
          rcases hku with ⟨hm, _⟩ | ⟨_, a, ha, hau⟩
          · exact hm
          · have haeq : a = u.m + 1 := WithTop.coe_injective ha.symm
            rw [haeq] at hau
            exact (Nat.not_succ_le_self u.m hau).elim
        have hun : u.n = ⊤ := by
          cases huval : u.n with
          | top => rfl
          | coe a =>
            have hku' := specLE_iff.1
              (hu ⟨m, ((max (u.m + 1) (a + 1) : ℕ) : WithTop ℕ)⟩ ⟨max (u.m + 1) (a + 1), rfl⟩)
            rcases hku' with ⟨_, hle⟩ | ⟨hyt, _, _, _⟩
            · rw [huval] at hle
              exact (Nat.not_succ_le_self a
                (le_trans (le_max_right _ _) (WithTop.coe_le_coe.1 hle))).elim
            · rw [huval] at hyt
              exact (WithTop.coe_ne_top hyt).elim
        exact specLE_iff.2 (Or.inl ⟨hcol, hun ▸ le_rfl⟩)
      obtain ⟨_, ⟨N, rfl⟩, hNU⟩ := hdir D hDne hDdir ⟨m, ⊤⟩ hDlub hmU
      exact ⟨N, fun k hk ↦
        isSaturated_iff_forall_specLE.1 hsat _ hNU _
          (specLE_iff.2 (Or.inl ⟨rfl, WithTop.coe_le_coe.2 hk⟩))⟩

/-- `JohnstoneDcpoSpace` is countable. -/
instance instCountable : Countable JohnstoneDcpoSpace :=
  Function.Injective.countable (f := fun x : JohnstoneDcpoSpace ↦ (x.m, x.n))
    fun _ _ h ↦ JohnstoneDcpoSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `JohnstoneDcpoSpace` is infinite (not finite). -/
theorem not_finite : ¬Finite JohnstoneDcpoSpace := by
  rw [not_finite_iff_infinite]
  exact Infinite.of_injective (fun m : ℕ ↦ (⟨m, ⊤⟩ : JohnstoneDcpoSpace))
    fun _ _ h ↦ congrArg m h

/-- `JohnstoneDcpoSpace` is not well-filtered: the tail antichains `K r = {⟨m, ⊤⟩ | r ≤ m}` form
a filtered family of compact saturated sets with empty intersection. -/
theorem not_wellFilteredSpace : ¬WellFilteredSpace JohnstoneDcpoSpace := fun h ↦ by
  let K : ℕ → Set JohnstoneDcpoSpace := fun r ↦ {x | x.n = ⊤ ∧ r ≤ x.m}
  let 𝒦 : Set (Set JohnstoneDcpoSpace) := range K
  have h𝒦ne : 𝒦.Nonempty := ⟨K 0, 0, rfl⟩
  have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
    exact ⟨K (max r₁ r₂), ⟨max r₁ r₂, rfl⟩,
      fun x hx ↦ ⟨hx.1, le_of_max_le_left hx.2⟩, fun x hx ↦ ⟨hx.1, le_of_max_le_right hx.2⟩⟩
  have h𝒦prop : ∀ S ∈ 𝒦, IsCompact S ∧ IsSaturated S := by
    rintro _ ⟨r, rfl⟩
    refine ⟨?_, isSaturated_iff_forall_specLE.2 fun x hx y hxy ↦ ?_⟩
    · refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
      classical
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.1
        (hcov (show (⟨r, ⊤⟩ : JohnstoneDcpoSpace) ∈ K r from ⟨rfl, le_rfl⟩))
      obtain ⟨N, hN⟩ := (hU i₀).2 r hi₀
      have htail : ∀ m ≥ N, (⟨m, ⊤⟩ : JohnstoneDcpoSpace) ∈ U i₀ := fun m hm ↦
        (hU i₀).1 ⟨r, (N : WithTop ℕ)⟩ (hN N le_rfl) ⟨m, ⊤⟩ (Or.inr ⟨rfl, N, rfl, hm⟩)
      have hrem_fin : (K r \ U i₀).Finite := by
        refine ((Set.finite_Iio N).image (fun m : ℕ ↦ (⟨m, ⊤⟩ : JohnstoneDcpoSpace))).subset ?_
        rintro ⟨m, n⟩ ⟨⟨hn, _⟩, hnot⟩
        subst hn
        have hlt : m < N := by
          by_contra hge
          push Not at hge
          exact hnot (htail m hge)
        exact ⟨m, hlt, rfl⟩
      have hchoose : ∀ x : ↥(K r \ U i₀), ∃ i, x.val ∈ U i := fun x ↦
        mem_iUnion.1 (hcov x.property.1)
      choose idx hidx using hchoose
      let t : Finset _ := insert i₀ (hrem_fin.toFinset.attach.image fun x ↦
        idx ⟨x.val, hrem_fin.mem_toFinset.1 x.property⟩)
      refine ⟨t, fun x hx ↦ ?_⟩
      by_cases hxi₀ : x ∈ U i₀
      · exact mem_biUnion (Finset.mem_insert_self i₀ _) hxi₀
      · refine mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨⟨x, hrem_fin.mem_toFinset.2 ⟨hx, hxi₀⟩⟩, Finset.mem_attach _ _, rfl⟩)) ?_
        exact hidx ⟨x, hx, hxi₀⟩
    · have hxeq : x = ⟨x.m, ⊤⟩ := JohnstoneDcpoSpace.ext rfl hx.1
      have hyx : y = x := by
        have hxy' : jle x y := specLE_iff.1 hxy
        rw [hxeq] at hxy' ⊢
        exact jle_top_iff.1 hxy'
      exact hyx ▸ hx
  have hinter : ⋂₀ 𝒦 ⊆ (∅ : Set JohnstoneDcpoSpace) := fun x hx ↦ by
    have := hx (K (x.m + 1)) ⟨x.m + 1, rfl⟩
    exact Nat.not_succ_le_self x.m this.2
  obtain ⟨_, ⟨r, rfl⟩, hsub⟩ :=
    h.exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦prop ∅ isOpen_empty hinter
  exact hsub (show (⟨r, ⊤⟩ : JohnstoneDcpoSpace) ∈ K r from ⟨rfl, le_rfl⟩)

/-- `JohnstoneDcpoSpace` is not sober. -/
theorem not_soberSpace : ¬SoberSpace JohnstoneDcpoSpace := fun _ ↦
  not_wellFilteredSpace wellFilteredSpace_of_soberSpace

/-- `JohnstoneDcpoSpace` is not core-compact: no nonempty open set is way-below `univ`. -/
theorem not_coreCompactSpace : ¬CoreCompactSpace JohnstoneDcpoSpace := fun h ↦ by
  classical
  obtain ⟨V, hVopen, h0V, _, hVwb⟩ := h.exists_wayBelowOpen univ isOpen_univ ⟨0, ⊤⟩ trivial
  obtain ⟨N, hN⟩ := hVopen.2 0 h0V
  have htop_mem : ∀ m ≥ N, (⟨m, ⊤⟩ : JohnstoneDcpoSpace) ∈ V := fun m hm ↦
    hVopen.1 ⟨0, (N : WithTop ℕ)⟩ (hN N le_rfl) ⟨m, ⊤⟩ (Or.inr ⟨rfl, N, rfl, hm⟩)
  have hrow : ∀ m : ℕ, m ≥ N → ∃ k : ℕ, (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ V :=
    fun m hm ↦ by
      obtain ⟨K, hK⟩ := hVopen.2 m (htop_mem m hm)
      exact ⟨K, hK K le_rfl⟩
  let k : ℕ → ℕ := fun m ↦ if hm : m ≥ N then (hrow m hm).choose else 0
  have hk_mem : ∀ m ≥ N, (⟨m, (k m : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ V := fun m hm ↦ by
    simp only [k, hm, ↓reduceDIte]
    exact (hrow m hm).choose_spec
  let W : ℕ → Set JohnstoneDcpoSpace :=
    fun M ↦ {x | ¬ (M ≤ x.m ∧ ∃ a : ℕ, x.n = (a : WithTop ℕ) ∧ a ≤ k x.m)}
  have hWopen : ∀ M : ℕ, IsOpen (W M) := fun M ↦ by
    refine ⟨fun x hx y hxy ⟨hMy, a, hyn, hak⟩ ↦ hx ?_, fun m _ ↦ ⟨k m + 1, fun a ha hbad ↦ ?_⟩⟩
    · rcases hxy with ⟨hxm, hxn⟩ | ⟨hyt, _, _, _⟩
      · cases hxval : x.n with
        | top =>
          rw [hxval, hyn] at hxn
          exact (WithTop.not_top_le_coe a hxn).elim
        | coe b =>
          rw [hxval, hyn] at hxn
          have hle : b ≤ a := WithTop.coe_le_coe.1 hxn
          exact ⟨hxm ▸ hMy, b, rfl, le_trans hle (hxm ▸ hak)⟩
      · rw [hyn] at hyt
        exact (WithTop.coe_ne_top hyt).elim
    · obtain ⟨_, b, hba, hbk⟩ := hbad
      have hEq : b = a := WithTop.coe_injective hba.symm
      exact Nat.not_succ_le_self (k m) (le_trans ha (hEq ▸ hbk))
  have hcov : (univ : Set JohnstoneDcpoSpace) ⊆ ⋃₀ range W := fun x _ ↦
    ⟨W (x.m + 1), ⟨x.m + 1, rfl⟩, fun hbad ↦ Nat.not_succ_le_self x.m hbad.1⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hVcov⟩ := hVwb (range W) (by rintro _ ⟨M, rfl⟩; exact hWopen M) hcov
  have hchoose : ∀ S : ℱ, ∃ M : ℕ, W M = S.val := fun S ↦ hℱsub S.property
  choose idx hidx using hchoose
  let t : Finset ℕ := hℱfin.toFinset.attach.image fun S ↦
    idx ⟨S.val, hℱfin.mem_toFinset.1 S.property⟩
  let M₀ : ℕ := max N (t.sup id + 1)
  have hM₀V : (⟨M₀, (k M₀ : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ V :=
    hk_mem M₀ (le_max_left _ _)
  obtain ⟨S, hSℱ, hmemS⟩ := mem_sUnion.1 (hVcov hM₀V)
  have hidx_mem : idx ⟨S, hSℱ⟩ ∈ t := Finset.mem_image.2
    ⟨⟨S, hℱfin.mem_toFinset.2 hSℱ⟩, Finset.mem_attach _ _, rfl⟩
  have hle_M₀ : idx ⟨S, hSℱ⟩ ≤ M₀ :=
    le_trans (le_trans (Finset.le_sup (f := id) hidx_mem) (Nat.le_succ _)) (le_max_right _ _)
  have hSeq : W (idx ⟨S, hSℱ⟩) = S := hidx ⟨S, hSℱ⟩
  rw [← hSeq] at hmemS
  exact hmemS ⟨hle_M₀, k M₀, rfl, le_rfl⟩

/-- `JohnstoneDcpoSpace` is not locally compact. -/
theorem not_locallyCompactSpace : ¬LocallyCompactSpace JohnstoneDcpoSpace := fun _ ↦
  not_coreCompactSpace coreCompactSpace_of_locallyCompactSpace

/-- `JohnstoneDcpoSpace` is not $T_D$ (`{⟨0, ⊤⟩}` is not locally closed). -/
theorem not_tdSpace : ¬TDSpace JohnstoneDcpoSpace := fun h ↦ by
  obtain ⟨U, F, hU, hF, hEq⟩ := h.isLocallyClosed_singleton ⟨0, ⊤⟩
  have htop : (⟨0, ⊤⟩ : JohnstoneDcpoSpace) ∈ U ∩ F := hEq.symm ▸ mem_singleton _
  obtain ⟨N, hN⟩ := hU.2 0 htop.1
  have hmemU : (⟨0, (N : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ U := hN N le_rfl
  have hmemF : (⟨0, (N : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ F :=
    closure_minimal (singleton_subset_iff.2 htop.2) hF (specLE_iff.2 (Or.inl ⟨rfl, le_top⟩))
  have hsing : (⟨0, (N : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ ({⟨0, ⊤⟩} : Set JohnstoneDcpoSpace) :=
    hEq ▸ ⟨hmemU, hmemF⟩
  exact WithTop.coe_ne_top (congrArg n (mem_singleton_iff.1 hsing))

/-- `JohnstoneDcpoSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space JohnstoneDcpoSpace := fun _ ↦ not_tdSpace tdSpace_of_t1Space

/-- `JohnstoneDcpoSpace` is not compact. -/
theorem not_compactSpace : ¬CompactSpace JohnstoneDcpoSpace := fun h ↦ by
  let U : ℕ → Set JohnstoneDcpoSpace := fun M ↦ {x | x.n ≠ ((0 : ℕ) : WithTop ℕ) ∨ x.m < M}
  have hUopen : ∀ M : ℕ, IsOpen (U M) := fun M ↦ by
    refine ⟨fun x hx y hxy ↦ ?_, fun m _ ↦ ⟨1, fun k hk ↦ Or.inl fun hEq ↦ ?_⟩⟩
    · by_cases hy0 : y.n = ((0 : ℕ) : WithTop ℕ)
      · rcases hxy with ⟨hxm, hxn⟩ | ⟨hyt, _, _, _⟩
        · have hx0 : x.n = ((0 : ℕ) : WithTop ℕ) := by
            cases hxval : x.n with
            | top =>
              rw [hxval, hy0] at hxn
              exact (WithTop.not_top_le_coe 0 hxn).elim
            | coe a =>
              rw [hxval, hy0] at hxn
              have ha0 : a ≤ 0 := WithTop.coe_le_coe.1 hxn
              rw [Nat.eq_zero_of_le_zero ha0]
              rfl
          exact Or.inr (hxm ▸ hx.resolve_left (not_not.2 hx0))
        · rw [hy0] at hyt
          exact (WithTop.coe_ne_top hyt).elim
      · exact Or.inl hy0
    · have hk0 : k = 0 := WithTop.coe_injective hEq
      rw [hk0] at hk
      exact Nat.not_succ_le_zero 0 hk
  have hcov : (univ : Set JohnstoneDcpoSpace) ⊆ ⋃ M, U M := fun x _ ↦
    mem_iUnion.2 ⟨x.m + 1, Or.inr (Nat.lt_succ_self x.m)⟩
  obtain ⟨t, ht⟩ := h.isCompact_univ.elim_finite_subcover U hUopen hcov
  let M₀ : ℕ := t.sup id
  obtain ⟨M, hMt, hmem⟩ := mem_iUnion₂.1
    (ht (show (⟨M₀, ((0 : ℕ) : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ univ from trivial))
  rcases hmem with hne | hlt
  · exact hne rfl
  · exact not_lt_of_ge (Finset.le_sup (f := id) hMt) hlt

/-- `JohnstoneDcpoSpace` is not a $C$-space. -/
theorem not_cSpace : ¬CSpace JohnstoneDcpoSpace := fun _ ↦
  not_locallyCompactSpace locallyCompactSpace_of_cSpace

/-- `JohnstoneDcpoSpace` is not a $B$-space. -/
theorem not_bSpace : ¬BSpace JohnstoneDcpoSpace := fun _ ↦ not_cSpace cSpace_of_bSpace

/-- `JohnstoneDcpoSpace` is not Alexandrov-discrete. -/
theorem not_alexandrovDiscrete : ¬AlexandrovDiscrete JohnstoneDcpoSpace := fun _ ↦
  not_bSpace bSpace_of_alexandrovDiscrete

/-- `JohnstoneDcpoSpace` does not have a basis of compact open sets. -/
theorem not_prespectralSpace : ¬PrespectralSpace JohnstoneDcpoSpace := fun _ ↦
  not_locallyCompactSpace locallyCompactSpace_of_prespectralSpace

/-- `JohnstoneDcpoSpace` is not Noetherian. -/
theorem not_noetherianSpace : ¬NoetherianSpace JohnstoneDcpoSpace := fun _ ↦
  not_compactSpace inferInstance

/-- `JohnstoneDcpoSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace JohnstoneDcpoSpace := not_kcSpace_of_not_t1Space not_t1Space

/-- `JohnstoneDcpoSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space JohnstoneDcpoSpace := not_t2Space_of_not_t1Space not_t1Space

/-- `JohnstoneDcpoSpace` is not first countable (at `⟨0, ⊤⟩`). -/
theorem not_firstCountableTopology : ¬FirstCountableTopology JohnstoneDcpoSpace := fun h ↦ by
  classical
  have := h.nhds_generated_countable (⟨0, ⊤⟩ : JohnstoneDcpoSpace)
  obtain ⟨V, hVbasis⟩ := Filter.exists_antitone_basis (𝓝 (⟨0, ⊤⟩ : JohnstoneDcpoSpace))
  have hstep : ∀ r : ℕ, ∃ (N : ℕ) (f : ℕ → ℕ),
      ∀ m ≥ N, (⟨m, (f m : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ V r := fun r ↦ by
    obtain ⟨U, hUV, hUopen, h0U⟩ := mem_nhds_iff.1 (hVbasis.mem r)
    obtain ⟨N, hN⟩ := hUopen.2 0 h0U
    have htop_mem : ∀ m ≥ N, (⟨m, ⊤⟩ : JohnstoneDcpoSpace) ∈ U := fun m hm ↦
      hUopen.1 ⟨0, (N : WithTop ℕ)⟩ (hN N le_rfl) ⟨m, ⊤⟩ (Or.inr ⟨rfl, N, rfl, hm⟩)
    have hrow : ∀ m : ℕ, m ≥ N → ∃ k : ℕ, (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ U :=
      fun m hm ↦ by
        obtain ⟨K, hK⟩ := hUopen.2 m (htop_mem m hm)
        exact ⟨K, hK K le_rfl⟩
    refine ⟨N, fun m ↦ if hm : m ≥ N then (hrow m hm).choose else 0, fun m hm ↦ ?_⟩
    simp only [hm, ↓reduceDIte]
    exact hUV (hrow m hm).choose_spec
  choose N f hf using hstep
  let k : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup (fun r ↦ f r m)
  let W : Set JohnstoneDcpoSpace := {x | ¬ (∃ a : ℕ, x.n = (a : WithTop ℕ) ∧ a ≤ k x.m)}
  have hWopen : IsOpen W := by
    refine ⟨fun x hx y hxy ⟨a, hyn, hak⟩ ↦ hx ?_, fun m _ ↦ ⟨k m + 1, fun a ha ⟨b, hba, hbk⟩ ↦ ?_⟩⟩
    · rcases hxy with ⟨hxm, hxn⟩ | ⟨hyt, _, _, _⟩
      · cases hxval : x.n with
        | top =>
          rw [hxval, hyn] at hxn
          exact (WithTop.not_top_le_coe a hxn).elim
        | coe b =>
          rw [hxval, hyn] at hxn
          have hle : b ≤ a := WithTop.coe_le_coe.1 hxn
          exact ⟨b, rfl, le_trans hle (hxm ▸ hak)⟩
      · rw [hyn] at hyt
        exact (WithTop.coe_ne_top hyt).elim
    · have hEq : b = a := WithTop.coe_injective hba.symm
      exact Nat.not_succ_le_self (k m) (le_trans ha (hEq ▸ hbk))
  have hWnhds : W ∈ 𝓝 (⟨0, ⊤⟩ : JohnstoneDcpoSpace) :=
    hWopen.mem_nhds fun ⟨a, ha, _⟩ ↦ WithTop.top_ne_coe ha
  obtain ⟨r, hr⟩ := hVbasis.mem_iff.1 hWnhds
  let m₀ : ℕ := max r (N r)
  have hmem : (⟨m₀, (f r m₀ : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ W :=
    hr (hf r m₀ (le_max_right _ _))
  have hle : f r m₀ ≤ k m₀ :=
    Finset.le_sup (f := fun j ↦ f j m₀) (Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_left _ _)))
  exact hmem ⟨f r m₀, rfl, hle⟩

/-- `JohnstoneDcpoSpace` is not second countable. -/
theorem not_secondCountableTopology : ¬SecondCountableTopology JohnstoneDcpoSpace := fun _ ↦
  not_firstCountableTopology inferInstance

/-- `JohnstoneDcpoSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace JohnstoneDcpoSpace := by
  let U₀ : Set JohnstoneDcpoSpace := {x | x.n ≠ ((0 : ℕ) : WithTop ℕ)}
  have hU₀open : IsOpen U₀ := by
    refine ⟨fun x hx y hxy hy0 ↦ ?_, fun m _ ↦ ⟨1, fun k hk hEq ↦ ?_⟩⟩
    · rcases hxy with ⟨_, hxn⟩ | ⟨hyt, _, _, _⟩
      · cases hxval : x.n with
        | top =>
          rw [hxval, hy0] at hxn
          exact WithTop.not_top_le_coe 0 hxn
        | coe a =>
          rw [hxval, hy0] at hxn
          have ha0 : a ≤ 0 := WithTop.coe_le_coe.1 hxn
          exact hx (by rw [hxval, Nat.eq_zero_of_le_zero ha0]; rfl)
      · rw [hy0] at hyt
        exact WithTop.coe_ne_top hyt
    · have hk0 : k = 0 := WithTop.coe_injective hEq
      rw [hk0] at hk
      exact Nat.not_succ_le_zero 0 hk
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_) hU₀open
    (show (⟨0, ⊤⟩ : JohnstoneDcpoSpace) ∈ U₀ from WithTop.top_ne_coe) ?_
  · by_cases hne : C.Nonempty
    · right
      obtain ⟨x₀, hx₀C⟩ := hne
      have htop0 : (⟨x₀.m, ⊤⟩ : JohnstoneDcpoSpace) ∈ C :=
        hC.2.1 x₀ hx₀C ⟨x₀.m, ⊤⟩ (Or.inl ⟨rfl, le_top⟩)
      obtain ⟨N, hN⟩ := hC.2.2 x₀.m htop0
      have htail : ∀ m ≥ N, (⟨m, ⊤⟩ : JohnstoneDcpoSpace) ∈ C := fun m hm ↦
        hC.2.1 ⟨x₀.m, (N : WithTop ℕ)⟩ (hN N le_rfl) ⟨m, ⊤⟩ (Or.inr ⟨rfl, N, rfl, hm⟩)
      ext y
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      cases hyval : y.n with
      | top =>
        have hy0 : (⟨y.m, ((0 : ℕ) : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ C :=
          hC.1.closure_subset_iff.2 (singleton_subset_iff.2 (htail N le_rfl))
            (specLE_iff.2 (Or.inr ⟨rfl, 0, rfl, Nat.zero_le N⟩))
        have hyeq : y = ⟨y.m, ⊤⟩ := JohnstoneDcpoSpace.ext rfl hyval
        rw [hyeq]
        exact hC.2.1 _ hy0 _ (Or.inl ⟨rfl, le_top⟩)
      | coe a =>
        exact hC.1.closure_subset_iff.2 (singleton_subset_iff.2 (htail (max N a) (le_max_left _ _)))
          (specLE_iff.2 (Or.inr ⟨rfl, a, hyval, le_max_right N a⟩))
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
  · intro hEq
    have : (⟨0, ((0 : ℕ) : WithTop ℕ)⟩ : JohnstoneDcpoSpace) ∈ U₀ := by rw [hEq]; trivial
    exact this rfl

end JohnstoneDcpoSpace

/-! ### 11. `NonCoherentAlexandrovSpace` -/

/-- `Bool ⊕ ℕ` with the Alexandrov topology where `inl false` and `inl true` are two incomparable
minimal elements and every `inr n` lies strictly above both. -/
@[ext]
structure NonCoherentAlexandrovSpace : Type where
  /-- The underlying point of `Bool ⊕ ℕ`. -/
  val : Bool ⊕ ℕ

namespace NonCoherentAlexandrovSpace

/-- The partial order on `Bool ⊕ ℕ`: `inl b ≤ inr n` for all `b, n`, and equality otherwise. -/
def ncle (x y : NonCoherentAlexandrovSpace) : Prop :=
  x = y ∨ (x.val.isLeft ∧ y.val.isRight)

private theorem ncle_refl (x : NonCoherentAlexandrovSpace) : ncle x x := Or.inl rfl

private theorem ncle_antisymm {x y : NonCoherentAlexandrovSpace} (hxy : ncle x y)
    (hyx : ncle y x) : x = y := by
  rcases hxy with rfl | ⟨hxL, hyR⟩
  · rfl
  · rcases hyx with rfl | ⟨hyL, _⟩
    · rfl
    · cases h : y.val <;> simp [h] at hyR hyL

private theorem ncle_trans {x y z : NonCoherentAlexandrovSpace} (hxy : ncle x y)
    (hyz : ncle y z) : ncle x z := by
  rcases hxy with rfl | ⟨hxL, hyR⟩
  · exact hyz
  · rcases hyz with rfl | ⟨hyL, _⟩
    · exact Or.inr ⟨hxL, hyR⟩
    · cases h : y.val <;> simp [h] at hyR hyL

instance : TopologicalSpace NonCoherentAlexandrovSpace where
  IsOpen U := ∀ x ∈ U, ∀ y, ncle x y → y ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht x hx y hxy := ⟨hs x hx.1 y hxy, ht x hx.2 y hxy⟩
  isOpen_sUnion _ hS := fun x ⟨U, hUS, hxU⟩ y hxy ↦ ⟨U, hUS, hS U hUS x hxU y hxy⟩

/-- `NonCoherentAlexandrovSpace` is nonempty. -/
instance instNonempty : Nonempty NonCoherentAlexandrovSpace := ⟨⟨Sum.inl false⟩⟩

/-- Characterisation of open sets in `NonCoherentAlexandrovSpace`. -/
theorem isOpen_iff {U : Set NonCoherentAlexandrovSpace} :
    IsOpen U ↔ ∀ x ∈ U, ∀ y, ncle x y → y ∈ U := Iff.rfl

/-- The specialisation order of `NonCoherentAlexandrovSpace` coincides with `ncle`. -/
theorem specLE_iff {x y : NonCoherentAlexandrovSpace} : SpecLE x y ↔ ncle x y := by
  rw [specLE_iff_forall_isOpen]
  constructor
  · intro h
    exact h {z | ncle x z} (fun _ ha _ hab ↦ ncle_trans ha hab) (ncle_refl x)
  · intro hxy U hU hxU
    exact hU x hxU y hxy

/-- `NonCoherentAlexandrovSpace` is $T_0$. -/
instance instT0Space : T0Space NonCoherentAlexandrovSpace :=
  (t0Space_iff_inseparable NonCoherentAlexandrovSpace).2 fun _ _ hxy ↦
    ncle_antisymm (specLE_iff.1 (specLE_iff_specializes.2 hxy.symm.specializes))
      (specLE_iff.1 (specLE_iff_specializes.2 hxy.specializes))

/-- `NonCoherentAlexandrovSpace` is Alexandrov-discrete. -/
instance instAlexandrovDiscrete : AlexandrovDiscrete NonCoherentAlexandrovSpace where
  isOpen_sInter _ hS x hx y hxy U hUS := hS U hUS x (hx U hUS) y hxy

/-- `NonCoherentAlexandrovSpace` is a $d$-space. -/
instance instDSpace : DSpace NonCoherentAlexandrovSpace where
  t0 := inferInstance
  exists_lub_and_mem_closure D hDne hDdir := by
    by_cases hex : ∃ n : ℕ, (⟨Sum.inr n⟩ : NonCoherentAlexandrovSpace) ∈ D
    · obtain ⟨n, hnD⟩ := hex
      refine ⟨⟨Sum.inr n⟩, ⟨fun d hd ↦ ?_, fun u hu ↦ hu _ hnD⟩, subset_closure hnD⟩
      obtain ⟨u, _, hnu, hdu⟩ := hDdir ⟨Sum.inr n⟩ hnD d hd
      have hEq : u = ⟨Sum.inr n⟩ := by
        rcases specLE_iff.1 hnu with h | ⟨hL, _⟩
        · exact h.symm
        · simp at hL
      exact hEq ▸ hdu
    · obtain ⟨d₀, hd₀D⟩ := hDne
      refine ⟨d₀, ⟨fun d hd ↦ ?_, fun u hu ↦ hu d₀ hd₀D⟩, subset_closure hd₀D⟩
      obtain ⟨u, huD, hd₀u, hdu⟩ := hDdir d₀ hd₀D d hd
      have hu_not_r : ∀ n : ℕ, u ≠ ⟨Sum.inr n⟩ := fun n hEq ↦ hex ⟨n, hEq ▸ huD⟩
      have hu_not_isRight : ¬ u.val.isRight := by
        cases huv : u.val with
        | inl b => simp
        | inr n => exact (hu_not_r n (NonCoherentAlexandrovSpace.ext huv)).elim
      have h1 : d₀ = u := (specLE_iff.1 hd₀u).resolve_right fun h ↦ hu_not_isRight h.2
      have h2 : d = u := (specLE_iff.1 hdu).resolve_right fun h ↦ hu_not_isRight h.2
      rw [h2, ← h1]
      exact specLE_refl d₀

/-- `NonCoherentAlexandrovSpace` is compact. -/
instance instCompactSpace : CompactSpace NonCoherentAlexandrovSpace where
  isCompact_univ := by
    have huniv : (univ : Set NonCoherentAlexandrovSpace) =
        saturation ({⟨Sum.inl false⟩} : Set NonCoherentAlexandrovSpace) ∪
          saturation ({⟨Sum.inl true⟩} : Set NonCoherentAlexandrovSpace) := by
      ext ⟨x⟩
      simp only [mem_univ, mem_union, saturation_singleton_eq, mem_ofPred_eq, specLE_iff, ncle,
        true_iff]
      cases x with
      | inl b =>
        cases b
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
      | inr n => exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    rw [huniv]
    exact (isCompact_saturation_singleton _).union (isCompact_saturation_singleton _)

/-- `NonCoherentAlexandrovSpace` is countable. -/
instance instCountable : Countable NonCoherentAlexandrovSpace :=
  Function.Injective.countable (f := NonCoherentAlexandrovSpace.val)
    fun _ _ h ↦ NonCoherentAlexandrovSpace.ext h

/-- `NonCoherentAlexandrovSpace` is infinite (not finite). -/
theorem not_finite : ¬Finite NonCoherentAlexandrovSpace := by
  rw [not_finite_iff_infinite]
  exact Infinite.of_injective (fun n : ℕ ↦ (⟨Sum.inr n⟩ : NonCoherentAlexandrovSpace))
    fun _ _ h ↦ Sum.inr_injective (congrArg val h)

/-- `NonCoherentAlexandrovSpace` is not coherent: `↑(inl false) ∩ ↑(inl true) = range inr` is an
infinite discrete set, hence not compact. -/
theorem not_coherentSpace : ¬CoherentSpace NonCoherentAlexandrovSpace := fun h ↦ by
  let K₁ : Set NonCoherentAlexandrovSpace := saturation ({⟨Sum.inl false⟩} : Set _)
  let K₂ : Set NonCoherentAlexandrovSpace := saturation ({⟨Sum.inl true⟩} : Set _)
  have hcomp : IsCompact (K₁ ∩ K₂) :=
    h.isCompact_inter K₁ K₂ (isCompact_saturation_singleton _) (isSaturated_saturation _)
      (isCompact_saturation_singleton _) (isSaturated_saturation _)
  let U : ℕ → Set NonCoherentAlexandrovSpace := fun n ↦ {⟨Sum.inr n⟩}
  have hUopen : ∀ n : ℕ, IsOpen (U n) := fun n x hx y hxy ↦ by
    rw [mem_singleton_iff] at hx
    subst hx
    rcases hxy with rfl | ⟨hL, _⟩
    · rfl
    · simp at hL
  have hcov : K₁ ∩ K₂ ⊆ ⋃ n, U n := by
    rintro ⟨x⟩ ⟨hx1, hx2⟩
    simp only [K₁, K₂, saturation_singleton_eq, mem_ofPred_eq, specLE_iff, ncle] at hx1 hx2
    cases x with
    | inl b =>
      cases b
      · rcases hx2 with hEq | ⟨_, hR⟩
        · exact (Bool.false_ne_true (Sum.inl.inj (congrArg val hEq)).symm).elim
        · simp at hR
      · rcases hx1 with hEq | ⟨_, hR⟩
        · exact (Bool.false_ne_true (Sum.inl.inj (congrArg val hEq))).elim
        · simp at hR
    | inr n => exact mem_iUnion.2 ⟨n, rfl⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hUopen hcov
  let m : ℕ := t.sup id + 1
  have hm_mem : (⟨Sum.inr m⟩ : NonCoherentAlexandrovSpace) ∈ K₁ ∩ K₂ :=
    ⟨by change (⟨Sum.inr m⟩ : NonCoherentAlexandrovSpace) ∈ saturation {⟨Sum.inl false⟩}
        rw [saturation_singleton_eq]; exact specLE_iff.2 (Or.inr ⟨rfl, rfl⟩),
      by change (⟨Sum.inr m⟩ : NonCoherentAlexandrovSpace) ∈ saturation {⟨Sum.inl true⟩}
         rw [saturation_singleton_eq]; exact specLE_iff.2 (Or.inr ⟨rfl, rfl⟩)⟩
  obtain ⟨n, hnt, hEq⟩ := mem_iUnion₂.1 (ht hm_mem)
  have hmn : m = n := Sum.inr.inj (congrArg val (mem_singleton_iff.1 hEq))
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
  rw [← hmn] at hle
  exact Nat.not_succ_le_self (t.sup id) hle

/-- `NonCoherentAlexandrovSpace` is not Noetherian. -/
theorem not_noetherianSpace : ¬NoetherianSpace NonCoherentAlexandrovSpace := fun _ ↦
  not_coherentSpace coherentSpace_of_noetherianSpace

/-- `NonCoherentAlexandrovSpace` is not $T_1$. -/
theorem not_t1Space : ¬T1Space NonCoherentAlexandrovSpace := fun _ ↦ by
  have hle : SpecLE (⟨Sum.inl false⟩ : NonCoherentAlexandrovSpace) ⟨Sum.inr 0⟩ :=
    specLE_iff.2 (Or.inr ⟨rfl, rfl⟩)
  simp [SpecLE] at hle

/-- `NonCoherentAlexandrovSpace` is $T_D$. -/
instance instTDSpace : TDSpace NonCoherentAlexandrovSpace := tdSpace_of_alexandrovDiscrete

/-- `NonCoherentAlexandrovSpace` is a $B$-space. -/
instance instBSpace : BSpace NonCoherentAlexandrovSpace := bSpace_of_alexandrovDiscrete

/-- `NonCoherentAlexandrovSpace` is a $C$-space. -/
instance instCSpace : CSpace NonCoherentAlexandrovSpace := cSpace_of_bSpace

/-- `NonCoherentAlexandrovSpace` is sober. -/
instance instSoberSpace : SoberSpace NonCoherentAlexandrovSpace := soberSpace_of_cSpace_of_dSpace

/-- `NonCoherentAlexandrovSpace` is well-filtered. -/
instance instWellFilteredSpace : WellFilteredSpace NonCoherentAlexandrovSpace :=
  wellFilteredSpace_of_soberSpace

/-- `NonCoherentAlexandrovSpace` has the Scott topology of its specialisation order. -/
instance instScottTopologySpace : ScottTopologySpace NonCoherentAlexandrovSpace :=
  scottTopologySpace_of_cSpace_of_dSpace

/-- `NonCoherentAlexandrovSpace` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace NonCoherentAlexandrovSpace :=
  locallyCompactSpace_of_cSpace

/-- `NonCoherentAlexandrovSpace` is core-compact. -/
instance instCoreCompactSpace : CoreCompactSpace NonCoherentAlexandrovSpace :=
  coreCompactSpace_of_locallyCompactSpace

/-- `NonCoherentAlexandrovSpace` has a basis of compact open sets. -/
instance instPrespectralSpace : PrespectralSpace NonCoherentAlexandrovSpace :=
  prespectralSpace_of_bSpace

/-- `NonCoherentAlexandrovSpace` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology NonCoherentAlexandrovSpace :=
  secondCountableTopology_of_countable_of_cSpace

/-- `NonCoherentAlexandrovSpace` is a Baire space. -/
instance instBaireSpace : BaireSpace NonCoherentAlexandrovSpace :=
  baireSpace_of_locallyCompact_of_sober

/-- `NonCoherentAlexandrovSpace` is not KC. -/
theorem not_kcSpace : ¬KCSpace NonCoherentAlexandrovSpace :=
  not_kcSpace_of_not_t1Space not_t1Space

/-- `NonCoherentAlexandrovSpace` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space NonCoherentAlexandrovSpace :=
  not_t2Space_of_not_t1Space not_t1Space

/-- `NonCoherentAlexandrovSpace` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace NonCoherentAlexandrovSpace := by
  refine not_zeroDimensionalSpace_of_clopen_eq (fun C hC ↦ ?_)
    (show IsOpen (saturation ({⟨Sum.inl false⟩} : Set NonCoherentAlexandrovSpace)) from
      fun x hx y hxy ↦ by
        rw [saturation_singleton_eq, mem_ofPred_eq, specLE_iff] at hx ⊢
        exact ncle_trans hx hxy)
    (mem_saturation_singleton _) ?_
  · by_cases hne : C.Nonempty
    · right
      obtain ⟨x, hxC⟩ := hne
      have hinr0 : (⟨Sum.inr 0⟩ : NonCoherentAlexandrovSpace) ∈ C := by
        cases hxv : x.val with
        | inl b =>
          exact hC.2 x hxC ⟨Sum.inr 0⟩ (Or.inr ⟨by simp [hxv], rfl⟩)
        | inr n =>
          have hfalse : (⟨Sum.inl false⟩ : NonCoherentAlexandrovSpace) ∈ C :=
            hC.1.closure_subset_iff.2 (singleton_subset_iff.2 hxC)
              (specLE_iff.2 (Or.inr ⟨rfl, by simp [hxv]⟩))
          exact hC.2 _ hfalse ⟨Sum.inr 0⟩ (Or.inr ⟨rfl, rfl⟩)
      have hfalse : (⟨Sum.inl false⟩ : NonCoherentAlexandrovSpace) ∈ C :=
        hC.1.closure_subset_iff.2 (singleton_subset_iff.2 hinr0) (specLE_iff.2 (Or.inr ⟨rfl, rfl⟩))
      have htrue : (⟨Sum.inl true⟩ : NonCoherentAlexandrovSpace) ∈ C :=
        hC.1.closure_subset_iff.2 (singleton_subset_iff.2 hinr0) (specLE_iff.2 (Or.inr ⟨rfl, rfl⟩))
      ext ⟨y⟩
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      cases y with
      | inl b => cases b <;> assumption
      | inr n => exact hC.2 _ hfalse ⟨Sum.inr n⟩ (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
  · intro hEq
    have hmem : (⟨Sum.inl true⟩ : NonCoherentAlexandrovSpace) ∈
        saturation ({⟨Sum.inl false⟩} : Set NonCoherentAlexandrovSpace) := by rw [hEq]; trivial
    rw [saturation_singleton_eq, mem_ofPred_eq, specLE_iff] at hmem
    rcases hmem with h | ⟨_, hR⟩
    · exact Bool.false_ne_true (Sum.inl.inj (congrArg val h))
    · simp at hR

end NonCoherentAlexandrovSpace

end TopologyByExample
