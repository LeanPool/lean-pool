/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Basic
public import LeanPool.TopologyByExample.Theorems.MillerWideConnected

/-!
# Maximal filters of dense sets with decreasing tails

A countable base in a dense open subspace allows simultaneous selection of countably many
dense disjoint sets. Their tails generate a filter admitting a maximal dense extension.

This file was written by Codex (OpenAI's AI model) working under the direction of David R.
MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.DenseFilterExpansion

variable {X : Type*} [TopologicalSpace X]

/-- Data for a refinement on a dense open core. -/
structure Data (X : Type*) [TopologicalSpace X] where
  /-- An open set where the topology can be refined. -/
  core : Set X
  isOpen_core : IsOpen core
  dense_core : Dense core
  /-- Maximal filter among filters consisting of dense sets. -/
  filter : Filter X
  dense_mem : ∀ {s}, s ∈ filter → Dense s
  mem_of_inter_dense : ∀ {s}, (∀ t ∈ filter, Dense (t ∩ s)) → s ∈ filter
  /-- A decreasing sequence of filter members with empty intersection. -/
  tails : ℕ → Set X
  mem_tails : ∀ n, tails n ∈ filter
  antitone_tails : Antitone tails
  iInter_tails : ⋂ n, tails n = ∅
  tails_subset : ∀ n, tails n ⊆ core
  dense_compl_tail : Dense (tails 1)ᶜ

private theorem exists_maxFilter {f : Filter X} (hf : ∀ s ∈ f, Dense s) :
    ∃ g ≤ f, (∀ s ∈ g, Dense s) ∧ ∀ s, (∀ t ∈ g, Dense (t ∩ s)) → s ∈ g := by
  classical
  let A : Set (Filter X) := {g | ∀ s ∈ g, Dense s}
  obtain ⟨g, hgf, hg, hmin⟩ := zorn_ge_nonempty₀ A (by
    intro c hc hchain a ha
    have hd : DirectedOn (· ≥ ·) c := hchain.directedOn
    have hn : Nonempty c := ⟨⟨a, ha⟩⟩
    refine ⟨sInf c, ?_, fun z hz ↦ sInf_le hz⟩
    intro u hu
    rw [sInf_eq_iInf', mem_iInf_of_directed hd.directed_val] at hu
    obtain ⟨i, hi⟩ := hu
    exact hc i.property u hi) f hf
  refine ⟨g, hgf, hg, fun s hs ↦ ?_⟩
  have h : g ⊓ 𝓟 s ∈ A := by
    intro u hu
    obtain ⟨v, hv, w, hw, he⟩ := mem_inf_iff.mp hu
    rw [he]
    exact (hs v hv).mono (inter_subset_inter_right v hw)
  exact hmin h inf_le_left ((inf_le_right : g ⊓ 𝓟 s ≤ 𝓟 s) (mem_principal.mpr Subset.rfl))

private noncomputable def freshSequence {Y : Type*} [DecidableEq Y] (B : ℕ → Set Y)
    (h : ∀ n, (B n).Infinite) : ℕ → Y
  | n => ((h n).exists_notMem_finset
      (Finset.univ.image (fun i : Fin n ↦ freshSequence B h i))).choose

private theorem freshSequence_spec {Y : Type*} [DecidableEq Y] (B : ℕ → Set Y)
    (h : ∀ n, (B n).Infinite) :
    (∀ n, freshSequence B h n ∈ B n) ∧ Function.Injective (freshSequence B h) := by
  classical
  have specs (n : ℕ) := ((h n).exists_notMem_finset
      (Finset.univ.image (fun i : Fin n ↦ freshSequence B h i))).choose_spec
  have hn (m n : ℕ) (hm : m < n) : freshSequence B h m ≠ freshSequence B h n := by
    intro he
    have hh := (specs n).2
    apply hh
    apply Finset.mem_image.mpr
    refine ⟨⟨m,hm⟩, Finset.mem_univ _, ?_⟩
    exact he.trans (freshSequence.eq_1 B h n)
  refine ⟨fun n ↦ (freshSequence.eq_1 B h n) ▸ (specs n).1, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hl | he | hg
  · exact (hn i j hl hij).elim
  · exact he
  · exact (hn j i hg hij.symm).elim

/-- Construct filter data from a crowded, connected ambient space and a second-countable core. -/
theorem coreData_nonempty [T1Space X] [Nontrivial X] [PreconnectedSpace X]
    (G : Set X) (ho : IsOpen G) (hd : Dense G) [SecondCountableTopology G] :
    Nonempty {d : Data X // d.core = G} := by
  classical
  have hnG : Nonempty G := hd.nonempty.to_subtype
  have hnB : Nonempty (countableBasis G) := by
    obtain ⟨U, hu, -, -⟩ :=
      (isBasis_countableBasis G).exists_subset_of_mem_open (a := Classical.choice hnG)
        (mem_univ _) isOpen_univ
    exact ⟨⟨U, hu⟩⟩
  obtain ⟨b, hb⟩ := exists_surjective_nat (countableBasis G)
  let B (n : ℕ) : Set X := Subtype.val '' ((b (Nat.unpair n).1).val)
  have hB n : IsOpen (B n) :=
    ho.isOpenMap_subtype_val _ (isOpen_of_mem_countableBasis (b _).property)
  have hi n : (B n).Infinite := by
    intro hfin
    obtain ⟨x, hx⟩ := (nonempty_of_mem_countableBasis (b (Nat.unpair n).1).property).image
      (Subtype.val : G → X)
    have hcl : IsClopen ({x} : Set X) :=
      ⟨isClosed_singleton, isOpen_singleton_of_finite_mem_nhds x ((hB n).mem_nhds hx) hfin⟩
    obtain ⟨y, hy⟩ := exists_ne x
    exact hy (show y ∈ ({x} : Set X) by rw [hcl.eq_univ (singleton_nonempty x)]; trivial)
  let a := freshSequence B hi
  obtain ⟨ha, hinj⟩ := freshSequence_spec B hi
  let T (k : ℕ) := a '' {n | k ≤ (Nat.unpair n).2}
  have hdrow (k : ℕ) : Dense (a '' {n | (Nat.unpair n).2 = k}) := by
    rw [dense_iff_inter_open]
    intro U hu hU
    obtain ⟨x, hxG, hxU⟩ := hd.exists_mem_open hu hU
    obtain ⟨V, hV, _, hVU⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open
      (a := (⟨x,hxG⟩ : G)) (show (⟨x,hxG⟩ : G) ∈ Subtype.val ⁻¹' U from hxU)
      (hu.preimage continuous_subtype_val)
    obtain ⟨i, hii⟩ := hb ⟨V, hV⟩
    let n := Nat.pair i k
    have hV' : B n = Subtype.val '' V := by simp [B, n, hii]
    have ham := hV' ▸ ha n
    obtain ⟨y, hy, he⟩ := ham
    exact ⟨a n, (show a n ∈ U by change freshSequence B hi n ∈ U; rw [← he]; exact hVU hy),
      n, by simp [n], rfl⟩
  have hanti : Antitone T := fun _ _ h ↦ image_mono (fun _ hn ↦ h.trans hn)
  have htd k : Dense (T k) := by
    apply (hdrow k).mono (image_mono ?_)
    intro n hn
    exact le_of_eq (show (Nat.unpair n).2 = k from hn).symm
  let f : Filter X := ⨅ k, 𝓟 (T k)
  have hdir : Directed (· ≥ ·) (fun k ↦ 𝓟 (T k)) :=
    fun k l ↦ ⟨max k l, principal_mono.mpr (hanti (le_max_left ..)),
      principal_mono.mpr (hanti (le_max_right ..))⟩
  have hfd s (hs : s ∈ f) : Dense s := by
    obtain ⟨i, hi⟩ := (mem_iInf_of_directed hdir s).mp hs
    exact (htd i).mono hi
  obtain ⟨g, hgf, hgd, hgm⟩ := exists_maxFilter hfd
  refine ⟨⟨⟨G, ho, hd, g, fun h ↦ hgd _ h, fun h ↦ hgm _ h, T,
    fun n ↦ hgf ((iInf_le _ n : f ≤ 𝓟 (T n)) (mem_principal.mpr Subset.rfl)),
    hanti, ?_, ?_, ?_⟩, rfl⟩⟩
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨i, -, rfl⟩ := mem_iInter.mp hx 0
    obtain ⟨j, hj, he⟩ := mem_iInter.mp hx ((Nat.unpair i).2+1)
    exact Nat.not_succ_le_self _ (hinj he ▸ hj)
  · rintro k _ ⟨n, -, rfl⟩
    obtain ⟨y, -, hy⟩ := ha n
    change freshSequence B hi n ∈ G
    rw [← hy]
    exact y.property
  · apply (hdrow 0).mono
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, he⟩
    have hh := hinj he
    change 1 ≤ (Nat.unpair j).2 at hj
    change (Nat.unpair i).2 = 0 at hi
    rw [hh, hi] at hj
    omega

/-- Filter data carried by the specified core. -/
def ofCore [T1Space X] [Nontrivial X] [PreconnectedSpace X]
    (G : Set X) (ho : IsOpen G) (hd : Dense G) [SecondCountableTopology G] : Data X :=
  (Classical.choice (coreData_nonempty G ho hd)).val

@[simp] theorem ofCore_core [T1Space X] [Nontrivial X] [PreconnectedSpace X]
    (G : Set X) (ho : IsOpen G) (hd : Dense G) [SecondCountableTopology G] :
    (ofCore G ho hd).core = G :=
  (Classical.choice (coreData_nonempty G ho hd)).property

end TopologyByExample.DenseFilterExpansion
