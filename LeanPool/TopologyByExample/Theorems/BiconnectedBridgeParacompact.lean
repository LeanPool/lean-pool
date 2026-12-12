/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeBasic
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeRegularity
public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTransfersSeparation
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Paracompactness of the ultrafilter bridge tree

This file establishes Michael's σ-locally finite criterion for paracompactness in regular spaces
and uses it to show that the ultrafilter bridge tree `BiconnectedBridgeTree B` is paracompact
whenever the base space `B` is T₁, normal, and paracompact, while failing paracompactness whenever
`B` fails paracompactness.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open TopologyByExample.BiconnectedBridge

namespace TopologyByExample

/-! ### Michael's σ-locally finite paracompactness criterion -/

section Michael

variable {X : Type*} [TopologicalSpace X]

/-- In a regular space, if every open cover has a σ-locally finite open refinement, then every open
cover has a locally finite closed refinement. -/
private theorem exists_locallyFinite_closed_refinement_of_sigma_locallyFinite [RegularSpace X]
    (hσ : ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
      ∃ V : ℕ → Set (Set X), (∀ n, ∀ v ∈ V n, IsOpen v) ∧
        (⋃ n, ⋃₀ V n) = univ ∧
        (∀ n, LocallyFinite (fun v : V n ↦ (v : Set X))) ∧
        (∀ n, ∀ v ∈ V n, ∃ u ∈ U, v ⊆ u))
    (U : Set (Set X)) (hUo : ∀ u ∈ U, IsOpen u) (hU : ⋃₀ U = univ) :
    ∃ F : Set (Set X), (∀ f ∈ F, IsClosed f) ∧ ⋃₀ F = univ ∧
      LocallyFinite (fun f : F ↦ (f : Set X)) ∧ ∀ f ∈ F, ∃ u ∈ U, f ⊆ u := by
  classical
  let U' : Set (Set X) := {w | IsOpen w ∧ ∃ u ∈ U, closure w ⊆ u}
  have hU'o : ∀ w ∈ U', IsOpen w := fun _ hw ↦ hw.1
  have hU'cov : ⋃₀ U' = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (hU.symm ▸ mem_univ x)
    obtain ⟨t, ht, htc, htu⟩ := exists_mem_nhds_isClosed_subset ((hUo u hu).mem_nhds hxu)
    exact mem_sUnion.mpr ⟨interior t, ⟨isOpen_interior, u, hu,
      (closure_minimal interior_subset htc).trans htu⟩, mem_interior_iff_mem_nhds.mpr ht⟩
  obtain ⟨V, hVo, hVcov, hVlf, hVref⟩ := hσ U' hU'o hU'cov
  let W : ℕ → Set X := fun n ↦ ⋃₀ V n
  have hWo : ∀ n, IsOpen (W n) := fun n ↦ isOpen_sUnion (hVo n)
  let B : (Σ n : ℕ, V n) → Set X := fun p ↦ closure (p.2 : Set X) \ ⋃ i < p.1, W i
  have hBc : ∀ p, IsClosed (B p) := fun p ↦
    isClosed_closure.sdiff (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hWo i)
  have hBcov : ⋃ p, B p = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hex : ∃ n, x ∈ W n := mem_iUnion.mp (hVcov.symm ▸ mem_univ x)
    let n := Nat.find hex
    have hxn : x ∈ W n := Nat.find_spec hex
    obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp hxn
    refine mem_iUnion.mpr ⟨⟨n, ⟨v, hv⟩⟩, subset_closure hxv, ?_⟩
    simp only [mem_iUnion, not_exists]
    exact fun i hi ↦ Nat.find_min hex hi
  have hBlf : LocallyFinite B := by
    intro x
    obtain ⟨m, hxm⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ x)
    have hcl : ∀ n : ℕ, ∃ t ∈ 𝓝 x, {v : V n | (closure (v : Set X) ∩ t).Nonempty}.Finite :=
      fun n ↦ (hVlf n).closure x
    choose t ht htf using hcl
    let N : Set X := W m ∩ ⋂ i ∈ Finset.range (m + 1), t i
    have hN : N ∈ 𝓝 x :=
      inter_mem ((hWo m).mem_nhds hxm) ((biInter_finset_mem _).mpr fun i _ ↦ ht i)
    refine ⟨N, hN, ?_⟩
    let S : Set (Σ n : ℕ, V n) :=
      ⋃ i ∈ Finset.range (m + 1),
        (Sigma.mk i) '' {v : V i | (closure (v : Set X) ∩ t i).Nonempty}
    have hSfin : S.Finite := (Finset.finite_toSet _).biUnion fun i _ ↦ (htf i).image _
    refine hSfin.subset fun p ⟨y, hyB, hyN⟩ ↦ ?_
    have hpm : p.1 ≤ m := by
      by_contra hlt
      exact hyB.2 (mem_iUnion₂.mpr ⟨m, not_le.mp hlt, hyN.1⟩)
    have him : p.1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hpm)
    exact mem_biUnion him ⟨p.2, ⟨y, hyB.1, mem_iInter₂.mp hyN.2 p.1 him⟩, rfl⟩
  have hBref : ∀ p, ∃ u ∈ U, B p ⊆ u := fun ⟨n, ⟨v, hv⟩⟩ ↦ by
    obtain ⟨w, hw, hvw⟩ := hVref n v hv
    obtain ⟨u, hu, hwu⟩ := hw.2
    exact ⟨u, hu, sdiff_subset.trans ((closure_mono hvw).trans hwu)⟩
  refine ⟨range B, forall_mem_range.mpr hBc, by rwa [sUnion_range], hBlf.on_range,
    forall_mem_range.mpr hBref⟩

/-- Michael's theorem: a regular space in which every open cover has a σ-locally finite open
refinement is paracompact. -/
theorem paracompactSpace_of_sigma_locallyFinite [RegularSpace X]
    (hσ : ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
      ∃ V : ℕ → Set (Set X), (∀ n, ∀ v ∈ V n, IsOpen v) ∧
        (⋃ n, ⋃₀ V n) = univ ∧
        (∀ n, LocallyFinite (fun v : V n ↦ (v : Set X))) ∧
        (∀ n, ∀ v ∈ V n, ∃ u ∈ U, v ⊆ u)) :
    ParacompactSpace X := by
  classical
  refine paracompactSpace_iff_sets.mpr fun U hUo hU ↦ ?_
  obtain ⟨F, hFc, hFcov, hFlf, hFref⟩ :=
    exists_locallyFinite_closed_refinement_of_sigma_locallyFinite hσ U hUo hU
  have hO : ∀ x : X, ∃ o : Set X, IsOpen o ∧ x ∈ o ∧
      {f : F | ((f : Set X) ∩ o).Nonempty}.Finite := fun x ↦ by
    obtain ⟨t, ht, htf⟩ := hFlf x
    obtain ⟨o, hot, hopen, hxo⟩ := mem_nhds_iff.mp ht
    exact ⟨o, hopen, hxo, htf.subset fun f ⟨y, hyf, hyo⟩ ↦ ⟨y, hyf, hot hyo⟩⟩
  choose o hoo hxo hofin using hO
  obtain ⟨K, hKc, hKcov, hKlf, hKref⟩ :=
    exists_locallyFinite_closed_refinement_of_sigma_locallyFinite hσ (range o)
      (forall_mem_range.mpr hoo)
      (eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨o x, mem_range_self x, hxo x⟩)
  choose u hu hFu using fun f : F ↦ hFref f f.property
  let G : F → Set X := fun f ↦
    u f ∩ (⋃ k ∈ {k : K | Disjoint (k : Set X) (f : Set X)}, (k : Set X))ᶜ
  have hGo : ∀ f, IsOpen (G f) := fun f ↦ by
    refine (hUo _ (hu f)).inter ?_
    let D := {k : K | Disjoint (k : Set X) (f : Set X)}
    have hlf_sub : LocallyFinite (fun k : D ↦ (k.val : Set X)) :=
      hKlf.comp_injective Subtype.val_injective
    have hcl : IsClosed (⋃ k : D, (k.val : Set X)) :=
      hlf_sub.isClosed_iUnion fun k ↦ hKc k.val k.val.property
    have heq : (⋃ k ∈ D, (k : Set X)) = ⋃ k : D, (k.val : Set X) := by
      ext x; simp
    rw [heq]
    exact hcl.isOpen_compl
  have hFsubG : ∀ f : F, (f : Set X) ⊆ G f := fun f x hxf ↦ by
    refine ⟨hFu f hxf, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro k hk hxk
    exact Set.disjoint_left.mp hk hxk hxf
  have hGcov : ⋃ f, G f = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨f, hf, hxf⟩ := mem_sUnion.mp (hFcov.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, hFsubG ⟨f, hf⟩ hxf⟩
  have hKfin : ∀ k : K, {f : F | ((f : Set X) ∩ (k : Set X)).Nonempty}.Finite := fun k ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hko⟩ := hKref k k.property
    exact (hofin x).subset fun f ⟨y, hyf, hyk⟩ ↦ ⟨y, hyf, hko hyk⟩
  have hGlf : LocallyFinite G := fun x ↦ by
    obtain ⟨t, ht, htf⟩ := hKlf x
    refine ⟨t, ht, ?_⟩
    have hUfin : (⋃ k ∈ {k : K | ((k : Set X) ∩ t).Nonempty},
        {f : F | ((f : Set X) ∩ (k : Set X)).Nonempty}).Finite :=
      htf.biUnion fun k _ ↦ hKfin k
    refine hUfin.subset fun f ⟨y, hyG, hyt⟩ ↦ ?_
    obtain ⟨k, hk, hyk⟩ := mem_sUnion.mp (hKcov.symm ▸ mem_univ y)
    have hnotdisj : ¬Disjoint k (f : Set X) := fun hd ↦ by
      apply hyG.2
      exact mem_biUnion
        (show (⟨k, hk⟩ : K) ∈ {k : K | Disjoint (k : Set X) (f : Set X)} from hd) hyk
    rw [Set.not_disjoint_iff] at hnotdisj
    obtain ⟨z, hzk, hzf⟩ := hnotdisj
    exact mem_biUnion
      (show (⟨k, hk⟩ : K) ∈ {k : K | ((k : Set X) ∩ t).Nonempty} from ⟨y, hyk, hyt⟩)
      ⟨z, hzf, hzk⟩
  exact ⟨range G, forall_mem_range.mpr hGo, by rwa [sUnion_range], hGlf.on_range,
    forall_mem_range.mpr fun f ↦ ⟨u f, hu f, inter_subset_left⟩⟩

end Michael

/-! ### Paracompactness of `BiconnectedBridgeTree` -/

namespace BiconnectedBridgeTree

variable {B : Type} [TopologicalSpace B]

/-- Closedness of the depth-at-most-`k` truncation of the bridge tree. -/
private theorem isClosed_depth_le (k : ℕ) :
    IsClosed {x : BiconnectedBridgeTree B | x.depth ≤ k} := by
  rw [isClosed_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · have : base ⁻¹' {x : BiconnectedBridgeTree B | x.depth ≤ k} = univ := by
      ext b; simp [depth]
    rw [this]; exact isClosed_univ
  · by_cases hw : w.depth < k
    · have : copy w ⁻¹' {x : BiconnectedBridgeTree B | x.depth ≤ k} = univ := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
        rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
        · simpa [depth] using hw.le
        · simp [depth]
        · simpa [depth] using hw
      rw [this]
      exact isClosed_univ
    · by_cases hweq : w.depth = k
      · have : copy w ⁻¹' {x : BiconnectedBridgeTree B | x.depth ≤ k} =
            {neg} ∪ range topPt := by
          ext y
          rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
          · simp [hweq]
          · simp [depth]
          · simp [depth, hweq, p.property.1, fun n ↦ (p.property.2 n).symm]
        rw [this]
        exact isClosed_singleton.union (by simpa using isClosed_topPts univ)
      · have hwgt : k < w.depth := lt_of_le_of_ne (not_lt.mp hw) (Ne.symm hweq)
        have : copy w ⁻¹' {x : BiconnectedBridgeTree B | x.depth ≤ k} = range topPt := by
          ext y
          rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
          · simp [not_le.mpr hwgt, topPt_ne_neg]
          · simp [depth]
          · simp [depth, not_le.mpr (lt_trans hwgt (Nat.lt_succ_self _)),
              fun n ↦ (p.property.2 n).symm]
        rw [this]
        simpa using isClosed_topPts univ

/-- Upward open extension of a depth-`d` subset `S ⊆ u \ closure G` inside `u \ closure G`. -/
private def inExt (d : ℕ) (S u G : Set (BiconnectedBridgeTree B)) :
    BiconnectedBridgeTree B → Prop
  | .apex _ => False
  | .base b => d = 0 ∧ .base b ∈ S
  | .child w p =>
      if w.depth + 1 = d then .child w p ∈ S
      else if d < w.depth + 1 then inExt d S u G w ∧ .child w p ∈ u \ closure G
      else False

/-- Pure upward cone above a depth-`d` subset `O` avoiding all global apexes. -/
private def upCone (d : ℕ) (O : Set (BiconnectedBridgeTree B)) :
    BiconnectedBridgeTree B → Prop
  | .apex _ => False
  | .base b => d = 0 ∧ .base b ∈ O
  | .child w p =>
      if w.depth + 1 = d then .child w p ∈ O
      else if d < w.depth + 1 then upCone d O w
      else False

private theorem inExt_subset_u {d : ℕ} {S u G : Set (BiconnectedBridgeTree B)} (hSu : S ⊆ u) :
    {x | inExt d S u G x} ⊆ u := by
  intro x hx
  cases x with
  | apex n => exact hx.elim
  | base b => exact hSu hx.2
  | child w p =>
    dsimp only [mem_ofPred_eq, inExt] at hx
    split_ifs at hx with h1 h2
    · exact hSu hx
    · exact hx.2.1

private theorem inExt_subset_compl_closure {d : ℕ} {S u G : Set (BiconnectedBridgeTree B)}
    (hSG : S ⊆ (closure G)ᶜ) :
    {x | inExt d S u G x} ⊆ (closure G)ᶜ := by
  intro x hx
  cases x with
  | apex n => exact hx.elim
  | base b => exact hSG hx.2
  | child w p =>
    dsimp only [mem_ofPred_eq, inExt] at hx
    split_ifs at hx with h1 h2
    · exact hSG hx
    · exact hx.2.2

private theorem inExt_disjoint_G {d : ℕ} {S u G : Set (BiconnectedBridgeTree B)}
    (hSG : S ⊆ (closure G)ᶜ) :
    Disjoint {x | inExt d S u G x} G :=
  Set.disjoint_left.mpr fun _ hx hxG ↦ inExt_subset_compl_closure hSG hx (subset_closure hxG)

private theorem inExt_subset_upCone {d : ℕ} {S u G : Set (BiconnectedBridgeTree B)} :
    {x | inExt d S u G x} ⊆ {x | upCone d S x} := by
  intro x
  induction x with
  | apex n => exact id
  | base b => exact id
  | child w p ih =>
    intro hx
    dsimp only [mem_ofPred_eq, inExt, upCone] at hx ⊢
    split_ifs at hx ⊢ with h1 h2
    · exact hx
    · exact ih hx.1

omit [TopologicalSpace B] in
private theorem upCone_inter_nonempty {d : ℕ} {S O : Set (BiconnectedBridgeTree B)}
    {x : BiconnectedBridgeTree B}
    (hxS : upCone d S x) (hxO : upCone d O x) : (S ∩ O).Nonempty := by
  induction x with
  | apex n => exact hxS.elim
  | base b => exact ⟨.base b, hxS.2, hxO.2⟩
  | child w p ih =>
    dsimp only [upCone] at hxS hxO
    split_ifs at hxS hxO with h1 h2
    · exact ⟨.child w p, hxS, hxO⟩
    · exact ih hxS hxO

private theorem not_inExt_of_depth_lt {d : ℕ} {S u G : Set (BiconnectedBridgeTree B)}
    {w : BiconnectedBridgeTree B} (h : w.depth < d) : ¬inExt d S u G w := by
  cases w with
  | apex _ => exact id
  | base _ => simp only [inExt, depth] at h ⊢; omega
  | child v q =>
    dsimp only [depth] at h
    dsimp only [inExt]
    have hne : ¬(v.depth + 1 = d) := by omega
    have hng : ¬(d < v.depth + 1) := by omega
    simp [hne, hng]

omit [TopologicalSpace B] in
private theorem not_upCone_of_depth_lt {d : ℕ} {O : Set (BiconnectedBridgeTree B)}
    {w : BiconnectedBridgeTree B} (h : w.depth < d) : ¬upCone d O w := by
  cases w with
  | apex _ => exact id
  | base _ => simp only [upCone, depth] at h ⊢; omega
  | child v q =>
    dsimp only [depth] at h
    dsimp only [upCone]
    have hne : ¬(v.depth + 1 = d) := by omega
    have hng : ¬(d < v.depth + 1) := by omega
    simp [hne, hng]

private theorem isOpen_inExt {d : ℕ} {S u G : Set (BiconnectedBridgeTree B)}
    (hu : IsOpen u) (hAG : range (apex (B := B)) ⊆ G)
    (hSu : S ⊆ u \ closure G)
    (hSbase : d = 0 → IsOpen (base ⁻¹' S))
    (hSchild : ∀ w : BiconnectedBridgeTree B, w.depth + 1 = d →
      IsOpen (copy w ⁻¹' S) ∧ w ∉ S ∧ ∀ n, apex n ∉ S) :
    IsOpen {x | inExt d S u G x} := by
  rw [isOpen_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · by_cases hd : d = 0
    · subst hd
      convert hSbase rfl using 1
      ext b; simp [inExt]
    · have : base ⁻¹' {x | inExt d S u G x} = ∅ := by
        ext b; simp [inExt, hd]
      rw [this]
      exact isOpen_empty
  · by_cases h1 : w.depth + 1 = d
    · have hS := hSchild w h1
      have heq : copy w ⁻¹' {x | inExt d S u G x} = copy w ⁻¹' S := by
        ext y
        rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
        · have hw_not : ¬inExt d S u G w := not_inExt_of_depth_lt (by omega)
          simp [hw_not, hS.2.1]
        · simp [inExt, hS.2.2 n]
        · simp [inExt, h1]
      rw [heq]
      exact hS.1
    · by_cases h2 : d < w.depth + 1
      · by_cases hw : inExt d S u G w
        · have hwu : w ∈ u \ closure G :=
            ⟨inExt_subset_u (hSu.trans sdiff_subset) hw,
             inExt_subset_compl_closure (hSu.trans (fun _ h ↦ h.2)) hw⟩
          have heq : copy w ⁻¹' {x | inExt d S u G x} = copy w ⁻¹' (u \ closure G) := by
            ext y
            rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · simp [hw, hwu.1, hwu.2]
            · have hap : apex n ∈ closure G := subset_closure (hAG ⟨n, rfl⟩)
              simp [inExt, hap]
            · simp [inExt, h1, h2, hw]
          rw [heq]
          exact (hu.sdiff isClosed_closure).preimage (continuous_copy w)
        · have heq : copy w ⁻¹' {x | inExt d S u G x} = ∅ := by
            ext y
            rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · simp [hw]
            · simp [inExt]
            · simp [inExt, h1, h2, hw]
          rw [heq]
          exact isOpen_empty
      · have heq : copy w ⁻¹' {x | inExt d S u G x} = ∅ := by
          ext y
          rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
          · have hw_not : ¬inExt d S u G w := not_inExt_of_depth_lt (by omega)
            simp [hw_not]
          · simp [inExt]
          · simp [inExt, h1, h2]
        rw [heq]
        exact isOpen_empty

private theorem isOpen_upCone {d : ℕ} {O : Set (BiconnectedBridgeTree B)}
    (hObase : d = 0 → IsOpen (base ⁻¹' O))
    (hOchild : ∀ w : BiconnectedBridgeTree B, w.depth + 1 = d →
      IsOpen (copy w ⁻¹' O) ∧ w ∉ O ∧ ∀ n, apex n ∉ O) :
    IsOpen {x | upCone d O x} := by
  rw [isOpen_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · by_cases hd : d = 0
    · subst hd
      convert hObase rfl using 1
      ext b; simp [upCone]
    · have : base ⁻¹' {x | upCone d O x} = ∅ := by
        ext b; simp [upCone, hd]
      rw [this]
      exact isOpen_empty
  · by_cases h1 : w.depth + 1 = d
    · have hO := hOchild w h1
      have heq : copy w ⁻¹' {x | upCone d O x} = copy w ⁻¹' O := by
        ext y
        rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
        · have hw_not : ¬upCone d O w := not_upCone_of_depth_lt (by omega)
          simp [hw_not, hO.2.1]
        · simp [upCone, hO.2.2 n]
        · simp [upCone, h1]
      rw [heq]
      exact hO.1
    · by_cases h2 : d < w.depth + 1
      · by_cases hw : upCone d O w
        · have heq : copy w ⁻¹' {x | upCone d O x} = (range topPt)ᶜ := by
            ext y
            rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · simp [hw, fun n ↦ (topPt_ne_neg n)]
            · simp [upCone]
            · simp [upCone, h1, h2, hw, fun n ↦ (p.property.2 n).symm]
          rw [heq]
          exact (by simpa using isClosed_topPts univ : IsClosed (range topPt)).isOpen_compl
        · have heq : copy w ⁻¹' {x | upCone d O x} = ∅ := by
            ext y
            rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · simp [hw]
            · simp [upCone]
            · simp [upCone, h1, h2, hw]
          rw [heq]
          exact isOpen_empty
      · have heq : copy w ⁻¹' {x | upCone d O x} = ∅ := by
          ext y
          rcases bridge_cases y with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
          · have hw_not : ¬upCone d O w := not_upCone_of_depth_lt (by omega)
            simp [hw_not]
          · simp [upCone]
          · simp [upCone, h1, h2]
        rw [heq]
        exact isOpen_empty

/-- Ancestor of `x` at depth `d` when `d ≤ x.depth`. -/
private def anc (d : ℕ) : BiconnectedBridgeTree B → BiconnectedBridgeTree B
  | .apex n => .apex n
  | .base b => .base b
  | .child w p => if w.depth + 1 ≤ d then .child w p else anc d w

omit [TopologicalSpace B] in
private theorem anc_child_of_lt {d : ℕ} {w : BiconnectedBridgeTree B} {p : BiconnectedBridge.Ord}
    (h : d < w.depth + 1) : anc d (.child w p) = anc d w := by
  dsimp only [anc]
  exact ite_eq_right (not_le.mpr h)

omit [TopologicalSpace B] in
private theorem anc_depth_eq {d : ℕ} {x : BiconnectedBridgeTree B} (h : d ≤ x.depth) :
    (anc d x).depth = d := by
  induction x with
  | apex n => simp [anc, depth] at h ⊢; omega
  | base b => simp [anc, depth] at h ⊢; omega
  | child w p ih =>
    dsimp only [anc]
    by_cases hle : w.depth + 1 ≤ d
    · rw [ite_eq_left hle]; simp [depth] at h ⊢; omega
    · rw [ite_eq_right hle]; exact ih (by simp [depth] at h ⊢; omega)

omit [TopologicalSpace B] in
private theorem upCone_of_anc_mem {d : ℕ} {O : Set (BiconnectedBridgeTree B)}
    {x : BiconnectedBridgeTree B} (hd : d ≤ x.depth) (hanc : anc d x ∈ O)
    (hnotapex : ∀ n, anc d x ≠ .apex n) :
    upCone d O x := by
  induction x with
  | apex n => exact (hnotapex n rfl).elim
  | base b =>
    have hd0 : d = 0 := by simpa [depth] using hd
    exact ⟨hd0, hanc⟩
  | child w p ih =>
    dsimp only [upCone]
    by_cases heq : w.depth + 1 = d
    · rw [ite_eq_left heq]
      have hanc' : anc d (.child w p) = .child w p := by simp [anc, heq]
      rwa [← hanc']
    · have hlt : d < w.depth + 1 := lt_of_le_of_ne hd (Ne.symm heq)
      rw [ite_eq_right heq, ite_eq_left hlt]
      rw [anc_child_of_lt hlt] at hanc hnotapex
      exact ih (Nat.le_of_lt_succ hlt) hanc hnotapex

omit [TopologicalSpace B] in
private theorem anc_zero_ne_apex_of_upCone_zero {O : Set (BiconnectedBridgeTree B)}
    {x : BiconnectedBridgeTree B} (hx : upCone 0 O x) (n : ℕ) : anc 0 x ≠ .apex n := by
  induction x with
  | apex m => exact hx.elim
  | base b => simp [anc]
  | child w p ih =>
    dsimp only [upCone] at hx
    have h1 : ¬(w.depth + 1 = 0) := Nat.succ_ne_zero _
    have h2 : 0 < w.depth + 1 := Nat.succ_pos _
    rw [ite_eq_right h1, ite_eq_left h2] at hx
    rw [anc_child_of_lt h2]
    exact ih hx

omit [TopologicalSpace B] in
private theorem anc_zero_eq_apex_of_upCone_one {n : ℕ} {x : BiconnectedBridgeTree B}
    (hx : upCone 1 (range (child (.apex n))) x) : anc 0 x = .apex n := by
  induction x with
  | apex m => exact hx.elim
  | base b => exact (Nat.one_ne_zero hx.1).elim
  | child w p ih =>
    dsimp only [upCone] at hx
    by_cases h1 : w.depth + 1 = 1
    · rw [ite_eq_left h1] at hx
      obtain ⟨q, hq⟩ := hx
      obtain ⟨rfl, _⟩ := child.inj hq
      simp [anc, depth]
    · have h2 : 1 < w.depth + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2] at hx
      rw [anc_child_of_lt (Nat.succ_pos _)]
      exact ih hx

omit [TopologicalSpace B] in
private theorem not_upCone_zero_and_upCone_one_apex {O : Set (BiconnectedBridgeTree B)} {n : ℕ}
    {x : BiconnectedBridgeTree B} (h0 : upCone 0 O x)
    (h1 : upCone 1 (range (child (.apex n))) x) : False :=
  anc_zero_ne_apex_of_upCone_zero h0 n (anc_zero_eq_apex_of_upCone_one h1)

/-- Helper: in a normal space, separate a closed set `F` contained in an open set `W`. -/
private theorem exists_open_closure_subset [NormalSpace (BiconnectedBridgeTree B)]
    {F W : Set (BiconnectedBridgeTree B)} (hF : IsClosed F) (hW : IsOpen W) (hFW : F ⊆ W) :
    ∃ G : Set (BiconnectedBridgeTree B), IsOpen G ∧ F ⊆ G ∧ closure G ⊆ W := by
  obtain ⟨G, H, hGo, hHo, hFG, hWH, hdisj⟩ :=
    normal_separation hF hW.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hFW)
  refine ⟨G, hGo, hFG, ?_⟩
  have hcl : closure G ⊆ Hᶜ := closure_minimal hdisj.subset_compl_right hHo.isClosed_compl
  exact hcl.trans (compl_subset_comm.mp hWH)

/-- Depth-0 locally finite open refinement covering `base` outside `UA`. -/
private theorem stepZero [NormalSpace B] [ParacompactSpace B]
    {U : Set (Set (BiconnectedBridgeTree B))} (hUo : ∀ u ∈ U, IsOpen u) (hU : ⋃₀ U = univ)
    {UA : Set (BiconnectedBridgeTree B)} (hUAo : IsOpen UA)
    (hAsub : range (apex (B := B)) ⊆ UA) :
    ∃ p : Set (Set (BiconnectedBridgeTree B)),
      (∀ v ∈ p, IsOpen v) ∧
      LocallyFinite (fun v : p ↦ (v : Set (BiconnectedBridgeTree B))) ∧
      (∀ v ∈ p, ∃ u ∈ U, v ⊆ u) ∧
      {x : BiconnectedBridgeTree B | x.depth ≤ 0} ⊆ UA ∪ ⋃₀ p := by
  classical
  have : NormalSpace (BiconnectedBridgeTree B) := normalSpace
  have hAclosed : IsClosed (range (apex (B := B))) := by simpa using isClosed_apex_image univ
  obtain ⟨G0, hG0o, hAG0, hG0cl⟩ := exists_open_closure_subset hAclosed hUAo hAsub
  let C : Set (Set B) :=
    {base ⁻¹' UA} ∪ {s | ∃ u ∈ U, s = base ⁻¹' (u \ closure G0)}
  have hCo : ∀ s ∈ C, IsOpen s := by
    rintro s (rfl | ⟨u, hu, rfl⟩)
    · exact hUAo.preimage continuous_base
    · exact ((hUo u hu).sdiff isClosed_closure).preimage continuous_base
  have hCcov : ⋃₀ C = univ := by
    refine eq_univ_of_forall fun b ↦ ?_
    by_cases hb : base b ∈ UA
    · exact mem_sUnion.mpr ⟨base ⁻¹' UA, Or.inl rfl, hb⟩
    · obtain ⟨u, hu, hbu⟩ := mem_sUnion.mp (hU.symm ▸ mem_univ (base b))
      exact mem_sUnion.mpr ⟨base ⁻¹' (u \ closure G0), Or.inr ⟨u, hu, rfl⟩,
        ⟨hbu, fun hcl ↦ hb (hG0cl hcl)⟩⟩
  obtain ⟨R, hRo, hRcov, hRlf, hRref⟩ :=
    paracompactSpace_iff_sets.mp ‹ParacompactSpace B› C hCo hCcov
  let R' : Set (Set B) := {r ∈ R | ∃ u ∈ U, r ⊆ base ⁻¹' (u \ closure G0)}
  choose uR huR hRu using fun r : R' ↦ r.property.2
  let ext0 : R' → Set (BiconnectedBridgeTree B) :=
    fun r ↦ {x | inExt 0 (base '' (r : Set B)) (uR r) G0 x}
  have hext0_open : ∀ r : R', IsOpen (ext0 r) := fun r ↦ by
    refine isOpen_inExt (hUo _ (huR r)) hAG0 ?_ ?_ (fun _ hw ↦ (Nat.succ_ne_zero _ hw).elim)
    · rintro _ ⟨b, hb, rfl⟩
      exact hRu r hb
    · intro _
      rw [preimage_image_eq _ base_injective]
      exact hRo r r.property.1
  have hext0_lf : LocallyFinite ext0 := fun x ↦ by
    cases hx : anc 0 x with
    | apex n =>
      by_cases hdep : x.depth = 0
      · cases x with
        | apex m =>
          refine ⟨G0, hG0o.mem_nhds (hAG0 ⟨m, rfl⟩), ?_⟩
          refine finite_empty.subset fun r ⟨y, hyE, hyG⟩ ↦ ?_
          have hdisj := inExt_disjoint_G (d := 0) (S := base '' (r : Set B)) (u := uR r) (G := G0)
            (by rintro _ ⟨b, hb, rfl⟩; exact (hRu r hb).2)
          exact Set.disjoint_left.mp hdisj hyE hyG
        | base b => simp [anc] at hx
        | child _ _ => simp [depth] at hdep
      · have hpos : 1 ≤ x.depth := Nat.pos_of_ne_zero hdep
        have hanc1 : anc 1 x ∈ range (child (.apex n)) := by
          have hdep1 : (anc 1 x).depth = 1 := anc_depth_eq hpos
          cases ha1 : anc 1 x with
          | apex _ => simp [ha1, depth] at hdep1
          | base _ => simp [ha1, depth] at hdep1
          | child v q =>
            have hv0 : v.depth = 0 := by
              rw [ha1] at hdep1
              dsimp only [depth] at hdep1
              omega
            have hanc0_eq : anc 0 (anc 1 x) = anc 0 x := by
              clear hdep1 ha1 hv0 hdep hpos hx
              induction x with
              | apex _ => rfl
              | base _ => rfl
              | child w' p' ih =>
                by_cases hw' : w'.depth + 1 ≤ 1
                · simp [anc, hw']
                · have h1' : anc 1 (.child w' p') = anc 1 w' :=
                    anc_child_of_lt (not_le.mp hw')
                  have h0' : anc 0 (.child w' p') = anc 0 w' :=
                    anc_child_of_lt (Nat.succ_pos _)
                  rw [h1', h0']
                  exact ih
            rw [ha1] at hanc0_eq
            have hanc0_v : anc 0 (.child v q) = v := by
              rw [anc_child_of_lt (Nat.succ_pos _)]
              cases v with
              | apex _ => rfl
              | base _ => rfl
              | child _ _ => simp [depth] at hv0
            rw [hanc0_v, hx] at hanc0_eq
            subst hanc0_eq
            exact ⟨q, rfl⟩
        have hnotap : ∀ m, anc 1 x ≠ .apex m := by
          intro m hm
          have := anc_depth_eq hpos
          rw [hm] at this
          simp [depth] at this
        let W1 : Set (BiconnectedBridgeTree B) := {y | upCone 1 (range (child (.apex n))) y}
        have hW1o : IsOpen W1 := isOpen_upCone (fun h ↦ (Nat.one_ne_zero h).elim) fun w hw ↦ by
          have hnotw : w ∉ range (child (.apex n)) := by
            rintro ⟨q, hq⟩
            rw [← hq] at hw
            simp [depth] at hw
          have hnotap' : ∀ m : ℕ, apex (B := B) m ∉ range (child (.apex n)) := by
            rintro m ⟨q, hq⟩
            cases hq
          refine ⟨?_, hnotw, hnotap'⟩
          by_cases hwa : w = .apex n
          · subst hwa
            have heq : copy (apex (B := B) n) ⁻¹' range (child (.apex n)) =
                ({neg} ∪ range topPt)ᶜ := by
              ext z
              rcases bridge_cases z with rfl | ⟨m, rfl⟩ | ⟨p, rfl⟩
              · simp
              · simp
              · simp [p.property.1, fun m ↦ (p.property.2 m).symm]
            rw [heq]
            exact (isClosed_singleton.union (by simpa using isClosed_topPts univ)).isOpen_compl
          · have heq : copy w ⁻¹' range (child (.apex n)) = ∅ := by
              ext z
              rcases bridge_cases z with rfl | ⟨m, rfl⟩ | ⟨p, rfl⟩
              · simp [hnotw]
              · simp
              · simp only [mem_preimage, copy_ord, mem_range, mem_empty_iff_false, iff_false,
                  not_exists]
                intro q hq
                exact hwa (child.inj hq).1.symm
            rw [heq]
            exact isOpen_empty
        have hxW1 : x ∈ W1 := upCone_of_anc_mem hpos hanc1 hnotap
        refine ⟨W1, hW1o.mem_nhds hxW1, finite_empty.subset fun r ⟨y, hyE, hyW1⟩ ↦ ?_⟩
        exact not_upCone_zero_and_upCone_one_apex (inExt_subset_upCone hyE) hyW1
    | base b =>
      obtain ⟨t, ht, htf⟩ := hRlf b
      obtain ⟨o, hot, hoo, hbo⟩ := mem_nhds_iff.mp ht
      let W0 : Set (BiconnectedBridgeTree B) := {y | upCone 0 (base '' o) y}
      have hW0o : IsOpen W0 := isOpen_upCone (fun _ ↦ by
          rwa [preimage_image_eq _ base_injective]) (fun _ hw ↦ (Nat.succ_ne_zero _ hw).elim)
      have hxW0 : x ∈ W0 := upCone_of_anc_mem (Nat.zero_le _) (hx ▸ ⟨b, hbo, rfl⟩)
        (fun _ hm ↦ by rw [hx] at hm; cases hm)
      refine ⟨W0, hW0o.mem_nhds hxW0, ?_⟩
      refine (htf.preimage (f := fun r : R' ↦ (⟨r.val, r.property.1⟩ : R))
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : R → Set B) h))).subset
        fun r ⟨y, hyE, hyW0⟩ ↦ ?_
      obtain ⟨_, ⟨z, hzr, rfl⟩, ⟨z', hz'o, hzz'⟩⟩ :=
        upCone_inter_nonempty (inExt_subset_upCone hyE) hyW0
      have hzeq := base_injective hzz'
      exact ⟨z, hzr, hot (hzeq ▸ hz'o)⟩
    | child _ _ =>
      have := anc_depth_eq (Nat.zero_le x.depth)
      rw [hx] at this
      simp [depth] at this
  refine ⟨range ext0, forall_mem_range.mpr hext0_open, hext0_lf.on_range,
    forall_mem_range.mpr fun r ↦ ⟨uR r, huR r, inExt_subset_u (by
      rintro _ ⟨b, hb, rfl⟩; exact (hRu r hb).1)⟩, ?_⟩
  intro x hx
  cases x with
  | apex n => exact Or.inl (hAsub ⟨n, rfl⟩)
  | base b =>
    by_cases hb : base b ∈ UA
    · exact Or.inl hb
    · obtain ⟨r, hrR, hbr⟩ := mem_sUnion.mp (hRcov.symm ▸ mem_univ b)
      obtain ⟨s, hsC, hrs⟩ := hRref r hrR
      rcases hsC with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl (hrs hbr)
      · right
        exact mem_sUnion.mpr ⟨ext0 ⟨r, hrR, u, hu, hrs⟩, mem_range_self _, ⟨rfl, b, hbr, rfl⟩⟩
  | child _ _ => simp [depth] at hx

/-- Local open refinement on a single bridge copy `copy w` separating `Wprev` from `closure Gk`. -/
private theorem bridgeLocalRef
    {U : Set (Set (BiconnectedBridgeTree B))} (hUo : ∀ u ∈ U, IsOpen u) (hU : ⋃₀ U = univ)
    {Wprev Gk : Set (BiconnectedBridgeTree B)} (hWprev : IsOpen Wprev) (hGcl : closure Gk ⊆ Wprev)
    (w : BiconnectedBridgeTree B) :
    ∃ R : Set (Set BiconnectedBridge.Space),
      (∀ r ∈ R, IsOpen r) ∧ ⋃₀ R = univ ∧
      LocallyFinite (fun r : R ↦ (r : Set BiconnectedBridge.Space)) ∧
      ∀ r ∈ R, r ⊆ copy w ⁻¹' Wprev ∨ ∃ u ∈ U, r ⊆ copy w ⁻¹' (u \ closure Gk) := by
  classical
  have : ParacompactSpace BiconnectedBridge.Space :=
    paracompactSpace_of_regularSpace_of_lindelofSpace
  let Cw : Set (Set BiconnectedBridge.Space) :=
    {copy w ⁻¹' Wprev} ∪ {s | ∃ u ∈ U, s = copy w ⁻¹' (u \ closure Gk)}
  have hCwo : ∀ s ∈ Cw, IsOpen s := by
    rintro s (rfl | ⟨u, hu, rfl⟩)
    · exact hWprev.preimage (continuous_copy w)
    · exact ((hUo u hu).sdiff isClosed_closure).preimage (continuous_copy w)
  have hCwcov : ⋃₀ Cw = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : copy w z ∈ Wprev
    · exact mem_sUnion.mpr ⟨copy w ⁻¹' Wprev, Or.inl rfl, hz⟩
    · obtain ⟨u, hu, hzu⟩ := mem_sUnion.mp (hU.symm ▸ mem_univ (copy w z))
      exact mem_sUnion.mpr ⟨copy w ⁻¹' (u \ closure Gk), Or.inr ⟨u, hu, rfl⟩,
        ⟨hzu, fun hcl ↦ hz (hGcl hcl)⟩⟩
  obtain ⟨R, hRo, hRcov, hRlf, hRref⟩ :=
    paracompactSpace_iff_sets.mp ‹ParacompactSpace BiconnectedBridge.Space› Cw hCwo hCwcov
  refine ⟨R, hRo, hRcov, hRlf, fun r hr ↦ ?_⟩
  obtain ⟨s, hs, hrs⟩ := hRref r hr
  rcases hs with rfl | ⟨u, hu, rfl⟩
  · exact Or.inl hrs
  · exact Or.inr ⟨u, hu, hrs⟩

/-- Open cone neighbourhood of a depth-`k + 1` child inside `copy w '' o'`. -/
private theorem isOpen_childCone {k : ℕ} {w : BiconnectedBridgeTree B} (hwk : w.depth = k)
    {o' : Set BiconnectedBridge.Space} (ho'o : IsOpen o')
    (ho'sub : o' ⊆ ({neg} ∪ range topPt)ᶜ) :
    IsOpen {y : BiconnectedBridgeTree B | upCone (k + 1) (copy w '' o') y} := by
  let O : Set (BiconnectedBridgeTree B) := copy w '' o'
  refine isOpen_upCone (fun h ↦ (Nat.succ_ne_zero _ h).elim) fun v hv ↦ ?_
  have hdisjW : v ∉ O := by
    rintro ⟨z, hz, heq⟩
    rcases bridge_cases z with rfl | ⟨m, rfl⟩ | ⟨q, rfl⟩
    · exact ho'sub hz (Or.inl rfl)
    · exact ho'sub hz (Or.inr ⟨m, rfl⟩)
    · rw [copy_ord] at heq
      have := congrArg depth heq
      simp [depth] at this
      omega
  have hdisjA : ∀ n, apex n ∉ O := by
    rintro n ⟨z, hz, heq⟩
    rcases bridge_cases z with rfl | ⟨m, rfl⟩ | ⟨q, rfl⟩
    · exact ho'sub hz (Or.inl rfl)
    · exact ho'sub hz (Or.inr ⟨m, rfl⟩)
    · rw [copy_ord] at heq; cases heq
  refine ⟨?_, hdisjW, hdisjA⟩
  by_cases hvw : v = w
  · subst hvw
    have hpre : copy v ⁻¹' O = o' := by
      ext z
      rcases bridge_cases z with rfl | ⟨m, rfl⟩ | ⟨q, rfl⟩
      · simp [hdisjW, show neg ∉ o' from fun h ↦ ho'sub h (Or.inl rfl)]
      · simp [hdisjA m, show topPt m ∉ o' from fun h ↦ ho'sub h (Or.inr ⟨m, rfl⟩)]
      · constructor
        · rintro ⟨z', hz', heq⟩
          rcases bridge_cases z' with rfl | ⟨m, rfl⟩ | ⟨q', rfl⟩
          · exact (ho'sub hz' (Or.inl rfl)).elim
          · exact (ho'sub hz' (Or.inr ⟨m, rfl⟩)).elim
          · rw [copy_ord, copy_ord] at heq
            obtain ⟨_, rfl⟩ := child.inj heq
            exact hz'
        · intro hq; exact ⟨q.val, hq, rfl⟩
    rw [hpre]
    exact ho'o
  · have hpre : copy v ⁻¹' O = ∅ := by
      ext z
      rcases bridge_cases z with rfl | ⟨m, rfl⟩ | ⟨q, rfl⟩
      · simp [hdisjW]
      · simp [hdisjA m]
      · simp only [mem_preimage, copy_ord, mem_empty_iff_false, iff_false]
        rintro ⟨z', hz', heq⟩
        rcases bridge_cases z' with rfl | ⟨m, rfl⟩ | ⟨q', rfl⟩
        · exact ho'sub hz' (Or.inl rfl)
        · exact ho'sub hz' (Or.inr ⟨m, rfl⟩)
        · rw [copy_ord] at heq
          exact hvw (child.inj heq).1.symm
    rw [hpre]
    exact isOpen_empty

/-- Inductive step: locally finite open refinement covering depth `k + 1` outside `Wprev`. -/
private theorem stepSucc [NormalSpace B]
    {U : Set (Set (BiconnectedBridgeTree B))} (hUo : ∀ u ∈ U, IsOpen u) (hU : ⋃₀ U = univ)
    (k : ℕ) (Wprev : Set (BiconnectedBridgeTree B))
    (hWprev : IsOpen Wprev) (hcovPrev : {x : BiconnectedBridgeTree B | x.depth ≤ k} ⊆ Wprev) :
    ∃ p : Set (Set (BiconnectedBridgeTree B)),
      (∀ v ∈ p, IsOpen v) ∧
      LocallyFinite (fun v : p ↦ (v : Set (BiconnectedBridgeTree B))) ∧
      (∀ v ∈ p, ∃ u ∈ U, v ⊆ u) ∧
      {x : BiconnectedBridgeTree B | x.depth ≤ k + 1} ⊆ Wprev ∪ ⋃₀ p := by
  classical
  have : NormalSpace (BiconnectedBridgeTree B) := normalSpace
  obtain ⟨Gk, hGko, hFsubG, hGcl⟩ :=
    exists_open_closure_subset (isClosed_depth_le k) hWprev hcovPrev
  have hAGk : range (apex (B := B)) ⊆ Gk := by
    rintro _ ⟨n, rfl⟩
    exact hFsubG (show (apex n).depth ≤ k from Nat.zero_le k)
  let Parent := {w : BiconnectedBridgeTree B // w.depth = k}
  choose RW hRWo hRWcov hRWlf hRWref using fun w : Parent ↦
    bridgeLocalRef hUo hU hWprev hGcl w.val
  let RW' (w : Parent) : Set (Set BiconnectedBridge.Space) :=
    {r ∈ RW w | ∃ u ∈ U, r ⊆ copy w.val ⁻¹' (u \ closure Gk)}
  choose uRW huRW hRWu using fun (w : Parent) (r : RW' w) ↦ r.property.2
  let idx := Σ w : Parent, RW' w
  let seedS (i : idx) : Set (BiconnectedBridgeTree B) :=
    copy i.1.val '' (i.2 : Set BiconnectedBridge.Space)
  have hseedSub : ∀ i : idx, seedS i ⊆ uRW i.1 i.2 \ closure Gk := by
    rintro ⟨w, r⟩ _ ⟨z, hz, rfl⟩
    exact hRWu w r hz
  have hseedDisjW : ∀ i : idx, i.1.val ∉ seedS i := fun i hmem ↦
    (hseedSub i hmem).2 (subset_closure (hFsubG (show i.1.val.depth ≤ k from i.1.property.le)))
  have hseedDisjApex : ∀ (i : idx) (n : ℕ), apex n ∉ seedS i := fun i n hmem ↦
    (hseedSub i hmem).2 (subset_closure (hAGk ⟨n, rfl⟩))
  have hseedPre : ∀ (i : idx) (v : BiconnectedBridgeTree B), v.depth + 1 = k + 1 →
      copy v ⁻¹' seedS i = if v = i.1.val then (i.2 : Set BiconnectedBridge.Space) else ∅ := by
    intro i v hv
    ext z
    rcases bridge_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
    · by_cases hvi : v = i.1.val
      · subst hvi
        have hneg_not : neg ∉ (i.2 : Set BiconnectedBridge.Space) := fun hn ↦
          hseedDisjW i ⟨neg, hn, copy_neg _⟩
        simp [hseedDisjW i, hneg_not]
      · have hv_not : v ∉ seedS i := fun hmem ↦
          (hseedSub i hmem).2 (subset_closure (hFsubG (show v.depth ≤ k by omega)))
        simp [hvi, hv_not]
    · have htop_not : topPt n ∉ (i.2 : Set BiconnectedBridge.Space) := fun ht ↦
        hseedDisjApex i n ⟨topPt n, ht, copy_topPt _ n⟩
      by_cases hvi : v = i.1.val <;> simp [hvi, hseedDisjApex i n, htop_not]
    · by_cases hvi : v = i.1.val
      · subst hvi
        simp only [mem_preimage, copy_ord, ite_true]
        constructor
        · rintro ⟨z', hz', heq⟩
          rcases bridge_cases z' with rfl | ⟨m, rfl⟩ | ⟨q, rfl⟩
          · rw [copy_neg] at heq
            have := congrArg depth heq
            simp [depth] at this
          · rw [copy_topPt] at heq; cases heq
          · rw [copy_ord] at heq
            obtain ⟨_, rfl⟩ := child.inj heq
            exact hz'
        · intro hp
          exact ⟨p.val, hp, copy_ord _ p⟩
      · simp only [mem_preimage, copy_ord, ite_eq_right hvi, mem_empty_iff_false, iff_false]
        rintro ⟨z', _, heq⟩
        rcases bridge_cases z' with rfl | ⟨m, rfl⟩ | ⟨q, rfl⟩
        · rw [copy_neg] at heq
          have hdep' := congrArg depth heq
          dsimp only [depth] at hdep'
          have hvk : v.depth = k := by omega
          have hik : i.1.val.depth = k := i.1.property
          omega
        · rw [copy_topPt] at heq; cases heq
        · rw [copy_ord] at heq
          obtain ⟨heqv, _⟩ := child.inj heq
          exact hvi heqv.symm
  let extK : idx → Set (BiconnectedBridgeTree B) :=
    fun i ↦ {x | inExt (k + 1) (seedS i) (uRW i.1 i.2) Gk x}
  have hextK_open : ∀ i : idx, IsOpen (extK i) := fun i ↦ by
    refine isOpen_inExt (hUo _ (huRW i.1 i.2)) hAGk (hseedSub i)
      (fun h ↦ (Nat.succ_ne_zero _ h).elim) fun v hv ↦ ?_
    refine ⟨?_, ?_, hseedDisjApex i⟩
    · rw [hseedPre i v hv]
      split_ifs
      · exact hRWo i.1 i.2 i.2.property.1
      · exact isOpen_empty
    · intro hmem
      exact (hseedSub i hmem).2 (subset_closure (hFsubG (show v.depth ≤ k by omega)))
  have hextK_lf : LocallyFinite extK := fun x ↦ by
    by_cases hxle : x.depth ≤ k
    · refine ⟨Gk, hGko.mem_nhds (hFsubG hxle), finite_empty.subset fun i ⟨y, hyE, hyG⟩ ↦ ?_⟩
      exact Set.disjoint_left.mp
        (inExt_disjoint_G ((hseedSub i).trans (fun _ h ↦ h.2))) hyE hyG
    · have hge : k + 1 ≤ x.depth := Nat.succ_le_of_lt (not_le.mp hxle)
      have hdep : (anc (k + 1) x).depth = k + 1 := anc_depth_eq hge
      cases ha : anc (k + 1) x with
      | apex _ => simp [ha, depth] at hdep
      | base _ => simp [ha, depth] at hdep
      | child w p =>
        have hwk : w.depth = k := by
          rw [ha] at hdep
          dsimp only [depth] at hdep
          omega
        let wp : Parent := ⟨w, hwk⟩
        obtain ⟨t, ht, htf⟩ := hRWlf wp p.val
        obtain ⟨o, hot, hoo, hpo⟩ := mem_nhds_iff.mp ht
        let o' : Set BiconnectedBridge.Space := o ∩ ({neg} ∪ range topPt)ᶜ
        have ho'o : IsOpen o' :=
          hoo.inter (isClosed_singleton.union (by simpa using isClosed_topPts univ)).isOpen_compl
        have hpo' : p.val ∈ o' :=
          ⟨hpo, by simp [p.property.1, fun m ↦ (p.property.2 m).symm]⟩
        let O : Set (BiconnectedBridgeTree B) := copy w '' o'
        let Wc : Set (BiconnectedBridgeTree B) := {y | upCone (k + 1) O y}
        have hWco : IsOpen Wc := isOpen_childCone hwk ho'o inter_subset_right
        have hxWc : x ∈ Wc := upCone_of_anc_mem hge
          (ha ▸ ⟨p.val, hpo', copy_ord w p⟩)
          (fun _ hm ↦ by rw [ha] at hm; cases hm)
        refine ⟨Wc, hWco.mem_nhds hxWc, ?_⟩
        let S : Set idx :=
          (fun r : RW' wp ↦ (⟨wp, r⟩ : idx)) ''
            {r : RW' wp | ((r : Set BiconnectedBridge.Space) ∩ t).Nonempty}
        have hSfin : S.Finite := by
          let f : RW' wp → RW wp := fun r ↦ ⟨r.val, r.property.1⟩
          have hf : Set.InjOn f {r : RW' wp | ((r : Set BiconnectedBridge.Space) ∩ t).Nonempty} :=
            fun _ _ _ _ h ↦
              Subtype.ext (congrArg (Subtype.val : RW wp → Set BiconnectedBridge.Space) h)
          exact (htf.preimage hf).image _
        refine hSfin.subset fun i ⟨y, hyE, hyWc⟩ ↦ ?_
        obtain ⟨z, hzS, hzO⟩ := upCone_inter_nonempty (inExt_subset_upCone hyE) hyWc
        obtain ⟨z1, hz1r, rfl⟩ := hzS
        obtain ⟨z2, hz2o', heq⟩ := hzO
        rcases bridge_cases z2 with rfl | ⟨m, rfl⟩ | ⟨q2, rfl⟩
        · exact (hz2o'.2 (Or.inl rfl)).elim
        · exact (hz2o'.2 (Or.inr ⟨m, rfl⟩)).elim
        · rw [copy_ord] at heq
          rcases bridge_cases z1 with rfl | ⟨m, rfl⟩ | ⟨q1, rfl⟩
          · rw [copy_neg] at heq
            have hdep' := congrArg depth heq
            dsimp only [depth] at hdep'
            have hik : i.1.val.depth = k := i.1.property
            omega
          · rw [copy_topPt] at heq; cases heq
          · rw [copy_ord] at heq
            obtain ⟨heqw, heqq⟩ := child.inj heq
            have hwp : i.1 = wp := Subtype.ext heqw.symm
            cases i with
            | mk w' r' =>
              dsimp at hwp heqw heqq hz1r
              subst hwp
              exact ⟨r', ⟨q1.val, hz1r, hot (heqq ▸ hz2o'.1)⟩, rfl⟩
  refine ⟨range extK, forall_mem_range.mpr hextK_open, hextK_lf.on_range,
    forall_mem_range.mpr fun i ↦ ⟨uRW i.1 i.2, huRW i.1 i.2,
      inExt_subset_u ((hseedSub i).trans sdiff_subset)⟩, ?_⟩
  intro x hx
  dsimp only [mem_ofPred_eq] at hx
  by_cases hxle : x.depth ≤ k
  · exact Or.inl (hcovPrev hxle)
  · have hxeq : x.depth = k + 1 := by omega
    cases x with
    | apex _ => simp [depth] at hxeq
    | base _ => simp [depth] at hxeq
    | child w p =>
      have hwk : w.depth = k := by simpa [depth] using hxeq
      by_cases hxw : child w p ∈ Wprev
      · exact Or.inl hxw
      · let wp : Parent := ⟨w, hwk⟩
        obtain ⟨r, hrR, hpr⟩ := mem_sUnion.mp ((hRWcov wp).symm ▸ mem_univ p.val)
        rcases hRWref wp r hrR with hsubW | ⟨u, hu, hsubU⟩
        · exact Or.inl (by simpa [copy_ord] using hsubW hpr)
        · right
          refine mem_sUnion.mpr ⟨extK ⟨wp, ⟨r, hrR, u, hu, hsubU⟩⟩, mem_range_self _, ?_⟩
          simp only [extK, mem_ofPred_eq, inExt, hwk, ite_true]
          exact ⟨p.val, hpr, copy_ord w p⟩

/-- Paracompactness passes from a T₁, normal, paracompact seed to its ultrafilter bridge tree. -/
theorem paracompactSpace [T1Space B] [NormalSpace B] [ParacompactSpace B] :
    ParacompactSpace (BiconnectedBridgeTree B) := by
  classical
  have : RegularSpace B := inferInstance
  have : RegularSpace (BiconnectedBridgeTree B) := regularSpace
  refine paracompactSpace_of_sigma_locallyFinite fun U hUo hU ↦ ?_
  have hapex : ∀ n : ℕ, ∃ u ∈ U, apex n ∈ u := fun n ↦
    mem_sUnion.mp (hU.symm ▸ mem_univ (apex n))
  choose uApex huApex hApexMem using hapex
  let UA : Set (BiconnectedBridgeTree B) := ⋃ n, uApex n
  have hUAo : IsOpen UA := isOpen_iUnion fun n ↦ hUo _ (huApex n)
  have hAsub : range (apex (B := B)) ⊆ UA := by
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n, hApexMem n⟩
  have hStep0 := stepZero hUo hU hUAo hAsub
  have hStepNext := fun k W hW hcov ↦ stepSucc hUo hU k W hW hcov
  -- Build the sequence `(L k, W k)` by `Nat.rec` using `Classical.choose`.
  let State (k : ℕ) :=
    {p : Set (Set (BiconnectedBridgeTree B)) × Set (BiconnectedBridgeTree B) //
      (∀ v ∈ p.1, IsOpen v) ∧
      LocallyFinite (fun v : p.1 ↦ (v : Set (BiconnectedBridgeTree B))) ∧
      (∀ v ∈ p.1, ∃ u ∈ U, v ⊆ u) ∧
      IsOpen p.2 ∧
      {x : BiconnectedBridgeTree B | x.depth ≤ k} ⊆ p.2}
  let s0 : State 0 :=
    ⟨(hStep0.choose, UA ∪ ⋃₀ hStep0.choose),
      hStep0.choose_spec.1,
      hStep0.choose_spec.2.1,
      hStep0.choose_spec.2.2.1,
      hUAo.union (isOpen_sUnion hStep0.choose_spec.1),
      hStep0.choose_spec.2.2.2⟩
  let sNext (k : ℕ) (prev : State k) : State (k + 1) :=
    let h := hStepNext k prev.val.2 prev.property.2.2.2.1 prev.property.2.2.2.2
    ⟨(h.choose, prev.val.2 ∪ ⋃₀ h.choose),
      h.choose_spec.1,
      h.choose_spec.2.1,
      h.choose_spec.2.2.1,
      prev.property.2.2.2.1.union (isOpen_sUnion h.choose_spec.1),
      h.choose_spec.2.2.2⟩
  let seq : ∀ k : ℕ, State k := fun k ↦ Nat.rec s0 sNext k
  have hseqW : ∀ k : ℕ, (seq k).val.2 = UA ∪ ⋃ j ≤ k, ⋃₀ (seq j).val.1 := by
    intro k
    induction k with
    | zero =>
      change UA ∪ ⋃₀ hStep0.choose = UA ∪ ⋃ j ≤ 0, ⋃₀ (seq j).val.1
      ext x; simp [seq, s0]
    | succ k ih =>
      change (seq k).val.2 ∪ ⋃₀ (seq (k + 1)).val.1 = UA ∪ ⋃ j ≤ k + 1, ⋃₀ (seq j).val.1
      rw [ih]
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((hx | ⟨j, hj, hx⟩) | hx)
        · exact Or.inl hx
        · exact Or.inr ⟨j, Nat.le_succ_of_le hj, hx⟩
        · exact Or.inr ⟨k + 1, le_rfl, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact Or.inl (Or.inl hx)
        · by_cases hjk : j ≤ k
          · exact Or.inl (Or.inr ⟨j, hjk, hx⟩)
          · have heq : j = k + 1 := by omega
            subst heq
            exact Or.inr hx
  let V : ℕ → Set (Set (BiconnectedBridgeTree B)) := fun m ↦
    if m % 2 = 0 then {uApex (m / 2)} else (seq (m / 2)).val.1
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro m v hv
    dsimp [V] at hv
    split_ifs at hv with h
    · rw [mem_singleton_iff.mp hv]; exact hUo _ (huApex _)
    · exact (seq (m / 2)).property.1 v hv
  · refine eq_univ_of_forall fun x ↦ ?_
    have hcov := (seq x.depth).property.2.2.2.2 (le_rfl : x.depth ≤ x.depth)
    rw [hseqW x.depth] at hcov
    rcases hcov with hA | hL
    · obtain ⟨n, hxn⟩ := mem_iUnion.mp hA
      exact mem_iUnion.mpr ⟨2 * n, mem_sUnion.mpr ⟨uApex n, by simp [V], hxn⟩⟩
    · obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hL
      refine mem_iUnion.mpr ⟨2 * j + 1, ?_⟩
      have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      simp only [V, hmod, ite_false]
      rw [hdiv]
      exact hxj
  · intro m
    by_cases hm : m % 2 = 0
    · have hEq : V m = {uApex (m / 2)} := by simp [V, hm]
      rw [locallyFinite_subtype_iff]
      intro x
      refine ⟨univ, univ_mem, (Set.finite_singleton (uApex (m / 2))).subset fun v hv ↦ ?_⟩
      rw [hEq] at hv
      exact hv.1
    · have hEq : V m = (seq (m / 2)).val.1 := by simp [V, hm]
      rw [locallyFinite_subtype_iff]
      have hlf := locallyFinite_subtype_iff.mp (seq (m / 2)).property.2.1
      simpa only [hEq] using hlf
  · intro m v hv
    by_cases hm : m % 2 = 0
    · simp only [V, hm, ite_true] at hv
      exact ⟨uApex (m / 2), huApex _, (mem_singleton_iff.mp hv).subset⟩
    · simp only [V, hm, ite_false] at hv
      exact (seq (m / 2)).property.2.2.1 v hv

/-- Failure of paracompactness passes from the seed to its ultrafilter bridge tree. -/
theorem not_paracompactSpace_of_not (h : ¬ParacompactSpace B) :
    ¬ParacompactSpace (BiconnectedBridgeTree B) :=
  fun _ ↦ h isClosedEmbedding_base.paracompactSpace

end BiconnectedBridgeTree

end TopologyByExample
