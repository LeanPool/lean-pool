/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Orderly

/-!
# Balogh's spaces are `T₁`, strongly zero-dimensional and normal

For `κ ≥ ℵ₁` this file proves the easy half of Balogh's Lemma 2.1 for the space `BaloghX κ`
built in `Balogh.Setup`, together with the facts about the row prefixes `W μ`:

* `exists_stage`: every open set is already open before some stage,
  because each open set is a union of at most `2 ^ κ` finite intersections of subbasic sets and
  the cofinality of `2 ^ (2 ^ κ)` exceeds `2 ^ κ`;
* `exists_served`, `served_unique`: every binary open cover is served at exactly one stage;
* `exists_isClopen_shrink_baloghX`: every binary open cover has a clopen shrinking (strong
  zero-dimensionality in the binary form); `T1Space`, `normalSpace`;
* `exists_open_seq_iInter_eq` and `isGδ_prod_univ` (Lemma 2.1(b)): `Y × ω₁` is a countable
  intersection of open sets for every set of columns `Y`;
* the row prefixes `W μ = 2 ^ κ × μ` are open, increase, cover the space, and every point of
  `W μ` lies in `W (ν + 1)` for some `ν < μ`.

The proofs follow the paper (§2), with details supplied by us; nothing here is claimed as new. The
stage-bound and normality arguments are adapted from the library's formalization of Balogh's
screenable Dowker space (`TopologyByExample.OpenProblems.Solutions.TbeOp0381.Frame`).

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, §1–2 (Lemma 2.1).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace Topology
open scoped Cardinal

namespace TopologyByExample.Morita.Balogh

variable {κ : Cardinal.{0}}

/-! ## Open sets of the subbase -/

theorem isOpen_of_mem_subbase {U : Set (Pt κ)} (h : U ∈ subbase (κ := κ)) :
    IsOpen[baloghTop κ] U :=
  isOpen_generateFrom_of_mem h

theorem isOpen_of_mem_base0 {U : Set (Pt κ)} (h : U ∈ (base0 : Set (Set (Pt κ)))) :
    IsOpen[baloghTop κ] U :=
  isOpen_of_mem_subbase (Or.inl h)

theorem isOpen_Wset (μ : Omega1) : IsOpen[baloghTop κ] (Wset μ) :=
  isOpen_of_mem_base0 (Or.inl ⟨μ, rfl⟩)

theorem isOpen_compl_singleton_pt (x : Pt κ) : IsOpen[baloghTop κ] ({x}ᶜ : Set (Pt κ)) :=
  isOpen_of_mem_base0 (Or.inr ⟨x, rfl⟩)

theorem isOpen_of_mem_stageSets {η : Stage κ} {U : Set (Pt κ)} (h : U ∈ stageSets Served η) :
    IsOpen[baloghTop κ] U := by
  refine isOpen_of_mem_subbase (Or.inr ?_)
  simp only [mem_iUnion]
  exact ⟨η, mem_univ η, h⟩

/-- The pieces added at a served stage are open. -/
theorem isOpen_piece {ξ : Stage κ} (hξ : Served ξ) {c : Cover κ} (hreq : req κ ξ = .inr c)
    (b : Bool) : IsOpen[baloghTop κ] (piece c b) := by
  refine isOpen_of_mem_stageSets (η := ξ) (Or.inl ⟨hξ, ?_⟩)
  simp only [reqPieces, hreq, Sum.elim_inr, coverPieces]
  cases b
  exacts [Or.inl rfl, Or.inr rfl]

/-- The pieces added at a served stage are clopen. -/
theorem isClopen_piece {ξ : Stage κ} (hξ : Served ξ) {c : Cover κ} (hreq : req κ ξ = .inr c)
    (b : Bool) : @IsClopen (BaloghX κ) _ (piece c b) := by
  refine ⟨⟨?_⟩, isOpen_piece hξ hreq b⟩
  change @IsOpen (Pt κ) (baloghTop κ) (piece c b)ᶜ
  rw [compl_piece c b]
  exact isOpen_piece hξ hreq _

/-- The sets `gset Y n` of a set-of-columns stage are open. -/
theorem isOpen_gset_of_req {ξ : Stage κ} {Y : Set (Col κ)} (hreq : req κ ξ = .inl Y) (n : ℕ) :
    IsOpen[baloghTop κ] (gset Y n) := by
  refine isOpen_of_mem_stageSets (η := ξ) (Or.inr ?_)
  simp only [reqG, hreq, Sum.elim_inl]
  exact ⟨n, rfl⟩

/-! ## Monotonicity of the stage topologies -/

theorem subbaseOf_mono {s t : Set (Stage κ)} (h : s ⊆ t) :
    subbaseOf Served s ⊆ subbaseOf Served t := by
  rintro U (hU | hU)
  · exact Or.inl hU
  · simp only [mem_iUnion] at hU
    obtain ⟨η, hη, hU⟩ := hU
    exact Or.inr (by simp only [mem_iUnion]; exact ⟨η, h hη, hU⟩)

theorem isOpen_topBelow_mono {ξ η : Stage κ} (h : ξ ≤ η) {U : Set (Pt κ)}
    (hU : IsOpen[topBelow ξ] U) : IsOpen[topBelow η] U :=
  hU.mono (generateFrom_anti (subbaseOf_mono (Iio_subset_Iio h)))

/-- A set open before some stage is open. -/
theorem isOpen_of_isOpen_topBelow {ξ : Stage κ} {U : Set (Pt κ)} (hU : IsOpen[topBelow ξ] U) :
    IsOpen[baloghTop κ] U :=
  hU.mono (generateFrom_anti (subbaseOf_mono (subset_univ _)))

/-! ## Every open set is open before some stage -/

theorem exists_finset_of_mem_subbase {U : Set (Pt κ)} (h : U ∈ subbase (κ := κ)) :
    ∃ s : Finset (Stage κ), U ∈ subbaseOf Served (s : Set (Stage κ)) := by
  classical
  rcases h with h | h
  · exact ⟨∅, Or.inl h⟩
  · simp only [mem_iUnion] at h
    obtain ⟨η, -, h⟩ := h
    exact ⟨{η}, Or.inr (by simp only [mem_iUnion]; exact ⟨η, by simp, h⟩)⟩

theorem exists_finset_of_isOpen {U : Set (Pt κ)} (hU : IsOpen[baloghTop κ] U) {x : Pt κ}
    (hx : x ∈ U) : ∃ (s : Finset (Stage κ)) (V : Set (Pt κ)), x ∈ V ∧ V ⊆ U ∧
      IsOpen[generateFrom (subbaseOf Served (s : Set (Stage κ)))] V := by
  classical
  let _ : TopologicalSpace (Pt κ) := baloghTop κ
  have hB := @isTopologicalBasis_of_subbasis _ (baloghTop κ) _ rfl
  obtain ⟨_, ⟨f, ⟨hfin, hfs⟩, rfl⟩, hxf, hfU⟩ := hB.exists_subset_of_mem_open hx hU
  have hstage : ∀ t, ∃ s : Finset (Stage κ), t ∈ f → t ∈ subbaseOf Served (s : Set (Stage κ)) := by
    intro t
    by_cases ht : t ∈ f
    · obtain ⟨s, hs⟩ := exists_finset_of_mem_subbase (hfs ht)
      exact ⟨s, fun _ ↦ hs⟩
    · exact ⟨∅, fun h ↦ absurd h ht⟩
  choose g hg using hstage
  refine ⟨hfin.toFinset.biUnion g, ⋂₀ f, hxf, hfU, ?_⟩
  refine @Finite.isOpen_sInter _ (generateFrom (subbaseOf Served
    ((hfin.toFinset.biUnion g : Finset (Stage κ)) : Set (Stage κ)))) _ hfin fun t ht ↦
      isOpen_generateFrom_of_mem ?_
  refine subbaseOf_mono ?_ (hg t ht)
  intro η hη
  simp only [Finset.coe_biUnion, Finite.coe_toFinset, mem_iUnion]
  exact ⟨t, ht, hη⟩

/-- Families of finite sets of stages indexed by the points are bounded. -/
theorem exists_stage_bound (hκ : ℵ₁ ≤ κ) (g : Pt κ → Finset (Stage κ)) :
    ∃ ξ : Stage κ, ∀ y, ∀ η ∈ g y, η < ξ := by
  have h0 := aleph0_le_of_aleph_one_le hκ
  have h2 : ℵ₀ ≤ (2 : Cardinal.{0}) ^ κ := (aleph0_lt_two_power h0).le
  have hb : ∀ y, ∃ ξ : Stage κ, ∀ η ∈ g y, η < ξ := fun y ↦ by
    obtain ⟨ξ, hξ⟩ := exists_stage_above h0 (ι := g y) (Cardinal.mk_le_aleph0.trans h2)
      Subtype.val
    exact ⟨ξ, fun η hη ↦ hξ ⟨η, hη⟩⟩
  choose b hb using hb
  obtain ⟨ξ, hξ⟩ := exists_stage_above h0 (mk_col_prod_omega1 h0).le b
  exact ⟨ξ, fun y η hη ↦ (hb y η hη).trans (hξ y)⟩

/-- Every open set is open before some stage. -/
theorem exists_stage (hκ : ℵ₁ ≤ κ) {U : Set (Pt κ)} (hU : IsOpen[baloghTop κ] U) :
    ∃ ξ, IsOpen[topBelow ξ] U := by
  classical
  have hloc : ∀ x : Pt κ, ∃ (s : Finset (Stage κ)) (V : Set (Pt κ)),
      x ∈ U → x ∈ V ∧ V ⊆ U ∧ IsOpen[generateFrom (subbaseOf Served (s : Set (Stage κ)))] V := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨s, V, h⟩ := exists_finset_of_isOpen hU hx
      exact ⟨s, V, fun _ ↦ h⟩
    · exact ⟨∅, ∅, fun h ↦ absurd h hx⟩
  choose s V hV using hloc
  obtain ⟨ξ, hξ⟩ := exists_stage_bound hκ s
  refine ⟨ξ, ?_⟩
  have hUe : U = ⋃ x ∈ U, V x := by
    apply Subset.antisymm
    · intro x hx
      exact mem_biUnion hx (hV x hx).1
    · exact iUnion₂_subset fun x hx ↦ (hV x hx).2.1
  rw [hUe]
  let _ : TopologicalSpace (Pt κ) := topBelow ξ
  refine isOpen_biUnion fun x hx ↦ ?_
  refine (hV x hx).2.2.mono (generateFrom_anti (subbaseOf_mono ?_))
  intro η hη
  exact hξ x η hη

/-! ## Served stages -/

/-- A request is served at most once. -/
theorem served_unique {ξ η : Stage κ} (hξ : Served ξ) (hη : Served η)
    (h : req κ ξ = req κ η) : ξ = η := by
  rcases lt_trichotomy ξ η with hlt | heq | hgt
  · exact absurd h (((served_iff η).1 hη).choose_spec.2.2.2 ξ hlt hξ)
  · exact heq
  · exact absurd h.symm (((served_iff ξ).1 hξ).choose_spec.2.2.2 η hgt hη)

/-- **Every binary open cover is served** at some stage. -/
theorem exists_served (hκ : ℵ₁ ≤ κ) {c : Cover κ} (hcov : c.1 ∪ c.2 = univ)
    (h₀ : IsOpen[baloghTop κ] c.1) (h₁ : IsOpen[baloghTop κ] c.2) :
    ∃ ξ, Served ξ ∧ req κ ξ = .inr c := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_stage hκ h₀
  obtain ⟨ξ₁, hξ₁⟩ := exists_stage hκ h₁
  obtain ⟨η, hη, hreq⟩ := req_inr_frequently hκ c (max ξ₀ ξ₁)
  by_cases hA : Served η
  · exact ⟨η, hA, hreq⟩
  · by_contra hno
    refine hA ((served_iff η).2 ⟨c, hreq, hcov, fun b ↦ ?_, fun η' _ hη' he ↦ ?_⟩)
    · cases b
      · exact isOpen_topBelow_mono ((le_max_left _ _).trans hη.le) hξ₀
      · exact isOpen_topBelow_mono ((le_max_right _ _).trans hη.le) hξ₁
    · exact hno ⟨η', hη', he.trans hreq⟩

/-! ## Lemma 2.1(a): `T₁`, strongly zero-dimensional, normal -/

/-- Points are closed: complements of points are subbasic. -/
instance : T1Space (BaloghX κ) :=
  ⟨fun x ↦ by
    rw [← isOpen_compl_iff]
    exact isOpen_compl_singleton_pt (κ := κ) x⟩

/-- **Strong zero-dimensionality (binary form).** Every binary open cover `(U₀, U₁)` has a clopen
shrinking: a clopen `P ⊆ U₁` with `Pᶜ ⊆ U₀`. -/
theorem exists_isClopen_shrink_baloghX (hκ : ℵ₁ ≤ κ) {U₀ U₁ : Set (BaloghX κ)}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (hcov : U₀ ∪ U₁ = univ) :
    ∃ P : Set (BaloghX κ), IsClopen P ∧ P ⊆ U₁ ∧ Pᶜ ⊆ U₀ := by
  obtain ⟨ξ, hξ, hreq⟩ := exists_served (c := (U₀, U₁)) hκ hcov h₀ h₁
  refine ⟨piece (U₀, U₁) true, isClopen_piece hξ hreq true, piece_true_subset hcov, ?_⟩
  intro x hx
  apply piece_false_subset (c := (U₀, U₁)) hcov
  have : side (U₀, U₁) x ≠ true := hx
  change side (U₀, U₁) x = false
  simpa using this

/-- **Normality.** -/
theorem normalSpace (hκ : ℵ₁ ≤ κ) : NormalSpace (BaloghX κ) := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  have hcov : tᶜ ∪ sᶜ = univ := by
    rw [← compl_inter, inter_comm, hst.inter_eq, compl_empty]
  obtain ⟨P, hP, hP₁, hP₀⟩ :=
    exists_isClopen_shrink_baloghX hκ ht.isOpen_compl hs.isOpen_compl hcov
  refine ⟨Pᶜ, P, hP.compl.isOpen, hP.isOpen, fun x hx hxP ↦ hP₁ hxP hx, fun x hx ↦ ?_,
    disjoint_compl_left⟩
  by_contra hxP
  exact hP₀ hxP hx

/-! ## Lemma 2.1(b): `Y × ω₁` is a `G_δ` -/

/-- **Lemma 2.1(b).** For every set of columns `Y`, `Y × ω₁` is the intersection of a sequence of
open sets (the sets `gset Y n` of the unique stage requesting `Y`). -/
theorem exists_open_seq_iInter_eq (hκ : ℵ₁ ≤ κ) (Y : Set (Col κ)) :
    ∃ G : ℕ → Set (Pt κ), (∀ n, IsOpen[baloghTop κ] (G n)) ∧ ⋂ n, G n = Y ×ˢ univ := by
  obtain ⟨ξ, hξ, -⟩ := req_inl_existsUnique hκ Y
  exact ⟨gset Y, isOpen_gset_of_req hξ, iInter_gset Y⟩

theorem isGδ_prod_univ (hκ : ℵ₁ ≤ κ) (Y : Set (Col κ)) :
    @IsGδ (BaloghX κ) _ (Y ×ˢ univ) := by
  obtain ⟨G, hG, hGY⟩ := exists_open_seq_iInter_eq hκ Y
  let _ : TopologicalSpace (Pt κ) := baloghTop κ
  have : IsGδ (⋂ n, G n) := IsGδ.iInter_of_isOpen hG
  rw [hGY] at this
  exact this

/-! ## The row prefixes -/

theorem wset_mono : Monotone (Wset (κ := κ)) :=
  fun _ _ h _ hx ↦ lt_of_lt_of_le hx h

theorem iUnion_wset : ⋃ μ, Wset (κ := κ) μ = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨Order.succ x.2, Order.lt_succ x.2⟩

/-- Continuity at limits: every point of `W μ` lies in `W (ν + 1)` for some `ν < μ`. -/
theorem wset_cont (x : Pt κ) (μ : Omega1) (hx : x ∈ Wset μ) :
    ∃ ν < μ, x ∈ Wset (Order.succ ν) :=
  ⟨x.2, hx, Order.lt_succ x.2⟩

end TopologyByExample.Morita.Balogh
