/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfacePairB
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimI

/-! # The holes of `U_N` at time `m` are full continua ([Jas26a, Section 2.2, Lemma 2.1])

`Y.1.2 ∩ Tn F K m`, `Y ∈ Ct R m`, are the components of `A_m`: pairwise disjoint non-degenerate
full continua in the bounded connected open set `U_N = F^[n] ⁻¹' U`, finitely many, with union
`A_m`.
-/

public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Surf
open AlignActual (Hole Ct)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : Frame F x₀ K n} {U : Set ℂ}

omit [NeZero p] in
lemma hole_eq {m : ℕ} (hm : m ≤ n) {Y : R.Disk} (hY : Y ∈ Ct R m) :
    Y.val.2 ∩ Tn F K m = Y.val.2 ∩ Tn F K n :=
  Subset.antisymm (inter_subset_inter_right _ (Tn_mono R hm)) (hole_sub hm hY)

omit [NeZero p] in
lemma hole_im {Y : R.Disk} {z : ℂ} (hz : z ∈ Y.val.2 ∩ Tn F K n) : F^[n] z ∈ K Y.val.1 := by
  refine (R.nbds.inter Y.val.1).subset ⟨?_, hz.2⟩
  obtain ⟨u, hu, h1⟩ := Y.property
  have := hz.1; rw [← h1] at this
  exact (connectedComponentIn_subset _ _ this : z ∈ F^[n] ⁻¹' R.W Y.val.1)

omit [NeZero p] in
lemma hole_conn (Y : R.Disk) : IsConnected (Y.val.2 ∩ Tn F K n) := by
  obtain ⟨u, hu, h1⟩ := Y.property
  rw [← h1]; exact (level R.dbl R.cyc R.nbds Y.val.1 n u hu).2

omit [NeZero p] in
lemma hole_compact (Y : R.Disk) : IsCompact (Y.val.2 ∩ Tn F K n) :=
  by
  have h1 : Y.val.2 ∩ Tn F K n = Y.val.2 ∩ F^[n] ⁻¹' K Y.val.1 :=
    Subset.antisymm (fun z hz => ⟨hz.1, hole_im hz⟩) fun z hz =>
      ⟨hz.1, mem_iUnion.2 ⟨_, hz.2⟩⟩
  rw [h1]
  exact
    ((R.dbl.proper_iter n).isCompact_preimage (R.cyc.compact _)).of_isClosed_subset
      (Strips.closed_part Y (R.cyc.compact _) (R.nbds.sub _)) inter_subset_right

omit [NeZero p] in
/-- The holes are not points. -/
lemma hole_nontrivial (hK : ∀ i, (K i).Nontrivial) (Y : R.Disk) :
    (Y.val.2 ∩ Tn F K n).Nontrivial :=
  by
  obtain ⟨b, hb⟩ := (hole_conn Y).nonempty
  have h1 : F^[n] '' Y.val.2 ∈ 𝓝 (F^[n] b) :=
    (R.dbl.isOpenMap_iter n _ (disk_open Y)).mem_nhds ⟨b, hb.1, rfl⟩
  have h2 : AccPt (F^[n] b) (𝓟 (K Y.val.1)) :=
    (R.cyc.conn Y.val.1).isPreconnected.preperfect_of_nontrivial (hK _) _ (hole_im hb)
  obtain ⟨v, ⟨⟨z, hz, rfl⟩, h3⟩, h4⟩ := accPt_iff_nhds.1 h2 _ h1
  exact ⟨b, hb, z, ⟨hz, mem_iUnion.2 ⟨_, h3⟩⟩, fun h => h4 (h ▸ rfl)⟩

omit [NeZero p] in
/-- **The holes are full**, by the maximum principle for the open map `F^[n]`. -/
theorem hole_full (hK : ∀ i, IsPreconnected (K i)ᶜ) (Y : R.Disk) : IsPreconnected (Y.val.2 ∩ Tn F K
    n)ᶜ := by
  refine compl_conn (hole_compact Y) fun O hO hne hb hd hf => ?_
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have hcl : closure O = O ∪ frontier O := closure_eq_self_union_frontier O
  have hcpt : IsCompact (F^[n] '' closure O) := hb.isCompact_closure.image hg
  have h1 : F^[n] '' closure O ⊆ F^[n] '' O ∪ K Y.val.1 := by
    rw [hcl, image_union]; exact union_subset_union_right _ (by
      rintro _ ⟨z, hz, rfl⟩; exact hole_im (hf hz))
  have h2 : F^[n] '' O ⊆ F^[n] '' closure O := image_mono subset_closure
  -- `F^[n] '' O` is open and closed in the complement of `K i`
  have h3 : (K Y.val.1)ᶜ ⊆ F^[n] '' O ∨ (K Y.val.1)ᶜ ⊆ (F^[n] '' closure O)ᶜ := by
    refine (hK Y.val.1).subset_or_subset (R.dbl.isOpenMap_iter n _ hO) hcpt.isClosed.isOpen_compl
        (disjoint_left.2 fun z hz hz' => hz' (h2 hz)) fun z hz => ?_
    by_cases h : z ∈ F^[n] '' closure O
    · exact .inl ((h1 h).resolve_right hz)
    · exact .inr h
  rcases h3 with h3 | h3
  · have h4 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (K Y.val.1)]; exact (R.cyc.compact _).isBounded.union
          (hcpt.isBounded.subset (h3.trans h2))
    exact NormedSpace.unbounded_univ ℂ ℂ h4
  · have h4 : ∀ z ∈ O, z ∈ Tn F K n := fun z hz => by
      by_contra h5
      exact h3 (fun h6 => h5 (mem_iUnion.2 ⟨_, h6⟩)) (h2 ⟨z, hz, rfl⟩)
    have h5 : (frontier O).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨hne, fun h => NormedSpace.unbounded_univ ℂ ℂ (h ▸ hb)⟩
    obtain ⟨b, h6⟩ := h5
    obtain ⟨y, h7, h8⟩ := mem_closure_iff.1 (frontier_subset_closure h6) _ (disk_open Y) (hf h6).1
    exact disjoint_left.1 hd h8 ⟨h7, h4 y h8⟩

omit [NeZero p] in
lemma hole_disj {Y Y' : R.Disk} (h : Y ≠ Y') (s t : Set ℂ) :
    Disjoint (Y.val.2 ∩ s) (Y'.val.2 ∩ t) :=
  disjoint_left.2 fun _ h1 h2 => h (disk_unique h1.1 h2.1)

omit [NeZero p] in
lemma hole_union {m : ℕ} (hm : m ≤ n) : ⋃ Y ∈ Ct R m, Y.val.2 ∩ Tn F K m = Tn F K m := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_right) fun z hz => ?_
  have h1 := hz; rw [← Hole_Ct R hm] at h1
  obtain ⟨Y, h2, h3⟩ := mem_iUnion₂.1 h1.2
  exact mem_iUnion₂.2 ⟨Y, h2, h3, hz⟩

/-- there are finitely many disks: each contains a point of the compact set `A` -/
lemma finite_disk (R : Frame F x₀ K n) : Finite R.Disk :=
  by
  have h1 : IsCompact (Tn F K n) :=
    (R.dbl.proper_iter n).isCompact_preimage (isCompact_iUnion R.cyc.compact)
  obtain ⟨t, ht⟩ :=
    h1.elim_finite_subcover (fun Y : R.Disk => Y.val.2) disk_open fun z hz =>
      by
      rw [← hole_union (R := R) le_rfl] at hz
      obtain ⟨Y, -, h2⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion.2 ⟨Y, h2.1⟩
  refine Set.finite_univ_iff.1 (t.finite_toSet.subset fun Y _ => ?_)
  obtain ⟨z, hz, h2⟩ := R.exists_comp Y
  obtain ⟨Y', h3, h4⟩ := mem_iUnion₂.1 (ht hz)
  exact disk_unique h2 h4 ▸ h3

omit [NeZero p] in
/-- `U_N` is connected -/
theorem conn_UN (R : Frame F x₀ K n) (hU : IsPreconnected U) (hKU : ∀ i, K i ⊆ U) (k : ℕ) :
    IsPreconnected (F^[k] ⁻¹' U) := by
  induction k with
  | zero => exact hU
  | succ k
    ih =>
    have : F^[k + 1] ⁻¹' U = F ⁻¹' (F^[k] ⁻¹' U) := by rw [iterate_succ]; rfl
    rw [this]; exact R.dbl.pre_conn ih (hKU _ (R.cyc.cv k))

lemma bdd_UN {F : ℂ → ℂ} {U : Set ℂ} {n : ℕ} (h1 : F ⁻¹' U ⊆ U) (hn : 1 ≤ n) :
    F^[n] ⁻¹' U ⊆ closure (F ⁻¹' U) :=
  by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro z hz
  rw [mem_preimage, iterate_succ_apply] at hz
  exact subset_closure (iter_sub h1 k hz : F z ∈ U)

end MLC.Surf
