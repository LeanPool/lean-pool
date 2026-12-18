/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Enlarge

/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N⁴/t⁴.
-/

@[expose] public section
noncomputable section

/-! ## Keeping track of overlap counts

The packing estimate is applied once to all ordered pairs and once
to the points in a single window. Multiplying the two estimates gives
the fourth power of the size threshold.
-/

section

open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

omit [DecidableEq α] in
lemma cross_card (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    ∀ S ∈ G, t ^ 2 ≤ 2 * (cross S).card := by
  classical
  intro S hS
  obtain ⟨hc, hm⟩ := F.mem_candidates.mp (hG.sub hS)
  exact (Nat.pow_le_pow_left hm _).trans ((F.thin_cluster hc).cross_lower (ht.trans hm))

omit [DecidableEq α] in
lemma pack_total (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    G.card * t ^ 2 ≤ 2 * (width C * F.P.card * F.pool.card) := by
  classical
  apply (packing_bound G t hG.pair (F.cross_card ht hG)).trans
  apply Nat.mul_le_mul_left
  have hxy (z : Pt α × Pt α) (hz : z ∈ G.biUnion cross) :
      z.1 ∈ F.pool ∧ z.2 ∈ F.window C (F.loc z.1) := by
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hz).1
    have hc := (F.mem_candidates.mp (hG.sub hS)).1
    exact ⟨F.mem_pool.mpr (hc.1 _ hu), F.mem_window.mpr ⟨hc.1 _ hv, (hc.2 _ hv _ hu).1⟩⟩
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun z hz => (hxy z hz).1)
  intro u hu
  apply le_trans _ (F.card_window C (F.loc u))
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact he ▸ (hxy z hz).2
  · intro z hz w hw he
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card * t ^ 2 ≤ 2 * (width (2 * F.outer C) * F.P.card) ^ 2 := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : (H : Set (Finset (Pt α))).PairwiseDisjoint cross :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  apply (packing_bound H t hd (fun T hT => F.cross_card ht hG T (hHG hT))).trans
  apply Nat.mul_le_mul_left
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  obtain ⟨a, ha⟩ := card_pos.mp ((width_pos C).trans_le (by omega : width C ≤ S.card))
  let W := F.window (2 * F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS, hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (h₂.2 _ hv' _ hzT).1 (h₁.2 _ hzS _ ha').1).trans
    exact le_of_eq (by ring)
  calc
    _ ≤ (W ×ˢ W).card := by
      apply card_le_card
      intro z hz
      obtain ⟨T, hT, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨hsub _ hT hu, hsub _ hT hv⟩
    _ ≤ _ := by
      rw [card_product, ← sq]
      exact Nat.pow_le_pow_left (F.card_window _ _) 2

/-- Total cost of all weak intersections of touching enlargements. -/
def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * width (F.outer C)

/-- Packing bound in terms of the window widths before and after enlargement. -/
def packConst (C : ℝ) : ℕ :=
  4 * width C * (width (2 * F.outer C)) ^ 2 * width (F.outer C)

theorem cost_le (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
    (hG : F.Seeds C t G) :
    F.cost C t G * t ^ 4 ≤ F.packConst C * Fintype.card α * F.P.card ^ 4 := by
  let M := 2 * (width (2 * F.outer C) * F.P.card) ^ 2 * width (F.outer C)
  have hlocal : F.cost C t G * t ^ 2 ≤ G.card * M := by
    unfold cost
    rw [sum_mul, ← sum_const_nat (s := G) (f := fun _ => M) (fun _ _ => rfl)]
    refine sum_le_sum fun S hS => ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (F.pack_local hC hs ht hG hS)
  calc
    _ = F.cost C t G * t ^ 2 * t ^ 2 := by ring
    _ ≤ G.card * M * t ^ 2 := Nat.mul_le_mul_right _ hlocal
    _ = G.card * t ^ 2 * M := by ring
    _ ≤ 2 * (width C * F.P.card * F.pool.card) * M :=
      Nat.mul_le_mul_right _ (F.pack_total ht hG)
    _ = _ := by rw [card_pool]; unfold M packConst; ring

end Chowla.Clusters.Frame

end

/-! ## Regular points and the total size of the seeds -/

section

open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

open scoped Classical in
/-- Points shared with a touching set but without two common labels. -/
def overlap (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α)))
    (J : Finset (Pt α) → Finset (Pt α)) (S : Finset (Pt α)) :=
  ((F.touching C t G S).filter fun T => ¬Strong (J S) (J T)).biUnion
    (fun T => J S ∩ J T)

open scoped Classical in
lemma mem_overlap {S T : Finset (Pt α)} {z : Pt α}
    {J : Finset (Pt α) → Finset (Pt α)}
    (ht : T ∈ G) (hs : z ∈ F.enlarge C t S) (ht' : z ∈ F.enlarge C t T)
    (hw : ¬Strong (J S) (J T)) (hz : z ∈ J S) (hz' : z ∈ J T) :
    z ∈ F.overlap C t G J S :=
  mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr
    ⟨ht, ⟨z, mem_inter.mpr ⟨hs, ht'⟩⟩⟩, hw⟩, mem_inter.mpr ⟨hz, hz'⟩⟩

lemma overlap_le {J : Finset (Pt α) → Finset (Pt α)}
    (hthin : ∀ S ∈ G, Thin (J S) (width (F.outer C))) :
    (∑ S ∈ G, (F.overlap C t G J S).card) ≤ F.cost C t G := by
  classical
  refine sum_le_sum fun S hS => ?_
  unfold overlap
  apply (card_biUnion_le_card_mul _ _ (width (F.outer C))
    (fun T hT => (hthin S hS).card_le_of_weak (mem_filter.mp hT).2)).trans
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- Count every point of the seeds once, plus the weak intersections. -/
theorem seed_size (hC : 0 ≤ C) (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    (∑ S ∈ G, S.card) ≤ F.pool.card + F.cost C t G := by
  let O := F.overlap C t G id
  let J (S : Finset (Pt α)) := S \ O S
  have hj : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
    intro S hS T hT hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hz
    have h₃ := (mem_sdiff.mp hz').1
    exact h₂ (F.mem_overlap (J := id) hT (F.subset_enlarge ht (hG.sub hS) h₁)
      (F.subset_enlarge ht (hG.sub hT) h₃) (fun h => h (hG.pair hS hT hne)) h₁ h₃)
  have hu : G.biUnion J ⊆ F.pool := by
    intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    exact F.mem_pool.mpr ((F.mem_candidates.mp (hG.sub hS)).1.1 z (mem_sdiff.mp hz).1)
  have ho : (∑ S ∈ G, (O S).card) ≤ F.cost C t G := by
    apply F.overlap_le
    intro S hS p
    exact ((F.thin_cluster (F.mem_candidates.mp (hG.sub hS)).1) p).trans
      (width_mono (F.le_outer hC))
  calc
    _ ≤ ∑ S ∈ G, ((J S).card + (O S).card) := by
      refine sum_le_sum fun S _ => ?_
      have hsub : S ⊆ J S ∪ O S := by
        intro z hz
        by_cases h : z ∈ O S
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← card_biUnion hj]
      exact add_le_add (card_le_card hu) ho

/-- All large candidates through z are mutually compatible. -/
def Regular (C : ℝ) (t : ℕ) (z : Pt α) : Prop :=
  ∀ S T : Finset (Pt α), F.Cluster C S → t ≤ S.card → z ∈ S →
    F.Cluster C T → t ≤ T.card → z ∈ T →
    ∀ u ∈ S, ∀ v ∈ T, F.D (F.grow (F.outer C)) u v

theorem regular_except (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    ∃ bad ⊆ F.pool, bad.card ≤ F.cost C t G ∧ ∀ z ∉ bad, F.Regular C t z := by
  classical
  let E := F.enlarge C t
  let O := F.overlap C t G E
  have hE (S) (hS : S ∈ G) : F.Cluster (F.outer C) (E S) :=
    F.enlarge_cluster hC hs ht (hG.sub hS)
  refine ⟨G.biUnion O, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨T, _, hz⟩ := mem_biUnion.mp hz
    exact F.mem_pool.mpr ((hE S hS).1 _ (mem_inter.mp hz).1)
  · exact card_biUnion_le.trans (F.overlap_le (fun S hS => F.thin_cluster (hE S hS)))
  · intro z hz S T hS hsm hzs hT htm hzt u hu v hv
    have hs' := F.mem_candidates.mpr ⟨hS, hsm⟩
    have ht' := F.mem_candidates.mpr ⟨hT, htm⟩
    obtain ⟨A, ha, hsa, -⟩ := hG.dominates S hs'
    obtain ⟨B, hb, htb, -⟩ := hG.dominates T ht'
    have hA : S ⊆ E A := fun _ hx => F.mem_enlarge.mpr ⟨S, hs', hsa, hx⟩
    have hB : T ⊆ E B := fun _ hx => F.mem_enlarge.mpr ⟨T, ht', htb, hx⟩
    have hstr : Strong (E A) (E B) := by
      by_contra hn
      exact hz (mem_biUnion.mpr ⟨A, ha,
        F.mem_overlap hb (hA hzs) (hB hzt) hn (hA hzs) (hB hzt)⟩)
    exact F.between hs (hC.trans (F.le_outer hC)) (hE _ ha) (hE _ hb)
      hstr (hA hu) (hB hv)

end Chowla.Clusters.Frame

end

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
    (hG : F.Seeds C t G) :
    ∃ K, F.Covers C t K ∧
      (∑ T ∈ K, T.card) ≤ 2 * F.pool.card + F.cost C t G := by
  let E := F.enlarge C t
  have chooseSeed (z : Pt α) : ∃ T : Finset (Pt α),
      ∀ S ∈ G, z ∈ E S → T ∈ G ∧ z ∈ E T ∧ S.card ≤ T.card := by
    let L := G.filter fun S => z ∈ E S
    by_cases h : L.Nonempty
    · obtain ⟨T, hT, hmax⟩ := L.exists_max_image card h
      exact ⟨T, fun S hS hz => ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2,
        hmax S (mem_filter.mpr ⟨hS, hz⟩)⟩⟩
    · exact ⟨∅, fun S hS hz => (h ⟨S, mem_filter.mpr ⟨hS, hz⟩⟩).elim⟩
  let A (z : Pt α) := Classical.choose (chooseSeed z)
  let J (S : Finset (Pt α)) := F.pool.filter fun z => A z = S ∧ z ∈ E S
  let L (S : Finset (Pt α)) := S ∪ J S
  have hj : (∑ S ∈ G, (J S).card) ≤ F.pool.card := by
    have hd : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
      intro S _ T _ hne
      exact disjoint_left.mpr fun _ hz hz' =>
        hne ((mem_filter.mp hz).2.1.symm.trans (mem_filter.mp hz').2.1)
    rw [← card_biUnion hd]
    apply card_le_card
    intro z hz
    obtain ⟨_, _, hz'⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hz').1
  refine ⟨G.image L, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    apply F.cluster_mono (F.enlarge_cluster hC hs ht (hG.sub hS))
    exact union_subset (F.subset_enlarge ht (hG.sub hS)) (fun _ hz => (mem_filter.mp hz).2.2)
  · intro S hS hm z hz
    have hc := F.mem_candidates.mpr ⟨hS, hm⟩
    obtain ⟨T, hT, hst, hsize⟩ := hG.dominates S hc
    have hzT := F.mem_enlarge.mpr ⟨S, hc, hst, hz⟩
    obtain ⟨ha, hza, hle⟩ := Classical.choose_spec (chooseSeed z) T hT hzT
    have hj' : z ∈ J (A z) :=
      mem_filter.mpr ⟨F.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size hC ht hG; omega

omit [DecidableEq α] in
/-- Finite covering and regularity with the fourth power of t cleared. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) * t ^ 4 ≤ 2 * F.pool.card * t ^ 4 +
        F.packConst C * Fintype.card α * F.P.card ^ 4 ∧
      bad.card * t ^ 4 ≤ F.packConst C * Fintype.card α * F.P.card ^ 4 := by
  classical
  obtain ⟨G, hG⟩ := F.exists_seeds ht
  obtain ⟨K, hK, hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad, hpool, hbad, hreg⟩ := F.regular_except hC hs ht hG
  have he := F.cost_le hC hs ht hG
  refine ⟨K, bad, hK, hpool, hreg, ?_, (Nat.mul_le_mul_right _ hbad).trans he⟩
  apply (Nat.mul_le_mul_right _ hsize).trans
  rw [add_mul]
  exact Nat.add_le_add_left he _

omit [DecidableEq α] in
/-- A real relative threshold gives total size at most 3|A|N and at most
packConst(C)|A|/η⁴ exceptional points when packConst(C) ≤ η⁴N. -/
theorem covering_relative (hC : 0 ≤ C) (hs : F.Small (F.outer C)) {η : ℝ}
    (hη : 0 < η) (hN : 0 < F.P.card) (hm : (F.packConst C : ℝ) ≤ η ^ 4 * F.P.card)
    (ht : 2 * width C ≤ t) (hcut : η * F.P.card ≤ (t : ℝ)) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ F.packConst C * (Fintype.card α : ℝ) / η ^ 4 := by
  classical
  obtain ⟨G, hG⟩ := F.exists_seeds ht
  obtain ⟨K, hK, hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad, hpool, hbad, hreg⟩ := F.regular_except hC hs ht hG
  have hc := F.cost_le hC hs ht hG
  have hpow : η ^ 4 * (F.P.card : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcut _
  have hcost : (F.cost C t G : ℝ) * η ^ 4 ≤ F.packConst C * (Fintype.card α : ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (F.P.card : ℝ) ^ 4)
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
    exact_mod_cast hc
  have hpool' : F.cost C t G ≤ F.pool.card := by
    have hx : (F.cost C t G : ℝ) ≤ (F.pool.card : ℝ) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < η ^ 4)
      rw [card_pool, Nat.cast_mul]
      apply hcost.trans
      apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)
    exact_mod_cast hx
  refine ⟨K, bad, hK, hpool, hreg, ?_, ?_⟩
  · rw [card_pool] at hpool' hsize
    rw [mul_assoc]
    omega
  · apply (Nat.cast_le.mpr hbad).trans
    exact (le_div_iff₀ (by positivity : 0 < η ^ 4)).mpr hcost

/-- Union of the candidates through a marked point. -/
def through (C : ℝ) (t : ℕ) (z : Pt α) :=
  ((F.candidates C t).filter fun S => z ∈ S).biUnion id

lemma subset_through {S : Finset (Pt α)} {z : Pt α}
    (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    S ⊆ F.through C t z :=
  fun _ h => mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨F.mem_candidates.mpr ⟨hc, hm⟩, hz⟩, h⟩

theorem through_cluster {z : Pt α} (hr : F.Regular C t z) :
    F.Cluster (F.grow (F.outer C)) (F.through C t z) := by
  constructor
  · intro u hu
    obtain ⟨S, hS, hu⟩ := mem_biUnion.mp hu
    exact (F.mem_candidates.mp (mem_filter.mp hS).1).1.1 _ hu
  · intro u hu v hv
    obtain ⟨S, hS, hu⟩ := mem_biUnion.mp hu
    obtain ⟨T, hT, hv⟩ := mem_biUnion.mp hv
    obtain ⟨hS, hzs⟩ := mem_filter.mp hS
    obtain ⟨hT, hzt⟩ := mem_filter.mp hT
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    obtain ⟨hc', hm'⟩ := F.mem_candidates.mp hT
    exact hr S T hc hm hzs hc' hm' hzt u hu v hv

omit [DecidableEq α] [Fintype α] in
/-- At a regular point the root is good simultaneously for every incident
large cluster, regardless of the path by which it was reached. -/
theorem regular_root [Finite α] {z : Pt α} (hr : F.Regular C t z)
    (hs : F.Small (F.grow (F.outer C))) (ht : 2 * width C ≤ t)
    {S : Finset (Pt α)} (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    ∃ β : ℝ, Near ((z.2 : ℝ) ^ F.d * β - F.φ z.1) 0 ∧
      ∀ T : Finset (Pt α), F.Cluster C T → t ≤ T.card → z ∈ T →
        ∀ v ∈ T, Near ((v.2 : ℝ) ^ F.d * β - F.φ v.1)
          (F.grow (F.outer C) / (F.H * F.Q ^ F.d)) := by
  classical
  let _ := Fintype.ofFinite α
  have h := F.subset_through hc hm hz
  obtain ⟨a, ha, -, b, hb, -, hne⟩ := strong_iff.mp (F.strong_self hc ht hm)
  have he := strong_iff.mpr ⟨a, h ha, h ha, b, h hb, h hb, hne⟩
  obtain ⟨β, hβ, hgood⟩ := F.root hs (F.through_cluster hr) (h hz) he
  exact ⟨β, hβ, fun T hT ht' hz' v hv => hgood v (F.subset_through hT ht' hz' hv)⟩

end Chowla.Clusters.Frame
