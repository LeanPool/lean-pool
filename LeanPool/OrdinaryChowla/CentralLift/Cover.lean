/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Packing
public import Mathlib.Data.Finset.Powerset

/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N²/t².
-/

@[expose] public section
noncomputable section

/-! ## Greedy clusters and their enlargements -/

section

open Finset Chowla.Clusters
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι) {C : ℝ} {t : ℕ}

variable [Fintype α]

open scoped Classical in
/-- Clusters containing at least `t` points. -/
def candidates (C : ℝ) (t : ℕ) : Finset (Finset (Pt α)) :=
  F.pool.powerset.filter fun S => F.Cluster C S ∧ t ≤ S.card

lemma mem_candidates {S : Finset (Pt α)} :
    S ∈ F.candidates C t ↔ F.Cluster C S ∧ t ≤ S.card := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => F.pos.mem_pool.mpr (h.1.1 z hz)), h⟩

variable [DecidableEq α]

open scoped Classical in
/-- Union of candidate clusters meeting the given set in more than the occupancy bound. -/
def enlarge (C : ℝ) (t : ℕ) (R : Finset (Pt α)) : Finset (Pt α) :=
  ((F.candidates C t).filter fun S => Meets F.occupancy S R).biUnion id

lemma mem_enlarge {R : Finset (Pt α)} {z : Pt α} :
    z ∈ F.enlarge C t R ↔ ∃ S ∈ F.candidates C t, Meets F.occupancy S R ∧ z ∈ S := by
  classical
  simp only [enlarge, mem_biUnion, mem_filter, id, and_assoc]

lemma subset_enlarge {R : Finset (Pt α)} (ht : F.occupancy < t)
    (hR : R ∈ F.candidates C t) : R ⊆ F.enlarge C t R := by
  obtain ⟨hc, hm⟩ := F.mem_candidates.mp hR
  exact fun _ h => F.mem_enlarge.mpr ⟨R, hR, (by simpa [Meets] using ht.trans_le hm), h⟩

/-- Every large candidate meeting a seed strongly can be adjoined at once. -/
theorem enlarge_cluster {R : Finset (Pt α)} (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hR : R ∈ F.candidates C t) :
    F.Cluster (F.outer C) (F.enlarge C t R) := by
  obtain ⟨hr, hm⟩ := F.mem_candidates.mp hR
  have h₁ := F.small_mono (F.le_grow (F.grow_nonneg hC)) hs
  have h₀ := F.small_mono (F.le_grow hC) h₁
  constructor
  · intro z hz
    obtain ⟨S, hS, -, hz⟩ := F.mem_enlarge.mp hz
    exact (F.mem_candidates.mp hS).1.1 z hz
  · intro x hx y hy
    obtain ⟨S, hS, hSR, hx⟩ := F.mem_enlarge.mp hx
    obtain ⟨T, hT, hTR, hy⟩ := F.mem_enlarge.mp hy
    have hcS := (F.mem_candidates.mp hS).1
    have hcT := (F.mem_candidates.mp hT).1
    exact F.common h₁ (hcS.1 _ hx) (hcT.1 _ hy) (ht.trans_le hm)
      hr.1 (fun _ ha => F.between h₀ hcS hr hSR hx ha)
      (fun _ hb => F.between h₀ hcT hr hTR hy hb)

/-- A packing together with its domination property. -/
structure Seeds (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) : Prop where
  sub : G ⊆ F.candidates C t
  pair : Packed F.occupancy G
  dominates : ∀ S ∈ F.candidates C t, ∃ T ∈ G, Meets F.occupancy S T ∧ S.card ≤ T.card

lemma exists_seeds (ht : F.occupancy < t) : ∃ G, F.Seeds C t G := by
  have he : ∀ S ∈ F.candidates C t, Meets F.occupancy S S := by
    intro S hS
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    exact (by simpa [Meets] using ht.trans_le hm)
  obtain ⟨G, hG, hp, hd⟩ := greedy F.occupancy _ he
  exact ⟨G, hG, hp, hd⟩

end Chowla.CentralLift.System

end

/-! ## Keeping track of overlap counts

A local packing bound controls the total cost of weak intersections.
-/

section

open Finset Chowla.Clusters
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

/-- Packing factor for clusters at the twice-enlarged radius. -/
def packConst (C : ℝ) := 4 * F.occupancy * width (2 * F.outer C)

/-- Total occupancy charged to the clusters touching each member of the family. -/
def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * F.occupancy

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t ^ 2)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card * t ≤ 2 * (width (2 * F.outer C) * F.P.card) := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : Packed F.occupancy H :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  have ht' : 0 < t := (Nat.zero_le _).trans_lt ht
  obtain ⟨a, ha⟩ := card_pos.mp (ht'.trans_le hcard)
  let W := F.window (2 * F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS, hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.pos.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (F.D_loc (h₂.2 _ hv' _ hzT)) (F.D_loc (h₁.2 _ hzS _ ha'))).trans
    exact le_of_eq (by ring)
  have hbound : W.card ≤ width (2 * F.outer C) * F.P.card := F.pos.card_window _ _
  have hw : 4 * F.occupancy * W.card ≤ t ^ 2 := by
    apply (Nat.mul_le_mul_left _ hbound).trans
    rw [← Nat.mul_assoc]
    exact hwin
  apply (local_pack W ht' hw hd hsub
    (fun T hT => (F.mem_candidates.mp (hG.sub (hHG hT))).2)).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ hbound
  apply card_le_card
  intro v hv
  obtain ⟨T, hT, hv⟩ := mem_biUnion.mp hv
  exact hsub T hT hv

lemma cost_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t ^ 2)
    (hG : F.Seeds C t G) :
    2 * F.cost C t G * t ≤ G.card * (F.packConst C * F.P.card) := by
  unfold cost
  rw [mul_sum, sum_mul, ← sum_const_nat (s := G)
    (f := fun _ => F.packConst C * F.P.card) (fun _ _ => rfl)]
  refine sum_le_sum fun S hS => ?_
  calc
    _ = 2 * F.occupancy * ((F.touching C t G S).card * t) := by ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left _ (F.pack_local hC hs ht hwin hG hS)).trans
      exact le_of_eq (by unfold packConst; ring)

end Chowla.CentralLift.System

end

/-! ## Regular points and the total size of the seeds -/

section

open Finset Chowla.Clusters
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

open scoped Classical in
/-- Points shared with a touching set but without two common labels. -/
def overlap (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α)))
    (J : Finset (Pt α) → Finset (Pt α)) (S : Finset (Pt α)) :=
  ((F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)).biUnion
    (fun T => J S ∩ J T)

open scoped Classical in
lemma mem_overlap {S T : Finset (Pt α)} {z : Pt α}
    {J : Finset (Pt α) → Finset (Pt α)}
    (ht : T ∈ G) (hs : z ∈ F.enlarge C t S) (ht' : z ∈ F.enlarge C t T)
    (hw : ¬Meets F.occupancy (J S) (J T)) (hz : z ∈ J S) (hz' : z ∈ J T) :
    z ∈ F.overlap C t G J S :=
  mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr
    ⟨ht, ⟨z, mem_inter.mpr ⟨hs, ht'⟩⟩⟩, hw⟩, mem_inter.mpr ⟨hz, hz'⟩⟩

lemma overlap_le {J : Finset (Pt α) → Finset (Pt α)} :
    (∑ S ∈ G, (F.overlap C t G J S).card) ≤ F.cost C t G := by
  classical
  refine sum_le_sum fun S hS => ?_
  unfold overlap
  let H := (F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)
  refine le_trans (card_biUnion_le_card_mul H (fun T => J S ∩ J T) F.occupancy ?_)
    (Nat.mul_le_mul_right _ (card_filter_le _ _))
  intro T hT
  exact le_of_not_gt (mem_filter.mp hT).2

/-- Count every point of the seeds once, plus the weak intersections. -/
theorem seed_size (ht : F.occupancy < t) (hG : F.Seeds C t G) :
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
      (F.subset_enlarge ht (hG.sub hT) h₃) (not_lt.mpr (hG.pair hS hT hne)) h₁ h₃)
  have hu : G.biUnion J ⊆ F.pool := by
    intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    exact F.pos.mem_pool.mpr ((F.mem_candidates.mp (hG.sub hS)).1.1 z (mem_sdiff.mp hz).1)
  have ho : (∑ S ∈ G, (O S).card) ≤ F.cost C t G := F.overlap_le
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
    (ht : F.occupancy < t) (hG : F.Seeds C t G) :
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
    exact F.pos.mem_pool.mpr ((hE S hS).1 _ (mem_inter.mp hz).1)
  · exact card_biUnion_le.trans F.overlap_le
  · intro z hz S T hS hsm hzs hT htm hzt u hu v hv
    have hs' := F.mem_candidates.mpr ⟨hS, hsm⟩
    have ht' := F.mem_candidates.mpr ⟨hT, htm⟩
    obtain ⟨A, ha, hsa, -⟩ := hG.dominates S hs'
    obtain ⟨B, hb, htb, -⟩ := hG.dominates T ht'
    have hA : S ⊆ E A := fun _ hx => F.mem_enlarge.mpr ⟨S, hs', hsa, hx⟩
    have hB : T ⊆ E B := fun _ hx => F.mem_enlarge.mpr ⟨T, ht', htb, hx⟩
    have hstr : Meets F.occupancy (E A) (E B) := by
      by_contra hn
      exact hz (mem_biUnion.mpr ⟨A, ha,
        F.mem_overlap hb (hA hzs) (hB hzt) hn (hA hzs) (hB hzt)⟩)
    exact F.between hs (hE _ ha) (hE _ hb)
      hstr (hA hu) (hB hv)

end Chowla.CentralLift.System

end

open Finset Chowla.Clusters
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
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
      mem_filter.mpr ⟨F.pos.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size ht hG; omega

/-- Sum the local estimates and absorb the weak intersection cost. -/
theorem cost_bounds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t ^ 2)
    (hG : F.Seeds C t G) :
    F.cost C t G ≤ F.pool.card ∧
    F.cost C t G * t ^ 2 ≤ F.packConst C * Fintype.card α * F.P.card ^ 2 := by
  have hloc := F.cost_local hC hs ht hwin hG
  have h₁ : 2 * F.cost C t G ≤ G.card * t := by
    apply le_of_mul_le_mul_right _ ((Nat.zero_le _).trans_lt ht)
    rw [mul_assoc G.card, ← sq]
    exact hloc.trans (Nat.mul_le_mul_left _ hwin)
  have h₂ : G.card * t ≤ F.pool.card + F.cost C t G := by
    apply le_trans _ (F.seed_size ht hG)
    rw [← sum_const_nat (s := G) (f := fun _ => t) (fun _ _ => rfl)]
    exact sum_le_sum fun S hS => (F.mem_candidates.mp (hG.sub hS)).2
  have h₃ : G.card * t ≤ 2 * F.pool.card := by omega
  refine ⟨by omega, ?_⟩
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2 * F.cost C t G * t * t := by ring
    _ ≤ G.card * (F.packConst C * F.P.card) * t := Nat.mul_le_mul_right _ hloc
    _ = G.card * t * (F.packConst C * F.P.card) := by ring
    _ ≤ 2 * F.pool.card * (F.packConst C * F.P.card) := Nat.mul_le_mul_right _ h₃
    _ = _ := by rw [pool, F.pos.card_pool]; unfold P; ring

omit [DecidableEq α] in
/-- Covering and regularity with explicit constants. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t ^ 2) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      bad.card * t ^ 2 ≤ F.packConst C * Fintype.card α * F.P.card ^ 2 := by
  classical
  obtain ⟨G, hG⟩ := F.exists_seeds ht
  obtain ⟨K, hK, hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad, hpool, hbad, hreg⟩ := F.regular_except hC hs ht hG
  obtain ⟨hc, he⟩ := F.cost_bounds hC hs ht hwin hG
  refine ⟨K, bad, hK, hpool, hreg, ?_, (Nat.mul_le_mul_right _ hbad).trans he⟩
  rw [pool, F.pos.card_pool] at hc hsize
  rw [mul_assoc, P]
  omega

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

end Chowla.CentralLift.System
