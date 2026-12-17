/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.Clusters.Propagate

/-! # Counting possible starting labels by two-step walks -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
noncomputable section

/-- Reindex a finite incidence count by the second coordinate. -/
theorem sum_card_incidence {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (f : ι → Finset κ) (h : ∀ i ∈ I, f i ⊆ J) :
    ∑ i ∈ I, ((f i).card : ℝ) =
      ∑ j ∈ J, ((I.filter fun i => j ∈ f i).card : ℝ) := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if j ∈ f i then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, show (J.filter fun j => j ∈ f i) = f i by
        ext j; simp [and_iff_right_of_imp (show j ∈ f i → j ∈ J from fun hj => h i hi hj)]]
      simp
    _ = _ := by rw [sum_comm]; simp

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
  {E : Edges α} {Y σ t : ℝ} {U : Finset α}

/-- Points joined to `z` with the prescribed pair of labels. -/
def adjacent (E : Edges α) (z : Pt α) : Finset (Pt α) :=
  F.pool.filter (fun a => (z.2, a.2) ∈ E z.1 a.1)

omit [DecidableEq α] in
@[simp] theorem mem_adjacent {a z : Pt α} :
    a ∈ adjacent F E z ↔ a.2 ∈ F.P ∧ (z.2, a.2) ∈ E z.1 a.1 := by
  simp [adjacent]

omit [DecidableEq α] in
theorem adj_unique (he : F.Respects E) {a b z : Pt α}
    (ha : a ∈ adjacent F E z) (hb : b ∈ adjacent F E z) (h : a.2 = b.2) : a = b := by
  have ha' := ((mem_adjacent F).mp ha).2
  rw [h] at ha'
  exact Prod.ext ((F.labelling he).target ha' ((mem_adjacent F).mp hb).2) h

omit [DecidableEq α] in
theorem adj_bound (he : F.Respects E) (z : Pt α) : (adjacent F E z).card ≤ F.P.card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ ha => ((mem_adjacent F).mp ha).1
  exact fun _ ha _ hb h => adj_unique F he ha hb h

theorem row_le_adjacent (he : F.Respects E) (u : α) (S : Finset α) :
    (row E S u).card ≤ ∑ r ∈ F.P, (adjacent F E (u, r)).card := by
  have hp : Set.MapsTo (fun z : State α => z.2.1) (row E S u) F.P := by
    rintro ⟨y, p, q⟩ hy
    exact (he (mem_row.mp hy).2).1
  rw [card_eq_sum_card_fiberwise hp]
  refine sum_le_sum fun r _ => ?_
  apply card_le_card_of_injOn (fun z => (z.1, z.2.2))
  · rintro ⟨y, p, q⟩ hy
    obtain ⟨hy, hp⟩ := mem_filter.mp hy
    change p = r at hp
    subst p
    have h := (mem_row.mp hy).2
    exact (mem_adjacent F).mpr ⟨(he h).2.1, h⟩
  rintro ⟨y, p, q⟩ hy ⟨z, p', q'⟩ hz heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have he1 : p = r := (mem_filter.mp hy).2
  have he2 : p' = r := (mem_filter.mp hz).2
  rw [he1, he2]

/-- Ordered pairs of distinct neighbors of `z`. -/
def pairs (E : Edges α) (z : Pt α) : Finset (Pt α × Pt α) := (adjacent F E z).offDiag

omit [DecidableEq α] in
theorem pairs_sq (he : F.Respects E) (z : Pt α) :
    ((adjacent F E z).card : ℝ) ^ 2 ≤ ((pairs F E z).card : ℝ) + F.N := by
  have h : (adjacent F E z).card ^ 2 ≤ (pairs F E z).card + F.P.card := by
    rw [pairs, offDiag_card, sq]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm.le.trans
      (Nat.add_le_add_left (adj_bound F he z) _)
  unfold Frame.N
  exact_mod_cast h

theorem pairs_lower (he : F.Respects E) (hN : 0 < F.N)
    (ht : 0 ≤ t) (u : α) (S : Finset α)
    (hu : t * F.N ^ 2 ≤ (row E S u).card) :
    t ^ 2 * F.N ^ 3 ≤ (∑ r ∈ F.P, ((pairs F E (u, r)).card : ℝ)) + F.N ^ 2 := by
  let D := fun r => ((adjacent F E (u, r)).card : ℝ)
  have hle : t * F.N ^ 2 ≤ ∑ r ∈ F.P, D r := hu.trans
    (by dsimp [D]; exact_mod_cast row_le_adjacent F he u S)
  have hcs : (∑ r ∈ F.P, D r) ^ 2 ≤ F.N * (∑ r ∈ F.P, (D r) ^ 2) := by
    simpa [avg, mass, Frame.N] using avg_sq_le 1 F.P D
  apply le_of_mul_le_mul_left _ hN
  calc
    _ = (t * F.N ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hle 2
    _ ≤ _ := hcs
    _ ≤ F.N * (∑ r ∈ F.P, (((pairs F E (u, r)).card : ℝ) + F.N)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => pairs_sq F he _) hN.le
    _ = _ := by simp [sum_add_distrib, Frame.N, sq]

/-- Pairs consisting of a point and another point in its location window. -/
def pairPool : Finset (Pt α × Pt α) :=
  F.pool.biUnion (fun a => (F.window (1 / 5) (F.loc a)).image (Prod.mk a))

theorem pairPool_bound : (pairPool F).card ≤ Fintype.card α * F.P.card ^ 2 := by
  have hw : Clusters.width (1 / 5) ≤ 1 := by
    unfold Clusters.width
    have h : ⌊2 * ((1 : ℝ) / 5)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [h]
  apply (card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ F.pool, F.P.card := by
      refine sum_le_sum fun a _ => card_image_le.trans ((F.card_window _ _).trans ?_)
      simpa using Nat.mul_le_mul_right F.P.card hw
    _ = _ := by simp [sq, mul_assoc]

theorem pairs_subset (he : F.Respects E) (z : Pt α) : pairs F E z ⊆ pairPool F := by
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hab
  obtain ⟨hpa, ha⟩ := (mem_adjacent F).mp ha
  obtain ⟨hpb, hb⟩ := (mem_adjacent F).mp hb
  refine mem_biUnion.mpr ⟨a, (F.mem_pool).mpr hpa, mem_image_of_mem (Prod.mk a)
    ((F.mem_window).mpr ⟨hpb, ?_⟩)⟩
  apply (abs_sub_le _ (F.loc z) _).trans
  exact (add_le_add (F.symm (he hb).2.2).1 (he ha).2.2.1).trans (le_of_eq (by ring))

theorem common_cluster (he : F.Respects E) (hs : F.Small (1 / 10))
    (Z : Finset (Pt α)) (ab : Pt α × Pt α) :
    F.Cluster (F.grow (1 / 10)) (Z.filter fun z => ab ∈ pairs F E z) := by
  let S := Z.filter fun z => ab ∈ pairs F E z
  have rel (z) (hz : z ∈ S) := mem_offDiag.mp (mem_filter.mp hz).2
  refine ⟨fun z hz => (he ((mem_adjacent F).mp (rel z hz).1).2).1, ?_⟩
  intro u hu v hv
  obtain ⟨ua, ub, hne⟩ := rel u hu
  obtain ⟨va, vb, _⟩ := rel v hv
  have hdiff : ab.1.2 ≠ ab.2.2 := fun h => hne (adj_unique F he ua ub h)
  have ha := he ((mem_adjacent F).mp ua).2
  have hb := he ((mem_adjacent F).mp ub).2
  have hc := he ((mem_adjacent F).mp va).2
  have hd := he ((mem_adjacent F).mp vb).2
  exact F.common (u := u) (v := v) (a := ab.1) (b := ab.2) hs (by norm_num)
    ha.1 hc.1 ha.2.1 hb.2.1 hdiff ha.2.2 hc.2.2 hb.2.2 hd.2.2

omit [DecidableEq α] in
theorem rare_pairs (he : F.Respects E) (hs : F.Small (1 / 10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ)
    (Z : Finset (Pt α))
    (hz : ∀ z ∈ Z, ¬ F.reached z.2 (F.grow (1 / 10)) (σ * F.N) z.1) :
    ∑ z ∈ Z, ((pairs F E z).card : ℝ) ≤ 2 * σ * Y * F.N ^ 3 := by
  classical
  have hN : 0 ≤ F.N := Nat.cast_nonneg _
  rw [sum_card_incidence Z (pairPool F) (pairs F E) (fun z _ => pairs_subset F he z)]
  calc
    _ ≤ ∑ _ ∈ pairPool F, σ * F.N := by
      refine sum_le_sum fun ab _ => ?_
      by_contra! h
      obtain ⟨z, hz'⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hσ hN).trans_lt h))
      exact hz z (mem_filter.mp hz').1 ⟨_, common_cluster F he hs Z ab, hz', h.le⟩
    _ = ((pairPool F).card : ℝ) * (σ * F.N) := by simp
    _ ≤ (2 * Y * F.N ^ 2) * (σ * F.N) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hσ hN)
      exact (Nat.cast_le.mpr (pairPool_bound F)).trans
        (by push_cast; exact mul_le_mul_of_nonneg_right hY (sq_nonneg _))
    _ = _ := by ring

open scoped Classical in
/-- Starting points already reached at the base radius and tag `r`. -/
def seeds (U : Finset α) (σ : ℝ) (r : ℕ) : Finset α :=
  U.filter fun u => F.reached r (F.grow (1 / 10)) (σ * F.N) u

/-- Tags admitting the required number of seeds. -/
def available (U : Finset α) (σ Y : ℝ) : Finset ℕ :=
  F.P.filter fun r => 4 * σ * Y ≤ ((seeds F U σ r).card : ℝ)

open scoped Classical in
omit [Fintype α] [DecidableEq α] in
theorem seeds_sum (U : Finset α) (σ : ℝ) :
    (( (U ×ˢ F.P).filter fun z => F.reached z.2 (F.grow (1 / 10)) (σ * F.N) z.1).card : ℝ) =
      ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) := by
  simp only [seeds, card_filter, sum_product, Nat.cast_sum]
  rw [sum_comm]

omit [Fintype α] [DecidableEq α] in
theorem seeds_upper (hY : 0 ≤ Y) (hu : (U.card : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) :
    ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) ≤
      2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N := by
  classical
  let f := fun r => ((seeds F U σ r).card : ℝ)
  let s := available F U σ Y
  rw [← sum_filter_add_sum_filter_not F.P (fun r => r ∈ s) f]
  apply add_le_add
  · have hs : s ⊆ F.P := filter_subset _ _
    have h : (F.P.filter fun r => r ∈ s) = s := by
      ext r; simp [and_iff_right_of_imp (show r ∈ s → r ∈ F.P from fun hr => hs hr)]
    rw [h]
    exact (sum_le_sum (g := fun _ => 2 * Y) (fun r _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu)).trans
        (le_of_eq (by simp [s, mul_comm]))
  · calc
      _ ≤ ∑ _ ∈ F.P.filter (fun r => r ∉ s), 4 * σ * Y := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hp, hn⟩ := mem_filter.mp hr
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp, h⟩))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem total_lower (he : F.Respects E) (hN : 0 < F.N)
    (hU : t * Y ≤ U.card) (hu : (U.card : ℝ) ≤ 2 * Y) (ht : 0 ≤ t)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N ^ 2 ≤ (row E W u).card) :
    t ^ 3 * Y * F.N ^ 3 ≤
      (∑ z ∈ U ×ˢ F.P, ((pairs F E z).card : ℝ)) + 2 * Y * F.N ^ 2 := by
  rw [sum_product]
  calc
    _ = t * Y * (t ^ 2 * F.N ^ 3) := by ring
    _ ≤ (U.card : ℝ) * (t ^ 2 * F.N ^ 3) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = ∑ _ ∈ U, t ^ 2 * F.N ^ 3 := by simp
    _ ≤ ∑ u ∈ U, ((∑ r ∈ F.P, ((pairs F E (u, r)).card : ℝ)) + F.N ^ 2) :=
      sum_le_sum fun u h => pairs_lower F he hN ht u W (hdeg u h)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

omit [DecidableEq α] in
theorem total_upper (he : F.Respects E) (hs : F.Small (1 / 10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) (U : Finset α) :
    ∑ z ∈ U ×ˢ F.P, ((pairs F E z).card : ℝ) ≤
      (2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N) * F.N ^ 2 +
        2 * σ * Y * F.N ^ 3 := by
  classical
  let good := fun z : Pt α => F.reached z.2 (F.grow (1 / 10)) (σ * F.N) z.1
  have hY0 : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  have hu : (U.card : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  rw [← sum_filter_add_sum_filter_not (U ×ˢ F.P) good]
  apply add_le_add _ (rare_pairs F he hs hY hσ _ (fun z hz => (mem_filter.mp hz).2))
  calc
    _ ≤ ∑ _ ∈ (U ×ˢ F.P).filter good, F.N ^ 2 := by
      apply sum_le_sum
      intro z _
      have h : (pairs F E z).card ≤ F.P.card ^ 2 := by
        rw [pairs, offDiag_card, sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (adj_bound F he _) (adj_bound F he _))
      unfold Frame.N
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, seeds_sum F]
      exact mul_le_mul_of_nonneg_right (seeds_upper F hY0 hu hσ) (sq_nonneg _)

/-- The labels from which one may start at at least 4σY vertices.
The loss t³/4 is measured against the current, already pruned, graph. -/
theorem many_starts (he : F.Respects E) (hs : F.Small (1 / 10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hY0 : 0 < Y)
    (hN : 0 < F.N) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hU : t * Y ≤ U.card)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N ^ 2 ≤ (row E W u).card)
    (hsmall : 24 * σ ≤ t ^ 3) (hlarge : 8 ≤ t ^ 3 * F.N) :
    (t ^ 3 / 4) * F.N ≤ ((available F U σ Y).card : ℝ) := by
  have hu : (U.card : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  have hlo := total_lower F he hN hU hu ht W hdeg
  have hhi := total_upper F he hs hY hσ U
  have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Y * F.N ^ 3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * F.N ^ 2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Y * F.N ^ 2 by positivity)
  linarith only [hlo, hhi, h1, h2]

end
end Chowla.Lift
