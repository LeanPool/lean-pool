/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Advance
public import LeanPool.OrdinaryChowla.Lift.Starts

/-! # Initial clusters from two-step walks grouped by horizontal sum -/

@[expose] public section
noncomputable section

/-! ## Initial clusters from two-step walks grouped by horizontal sum -/

section

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}

/-- A pair of directed comparisons from the middle point gives a colour
of the path between its endpoints. -/
def Colored (ab : Pt α × Pt α) (z : Pt α) (c : Hor ι) : Prop :=
  ∃ f g D B, F.Comp F.base z ab.1 f D ∧ F.Comp F.base z ab.2 g B ∧ g - f = c

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma color_exists (he : F.Respects E) (hs : F.base ≤ F.limit)
    (z : Pt α) (ab : Pt α × Pt α) (hz : ab ∈ pairs F.pos E z) :
    ∃ c ∈ F.palette F.base ab.1 ab.2, F.Colored ab z c := by
  obtain ⟨ha, hb, -⟩ := mem_offDiag.mp hz
  obtain ⟨hpa, ha⟩ := (mem_adjacent F.pos).mp ha
  obtain ⟨hpb, hb⟩ := (mem_adjacent F.pos).mp hb
  obtain ⟨f, D, hf⟩ := he.2 ha
  obtain ⟨g, B, hg⟩ := he.2 hb
  have hbr := F.two hs hpa hpb (he.1 ha).1 (F.reverse hf) (F.reverse hg)
  have hid : -f - -g = g - f := by funext i; simp only [Pi.sub_apply, Pi.neg_apply];ring
  rw [hid] at hbr
  exact ⟨_, F.colors hs hbr, f, g, D, B, hf, hg, rfl⟩

open scoped Classical in
theorem color_cluster (he : F.Respects E) (hs : F.base ≤ F.limit)
    (Z : Finset (Pt α)) (ab : Pt α × Pt α) (c : Hor ι) :
    F.Cluster F.initial (Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c) := by
  let S := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
  have rel (z) (hz : z ∈ S) := mem_offDiag.mp (mem_filter.mp hz).2.1
  have hlabel (z) (hz : z ∈ S) : z.2 ∈ F.P :=
    (he.1 ((mem_adjacent F.pos).mp (rel _ hz).1).2).1
  refine ⟨hlabel, ?_⟩
  intro u hu v hv
  obtain ⟨ua, ub, hne⟩ := rel u hu
  have hdiff : ab.1.2 ≠ ab.2.2 := fun h => hne (adj_unique F.pos he.1 ua ub h)
  have ha := ((mem_adjacent F.pos).mp ua).1
  have hb := ((mem_adjacent F.pos).mp ub).1
  obtain ⟨f, g, A, B, hf, hg, hid⟩ := (mem_filter.mp hu).2.2
  obtain ⟨f', g', D, L, hf', hg', hid'⟩ := (mem_filter.mp hv).2.2
  have heq : f - f' = g - g' := by
    funext i
    have h := congrFun (hid.trans hid'.symm) i
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h]
  have h1 := F.two hs (hlabel _ hu) (hlabel _ hv) ha hf hf'
  have h2 := F.two hs (hlabel _ hu) (hlabel _ hv) hb hg hg'
  rw [heq] at h1
  exact F.descend hs ha hb hdiff h1 h2

omit [DecidableEq α] in
theorem rare_pairs (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ)
    (Z : Finset (Pt α))
    (hz : ∀ z ∈ Z, ¬ F.reached z.2 F.initial (σ * F.N) z.1) :
    ∑ z ∈ Z, ((pairs F.pos E z).card : ℝ) ≤ 2 * F.J₀ * σ * Y * F.N ^ 3 := by
  classical
  have hN : 0 ≤ F.N := Nat.cast_nonneg _
  have bound (ab : Pt α × Pt α) :
      ((Z.filter fun z => ab ∈ pairs F.pos E z).card : ℝ) ≤ F.J₀ * (σ * F.N) := by
    let R (c : Hor ι) := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
    let T := F.palette F.base ab.1 ab.2
    have hsub : (Z.filter fun z => ab ∈ pairs F.pos E z) ⊆ T.biUnion R := by
      intro z h
      obtain ⟨hz', hab⟩ := mem_filter.mp h
      obtain ⟨c, hc, hcol⟩ := F.color_exists he hs z ab hab
      exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hz', hab, hcol⟩⟩
    apply (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ T, σ * F.N := by
        refine sum_le_sum fun c hc => ?_
        by_contra! h
        obtain ⟨z, hz'⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hσ hN).trans_lt h))
        exact hz z (mem_filter.mp hz').1 ⟨_, F.color_cluster he hs Z ab c, hz', h.le⟩
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.initial_cap _ _)) (by positivity)
  rw [sum_card_incidence Z (pairPool F.pos) (pairs F.pos E)
    (fun z _ => pairs_subset F.pos he.1 z)]
  calc
    _ ≤ ∑ _ ∈ pairPool F.pos, F.J₀ * (σ * F.N) := sum_le_sum fun ab _ => bound ab
    _ = ((pairPool F.pos).card : ℝ) * (F.J₀ * (σ * F.N)) := by simp
    _ ≤ (2 * Y * F.N ^ 2) * (F.J₀ * (σ * F.N)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (Nat.cast_le.mpr (pairPool_bound F.pos)).trans
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right hY (sq_nonneg _)
    _ = _ := by ring

end Chowla.CentralLift.System

end

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}

variable [Fintype α] [DecidableEq α]

open scoped Classical in
/-- Points of the given set reached at the initial radius with label `r`. -/
def seeds (U : Finset α) (σ : ℝ) (r : ℕ) : Finset α :=
  U.filter fun u => F.reached r F.initial (σ * F.N) u

/-- Prime labels for which the seed set meets the cardinality target. -/
def available (U : Finset α) (σ Y : ℝ) : Finset ℕ :=
  F.P.filter fun r => 4 * σ * Y ≤ ((seeds F U σ r).card : ℝ)

open scoped Classical in
omit [Fintype α] [DecidableEq α] in
theorem seeds_sum (U : Finset α) (σ : ℝ) :
    (( (U ×ˢ F.P).filter fun z => F.reached z.2 F.initial (σ * F.N) z.1).card : ℝ) =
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

omit [DecidableEq α] in
theorem total_upper (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) (U : Finset α) :
    ∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ) ≤
      (2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N) * F.N ^ 2 +
        2 * F.J₀ * σ * Y * F.N ^ 3 := by
  classical
  let good := fun z : Pt α => F.reached z.2 F.initial (σ * F.N) z.1
  have hY0 : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  have hu : (U.card : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  rw [← sum_filter_add_sum_filter_not (U ×ˢ F.P) good]
  apply add_le_add _ (rare_pairs F he hs hY hσ _ (fun z hz => (mem_filter.mp hz).2))
  calc
    _ ≤ ∑ _ ∈ (U ×ˢ F.P).filter good, F.N ^ 2 := by
      apply sum_le_sum
      intro z _
      have h : (pairs F.pos E z).card ≤ F.P.card ^ 2 := by
        rw [pairs, offDiag_card, sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (adj_bound F.pos he.1 _)
          (adj_bound F.pos he.1 _))
      unfold P at h
      unfold N Frame.N
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, seeds_sum F]
      exact mul_le_mul_of_nonneg_right (seeds_upper F hY0 hu hσ) (sq_nonneg _)

/-- The labels from which one may start at at least 4σY vertices.
The loss t³/4 is measured against the current, already pruned, graph. -/
theorem many_starts (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hY0 : 0 < Y)
    (hN : 0 < F.N) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hU : t * Y ≤ U.card)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N ^ 2 ≤ (row E W u).card)
    (hsmall : 24 * (1 + F.J₀) * σ ≤ t ^ 3) (hlarge : 8 ≤ t ^ 3 * F.N) :
    (t ^ 3 / 4) * F.N ≤ ((available F U σ Y).card : ℝ) := by
  have hu : (U.card : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  have hlo := total_lower F.pos he.1 hN hU hu ht W hdeg
  have hhi := total_upper F he hs hY hσ U
  have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Y * F.N ^ 3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * F.N ^ 2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Y * F.N ^ 2 by positivity)
  have hh : 0 ≤ (F.J₀ : ℝ) * σ * Y * F.N ^ 3 := by positivity
  change t ^ 3 * Y * F.N ^ 3 ≤ (∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ)) + 2 * Y * F.N ^
    2 at hlo
  have hh' : 0 ≤ σ * Y * F.N ^ 3 := by positivity
  linarith only [hlo, hhi, h1, h2, hh, hh']

end Chowla.CentralLift.System
