/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.WalkBudget
public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Motion
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two end gaps, the single-run lower bound, and the bound inside that run. -/

public section

namespace FPPCurvature.RunAnalysis

open CurvatureVariance FPPLattice SimpleGraph

variable {c : ℕ} {T : RunSetup c} {η M : ℝ} (A : RunAnalysis T η M)
variable {u v : Vertex 1} (p : ChannelWalk u v)
variable (hp : IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut T.base.K) p)

include A hp

omit hp in
private theorem runs_same_curve
    (r : ChannelRun p.length (T.visitAt p) (T.insideAt p))
    {i : ℕ} (hri : r.first ≤ i) (hir : i ≤ r.last) {l : Fin c} (hv : T.visitAt p i l) :
    T.visitAt p i r.curve := by
  obtain ⟨j, hm⟩ := hv
  have hs := (T.runs_mark_sites p hm).1
  have hj := (T.runs_mark_bounds p hm).2
  have hl := (T.runs_visit_endpoints p A.fit (show T.visitAt p i l from ⟨j, hm⟩)).1
  have hr := r.stays i hri (hir.trans (Nat.le_succ _))
  have he : l = r.curve := by
    by_contra hn
    exact T.runs_tubes_disjoint A.separates A.δpos hn (T.runs_box_time (A.fit l) hj hs) hl hr
  exact he ▸ ⟨j, hm⟩

omit A hp in
private theorem runs_surround
    (r : ChannelRun p.length (T.visitAt p) (T.insideAt p))
    {k : ℕ} (hk : r.first < k) (hk' : k ≤ r.last) :
    ∃ i j, r.first ≤ i ∧ i < k ∧ k ≤ j ∧ j ≤ r.last ∧
      (∃ l, T.visitAt p i l) ∧ (∃ l, T.visitAt p j l) ∧
      ∀ m, i < m → m < j → ∀ l, ¬ T.visitAt p m l := by
  classical
  let V := fun i => ∃ l, T.visitAt p i l
  let i := Nat.findGreatest V (k - 1)
  have he₀ : ∃ j, k ≤ j ∧ V j := ⟨r.last, hk', r.curve, r.lastVisit⟩
  let j := Nat.find he₀
  have h₀ : r.first ≤ k - 1 := by omega
  have hr : V r.first := ⟨r.curve, r.firstVisit⟩
  have h₁ := Nat.le_findGreatest (P := V) h₀ hr
  have hi := Nat.findGreatest_le (P := V) (k - 1)
  have hj : k ≤ j := (Nat.find_spec he₀).1
  refine ⟨i, j, h₁, by omega, hj, Nat.find_min' he₀ ⟨hk', r.curve, r.lastVisit⟩,
    Nat.findGreatest_spec h₀ hr, (Nat.find_spec he₀).2, ?_⟩
  intro m him hmj l hl
  by_cases hmk : m < k
  · exact Nat.findGreatest_is_greatest (P := V) (n := k - 1) him (by omega) ⟨l, hl⟩
  · exact Nat.find_min he₀ hmj ⟨le_of_not_gt hmk, l, hl⟩

theorem runs_read_single (r : ChannelRun p.length (T.visitAt p) (T.insideAt p))
    (hfirst : ∀ i < r.first, ∀ l, ¬ T.visitAt p i l)
    (hlast : ∀ i, r.last < i → i < p.length → ∀ l, ¬ T.visitAt p i l)
    {H ε ξ : ℝ} (hH : 0 ≤ H) (hη : η ≤ 1) (hε : 5 * η ≤ ε)
    (hξ : (H + 2 * T.base.D + 7 * η) * η ≤ T.base.c₁ * ξ)
    (hsmall : η + ξ ≤ 1) (hε' : 2 * η + ξ ≤ ε)
    (hlarge : H + 2 * T.base.D + 4 * η < M)
    (hcost : T.base.scaledCost T.field p ≤ -T.S + H) :
    T.base.time u ≤ ε ∧ T.base.α - ε ≤ T.base.time v ∧
      (∀ z ∈ p.support, |T.base.height z - T.f r.curve (T.base.time z)| ≤ ε) ∧
      -T.S + T.b r.curve - ε ≤ T.base.scaledCost T.field p := by
  classical
  let a := T.visitIndex p r.first
  let b := T.visitIndex p r.last
  let C := T.prefixCost p
  let g := T.base.missedCharge
  let B := H + 2 * T.base.D + 5 * η
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hH, A.Dpos, A.ηpos]
  have hBη : 0 ≤ B + η := by linarith only [hB, A.ηpos]
  have hBξ : (B + 2 * η) * η ≤ T.base.c₁ * ξ := by
    convert hξ using 1
    ring
  have hma : T.markAt p r.first r.curve a := T.runs_visit_index p A.fit hp r.firstVisit
  have hmb : T.markAt p r.last r.curve b := T.runs_visit_index p A.fit hp r.lastVisit
  have ha := (T.runs_mark_bounds p hma).2
  have hb := (T.runs_mark_bounds p hmb).2
  have hab := T.runs_mark_order p A.fit hp r.ordered hma hmb
  have hfa := (T.runs_mark_sites p hma).1
  have hfb := (T.runs_mark_sites p hmb).2
  obtain ⟨hql, he₁⟩ := A.runs_end_prefix p hp hma hfirst
  obtain ⟨hqr, he₂⟩ := A.runs_end_suffix p hp hmb hlast
  have hpre := A.runs_gap_lower (Nat.zero_lt_succ a) ha hη _ hql
    (Or.inr (A.runs_box_bounded ha hfa))
  have hpost := A.runs_gap_lower hb le_rfl hη _ hqr (Or.inl (A.runs_box_bounded hb hfb))
  rw [Nat.sub_zero, he₁] at hpre
  rw [he₂] at hpost
  have hgc₁ := T.base.runs_end_charge A.scales (Nat.succ_pos a) ha hpre
  have hgc₂ := T.base.runs_end_charge A.scales (by omega) (by omega) hpost
  rw [Nat.cast_succ, add_sub_cancel_right] at hgc₁
  rw [Nat.cast_sub hb.le] at hgc₂
  change -η ≤ C r.first + g * a at hgc₁
  change -η ≤ C p.length - C (r.last + 1) + g * (T.base.K - (b : ℝ) - 1) at hgc₂
  have hrun := A.runs_charged_run_weak p hp r.ordered hma hmb r.stays
  rw [← T.runs_prefixCost_sub p (r.ordered.trans (Nat.le_succ r.last))] at hrun
  change -T.base.D - η ≤ C (r.last + 1) - C r.first + g * ((b : ℝ) + 1 - a) at hrun
  have hcost' : C p.length + g * T.base.K ≤ H := by
    change T.prefixCost p p.length + T.base.missedCharge * T.base.K ≤ H
    rw [T.runs_prefixCost_end, ← A.choiceCost]
    linarith only [hcost]
  have he₁' : C r.first + g * a ≤ H + T.base.D + 2 * η := by
    linarith only [hcost', hrun, hgc₂]
  have he₂' : C p.length - C (r.last + 1) + g * (T.base.K - (b : ℝ) - 1) ≤ H + T.base.D + 2 * η :=
    by
    linarith only [hcost', hrun, hgc₁]
  have hs₁ : T.base.shortSpan (a + 1) := by
    by_contra hn
    have hh := T.base.runs_long_charge A.scales (Nat.succ_pos a) ha hn hpre
      (show ((a + 1 : ℕ) : ℝ) - 2 ≤ a by push_cast; linarith)
    linarith only [hh, he₁', hlarge, A.Dpos, A.ηpos]
  have hs₂ : T.base.shortSpan (T.base.K - b) := by
    by_contra hn
    have hlength : ((T.base.K - b : ℕ) : ℝ) - 2 ≤ T.base.K - (b : ℝ) - 1 := by
      rw [Nat.cast_sub hb.le]
      linarith
    have hh := T.base.runs_long_charge A.scales (by omega) (by omega) hn hpost hlength
    linarith only [hh, he₂', hlarge, A.Dpos, A.ηpos]
  have hK : 0 < (T.base.K : ℝ) := Nat.cast_pos.mpr A.Kpos
  have hα : 0 ≤ T.base.α := by linarith only [A.αge]
  have htime₁ : ((a + 1 : ℕ) : ℝ) / T.base.K ≤ η := by
    have h := A.scales.short_time _ hs₁
    have hh := div_nonneg (Nat.cast_nonneg (a + 1)) hK.le
    nlinarith only [h, hh, A.Dpos]
  have htime₂ : ((T.base.K - b : ℕ) : ℝ) / T.base.K ≤ η := by
    have h := A.scales.short_time _ hs₂
    have hh := div_nonneg (Nat.cast_nonneg (T.base.K - b)) hK.le
    nlinarith only [h, hh, A.Dpos]
  have hstart := (A.runs_short_gap_time (Nat.zero_lt_succ a) ha (by simpa only [Nat.sub_zero] using
    hs₁)
    (Nat.zero_le a) le_rfl _ hql (Walk.end_mem_support _) hfa (Walk.start_mem_support _)).2.1
  have hfinish := (A.runs_short_gap_time hb le_rfl hs₂ le_rfl hb _ hqr (Walk.start_mem_support _)
    hfb (Walk.end_mem_support _)).1
  rw [p.getVert_zero] at hstart
  rw [p.getVert_length] at hfinish
  have hstart' := div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg (a + 1)) A.αle) hK.le
  have hfinish' : T.base.α - (b : ℝ) * T.base.α / T.base.K ≤ η := by
    rw [Nat.cast_sub hb.le] at htime₂
    have he : T.base.α - (b : ℝ) * T.base.α / T.base.K =
        (T.base.K - (b : ℝ)) * T.base.α / T.base.K := by
      field_simp
    rw [he]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.cast_le.mpr
      hb.le))
      A.αle) hK.le).trans htime₂
  refine ⟨by linarith only [hstart, hstart', htime₁, A.ηpos, hε],
    by linarith only [hfinish, hfinish', A.ηpos, hε], ?_, ?_⟩
  · have hcharge := T.base.runs_step_nonneg A.scales
    have hcost₁ : T.base.scaledCost T.base.ω (p.segment 0 r.first (Nat.zero_le _)) ≤ B := by
      rw [he₁]
      have hgn := mul_nonneg hcharge (Nat.cast_nonneg a)
      dsimp only [B, C, g] at hgn he₁' ⊢
      linarith only [he₁', hgn, A.Dpos, A.ηpos]
    have hcost₂ : T.base.scaledCost T.base.ω (p.segment (r.last + 1) p.length r.beforeEnd) ≤ B := by
      rw [he₂]
      have hnr : (b : ℝ) + 1 ≤ T.base.K := by exact_mod_cast hb
      have hgn := mul_nonneg hcharge (show 0 ≤ T.base.K - (b : ℝ) - 1 by linarith only [hnr])
      dsimp only [B, C, g] at hgn he₂' ⊢
      linarith only [he₂', hgn, A.Dpos, A.ηpos]
    intro z hz
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hkl : k ≤ r.first
    · have hmem := (p.runs_segment_support (Nat.zero_le r.first) (r.ordered.trans
      r.beforeEnd.le)).mpr
        ⟨k, Nat.zero_le _, hkl, rfl⟩
      exact (A.runs_gap_stays_close (Nat.zero_lt_succ a) ha (by simpa only [Nat.sub_zero] using hs₁)
        (Nat.zero_le a) le_rfl _ hql hcost₁ hBη hBξ hsmall (Or.inr hfa) _ hmem).trans hε'
    by_cases hkr : r.last + 1 ≤ k
    · have hmem := (p.runs_segment_support r.beforeEnd le_rfl).mpr ⟨k, hkr, hk, rfl⟩
      exact (A.runs_gap_stays_close hb le_rfl hs₂ le_rfl hb _ hqr hcost₂ hBη hBξ hsmall
        (Or.inl hfb) _ hmem).trans hε'
    · obtain ⟨i, j, hi, hik, hkj, hj, hvi, hvj, hclear⟩ :=
        runs_surround p r (k := k) (by omega) (by omega)
      obtain ⟨li, hli⟩ := hvi
      obtain ⟨lj, hlj⟩ := hvj
      have hvi' := A.runs_same_curve p r hi (by omega) hli
      have hvj' := A.runs_same_curve p r (by omega) hj hlj
      let x := T.visitIndex p i
      let y := T.visitIndex p j
      have hmx : T.markAt p i r.curve x := T.runs_visit_index p A.fit hp hvi'
      have hmy : T.markAt p j r.curve y := T.runs_visit_index p A.fit hp hvj'
      have hxy := T.runs_mark_order p A.fit hp (show i ≤ j by omega) hmx hmy
      have hy := (T.runs_mark_bounds p hmy).2
      have hij : i + 1 ≤ j := by omega
      have hqi := T.runs_between_marks_band p A.fit hp (show i ≤ j by omega) hmx hmy
        (Nat.le_succ i) hij (Nat.le_succ j)
      have hco := T.runs_segment_old p hij (fun m hm hm' => hclear m (by omega) hm')
      have hco' : T.base.scaledCost T.base.ω (p.segment (i + 1) j hij) = C j - C (i + 1) := by
        dsimp only [C]
        rw [T.runs_prefixCost_sub p hij, TubeSetup.scaledCost, TubeSetup.scaledCost, hco]
      have hrun₁ := A.runs_charged_run_weak p hp hi hma hmx
        (fun m hm hm' => r.stays m hm (by omega))
      have hrun₂ := A.runs_charged_run_weak p hp hj hmy hmb
        (fun m hm hm' => r.stays m (by omega) hm')
      rw [← T.runs_prefixCost_sub p (hi.trans (Nat.le_succ i))] at hrun₁
      rw [← T.runs_prefixCost_sub p (hj.trans (Nat.le_succ r.last))] at hrun₂
      change -T.base.D - η ≤ C (i + 1) - C r.first + g * ((x : ℝ) + 1 - a) at hrun₁
      change -T.base.D - η ≤ C (r.last + 1) - C j + g * ((b : ℝ) + 1 - y) at hrun₂
      have hgap : C j - C (i + 1) + g * ((y : ℝ) - (x : ℝ) - 1) ≤ H + 2 * T.base.D + 4 * η := by
        linarith only [hcost', hgc₁, hgc₂, hrun₁, hrun₂]
      have hxsite := (T.runs_mark_sites p hmx).2
      have hx := (T.runs_mark_bounds p hmx).2
      have hh := A.runs_gap_lower (Nat.lt_succ_of_le hxy) hy hη _ hqi
        (Or.inl (A.runs_box_bounded hx hxsite))
      have hleng : (((y + 1 - x : ℕ) : ℝ) - 2) = (y : ℝ) - (x : ℝ) - 1 := by
        rw [Nat.cast_sub (hxy.trans (Nat.le_succ _)), Nat.cast_succ]
        ring
      have hshort : T.base.shortSpan (y + 1 - x) := by
        by_contra hn
        have hc := T.base.runs_long_charge A.scales (by omega) (by omega) hn hh hleng.le
        rw [hco'] at hc
        linarith only [hc, hgap, hlarge]
      have hcostgap : T.base.scaledCost T.base.ω (p.segment (i + 1) j hij) ≤ B := by
        rw [hco']
        have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
        have hgl := mul_le_mul_of_nonneg_left (show (-1 : ℝ) ≤ (y : ℝ) - (x : ℝ) - 1 by
          linarith only [hxy']) hcharge
        rw [mul_neg_one] at hgl
        dsimp only [g, B] at hgap ⊢
        linarith only [hgap, hgl, A.scales.step_small]
      have hmem := (p.runs_segment_support hij (hj.trans r.beforeEnd.le)).mpr ⟨k, hik, hkj, rfl⟩
      exact (A.runs_gap_stays_close (Nat.lt_succ_of_le hxy) hy hshort le_rfl (Nat.succ_le_succ hxy)
        _ hqi hcostgap hBη hBξ hsmall (Or.inl hxsite) _ hmem).trans hε'
  · have hstrong := A.runs_charged_run p hp r.ordered hma hmb r.stays
    rw [← T.runs_prefixCost_sub p (r.ordered.trans (Nat.le_succ r.last))] at hstrong
    change T.b r.curve * (((b : ℝ) + 1 - a) / T.base.K) - η ≤
      C (r.last + 1) - C r.first + g * ((b : ℝ) + 1 - a) at hstrong
    have hfrac : 0 ≤ (T.base.K - (b : ℝ) - 1 + a) / T.base.K := by
      have hh : ((b + 1 : ℕ) : ℝ) ≤ T.base.K := by exact_mod_cast hb
      push_cast at hh
      exact div_nonneg (by linarith only [hh, Nat.cast_nonneg (α := ℝ) a]) hK.le
    have hl := A.scales.short_time _ hs₁
    have hr := A.scales.short_time _ hs₂
    rw [Nat.cast_add, Nat.cast_one] at hl
    rw [Nat.cast_sub hb.le] at hr
    have hfrac' : T.base.D * ((T.base.K - (b : ℝ) - 1 + a) / T.base.K) ≤ 2 * η := by
      have hnon := div_nonneg (show 0 ≤ T.base.D by linarith only [A.Dpos]) hK.le
      have he : T.base.D * ((T.base.K - (b : ℝ) - 1 + a) / T.base.K) =
          T.base.D * (((a : ℝ) + 1) / T.base.K) + T.base.D * ((T.base.K - (b : ℝ)) / T.base.K) -
            2 * (T.base.D / T.base.K) := by ring
      rw [he]
      linarith only [hl, hr, hnon]
    have hmul := (mul_le_mul_of_nonneg_right (abs_le.mp (A.offsets r.curve)).2 hfrac).trans hfrac'
    have hsplit : 1 - (((b : ℝ) + 1 - a) / T.base.K) = (T.base.K - (b : ℝ) - 1 + a) / T.base.K := by
      field_simp
      ring
    rw [← hsplit] at hmul
    have hsum : T.b r.curve - 5 * η ≤ C p.length + g * T.base.K := by
      nlinarith only [hmul, hgc₁, hgc₂, hstrong]
    change _ ≤ T.prefixCost p p.length + T.base.missedCharge * T.base.K at hsum
    rw [T.runs_prefixCost_end, ← A.choiceCost] at hsum
    linarith only [hsum, hε]

end FPPCurvature.RunAnalysis
