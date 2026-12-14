/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Analysis
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith

/-! Charges for the end portions and for the breaks between runs. -/

public section

namespace FPPCurvature.RunAnalysis

open CurvatureVariance FPPLattice SimpleGraph

variable {c : ℕ} {T : RunSetup c} {η M : ℝ} (A : RunAnalysis T η M)

theorem runs_box_within {l : Fin c} {j a b : ℕ} (haj : a ≤ j) (hjb : j + 1 ≤ b)
    {z : Vertex 1} (hz : z ∈ (T.tube l).sites j) :
    T.base.cut a * T.base.L ≤ z.1 ∧ z.1 ≤ T.base.cut b * T.base.L := by
  obtain ⟨hl, hh⟩ := TubeSetup.tubes_box_cols hz
  have hn : (0 : ℤ) ≤ T.base.L := Int.natCast_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (T.base.tubes_cut_mono haj) hn).trans hl,
    hh.trans (mul_le_mul_of_nonneg_right (T.base.tubes_cut_mono hjb) hn)⟩

include A

theorem runs_tube_scales (l : Fin c) : (T.tube l).RunScales η M :=
  ⟨A.scales.Q_pos, A.scales.short_pos, A.scales.gap_pos, A.scales.gap_sqrt, A.scales.PK_ge,
    A.scales.PK_le, A.scales.loss, A.scales.step_small, A.scales.short_error, A.scales.short_time,
    A.scales.long_pay, A.scales.no_marks⟩

theorem runs_gap_lower {a b : ℕ} (hab : a < b) (hb : b ≤ T.base.K) (hη : η ≤ 1)
    {u v : Vertex 1} (q : ChannelWalk u v)
    (hq : IsLayeredWalk T.base.L (T.base.cut a) (T.base.cut b) q)
    (hbounded : |T.base.height u| ≤ T.base.D + η ∨ |T.base.height v| ≤ T.base.D + η) :
    -T.base.PK * T.base.gapScale (b - a) ≤ T.base.scaledCost T.base.ω q := by
  obtain h | h := hbounded
  · exact T.base.runs_gap_nonneg_part A.runs_oldTests A.scales A.cpos hab hb q hq (Or.inl (by
    linarith only [h, hη]))
  · exact T.base.runs_gap_nonneg_part A.runs_oldTests A.scales A.cpos hab hb q hq (Or.inr (by
    linarith only [h, hη]))

/-- An internal gap pays a large charge if its endpoints lie in different tubes, or if it leaves
their common tube. -/
theorem runs_switch_charge {a b : ℕ} (hab : a < b) (hb : b ≤ T.base.K)
    (hη : η ≤ 1) (hηδ : 3 * η ≤ T.base.δ₀ / 20) (hM : 0 ≤ M)
    (hδM : (M + 3 * η) * η ≤ T.base.c₁ * (T.base.δ₀ / 20))
    {u v : Vertex 1} (q : ChannelWalk u v)
    (hq : IsLayeredWalk T.base.L (T.base.cut a) (T.base.cut b) q)
    {l l' : Fin c} (hu : u ∈ (T.tube l).sites a) (hv : v ∈ (T.tube l').sites (b - 1))
    (hoff : l = l' → ∃ z ∈ q.support, ¬ (T.tube l).inTube z) :
    M ≤ T.base.scaledCost T.base.ω q + T.base.missedCharge * (((b - a : ℕ) : ℝ) - 2) := by
  have han : a < T.base.K := hab.trans_le hb
  have hbn : b - 1 < T.base.K := by omega
  have hbounded₁ := A.runs_box_bounded han hu
  have hbounded₂ := A.runs_box_bounded hbn hv
  have hlow := A.runs_gap_lower hab hb hη q hq (Or.inl hbounded₁)
  have hn : 1 ≤ b - a := by omega
  have hkn : b - a ≤ T.base.K := by omega
  by_cases hs : T.base.shortSpan (b - a)
  · have hcols := T.base.runs_support_cols_of_anchor (one_le_two.trans A.Lpos) q hq
      ⟨u, q.start_mem_support, runs_box_within (T := T) le_rfl (by omega) hu⟩
    have hu' : |T.base.height u| ≤ T.base.D + 1 := by linarith only [hbounded₁, hη]
    have hv' : |T.base.height v| ≤ T.base.D + 1 := by linarith only [hbounded₂, hη]
    have hbonus : -1 ≤ ((b - a : ℕ) : ℝ) - 2 := by
      have hh : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hn
      linarith only [hh]
    have hbig {d : ℝ} (hd : T.base.δ₀ / 20 ≤ d)
        (hcost : T.base.c₁ * d / T.base.gapScale (b - a) -
          2 * T.base.PK * T.base.gapScale (b - a) ≤ T.base.scaledCost T.base.ω q) :=
      T.base.runs_short_displacement_charge A.scales hn hkn hs A.ηpos hbonus hcost
        (hδM.trans (mul_le_mul_of_nonneg_left hd A.cpos.le)) hM
    by_cases hll : l = l'
    · obtain ⟨z, hz, hzt⟩ := hoff hll
      have hfar : T.base.δ₀ / 10 < |T.base.height z - T.f l (T.base.time z)| := lt_of_not_ge hzt
      obtain ⟨huₜ, hzₜ, hdiff⟩ := TubeSetup.runs_time_span (A.fit l) A.αle hab.le hb
        (hcols _ q.start_mem_support) (hcols _ hz)
      have hvar := TubeSetup.runs_short_variation (A.fit l) (A.runs_tube_scales l) hs huₜ hzₜ hdiff
      have hnear := A.runs_box_close han hu
      have hd : T.base.δ₀ / 20 ≤ |T.base.height z - T.base.height u| := by
        have htri := (abs_sub_le (T.base.height z) (T.base.height u) (T.f l (T.base.time z))).trans
          (add_le_add_right (abs_sub_le (T.base.height u) (T.f l (T.base.time u))
            (T.f l (T.base.time z))) _)
        rw [abs_sub_comm (T.f l (T.base.time u)) (T.f l (T.base.time z))] at htri
        change |T.f l (T.base.time z) - T.f l (T.base.time u)| ≤ η at hvar
        linarith only [hfar, hnear, htri, hvar, hηδ, A.ηpos]
      exact hbig hd (T.base.runs_old_split_displacement A.runs_oldTests A.scales A.cpos hab hb q hq
        hu' hv' hz).1
    · obtain ⟨huₜ, hvₜ, hdiff⟩ := TubeSetup.runs_time_span (A.fit l') A.αle hab.le hb
        (hcols _ q.start_mem_support) (hcols _ q.end_mem_support)
      have hvar :=
        TubeSetup.runs_short_variation (A.fit l') (A.runs_tube_scales l') hs huₜ hvₜ hdiff
      change |T.f l' (T.base.time v) - T.f l' (T.base.time u)| ≤ η at hvar
      have hnear₁ := abs_le.mp (A.runs_box_close han hu)
      have hnear₂ := abs_le.mp (A.runs_box_close hbn hv)
      obtain hlt | hgt := lt_or_gt_of_ne hll
      · have hsep : T.base.δ₀ ≤ T.f l' (T.base.time u) - T.f l (T.base.time u) :=
          A.separates l l' hlt _ huₜ
        have hd : T.base.δ₀ / 20 ≤ |T.base.height v - T.base.height u| := by
          linarith only [hnear₁.2, hnear₂.1, (abs_le.mp hvar).1,
            hsep, le_abs_self (T.base.height v - T.base.height u), hηδ, A.δpos]
        have hsolo := T.base.runs_old_scaled A.runs_oldTests A.scales.Q_pos hab hb
          (A.scales.gap_pos _ hn hkn) q hq (Or.inl hu')
        have hnon := mul_nonneg (zero_le_one.trans A.scales.PK_ge) (T.base.runs_gapScale_pos
        A.scales hn hkn).le
        exact hbig hd (by linarith only [hsolo, hnon])
      · have hsep : T.base.δ₀ ≤ T.f l (T.base.time u) - T.f l' (T.base.time u) :=
          A.separates l' l hgt _ huₜ
        have hd : T.base.δ₀ / 20 ≤ |T.base.height v - T.base.height u| := by
          linarith only [hnear₁.1, hnear₂.2, (abs_le.mp hvar).2,
            hsep, neg_le_abs (T.base.height v - T.base.height u), hηδ, A.δpos]
        have hsolo := T.base.runs_old_scaled A.runs_oldTests A.scales.Q_pos hab hb
          (A.scales.gap_pos _ hn hkn) q hq (Or.inl hu')
        have hnon := mul_nonneg (zero_le_one.trans A.scales.PK_ge) (T.base.runs_gapScale_pos
        A.scales hn hkn).le
        exact hbig hd (by linarith only [hsolo, hnon])
  · exact T.base.runs_long_charge A.scales hn hkn hs hlow le_rfl

end FPPCurvature.RunAnalysis
