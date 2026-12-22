/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Mcell2VolSol, Tsk034Capstone
module

public import LeanPool.Kepler.Text.Local.DihedralBridge
public import LeanPool.Kepler.Text.Packing.PA21.WedgeClosedForm

/-!
# Marchal 2-Cell Volume, Solid Angle, `TSKAJXY_2`, and `TSKAJXY_034` W1 Shell

Proves `MCELL2_VOL_SPLIT_EXPLICIT`, `MCELL2_SOL`, `MCELL2_VOL`, `GAMMAX_GAMMA2_X`,
`TSKAJXY_2`, and the geometric 0-cell / 4-cell antecedents in `TSKAJXY034W1`.
-/

@[expose] public section

/-! ### Section: `Mcell2VolSol` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Matrix

section WedgeClosedForms
open Complex
open scoped Pointwise

theorem pA_wedge_pair_rw {V : Set V3} {ul : List V3} {P : Set V3 → Prop}
    {w1 w2 : V3} (hpair : {w1, w2} = ({mxi V ul, omegaListN V ul 3} : Set V3))
    (hP : P ({elV ul 0, elV ul 1, w1, w2} : Set V3)) :
    P ({elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3} : Set V3) := by
  rwa [show ({elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3} : Set V3) =
    {elV ul 0, elV ul 1, w1, w2} by rw [hpair]]

private theorem p21m_wedge_setup (V X : Set V3) (ul : List V3) (h : ℝ)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hn : ¬nullSet X) :
    ∃ w1 w2 : V3,
      {w1, w2} = ({mxi V ul, omegaListN V ul 3} : Set V3) ∧
      azim (elV ul 0) (elV ul 1) w1 w2 =
        dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) ∧
      elV ul 0 ≠ elV ul 1 ∧
      ¬ Collinear3 (elV ul 0) (elV ul 1) w1 ∧
      ¬ Collinear3 (elV ul 0) (elV ul 1) w2 ∧
      0 < azim (elV ul 0) (elV ul 1) w1 w2 ∧
      azim (elV ul 0) (elV ul 1) w1 w2 < Real.pi ∧
      0 < h ∧
      dist (elV ul 0) (elV ul 1) = 2 * h ∧
      rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
          ∩ affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3}
          ∩ bisLe (elV ul 0) (elV ul 1)
        = rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
          ∩ {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖}
          ∩ wedgeGe (elV ul 0) (elV ul 1) w1 w2 := by
  have huv : elV ul 0 ≠ elV ul 1 := pA_uv_ne V ul hX hn
  have hpos : 0 < h := hhl ▸ BARV_IMP_HL_1_POS_LT V ul hs hp hb
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb (hX ▸ hn)
  have hw1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (mxi V ul) := fun hc =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ hc)
  have hw2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (omegaListN V ul 3) := fun hc =>
    hncp (p21_collinear3_coplanar4_last _ _ _ _ hc)
  obtain ⟨w1, w2, hpair, hdihv⟩ := MCELL2_DIHV_AZIM V X ul hp hs hb hX hn
  have hncW : ∀ w ∈ ({w1, w2} : Set V3), ¬ Collinear3 (elV ul 0) (elV ul 1) w := fun w hw hcc => by
    rw [hpair] at hw
    rcases hw with rfl | rfl
    · exact hw1 hcc
    · exact hw2 hcc
  have hw1' := hncW w1 (Set.mem_insert _ _)
  have hw2' := hncW w2 (Set.mem_insert_of_mem _ rfl)
  have hθ0 : 0 < azim (elV ul 0) (elV ul 1) w1 w2 := by
    by_contra hz; push Not at hz
    exact hncp (pA_wedge_pair_rw hpair (AZIM_EQ_0_PI_IMP_COPLANAR _ _ _ _
      (Or.inl (le_antisymm hz (azim_nonneg _ _ _ _)))))
  have hθπ : azim (elV ul 0) (elV ul 1) w1 w2 < Real.pi :=
    hdihv ▸ MCELL2_DIHV_LT_PI V X ul hp hs hb hX hn
  have hd4 : elV ul 0 ≠ elV ul 1 ∧ elV ul 0 ≠ w1 ∧ elV ul 0 ≠ w2 ∧
      elV ul 1 ≠ w1 ∧ elV ul 1 ≠ w2 ∧ w1 ≠ w2 :=
    ⟨huv,
      fun hcc => hw1' ((collinear3_iff_smul huv.symm).mpr ⟨0, by simp [hcc]⟩),
      fun hcc => hw2' ((collinear3_iff_smul huv.symm).mpr ⟨0, by simp [hcc]⟩),
      fun hcc => hw1' ((collinear3_iff_smul huv.symm).mpr ⟨1, by simp [hcc]⟩),
      fun hcc => hw2' ((collinear3_iff_smul huv.symm).mpr ⟨1, by simp [hcc]⟩),
      fun hcc => hncp (pA_wedge_pair_rw hpair ⟨elV ul 0, elV ul 1, w1, by
        rintro z (rfl | rfl | rfl | rfl) <;> [skip; skip; skip; rw [← hcc]] <;>
          exact subset_affineSpan ℝ _ (by simp)⟩)⟩
  have hdist0 : dist (elV ul 0) (elV ul 1) = 2 * h := by
    have h3 := HL_2 (elV ul 0) (elV ul 1)
    rw [show hl [elV ul 0, elV ul 1] = h by rw [← BARV3_TRUNC1 V ul hb, ← hhl]] at h3
    linarith
  have hslab : {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ ‖elV ul 1 - elV ul 0‖ ^ 2 / 2}
      = {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖} := by
    rw [show ‖elV ul 1 - elV ul 0‖ = 2 * h by
      rw [← dist_eq_norm, dist_comm]; exact hdist0]
    ext y
    simp only [Set.mem_ofPred_eq]
    ring_nf
  have hwedge : wedgeGe (elV ul 0) (elV ul 1) w1 w2 =
      affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3} := by
    rw [p21w_wedgeGe_eq_affGe hd4 hθ0 hθπ, hpair]
  have hset : rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
        ∩ affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3}
        ∩ bisLe (elV ul 0) (elV ul 1)
      = rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
        ∩ {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖}
        ∩ wedgeGe (elV ul 0) (elV ul 1) w1 w2 := by
    rw [BIS_LE_NORM, hslab, ← hwedge, Set.inter_assoc, Set.inter_comm (wedgeGe _ _ _ _),
      Set.inter_assoc]
  exact ⟨w1, w2, hpair, hdihv.symm, huv, hw1', hw2', hθ0, hθπ, hpos, hdist0, hset⟩

theorem MCELL2_VOL_SPLIT_EXPLICIT (V X : Set V3) (ul : List V3) (h : ℝ)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hht : h < Real.sqrt 2) (hn : ¬nullSet X) :
    volume.real (X ∩ bisLe (elV ul 0) (elV ul 1)) =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
        (2 - h ^ 2) * h / 6 := by
  obtain ⟨w1, w2, -, hdihv, huv, hw1', hw2', hθ0, hθπ, hpos, -, hset⟩ :=
    p21m_wedge_setup V X ul h hs hp hb hX hhl hn
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [MCELL2_SPLIT V X ul hs hp hb hX hn, ← hhl, hset,
    p21w_volume_rcone_slab_wedgeGe (elV ul 0) (elV ul 1) w1 w2 h (h / Real.sqrt 2)
      (div_pos hpos hsqrt2) ((div_lt_one hsqrt2).mpr hht) huv hw1' hw2' hθ0 hθπ hpos.le, hdihv]
  have hne0 : (h / Real.sqrt 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hpos.ne' hsqrt2.ne')
  field_simp [hne0]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem MCELL2_SOL (V X : Set V3) (ul : List V3) (h : ℝ) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hht : h < Real.sqrt 2)
    (hn : ¬nullSet X) :
    sol (elV ul 0) X =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
        (1 - h / Real.sqrt 2) := by
  obtain ⟨w1, w2, -, hdihv, huv, hw1', hw2', -, -, hpos, hdist0, hset⟩ :=
    p21m_wedge_setup V X ul h hs hp hb hX hhl hn
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hapos : 0 < h / Real.sqrt 2 := div_pos hpos hsqrt2
  have ha1 : h / Real.sqrt 2 < 1 := (div_lt_one hsqrt2).mpr hht
  have hmeas : MeasurableSet (X ∩ Metric.ball (elV ul 0) h) :=
    hX ▸ (MEASURABLE_MCELL V ul 2 hs hp hb).inter Metric.isOpen_ball.measurableSet
  rw [sol_spec (x := elV ul 0) (C := X) (r := h) hpos hmeas
    (by rw [hhl, hX]; exact pA_radial_of_mcell2 V ul hs hp hb hX hn)]
  have hbisub := pA_ball_subset_bis_le (elV ul 0) (elV ul 1) h hdist0.ge
  have eA : X ∩ Metric.ball (elV ul 0) h = (X ∩ bisLe (elV ul 0) (elV ul 1)) ∩ Metric.ball (elV ul
    0) h := by
    ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hbisub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [eA, MCELL2_SPLIT V X ul hs hp hb hX hn, ← hhl, hset]
  have hsd := FRUSTT_WEDGE_RCONE_GE (elV ul 0) (elV ul 1) w1 w2 h (h / Real.sqrt 2)
    hapos huv ha1.le hpos.le hw1' hw2'
  have hvol1 : volume.real ((frustt (elV ul 0) (elV ul 1) h (h / Real.sqrt 2)
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2) ∩ Metric.ball (elV ul 0) h)
      = volume.real ((rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
        ∩ {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖}
        ∩ wedgeGe (elV ul 0) (elV ul 1) w1 w2) ∩ Metric.ball (elV ul 0) h) :=
    pA_vol_sdiff (pA_sdiff_inter (Z := Metric.ball (elV ul 0) h) hsd)
  rw [← hvol1]
  have hset2 : (frustt (elV ul 0) (elV ul 1) h (h / Real.sqrt 2)
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2) ∩ Metric.ball (elV ul 0) h
      = (Metric.ball (elV ul 0) h ∩ rconeGt (elV ul 0) (elV ul 1) (h / Real.sqrt 2))
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2 := by
    ext z; simp only [frustt, frustum, Set.mem_inter_iff, Set.mem_ofPred_eq, rconeGt]
    refine ⟨fun ⟨⟨⟨_, hgt⟩, hw⟩, hb⟩ => ⟨⟨hb, hgt⟩, hw⟩, fun ⟨⟨hball, hgt⟩, hw⟩ => ?_⟩
    have hnormlt : ‖z - elV ul 0‖ < h := Metric.mem_ball.mp hball
    have habs : |(z - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0)| ≤
        ‖z - elV ul 0‖ * ‖elV ul 1 - elV ul 0‖ := by
      rw [← inner_eq_dot]; exact abs_real_inner_le_norm _ _
    have hle1 : (z - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖ :=
      (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_right hnormlt.le (norm_nonneg _)))
    have hge0 : 0 ≤ dist z (elV ul 0) * dist (elV ul 1) (elV ul 0) * (h / Real.sqrt 2) := by
      positivity
    exact ⟨⟨⟨⟨by linarith, hle1⟩, hgt⟩, hw⟩, hball⟩
  rw [hset2]
  have hsd3 : symmDiff ((Metric.ball (elV ul 0) h ∩ rconeGt (elV ul 0) (elV ul 1) (h / Real.sqrt 2))
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2)
      (ccvConicCap (elV ul 0) (elV ul 1) h (h / Real.sqrt 2)
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2) ⊆ Metric.sphere (elV ul 0) h := by
    intro z hz
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, ccvConicCap, Metric.mem_closedBall,
      Metric.mem_ball, Set.mem_ofPred_eq] at hz
    rcases hz with ⟨⟨⟨hb, hc⟩, hw⟩, hnot⟩ | ⟨⟨⟨hb2, hc⟩, hw⟩, hnot⟩
    · exact absurd ⟨⟨hb.le, hc⟩, hw⟩ hnot
    · exact Metric.mem_sphere.mpr (le_antisymm hb2 (not_lt.mp fun hlt => hnot ⟨⟨hlt, hc⟩, hw⟩))
  rw [pA_vol_sdiff (measure_mono_null hsd3 (Measure.addHaar_sphere volume (elV ul 0) h)),
    volumeConicCapWedge (elV ul 0) (elV ul 1) w1 w2 h (h / Real.sqrt 2) hapos hw1' hw2',
    (volumeConicCap (elV ul 0) (elV ul 1) h (h / Real.sqrt 2) hapos).2]
  have hcond : ¬ (elV ul 1 = elV ul 0 ∨ 1 ≤ h / Real.sqrt 2 ∨ h < 0) := by
    rintro (h | h | h)
    · exact huv h.symm
    · linarith
    · linarith
  simp only [hcond, ↓reduceIte, hdihv]; field_simp

theorem MCELL2_VOL (V X : Set V3) (ul : List V3) (h : ℝ) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hn : ¬nullSet X) :
    volume.real X =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
        (2 - h ^ 2) * h / 3 := by
  have hlt : h < Real.sqrt 2 := hhl ▸ MCELL2_HL_LT_SQRT2 V ul hs hp hb (hX ▸ hn)
  rw [MCELL2_VOL_SPLIT V X ul hs hp hb hX hn,
    MCELL2_VOL_SPLIT_EXPLICIT V X ul h hs hp hb hX hhl hlt hn]
  obtain ⟨vl, hv0, hv1, hmxi, hom, hhlv, hcell, hbl⟩ := MCELL2_PERMUTE_01 V ul hs hp hb (hX ▸ hn)
  have h2 := MCELL2_VOL_SPLIT_EXPLICIT V X vl h hs hp hbl (hX.trans hcell) (hhl.trans hhlv) hlt hn
  rw [hv1, hv0, h2, ← hv1, ← hv0, ← hmxi, ← hom, DIHV_SYM]; ring

theorem BALL_SUBSET_BIS_LE (u v : V3) (r : ℝ) (hr : 2 * r ≤ dist u v) :
    Metric.ball u r ⊆ bisLe u v := pA_ball_subset_bis_le u v r hr

theorem BALL_SUBSET_BIS_LT (u v : V3) (r : ℝ) (hr : 2 * r ≤ dist u v) :
    Metric.ball u r ⊆ {y : V3 | dist y u < dist y v} := pA_ball_subset_bis_lt u v r hr

theorem RADIAL_LE (r r' : ℝ) (x : V3) (C : Set V3) (hr : r' ≤ r) (_hpos : 0 < r')
    (h : radialNorm r x (C ∩ Metric.ball x r)) :
    radialNorm r' x (C ∩ Metric.ball x r') :=
  ⟨Set.inter_subset_right, fun u hu t ht htn =>
    ⟨(h.2 u ⟨hu.1, lt_of_lt_of_le hu.2 hr⟩ t ht (lt_of_lt_of_le htn hr)).1, by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]; exact htn⟩⟩

private theorem p21m_el01_dist_ge_two {V X : Set V3} {ul : List V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hn : ¬nullSet X) : (2 : ℝ) ≤ dist (elV ul 0) (elV ul 1) := by
  obtain ⟨_, huv, _⟩ := MCELL2_VX_PROPS V X ul hs hp hb hX hn
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  have hsub := BARV_SUBSET V 3 [u0, u1, u2, u3] (hul ▸ hb)
  exact hp.dist_ge_two (hul ▸ hsub (by simp [elV]))
    (hul ▸ hsub (by simp [elV])) huv

theorem GAMMAX_GAMMA2_X (V X : Set V3) (ul : List V3) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hn : ¬nullSet X)
    (hy1 : y1 = dist (elV ul 0) (elV ul 1)) (hy2 : y2 = dist (elV ul 0) (mxi V ul))
    (hy3 : y3 = dist (elV ul 0) (omegaListN V ul 3))
    (hy4 : y4 = dist (mxi V ul) (omegaListN V ul 3))
    (hy5 : y5 = dist (elV ul 1) (omegaListN V ul 3))
    (hy6 : y6 = dist (elV ul 1) (mxi V ul)) :
    0 ≤ dihY y1 y2 y3 y4 y5 y6 ∧
      gammaX V X lmfun =
        gamma2_x_div_azim_v2 (h0cut y1) (y1 * y1) * dihY y1 y2 y3 y4 y5 y6 := by
  have hn2 : ¬nullSet (mcell2 V ul) := hX ▸ hn
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb hn2
  have hby : dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) = dihY y1 y2 y3 y4 y5 y6 :=
    by
    rw [DIHV_EQ_DIH_Y_4PT_B _ _ _ _ (fun hc => hncp (p21_collinear3_coplanar4 _ _ _ _ hc))
      (fun hc => hncp (p21_collinear3_coplanar4_last _ _ _ _ hc)), hy1, hy2, hy3, hy4, hy5, hy6]
  have hy1ge := p21m_el01_dist_ge_two hs hp hb hX hn
  refine ⟨DIH_Y_NN_B y1 y2 y3 y4 y5 y6 (by linarith)
    (by rw [hy1, hy2, hy3, hy4, hy5, hy6]; exact DELTA_Y_POS_4POINTS_B _ _ _ _), ?_⟩
  have hht : hl (truncateSimplex 1 ul) < Real.sqrt 2 := MCELL2_HL_LT_SQRT2 V ul hs hp hb hn2
  have hhh : hl (truncateSimplex 1 ul) = y1 / 2 := by rw [BARV3_TRUNC1 V ul hb, HL_2, ← hy1]
  obtain ⟨vl, hv0, hv1, hmxi, hom, hhlv, hcell, hbl⟩ := MCELL2_PERMUTE_01 V ul hs hp hb hn2
  have hsol1 : sol (elV ul 1) X = dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
      (1 - hl (truncateSimplex 1 ul) / Real.sqrt 2) := by
    have hsolv := MCELL2_SOL V (mcell2 V vl) vl (hl (truncateSimplex 1 ul)) hs hp hbl
      rfl hhlv hht (hcell ▸ hn2)
    rw [hv1, hX, hcell, hsolv, ← hv1, ← hv0, ← hmxi, ← hom, DIHV_SYM]
  rw [GAMMAX_MCELL2 V X ul hs hp hb hX hn,
    MCELL2_VOL V X ul (hl (truncateSimplex 1 ul)) hs hp hb hX rfl hn,
    MCELL2_SOL V X ul (hl (truncateSimplex 1 ul)) hs hp hb hX rfl hht hn,
    hsol1, MCELL2_DIHX V X ul hs hp hb hX hn, HL_2, ← hy1, mi_lmfun_h0cut, ← hby, hhh]
  simp only [gamma2_x_div_azim_v2]
  rw [← pow_two, Real.sqrt_sq (by linarith : 0 ≤ y1),
    show y1 / 2 / Real.sqrt 2 = y1 / (2 * Real.sqrt 2) by ring, mi_sqrt8_eq]
  ring

theorem TSKAJXY_2 (V X : Set V3) (ul : List V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hX : X = mcell2 V ul) : gammaX V X lmfun ≥ 0 := by
  by_cases hn : nullSet X
  · rw [GAMMAX_NULLSET V lmfun X ul 2 hs hp hb (hX ▸ BumpP4.MCELL2 V ul) hn]
  · obtain ⟨hy1n, hprod⟩ := GAMMAX_GAMMA2_X V X ul (dist (elV ul 0) (elV ul 1))
      (dist (elV ul 0) (mxi V ul)) (dist (elV ul 0) (omegaListN V ul 3))
      (dist (mxi V ul) (omegaListN V ul 3)) (dist (elV ul 1) (omegaListN V ul 3))
      (dist (elV ul 1) (mxi V ul)) hs hp hb hX hn rfl rfl rfl rfl rfl rfl
    have hy2 := p21m_el01_dist_ge_two hs hp hb hX hn
    have hlt := MCELL2_HL_LT_SQRT2 V ul hs hp hb (hX ▸ hn)
    have hy8 : dist (elV ul 0) (elV ul 1) ≤ Real.sqrt 8 := by
      have hlen : dist (elV ul 0) (elV ul 1) = 2 * hl (truncateSimplex 1 ul) := by
        rw [BARV3_TRUNC1 V ul hb, HL_2]; ring
      rw [hlen, mi_sqrt8_eq]; linarith
    rw [hprod]
    exact mul_nonneg (GRKIBMP (proj_grk_bank hnl) _ hy2 hy8) hy1n

/-- Identifiers of the nonlinear inequalities required by the cell-score argument. -/
def tsk_required_ineq : List String :=
  let cell3Hyp := ["QZECFIC wt0", "QZECFIC wt0 corner", "QZECFIC wt0 sqrt8",
    "QZECFIC wt1", "QZECFIC wt2 A", "CIHTIUM", "CJFZZDW"]
  let tsk := ["TSKAJXY-GXSABWC DIV", "TSKAJXY-IYOUOBF sharp v2",
    "TSKAJXY-IYOUOBF sym",
    "TSKAJXY-RIBCYXU sharp", "TSKAJXY-RIBCYXU sym", "TSKAJXY-TADIAMB",
    "TSKAJXY-WKGUESB sym", "TSKAJXY-XLLIPLS", "TSKAJXY-delta_x4",
    "TSKAJXY-eulerA"]
  let grk := ["GRKIBMP A V2", "GRKIBMP B V2"]
  cell3Hyp ++ tsk ++ grk

end WedgeClosedForms

/-! ## TSKAJXY_034 W1: geometric shell of the 0/4-cell arms -/

namespace TSKAJXY034W1

private theorem p21g_mem_affSpan3 {a u v p : V3}
    (hp : (p - a : V3) ∈ Submodule.span ℝ ({u - a, v - a} : Set V3)) :
    p ∈ (affineSpan ℝ ({a, u, v} : Set V3) : Set V3) := by
  rw [show p = (p -ᵥ a) +ᵥ a from (vsub_vadd p a).symm]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : a ∈ ({a, u, v} : Set
    V3))]
  refine Submodule.span_mono ?_ hp
  rintro _ (rfl | rfl)
  · exact ⟨u, by simp, rfl⟩
  · exact ⟨v, by simp, rfl⟩

private theorem p21g_affdep4_coplanar {a b c d : V3}
    (h : affineDependent ({a, b, c, d} : Set V3)) : Coplanar ({a, b, c, d} : Set V3) := by
  rcases eq_or_ne a b with rfl | hab
  · simpa [Set.insert_eq_of_mem] using coplanar_triple a c d
  rcases eq_or_ne a c with rfl | hac
  · rw [show ({a, b, a, d} : Set V3) = {b, a, d} by ext; simp]; exact coplanar_triple b a d
  rcases eq_or_ne a d with rfl | had
  · rw [show ({a, b, c, a} : Set V3) = {b, c, a} by ext; simp]; exact coplanar_triple b c a
  have hdiff : ({a, b, c, d} : Set V3) \ {a} = {b, c, d} := by
    ext z; by_cases hz : z = a <;> simp [hz, hab, hac, had]
  rw [affineDependent,
    affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) (by simp : a ∈ ({a, b, c, d} : Set
      V3)),
    hdiff, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h
  by_cases hbb : (b - a : V3) ∈ Submodule.span ℝ ({c - a, d - a} : Set V3)
  · refine ⟨a, c, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact p21g_mem_affSpan3 hbb
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
  by_cases hcc : (c - a : V3) ∈ Submodule.span ℝ ({b - a, d - a} : Set V3)
  · refine ⟨a, b, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p21g_mem_affSpan3 hcc
    · exact mem_affineSpan ℝ (by simp)
  by_cases hdd : (d - a : V3) ∈ Submodule.span ℝ ({b - a, c - a} : Set V3)
  · refine ⟨a, b, c, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p21g_mem_affSpan3 hdd
  exfalso
  have s1 : LinearIndepOn ℝ id ({d - a} : Set V3) := LinearIndepOn.singleton (sub_ne_zero.mpr
    had.symm)
  have s2 : LinearIndepOn ℝ id ({c - a, d - a} : Set V3) :=
    LinearIndepOn.id_insert s1 fun hm => hcc (Submodule.span_mono (Set.subset_insert _ _) hm)
  exact h (LinearIndepOn.id_insert s2 hbb)

private theorem p21g_radv_sq_rad2X (v0 v1 v2 v3 : V3)
    (hnc : ¬ Coplanar ({v0, v1, v2, v3} : Set V3)) :
    radV {v0, v1, v2, v3} ^ 2 =
      rad2X (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
  have haff : ¬ affineDependent ({v0, v1, v2, v3} : Set V3) :=
    fun hd => hnc (p21g_affdep4_coplanar hd)
  have hgram : ∀ x y : V3, inner ℝ (x - y) (x - y) = inner ℝ x x + inner ℝ y y - 2 * inner ℝ x y :=
    fun x y => by rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]; ring
  set ga := inner ℝ (v1 - v0) (v1 - v0); set gb := inner ℝ (v2 - v0) (v2 - v0)
  set gc := inner ℝ (v3 - v0) (v3 - v0); set gab := inner ℝ (v1 - v0) (v2 - v0)
  set gac := inner ℝ (v1 - v0) (v3 - v0); set gbc := inner ℝ (v2 - v0) (v3 - v0)
  set n1 := ga * gb * gc - ga * (gbc * gbc) - gb * (gab * gc) + gb * (gac * gbc) +
    gc * (gab * gbc) - gc * (gac * gb)
  set n2 := ga * gb * gc - ga * (gbc * gc) - ga * (gab * gc) + ga * (gbc * gac) +
    gc * (gab * gac) - gb * (gac * gac)
  set n3 := ga * gb * gc - ga * (gb * gbc) - ga * (gb * gac) + ga * (gab * gbc) +
    gb * (gab * gac) - gc * (gab * gab)
  set dda := ga * gb * gc + 2 * (gbc * gac * gab) - ga * (gbc * gbc) - gb * (gac * gac) -
    gc * (gab * gab)
  have hc1 : ga * n1 + gab * n2 + gac * n3 = ga * dda := by ring
  have hc2 : gab * n1 + gb * n2 + gbc * n3 = gb * dda := by ring
  have hc3 : gac * n1 + gbc * n2 + gc * n3 = gc * dda := by ring
  have dA : dist v0 v1 ^ 2 = ga := by
    dsimp only [ga]; rw [real_inner_self_eq_norm_sq, dist_eq_norm, show v0 - v1 = -(v1 - v0) by
      abel, norm_neg]
  have dB : dist v0 v2 ^ 2 = gb := by
    dsimp only [gb]; rw [real_inner_self_eq_norm_sq, dist_eq_norm, show v0 - v2 = -(v2 - v0) by
      abel, norm_neg]
  have dC : dist v0 v3 ^ 2 = gc := by
    dsimp only [gc]; rw [real_inner_self_eq_norm_sq, dist_eq_norm, show v0 - v3 = -(v3 - v0) by
      abel, norm_neg]
  have d12 : dist v1 v2 ^ 2 = ga + gb - 2 * gab := by
    rw [dist_eq_norm, show v1 - v2 = (v1 - v0) - (v2 - v0) by abel, ← real_inner_self_eq_norm_sq,
      hgram]
  have d13 : dist v1 v3 ^ 2 = ga + gc - 2 * gac := by
    rw [dist_eq_norm, show v1 - v3 = (v1 - v0) - (v3 - v0) by abel, ← real_inner_self_eq_norm_sq,
      hgram]
  have d23 : dist v2 v3 ^ 2 = gb + gc - 2 * gbc := by
    rw [dist_eq_norm, show v2 - v3 = (v2 - v0) - (v3 - v0) by abel, ← real_inner_self_eq_norm_sq,
      hgram]
  have hdelt : deltaX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) = 4 * dda
    := by
    simp only [deltaX, dda]; ring
  have hrho : rhoX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) =
      4 * (ga * n1 + gb * n2 + gc * n3) := by simp only [rhoX, n1, n2, n3]; ring
  have hDpos : 0 < dda := by
    have hd : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
      rw [← delta_delta_x]
      exact (POS_EQ_NOT_COPLANANR v0 v1 v2 v3).mpr fun hca => hnc (coplanar_eq_coplanar_alt.mpr hca)
    rw [dA, dB, dC, d23, d13, d12, hdelt] at hd; linarith
  set t1 := n1 / (2 * dda); set t2 := n2 / (2 * dda); set t3 := n3 / (2 * dda)
  have col1 : t1 * ga + t2 * gab + t3 * gac = ga / 2 := by
    simp only [t1, t2, t3]; field_simp [hDpos.ne']; linear_combination hc1
  have col2 : t1 * gab + t2 * gb + t3 * gbc = gb / 2 := by
    simp only [t1, t2, t3]; field_simp [hDpos.ne']; linear_combination hc2
  have col3 : t1 * gac + t2 * gbc + t3 * gc = gc / 2 := by
    simp only [t1, t2, t3]; field_simp [hDpos.ne']; linear_combination hc3
  set q : V3 := (t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0)) +ᵥ v0
  have hx0 : q - v0 = t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0) := by
    simp only [q, vadd_eq_add, add_sub_cancel_right]
  have M1 : inner ℝ (q - v0) (v1 - v0) = ga / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v1 - v0) (v2 - v0), real_inner_comm (v1 - v0) (v3 - v0)]; exact col1
  have M2 : inner ℝ (q - v0) (v2 - v0) = gb / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v2 - v0) (v3 - v0)]; exact col2
  have M3 : inner ℝ (q - v0) (v3 - v0) = gc / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]; exact col3
  have eqDist : ∀ v : V3, inner ℝ (q - v0) (v - v0) = inner ℝ (v - v0) (v - v0) / 2 →
      dist q v = dist q v0 := fun v hv => by
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show q - v = (q - v0) - (v - v0) by abel, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hgram, hv]; ring
  have hcd : ∃ c : ℝ, ∀ w ∈ ({v0, v1, v2, v3} : Set V3), dist q w = c := by
    refine ⟨dist q v0, fun w hw => ?_⟩
    rcases hw with hw | hw | hw | hw
    · rw [hw]
    · rw [hw]; exact eqDist v1 M1
    · rw [hw]; exact eqDist v2 M2
    · rw [hw]; exact eqDist v3 M3
  have hdir : (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction =
      Submodule.span ℝ ({v1 - v0, v2 - v0, v3 - v0} : Set V3) := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : v0 ∈ _)]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, rfl | rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rintro _ (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨v1, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v2, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v3, by simp, rfl⟩
  have hxmem : t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0) ∈
      (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction := by
    rw [hdir]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hqcc : q = circumcenter ({v0, v1, v2, v3} : Set V3) :=
    OAPVION3_concl _ haff q
      (AffineSubspace.vadd_mem_of_mem_direction hxmem (subset_affineSpan ℝ _ (by simp))) hcd
  have hR := OAPVION2_concl ({v0, v1, v2, v3} : Set V3) haff v0 (by simp)
  rw [← hqcc] at hR
  have nfin : ‖q - v0‖ ^ 2 = (ga * n1 + gb * n2 + gc * n3) / (4 * dda) := by
    rw [← real_inner_self_eq_norm_sq, congrArg (inner ℝ (q - v0)) hx0]
    simp only [inner_add_right, real_inner_smul_right, M1, M2, M3, t1, t2, t3]
    ring_nf
  rw [hR, dist_eq_norm, nfin]
  simp only [rad2X, dA, dB, dC, d23, d13, d12, hdelt, hrho]
  ring_nf

private theorem p21g_plane_null (v0 p q : V3) :
    volume ((fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))) = 0 := by
  have hpre : (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3)) =
      (fun z : V3 => -v0 + z) ⁻¹' (Submodule.span ℝ ({p, q} : Set V3)) := by
    ext z
    exact ⟨fun ⟨_, hw, h⟩ => by simpa [← h] using hw, fun h => ⟨-v0 + z, h, by abel_nf⟩⟩
  rw [hpre, measure_preimage_add]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hle : Module.finrank ℝ (Submodule.span ℝ ({p, q} : Set V3)) ≤ 2 := by
    have hh := finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset V3)
    unfold Set.finrank at hh
    rw [show (({p, q} : Finset V3) : Set V3) = {p, q} by simp] at hh
    exact hh.trans ((Finset.card_insert_le p {q}).trans (by simp))
  rw [htop, finrank_top, show Module.finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at hle
  omega

private theorem p21g_vn_contra {V : Set V3} {ul vm : List V3}
    (h1 : voronoiNondg V ul) (h2 : voronoiNondg V vm)
    (hset : (ul.toFinset : Set V3) = (vm.toFinset : Set V3)) (hlen : ul.length = vm.length + 1) :
      False := by
  have e1 := h1.2.2; have e2 := h2.2.2
  simp only [voronoiList] at e1 e2; rw [hset, hlen] at e1; omega

theorem p21g_barV_distinct {V : Set V3} {x0 x1 x2 x3 : V3}
    (hb : barV V 3 [x0, x1, x2, x3]) :
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
  have hv0 : voronoiNondg V [x0] := hb.2 _ ⟨⟨[x1, x2, x3], rfl⟩, by simp⟩
  have hv1 : voronoiNondg V [x0, x1] := hb.2 _ ⟨⟨[x2, x3], rfl⟩, by simp⟩
  have hv2 : voronoiNondg V [x0, x1, x2] := hb.2 _ ⟨⟨[x3], rfl⟩, by simp⟩
  have hv3 : voronoiNondg V [x0, x1, x2, x3] := hb.2 _ ⟨⟨[], rfl⟩, by simp⟩
  refine ⟨fun h => p21g_vn_contra hv1 hv0 (by rw [← h]; ext; simp) rfl,
    fun h => p21g_vn_contra hv2 hv1 (by rw [← h]; ext; simp; tauto) rfl,
    fun h => p21g_vn_contra hv3 hv2 (by rw [← h]; ext; simp; tauto) rfl,
    fun h => p21g_vn_contra hv2 hv1 (by rw [← h]; ext; simp) rfl,
    fun h => p21g_vn_contra hv3 hv2 (by rw [← h]; ext; simp; tauto) rfl,
    fun h => p21g_vn_contra hv3 hv2 (by rw [← h]; ext; simp) rfl⟩

theorem p21g_ne_empty {X : Set V3} (hn : ¬ nullSet X) : X ≠ ∅ :=
  fun h => hn (h ▸ measure_empty)

private theorem p21g_mcell_ge4 {i : ℕ} {V : Set V3} {ul : List V3} (hi : 4 ≤ i) :
    mcell i V ul = mcell 4 V ul := by
  change (if i = 0 then mcell0 V ul else if i = 1 then mcell1 V ul
    else if i = 2 then mcell2 V ul else if i = 3 then mcell3 V ul else mcell4 V ul) = mcell4 V ul
  split_ifs <;> first | omega | rfl

private theorem p21g_mcell4_hlt {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    hl ul < Real.sqrt 2 := by
  change (if hl ul < Real.sqrt 2 then convexHull ℝ (ul.toFinset : Set V3) else ∅) ≠ ∅ at hne
  split_ifs at hne with h
  · exact h
  · exact absurd rfl hne

private theorem p21g_mcell4_hull {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    mcell 4 V ul = convexHull ℝ (ul.toFinset : Set V3) := by
  change (if hl ul < Real.sqrt 2 then convexHull ℝ (ul.toFinset : Set V3) else ∅) = _
  simp only [p21g_mcell4_hlt hne, ↓reduceIte]

private theorem p21g_VX_m4 (V : Set V3) (wl : List V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 wl)
    (hnull : ¬ nullSet (mcell 4 V wl)) : VX V (mcell 4 V wl) = (wl.toFinset : Set V3) := by
  rw [HDTFNFZ (v := 0) hs hp hb rfl hnull,
    LEPJBDJ V wl 4 hs hp hb (by omega) (by omega) (p21g_ne_empty hnull)]
  have hspec := Classical.epsilon_spec (p := fun vl : List V3 => vl.length = 4 ∧ initialSublist vl
    wl)
    ⟨wl, hb.1, ⟨[], by simp⟩⟩
  obtain ⟨yl, hy⟩ := hspec.2
  have hyl : yl = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length hy; rw [List.length_append, hspec.1, hb.1] at this; omega)
  change ((Classical.epsilon (fun vl : List V3 => vl.length = 4 ∧ initialSublist vl wl)).toFinset :
    Set V3) = _
  conv_rhs => rw [hy, hyl, List.append_nil]

private theorem p21g_gamma_of_VX_empty {V X : Set V3} (hVX : VX V X = ∅) :
    gammaX V X lmfun = volume.real X := by
  have hE : edgeX V X = ∅ := by
    ext e; simp only [edgeX, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, _, rfl, hu, -, -⟩; rw [hVX] at hu; exact hu
  simp [gammaX, totalSolid, setSum, hVX, hE]

theorem p21g_null_branch {V X : Set V3} (hnull : nullSet X) : gammaX V X lmfun ≥ 0 := by
  rw [p21g_gamma_of_VX_empty (by simp [VX, hnull]), Measure.real_def, hnull]; simp

theorem p21g_cell4_split (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    volume.real X = volY y1 y2 y3 y4 y5 y6 ∧
      gammaX V X lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun :=
  gammaX_gamm4fgcy V X ul u0 u1 u2 u3 i y1 y2 y3 y4 y5 y6 hs hp hb hi hX hn hul
    hy1 hy2 hy3 hy4 hy5 hy6

private theorem p21g_not_critEdgeY {V X : Set V3} {u v : V3}
    (hcrit : criticalEdgeX V X = ∅) (hu : u ∈ VX V X) (hv : v ∈ VX V X)
    (hne : u ≠ v) : ¬ criticalEdgeY (dist u v) := fun ⟨h1, h2⟩ => by
  have hmem : {u, v} ∈ criticalEdgeX V X :=
    ⟨u, v, rfl, ⟨u, v, rfl, hu, hv, hne⟩, by rw [HL_2]; linarith, by rw [HL_2]; linarith⟩
  rw [hcrit] at hmem; exact hmem

private theorem p21g_coplanar_delta_y (u0 u1 u2 u3 : V3) :
    ¬ Coplanar ({u0, u1, u2, u3} : Set V3) ↔
      0 < deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) := by
  have hdelta : deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) =
      deltaP (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u0 u3 ^ 2)
        (dist u1 u2 ^ 2) (dist u1 u3 ^ 2) (dist u2 u3 ^ 2) := by
    simp only [deltaY, pow_two, delta_delta_x]
  rw [hdelta, POS_EQ_NOT_COPLANANR, coplanar_eq_coplanar_alt]

private theorem p21g_len_bounds {V : Set V3} (hp : Packing V)
    {u0 u1 u2 u3 : V3} (hb : barV V 3 [u0, u1, u2, u3])
    (hlt : hl [u0, u1, u2, u3] < Real.sqrt 2)
    {u v : V3} (hu : u ∈ ({u0, u1, u2, u3} : Set V3))
    (hv : v ∈ ({u0, u1, u2, u3} : Set V3)) (hne : u ≠ v) :
    2 ≤ dist u v ∧ dist u v ≤ Real.sqrt 8 := by
  have hset : ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} := by ext; simp
  have hsub : ({u0, u1, u2, u3} : Set V3) ⊆ V := hset ▸ (hb.2 _ ⟨⟨[], rfl⟩, by simp⟩).2.1
  have haff : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) :=
    hset ▸ BARV_AFFINE_INDEPENDENT V [u0, u1, u2, u3] 3 hp hb
  have hhl : hl [u0, u1, u2, u3] = radV {u0, u1, u2, u3} := hset ▸ rfl
  refine ⟨hp.dist_ge_two (hsub hu) (hsub hv) hne, ?_⟩
  have htri := dist_triangle u (circumcenter {u0, u1, u2, u3}) v
  rw [dist_comm u (circumcenter _), ← OAPVION2 _ haff u hu, ← OAPVION2 _ haff v hv, ← hhl] at htri
  rw [mi_sqrt8_eq]; linarith

private theorem p21g_not_coplanar_m4 {V : Set V3} {u0 u1 u2 u3 : V3}
    (hX4 : mcell 4 V [u0, u1, u2, u3] = convexHull ℝ ([u0, u1, u2, u3].toFinset : Set V3))
    (hnl : ¬ nullSet (mcell 4 V [u0, u1, u2, u3])) :
    ¬ Coplanar ({u0, u1, u2, u3} : Set V3) := by
  have hset : ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} := by ext; simp
  rw [hset] at hX4
  rintro ⟨p, q, r, hsub⟩
  have hsub2 : convexHull ℝ ({u0, u1, u2, u3} : Set V3) ⊆ (affineSpan ℝ ({p, q, r} : Set V3) : Set
    V3) :=
    convexHull_min hsub (affineSpan ℝ _).convex
  have hspan : (affineSpan ℝ ({p, q, r} : Set V3) : Set V3) ⊆
      (fun z : V3 => p + z) '' (Submodule.span ℝ ({q - p, r - p} : Set V3)) := by
    have hW : affineSpan ℝ ({p, q, r} : Set V3) ≤
        AffineSubspace.mk' p (Submodule.span ℝ ({q - p, r - p} : Set V3)) := by
      rw [affineSpan_le]; rintro _ (rfl | rfl | rfl)
      · exact AffineSubspace.mem_mk'.mpr (by rw [vsub_self]; exact Submodule.zero_mem _)
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
    exact fun z hz => ⟨z -ᵥ p, AffineSubspace.mem_mk'.mp (hW hz), by simp⟩
  exact hnl (measure_mono_null (hX4 ▸ hsub2.trans hspan) (p21g_plane_null p (q - p) (r - p)))

private theorem p21g_rad2_lt2 {u0 u1 u2 u3 : V3}
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3))
    (hlt : hl [u0, u1, u2, u3] < Real.sqrt 2) :
    rad2X (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u0 u3 ^ 2)
      (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2) < 2 := by
  have hset : ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} := by ext; simp
  have haff : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) := fun hd => hnc (p21g_affdep4_coplanar
    hd)
  have hhl : radV ({u0, u1, u2, u3} : Set V3) = hl [u0, u1, u2, u3] := hset ▸ rfl
  have hnn : 0 ≤ hl [u0, u1, u2, u3] := by rw [← hhl, OAPVION2 _ haff u0 (by simp)]; exact
    dist_nonneg
  rw [← p21g_radv_sq_rad2X u0 u1 u2 u3 hnc, hhl]
  have hsq := (sq_lt_sq₀ hnn (Real.sqrt_nonneg 2)).mpr hlt
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

theorem p21g_cell0_branch {V X : Set V3} (hs : saturated V) (hp : Packing V)
    {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : i = 0)
    (hX : X = mcell i V ul) : gammaX V X lmfun ≥ 0 := by
  by_cases hnull : nullSet X
  · exact p21g_null_branch hnull
  · have hX0 : X = mcell 0 V ul := hi ▸ hX
    rw [p21g_gamma_of_VX_empty (by rw [HDTFNFZ (v := 0) hs hp hb hX0 hnull, hX0, LEPJBDJ_0 V ul hs
      hp hb]),
      Measure.real_def]
    exact ENNReal.toReal_nonneg

theorem p21g_cell4_antecedents {V X : Set V3} (hs : saturated V)
    (hp : Packing V) {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : 4 ≤ i)
    (hX : X = mcell i V ul) (hn : ¬ nullSet X) (hcrit : criticalEdgeX V X = ∅)
    {u0 u1 u2 u3 : V3} (hul : ul = [u0, u1, u2, u3]) :
    (2 ≤ dist u0 u1 ∧ dist u0 u1 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u0 u2 ∧ dist u0 u2 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u0 u3 ∧ dist u0 u3 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u2 u3 ∧ dist u2 u3 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u1 u3 ∧ dist u1 u3 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u1 u2 ∧ dist u1 u2 ≤ Real.sqrt 8) ∧
    ¬ criticalEdgeY (dist u0 u1) ∧ ¬ criticalEdgeY (dist u0 u2) ∧
    ¬ criticalEdgeY (dist u0 u3) ∧ ¬ criticalEdgeY (dist u2 u3) ∧
    ¬ criticalEdgeY (dist u1 u3) ∧ ¬ criticalEdgeY (dist u1 u2) ∧
    0 < deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) ∧
    rad2X (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u0 u3 ^ 2)
        (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2) < 2 := by
  subst hul
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := hX.trans (p21g_mcell_ge4 hi)
  have hnl4 : ¬ nullSet (mcell 4 V [u0, u1, u2, u3]) := hX4 ▸ hn
  have hne4 := p21g_ne_empty hnl4
  have hset : ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} := by ext; simp
  have hVX : VX V X = {u0, u1, u2, u3} := by rw [hX4, p21g_VX_m4 V _ hp hs hb hnl4, hset]
  have hhlt := p21g_mcell4_hlt hne4
  have hd := p21g_barV_distinct hb
  have nc := p21g_not_coplanar_m4 (p21g_mcell4_hull hne4) hnl4
  have hm : ∀ w ∈ ({u0, u1, u2, u3} : Set V3), w ∈ VX V X := fun _ hw => hVX ▸ hw
  exact ⟨p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.2.2.2,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.2.2.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.2.2.2,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.2.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.2.1,
    (p21g_coplanar_delta_y u0 u1 u2 u3).mp nc,
    p21g_rad2_lt2 nc hhlt⟩

end TSKAJXY034W1

end Kepler.Text
end

/-! ### Section: `Tsk034Capstone` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Matrix

/-! ## `TSKAJXY034W2`: 3-cell branch (`p21h_cell3_branch`) -/

namespace TSKAJXY034W2

private theorem p21h_radv_sqrt (u0 u1 u2 : V3)
    (haff : ¬ affineDependent ({u0, u1, u2} : Set V3))
    (hnp : ∀ t : ℝ, (u2 - u0 : V3) ≠ t • (u1 - u0))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) :
    radV ({u0, u1, u2} : Set V3) =
      Real.sqrt ((dist u0 u1 * dist u0 u1) * (dist u0 u2 * dist u0 u2)
          * (dist u1 u2 * dist u1 u2)
        / upsX (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2)
          (dist u1 u2 * dist u1 u2)) := by
  have _ := h02
  have hexpI : ∀ (r s : ℝ) (x y : V3),
      inner ℝ (r • x + s • y) (r • x + s • y)
        = r * r * inner ℝ x x + 2 * r * s * inner ℝ x y + s * s * inner ℝ y y := fun r s x y => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y x]; ring
  set gaa := inner ℝ (u1 - u0) (u1 - u0)
  set gbb := inner ℝ (u2 - u0) (u2 - u0)
  set gab := inner ℝ (u1 - u0) (u2 - u0)
  set gde := gaa * gbb - gab * gab
  have dA : gaa = dist u0 u1 * dist u0 u1 := by
    rw [show gaa = ‖u1 - u0‖ ^ 2 from real_inner_self_eq_norm_sq _, dist_eq_norm, norm_sub_rev, sq]
  have dB : gbb = dist u0 u2 * dist u0 u2 := by
    rw [show gbb = ‖u2 - u0‖ ^ 2 from real_inner_self_eq_norm_sq _, dist_eq_norm, norm_sub_rev, sq]
  have hCc : dist u1 u2 * dist u1 u2 = gaa + gbb - 2 * gab := by
    rw [dist_eq_norm, ← sq, show u1 - u2 = (u1 - u0) - (u2 - u0) by abel, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; ring
  have hApos : 0 < gaa := dA ▸ mul_pos (dist_pos.2 h01) (dist_pos.2 h01)
  have hDpos : 0 < gde := by
    have hpos : 0 < ‖(u2 - u0 : V3) - (gab / gaa) • (u1 - u0)‖ ^ 2 :=
      sq_pos_iff.2 (norm_ne_zero_iff.mpr fun hz => hnp (gab / gaa) (sub_eq_zero.mp hz))
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u1 - u0) (u2 - u0),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_right] at hpos
    have hexp : gbb - 2 * (gab / gaa * gab) + (gab / gaa) * ((gab / gaa) * gaa) = gde / gaa := by
      simp only [gde]; field_simp [hApos.ne']; ring
    rw [hexp] at hpos
    exact (div_pos_iff_of_pos_right hApos).mp hpos
  have hDne : gde ≠ 0 := hDpos.ne'
  set al := gbb * (gaa - gab) / (2 * gde)
  set be := gaa * (gbb - gab) / (2 * gde)
  have k1 : 2 * (gaa * al + gab * be) = gaa := by
    simp only [al, be]
    field_simp [hDne]
    simp only [gde]
    ring
  have k2 : 2 * (gab * al + gbb * be) = gbb := by
    simp only [al, be]
    field_simp [hDne]
    simp only [gde]
    ring
  set q : V3 := (al • (u1 - u0) + be • (u2 - u0)) +ᵥ u0
  have hdir : al • (u1 - u0) + be • (u2 - u0) ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3)).direction :=
    by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (show u0 ∈ ({u0, u1, u2} : Set V3)
      by simp)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u1, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u2, by simp, rfl⟩))
  have hqmem : q ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ (by simp))
  have hx0 : q - u0 = al • (u1 - u0) + be • (u2 - u0) := by simp only [q, vadd_eq_add]; abel
  have hx1 : q - u1 = (al - 1) • (u1 - u0) + be • (u2 - u0) := by simp only [q, vadd_eq_add]; module
  have hx2 : q - u2 = al • (u1 - u0) + (be - 1) • (u2 - u0) := by simp only [q, vadd_eq_add]; module
  have n0 : ‖q - u0‖ ^ 2 = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [hx0, ← real_inner_self_eq_norm_sq, hexpI]; ring
  have n1 : ‖q - u1‖ ^ 2 = ‖q - u0‖ ^ 2 := by
    rw [hx1, ← real_inner_self_eq_norm_sq, hexpI, n0]; linarith [k1]
  have n2 : ‖q - u2‖ ^ 2 = ‖q - u0‖ ^ 2 := by
    rw [hx2, ← real_inner_self_eq_norm_sq, hexpI, n0]; linarith [k2]
  have hcd : ∃ c : ℝ, ∀ w ∈ ({u0, u1, u2} : Set V3), dist q w = c :=
    ⟨dist q u0, fun w hw => by
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp only [dist_eq_norm, n1])
      · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp only [dist_eq_norm, n2])⟩
  have hR := OAPVION2_concl ({u0, u1, u2} : Set V3) haff u0 (by simp)
  rw [← OAPVION3_concl _ haff q hqmem hcd, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)] at hR
  have hups : upsX gaa gbb (gaa + gbb - 2 * gab) = 4 * gde := by
    simp only [upsX, gde]
    ring
  rw [hR]
  congr 1
  rw [← dA, ← dB, hCc, hups, n0]
  simp only [al, be]
  field_simp [hDne]
  simp only [gde]
  ring

private theorem list4_eq {ul : List V3} (h : ul.length = 4) : ∃ a b c d, ul = [a, b, c, d] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all

theorem p21h_cell3_branch {V X : Set V3} (hs : saturated V) (hp : Packing V)
    (hc3 : cell3_from_ineq)
    {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : i = 3)
    (hX : X = mcell i V ul) : gammaX V X lmfun ≥ 0 := by
  by_cases hnull : nullSet X
  · exact TSKAJXY034W1.p21g_null_branch hnull
  · have hX3 : X = mcell 3 V ul := hi ▸ hX
    have hne3 : mcell 3 V ul ≠ ∅ := hX3 ▸ TSKAJXY034W1.p21g_ne_empty hnull
    change (if hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul then
      convexHull ℝ (((truncateSimplex 2 ul).toFinset : Set V3) ∪ {mxi V ul}) else (∅ : Set V3)) ≠ ∅
        at hne3
    split_ifs at hne3 with hcond
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := list4_eq hb.1
      have hT2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
      rw [hT2] at hcond
      have hbar2 : barV V 2 [u0, u1, u2] := hT2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 _ hb (by omega)
      have hsettri : ({u0, u1, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by ext x; simp
      have haff3 : ¬ affineDependent ({u0, u1, u2} : Set V3) :=
        hsettri ▸ BARV_AFFINE_INDEPENDENT V [u0, u1, u2] 2 hp hbar2
      obtain ⟨h01, h02, -, h12, -⟩ := TSKAJXY034W1.p21g_barV_distinct hb
      have hLI : LinearIndepOn ℝ id ({u1 - u0, u2 - u0} : Set V3) := by
        have hAI : AffineIndependent ℝ (fun x : ({u0, u1, u2} : Set V3) => (x : V3)) :=
          not_not.mp haff3
        rw [affineIndependent_set_iff_linearIndependent_vsub (k := ℝ)
          (show u0 ∈ ({u0, u1, u2} : Set V3) by simp),
          show ({u0, u1, u2} : Set V3) \ {u0} = {u1, u2} by
            ext z; by_cases hz : z = u0 <;> simp [hz, h01, h02],
          Set.image_insert_eq, Set.image_singleton] at hAI
        exact hAI
      have hnp : ∀ t : ℝ, (u2 - u0 : V3) ≠ t • (u1 - u0) := fun t ht => by
        rcases eq_or_ne t 0 with rfl | ht0
        · rw [zero_smul, sub_eq_zero] at ht; exact h02 ht.symm
        · have hns : (u1 - u0 : V3) ∉ Submodule.span ℝ ({u2 - u0} : Set V3) :=
            ((linearIndepOn_id_insert (fun hmem => h12 (by
              have he : u1 - u0 = u2 - u0 := Set.mem_singleton_iff.mp hmem
              linear_combination (norm := abel) he))).mp hLI).2
          exact hns (Submodule.mem_span_singleton.mpr ⟨t⁻¹, by
            rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩)
      have heta : eta_y (dist u1 u2) (dist u0 u2) (dist u0 u1) = hl [u0, u1, u2] := by
        have hu : upsX (dist u1 u2 * dist u1 u2) (dist u0 u2 * dist u0 u2) (dist u0 u1 * dist u0 u1)
          =
            upsX (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2) (dist u1 u2 * dist u1 u2) := by
          unfold upsX; ring
        have hcore := p21h_radv_sqrt u0 u1 u2 haff3 hnp h01 h02
        change Real.sqrt (_ / _) = radV ([u0, u1, u2].toFinset : Set V3)
        rw [← hsettri, hcore, hu]; exact congrArg Real.sqrt (by ring)
      have hup : ∀ a b : V3, a ∈ ({u0, u1, u2} : Set V3) → b ∈ ({u0, u1, u2} : Set V3) →
          dist a b ≤ 2 * Real.sqrt 2 := fun a b ha hbb => by
        have hcc : ∀ w ∈ ({u0, u1, u2} : Set V3),
            dist (circumcenter ({u0, u1, u2} : Set V3)) w = hl [u0, u1, u2] := fun w hw => by
          rw [hl, ← hsettri]; exact (OAPVION2 ({u0, u1, u2} : Set V3) haff3 w hw).symm
        have ht := dist_triangle a (circumcenter ({u0, u1, u2} : Set V3)) b
        rw [dist_comm a (circumcenter _), hcc a ha, hcc b hbb] at ht; linarith [hcond.1]
      have hmem : ({u0, u1, u2} : Set V3) ⊆ V :=
        hsettri ▸ (hbar2.2 _ ⟨⟨[], rfl⟩, by simp⟩).2.1
      have hgam := gammaX_gamma3f V X [u0, u1, u2, u3] u0 u1 u2 u3 (dist u1 u2)
        (dist u0 u2) (dist u0 u1) hs hp hb hX3 hnull rfl rfl rfl rfl
      rw [hgam.2.2.2.2.2.2.2]
      exact hc3 (dist u1 u2) (dist u0 u2) (dist u0 u1)
        (Packing.dist_ge_two hp (hmem (by simp)) (hmem (by simp)) h12)
        (Packing.dist_ge_two hp (hmem (by simp)) (hmem (by simp)) h02)
        (Packing.dist_ge_two hp (hmem (by simp)) (hmem (by simp)) h01)
        (hup u1 u2 (by simp) (by simp)) (hup u0 u2 (by simp) (by simp))
        (hup u0 u1 (by simp) (by simp)) (heta ▸ hcond.1)
    · exact absurd rfl hne3

end TSKAJXY034W2

/-! ## `TSKAJXY034W3`: 4-cell leaf & y-space symmetry kit -/

namespace TSKAJXY034W3

/-- Nonnegativity of the tetrahedral score for a cell without critical edges. -/
def cell4_from_ineq : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 ≤ y1 → y1 ≤ Real.sqrt 8 → 2 ≤ y2 → y2 ≤ Real.sqrt 8 →
    2 ≤ y3 → y3 ≤ Real.sqrt 8 → 2 ≤ y4 → y4 ≤ Real.sqrt 8 →
    2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    ¬ criticalEdgeY y1 → ¬ criticalEdgeY y2 → ¬ criticalEdgeY y3 →
    ¬ criticalEdgeY y4 → ¬ criticalEdgeY y5 → ¬ criticalEdgeY y6 →
    0 < deltaY y1 y2 y3 y4 y5 y6 →
    rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

theorem p21i_derived4 (y1 y2 y3 y4 y5 y6 : ℝ) (h4 : cell4_from_ineq)
    (Hant : (2 ≤ y1 ∧ y1 ≤ Real.sqrt 8) ∧ (2 ≤ y2 ∧ y2 ≤ Real.sqrt 8) ∧
      (2 ≤ y3 ∧ y3 ≤ Real.sqrt 8) ∧ (2 ≤ y4 ∧ y4 ≤ Real.sqrt 8) ∧
      (2 ≤ y5 ∧ y5 ≤ Real.sqrt 8) ∧ (2 ≤ y6 ∧ y6 ≤ Real.sqrt 8) ∧
      ¬ criticalEdgeY y1 ∧ ¬ criticalEdgeY y2 ∧ ¬ criticalEdgeY y3 ∧
      ¬ criticalEdgeY y4 ∧ ¬ criticalEdgeY y5 ∧ ¬ criticalEdgeY y6 ∧
      0 < deltaY y1 y2 y3 y4 y5 y6 ∧
      rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨b1, b2, b3, b4, b5, b6, nc1, nc2, nc3, nc4, nc5, nc6, hd, hr⟩ := Hant
  exact h4 y1 y2 y3 y4 y5 y6 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 b4.1 b4.2 b5.1
    b5.2 b6.1 b6.2 nc1 nc2 nc3 nc4 nc5 nc6 hd hr

private theorem p21i_not_critEdgeY_dichotomy {y : ℝ} (hnc : ¬ criticalEdgeY y) :
    y ≤ 2 * hminus ∨ 2 * hplus ≤ y := by
  by_cases h : 2 * hminus ≤ y
  · exact Or.inr (le_of_not_ge fun h2 => hnc ⟨h, h2⟩)
  · exact Or.inl (le_of_not_ge h)

private theorem p21i_deltaX_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x2 x1 x3 x5 x4 x6 := by unfold deltaX; ring

private theorem p21i_deltaX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by unfold deltaX; ring

private theorem p21i_deltaX_sym03 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x5 x4 x3 x2 x1 x6 := by unfold deltaX; ring

private theorem p21i_deltaX_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by unfold deltaX; ring

private theorem p21i_deltaX4_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := by unfold deltaX4; ring

private theorem p21i_deltaX4_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by unfold deltaX4; ring

private theorem p21i_rad2X_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x2 x1 x3 x5 x4 x6 := by
  unfold rad2X; rw [p21i_deltaX_sym12, show rhoX x1 x2 x3 x4 x5 x6 = rhoX x2 x1 x3 x5 x4 x6 by
    unfold rhoX; ring]

private theorem p21i_rad2X_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x1 x3 x2 x4 x6 x5 := by
  unfold rad2X; rw [p21i_deltaX_sym23, show rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 by
    unfold rhoX; ring]

private theorem p21i_rad2X_sym03 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x5 x4 x3 x2 x1 x6 := by
  unfold rad2X; rw [p21i_deltaX_sym03, show rhoX x1 x2 x3 x4 x5 x6 = rhoX x5 x4 x3 x2 x1 x6 by
    unfold rhoX; ring]

private theorem p21i_dihY_symA (a b c d e g : ℝ) : dihY a b c d e g = dihY a c b d g e := by
  unfold dihY dihXf; rw [p21i_deltaX_sym23, p21i_deltaX4_sym23]

private theorem p21i_dihY_symB (a b c d e g : ℝ) : dihY a b c d e g = dihY a g e d c b := by
  unfold dihY dihXf; rw [p21i_deltaX_sym26, p21i_deltaX4_sym26]

private theorem p21i_dihY_symC (a b c d e g : ℝ) : dihY a b c d e g = dihY a e g d b c :=
  (p21i_dihY_symB a b c d e g).trans (p21i_dihY_symA a g e d c b)

private theorem p21i_gamma4fgcy_sym12 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y2 y1 y3 y5 y4 y6 f := by
  have hS : solY y2 y1 y3 y5 y4 y6 + solY y2 y4 y6 y5 y1 y3 +
      solY y5 y4 y3 y2 y1 y6 + solY y5 y1 y6 y2 y4 y3 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y3 y2 y4 y6 y5,
      p21i_dihY_symA y3 y2 y1 y6 y5 y4, p21i_dihY_symA y2 y4 y6 y5 y1 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symB y6 y2 y4 y3 y5 y1,
      p21i_dihY_symA y5 y4 y3 y2 y1 y6, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y1 y6 y5 y4 y3 y2, p21i_dihY_symB y6 y5 y1 y3 y2 y4]; ring
  unfold gamma4fgcy volY volXf vol4f
  rw [p21i_deltaX_sym12, hS, p21i_dihY_symA y1 y2 y3 y4 y5 y6, p21i_dihY_symA y2 y3 y1 y5 y6 y4,
    p21i_dihY_symA y3 y1 y2 y6 y4 y5, p21i_dihY_symB y4 y3 y5 y1 y6 y2,
    p21i_dihY_symB y5 y1 y6 y2 y4 y3, p21i_dihY_symB y6 y1 y5 y3 y4 y2]; ring

private theorem p21i_gamma4fgcy_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y1 y3 y2 y4 y6 y5 f := by
  have hS : solY y1 y3 y2 y4 y6 y5 + solY y1 y6 y5 y4 y3 y2 +
      solY y4 y6 y2 y1 y3 y5 + solY y4 y3 y5 y1 y6 y2 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y1 y3 y2 y4 y6 y5, p21i_dihY_symA y3 y2 y1 y6 y5 y4,
      p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y6 y5 y4 y3 y2,
      p21i_dihY_symA y6 y5 y1 y3 y2 y4, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symA y6 y2 y4 y3 y5 y1,
      p21i_dihY_symA y2 y4 y6 y5 y1 y3, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y4 y3 y2 y1 y6]; ring
  unfold gamma4fgcy volY volXf vol4f
  rw [p21i_deltaX_sym23, hS, p21i_dihY_symA y1 y2 y3 y4 y5 y6, p21i_dihY_symA y2 y3 y1 y5 y6 y4,
    p21i_dihY_symA y3 y1 y2 y6 y4 y5, p21i_dihY_symB y4 y3 y5 y1 y6 y2]; ring

private theorem p21i_gamma4fgcy_sym03 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y5 y4 y3 y2 y1 y6 f := by
  have hS : solY y5 y4 y3 y2 y1 y6 + solY y5 y1 y6 y2 y4 y3 +
      solY y2 y1 y3 y5 y4 y6 + solY y2 y4 y6 y5 y1 y3 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y5 y4 y3 y2 y1 y6, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y1 y6 y5 y4 y3 y2, p21i_dihY_symA y6 y5 y1 y3 y2 y4,
      p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y3 y2 y4 y6 y5,
      p21i_dihY_symA y3 y2 y1 y6 y5 y4, p21i_dihY_symA y2 y4 y6 y5 y1 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symA y6 y2 y4 y3 y5 y1]; ring
  unfold gamma4fgcy volY volXf vol4f
  rw [p21i_deltaX_sym03, hS, p21i_dihY_symC y1 y2 y3 y4 y5 y6, p21i_dihY_symB y3 y1 y2 y6 y4 y5,
    p21i_dihY_symC y5 y1 y6 y2 y4 y3, p21i_dihY_symA y6 y1 y5 y3 y4 y2]; ring

end TSKAJXY034W3

/-! ## `TSKAJXY034W4`: Three-branch `TSKAJXY_034` assembly -/

namespace TSKAJXY034W4

theorem p21j_tskajxy034 (hyp : tsk_hyp_new)
    (h4 : TSKAJXY034W3.cell4_from_ineq) : TSKAJXY_statement_special_case := by
  intro V X hs hp hm h12 hcrit
  obtain ⟨i, ul, hX, hb⟩ := hm
  by_cases hi4 : 4 ≤ i
  · by_cases hn : nullSet X
    · exact TSKAJXY034W1.p21g_null_branch hn
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := TSKAJXY034W2.list4_eq hb.1
      obtain ⟨-, hgamma⟩ := TSKAJXY034W1.p21g_cell4_split V X _ u0 u1 u2 u3 i
        (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3) (dist u1 u3)
        (dist u1 u2) hs hp hb hi4 hX hn rfl rfl rfl rfl rfl rfl rfl
      rw [hgamma]
      exact TSKAJXY034W3.p21i_derived4 _ _ _ _ _ _ h4
        (TSKAJXY034W1.p21g_cell4_antecedents hs hp hb hi4 hX hn hcrit rfl)
  · by_cases hi0 : i = 0
    · exact TSKAJXY034W1.p21g_cell0_branch hs hp hb hi0 hX
    · by_cases hi3 : i = 3
      · exact TSKAJXY034W2.p21h_cell3_branch hs hp hyp.2.1 hb hi3 hX
      · exact absurd ⟨i, ul, hb, by omega, hX⟩ h12

end TSKAJXY034W4

/-! ## `TSKAJXY034W5`: WLOG & 4-cell interval discharge -/

namespace TSKAJXY034W5

private theorem p21k_lmfun_big {y : ℝ} (h : 2 * h0 ≤ y) : lmfun (y / 2) = 0 := by
  unfold lmfun; split_ifs with hy
  · rw [le_antisymm hy (by linarith), sub_self, zero_div]
  · rfl

private theorem p21k_lmfun_small {y : ℝ} (h : y ≤ 2 * h0) : lmfun (y / 2) = lfun (y / 2) := by
  unfold lmfun; simp [show y / 2 ≤ h0 by linarith]; rfl

private theorem p21k_upsX_pos {a b c : ℝ} (h2 : 2 ≤ a) (h4 : a < 4) (h2' : 2 ≤ b)
    (h4' : b < 4) (h2'' : 2 ≤ c) (h4'' : c < 4) : 0 < upsX (a * a) (b * b) (c * c) := by
  rw [show upsX (a * a) (b * b) (c * c) = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) by
    unfold upsX; ring]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private theorem p21k_dihY_sqrt {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2)
    (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) :
    dihY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4) (Real.sqrt x5)
        (Real.sqrt x6) = dihXf x1 x2 x3 x4 x5 x6 := by
  simp only [dihY, Real.mul_self_sqrt h1.le, Real.mul_self_sqrt h2.le, Real.mul_self_sqrt h3.le,
    Real.mul_self_sqrt h4.le, Real.mul_self_sqrt h5.le, Real.mul_self_sqrt h6.le]

private theorem p21k_solY_sqrt {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2)
    (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) :
    solY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4) (Real.sqrt x5)
        (Real.sqrt x6) = solX x1 x2 x3 x4 x5 x6 := by
  simp only [solY, solX, p21k_dihY_sqrt h1 h2 h3 h4 h5 h6, p21k_dihY_sqrt h2 h3 h1 h5 h6 h4,
    p21k_dihY_sqrt h3 h1 h2 h6 h4 h5]

private theorem p21k_dih_bridge (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  rw [mi_p21e_dih_atn x1 x2 x3 x4 x5 x6 hx1 hd]
  exact mi_p21e_dihalg x1 _ _ _ hx1 hd hd4 rfl

/-- Factorization of the solid angle into the square root of the determinant and the normalized
Euler term. -/
def p21k_euler_anchor : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    0 < x1 → 0 < upsX x1 x2 x6 → 0 < upsX x2 x3 x4 → 0 < upsX x1 x3 x5 →
    0 < eulerAX x1 x2 x3 x4 x5 x6 → 0 < deltaX x1 x2 x3 x4 x5 x6 →
    solX x1 x2 x3 x4 x5 x6 =
      Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6

/-- Normalized solid-angle and dihedral-angle certificate target on the two-long-edge box. -/
def p21k_glsa_correct : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (2.8 : ℝ) ^ 2 ≤ x1 → x1 ≤ 8 → 4 ≤ x2 → x2 ≤ 2.01 ^ 2 → 4 ≤ x3 → x3 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x4 → x4 ≤ 8 → 4 ≤ x5 → x5 ≤ 2.01 ^ 2 → 4 ≤ x6 → x6 ≤ 2.01 ^ 2 →
    1 / 12 - (2 * mm1 / Real.pi) *
        (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
      (8 * mm2 / Real.pi) *
        (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6) ≥ 0 ∨
      deltaX x1 x2 x3 x4 x5 x6 < 0

private theorem p21k_gamma4fgcy_div_sqrtdelta (hE : p21k_euler_anchor)
    (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hb1 : 2 * h0 ≤ Real.sqrt x1) (hb4 : 2 * h0 ≤ Real.sqrt x4)
    (hb2 : Real.sqrt x2 ≤ 2 * h0) (hb3 : Real.sqrt x3 ≤ 2 * h0)
    (hb5 : Real.sqrt x5 ≤ 2 * h0) (hb6 : Real.sqrt x6 ≤ 2 * h0)
    (hu1 : 0 < upsX x1 x2 x6) (hu2 : 0 < upsX x2 x3 x4)
    (hu3 : 0 < upsX x1 x3 x5) (hu4 : 0 < upsX x4 x5 x6)
    (he1 : 0 < eulerAX x1 x2 x3 x4 x5 x6) (he2 : 0 < eulerAX x4 x2 x6 x1 x5 x3)
    (he3 : 0 < eulerAX x5 x3 x4 x2 x6 x1) (he4 : 0 < eulerAX x6 x1 x5 x3 x4 x2)
    (hw1 : 0 < deltaX4 x5 x3 x4 x2 x6 x1) (hw2 : 0 < deltaX4 x3 x2 x1 x6 x5 x4)
    (hw3 : 0 < deltaX4 x2 x3 x1 x5 x6 x4) (hw4 : 0 < deltaX4 x6 x5 x1 x3 x2 x4)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    gamma4fgcy (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
        (Real.sqrt x5) (Real.sqrt x6) lmfun
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) *
          (1 / 12 - (2 * mm1 / Real.pi) *
              (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
            (8 * mm2 / Real.pi) *
              (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6)) := by
  have hdS2 : deltaX x6 x1 x5 x3 x4 x2 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdS3 : deltaX x5 x3 x4 x2 x6 x1 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdS4 : deltaX x4 x2 x6 x1 x5 x3 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdU2 : deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdU3 : deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hsolC : ∀ a b c d e g : ℝ, solX a b c d e g = solX b c a e g d := fun _ _ _ _ _ _ => by
    unfold solX; ring
  unfold gamma4fgcy volY vol4f; simp only [volXf]
  rw [Real.mul_self_sqrt h1.le, Real.mul_self_sqrt h2.le, Real.mul_self_sqrt h3.le,
    Real.mul_self_sqrt h4.le, Real.mul_self_sqrt h5.le, Real.mul_self_sqrt h6.le,
    p21k_solY_sqrt h1 h2 h3 h4 h5 h6, p21k_solY_sqrt h1 h5 h6 h4 h2 h3,
    p21k_solY_sqrt h4 h5 h3 h1 h2 h6, p21k_solY_sqrt h4 h2 h6 h1 h5 h3,
    TSKAJXY034W3.p21i_dihY_symB (Real.sqrt x5) (Real.sqrt x1) (Real.sqrt x6)
      (Real.sqrt x2) (Real.sqrt x4) (Real.sqrt x3),
    p21k_dihY_sqrt h1 h2 h3 h4 h5 h6, p21k_dihY_sqrt h2 h3 h1 h5 h6 h4,
    p21k_dihY_sqrt h3 h1 h2 h6 h4 h5, p21k_dihY_sqrt h4 h3 h5 h1 h6 h2,
    p21k_dihY_sqrt h5 h3 h4 h2 h6 h1, p21k_dihY_sqrt h6 h1 h5 h3 h4 h2,
    p21k_lmfun_big hb1, p21k_lmfun_big hb4, p21k_lmfun_small hb2, p21k_lmfun_small hb3,
    p21k_lmfun_small hb5, p21k_lmfun_small hb6]
  simp only [zero_mul, zero_add, add_zero]
  rw [hE x1 x2 x3 x4 x5 x6 h1 hu1 hu2 hu3 he1 hd,
    hsolC x1 x5 x6 x4 x2 x3, hsolC x5 x6 x1 x2 x3 x4,
    hE x6 x1 x5 x3 x4 x2 h6 (by convert hu1 using 1; unfold upsX; ring)
      (by convert hu3 using 1; unfold upsX; ring) (by convert hu4 using 1; unfold upsX; ring) he4
        (hdS2 ▸ hd),
    hsolC x4 x5 x3 x1 x2 x6,
    hE x5 x3 x4 x2 x6 x1 h5 (by convert hu3 using 1; unfold upsX; ring)
      (by convert hu2 using 1; unfold upsX; ring) (by convert hu4 using 1; unfold upsX; ring) he3
        (hdS3 ▸ hd),
    hE x4 x2 x6 x1 x5 x3 h4 (by convert hu2 using 1; unfold upsX; ring)
      (by convert hu1 using 1; unfold upsX; ring) (by convert hu4 using 1; unfold upsX; ring) he2
        (hdS4 ▸ hd),
    p21k_dih_bridge x2 x3 x1 x5 x6 x4 h2 (hdU2 ▸ hd) hw3,
    p21k_dih_bridge x3 x1 x2 x6 x4 x5 h3 (hdU3 ▸ hd) (TSKAJXY034W3.p21i_deltaX4_sym23 _ _ _ _ _ _ ▸
      hw2),
    p21k_dih_bridge x5 x3 x4 x2 x6 x1 h5 (hdS3 ▸ hd) hw1,
    p21k_dih_bridge x6 x1 x5 x3 x4 x2 h6 (hdS2 ▸ hd) (TSKAJXY034W3.p21i_deltaX4_sym23 _ _ _ _ _ _ ▸
      hw4)]
  simp only [solEuler345XDivSqrtdelta, rotate5, solEuler156XDivSqrtdelta, rotate6,
    solEuler246XDivSqrtdelta, rotate4, ldih2XDivSqrtdeltaPosbranch, rotate2,
    ldih3XDivSqrtdeltaPosbranch, rotate3, ldih5XDivSqrtdeltaPosbranch,
    ldih6XDivSqrtdeltaPosbranch, ldihXDivSqrtdeltaPosbranch, hdS2, hdS3, hdS4, hdU2, hdU3]
  ring

private theorem p21k_tsk_lemma1 (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (bank : tsk_bank) (y1 y2 y3 y4 y5 y6 : ℝ) (ha1 : (2.8 : ℝ) ≤ y1) (ha1' : y1 ≤ Real.sqrt 8)
    (hb1 : 2 ≤ y2) (hb1' : y2 ≤ 2.01) (hc1 : 2 ≤ y3) (hc1' : y3 ≤ 2.01)
    (hd1 : (2.8 : ℝ) ≤ y4) (hd1' : y4 ≤ Real.sqrt 8)
    (he1 : 2 ≤ y5) (he1' : y5 ≤ 2.01) (hf1 : 2 ≤ y6) (hf1' : y6 ≤ 2.01)
    (hdel : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨-, -, -, -, -, -, -, -, hdx4, heul⟩ := bank
  have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hs8_nn : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hs8_lt : Real.sqrt 8 < 4 := by nlinarith only [hs8, hs8_nn]
  have hp1 : 0 < y1 := by linarith only [ha1]
  have hp2 : 0 < y2 := by linarith only [hb1]
  have hp3 : 0 < y3 := by linarith only [hc1]
  have hp4 : 0 < y4 := by linarith only [hd1]
  have hp5 : 0 < y5 := by linarith only [he1]
  have hp6 : 0 < y6 := by linarith only [hf1]
  have hsq : ∀ {y : ℝ}, 0 ≤ y → Real.sqrt (y * y) = y := fun h => by
    rw [← sq]; exact Real.sqrt_sq h
  have sq1 := hsq hp1.le; have sq2 := hsq hp2.le; have sq3 := hsq hp3.le
  have sq4 := hsq hp4.le; have sq5 := hsq hp5.le; have sq6 := hsq hp6.le
  have q1 : (2.8 : ℝ) ^ 2 ≤ y1 * y1 := by nlinarith only [ha1]
  have q1' : y1 * y1 ≤ 8 := by nlinarith only [hp1, ha1', hs8, hs8_nn]
  have q2 : (4 : ℝ) ≤ y2 * y2 := by nlinarith only [hb1]
  have q2' : y2 * y2 ≤ 2.01 ^ 2 := by nlinarith only [hp2, hb1']
  have q3 : (4 : ℝ) ≤ y3 * y3 := by nlinarith only [hc1]
  have q3' : y3 * y3 ≤ 2.01 ^ 2 := by nlinarith only [hp3, hc1']
  have q4 : (2.8 : ℝ) ^ 2 ≤ y4 * y4 := by nlinarith only [hd1]
  have q4' : y4 * y4 ≤ 8 := by nlinarith only [hp4, hd1', hs8, hs8_nn]
  have q5 : (4 : ℝ) ≤ y5 * y5 := by nlinarith only [he1]
  have q5' : y5 * y5 ≤ 2.01 ^ 2 := by nlinarith only [hp5, he1']
  have q6 : (4 : ℝ) ≤ y6 * y6 := by nlinarith only [hf1]
  have q6' : y6 * y6 ≤ 2.01 ^ 2 := by nlinarith only [hp6, hf1']
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have e3 : 0 < eulerAX (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) := by
    rw [show eulerAX (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) =
      eulerAX (y4 * y4) (y3 * y3) (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) by unfold eulerAX; ring]
    exact heul _ _ _ _ _ _ q4 q4' q3 q3' q5 q5' q1 q1' q6 q6' q2 q2'
  have e4 : 0 < eulerAX (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) := by
    rw [show eulerAX (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) =
      eulerAX (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3) by unfold eulerAX; ring]
    exact heul _ _ _ _ _ _ q1 q1' q5 q5' q6 q6' q4 q4' q2 q2' q3 q3'
  obtain hgx | hgx := hg _ _ _ _ _ _ q1 q1' q2 q2' q3 q3' q4 q4' q5 q5' q6 q6'
  · have step := p21k_gamma4fgcy_div_sqrtdelta hE (y1 * y1) (y2 * y2) (y3 * y3)
      (y4 * y4) (y5 * y5) (y6 * y6) (mul_pos hp1 hp1) (mul_pos hp2 hp2) (mul_pos hp3 hp3)
      (mul_pos hp4 hp4) (mul_pos hp5 hp5) (mul_pos hp6 hp6)
      (by linarith only [sq1, ha1, h2h0]) (by linarith only [sq4, hd1, h2h0])
      (by linarith only [sq2, hb1', h2h0]) (by linarith only [sq3, hc1', h2h0])
      (by linarith only [sq5, he1', h2h0]) (by linarith only [sq6, hf1', h2h0])
      (p21k_upsX_pos (by linarith only [ha1]) (by linarith only [ha1', hs8_lt]) hb1
        (by linarith only [hb1']) hf1 (by linarith only [hf1']))
      (p21k_upsX_pos hb1 (by linarith only [hb1']) hc1 (by linarith only [hc1'])
        (by linarith only [hd1]) (by linarith only [hd1', hs8_lt]))
      (p21k_upsX_pos (by linarith only [ha1]) (by linarith only [ha1', hs8_lt]) hc1
        (by linarith only [hc1']) he1 (by linarith only [he1']))
      (p21k_upsX_pos (by linarith only [hd1]) (by linarith only [hd1', hs8_lt]) he1
        (by linarith only [he1']) hf1 (by linarith only [hf1']))
      (heul _ _ _ _ _ _ q1 q1' q2 q2' q3 q3' q4 q4' q5 q5' q6 q6')
      (heul _ _ _ _ _ _ q4 q4' q2 q2' q6 q6' q1 q1' q5 q5' q3 q3') e3 e4
      (hdx4 _ _ _ _ _ _ q5 q5' q3 q3' q4 q4' q2 q2' q6 q6' q1 q1')
      (hdx4 _ _ _ _ _ _ q3 q3' q2 q2' q1 q1' q6 q6' q5 q5' q4 q4')
      (hdx4 _ _ _ _ _ _ q2 q2' q3 q3' q1 q1' q5 q5' q6 q6' q4 q4')
      (hdx4 _ _ _ _ _ _ q6 q6' q5 q5' q1 q1' q3 q3' q2 q2' q4 q4') hdel
    rw [sq1, sq2, sq3, sq4, sq5, sq6] at step
    exact step ▸ mul_nonneg (Real.sqrt_nonneg _) hgx
  · exact absurd hgx (not_lt.mpr hdel.le)

private def p21k_P (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 ≤ y1 → y1 ≤ Real.sqrt 8 → 2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    ¬ criticalEdgeY y1 → ¬ criticalEdgeY y2 → ¬ criticalEdgeY y3 →
    ¬ criticalEdgeY y4 → ¬ criticalEdgeY y5 → ¬ criticalEdgeY y6 →
    0 < deltaY y1 y2 y3 y4 y5 y6 →
    rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

private theorem p21k_P_sym12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y2 y1 y3 y5 y4 y6 := by
  have fwd : ∀ a b c d e g, p21k_P a b c d e g → p21k_P b a c e d g :=
    fun a b c d e g H b2 b2' b1 b1' b3 b3' b5 b5' b4 b4' b6 b6' j2 j1 j3 j5 j4 j6 hdel hrad => by
      rw [TSKAJXY034W3.p21i_gamma4fgcy_sym12]
      exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6
        (by unfold deltaY at hdel ⊢; rwa [TSKAJXY034W3.p21i_deltaX_sym12])
        (TSKAJXY034W3.p21i_rad2X_sym12 _ _ _ _ _ _ ▸ hrad)
  exact ⟨fwd _ _ _ _ _ _, fwd _ _ _ _ _ _⟩

private theorem p21k_P_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y1 y3 y2 y4 y6 y5 := by
  have fwd : ∀ a b c d e g, p21k_P a b c d e g → p21k_P a c b d g e :=
    fun a b c d e g H b1 b1' b3 b3' b2 b2' b4 b4' b6 b6' b5 b5' j1 j3 j2 j4 j6 j5 hdel hrad => by
      rw [TSKAJXY034W3.p21i_gamma4fgcy_sym23]
      exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6
        (by unfold deltaY at hdel ⊢; rwa [TSKAJXY034W3.p21i_deltaX_sym23])
        (TSKAJXY034W3.p21i_rad2X_sym23 _ _ _ _ _ _ ▸ hrad)
  exact ⟨fwd _ _ _ _ _ _, fwd _ _ _ _ _ _⟩

private theorem p21k_P_sym03 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y5 y4 y3 y2 y1 y6 := by
  have fwd : ∀ a b c d e g, p21k_P a b c d e g → p21k_P e d c b a g :=
    fun a b c d e g H b5 b5' b4 b4' b3 b3' b2 b2' b1 b1' b6 b6' j5 j4 j3 j2 j1 j6 hdel hrad => by
      rw [TSKAJXY034W3.p21i_gamma4fgcy_sym03]
      exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6
        (by unfold deltaY at hdel ⊢; rwa [TSKAJXY034W3.p21i_deltaX_sym03])
        (TSKAJXY034W3.p21i_rad2X_sym03 _ _ _ _ _ _ ▸ hrad)
  exact ⟨fwd _ _ _ _ _ _, fwd _ _ _ _ _ _⟩

private theorem p21k_P_rev (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y1 y6 y5 y4 y3 y2 := by
  rw [p21k_P_sym12, p21k_P_sym23, p21k_P_sym03, p21k_P_sym23, p21k_P_sym12]

private theorem p21k_wlog {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h1 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P b a c e d g)
    (h2 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P a c b d g e)
    (h3 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P e d c b a g)
    (h4 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P a g e d c b)
    (hord : ∀ a b c d e g : ℝ, c ≤ b → e ≤ b → g ≤ b →
      b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g)
    (y1 y2 y3 y4 y5 y6 : ℝ) : P y1 y2 y3 y4 y5 y6 := by
  have key2 : ∀ a b c d e g : ℝ, b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g := by
    intro a b c d e g hba hca hda hea hga
    obtain ⟨m, hm, hmax4⟩ : ∃ m ∈ ({b, c, e, g} : Finset ℝ), ∀ x ∈ ({b, c, e, g} : Finset ℝ), x ≤ m
      :=
      ⟨_, Finset.max'_mem _ (by simp), fun x hx => Finset.le_max' _ x hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h <;> rw [h] at hmax4
    · exact hord a b c d e g (hmax4 c (by simp)) (hmax4 e (by simp)) (hmax4 g (by simp))
        hba hca hda hea hga
    · rw [h2]; exact hord a c b d g e (hmax4 b (by simp)) (hmax4 g (by simp)) (hmax4 e (by simp))
        hca hba hda hga hea
    · rw [h4, h2]; exact hord a e g d b c (hmax4 g (by simp)) (hmax4 b (by simp)) (hmax4 c (by
      simp))
        hea hga hda hba hca
    · rw [h4]; exact hord a g e d c b (hmax4 e (by simp)) (hmax4 c (by simp)) (hmax4 b (by simp))
        hga hea hda hca hba
  obtain ⟨m, hm, hmax6⟩ : ∃ m ∈ ({y1, y2, y3, y4, y5, y6} : Finset ℝ),
      ∀ x ∈ ({y1, y2, y3, y4, y5, y6} : Finset ℝ), x ≤ m :=
    ⟨_, Finset.max'_mem _ (by simp), fun x hx => Finset.le_max' _ x hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h <;> rw [h] at hmax6
  · exact key2 y1 y2 y3 y4 y5 y6 (hmax6 y2 (by simp)) (hmax6 y3 (by simp)) (hmax6 y4 (by simp))
      (hmax6 y5 (by simp)) (hmax6 y6 (by simp))
  · rw [h1]; exact key2 y2 y1 y3 y5 y4 y6 (hmax6 y1 (by simp)) (hmax6 y3 (by simp))
      (hmax6 y5 (by simp)) (hmax6 y4 (by simp)) (hmax6 y6 (by simp))
  · rw [h2, h1]; exact key2 y3 y1 y2 y6 y4 y5 (hmax6 y1 (by simp)) (hmax6 y2 (by simp))
      (hmax6 y6 (by simp)) (hmax6 y4 (by simp)) (hmax6 y5 (by simp))
  · rw [h3, h1]; exact key2 y4 y5 y3 y1 y2 y6 (hmax6 y5 (by simp)) (hmax6 y3 (by simp))
      (hmax6 y1 (by simp)) (hmax6 y2 (by simp)) (hmax6 y6 (by simp))
  · rw [h3]; exact key2 y5 y4 y3 y2 y1 y6 (hmax6 y4 (by simp)) (hmax6 y3 (by simp))
      (hmax6 y2 (by simp)) (hmax6 y1 (by simp)) (hmax6 y6 (by simp))
  · rw [h2, h3]; exact key2 y6 y4 y2 y3 y1 y5 (hmax6 y4 (by simp)) (hmax6 y2 (by simp))
      (hmax6 y3 (by simp)) (hmax6 y1 (by simp)) (hmax6 y5 (by simp))

private theorem p21k_ordered_core (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (hbank : tsk_bank) (a b c d e g : ℝ) (hcb : c ≤ b) (heb : e ≤ b) (hgb : g ≤ b)
    (hba : b ≤ a) (hca : c ≤ a) (hda : d ≤ a) (hea : e ≤ a) (hga : g ≤ a)
    (lo1 : 2 ≤ a) (lo2 : 2 ≤ b) (lo3 : 2 ≤ c) (lo4 : 2 ≤ d) (lo5 : 2 ≤ e) (lo6 : 2 ≤ g)
    (hi1 : a ≤ Real.sqrt 8) (hi2 : b ≤ Real.sqrt 8) (hi3 : c ≤ Real.sqrt 8)
    (hi4 : d ≤ Real.sqrt 8) (hi5 : e ≤ Real.sqrt 8) (hi6 : g ≤ Real.sqrt 8)
    (n1 : ¬ criticalEdgeY a) (n2 : ¬ criticalEdgeY b) (n4 : ¬ criticalEdgeY d)
    (hd : 0 < deltaY a b c d e g)
    (hr : rad2X (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) (e ^ 2) (g ^ 2) < 2) :
    0 ≤ gamma4fgcy a b c d e g lmfun := by
  obtain ⟨-, hiyuv2, hiyusym, hrib0, hrib5, htadi, hwkg, hxll, -, -⟩ := id hbank
  rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n1 with hA1 | hA2
  · rcases le_total (2.001 : ℝ) a with ha2001 | ha2001'
    · rcases hrib5 a b c d e g ha2001 hA1 lo2 (hba.trans hA1) lo3 (hca.trans hA1) lo4
        (hda.trans hA1) lo5 (hea.trans hA1) lo6 (hga.trans hA1) with
        h | h | h | h | h | h | h | h | h <;> linarith
    · exact hrib0 a b c d e g lo1 ha2001' lo2 (hba.trans ha2001') lo3
        (hca.trans ha2001') lo4 (hda.trans ha2001') lo5 (hea.trans ha2001')
        lo6 (hga.trans ha2001')
  · rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n2 with hBsmall | hBbig
    · rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n4 with hDsmall | hDbig
      · rcases le_total (2.001 : ℝ) b with hb2001 | hb2001'
        · rcases hiyusym a b c d e g hA2 hi1 hb2001 hBsmall lo3 (hcb.trans hBsmall) lo4
            hDsmall lo5 (heb.trans hBsmall) lo6 (hgb.trans hBsmall) with h | h | h | h <;> linarith
        · exact hiyuv2 a b c d e g hA2 hi1 lo2 hb2001' lo3 (hcb.trans hb2001') lo4
            hDsmall lo5 (heb.trans hb2001') lo6 (hgb.trans hb2001')
      · rcases le_total (2.01 : ℝ) b with hb201 | hb201'
        · rcases hwkg a b c d e g hA2 hi1 hb201 hBsmall lo3 (hcb.trans hBsmall) hDbig hi4
            lo5 (heb.trans hBsmall) lo6 (hgb.trans hBsmall) with h | h | h | h | h <;> linarith
        · rcases le_total (2.8 : ℝ) d with hd28 | hd28'
          · exact p21k_tsk_lemma1 hE hg hbank a b c d e g (hd28.trans hda) hi1 lo2 hb201'
              lo3 (hcb.trans hb201') hd28 hi4 lo5 (heb.trans hb201') lo6 (hgb.trans hb201') hd
          · exact (hxll a b c d e g hA2 hi1 lo2 hb201' lo3 (hcb.trans hb201') hDbig hd28'
              lo5 (heb.trans hb201') lo6 (hgb.trans hb201')).le
    · have ht := htadi a b c d e g hA2 hi1 hBbig hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6
      simp only [yOfX, ← sq] at ht; linarith

theorem p21k_cell4_from_ineq_of_euler (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (bank : tsk_bank) : TSKAJXY034W3.cell4_from_ineq := fun y1 y2 y3 y4 y5 y6 =>
  p21k_wlog (P := p21k_P) p21k_P_sym12 p21k_P_sym23 p21k_P_sym03 p21k_P_rev
    (fun a b c d e g hcb heb hgb hba hca hda hea hga q1 q1' q2 q2' q3 q3' q4 q4' q5 q5'
        q6 q6' j1 j2 _ j4 _ _ hd' hr' =>
      p21k_ordered_core hE hg bank a b c d e g hcb heb hgb hba hca hda hea hga
        q1 q2 q3 q4 q5 q6 q1' q2' q3' q4' q5' q6' j1 j2 j4 hd' hr')
    y1 y2 y3 y4 y5 y6

end TSKAJXY034W5

/-! ## Euler W5 Anchor Flip & `TSKAJXY` Capstone -/

theorem p21k_euler_anchor_true : TSKAJXY034W5.p21k_euler_anchor :=
  ea4_euler_anchor6

theorem TSKAJXY_034 : tsk_hyp_new → TSKAJXY_statement_special_case := fun hyp =>
  TSKAJXY034W4.p21j_tskajxy034 hyp
    (TSKAJXY034W5.p21k_cell4_from_ineq_of_euler p21k_euler_anchor_true hyp.2.2.1 hyp.2.2)

theorem TSKAJXY (V X : Set V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hs : saturated V) (hp : Packing V) (hm : X ∈ mcellSet V)
    (hcrit : criticalEdgeX V X = ∅) : gammaX V X lmfun ≥ 0 := by
  by_cases hcase : ∃ i ul, barV V 3 ul ∧ (i = 1 ∨ i = 2) ∧ X = mcell i V ul
  · obtain ⟨i, ul, hb, rfl | rfl, hX⟩ := hcase
    · rw [hX, show mcell 1 V ul = mcell1 V ul by simp [mcell]]
      exact TSKAJXY_1 V ul hs hp hb
    · exact TSKAJXY_2 V X ul hnl hs hp hb (hX.trans (by simp [mcell]))
  · exact TSKAJXY_034 ⟨GRKIBMP (proj_grk_bank hnl), cell3_from_ineq_thm (proj_cell3_bank hnl),
      proj_tsk_bank hnl⟩ V X hs hp hm hcase hcrit

end Kepler.Text
end
