/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzkNativePeakSeries

/-! The third bin is a measurable test on precisely the already fixed
original ordinary window. It is not additional Palm or long-window data. -/

@[expose] public section
noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal
open A62U12.Family A62U12.Bridge A62U12.Accuracy
theorem exp_times_ceil {l r : ℝ} (hl : 0 ≤ l) :
    expLaw (times l r)≤ENNReal.ofReal (Real.exp (-l))*ENNReal.ofReal (r-l) := by
  rw [expLaw,withDensity_apply _ (times_meas ..),←clock_times hl,←setLIntegral_const]
  apply setLIntegral_mono' (times_meas ..);intro t ht;apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (neg_le_neg ht.1.le)
theorem edge_calibration (c : ℝ) : Real.exp (-(hi c))=2*Real.exp (-(hi c+Real.log 2)) := by
  have e : -hi c=-(hi c+Real.log 2)+Real.log 2 := by ring
  conv_lhs => rw [e,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm]
theorem window_after_upper (k c hc u v z l r) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold
    (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (hb : hi c ≤ l) (rr : r < hi c + Real.log 2) :
    let L:=reach k v z;let R:=outerR k u v z c
    ((idealFilm k c hc).map (readWindow id (-L) (L+R))) (windowTest k u v z L R (times l r))
      ≤ gain k u v z c*ENNReal.ofReal (2*(r-l)) := by
  dsimp only
  have vp:=hu.trans hv
  have hL : 0≤reach k v z:=by unfold reach;positivity
  have c0 : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have log0:=Real.log_pos (by norm_num : (1:ℝ)<2)
  have B0 : 0≤hi c:=by unfold hi;linarith
  have hR : 0≤outerR k u v z c:=by unfold outerR;linarith
  have room (t : ℝ≥0) (ht : t∈times l
    r) : u+(t:ℝ)+reach k v z<outerR k u v z c := by unfold outerR;linarith [ht.2]
  rw [true_window_mass k c hc u v z _ _ hu.le hcut hshort hL hR (times l r) (times_meas
    ..) le_rfl room,
    neutral_dwell k c hc (0:ZMod 2) (times_meas ..) (fun t ht => Or.inr (hb.trans_lt ht.1))]
  have h := (exp_times_ceil (B0.trans hb) (r:=r)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hb))) _)
  rw [edge_calibration,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] at h
  have h' := mul_le_mul_right h ((2:ℝ≥0∞)⁻¹*(ENNReal.ofReal u*theta k u v z))
  unfold gain
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
  convert h' using 1 <;> ac_rfl
/-- Ratio `1+s/B` used in the geometric comparison bound. -/
def geoRatio (B s : ℝ) := 1+s/B
theorem geo_ranges {B s : ℝ} (hB : 0 < B) (hs : 0 < s) (hsB : s ≤ B) :
    let q:=geoRatio B s
    1<q ∧ q≤2 ∧ B*q=B+s ∧ B-s≤B/q ∧ B/q≤B ∧ B*q^2-B*q=s*q := by
  intro q
  have hp : 0<s/B:=div_pos hs hB
  have hq : 1<q:=by dsimp [q,geoRatio];linarith
  have q2 : q≤2:=by dsimp [q,geoRatio];linarith [(div_le_one hB).mpr hsB]
  have he : B*q=B+s:=by dsimp [q,geoRatio];field_simp
  have q0 : 0<q:=by linarith
  refine ⟨hq,q2,he,(le_div_iff₀ q0).mpr ?_,(div_le_iff₀ q0).mpr (by linarith),?_⟩
  · nlinarith only [he,mul_nonneg hs.le (sub_nonneg.mpr hq.le)]
  · linear_combination q*he
theorem geo_finish (B s Λ : ℝ) (hb : 0 < B) :
    Λ*B*(geoRatio B s-1)^2=Λ*s^2/B := by
  unfold geoRatio
  field_simp;ring
theorem third_window_signal (k c hc u v z s) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s)
    (hw : 4 * s < Real.log 2) (hB : 2 * s ≤ hi c) :
    let B := hi c;
    let q := geoRatio B s;
    let L := reach k v z;
    let R := outerR k u v z c
    let P := (idealFilm k c hc).map (readWindow id (-L) (L + R))
    P (windowTest k u v z L R (times (B / q) B)) = 0 ∧
      gain k u v z c * ENNReal.ofReal s ≤ P (windowTest k u v z L R (times B (B * q))) ∧
        P (windowTest k u v z L R (times (B * q) (B * q ^ 2))) ≤
            gain k u v z c * ENNReal.ofReal (4 * s) ∧
          u + B * q ^ 2 + L ≤ R := by
  intro B q L R P
  have B0 : 0 < B := by change 2 * s ≤ B at hB; linarith
  obtain ⟨hq, hq2, he, hl, hlb, hwidth⟩ :=
    geo_ranges B0 hs (by change 2 * s ≤ B at hB; linarith)
  have w2 : s * q ≤ 2 * s := by nlinarith only [mul_le_mul_of_nonneg_left hq2 hs.le]
  have cap : B * q ^ 2 < B + Real.log 2 := by linarith
  have cap' : B * q ^ 2 < hi c + Real.log 2 := cap
  have room : u + B * q ^ 2 + L ≤ R := by dsimp [L, R, outerR]; linarith
  obtain ⟨a, b⟩ := window_edge_evidence k c hc u v z s hu hv hcut hz hshort hs (by linarith)
  have e :
    windowTest k u v z L R (times (B / q) B) ⊆ windowTest k u v z L R (times (B - s) B) := by
    intro m hm
    change localMovie L R m ∈ directed k u v z L R (times (B / q) B) at hm
    rcases hm with ⟨col, rp, lw, rw', g⟩
    refine ⟨col, rp, lw, rw', ?_⟩
    intro i hi; have gi := g i hi
    obtain ⟨i, j⟩ := i; cases i
    · exact gi
    · by_cases j0 : j = 0
      · subst j
        change (_ < _ ∧ _ ≤ _) at gi ⊢; exact ⟨hl.trans_lt gi.1, gi.2⟩
      · simpa [gateCells, j0] using gi
  refine ⟨le_antisymm ((measure_mono e).trans (le_of_eq a)) bot_le, ?_, ?_, room⟩
  · rw [he]; exact b
  · have up :=
      window_after_upper k c hc u v z (B * q) (B * q ^ 2) hu hv hcut hz hshort
        (by change B ≤ B * q; linarith) cap'
    apply up.trans
    apply mul_le_mul_right (ENNReal.ofReal_le_ofReal _)
    linarith [show B * q ^ 2 - B * q = s * q from hwidth]
end A62U12.Ideal
