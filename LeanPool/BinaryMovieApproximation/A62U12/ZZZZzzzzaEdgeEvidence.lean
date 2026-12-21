/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzWindowSignal

/-! An actual zero-to-linear signal on adjacent bins in the original fixed
movie. Event-TV stability here has coefficient one on *each* test. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Family A62U12.Bridge A62U12.Accuracy MeasureTheory Set Real
open scoped ENNReal NNReal
theorem clock_times {l r : ℝ} (hl : 0 ≤ l) : clockVol (times l r) = ENNReal.ofReal (r - l) := by
  rw [clockVol, Measure.map_apply (by fun_prop) (times_meas ..), posVol,
    Measure.restrict_apply ((times_meas l r).preimage (by fun_prop))]
  have eq : Real.toNNReal ⁻¹' times l r ∩ Ioi (0 : ℝ) = Ioc l r := by
    ext t; constructor
    · rintro ⟨⟨a, b⟩, h⟩; simpa [Real.coe_toNNReal _ h.le] using And.intro a b
    · intro h; have pos := hl.trans_lt h.1
      refine ⟨?_, pos⟩; change l < (t.toNNReal : ℝ) ∧ (t.toNNReal : ℝ) ≤ r
      simpa [Real.coe_toNNReal _ pos.le] using h
  rw [eq, Real.volume_Ioc]
theorem exp_times_floor {l r : ℝ} (hl : 0 ≤ l) :
    ENNReal.ofReal (exp (-r))*ENNReal.ofReal (r-l)≤expLaw (times l r) := by
  rw [expLaw,withDensity_apply _ (times_meas ..),←clock_times hl,←setLIntegral_const]
  apply setLIntegral_mono' (times_meas ..);intro t ht;apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (neg_le_neg ht.2)
theorem theta_pos (k : ℕ) {u v z : ℝ} (hu : 0 ≤ u) (hv : u < v) (hz : 0 < z) : 0<theta k u v z := by
  have h {a b : ℝ} (h0 : 0≤a) (h1 : a<b) : 0<expLaw (times a b) :=
    (pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne')).trans_le (exp_times_floor h0)
  exact pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (h hu hv).ne') (pow_ne_zero _
    (h le_rfl hz).ne'))
/-- Explicit lower mass furnished by the guard, flank probability and central exponential
region. -/
def gain (k : ℕ) (u v z c : ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)⁻¹ * (ENNReal.ofReal u * (theta k u v z * ENNReal.ofReal (exp (-(hi c+log 2)))))
theorem gain_pos (k : ℕ) {u v z c : ℝ} (hu : 0 < u) (hv : u < v) (hz : 0 < z) :
    0<gain k u v z c := by
  unfold gain
  apply pos_iff_ne_zero.mpr
  exact mul_ne_zero (by norm_num)
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hu).ne'
      (mul_ne_zero (theta_pos k hu.le hv hz).ne' (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'))
/-- Right observation extent required for the flank, guard and central-duration tests. -/
def outerR (k : ℕ) (u v z c : ℝ) := reach k v z+u+hi c+log 2
theorem window_edge_evidence (k c hc u v z s) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold
    (2 ^ (k + 1)) 1) (hz : 0 < z)
    (hshort : z ≤ lo c) (hs : 0 < s) (hsw : s < log 2) :
    let L := reach k v z;let R := outerR k u v z c
    let P := (idealFilm k c hc).map (A62U12.Path.readWindow id (-L) (L+R))
    P (windowTest k u v z L R (times (hi c-s) (hi c)))=0 ∧
    gain k u v z c*ENNReal.ofReal s≤P (windowTest k u v z L R (times (hi c) (hi c+s))) := by
  dsimp only
  have vp := hu.trans hv
  have hL : 0≤reach k v z := by unfold reach;positivity
  have hc0 : 0≤c := (log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have hw := log_pos (by norm_num : (1:ℝ)<2)
  have hb : 0≤hi c := by unfold hi;linarith
  have hR : 0≤outerR k u v z c := by unfold outerR;linarith
  have room (t : ℝ≥0) (ht : (t:ℝ)≤hi
    c+s) : u+(t:ℝ)+reach k v z<outerR k u v z c := by unfold outerR;linarith
  have a := true_window_mass k c hc u v z _ _ hu.le hcut hshort hL hR (times (hi c-s)
    (hi c)) (times_meas ..) le_rfl
    (fun t ht => room t (by linarith [ht.2]))
  have b := true_window_mass k c hc u v z _ _ hu.le hcut hshort hL hR (times (hi c)
    (hi c+s)) (times_meas ..) le_rfl
    (fun t ht => room t ht.2)
  rw [a,b,depleted_dwell k c hc (times_meas ..) (fun t ht =>
    ⟨by unfold hi at ht;linarith [ht.1],ht.2⟩),
    neutral_dwell k c hc (0:ZMod 2) (times_meas ..) (fun t ht => Or.inr ht.1)]
  simp only [mul_zero,true_and]
  unfold gain;rw [mul_assoc,mul_assoc,mul_assoc]
  gcongr
  have f := exp_times_floor (r:=hi c+s) hb
  rw [add_sub_cancel_left] at f
  apply le_trans _ f;gcongr
theorem ordinary_tv_evidence (k c hc u v z s) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold
    (2 ^ (k + 1)) 1) (hz : 0 < z)
    (hshort : z ≤ lo c) (hs : 0 < s) (hsw : s < log 2) :
    let L := reach k v z;let R := outerR k u v z c
    let P := (idealFilm k c hc).map (A62U12.Path.readWindow id (-L) (L+R))
    ∀ (Q : Measure (Icc 0 (L+R)→Bool)) ε,eventTV P Q≤ε →
    Q (windowTest k u v z L R (times (hi c-s) (hi c)))≤ε ∧
      gain k u v z c*ENNReal.ofReal s≤Q (windowTest k u v z L R (times (hi c) (hi c+s)))+ε := by
  intro L R P Q ε tv
  obtain ⟨a,b⟩ := window_edge_evidence k c hc u v z s hu hv hcut hz hshort hs hsw
  have ea := ((eventTV_le _ _ _).mp tv _ (windowTest_meas k u v z L R (times_meas (hi c-s)
    (hi c)))).2
  rw [show P _=0 from a,zero_add] at ea
  exact ⟨ea,b.trans (((eventTV_le _ _ _).mp tv _ (windowTest_meas k u v z L R (times_meas (hi c)
    (hi c+s)))).1)⟩
end A62U12.Ideal
