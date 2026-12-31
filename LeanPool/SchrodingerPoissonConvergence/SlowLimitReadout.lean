/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingReference
public import LeanPool.SchrodingerPoissonConvergence.SlowSpatialBudget

/-! # Defect and readout scales for a nonvanishing standing envelope -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Stage1Native.SharedAction
noncomputable section

/-- A sixth-order spatial residual with a common decay envelope gives the
    required square-sum bound at every reference layer, all at once. -/
theorem standing_slow_defects (h k delta C : ℝ) (hh : h ≠ 0) (hd : 0 < delta) (hC : 0 ≤ C)
    (w : ℂ) (hw : ‖w‖ = 1) (htrace : w + star w = 2 - (h : ℂ) ^ 2 * (k : ℂ)) (p c : Profile
      CubicSite)
    (hp : ∀ i, ‖standingMatterResidual k p c i‖ ^ 2 ≤ C ^ 2 * delta ^ 24 * slowSquaredEnvelope
      (delta ^ 2) i)
    (hc : ∀ i, ‖standingRegulatorResidual p c i‖ ^ 2 ≤ C ^ 2 * delta ^ 24 * slowSquaredEnvelope
      (delta ^ 2) i) :
    ∀ n, SpatialBound 2 (fun i => matterStepDefect h (standingReference w p c) n i / (h : ℂ) ^ 2)
      (3 * C * delta ^ 9) ∧
    SpatialBound 2 (fun i => regulatorStepDefect h (standingReference w p c) n i / (h : ℂ) ^ 2) (3
      * C * delta ^ 9) :=
  standing_defect_budget h k hh w hw htrace p c
    (normalized_defect_l2_of_decay delta C hd hC _ hp) (normalized_defect_l2_of_decay delta C hd
      hC _ hc)

/-- Read both errors in the weak-field units without amplifying a site by
    the lattice volume. The two l⁶ bounds are enough for uniform control. -/
theorem scaled_pair_error_of_links (h delta C : ℝ) (hd : 0 < delta) (hC : 0 ≤ C)
    (z : ℂ) (live ref : History) (N : ℕ) (hinit : live 0 = ref 0)
    (hlinks : ∀ n ≤ N, IncomingEnergyBounds h (delta ^ 2) z
      (fun j i => (live j).1 i - (ref j).1 i) (fun j i => (live j).2 i - (ref j).2 i) n (C * delta
        ^ 5)) :
    ∀ n ≤ N + 1, ∀ i,
      ‖((live n).1 i - (ref n).1 i) / (delta : ℂ) ^ 4‖ ≤ 15 * C * delta ∧
      ‖((live n).2 i - (ref n).2 i) / (delta : ℂ) ^ 4‖ ≤ 15 * C * delta := by
  intro n hn i
  have hscale : ∀ x : ℂ, ‖x‖ ≤ 15 * (C * delta ^ 5) → ‖x / (delta : ℂ) ^ 4‖ ≤ 15 * C * delta := by
    intro x hx
    rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hd]
    apply (div_le_iff₀ (pow_pos hd 4)).mpr
    exact hx.trans_eq (by ring)
  cases n with
  | zero => simp only [hinit, sub_self, zero_div, norm_zero]; exact ⟨by positivity, by positivity⟩
  | succ n =>
    have h := hlinks n (Nat.le_of_succ_le_succ hn)
    exact ⟨hscale _ (h.matterSixth.site_le (by decide) i), hscale _ (h.regulatorSixth.site_le (by
      decide) i)⟩

/-- If the natural-scale bounds persist, the scaled live profiles converge
    uniformly over every lattice site and the whole specified time window.
    The number of links is arbitrary and can grow as the slow tick shrinks. -/
theorem uniform_slow_readout_of_links (h : ℝ → ℝ) (z : ℝ → ℂ) (live ref : ℝ → History)
    (N : ℝ → ℕ) {C limit : ℝ} (hC : 0 ≤ C) (hlimit : 0 < limit)
    (hinit : ∀ delta, 0 < delta → delta ≤ limit → live delta 0 = ref delta 0)
    (hlinks : ∀ delta, 0 < delta → delta ≤ limit → ∀ n ≤ N delta, IncomingEnergyBounds (h delta)
      (delta ^ 2) (z delta) (fun j i => (live delta j).1 i - (ref delta j).1 i)
      (fun j i => (live delta j).2 i - (ref delta j).2 i) n (C * delta ^ 5)) :
    ∀ tolerance > 0, ∃ cutoff > 0, ∀ delta, 0 < delta → delta ≤ cutoff → ∀ n ≤ N delta + 1, ∀ i,
      ‖((live delta n).1 i - (ref delta n).1 i) / (delta : ℂ) ^ 4‖ ≤ tolerance ∧
      ‖((live delta n).2 i - (ref delta n).2 i) / (delta : ℂ) ^ 4‖ ≤ tolerance := by
  intro tolerance ht
  let cutoff := min limit (tolerance / (15 * C + 1))
  refine ⟨cutoff, lt_min hlimit (div_pos ht (by positivity)), ?_⟩
  intro delta hd hdmax n hn i
  have hdl : delta ≤ limit := hdmax.trans (min_le_left _ _)
  have hcap : 15 * C * delta ≤ tolerance := by
    have hbound := (le_div_iff₀ (show 0 < 15 * C + 1 by positivity)).mp (hdmax.trans (min_le_right
      _ _))
    nlinarith only [hbound, hd]
  obtain ⟨hp, hc⟩ := scaled_pair_error_of_links (h delta) delta C hd hC (z delta) (live delta)
    (ref delta) (N delta) (hinit delta hd hdl) (hlinks delta hd hdl) n hn i
  exact ⟨hp.trans hcap, hc.trans hcap⟩

/-- A fixed amplification over a finite slow horizon is compatible with
    the weak-field bound. Only the mesh is refined. The comparison profile
    and its amplitude in scaled units remain fixed. -/
theorem small_mesh_absorbs_amplification (C gain : ℝ) (hC : 0 < C) (hg : 0 < gain) :
    ∃ cutoff > 0, ∀ delta, 0 < delta → delta ≤ cutoff →
      C * delta ^ 5 * gain ≤ (delta ^ 2) ^ 2 / 2000000 := by
  let cutoff := 1 / (2000000 * C * gain)
  have hden : 0 < 2000000 * C * gain := by positivity
  refine ⟨cutoff, div_pos zero_lt_one hden, fun delta hd ht => ?_⟩
  have hl := (le_div_iff₀ hden).mp ht
  have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ delta ^ 4 by positivity)
  nlinarith only [hm]

/-- A lower bound on the scaled live matter at a site with nonzero target
    amplitude. It follows from the absolute approximation error. -/
theorem standing_live_nonvanishing_bound (delta err : ℝ) (hd : 0 < delta) (w : ℂ) (hw : ‖w‖ = 1)
    (A c : Profile CubicSite) (live : History) (n : ℕ) (i : CubicSite)
    (herror : ‖((live n).1 i - (standingReference w (matter (delta ^ 4) A) c n).1 i) / (delta : ℂ)
      ^ 4‖ ≤ err) :
    ‖A i‖ - err ≤ ‖(live n).1 i / (delta : ℂ) ^ 4‖ := by
  let ref := standingReference w (matter (delta ^ 4) A) c
  have hpow : (delta ^ 2) ^ 2 = delta ^ 4 := by ring
  have hnC : ((delta ^ 2 : ℝ) : ℂ) ^ 2 = (delta : ℂ) ^ 4 := by push_cast; ring
  have href : ‖(ref n).1 i / (delta : ℂ) ^ 4‖ = ‖A i‖ := by
    simpa only [hpow, hnC] using standing_scaled_matter_norm (delta ^ 2) (pow_ne_zero 2 hd.ne') w
      hw A c n i
  have h := (le_abs_self _).trans (abs_norm_sub_norm_le
    ((ref n).1 i / (delta : ℂ) ^ 4) ((live n).1 i / (delta : ℂ) ^ 4))
  rw [href, norm_sub_rev, ← sub_div] at h
  change ‖((live n).1 i - (ref n).1 i) / (delta : ℂ) ^ 4‖ ≤ err at herror
  linarith only [h, herror]

end
end C19SchrodingerPoisson
