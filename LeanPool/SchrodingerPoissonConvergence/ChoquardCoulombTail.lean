/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardExponentialTail

/-! # Bounded Poisson flux and the Coulomb tail of the selected shot -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology
noncomputable section

/-- The decaying matter source has bounded enclosed radial mass. Its
    potential approaches a finite value above one, and subtraction from
    this value gives a nonnegative exterior potential bounded by `C/r`. -/
theorem choquard_global_coulomb_bound (a M t₀ : ℝ) (ha₀ : 0 < a)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    ∃ W > 1, ∃ C > 0, ∃ R > 0,
      Tendsto (fun r => (choquardRadialPath a t₀ r).2.1) atTop (𝓝 W) ∧
        (∀ r ≥ R, 0 ≤ W - (choquardRadialPath a t₀ r).2.1 ∧
          W - (choquardRadialPath a t₀ r).2.1 ≤ C / r ∧
          (choquardRadialPath a t₀ r).2.2.2 ≤ C) := by
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  have H (L : ℝ) : ChoquardRadialSegment L u w p q :=
    choquard_maximal_radial_segment a M t₀ L hM haM h₀ (hGlobal (Real.log L)).1
  have hU (r : ℝ) (hr : 0 < r) : 0 < u r := by
    have hu := (hGlobal (Real.log r)).2.1
    change 0 < (choquardRadialPath a t₀ r).1
    simp only [choquardRadialPath, ite_eq_right (not_le_of_gt hr)]
    exact hu
  obtain ⟨R, hR, k, hk, hTail⟩ := choquard_global_exponential_tail a M t₀ ha₀ hM haM h₀ hGlobal
  let A := (R * u R) ^ 2
  let B := A / (2 * k)
  have hB : 0 < B := div_pos (sq_pos_of_pos (mul_pos hR (hU R hR))) (by positivity)
  have hBA : B * (2 * k) = A := div_mul_cancel₀ _ (by positivity)
  let C := q R + B
  have hC : 0 < C := add_pos_of_nonneg_of_pos ((H R).potential_flux_nonneg ⟨hR.le, le_rfl⟩) hB
  let Q := fun r => q r + B * Real.exp (-(2 * k) * (r - R))
  have hQDeriv (r : ℝ) (hr : 0 < r) :
      HasDerivAt Q (r ^ 2 * (u r) ^ 2 - A * Real.exp (-(2 * k) * (r - R))) r := by
    have hq := (H (r + 1)).qRate r ⟨hr, by linarith⟩
    have he := ((((hasDerivAt_id r).sub_const R).const_mul (-(2 * k))).exp).const_mul B
    apply (hq.add he).congr_deriv
    change r ^ 2 * (u r) ^ 2 + B * (Real.exp (-(2 * k) * (r - R)) * (-(2 * k) * 1)) = _
    rw [mul_one]
    calc
      _ = r ^ 2 * (u r) ^ 2 - (B * (2 * k)) * Real.exp (-(2 * k) * (r - R)) := by ring
      _ = _ := by rw [hBA]
  have hQAnti : AntitoneOn Q (Ici R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r => r ^ 2 * (u r) ^ 2 - A * Real.exp (-(2 * k) * (r - R))) (convex_Ici R)
    · exact fun r hr => (hQDeriv r (hR.trans_le hr)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hQDeriv r (hR.trans hr)).hasDerivWithinAt
    · rw [interior_Ici]
      intro r hr
      apply sub_nonpos.mpr
      have h := pow_le_pow_left₀ (mul_nonneg (hR.trans hr).le (hU r (hR.trans hr)).le)
        (hTail r hr.le) 2
      change (r * u r) ^ 2 ≤ (R * u R * Real.exp (-k * (r - R))) ^ 2 at h
      rw [mul_pow, mul_pow, pow_two (Real.exp _), ← Real.exp_add] at h
      have he : -k * (r - R) + -k * (r - R) = -(2 * k) * (r - R) := by ring
      rwa [he] at h
  have hQ (r : ℝ) (hr : R ≤ r) : q r ≤ C := by
    have h := hQAnti (mem_Ici.mpr (le_refl R)) hr hr
    have h0 : Q R = C := by simp [Q, C]
    rw [h0] at h
    exact (le_add_of_nonneg_right (mul_nonneg hB.le (Real.exp_pos _).le)).trans h
  let G := fun r => w r + C / r
  have hGDeriv (r : ℝ) (hr : 0 < r) : HasDerivAt G ((q r - C) / r ^ 2) r := by
    have hw := (H (r + 1)).wRate r ⟨hr, by linarith⟩
    have hd := (hasDerivAt_const r C).div (hasDerivAt_id r) hr.ne'
    apply (hw.add hd).congr_deriv
    change q r / r ^ 2 + (0 * r - C * 1) / r ^ 2 = _
    ring
  have hGAnti : AntitoneOn G (Ici R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r => (q r - C) / r ^ 2) (convex_Ici R)
    · exact fun r hr => (hGDeriv r (hR.trans_le hr)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hGDeriv r (hR.trans hr)).hasDerivWithinAt
    · rw [interior_Ici]
      exact fun r hr => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hQ r hr.le)) (sq_nonneg r)
  have hUpper (r s : ℝ) (hr : R ≤ r) (hrs : r ≤ s) : w s ≤ G r := by
    have hs := hr.trans hrs
    have h := hGAnti hr hs hrs
    exact (le_add_of_nonneg_right (div_nonneg hC.le (hR.trans_le hs).le)).trans h
  have hWmon (r s : ℝ) (hr : R ≤ r) (hrs : r ≤ s) : w r ≤ w s :=
    (H s).potential_monotone ⟨hR.le.trans hr, hrs⟩ ⟨hR.le.trans (hr.trans hrs), le_rfl⟩ hrs
  let S := w '' Ici R
  have hS : S.Nonempty := ⟨w R, ⟨R, mem_Ici.mpr (le_refl R), rfl⟩⟩
  have hSB : BddAbove S := ⟨G R, by
    rintro _ ⟨s, hs, rfl⟩
    exact hUpper R s le_rfl hs⟩
  let W := sSup S
  have hWlo (r : ℝ) (hr : R ≤ r) : w r ≤ W := le_csSup hSB ⟨r, hr, rfl⟩
  have hWhi (r : ℝ) (hr : R ≤ r) : W ≤ G r := by
    refine csSup_le hS ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total r s with hrs | hsr
    · exact hUpper r s hr hrs
    · exact (hWmon s r hs hsr).trans (le_add_of_nonneg_right (div_nonneg hC.le (hR.trans_le hr).le))
  obtain ⟨R', hR', γ, hγ, hGap⟩ := choquard_global_eventual_potential_gap a M t₀ ha₀ hM haM h₀
    hGlobal
  have hW₁ : 1 < W := by
    have h := (hGap (max R R') (le_max_right R R')).trans (hWlo (max R R') (le_max_left R R'))
    linarith only [h, hγ]
  have hBound (r : ℝ) (hr : R ≤ r) : 0 ≤ W - w r ∧ W - w r ≤ C / r := by
    exact ⟨sub_nonneg.mpr (hWlo r hr), by linarith only [hWhi r hr]⟩
  refine ⟨W, hW₁, C, hC, R, hR, ?_, fun r hr => ⟨(hBound r hr).1, (hBound r hr).2, hQ r hr⟩⟩
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  let L := max R (2 * C / ε)
  refine eventually_atTop.2 ⟨L, fun r hr => ?_⟩
  have hrR := (le_max_left R (2 * C / ε)).trans hr
  have hr₀ := hR.trans_le hrR
  have hrε := (le_max_right R (2 * C / ε)).trans hr
  have hd : C / r < ε := by
    apply (div_lt_iff₀ hr₀).2
    have hm := (div_le_iff₀ hε).1 hrε
    nlinarith only [hm, hC]
  change dist (w r) W < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hWlo r hrR))]
  linarith only [(hBound r hrR).2, hd]

/-- A single selected, nonzero radial profile has both quantitative tails,
    and satisfies the regular shooting equations on every finite interval. -/
theorem choquard_exists_localized_radial_profile :
    ∃ a > 0, ∃ t₀ : ℝ,
      let f := choquardRadialPath a t₀
      (∀ L : ℝ, ChoquardRadialSegment L (fun r => (f r).1) (fun r => (f r).2.1)
        (fun r => (f r).2.2.1) (fun r => (f r).2.2.2)) ∧
      (f 0).1 = a ∧
      (∀ t : ℝ, choquardShotDecreasing a t₀ t) ∧
      (∃ R > 0, ∃ k > 0, ∀ r ≥ R,
        r * (f r).1 ≤ (R * (f R).1) * Real.exp (-k * (r - R))) ∧
      (∃ W > 1, ∃ C > 0, ∃ R > 0,
        Tendsto (fun r => (f r).2.1) atTop (𝓝 W) ∧
          (∀ r ≥ R, 0 ≤ W - (f r).2.1 ∧ W - (f r).2.1 ≤ C / r ∧ (f r).2.2.2 ≤ C)) := by
  obtain ⟨a, ha, t₀, h₀, hG⟩ := choquard_exists_global_decreasing
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha.1
  have haM : |a| ≤ (501 : ℝ) := by rw [abs_of_pos ha₀]; exact ha.2
  refine ⟨a, ha₀, t₀, ?_, ?_, hG, ?_, ?_⟩
  · exact fun L => choquard_maximal_radial_segment a 501 t₀ L (by norm_num)
      haM h₀ (hG (Real.log L)).1
  · simp [choquardRadialPath]
  · exact choquard_global_exponential_tail a 501 t₀ ha₀ (by norm_num) haM h₀ hG
  · exact choquard_global_coulomb_bound a 501 t₀ ha₀ (by norm_num) haM h₀ hG

end
end C19SchrodingerPoisson
