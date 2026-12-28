/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardPotentialGap

/-! # Exponential exterior bound for the normalized radial ground state -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology
noncomputable section

/-- For the globally decreasing shot the positive exterior potential gap
    bounds the rescaled matter profile `r * u(r)` by a decaying exponential. -/
theorem choquard_global_exponential_tail (a M t₀ : ℝ) (ha₀ : 0 < a)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    ∃ R > 0, ∃ k > 0, ∀ r ≥ R,
      r * (choquardRadialPath a t₀ r).1 ≤
        (R * (choquardRadialPath a t₀ R).1) * Real.exp (-k * (r - R)) := by
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  let y := fun r => r * u r
  let v := fun r => u r + p r / r
  have H (L : ℝ) : ChoquardRadialSegment L u w p q :=
    choquard_maximal_radial_segment a M t₀ L hM haM h₀ (hGlobal (Real.log L)).1
  have hSign (r : ℝ) (hr : 0 < r) : 0 < u r ∧ p r < 0 := by
    obtain ⟨_, hu, hp⟩ := hGlobal (Real.log r)
    change 0 < (choquardRadialPath a t₀ r).1 ∧ (choquardRadialPath a t₀ r).2.2.1 < 0
    simp only [choquardRadialPath, ite_eq_right (not_le_of_gt hr)]
    exact ⟨hu, mul_neg_of_pos_of_neg hr hp⟩
  have hU (r : ℝ) (hr : 0 < r) : u r ≤ a := by
    have hAnti := antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => p s / s ^ 2)
      (convex_Icc (0 : ℝ) r) (H r).uContinuous
      (by rw [interior_Icc]; exact fun s hs => ((H r).uRate s hs).hasDerivWithinAt)
      (by
        rw [interior_Icc]
        exact fun s hs => div_nonpos_of_nonpos_of_nonneg (hSign s hs.1).2.le (sq_nonneg s))
    have h := hAnti ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
    simpa [u, f, choquardRadialPath] using h
  obtain ⟨R, hR, γ, hγ, hGap⟩ := choquard_global_eventual_potential_gap a M t₀ ha₀ hM haM h₀ hGlobal
  let k := Real.sqrt γ
  have hk : 0 < k := Real.sqrt_pos.2 hγ
  have hk₂ : k ^ 2 = γ := Real.sq_sqrt hγ.le
  have hRates (r : ℝ) (hr : 0 < r) :
      HasDerivAt y (v r) r ∧ HasDerivAt v ((w r - 1) * y r) r := by
    have hu := (H (r + 1)).uRate r ⟨hr, by linarith⟩
    have hp := (H (r + 1)).pRate r ⟨hr, by linarith⟩
    constructor
    · apply ((hasDerivAt_id r).mul hu).congr_deriv
      change 1 * u r + r * (p r / r ^ 2) = u r + p r / r
      field_simp [hr.ne']
    · have h := hu.add (hp.div (hasDerivAt_id r) hr.ne')
      apply h.congr_deriv
      change p r / r ^ 2 + (r ^ 2 * (w r - 1) * u r * r - p r * 1) / r ^ 2 =
        (w r - 1) * (r * u r)
      field_simp [hr.ne']
      ring
  let E := fun r => Real.exp (-k * r) * (v r + k * y r)
  have hEDeriv (r : ℝ) (hr : 0 < r) :
      HasDerivAt E (Real.exp (-k * r) * ((w r - 1) - k ^ 2) * y r) r := by
    have hExp := ((hasDerivAt_id r).const_mul (-k)).exp
    have h := hExp.mul ((hRates r hr).2.add ((hRates r hr).1.const_mul k))
    apply h.congr_deriv
    simp only [id_eq, mul_one, Pi.add_apply]
    ring
  have hEMono : MonotoneOn E (Ici R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun r => Real.exp (-k * r) * ((w r - 1) - k ^ 2) * y r) (convex_Ici R)
    · exact fun r hr => (hEDeriv r (hR.trans_le hr)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hEDeriv r (hR.trans hr)).hasDerivWithinAt
    · rw [interior_Ici]
      intro r hr
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by rw [hk₂]; linarith only [hGap r hr.le]))
        (mul_nonneg (hR.trans hr).le (hSign r (hR.trans hr)).1.le)
  have hVanishing :
      Tendsto (fun r : ℝ => a * (Real.exp (-k * r) + (k * r) * Real.exp (-k * r))) atTop (𝓝 0) := by
    have hScale : Tendsto (fun r : ℝ => k * r) atTop atTop :=
      tendsto_id.const_mul_atTop hk
    have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
    have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hScale
    simpa only [Function.comp_apply, pow_one, zero_add, mul_zero, neg_mul] using (h₁.add
      h₂).const_mul a
  have hSlope (r : ℝ) (hr : R ≤ r) : v r + k * y r ≤ 0 := by
    have hLimit : E r ≤ 0 := ge_of_tendsto hVanishing (eventually_atTop.2 ⟨r, fun s hs => by
      have hsR := hr.trans hs
      have hs₀ := hR.trans_le hsR
      have hu := hU s hs₀
      have hv : v s ≤ a := by
        dsimp only [v]
        linarith only [hu, div_nonpos_of_nonpos_of_nonneg (hSign s hs₀).2.le hs₀.le]
      have hY : k * y s ≤ (k * s) * a := by
        dsimp only [y]
        linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hk.le hs₀.le)]
      calc
        E r ≤ E s := hEMono hr hsR hs
        _ ≤ Real.exp (-k * s) * (a + (k * s) * a) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hv hY) (Real.exp_pos _).le
        _ = a * (Real.exp (-k * s) + (k * s) * Real.exp (-k * s)) := by ring⟩)
    exact nonpos_of_mul_nonpos_right hLimit (Real.exp_pos _)
  let F := fun r => Real.exp (k * r) * y r
  have hF (r : ℝ) (hr : 0 < r) :
      HasDerivAt F (Real.exp (k * r) * (v r + k * y r)) r := by
    have h := (((hasDerivAt_id r).const_mul k).exp).mul (hRates r hr).1
    apply h.congr_deriv
    simp only [id_eq, mul_one]
    ring
  have hFAnti : AntitoneOn F (Ici R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r => Real.exp (k * r) * (v r + k * y r)) (convex_Ici R)
    · exact fun r hr => (hF r (hR.trans_le hr)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hF r (hR.trans hr)).hasDerivWithinAt
    · rw [interior_Ici]
      exact fun r hr => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hSlope r hr.le)
  refine ⟨R, hR, k, hk, fun r hr => ?_⟩
  have h := hFAnti (mem_Ici.mpr (le_refl R)) hr hr
  change Real.exp (k * r) * y r ≤ Real.exp (k * R) * y R at h
  change y r ≤ y R * Real.exp (-k * (r - R))
  calc
    y r ≤ Real.exp (k * R) * y R / Real.exp (k * r) := by
      apply (le_div_iff₀ (Real.exp_pos (k * r))).mpr
      rwa [mul_comm (y r)]
    _ = y R * Real.exp (-k * (r - R)) := by
      rw [mul_comm (Real.exp (k * R)), mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring

end
end C19SchrodingerPoisson
