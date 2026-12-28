/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardSquaredRegularity

/-! # The exact shooting equations in squared radius -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology ContDiff
noncomputable section

private theorem squared_flux_equation (F p g : ℝ → ℝ)
    (hF : ∀ r > 0, HasDerivAt F (p r / r ^ 2) r)
    (hp : ∀ r > 0, HasDerivAt p (r ^ 2 * g r) r)
    (s : ℝ) (hs : 0 < s) :
    let U := fun t => F (Real.sqrt t)
    deriv U s = p (Real.sqrt s) / (2 * (Real.sqrt s) ^ 3) ∧
    4 * s * deriv (deriv U) s + 6 * deriv U s = g (Real.sqrt s) := by
  intro U
  have hFirst (t : ℝ) (ht : 0 < t) :
      deriv U t = p (Real.sqrt t) / (2 * (Real.sqrt t) ^ 3) := by
    have htR : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hh := (hF (Real.sqrt t) htR).comp t ((hasDerivAt_id t).sqrt ht.ne')
    calc
      deriv U t = (p (Real.sqrt t) / (Real.sqrt t) ^ 2) * (1 / (2 * Real.sqrt t)) := hh.deriv
      _ = _ := by field_simp [htR.ne']
  have heq : deriv U =ᶠ[𝓝 s] (fun t => p (Real.sqrt t) / (2 * (Real.sqrt t) ^ 3)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hFirst t ht
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hrSq : r ^ 2 = s := Real.sq_sqrt hs.le
  have hR := (hasDerivAt_id s).sqrt hs.ne'
  have hP := (hp r hr).comp s hR
  have hD := (hR.pow 3).const_mul 2
  have hh := hP.div hD (show 2 * r ^ 3 ≠ 0 by positivity)
  have hDeriv := hh.deriv
  have hAlg :
      deriv (fun t => p (Real.sqrt t) / (2 * (Real.sqrt t) ^ 3)) s =
        (r ^ 2 * g r * r - 3 * p r) / (4 * r ^ 5) := by
    convert hDeriv using 1
    · rfl
    · change (r ^ 2 * g r * r - 3 * p r) / (4 * r ^ 5) =
        ((r ^ 2 * g r * (1 / (2 * r))) * (2 * r ^ 3) - p r * (2 * (3 * r ^ 2 * (1 / (2 * r))))) /
          (2 * r ^ 3) ^ 2
      field_simp [hr.ne']
      ring
  refine ⟨hFirst s hs, ?_⟩
  rw [heq.deriv_eq, hAlg, hFirst s hs]
  change 4 * s * ((r ^ 2 * g r * r - 3 * p r) / (4 * r ^ 5)) + 6 * (p r / (2 * r ^ 3)) = g r
  rw [← hrSq]
  field_simp [hr.ne']
  ring

theorem choquard_squared_path_equations (a M t₀ : ℝ) (hM : 1 ≤ M)
    (ha : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    let U := fun s => (choquardSquaredPath a t₀ s).1
    let W := fun s => (choquardSquaredPath a t₀ s).2
    ∀ s ≥ 0,
      4 * s * deriv (deriv U) s + 6 * deriv U s = (W s - 1) * U s ∧
      4 * s * deriv (deriv W) s + 6 * deriv W s = (U s) ^ 2 := by
  intro U W s hs
  rcases eq_or_lt_of_le hs with h | hs
  · subst s
    have he := choquard_squared_path_matches_origin a M t₀ hM ha h₀
    have hu := he.fun_comp Prod.fst
    have hw := he.fun_comp Prod.snd
    change U =ᶠ[𝓝 0] (fun s => (choquardOriginSeries a s).1) at hu
    change W =ᶠ[𝓝 0] (fun s => (choquardOriginSeries a s).2) at hw
    rw [hu.deriv_eq, hw.deriv_eq, hu.deriv.deriv_eq, hw.deriv.deriv_eq, hu.eq_of_nhds,
      hw.eq_of_nhds]
    exact choquard_origin_shooting_equations a M 0 hM ha (by simp)
  · let f := choquardRadialPath a t₀
    let u := fun r => (f r).1
    let w := fun r => (f r).2.1
    let p := fun r => (f r).2.2.1
    let q := fun r => (f r).2.2.2
    have H (R : ℝ) : ChoquardRadialSegment R u w p q :=
      choquard_maximal_radial_segment a M t₀ R hM ha h₀ (hGlobal (Real.log R)).1
    have hu := squared_flux_equation u p (fun r => (w r - 1) * u r)
      (fun r hr => (H (r + 1)).uRate r ⟨hr, by linarith⟩)
      (fun r hr => by simpa only [mul_assoc] using (H (r + 1)).pRate r ⟨hr, by linarith⟩) s hs
    have hw := squared_flux_equation w q (fun r => (u r) ^ 2)
      (fun r hr => (H (r + 1)).wRate r ⟨hr, by linarith⟩)
      (fun r hr => (H (r + 1)).qRate r ⟨hr, by linarith⟩) s hs
    have huEq : U =ᶠ[𝓝 s] fun t => u (Real.sqrt t) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      change 0 < t at ht
      simp only [U, u, f, choquardSquaredPath, ite_eq_right ht.not_gt]
    have hwEq : W =ᶠ[𝓝 s] fun t => w (Real.sqrt t) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      change 0 < t at ht
      simp only [W, w, f, choquardSquaredPath, ite_eq_right ht.not_gt]
    rw [huEq.deriv_eq, hwEq.deriv_eq, huEq.deriv.deriv_eq, hwEq.deriv.deriv_eq,
      huEq.eq_of_nhds, hwEq.eq_of_nhds]
    exact ⟨hu.2, hw.2⟩

end
end C19SchrodingerPoisson
