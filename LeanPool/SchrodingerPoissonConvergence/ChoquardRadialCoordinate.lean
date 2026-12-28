/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardMaximal
public import LeanPool.SchrodingerPoissonConvergence.ChoquardRadialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Recovering the physical radial equations from the log-radius flow -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology
noncomputable section

/-- Every earlier time is in the maximal shot's domain and has the
    original analytic data. This anchors the small-radius boundary. -/
theorem choquard_maximal_matches_origin (a M t₀ : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) {t : ℝ} (ht : t ≤ t₀) :
    t ∈ choquardReachable (choquardLogOrigin a t₀) t₀ ∧
      choquardMaximal (choquardLogOrigin a t₀) t₀ t = choquardLogOrigin a t := by
  let β := 2 * (2 * M ^ 2) ^ 2
  let D := {s : ℝ | β * (Real.exp s) ^ 2 < 1}
  have hOpen : IsOpen D := isOpen_lt
    (continuous_const.mul (Real.continuous_exp.pow 2)) continuous_const
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds h₀)
  let b := t₀ + δ / 2
  have hb : t₀ < b := by dsimp only [b]; linarith
  have hB : b ∈ D := by
    apply hsub
    change dist b t₀ < δ
    rw [Real.dist_eq, show b - t₀ = δ / 2 by dsimp only [b]; ring, abs_of_pos (by positivity)]
    linarith only [hδ]
  have hValid (s : ℝ) (hs : s ∈ Ioo (t - 1) b) : β * (Real.exp s) ^ 2 < 1 := by
    have he := Real.exp_le_exp.mpr hs.2.le
    have hβ : 0 ≤ β := by dsimp only [β]; positivity
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos s).le he 2) hβ).trans_lt hB
  let I : ChoquardShotInterval (choquardLogOrigin a t₀) t₀ :=
    ⟨t - 1, b, choquardLogOrigin a, ⟨by linarith only [ht], hb⟩, rfl,
      fun s hs => choquard_log_origin_solves a M s hM ha (hValid s hs)⟩
  have hI : t ∈ I.domain := ⟨by linarith, ht.trans_lt hb⟩
  exact ⟨mem_iUnion.mpr ⟨I, hI⟩, choquard_maximal_agrees I hI⟩

/-- Once initialized by the origin data, the radius coordinate of the
    whole maximal shot is exactly `exp t`. -/
theorem choquard_maximal_radius (a t₀ : ℝ) {t : ℝ}
    (ht : t ∈ choquardReachable (choquardLogOrigin a t₀) t₀) :
    (choquardMaximal (choquardLogOrigin a t₀) t₀ t).1 = Real.exp t := by
  let x := choquardLogOrigin a t₀
  let D := choquardReachable x t₀
  let g := choquardMaximal x t₀
  let f := fun s => (g s).1 * Real.exp (-s)
  have hD : Convex ℝ D := convex_iff_ordConnected.mpr (choquard_reachable_interval x t₀)
  have hFD (s : ℝ) (hs : s ∈ D) : HasDerivAt f 0 s := by
    have hR := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      (choquard_maximal_solves hs)
    change HasDerivAt (fun z => (g z).1) (choquardField (g s)).1 s at hR
    have hfR : (choquardField (g s)).1 = (g s).1 := by
      rcases g s with ⟨r, u, p, w, q⟩
      rfl
    rw [hfR] at hR
    have he : HasDerivAt (fun z => Real.exp (-z)) (-Real.exp (-s)) s := by
      change HasDerivAt (Real.exp ∘ fun z : ℝ => -z) (-Real.exp (-s)) s
      rw [← mul_neg_one (Real.exp (-s))]
      exact (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have h := hR.mul he
    have hz : (g s).1 * Real.exp (-s) + (g s).1 * (-Real.exp (-s)) = 0 := by ring
    exact hz ▸ h
  have hcont : ContinuousOn f D := fun s hs => (hFD s hs).continuousAt.continuousWithinAt
  have hf (s : ℝ) (hs : s ∈ interior D) : HasDerivWithinAt f 0 (interior D) s :=
    (hFD s (interior_subset hs)).hasDerivWithinAt
  have hmono : MonotoneOn f D := monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun _ => 0) hD hcont hf (fun _ _ => le_rfl)
  have hanti : AntitoneOn f D := antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun _ => 0) hD hcont hf (fun _ _ => le_rfl)
  have hInit : t₀ ∈ D := choquard_reachable_initial x t₀
  have hEq : f t = f t₀ := by
    rcases le_total t t₀ with h | h
    · exact le_antisymm (hmono ht hInit h) (hanti ht hInit h)
    · exact le_antisymm (hanti hInit ht h) (hmono hInit ht h)
  have h₀ : f t₀ = 1 := by
    dsimp only [f, g]
    rw [choquard_maximal_initial]
    change Real.exp t₀ * Real.exp (-t₀) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (-t)
  have hExp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply (mul_right_cancel₀ hpos.ne')
  exact (hEq.trans h₀).trans hExp.symm

private def ψProjection : ChoquardState →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))

private def pProjection : ChoquardState →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)))

private def wProjection : ChoquardState →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))))

private def qProjection : ChoquardState →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))))

/-- At positive radius the same trajectory satisfies the four
    radial rate equations used by the integral comparison. -/
theorem choquard_maximal_radial_rates (a t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (ht : Real.log r ∈ choquardReachable (choquardLogOrigin a t₀) t₀) :
    let g := choquardMaximal (choquardLogOrigin a t₀) t₀
    let u := fun s => (g (Real.log s)).2.1
    let w := fun s => (g (Real.log s)).2.2.2.1
    let p := fun s => s * (g (Real.log s)).2.2.1
    let q := fun s => s * (g (Real.log s)).2.2.2.2
    HasDerivAt u (p r / r ^ 2) r ∧ HasDerivAt w (q r / r ^ 2) r ∧
    HasDerivAt p (r ^ 2 * (w r - 1) * u r) r ∧ HasDerivAt q (r ^ 2 * (u r) ^ 2) r := by
  let g := choquardMaximal (choquardLogOrigin a t₀) t₀
  let z := g (Real.log r)
  have hrad : z.1 = r := (choquard_maximal_radius a t₀ ht).trans (Real.exp_log hr)
  have h := (choquard_maximal_solves ht).scomp r (Real.hasDerivAt_log hr.ne')
  have hU : HasDerivAt (fun s => (g (Real.log s)).2.1) (r⁻¹ * z.2.2.1) r :=
    ψProjection.hasFDerivAt.comp_hasDerivAt r h
  have hW : HasDerivAt (fun s => (g (Real.log s)).2.2.2.1) (r⁻¹ * z.2.2.2.2) r :=
    wProjection.hasFDerivAt.comp_hasDerivAt r h
  have hP : HasDerivAt (fun s => (g (Real.log s)).2.2.1)
      (r⁻¹ * (z.1 ^ 2 * (z.2.2.2.1 - 1) * z.2.1 - z.2.2.1)) r :=
    pProjection.hasFDerivAt.comp_hasDerivAt r h
  have hQ : HasDerivAt (fun s => (g (Real.log s)).2.2.2.2)
      (r⁻¹ * (z.1 ^ 2 * z.2.1 ^ 2 - z.2.2.2.2)) r :=
    qProjection.hasFDerivAt.comp_hasDerivAt r h
  have huEq : r⁻¹ * z.2.2.1 = r * z.2.2.1 / r ^ 2 := by field_simp [hr.ne']
  have hwEq : r⁻¹ * z.2.2.2.2 = r * z.2.2.2.2 / r ^ 2 := by field_simp [hr.ne']
  have hpEq : 1 * z.2.2.1 + r * (r⁻¹ * (z.1 ^ 2 * (z.2.2.2.1 - 1) * z.2.1 - z.2.2.1)) =
      r ^ 2 * (z.2.2.2.1 - 1) * z.2.1 := by
    rw [hrad]
    field_simp [hr.ne']
    ring
  have hqEq : 1 * z.2.2.2.2 + r * (r⁻¹ * (z.1 ^ 2 * z.2.1 ^ 2 - z.2.2.2.2)) = r ^ 2 * z.2.1 ^ 2 :=
    by
    rw [hrad]
    field_simp [hr.ne']
    ring
  exact ⟨huEq ▸ hU, hwEq ▸ hW, hpEq ▸ (hasDerivAt_id r).mul hP, hqEq ▸ (hasDerivAt_id r).mul hQ⟩

/-- Matter, potential, and the two radial fluxes of the initialized shot. -/
def choquardRadialPath (a t₀ r : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if r ≤ 0 then (a, 0, 0, 0) else
    let z := choquardMaximal (choquardLogOrigin a t₀) t₀ (Real.log r)
    (z.2.1, z.2.2.2.1, r * z.2.2.1, r * z.2.2.2.2)

private theorem radial_path_rates (a t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (ht : Real.log r ∈ choquardReachable (choquardLogOrigin a t₀) t₀) :
    let f := choquardRadialPath a t₀
    let u := fun s => (f s).1
    let w := fun s => (f s).2.1
    let p := fun s => (f s).2.2.1
    let q := fun s => (f s).2.2.2
    HasDerivAt u (p r / r ^ 2) r ∧ HasDerivAt w (q r / r ^ 2) r ∧
    HasDerivAt p (r ^ 2 * (w r - 1) * u r) r ∧ HasDerivAt q (r ^ 2 * (u r) ^ 2) r := by
  let g := choquardMaximal (choquardLogOrigin a t₀) t₀
  let G := fun s => ( (g (Real.log s)).2.1, (g (Real.log s)).2.2.2.1,
      s * (g (Real.log s)).2.2.1, s * (g (Real.log s)).2.2.2.2 )
  have heq (s : ℝ) (hs : 0 < s) : choquardRadialPath a t₀ s = G s := by
    rw [choquardRadialPath, ite_eq_right (not_le_of_gt hs)]
  have hev : choquardRadialPath a t₀ =ᶠ[𝓝 r] G := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact heq s hs
  have hUe : (fun s => (choquardRadialPath a t₀ s).1) =ᶠ[𝓝 r] (fun s => (G s).1) := by
    filter_upwards [hev] with s hs
    rw [hs]
  have hWe : (fun s => (choquardRadialPath a t₀ s).2.1) =ᶠ[𝓝 r] (fun s => (G s).2.1) := by
    filter_upwards [hev] with s hs
    rw [hs]
  have hPe : (fun s => (choquardRadialPath a t₀ s).2.2.1) =ᶠ[𝓝 r] (fun s => (G s).2.2.1) := by
    filter_upwards [hev] with s hs
    rw [hs]
  have hQe : (fun s => (choquardRadialPath a t₀ s).2.2.2) =ᶠ[𝓝 r] (fun s => (G s).2.2.2) := by
    filter_upwards [hev] with s hs
    rw [hs]
  obtain ⟨hu, hw, hp, hq⟩ := choquard_maximal_radial_rates a t₀ hr ht
  dsimp only
  rw [heq r hr]
  exact ⟨hu.congr_of_eventuallyEq hUe, hw.congr_of_eventuallyEq hWe,
    hp.congr_of_eventuallyEq hPe, hq.congr_of_eventuallyEq hQe⟩

private theorem radial_path_continuous_origin (a M t₀ R : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    ContinuousWithinAt (choquardRadialPath a t₀) (Icc 0 R) 0 := by
  let u := fun s => (choquardOriginSeries a s).1
  let w := fun s => (choquardOriginSeries a s).2
  let f := fun r => (u (r ^ 2), w (r ^ 2), r * (2 * r ^ 2 * deriv u (r ^ 2)),
    r * (2 * r ^ 2 * deriv w (r ^ 2)))
  have hSQ : ContinuousAt (fun r : ℝ => r ^ 2) 0 := (continuous_id.pow 2).continuousAt
  have hRad (g : ℝ → ℝ) (hg : ContinuousAt g 0) :
      ContinuousAt (fun r : ℝ => g (r ^ 2)) 0 := by
    have hAt : ContinuousAt g ((fun r : ℝ => r ^ 2) 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hg
    exact hAt.comp (f := fun r : ℝ => r ^ 2) (x := (0 : ℝ)) hSQ
  obtain ⟨hu, hw⟩ := choquard_origin_series_derivatives a M hM ha 0 (by simp)
  obtain ⟨hp, hq⟩ := choquard_origin_deriv_differentiable a M 0 hM ha (by simp)
  have hTime : ContinuousAt (fun r : ℝ => 2 * r ^ 2) 0 :=
    (continuous_const.mul (continuous_id.pow 2)).continuousAt
  have hc : ContinuousAt f 0 := by
    have hP' : ContinuousAt (fun r : ℝ => r * (2 * r ^ 2 * deriv u (r ^ 2))) 0 :=
      continuous_id.continuousAt.mul (hTime.mul (hRad (deriv u) hp.continuousAt))
    have hQ' : ContinuousAt (fun r : ℝ => r * (2 * r ^ 2 * deriv w (r ^ 2))) 0 :=
      continuous_id.continuousAt.mul (hTime.mul (hRad (deriv w) hq.continuousAt))
    exact (hRad u hu.continuousAt).prodMk
      ((hRad w hw.continuousAt).prodMk (hP'.prodMk hQ'))
  have hu₀ : u 0 = a := congrArg Prod.fst (choquard_origin_series_at_zero a)
  have hw₀ : w 0 = 0 := congrArg Prod.snd (choquard_origin_series_at_zero a)
  have heq₀ : choquardRadialPath a t₀ 0 = f 0 := by
    simp [choquardRadialPath, f, hu₀, hw₀]
  have heq : choquardRadialPath a t₀ =ᶠ[𝓝[Icc 0 R] (0 : ℝ)] f := by
    have hnear : ∀ᶠ r in 𝓝[Icc 0 R] (0 : ℝ), r < Real.exp t₀ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos t₀))
    filter_upwards [self_mem_nhdsWithin, hnear] with r hr hlt
    by_cases hzero : r = 0
    · subst r
      exact heq₀
    · have hr₀ : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hzero)
      have hlog : Real.log r ≤ t₀ := by
        rw [← Real.log_exp t₀]
        exact Real.log_le_log hr₀ hlt.le
      have hx := (choquard_maximal_matches_origin a M t₀ hM ha h₀ hlog).2
      rw [choquardRadialPath, ite_eq_right (not_le_of_gt hr₀), hx]
      dsimp only [choquardLogOrigin, f]
      rw [Real.exp_log hr₀]
  exact hc.continuousWithinAt.congr_of_eventuallyEq heq heq₀

/-- A reachable positive outer radius gives an actual segment with the
    regular origin data. Both comparison theorems therefore apply to
    this very maximal shot. -/
theorem choquard_maximal_radial_segment (a M t₀ R : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hR : Real.log R ∈ choquardReachable (choquardLogOrigin a t₀) t₀) :
    let f := choquardRadialPath a t₀
    ChoquardRadialSegment R (fun s => (f s).1) (fun s => (f s).2.1)
      (fun s => (f s).2.2.1) (fun s => (f s).2.2.2) := by
  let D := choquardReachable (choquardLogOrigin a t₀) t₀
  let f := choquardRadialPath a t₀
  have hdom (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) : Real.log r ∈ D := by
    rcases le_total (Real.log r) t₀ with h | h
    · exact (choquard_maximal_matches_origin a M t₀ hM ha h₀ h).1
    · exact (choquard_reachable_interval _ _).out (choquard_reachable_initial _ _) hR
        ⟨h, Real.log_le_log hr hrR⟩
  have hC : ContinuousOn f (Icc 0 R) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h]
      exact radial_path_continuous_origin a M t₀ R hM ha h₀
    · obtain ⟨hu, hw, hp, hq⟩ := radial_path_rates a t₀ h (hdom r h hr.2)
      exact (hu.continuousAt.prodMk
        (hw.continuousAt.prodMk (hp.continuousAt.prodMk hq.continuousAt))).continuousWithinAt
  refine {
    uContinuous := continuous_fst.comp_continuousOn hC
    wContinuous := (continuous_fst.comp continuous_snd).comp_continuousOn hC
    pContinuous := (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hC
    qContinuous := (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hC
    wZero := by simp [choquardRadialPath]
    pZero := by simp [choquardRadialPath]
    qZero := by simp [choquardRadialPath]
    uRate := fun r hr => (radial_path_rates a t₀ hr.1 (hdom r hr.1 hr.2.le)).1
    wRate := fun r hr => (radial_path_rates a t₀ hr.1 (hdom r hr.1 hr.2.le)).2.1
    pRate := fun r hr => (radial_path_rates a t₀ hr.1 (hdom r hr.1 hr.2.le)).2.2.1
    qRate := fun r hr => (radial_path_rates a t₀ hr.1 (hdom r hr.1 hr.2.le)).2.2.2
  }

end
end C19SchrodingerPoisson
