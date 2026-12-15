/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! Reconstruction of a classical second derivative from symmetric second differences. -/

public section

open Filter Set
open scoped Topology Interval

namespace FPPCurvature

private theorem schwarz_tendsto_secondDiff {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (p : ℝ) :
    Tendsto (fun l : ℝ => (G (p + l) + G (p - l) - 2 * G p) / l ^ 2)
      (𝓝[>] 0) (𝓝 (iteratedDeriv 2 G p)) := by
  let d := iteratedDeriv 2 G p
  let P := taylorWithinEval G 2 univ p
  have hp (x : ℝ) : P x = G p + (x - p) * deriv G p + (x - p) ^ 2 * d / 2 := by
    dsimp only [P, d]
    rw [taylorWithinEval_succ G 1, taylorWithinEval_succ G 0, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_one, smul_eq_mul]
    ring
  have ht : Tendsto (fun x => (G x - P x) / (x - p) ^ 2) (𝓝 p) (𝓝 0) := by
    simpa only [nhdsWithin_univ] using
      (Real.taylor_tendsto (x₀ := p) convex_univ (mem_univ p) hG.contDiffOn)
  have hpplus : Tendsto (fun l : ℝ => p + l) (𝓝[>] 0) (𝓝 p) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun l : ℝ => p + l) (𝓝[>] 0) (𝓝 (p + 0)))
  have hpminus : Tendsto (fun l : ℝ => p - l) (𝓝[>] 0) (𝓝 p) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun l : ℝ => p - l) (𝓝[>] 0) (𝓝 (p - 0)))
  have hsum := ((ht.comp hpplus).add (ht.comp hpminus)).add_const d
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with l hl
  have hne : l ≠ 0 := ne_of_gt hl
  change (G (p + l) - P (p + l)) / (p + l - p) ^ 2 +
    (G (p - l) - P (p - l)) / (p - l - p) ^ 2 + d = _
  rw [hp, hp]
  have hplus : p + l - p = l := by ring
  have hminus : p - l - p = -l := by ring
  rw [hplus, hminus, neg_sq]
  field_simp
  ring

private theorem schwarz_nonpos_of_zero_secondDiff {v : ℝ → ℝ} {a b : ℝ}
    (hv : ContinuousOn v (Icc a b)) (hva : v a = 0) (hvb : v b = 0)
    (hlim : ∀ x ∈ Ioo a b, Tendsto (fun l : ℝ =>
      (v (x + l) + v (x - l) - 2 * v x) / l ^ 2) (𝓝[>] 0) (𝓝 0))
    {x : ℝ} (hx : x ∈ Icc a b) : v x ≤ 0 := by
  by_contra! hpos
  let ε := v x / (2 * ((x - a) * (b - x) + 1))
  have hprod : 0 ≤ (x - a) * (b - x) :=
    mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hden : 0 < 2 * ((x - a) * (b - x) + 1) := by linarith
  have hε : 0 < ε := div_pos hpos hden
  let w := fun y : ℝ => v y - ε * ((y - a) * (b - y))
  have hw : ContinuousOn w (Icc a b) := hv.sub (by fun_prop)
  have hwa : w a = 0 := by simp [w, hva]
  have hwb : w b = 0 := by simp [w, hvb]
  have hwx : 0 < w x := by
    change 0 < v x - ε * ((x - a) * (b - x))
    rw [sub_pos]
    calc
      _ < ε * (2 * ((x - a) * (b - x) + 1)) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = v x := div_mul_cancel₀ _ hden.ne'
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hw
  have hwy : 0 < w y := hwx.trans_le (hmax hx)
  have hy' : y ∈ Ioo a b := ⟨lt_of_le_of_ne hy.1 (by
    rintro rfl
    linarith), lt_of_le_of_ne hy.2 (by
    rintro rfl
    linarith)⟩
  have hsmall : ∀ᶠ l : ℝ in 𝓝[>] 0, l ∈ Ioo 0 (min (y - a) (b - y)) := by
    have H : Iio (min (y - a) (b - y)) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (lt_min (sub_pos.mpr hy'.1) (sub_pos.mpr hy'.2))
    filter_upwards [mem_nhdsWithin_of_mem_nhds H, self_mem_nhdsWithin] with l hl hpos'
    exact ⟨hpos', hl⟩
  have hlarge := (tendsto_order.mp (hlim y hy')).1 (-ε) (by linarith)
  obtain ⟨l, hl, hlarge⟩ := (hsmall.and hlarge).exists
  have hlpos : 0 < l := hl.1
  have hleft := (min_le_left (y - a) (b - y))
  have hright := (min_le_right (y - a) (b - y))
  have hplus : w (y + l) ≤ w y := hmax ⟨by linarith [hy.1], by linarith [hl.2]⟩
  have hminus : w (y - l) ≤ w y := hmax ⟨by linarith [hl.2], by linarith [hy.2]⟩
  have hlarge' := (lt_div_iff₀ (sq_pos_of_pos hlpos)).mp hlarge
  change v (y + l) - ε * (((y + l) - a) * (b - (y + l))) ≤
    v y - ε * ((y - a) * (b - y)) at hplus
  change v (y - l) - ε * (((y - l) - a) * (b - (y - l))) ≤
    v y - ε * ((y - a) * (b - y)) at hminus
  nlinarith [mul_pos hε (sq_pos_of_pos hlpos)]

private theorem schwarz_local {f a : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Icc u v)) (ha : ContinuousOn a (Icc u v))
    (hlim : ∀ p ∈ Icc u v, Tendsto (fun l : ℝ =>
      (f (p + l) + f (p - l) - 2 * f p) / l ^ 2) (𝓝[>] 0) (𝓝 (a p))) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ EqOn G f (Icc u v) ∧
      ∀ p ∈ Icc u v, iteratedDeriv 2 G p = a p := by
  let A := fun x => a (projIcc u v huv.le x)
  have hA : Continuous A := (continuousOn_iff_continuous_domRestrict.mp ha).comp
    (continuous_projIcc (a := u) (b := v) (h := huv.le))
  have hAeq : EqOn A a (Icc u v) := fun x hx => by
    rw [show A x = a (projIcc u v huv.le x) from rfl, projIcc_of_mem _ hx]
  let B := fun x : ℝ => ∫ t in u..x, A t
  have hB (x : ℝ) : HasDerivAt B (A x) x :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable _ _)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun x => (hB x).continuousAt
  let G := fun x : ℝ => ∫ t in u..x, B t
  have hG (x : ℝ) : HasDerivAt G (B x) x :=
    intervalIntegral.integral_hasDerivAt_right (hBc.intervalIntegrable _ _)
      hBc.aestronglyMeasurable.stronglyMeasurableAtFilter hBc.continuousAt
  let m := (f v - G v - (f u - G u)) / (v - u)
  let L := fun x : ℝ => f u - G u + m * (x - u)
  let H := fun x => G x + L x
  have hH (x : ℝ) : HasDerivAt H (B x + m) x := by
    simpa only [id_eq, mul_one, zero_add, H, L] using
      (hG x).fun_add ((hasDerivAt_const x (f u - G u)).fun_add
        (((hasDerivAt_id x).sub_const u).const_mul m))
  have hH' : deriv H = fun x => B x + m := funext fun x => (hH x).deriv
  have hD (x : ℝ) : HasDerivAt (deriv H) (A x) x := by
    rw [hH']
    exact (hB x).add_const m
  have hD' : deriv (deriv H) = A := funext fun x => (hD x).deriv
  have hHs : ContDiff ℝ 2 H := by
    refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun x => (hH x).differentiableAt, by simp, ?_⟩
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, ?_⟩
    rwa [hD']
  have hH'' : iteratedDeriv 2 H = A := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hD']
  refine ⟨H, hHs, ?_, fun x hx => by rw [hH'', hAeq hx]⟩
  let w := fun x => f x - H x
  have hw : ContinuousOn w (Icc u v) := hf.sub hHs.continuous.continuousOn
  have hwu : w u = 0 := by simp only [w, H, L, sub_self, mul_zero, add_zero]; ring
  have hwv : w v = 0 := by
    dsimp only [w, H, L, m]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne.symm)]
    ring
  have hwlim (x : ℝ) (hx : x ∈ Ioo u v) :
      Tendsto (fun l : ℝ => (w (x + l) + w (x - l) - 2 * w x) / l ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
    have hm := Ioo_subset_Icc_self hx
    have h := (hlim x hm).sub (schwarz_tendsto_secondDiff hHs x)
    rw [hH'', hAeq hm, sub_self] at h
    apply h.congr
    intro l
    dsimp only [w]
    rw [← sub_div]
    congr 1
    ring
  have hneg (x : ℝ) (hx : x ∈ Ioo u v) :
      Tendsto (fun l : ℝ =>
        (-w (x + l) + -w (x - l) - 2 * -w x) / l ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (hwlim x hx).neg
    rw [neg_zero] at h
    apply h.congr
    intro l
    rw [← neg_div]
    congr 1
    ring
  intro x hx
  have h₁ := schwarz_nonpos_of_zero_secondDiff hw hwu hwv hwlim hx
  have h₂ := schwarz_nonpos_of_zero_secondDiff (v := fun x => -w x) hw.neg
    (by rw [hwu, neg_zero]) (by rw [hwv, neg_zero]) hneg hx
  change f x - H x ≤ 0 at h₁
  change -(f x - H x) ≤ 0 at h₂
  linarith

/-- Uniform convergence of symmetric second differences on compact subintervals gives classical
twice continuous differentiability and identifies the second derivative (pl:3318–3320). -/
theorem contDiffOn_two_of_tendstoUniformlyOn_secondDiff {f a : ℝ → ℝ} {α β : ℝ}
    (hf : ContinuousOn f (Set.Ioo α β)) (ha : ContinuousOn a (Set.Ioo α β))
    (hlim : ∀ α' β' : ℝ, α < α' → β' < β →
      TendstoUniformlyOn (fun l p => (f (p + l) + f (p - l) - 2 * f p) / l ^ 2) a
        (𝓝[>] 0) (Set.Icc α' β')) :
    ContDiffOn ℝ 2 f (Set.Ioo α β) ∧
      ∀ p ∈ Set.Ioo α β, iteratedDerivWithin 2 f (Set.Ioo α β) p = a p := by
  have hlocal (p : ℝ) (hp : p ∈ Ioo α β) :
      ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ G =ᶠ[𝓝 p] f ∧ iteratedDeriv 2 G p = a p := by
    obtain ⟨u, hαu, hup⟩ := exists_between hp.1
    obtain ⟨v, hpv, hvβ⟩ := exists_between hp.2
    have hsub : Icc u v ⊆ Ioo α β := fun _ hx =>
      ⟨hαu.trans_le hx.1, hx.2.trans_lt hvβ⟩
    obtain ⟨G, hG, heq, hder⟩ := schwarz_local (hup.trans hpv) (hf.mono hsub) (ha.mono hsub)
      (fun p hp => (hlim u v hαu hvβ).tendsto_at hp)
    have hmem : Icc u v ∈ 𝓝 p := Icc_mem_nhds hup hpv
    refine ⟨G, hG, ?_, hder p ⟨hup.le, hpv.le⟩⟩
    filter_upwards [hmem] with x hx using heq hx
  have hcd (p : ℝ) (hp : p ∈ Ioo α β) : ContDiffAt ℝ 2 f p := by
    obtain ⟨G, hG, heq, _⟩ := hlocal p hp
    exact hG.contDiffAt.congr_of_eventuallyEq heq.symm
  refine ⟨fun p hp => (hcd p hp).contDiffWithinAt, fun p hp => ?_⟩
  obtain ⟨G, _, heq, hder⟩ := hlocal p hp
  rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn (hcd p hp)
    hp, ← (heq.iteratedDeriv_eq 2), hder]

end FPPCurvature
