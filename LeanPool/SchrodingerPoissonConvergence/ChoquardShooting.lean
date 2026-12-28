/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardOriginSeries
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Continuation of the three-dimensional radial Choquard shot

At positive radius set `t = log r`. The state is
`(r,u,r u',w,r w')`, with the primes in this tuple taken in radius.
The first-order time equation is polynomial. This lets the Mathlib
local-flow theorem apply without a singular coefficient. The initial
data for a shot still come from the regular series in `s = r²`.
-/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter Metric
open scoped Topology
noncomputable section

/-- Radius, matter, its logarithmic rate, potential, and its logarithmic rate. -/
abbrev ChoquardState := ℝ × ℝ × ℝ × ℝ × ℝ

/-- State derivative in logarithmic radius `t = log r`. -/
def choquardField (x : ChoquardState) : ChoquardState :=
  let ⟨r, u, p, w, q⟩ := x
  (r, p, r ^ 2 * (w - 1) * u - p, q, r ^ 2 * u ^ 2 - q)

theorem choquard_field_smooth : ContDiff ℝ 1 choquardField := by
  change ContDiff ℝ 1 (fun x : ChoquardState =>
    (x.1, x.2.2.1, x.1 ^ 2 * (x.2.2.2.1 - 1) * x.2.1 - x.2.2.1, x.2.2.2.2,
      x.1 ^ 2 * x.2.1 ^ 2 - x.2.2.2.2))
  fun_prop

/-- Arbitrary nearby shooting states continue for a common interval, with
    joint continuity in their initial state and logarithmic radius. -/
theorem choquard_local_flow (x₀ : ChoquardState) (t₀ : ℝ) :
    ∃ (R ε : ℝ) (_ : 0 < R) (_ : 0 < ε) (flow : ChoquardState × ℝ → ChoquardState),
      ContinuousOn flow (closedBall x₀ R ×ˢ Icc (t₀ - ε) (t₀ + ε)) ∧
      ∀ x ∈ closedBall x₀ R, flow (x, t₀) = x ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt (fun s => flow (x, s)) (choquardField (flow (x, t))) t := by
  obtain ⟨ε, hε, a, R, L, K, hR, h⟩ := IsPicardLindelof.of_contDiffAt_one
    (choquard_field_smooth.contDiffAt (x := x₀))
  obtain ⟨flow, hflow, hcont⟩ :=
    (h t₀).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨R, ε, by exact_mod_cast hR, hε, flow, hcont, fun x hx => ?_⟩
  obtain ⟨h₀, hd⟩ := hflow x hx
  exact ⟨h₀, fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- The polynomial change of variable also gives local uniqueness where
    two candidate shooting trajectories have the same state. -/
theorem choquard_local_unique {f g : ℝ → ChoquardState} {t₀ : ℝ}
    (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (choquardField (f t)) t)
    (hg : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (choquardField (g t)) t)
    (heq : f t₀ = g t₀) : f =ᶠ[𝓝 t₀] g := by
  have cf : ContinuousAt f t₀ := (hf.self_of_nhds).continuousAt
  have cg : ContinuousAt g t₀ := (hg.self_of_nhds).continuousAt
  obtain ⟨K, S, hS, hL⟩ := choquard_field_smooth.locallyLipschitz (f t₀)
  have hgS : S ∈ 𝓝 (g t₀) := heq ▸ hS
  exact ODE_solution_unique_of_eventually (v := fun _ => choquardField) (s := fun _ => S)
    (Eventually.of_forall fun _ => hL) (hf.and (cf hS)) (hg.and (cg hgS)) heq

/-- The analytic shot converted to the same state used by the flow. -/
def choquardLogOrigin (a t : ℝ) : ChoquardState :=
  let r := Real.exp t
  let s := r ^ 2
  let u := fun z => (choquardOriginSeries a z).1
  let w := fun z => (choquardOriginSeries a z).2
  (r, u s, 2 * s * deriv u s, w s, 2 * s * deriv w s)

theorem choquard_origin_deriv_differentiable (a M s : ℝ)
    (hM : 1 ≤ M) (ha : |a| ≤ M) (hs : (2 * M ^ 2) * |s| < 1) :
    DifferentiableAt ℝ (deriv (fun z => (choquardOriginSeries a z).1)) s ∧
    DifferentiableAt ℝ (deriv (fun z => (choquardOriginSeries a z).2)) s := by
  have hMN : M ≤ 2 * M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 1)]
  have hopen : IsOpen {z : ℝ | M * |z| < 1} := isOpen_lt
    (continuous_const.mul continuous_abs) continuous_const
  have hev : ∀ᶠ z in 𝓝 s, M * |z| < 1 := hopen.mem_nhds
    ((mul_le_mul_of_nonneg_right hMN (abs_nonneg s)).trans_lt hs)
  obtain ⟨h₁, h₂⟩ := choquard_origin_series_second_derivatives a M hM ha s hs
  constructor
  · exact h₁.differentiableAt.congr_of_eventuallyEq (hev.mono fun z hz =>
      (choquard_origin_series_derivatives a M hM ha z hz).1.deriv)
  · exact h₂.differentiableAt.congr_of_eventuallyEq (hev.mono fun z hz =>
      (choquard_origin_series_derivatives a M hM ha z hz).2.deriv)

/-- The series data and the continuation equation agree exactly on the
    origin side of their overlap. -/
theorem choquard_log_origin_solves (a M t : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (ht : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t) ^ 2 < 1) :
    HasDerivAt (choquardLogOrigin a) (choquardField (choquardLogOrigin a t)) t := by
  let S := fun t : ℝ => (Real.exp t) ^ 2
  let u := fun s => (choquardOriginSeries a s).1
  let w := fun s => (choquardOriginSeries a s).2
  have hS₀ : 0 ≤ S t := sq_nonneg _
  have hS : HasDerivAt S (2 * S t) t := by
    convert (Real.hasDerivAt_exp t).pow 2 using 1
    dsimp [S]
    ring
  let N := 2 * M ^ 2
  have hN : 1 ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hMN : M ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hNN : N ≤ 2 * N ^ 2 := by nlinarith only [hN, sq_nonneg (N - 1)]
  have htN : N * |S t| < 1 := by
    rw [abs_of_nonneg hS₀]
    exact (mul_le_mul_of_nonneg_right hNN hS₀).trans_lt ht
  have htM := (mul_le_mul_of_nonneg_right hMN (abs_nonneg (S t))).trans_lt htN
  have hEq := choquard_origin_shooting_equations a M (S t) hM ha
    (by rwa [abs_of_nonneg hS₀])
  change (4 * S t * deriv (deriv u) (S t) + 6 * deriv u (S t) = (w (S t) - 1) * u (S t)) ∧
    (4 * S t * deriv (deriv w) (S t) + 6 * deriv w (S t) = (u (S t)) ^ 2) at hEq
  have hdiff := choquard_origin_series_derivatives a M hM ha (S t) htM
  have hu : HasDerivAt u (deriv u (S t)) (S t) := hdiff.1.differentiableAt.hasDerivAt
  have hw : HasDerivAt w (deriv w (S t)) (S t) := hdiff.2.differentiableAt.hasDerivAt
  have hdiff₂ := choquard_origin_deriv_differentiable a M (S t) hM ha htN
  have hup : HasDerivAt (deriv u) (deriv (deriv u) (S t)) (S t) := hdiff₂.1.hasDerivAt
  have hwp : HasDerivAt (deriv w) (deriv (deriv w) (S t)) (S t) := hdiff₂.2.hasDerivAt
  have hU : HasDerivAt (fun z => u (S z)) (2 * S t * deriv u (S t)) t := by
    change HasDerivAt (u ∘ S) (2 * S t * deriv u (S t)) t
    rw [mul_comm]
    exact hu.comp t hS
  have hW : HasDerivAt (fun z => w (S z)) (2 * S t * deriv w (S t)) t := by
    change HasDerivAt (w ∘ S) (2 * S t * deriv w (S t)) t
    rw [mul_comm]
    exact hw.comp t hS
  have hP : HasDerivAt (fun z => 2 * S z * deriv u (S z))
      (S t * (w (S t) - 1) * u (S t) - 2 * S t * deriv u (S t)) t := by
    have hval : 2 * (2 * S t) * deriv u (S t) + 2 * S t * (deriv (deriv u) (S t) * (2 * S t)) =
        S t * (w (S t) - 1) * u (S t) - 2 * S t * deriv u (S t) := by
      linear_combination S t * hEq.1
    rw [← hval]
    exact (hS.const_mul 2).mul (hup.comp t hS)
  have hQ : HasDerivAt (fun z => 2 * S z * deriv w (S z))
      (S t * (u (S t)) ^ 2 - 2 * S t * deriv w (S t)) t := by
    have hval : 2 * (2 * S t) * deriv w (S t) + 2 * S t * (deriv (deriv w) (S t) * (2 * S t)) =
        S t * (u (S t)) ^ 2 - 2 * S t * deriv w (S t) := by
      linear_combination S t * hEq.2
    rw [← hval]
    exact (hS.const_mul 2).mul (hwp.comp t hS)
  exact (Real.hasDerivAt_exp t).prodMk (hU.prodMk (hP.prodMk (hW.prodMk hQ)))

/-- Every positive launch starts with decreasing matter and increasing
    potential. This is obtained from the exact series at the origin. -/
theorem choquard_origin_starts_decreasing (a : ℝ) (ha : 0 < a) :
    ∀ᶠ t in atBot, 0 < (choquardLogOrigin a t).2.1 ∧
      (choquardLogOrigin a t).2.2.1 < 0 ∧ 0 < (choquardLogOrigin a t).2.2.2.2 := by
  let M := max 1 |a|
  let u := fun s => (choquardOriginSeries a s).1
  let w := fun s => (choquardOriginSeries a s).2
  have hM : 1 ≤ M := le_max_left _ _
  have haM : |a| ≤ M := le_max_right _ _
  have hu₀ : u 0 = a := congrArg Prod.fst (choquard_origin_series_at_zero a)
  have hw₀ : w 0 = 0 := congrArg Prod.snd (choquard_origin_series_at_zero a)
  have hEq := choquard_origin_shooting_equations a M 0 hM haM (by simp)
  change (4 * 0 * deriv (deriv u) 0 + 6 * deriv u 0 = (w 0 - 1) * u 0) ∧
    (4 * 0 * deriv (deriv w) 0 + 6 * deriv w 0 = (u 0) ^ 2) at hEq
  rw [hu₀, hw₀] at hEq
  have hp₀ : deriv u 0 < 0 := by linarith only [hEq.1, ha]
  have hq₀ : 0 < deriv w 0 := by nlinarith only [hEq.2, sq_pos_of_pos ha]
  have hcontU : ContinuousAt u 0 :=
    (choquard_origin_series_derivatives a M hM haM 0 (by simp)).1.continuousAt
  have hdiff := choquard_origin_deriv_differentiable a M 0 hM haM (by simp)
  have hU : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < u s :=
    hcontU.eventually (Ioi_mem_nhds (hu₀.symm ▸ ha))
  have hP : ∀ᶠ s in 𝓝 (0 : ℝ), deriv u s < 0 :=
    hdiff.1.continuousAt.eventually (Iio_mem_nhds hp₀)
  have hQ : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < deriv w s :=
    hdiff.2.continuousAt.eventually (Ioi_mem_nhds hq₀)
  have hlim : Tendsto (fun t => (Real.exp t) ^ 2) atBot (𝓝 (0 : ℝ)) := by
    rw [← show (0 : ℝ) ^ 2 = 0 by norm_num]
    exact Real.tendsto_exp_atBot.pow 2
  filter_upwards [hlim.eventually hU, hlim.eventually hP, hlim.eventually hQ] with t ht hp hq
  have hscale : 0 < 2 * (Real.exp t) ^ 2 := by positivity
  exact ⟨ht, mul_neg_of_pos_of_neg hscale hp, mul_pos hscale hq⟩

end
end C19SchrodingerPoisson
