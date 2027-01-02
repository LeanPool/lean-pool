/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.PairRange
public import LeanPool.Gichev.Arcs.EuclidWinding
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth radial division and limits along rays
-/

@[expose] public section

/-!
A smooth germ with ray limits of order k admits a jointly smooth extension of
u(r z) / r ^ k across r = 0. No analyticity or differential equation is needed.
The ray limits have no prescribed angular dependence.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology MeasureTheory
open scoped ContDiff

/-- A real-valued function on the complex plane. -/
abbrev Plane := ℂ → ℝ
/-- A family of planar functions indexed by a real scale. -/
abbrev Profile := ℝ → Plane

/-- Smoothness on a neighborhood of the origin in the real plane. -/
def Smooth (u : Plane) := ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ u z

/-- The ray limits after division by the `k`-th power of the scale equal `p`. -/
def RayLimits (u : Plane) (k : ℕ) (p : Plane) : Prop :=
  ∀ z, Tendsto (fun r : ℝ => u (r • z) / r ^ k) (𝓝[>] 0) (𝓝 (p z))

/-- Rescaling to order `k` yields a nonzero limiting profile along rays. -/
def HasOrder (u : Plane) (k : ℕ) : Prop :=
  ∃ p, RayLimits u k p ∧ p ≠ 0

variable {u p : Plane} {k : ℕ} {F : Profile}

lemma Smooth.extend (h : Smooth u) : ∃ v, ContDiff ℝ ∞ v ∧ u =ᶠ[𝓝 0] v := by
  obtain ⟨δ, hd, hs⟩ := Metric.eventually_nhds_iff.mp h
  let b : ContDiffBump (0 : ℂ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun z => b z * u z, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : dist z 0 < δ
    · exact b.contDiffAt.mul (hs hz)
    have h' : b.rOut < dist z 0 := by change δ / 2 < _;linarith
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.dist (continuousAt_const (y := (0 : ℂ)))).eventually
      (eventually_gt_nhds h')] with x hx
    change b.rOut < dist x 0 at hx
    rw [b.zero_of_le_dist (le_of_lt hx), zero_mul]
  filter_upwards [b.eventuallyEq_one] with z hz
  change b z = 1 at hz
  rw [hz, one_mul]

lemma RayLimits.congr {v : Plane} (h : RayLimits u k p) (e : u =ᶠ[𝓝 0] v) :
    RayLimits v k p := by
  intro z
  have t : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => r • z) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  refine (h z).congr' ?_
  filter_upwards [t.eventually e] with r hr
  rw [hr]

/-- Smooth factorization of the radially scaled function by the `k`-th power of the scale. -/
structure Division (u : Plane) (k : ℕ) (F : Profile) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  eqn : ∀ (r : ℝ) (z : ℂ), u (r • z) = r ^ k * F r z

lemma Division.limit (h : Division u k F) : RayLimits u k (F 0) := by
  intro z
  have hc : Continuous (fun r => F r z) :=
    h.smooth.continuous.comp (show Continuous (fun r : ℝ => (r, z)) by fun_prop)
  refine (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  rw [h.eqn r z, mul_div_cancel_left₀ _ (by positivity)]

lemma RayLimits.lower {i : ℕ} (h : RayLimits u k p) (hi : i < k) :
    RayLimits u i 0 := by
  intro z
  have t : Tendsto (fun r : ℝ => r ^ (k - i)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_pos_of_lt hi).ne'] using
      ((show Continuous (fun x : ℝ => x ^ (k - i)) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
  have T := (h z).mul t
  rw [mul_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  rw [show r ^ k = r ^ (k - i) * r ^ i by rw [←pow_add, Nat.sub_add_cancel hi.le]]
  field_simp

private def integrand (F : Profile) (q : (ℝ × ℂ) × ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry F) (q.2 * q.1.1, q.1.2) (1, 0)

/-- Hadamard division in the radial parameter, with all directions as parameters. -/
lemma Division.next (h : Division u k F) (h0 : F 0 = 0) :
    ∃ G, Division u (k + 1) G := by
  let G (r : ℝ) (z : ℂ) := ∫ t in (0 : ℝ)..1, integrand F ((r, z), t)
  have smooth : ContDiff ℝ ∞ (integrand F) :=
    ((h.smooth.fderiv_right (m := ∞) (by simp)).comp
      (show ContDiff ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => (q.2 * q.1.1, q.1.2)) by fun_prop)).clm_apply
      contDiff_const
  refine ⟨G, ?_, ?_⟩
  · exact smooth.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1) (n := ⊤)
  intro r z
  let g (t : ℝ) := r * integrand F ((r, z), t)
  have dg (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => F (s * r) z) (g t) t := by
    have b : HasDerivAt (fun s => (s * r, z)) (r, 0) t := by
      simpa using ((hasDerivAt_id' t).mul_const r).prodMk (hasDerivAt_const t z)
    have c := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t b
    change HasDerivAt _ (r * (fderiv ℝ (Function.uncurry F) (t * r, z) (1, 0))) _
    rw [← smul_eq_mul, ← map_smul, show r • ((1, 0) : ℝ × ℂ) = (r, 0) by simp]
    exact c
  have ig : IntervalIntegrable g volume 0 1 :=
    (continuous_const.mul (smooth.continuous.comp
      (show Continuous (fun t : ℝ => ((r, z), t)) by fun_prop))).intervalIntegrable _ _
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt dg ig
  simp only [g, intervalIntegral.integral_const_mul, one_mul, zero_mul, h0, Pi.zero_apply,
    sub_zero] at eq
  rw [h.eqn r z, pow_succ, mul_assoc]
  exact congrArg (r ^ k * ·) eq.symm

theorem smooth_division (s : ContDiff ℝ ∞ u) (h : RayLimits u k p) :
    ∃ F, Division u k F ∧ F 0 = p := by
  have step (i : ℕ) (hi : i ≤ k) : ∃ F, Division u i F := by
    induction i with
    | zero =>
      refine ⟨fun r z => u (r • z), ?_, by simp⟩
      exact s.comp (show ContDiff ℝ ∞ (fun w : ℝ × ℂ => w.1 • w.2) by fun_prop)
    | succ i ih =>
      obtain ⟨F, H⟩ := ih (by omega)
      exact H.next (funext fun z => tendsto_nhds_unique (H.limit z) (h.lower hi z))
  obtain ⟨F, H⟩ := step k le_rfl
  exact ⟨F, H, funext fun z => tendsto_nhds_unique (H.limit z) (h z)⟩

theorem germ_division (s : Smooth u) (h : RayLimits u k p) :
    ∃ v F, u =ᶠ[𝓝 0] v ∧ ContDiff ℝ ∞ v ∧ Division v k F ∧ F 0 = p := by
  obtain ⟨v, hv, e⟩ := s.extend
  obtain ⟨F, H, f⟩ := smooth_division hv (h.congr e)
  exact ⟨v, F, e, hv, H, f⟩

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
