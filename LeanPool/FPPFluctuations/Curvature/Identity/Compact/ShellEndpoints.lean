/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.ShellAbsolute
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Coefficients
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Linear
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Errors
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.EndpointAtRadius
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Speed
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.SizeCases
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkBounds
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Ratio
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Scales
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform endpoint continuity from the shell, shape and displacement tests. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem compact_shell_error_bounds {Z BA Cj E₀ : ℝ} (hZ₁ : 1 ≤ 1 + Z)
    (hCpow : 0 ≤ max BA Cj) (hE₀ : 0 ≤ E₀) :
    let Cpow := max BA Cj
    let T := 1 + (1 + E₀) * (1 + Z) ^ Cpow
    1 ≤ T ∧ (1 + Z) ^ Cj ≤ T ∧ (1 + Z) ^ BA ≤ T ∧
      T ≤ (2 + E₀) * (1 + Z) ^ Cpow ∧ E₀ * (1 + Z) ^ Cj ≤ T := by
  intro Cpow T
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hTZ : (1 + Z) ^ Cpow ≤ T := by
    dsimp [T]
    nlinarith only [mul_nonneg hE₀ (show 0 ≤ (1 + Z) ^ Cpow by positivity)]
  have hTZj : (1 + Z) ^ Cj ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hZ₁ (le_max_right ..)).trans hTZ
  have hTZA : (1 + Z) ^ BA ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hZ₁ (le_max_left ..)).trans hTZ
  have hTup : T ≤ (2 + E₀) * (1 + Z) ^ Cpow := by
    dsimp [T]
    linarith only [Real.one_le_rpow hZ₁ hCpow]
  have hTrough : E₀ * (1 + Z) ^ Cj ≤ T := by
    dsimp [T]
    nlinarith only [mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ₁ (show Cj ≤ Cpow from le_max_right ..)) hE₀,
      show 0 ≤ (1 + Z) ^ Cpow by positivity]
  exact ⟨hT, hTZj, hTZA, hTup, hTrough⟩

private theorem compact_shell_width_compare (μ : PtNorm 1) {t l r B c : ℝ}
    (hBpos : 0 < B) (hc : 0 < c) (hr₁ : 1 ≤ r) (hl₁ : 1 ≤ l)
    (hQ : 0 < scaleR μ r t) (hql : 0 < scaleR μ l t) (hll : r / (2 * B) ≤ l)
    (hgrowth : ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t) :
    scaleW μ r t ≤ max (2 * B) (1 / c ^ 2) * scaleW μ l t := by
  let Q := scaleR μ r t
  let Jc := max (2 * B) (1 / c ^ 2)
  change Q ^ 2 ≤ Jc * scaleR μ l t ^ 2
  have hlpos : 0 < l := zero_lt_one.trans_le hl₁
  have hrpos : 0 < r := zero_lt_one.trans_le hr₁
  rcases le_total l r with hh | hh
  · have hratio : r / l ≤ 2 * B := by
      apply (div_le_iff₀ hlpos).mpr
      simpa only [mul_comm (2 * B)] using (div_le_iff₀ (by positivity : 0 < 2 * B)).mp hll
    have hsqrt : Q ≤ Real.sqrt (2 * B) * scaleR μ l t :=
      (hgrowth l r hl₁ hh).2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio) hql.le)
    calc
      _ ≤ (Real.sqrt (2 * B) * scaleR μ l t) ^ 2 := pow_le_pow_left₀ hQ.le hsqrt 2
      _ = (2 * B) * scaleR μ l t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  · have hp := Real.one_le_rpow ((one_le_div hrpos).mpr hh) (by norm_num : 0 ≤ (1 / 10 : ℝ))
    have hcQ' : c * Q ≤ scaleR μ l t :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hp) hQ.le).trans
        (hgrowth r l hr₁ hh).1
    have hh' := pow_le_pow_left₀ (mul_nonneg hc.le hQ.le) hcQ' 2
    rw [mul_pow] at hh'
    calc
      _ ≤ scaleR μ l t ^ 2 / c ^ 2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by rwa [mul_comm])
      _ = (1 / c ^ 2) * scaleR μ l t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

private theorem compact_shell_power_coefficient {Ctot T E₀ Z p Cpow CB : ℝ}
    (hCtot : 0 ≤ Ctot) (hT : 0 ≤ T) (hE₀ : 0 ≤ E₀) (hZ₁ : 1 ≤ 1 + Z)
    (hp : 0 ≤ p) (hCB : 0 ≤ CB) (hTup : T ≤ (2 + E₀) * (1 + Z) ^ Cpow)
    (hCB₁ : Ctot * (2 + E₀) ^ (2 * p) ≤ CB) (hCB₂ : 2 * p * Cpow ≤ CB) :
    Ctot * T ^ (2 * p) ≤ CB * (1 + Z) ^ CB := by
  calc
    _ ≤ Ctot * ((2 + E₀) * (1 + Z) ^ Cpow) ^ (2 * p) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT hTup (by positivity)) hCtot
    _ = (Ctot * (2 + E₀) ^ (2 * p)) * (1 + Z) ^ (2 * p * Cpow) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 + E₀) (by positivity : 0 ≤ (1 + Z) ^ Cpow),
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + Z), mul_comm Cpow, mul_assoc]
      ring
    _ ≤ _ := mul_le_mul hCB₁ (Real.rpow_le_rpow_of_exponent_le hZ₁ hCB₂) (by positivity) hCB

private theorem compact_shell_global_error {E J M T H r l Q : ℝ}
    (hr : 0 < r) (hl : 0 ≤ l) (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hl' : l ≤ H * r) (hroot : (1 + M) ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 + J) * T)
    (hE : E ≤ T * (1 + M) ^ (1 / 2 : ℝ) * (l / r) ^ (1 / 20 : ℝ) * Q) :
    E ≤ (Real.sqrt (1 + J) * H ^ (1 / 20 : ℝ) * T ^ 2) * Q := by
  calc
    _ ≤ T * (1 + M) ^ (1 / 2 : ℝ) * (l / r) ^ (1 / 20 : ℝ) * Q := hE
    _ ≤ T * (Real.sqrt (1 + J) * T) * H ^ (1 / 20 : ℝ) * Q := by
      gcongr
      exact (div_le_iff₀ hr).mpr hl'
    _ = _ := by ring

private theorem compact_shell_relative_error {Cj CL J T D r l γ Q U : ℝ}
    (hl : 0 < l) (hr : 0 ≤ r) (hD : 1 ≤ D) (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    (hCj : 0 ≤ Cj) (hCL : 0 ≤ CL) (hQ : 0 ≤ Q)
    (hlog : U ≤ CL * T * (Real.sqrt (1 + J) * T)) :
    Cj * U * D ^ γ * (1 + (D * r) / l) ^ γ * Q ≤
      (Cj * CL * Real.sqrt (1 + J) * D ^ (2 * γ) * T ^ 2) * (1 + r / l) ^ γ * Q := by
  have hsdiv : 1 + (D * r) / l ≤ D * (1 + r / l) := by
    rw [mul_add, mul_one, mul_div_assoc]
    exact add_le_add hD le_rfl
  have hpow : (1 + (D * r) / l) ^ γ ≤ D ^ γ * (1 + r / l) ^ γ :=
    (Real.rpow_le_rpow (by positivity : 0 ≤ 1 + (D * r) / l) hsdiv hγ).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  calc
    _ ≤ Cj * (CL * T * (Real.sqrt (1 + J) * T)) * D ^ γ *
      (D ^ γ * (1 + r / l) ^ γ) * Q := by
        apply mul_le_mul_of_nonneg_right _ hQ
        apply mul_le_mul _ hpow (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hlog hCj
    _ = _ := by
      rw [show 2 * γ = γ + γ by ring, Real.rpow_add (zero_lt_one.trans_le hD)]
      ring

private theorem compact_shell_walk_lower {μ : PtNorm 1} {t : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {a b : ℤ} {lmax c u ε bound : ℝ} {E : ℝ → Vertex 1 → Vertex 1 → ℝ} {ω : Config 1}
    (hmax : ((b : ℝ) - a) * L ≤ lmax) (htest : TestsWithError μ t L a b lmax c u ε E ω)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    (hc : 0 ≤ c) (hbound : 0 ≤ bound)
    (hqpos : ∀ l : ℝ, (L : ℝ) ≤ l → 0 ≤ scaleR μ l t)
    (hE : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ lmax → E l x y ≤ bound) :
    -bound ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  by_cases hn : π.Nil
  · cases hn
    simp only [reducedCost, walkCost, SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil,
      NNReal.coe_zero, sub_self, tangentLine, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      Int.cast_zero, mul_zero, add_zero, neg_nonpos]
    exact hbound
  obtain ⟨l, hl, hl', _, hlin⟩ := compact_linear_short hL hmax htest π hπ hn
  have hE' := hE l hl (hl'.trans hmax)
  have hlin' : 0 ≤ c * |lineOffset t 0 (y - x)| / scaleR μ l t :=
    div_nonneg (mul_nonneg hc (abs_nonneg _)) (hqpos l hl)
  linarith only [hE', hlin, hlin']

private theorem compact_shell_exponent {p : ℝ} (hp' : 0 < p) :
    let γ := min (1 / 100) (1 / (20 * p))
    0 < γ ∧ γ < 1 / 40 ∧ γ ≤ 1 / 20 ∧ γ * p ≤ 1 / 20 := by
  intro γ
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ₁ : γ < 1 / 40 := (min_le_left ..).trans_lt (by norm_num)
  have hγ₂ : γ ≤ 1 / 20 := (min_le_left ..).trans (by norm_num)
  have hγp : γ * p ≤ 1 / 20 := by
    have hh := (le_div_iff₀ (show 0 < 20 * p by positivity)).mp (min_le_right (1 / 100) (1 / (20 *
      p)))
    change γ * (20 * p) ≤ 1 at hh
    linarith only [hh]
  exact ⟨hγ, hγ₁, hγ₂, hγp⟩

private theorem compact_shell_index_bounds {k kA kJ kU kG : ℕ}
    (hk : max 2 (max kA (max kJ (max kU kG))) ≤ k) :
    2 ≤ k ∧ kA ≤ k ∧ kJ ≤ k ∧ kU ≤ k ∧ kG ≤ k := by
  simpa only [max_le_iff] using hk

private theorem compact_shell_walk_radius {B B₀ H a K J T : ℝ}
    (hTpos : 0 < T) (hT : 1 ≤ T) (ha : 0 < a) (hK : 0 < K) (hHp : 0 < H)
    (hB₀ : 0 < B₀) (hJP : 0 < J) (hBSp : B ≤ B₀)
    (hMbound : 1 + 2 * (B₀ * T + B₀ * T / (a / (K * H ^ (1 / 10 : ℝ)))) +
      (2 * (T * H ^ (1 / 20 : ℝ)) / (a / (K * H ^ (1 / 10 : ℝ)))) ^ 2 ≤ J * T ^ 2) :
    let M := J * T ^ 2
    B ≤ B₀ * T ∧ B ≤ M ∧ (1 + M) ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 + J) * T := by
  intro M
  have hBcap : B ≤ B₀ * T := hBSp.trans (le_mul_of_one_le_right
    hB₀.le hT)
  have hMB : B ≤ M := by
    have hcap : B₀ * T ≤ 1 + 2 * (B₀ * T + B₀ * T / (a / (K * H ^ (1 / 10 : ℝ)))) +
        (2 * (T * H ^ (1 / 20 : ℝ)) / (a / (K * H ^ (1 / 10 : ℝ)))) ^ 2 := by
      have hh : 0 ≤ B₀ * T / (a / (K * H ^ (1 / 10 : ℝ))) := by positivity
      linarith only [hh, sq_nonneg (2 * (T * H ^ (1 / 20 : ℝ)) / (a / (K * H ^ (1 / 10 : ℝ)))),
        mul_nonneg hB₀.le hTpos.le]
    exact hBcap.trans (hcap.trans hMbound)
  have hroot : (1 + M) ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 + J) * T := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hTpos.le, ← Real.sqrt_mul (by positivity : 0 ≤ 1 + J)]
    apply Real.sqrt_le_sqrt
    dsimp [M]
    linarith only [pow_le_pow_left₀ zero_le_one hT 2]
  exact ⟨hBcap, hMB, hroot⟩

private theorem compact_shell_width_bound {μ : PtNorm 1} {r t U₀ : ℝ}
    (hr : 0 < r) (h : scaleU μ r t ≤ min 1 U₀) : scaleR μ r t ^ 2 ≤ r :=
  (div_le_one hr).mp (h.trans (min_le_left ..))

private theorem compact_shell_profile_height_one (μ : PtNorm 1) {t h s : ℝ} {x y : Vertex 1} :
    1 ≤ profileH μ t h s x y := by
  unfold profileH scaleW
  have hquotient : 0 ≤ (|lineOffset t h x| + |lineOffset t h y|) / scaleR μ s t ^ 2 := by
    positivity
  linarith only [hquotient]

private theorem compact_shell_relative_profile {Cj CL J T D r l γ Q U M Z : ℝ}
    (hrpos : 0 < r) (hD : 1 ≤ D) (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    (hCj : 0 ≤ Cj) (hCL : 0 ≤ CL) (hQ : 0 ≤ Q) (hl : 0 < l)
    (hM : 0 ≤ M) (hroot : (1 + M) ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 + J) * T)
    (hTZj : (1 + Z) ^ Cj ≤ T) (hlog : U ≤ CL * (1 + Z) ^ Cj * (1 + M) ^ (1 / 2 : ℝ)) :
    Cj * U * D ^ γ * (1 + (D * r) / l) ^ γ * Q ≤
      (Cj * CL * Real.sqrt (1 + J) * D ^ (2 * γ) * T ^ 2) * (1 + r / l) ^ γ * Q := by
  have hlogBound := hlog.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hTZj hCL) hroot (by positivity) (by positivity))
  exact compact_shell_relative_error hl hrpos.le hD hγ hT hCj hCL hQ hlogBound

private theorem compact_shell_scale_growth {μ : PtNorm 1} {t c : ℝ} (hc : 0 < c)
    (hg : ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    (∀ l : ℝ, 1 ≤ l → 0 < scaleR μ l t) ∧
    (∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t) := by
  refine ⟨fun l hl => ?_, fun l s hl hls => ⟨(hg l s hl hls).1, (hg l s hl hls).2.1⟩⟩
  exact (mul_pos hc (by positivity : 0 < l ^ (1 / 4 : ℝ))).trans_le (hg l l hl le_rfl).2.2

private theorem compact_shell_scale_compare {μ : PtNorm 1} {t c r s : ℝ} (hc : 0 < c)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hQ : 0 < scaleR μ r t)
    (hg : ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      c * (s / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / l) * scaleR μ l t) :
    c * scaleR μ r t ≤ scaleR μ s t := by
  have hpow := Real.one_le_rpow ((one_le_div (zero_lt_one.trans_le hr)).mpr hrs)
    (by norm_num : 0 ≤ (1 / 10 : ℝ))
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hpow) hQ.le).trans
    (hg r s hr hrs).1

private theorem compact_shell_radii {B r N : ℝ} (hB : 2 ≤ B) (hr : 0 < r)
    (hrN : r ≤ N / (2 * B)) :
    r ≤ (B + 2) * r ∧ (B + 2) * r ≤ N := by
  constructor
  · exact le_mul_of_one_le_left hr.le (by linarith)
  · have hh := (le_div_iff₀ (show 0 < 2 * B by linarith)).mp hrN
    nlinarith only [hh, mul_nonneg (show 0 ≤ B - 2 by linarith) hr.le]

private theorem compact_shell_chiRatio {D r : ℝ} (hr : 0 < r) (hD : 1 ≤ D) :
    chiRatio (D * r) r = D := by
  unfold chiRatio
  rw [mul_div_cancel_right₀ _ hr.ne', show r / (D * r) = 1 / D by field_simp]
  exact max_eq_left ((one_div_le_one_div_of_le zero_lt_one hD).trans (by simpa using hD))

private theorem compact_shell_scale_cutoff {μ : PtNorm 1} {t u radius₀ l : ℝ}
    {kU k L : ℕ} (hk : kU ≤ k) (hL : k ≤ L)
    (hr : radius₀ ≤ (kU : ℝ)) (h : ∀ l : ℝ, radius₀ ≤ l → scaleU μ l t ≤ u)
    (hl : (L : ℝ) ≤ l) :
    scaleU μ l t ≤ u := by
  have hscale : (kU : ℝ) ≤ L := by exact_mod_cast hk.trans hL
  exact h l (hr.trans (hscale.trans hl))

/-- The statement assumed as `h_joinedTests_of_shellZ_le` in
`compact_cut_continuity_of_shellZ_le_of_inputs`. -/
private abbrev JoinedTestsOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω

/-- The statement assumed as `h_scaleR_growth` in `compact_cut_continuity_of_shellZ_le_of_inputs`.
-/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_profile` in `compact_cut_continuity_of_shellZ_le_of_inputs`. -/
private abbrev ProfileInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The statement assumed as `h_strict` in `compact_cut_continuity_of_shellZ_le_of_inputs`. -/
private abbrev StrictInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The statement assumed as `h_displacement_iterate` in
`compact_cut_continuity_of_shellZ_le_of_inputs`. -/
private abbrev DisplacementIterateInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ ε₂ : ℝ, 0 < u₀ ∧ 0 < ε₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∃ C l₀ : ℝ, 0 < C ∧ 0 < l₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
          |w₁| / scaleW μ l t ≤ ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
            C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t)

/-- The conclusion of `compact_cut_continuity_of_shellZ_le_of_inputs`. -/
private abbrev CompactCutContinuityOfShellZLeOfInputsConclusion (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
        ∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
          ∀ v : ℝ, v ≤ 1 →
            |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
            |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
            ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
              cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
              |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t

/-- The proof of `compact_cut_continuity_of_shellZ_le_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem compact_cut_continuity_of_shellZ_le_of_inputs_core
    (h_joinedTests_of_shellZ_le : JoinedTestsOfShellZLeInput)
    (h_scaleR_growth : ScaleRGrowthInput) (h_profile : ProfileInput) (h_strict : StrictInput)
    (h_displacement_iterate : DisplacementIterateInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CompactCutContinuityOfShellZLeOfInputsConclusion μ := by
  unfold CompactCutContinuityOfShellZLeOfInputsConclusion
  intro c₁ uStar hc₁ huStar huStar'
  obtain ⟨p₀, p, cP, CP, up, hp₀, hp, hcP, hCP, hup, hprofile⟩ := h_profile F hU P hP μ hμ
  have hp₁ : 1 ≤ p := by linarith
  have hp' : 0 < p := by linarith
  obtain ⟨ρ₁, hρ₁, hρ₁', hiter⟩ := h_displacement_iterate F hU P hP μ hμ
  let ρ := (ρ₁ + 1) / 2
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨uI, εI, huI, hεI, hiter⟩ := hiter ρ (by dsimp [ρ]; linarith) hρ'
  let ε' := min (εI / 2) (1 / 20)
  have he' : 0 < ε' := lt_min (by positivity) (by norm_num)
  have heI : ε' < εI := (min_le_left ..).trans_lt (by linarith)
  have he'₁ : ε' < 1 / 10 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨CI, lI, hCI, hlI, hiter⟩ := hiter ε' he' heI
  let γ := min (1 / 100) (1 / (20 * p))
  obtain ⟨hγ, hγ₁, hγ₂, hγp⟩ := compact_shell_exponent hp'
  let u₀ := min uI (uStar / 4)
  have hu₀ : 0 < u₀ := lt_min huI (by positivity)
  have hu₀' : u₀ ≤ 1 := (min_le_right ..).trans (by linarith)
  have hU₀ : u₀ ≤ uStar / 2 := (min_le_right ..).trans (by linarith)
  have hstrict := h_strict F hU P hP μ hμ
  obtain ⟨gap, hgap, hAngular⟩ := compact_profileK_angular_gap μ hstrict
    (fun t ht v => ((hprofile t ht 1 le_rfl).2 v).1) hu₀ hu₀'
  let U₀ := min 1 (uStar / 4)
  have hUpos : 0 < U₀ := lt_min zero_lt_one (by positivity)
  obtain ⟨gapU, hgapU, hminU⟩ := exists_le_secondDiff_of_strictConvex μ hstrict (5 / 4) U₀ hUpos
  obtain ⟨rU, hrU, hcutU⟩ := profileScale_exists_scaleU_le μ hUpos hgapU hminU
  obtain ⟨kU, hkU⟩ := exists_nat_ge (max rU lI)
  obtain ⟨εJ, hεJ, hJ⟩ :=
    h_joinedTests_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar huStar' γ ε' hγ hγ₁ he' he'₁
  obtain ⟨εA, hεA, hAbs⟩ := compact_cut_absolute_of_shellZ_le_of_inputs h_joinedTests_of_shellZ_le
    h_scaleR_growth h_profile h_strict F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  refine ⟨min εA εJ, lt_min hεA hεJ, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lamJ, hlamJ, hJ⟩ := hJ ε hε (hε'.trans_le (min_le_right ..)) Cε hCε
  obtain ⟨lamA, hlamA, hAbs⟩ := hAbs ε hε (hε'.trans_le (min_le_left ..)) Cε hCε
  refine ⟨min lamA lamJ, lt_min hlamA hlamJ, ?_⟩
  intro lam hlam hlam' B hB
  obtain ⟨a, Cj, ha, hCj, kJ, hJ⟩ := hJ lam hlam (hlam'.trans (min_le_right ..))
  obtain ⟨BA, hBA, kA, hAbs⟩ := hAbs lam hlam (hlam'.trans (min_le_left ..)) B hB
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let D := B + 2
  let H := 2 * D
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hH : 1 ≤ H := by dsimp [H]; linarith
  obtain ⟨K, hK, hscale⟩ := compact_scaleR_upper (D := H) hc
  let H₀ := 2 + 2 / c ^ 2
  have hH₀ : 1 ≤ H₀ := by dsimp [H₀]; linarith only [show 0 ≤ 2 / c ^ 2 by positivity]
  obtain ⟨E₀, hE₀, hErr⟩ := compact_joined_error hCj hD hγ hγ₂ hK hH₀
  obtain ⟨CL, hCL, hlog⟩ := compact_log_error_bound hCj hH₀
  let B₀ := B + BA + 1
  have hB₀ : 0 < B₀ := by dsimp [B₀]; linarith
  obtain ⟨J, hJP, hJM⟩ := compact_walk_coefficients (zero_lt_one.trans_le hH) ha hK hB₀.le
  let Jc := max (2 * B) (1 / c ^ 2)
  have hJc : 0 < Jc := (show 0 < 2 * B by linarith).trans_le (le_max_left ..)
  let Kglob := Real.sqrt (1 + J) * H ^ (1 / 20 : ℝ)
  let Krel := Cj * CL * Real.sqrt (1 + J) * D ^ (2 * γ)
  let Kspd := 2 * J * Jc + CI * (2 + 4 * Krel) / (1 - ρ)
  have hGlob : 0 ≤ Kglob := by dsimp [Kglob]; positivity
  have hRel : 0 ≤ Krel := by dsimp [Krel]; positivity
  have hSpd : 0 ≤ Kspd := by
    have h := sub_pos.mpr hρ'
    dsimp [Kspd]
    positivity
  let Jloss := (((1 + ε') * CP * (2 + Kspd) ^ p + 2 * Krel) * K * (2 : ℝ) ^ (γ * p))
  let Ctot := max (2 * Jloss) (max (2 * BA * (4 : ℝ) ^ (1 / 20 : ℝ)) (2 * BA * B ^ (1 / 20 : ℝ)))
  let Cpow := max BA Cj
  let CB := max (Ctot * (2 + E₀) ^ (2 * p)) (2 * p * Cpow)
  have hCB : 0 < CB := (mul_pos (by positivity : 0 < 2 * p)
    (hBA.trans_le (le_max_left ..))).trans_le (le_max_right ..)
  let G := (1 - ε') * gap
  have hG : 0 < G := mul_pos (sub_pos.mpr (he'₁.trans (by norm_num))) hgap
  obtain ⟨kG, hkG⟩ := exists_nat_ge (4 * (B₀ + 3 * Kglob) / G)
  refine ⟨CB, hCB, max 2 (max kA (max kJ (max kU kG))), ?_⟩
  intro k hk t ht r hrL hrN i₀ y₀ ω Z hZ hshell
  dsimp only
  let L : ℕ := k ^ 19
  let o := cutSite L i₀ y₀
  let s := D * r
  let i : ℤ := i₀ - ⌊s / (L : ℝ)⌋₊
  let j : ℤ := i₀ + ⌊s / (L : ℝ)⌋₊
  let h := (y₀ : ℝ) - t * ((i₀ : ℝ) * L)
  let E := fun l x y => Cj * (Z + Real.log (profileH μ t h s x y)) ^ Cj *
    chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t
  let Q := scaleR μ r t
  let Y := scaledY μ t o r
  obtain ⟨hk2, hkA, hkJ, hkU', hkG'⟩ := compact_shell_index_bounds hk
  have hL₂ : 2 ≤ L := hk2.trans (Nat.le_self_pow (by decide : 19 ≠ 0) k)
  have hL : 1 ≤ L := by omega
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLr : (L : ℝ) ≤ r := by simpa only [L, Nat.cast_pow] using hrL
  have hr₁ := hL₁.trans hLr
  have hrpos := zero_lt_one.trans_le hr₁
  obtain ⟨hrs, hsN⟩ := compact_shell_radii hB hrpos hrN
  have htest : TestsWithError μ t L i j (H * r) a (uStar / 2) ε' E ω := by
    dsimp [H]
    rw [mul_assoc]
    simpa only [L, Nat.cast_pow, i, j, s, E, h] using hJ k hkJ t ht i₀ y₀ ω r Z
      hrL (hrs.trans hsN) hZ hshell s (hrL.trans hrs) hsN
  obtain ⟨hqpos, hgrowth⟩ := compact_shell_scale_growth hc (hg t ht)
  have hQ : 0 < Q := hqpos r hr₁
  have hqup := hscale (fun l => scaleR μ l t) r hr₁ hQ hgrowth
  have hcQ : c * Q ≤ scaleR μ s t := compact_shell_scale_compare hc hr₁ hrs hQ hgrowth
  let T := 1 + (1 + E₀) * (1 + Z) ^ Cpow
  obtain ⟨hT, hTZj, hTZA, hTup, _⟩ :=
    compact_shell_error_bounds (le_add_of_nonneg_right hZ) (hBA.le.trans (le_max_left ..)) hE₀.le
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hProfileH (M : ℝ) (hM : 0 ≤ M) (x y : Vertex 1) (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) :
      profileH μ t h s x y ≤ H₀ * (1 + M) :=
    compact_profileH_bound μ t r s L i₀ y₀ hc hQ hcQ hM hx hy
  have hE (M l : ℝ) (hM : 0 ≤ M) (hl : (L : ℝ) ≤ l) (hl' : l ≤ H * r)
      (x y : Vertex 1) (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) :
      E l x y ≤ T * (1 + M) ^ (1 / 2 : ℝ) * (l / r) ^ (1 / 20 : ℝ) * Q := by
    refine (hErr μ t h Z r o hrpos hZ hQ hqup hProfileH M l hM (hL₁.trans hl) hl' x y hx hy).trans
      ?_
    have hlpos : 0 < l := zero_lt_one.trans_le (hL₁.trans hl)
    gcongr
  obtain ⟨hspan, hwin⟩ := compact_square_window hL hLr hB i₀ y₀
  change ((j : ℝ) - i) * L ≤ 2 * s at hspan
  have hspan' : ((j : ℝ) - i) * L ≤ H * r := by simpa only [s, H, mul_assoc] using hspan
  obtain ⟨hwalk, _⟩ := compact_walk_bounds_of_tests
    (o := o) hL hrpos hLr hH ha (zero_le_one.trans hT) hK
    (mul_nonneg hB₀.le hTp.le) hspan' htest hqpos hqup hE
  obtain ⟨hMbound, _, _, _, _⟩ := hJM T hT
  let M := J * T ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨hBcap, hMB, hroot⟩ :=
    compact_shell_walk_radius (B := B) hTp hT ha hK (zero_lt_one.trans_le hH) hB₀ hJP
      (by dsimp [B₀]; linarith only [hBA]) hMbound
  have hErrGlobal (l : ℝ) (hl : (L : ℝ) ≤ l) (hl' : l ≤ H * r) (x y : Vertex 1)
      (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) : E l x y ≤ (Kglob * T ^ 2) * Q :=
    compact_shell_global_error hrpos (zero_le_one.trans (hL₁.trans hl))
      hTp.le hQ.le hl' hroot (hE M l hM hl hl' x y hx hy)
  have hChi : chiRatio s r = D := compact_shell_chiRatio hrpos hD
  have hErrRel (l : ℝ) (hl : (L : ℝ) ≤ l) (x y : Vertex 1) (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) :
      E l x y ≤ (Krel * T ^ 2) * (1 + r / l) ^ γ * scaleR μ l t := by
    dsimp only [E, Krel]
    rw [hChi]
    exact compact_shell_relative_profile hrpos hD hγ.le hTp.le hCj.le hCL.le
      (hqpos l (hL₁.trans hl)).le (zero_lt_one.trans_le (hL₁.trans hl)) hM hroot hTZj
      (hlog Z M _ hZ hM (compact_shell_profile_height_one μ) (hProfileH M hM x y hx hy))
  have hLower {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L i j π)
      (hx : |Y x| ≤ M) (hy : |Y y| ≤ M) :
      -(Kglob * T ^ 2 * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π :=
    compact_shell_walk_lower hL hspan' htest π hπ ha.le (by positivity)
      (fun l hl => (hqpos l (hL₁.trans hl)).le) (fun l hl hl' => hErrGlobal l hl hl' x y hx hy)
  have hscaleU (l : ℝ) (hl : (L : ℝ) ≤ l) : scaleU μ l t ≤ U₀ :=
    compact_shell_scale_cutoff hkU' (Nat.le_self_pow (by decide : 19 ≠ 0) k)
      ((le_max_left ..).trans hkU) (hcutU t ht) hl
  have hQsq : Q ^ 2 ≤ r := compact_shell_width_bound hrpos (hscaleU r hLr)
  have hSize : r ≤ 4 * (k : ℝ) ^ (21 : ℕ) :=
    compact_radius_le_pow (by exact_mod_cast (show 1 ≤ k by omega)) (hrs.trans hsN)
  have hWcomp (l : ℝ) (hl : (L : ℝ) ≤ l) (hll : r / (2 * B) ≤ l) :
      scaleW μ r t ≤ Jc * scaleW μ l t :=
    compact_shell_width_compare μ (by linarith) hc hr₁ (hL₁.trans hl) hQ
      (hqpos l (hL₁.trans hl)) hll hgrowth
  have hCoeff := compact_shell_power_coefficient (by dsimp [Ctot]; positivity) hTp.le hE₀.le
    (le_add_of_nonneg_right hZ) hp'.le hCB.le hTup (le_max_left ..) (le_max_right ..)
  have hIter (l : ℝ) (hl : (L : ℝ) ≤ l) (w₁ w₂ A₁ A₂ e₁ e₂ e₃ η : ℝ)
      (hη : 0 ≤ η) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
      (hw₁ : |w₁| ≤ u₀ * l) (hw₂ : |w₂| ≤ u₀ * l) : (1 - ε') * profileK μ t l w₁ - e₁ ≤ A₁ →
      (1 - ε') * profileK μ t l w₂ - e₂ ≤ A₂ →
      A₁ + A₂ ≤ (1 + ε') * profileK μ t (2 * l) (w₁ + w₂) + e₃ + η →
      |w₁| / scaleW μ l t ≤ ρ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
        CI * (1 + (η + e₁ + e₂ + e₃) / scaleR μ l t) := by
    have hLI : lI ≤ l := (le_max_right ..).trans (hkU.trans
      ((by exact_mod_cast hkU' : (kU : ℝ) ≤ k).trans
        ((by exact_mod_cast (Nat.le_self_pow (by decide : 19 ≠ 0) k) : (k : ℝ) ≤ L).trans hl)))
    have hl' : 0 ≤ l := zero_le_one.trans (hL₁.trans hl)
    exact hiter t ht l hLI w₁ w₂ A₁ A₂ e₁ e₂ e₃ η he₁ he₂ he₃ hη
      (hw₁.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl'))
      (hw₂.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl'))
  intro i' j' y w hy hw hgap' y' w' hy' hw' v _ hv₁ hv₂ S S' hS hS'
  have habs (y w : ℤ) (hx : |scaledU o r (cutSite L i' y)| ≤ B ∧ |Y (cutSite L i' y)| ≤ B)
      (hy : |scaledU o r (cutSite L j' w)| ≤ B ∧ |Y (cutSite L j' w)| ≤ B) :
      ∃ V : ℝ, cutReduced μ t L ω i' j' y w = (V : EReal) ∧ |V| ≤ BA * T * Q := by
    obtain ⟨V, hV, hh⟩ := hAbs k hkA t ht r hrL hrN i₀ y₀ ω Z hZ hshell i' j' y w hx hy hgap'
    exact ⟨V, hV, hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTZA hBA.le)
      hQ.le)⟩
  have hh := compact_endpoint_continuity_at_radius hL₂ (Nat.cast_pow _ _)
    (by exact_mod_cast (show 1 ≤ k by omega)) hrpos hQ hQsq hSize hT (by linarith) hB hBA hK hCP
    hp₁ hγ hγp hJP.le hRel hGlob hJc hCI hρ hρ' he' (he'₁.le.trans (by norm_num)) hU₀ hgap hG hM
    hMB hB₀ (by dsimp [B₀]; linarith) rfl (hkG.trans (by exact_mod_cast hkG')) hspan' htest
    (fun l hl v => (hprofile t ht l (hL₁.trans hl)).2 v) (hAngular t ht) hwin hErrGlobal hErrRel
    hLower hWcomp hqpos hqup hgrowth hc (fun l hl => (hscaleU l hl).trans (min_le_right ..))
    (min_le_right ..) hIter (fun π hπ hx hy hcost => fun z hz =>
    ((hwalk π hπ (hx.trans hBcap) (hy.trans hBcap) hcost).1 z hz).trans hMbound) hCoeff i' j'
    (by simpa only [L, Nat.cast_pow] using hgap') habs y w hy hw y' w' hy' hw' v hv₁ hv₂ S S' hS
    hS'
  simpa only [L, Nat.cast_pow] using hh

/-- Endpoint continuity of the cut minimum under the published input theorems. -/
theorem compact_cut_continuity_of_shellZ_le_of_inputs
    (h_joinedTests_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_profile : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_strict : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_displacement_iterate : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ ε₂ : ℝ, 0 < u₀ ∧ 0 < ε₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∃ C l₀ : ℝ, 0 < C ∧ 0 < l₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
          |w₁| / scaleW μ l t ≤ ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
            C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      ∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
        ∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
          ∀ v : ℝ, v ≤ 1 →
            |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
            |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
            ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
              cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
              |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t :=
  compact_cut_continuity_of_shellZ_le_of_inputs_core h_joinedTests_of_shellZ_le h_scaleR_growth
    h_profile h_strict h_displacement_iterate F hU P hP μ hμ

end FPPCurvature
