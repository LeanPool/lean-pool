/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceDeficit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Growth estimates for strict separation of adjacent Brownian slices. -/

@[expose] public section

namespace PathLaws.DL

/-- The logarithmic factor in the bound of `brownian_slice_normalized_barrier_sum`
is negligible compared with a square root, as required in
`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`. -/
theorem brownian_slice_log_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x : ℝ, R ≤ x → 1 ≤ x →
      (Real.log x) ^ ((2 : ℝ) / 3) ≤ ε * Real.sqrt x := by
  -- Apply the standard logarithm versus power asymptotic with an arbitrary coefficient.
  have h := (isLittleO_log_rpow_rpow_atTop ((2 : ℝ) / 3)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound hε
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 h
  refine ⟨R, ?_⟩
  intro x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx0 : 0 ≤ x := by linarith
  have hh := hR x hx
  -- Remove absolute values using positivity and identify the half power with sqrt.
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), ← Real.sqrt_eq_rpow] at hh
  exact hh

/-- The normalized barrier bound of `brownian_slice_normalized_barrier_sum`
and the anchor allowance are strictly smaller than the deficit scale in
`runs/DL-PUBLIC-SLICE-447/spec.md`, `L:calculation`. -/
theorem brownian_slice_barrier_growth (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ lam Q : ℝ, 1 ≤ lam → K * lam ^ 2 ≤ Q →
      C * (1 + Real.sqrt Q) *
        (lam + 1 + (Real.log (1 + Q)) ^ ((2 : ℝ) / 3)) + 2 * lam < Q / 8 := by
  -- Choose a logarithmic coefficient small enough uniformly in C.
  let d : ℝ := 1 / (1024 * (C + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hCd : C * d ≤ 1 / 1024 := by
    dsimp [d]
    have hp : 0 < 1024 * (C + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ hp]
    nlinarith
  obtain ⟨R, hR⟩ := brownian_slice_log_growth d hd
  -- A quadratic threshold controls both the logarithmic threshold and λ.
  let A : ℝ := 1024 * (C + 1) + |R| + 1
  have hA : 1024 ≤ A := by dsimp [A]; have := abs_nonneg R; nlinarith
  have hAC : 1024 * C ≤ A := by dsimp [A]; have := abs_nonneg R; nlinarith
  have hAR : R ≤ A := by dsimp [A]; have := le_abs_self R; nlinarith
  refine ⟨A ^ 2, by nlinarith, ?_⟩
  intro lam Q hlam hQ
  let x := Real.sqrt Q
  have hAlam : 0 ≤ A * lam := by positivity
  have hQ1 : 1 ≤ Q := by nlinarith [sq_nonneg (A - 1), sq_nonneg (lam - 1)]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg Q
  have hx2 : x ^ 2 = Q := Real.sq_sqrt (by linarith)
  have hxA : A * lam ≤ x := by nlinarith [sq_nonneg (x + A * lam)]
  have hx1 : 1 ≤ x := by nlinarith
  have hR' : R ≤ 1 + Q := by nlinarith
  have hlog := hR (1 + Q) hR' (by linarith)
  have hs : Real.sqrt (1 + Q) ≤ 2 * x := by
    have hs0 := Real.sqrt_nonneg (1 + Q)
    have hs2 := Real.sq_sqrt (show 0 ≤ 1 + Q by linarith)
    nlinarith
  let L := (Real.log (1 + Q)) ^ ((2 : ℝ) / 3)
  have hL : L ≤ 2 * d * x := by
    have hh := mul_le_mul_of_nonneg_left hs hd.le
    dsimp [L] at *
    nlinarith
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  -- Bound λ and the logarithmic contribution by small multiples of sqrt Q.
  have hClam : 1024 * (C * lam) ≤ x := by
    have hh := mul_le_mul_of_nonneg_right hAC (by linarith : 0 ≤ lam)
    nlinarith
  have hlamx : 1024 * lam ≤ x := by nlinarith
  have hcoef : C * (1 + x) ≤ 2 * C * x := by nlinarith
  have hsum : lam + 1 + L ≤ 2 * lam + 2 * d * x := by linarith
  have hp := mul_le_mul hcoef hsum (by positivity : 0 ≤ lam + 1 + L)
    (by positivity : 0 ≤ 2 * C * x)
  have hsmall1 : 1024 * (C * lam) * x ≤ x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hClam hx0]
  have hsmall2 : 1024 * (C * d) * x ^ 2 ≤ x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hCd (sq_nonneg x)]
  have hsmall3 : 1024 * lam ≤ x ^ 2 := by nlinarith
  dsimp [x, L] at *
  nlinarith

/-- Strict separation of the two zero-extended normalized barriers and the
shape deficit, from `brownian_slice_normalized_barrier_sum` and
`brownian_slice_shape_deficit`; see `runs/DL-PUBLIC-SLICE-447/spec.md`,
`L:calculation`. The same threshold works for both endpoints. -/
theorem brownian_slice_strict_separation (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N θ v lam : ℝ, 1 ≤ N → 0 < θ → θ < 1 →
      v ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ N * min θ (1 - θ) → 1 ≤ lam →
      K * lam ^ 2 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| /
        (min θ (1 - θ)) ^ ((1 : ℝ) / 3) →
      (if v = 0 then 0 else θ ^ ((1 : ℝ) / 3) * Real.sqrt (v / θ) *
        (lam + B * (Real.log (1 + (N * θ) ^ ((1 : ℝ) / 3) *
          |Real.log (v / θ)|)) ^ ((2 : ℝ) / 3))) +
      (if 1 - v = 0 then 0 else (1 - θ) ^ ((1 : ℝ) / 3) *
        Real.sqrt ((1 - v) / (1 - θ)) *
        (lam + B * (Real.log (1 + (N * (1 - θ)) ^ ((1 : ℝ) / 3) *
          |Real.log ((1 - v) / (1 - θ))|)) ^ ((2 : ℝ) / 3))) + 2 * lam <
      N ^ ((2 : ℝ) / 3) * ((Real.sqrt v - Real.sqrt θ) ^ 2 +
        (Real.sqrt (1 - v) - Real.sqrt (1 - θ)) ^ 2) := by
  -- Fix both witnesses before the slice parameters.
  obtain ⟨C, hC, hbarrier⟩ := brownian_slice_normalized_barrier_sum B hB
  obtain ⟨K, hK, hgrowth⟩ := brownian_slice_barrier_growth C hC
  refine ⟨K, hK, ?_⟩
  intro N θ v lam hN hθ hθ1 hv hscale hlam hQ
  -- The quadratic threshold implies the guards required by both accepted bounds.
  have hQ1 : 1 ≤ N ^ ((1 : ℝ) / 3) * |v - θ| /
      (min θ (1 - θ)) ^ ((1 : ℝ) / 3) := by
    have hsq : 1 ≤ lam ^ 2 := by nlinarith
    have hh := mul_le_mul hK hsq (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ K)
    nlinarith
  have hb := hbarrier N θ v lam hN hθ hθ1 hv hscale hQ1 hlam
  have hd := brownian_slice_shape_deficit N θ v hN hθ hθ1 hv hscale hQ1
  have hg := hgrowth lam _ hlam hQ
  -- Compare the barriers with the growth bound and then with the deficit.
  dsimp only at hb
  linarith

end PathLaws.DL
end
