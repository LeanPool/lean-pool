/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import LeanPool.SolaUnique.Paper.Excess.Sosilem.Step1
import LeanPool.SolaUnique.Paper.Excess.Sosilem.Step2
import LeanPool.SolaUnique.Paper.Excess.Sosilem.Step3
import LeanPool.SolaUnique.Paper.Excess.Sosilem.Step4
import LeanPool.SolaUnique.Paper.Excess.Sosilem.Step5

/-!
# Source and sink (`sosilem`)

Lemma `sosilem`. The constant `c = c(data, c_*)`, with
`data = (n, p, ν, Λ)`, is chosen after `n, p, ν, Λ, c_*` and before the ball
`B_r(x₀)`, the centered field `b` with constants `ν, Λ` on it, and `Y, F, ϖ^±`. For
`Y ∈ W^{1,p}(B_r)` with `Y ≥ 0` a.e., `F ∈ L^{p'}(B_r; ℝⁿ)`, finite nonnegative measures `ϖ^±`
on `B_r` not charging polar sets, the equation `(eq:ss-eq)`
`∫_{B_r} b(x, DY)·Dφ = ∫ φ dϖ⁺ - ∫ φ dϖ⁻ - ∫_{B_r} F·Dφ` for all `φ ∈ C_c^∞(B_r)`, and
`(eq:ss-zero)` `|{Y = 0} ∩ B_{r/16}(x₀)| ≥ c_* rⁿ`, the conclusion is `(eq:ss)`:
`ϖ⁺(B_{r/16}(x₀)) ≤ c (ϖ⁻(B_r) + r^{(n-p)/p} ‖F‖_{L^{p'}(B_r)})`.

Measures on `B_r` are measures on the subtype of the open ball. A polar subset of `B_r` is one
whose image in `ℝⁿ` is polar; every polar set lies in a polar Borel set, so "does not charge polar
sets" is stated for Borel sets. `‖F‖_{L^{p'}}` uses the Euclidean length of `F`. The integrands of
`(eq:ss-eq)` are integrable under the hypotheses (growth of `b`, `DY ∈ Lᵖ`, `F ∈ L^{p'}`, bounded
`φ`, `Dφ` and finite `ϖ^±`).
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `sosilem`: the source on `B_{r/16}` is controlled by the sink on
`B_r` and the `L^{p'}` norm of the load, when `Y ≥ 0` vanishes on a fixed fraction of
`B_{r/16}`. -/
theorem sosilem {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ c : ℝ, ∀ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      ∀ b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b →
      ∀ (Y : SobolevSpace (euclidBall x₀ r) p),
        (∀ᵐ x ∂volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)), 0 ≤ Y.value x) →
      ∀ (F : (Fin n → ℝ) → (Fin n → ℝ)),
        MemLp F (ENNReal.ofReal (conjExponent n p hp hpn))
          (volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ))) →
      ∀ (ϖp ϖm : Measure ↥(euclidBall x₀ r : Set (Fin n → ℝ))),
        IsFiniteMeasure ϖp → IsFiniteMeasure ϖm →
        -- (eq:ss-eq)
        (∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest (euclidBall x₀ r) φ →
          ∫ x in (euclidBall x₀ r : Set (Fin n → ℝ)),
              dot (b x (WithLp.ofLp (Y.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            (∫ x, φ (x : Fin n → ℝ) ∂ϖp) - (∫ x, φ (x : Fin n → ℝ) ∂ϖm) -
              ∫ x in (euclidBall x₀ r : Set (Fin n → ℝ)),
                dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1))) →
        -- `ϖ⁺`, `ϖ⁻` do not charge polar sets
        (∀ E : Set ↥(euclidBall x₀ r : Set (Fin n → ℝ)), MeasurableSet E →
          IsPolar p (Subtype.val '' E) → ϖp E = 0) →
        (∀ E : Set ↥(euclidBall x₀ r : Set (Fin n → ℝ)), MeasurableSet E →
          IsPolar p (Subtype.val '' E) → ϖm E = 0) →
        -- (eq:ss-zero)
        ENNReal.ofReal (cstar * r ^ n) ≤
          volume ({x | Y.value x = 0} ∩ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))) →
        -- (eq:ss)
        ϖp.real {x | (x : Fin n → ℝ) ∈ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))} ≤
          c * (ϖm.real Set.univ + r ^ (((n : ℝ) - p) / p) *
            (∫ x in (euclidBall x₀ r : Set (Fin n → ℝ)),
                len (F x) ^ conjExponent n p hp hpn) ^ (1 / conjExponent n p hp hpn)) := by
  by_cases hν : 0 < ν
  · obtain ⟨C, hC, hStability⟩ := sosilem.step3 p hp hpn
    obtain ⟨cW, hcW, hLower⟩ := sosilem.step4 p hp hpn ν Λ
    let c₁ := 4 ^ (((n : ℝ) - p) / (p - 1)) * Real.log 2 / cW
    have hc₁ : 0 < c₁ := div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.log_pos one_lt_two)) (zero_lt_one.trans_le hcW)
    obtain ⟨c, _, hConclude⟩ := sosilem.step5 p hp hpn ν hν cstar _hcstar C c₁ hC hc₁
    refine ⟨c, ?_⟩
    intro x₀ r hr b hb Y hY F hF ϖp ϖm hϖp hϖm heq hdp hdm hzero
    let : IsFiniteMeasure ϖp := hϖp
    let : IsFiniteMeasure ϖm := hϖm
    let B := euclidBall x₀ r
    let W := SobolevSpace B p
    have hCompare := sosilem.step1 p hp hpn ν Λ x₀ r hr b hb Y F hF ϖp ϖm heq hdp hdm
    obtain ⟨_, E, _, _, _, hE, _, hRes, hPos, hBL, L, LF, Lp, Lm, w', w'', w, v,
      _, hPair, hLF, hYeq, hw', hw'', hwv⟩ := hCompare
    let E' m := (Subtype.val : B → Fin n → ℝ) ⁻¹' E m
    let κp m := ϖp.restrict (E' m)
    let κm m := ϖm.restrict (E' m)
    let res m := (ϖp.toSignedMeasure - ϖm.toSignedMeasure) -
      ((κp m).toSignedMeasure - (κm m).toSignedMeasure)
    have hZ := (sosilem.step2 p hp hpn ν Λ x₀ r hr b hb (L - LF) Y w' hYeq hw' hY).2
    have hBounds := hStability ν Λ x₀ r hr b hb hBL F hF ϖm E' res L LF Lp Lm w' w'' w v
      (fun φ => (hLF φ).2) hw' hw'' hwv
      (fun m => ⟨(hE m).2.2, (hPair m).2.2⟩) (fun m => ⟨(hE m).2.1, (hPair m).2.1⟩)
    have hLow m := (hLower x₀ r hr b hb hBL (κp m) (hE m).1
      (Lp m) (v m) (hPair m).1 (hwv m).2).2.2
    refine hConclude x₀ r hr Y (w' : W) (w'' : W) (fun m => (w m : W)) (fun m => (v m : W))
      F hF ϖp ϖm κp res hzero hZ hPos hRes hBounds.2.1 ?_ hLow
    intro m t ht
    obtain ⟨_, ha, hb, hc⟩ := hBounds.2.2 m t ht
    exact ⟨ha.trans (ENNReal.ofReal_le_ofReal hb), hc⟩
  · refine ⟨1, ?_⟩
    intro _ _ _ _ hb
    exact (hν hb.2.1).elim

end PLaplace.Paper

end
