/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.UnitField
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.DirectedLandscapeDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFiniteDistributions
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.Environment
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitSpatialStationarity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Brownian last passage percolation in DOV's `(x, s)_n` coordinates

DOV (112): with `(x, t)_n = (t + 2 x n^{-1/3}, -⌊t n⌋)`,
`L_n(x, t; y, s) = n^{1/6} (B[(x, t)_n → (y, s)_n] - 2 (s - t) √n - 2 (y - x) n^{1/6})`.
DOV set `L_n = -∞` where the last passage value is undefined (the physical start lies
after the physical end); we set it to `0` there, which changes nothing for limits since
every compact set of `R⁴↑` is eventually inside the defined region. The literal readout is
the package's `brownianPublicContinuumReadout`. -/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.BLPPLandscape

/-- The DOV row of the end lies weakly below the row of the start. -/
theorem blpp_rows_le (n : ℕ) (z : DirectedLandscapeDomain) :
    -⌊z.val 3 * (n : ℝ)⌋ ≤ -⌊z.val 2 * (n : ℝ)⌋ :=
  neg_le_neg (Int.floor_mono (mul_le_mul_of_nonneg_right z.property.le (Nat.cast_nonneg n)))

/-- The guard of DOV (112): positive scale and ordered physical endpoints. -/
abbrev BlppGuard (n : ℕ) (z : DirectedLandscapeDomain) : Prop :=
  1 ≤ (n : ℝ) ∧ z.val 2 + 2 * z.val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
    z.val 3 + 2 * z.val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3)

/-- **DOV (112).** Brownian last passage percolation `L_n(x, t; y, s)` at the point
`z = ![x, y, t, s]` of the DOV domain, in DOV's `(x, s)_n` coordinates; `0` off the
guard. -/
@[expose] noncomputable def blppLandscapeReadout {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (n : ℕ)
    (z : DirectedLandscapeDomain) (ω : Ω) : ℝ :=
  open Classical in
  if h : BlppGuard n z then
    brownianPublicContinuumReadout W n (z.val 0) (z.val 1) (z.val 2) (z.val 3) h.1 z.property
      (blpp_rows_le n z) h.2 ω
  else 0

theorem blppLandscapeReadout_of_guard {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (n : ℕ)
    (z : DirectedLandscapeDomain) (h : BlppGuard n z) (ω : Ω) :
    blppLandscapeReadout W n z ω = brownianPublicContinuumReadout W n (z.val 0) (z.val 1)
      (z.val 2) (z.val 3) h.1 z.property (blpp_rows_le n z) h.2 ω := by
  unfold blppLandscapeReadout
  split
  · rfl
  · contradiction

theorem blppLandscapeReadout_of_not_guard {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (n : ℕ)
    (z : DirectedLandscapeDomain) (h : ¬ BlppGuard n z) (ω : Ω) :
    blppLandscapeReadout W n z ω = 0 := by
  unfold blppLandscapeReadout
  split
  · contradiction
  · rfl

/-- The readout of a sample depends only on its row environment. -/
theorem blppLandscapeReadout_environmentOf {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) (n : ℕ)
    (z : DirectedLandscapeDomain) (ω : Ω) :
    blppLandscapeReadout W n z ω =
      blppLandscapeReadout (fun j (_ : Unit) => environmentOf W ω j) n z () := by
  by_cases h : BlppGuard n z
  · rw [blppLandscapeReadout_of_guard _ _ _ h, blppLandscapeReadout_of_guard _ _ _ h]
    rfl
  · rw [blppLandscapeReadout_of_not_guard _ _ _ h, blppLandscapeReadout_of_not_guard _ _ _ h]

/-- Every fixed point eventually satisfies the guard. -/
theorem eventually_blppGuard (z : DirectedLandscapeDomain) :
    ∀ᶠ n : ℕ in atTop, BlppGuard n z := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_div] using h
  have hd : Tendsto (fun n : ℕ => (z.val 3 + 2 * z.val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3)) -
      (z.val 2 + 2 * z.val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3))) atTop (𝓝 (z.val 3 - z.val 2)) := by
    have h := ((hp.const_mul (2 * z.val 1)).const_add (z.val 3)).sub
      ((hp.const_mul (2 * z.val 0)).const_add (z.val 2))
    simpa only [mul_zero, add_zero, mul_assoc] using h
  have hpos : 0 < z.val 3 - z.val 2 := sub_pos.mpr z.property
  filter_upwards [eventually_ge_atTop 1, hd.eventually (lt_mem_nhds hpos)] with n hn h
  exact ⟨by exact_mod_cast hn, by linarith⟩

/-- Eventually the package's padded finite evaluation at `z` is the vector of DOV
readouts. -/
theorem brownianFiniteContinuumEvaluation_eventually_eq {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    {m : ℕ} (z : Fin m → DirectedLandscapeDomain) :
    ∀ᶠ n : ℕ in atTop, ∀ ω, brownianFiniteContinuumEvaluation W z n ω =
      fun j => blppLandscapeReadout W n (z j) ω := by
  have hall : ∀ j : Fin m, ∀ᶠ n : ℕ in atTop, ∀ ω,
      brownianFiniteContinuumEvaluation W z n ω j = blppLandscapeReadout W n (z j) ω := by
    intro j
    filter_upwards [eventually_blppGuard (z j), eventually_ge_atTop
      (brownianSequenceStart (R₀ (finiteEvaluationRectangle (z j)))
        (a₀ (finiteEvaluationRectangle (z j))) (b₀ (finiteEvaluationRectangle (z j)))
        (c₀ (finiteEvaluationRectangle (z j))) (d₀ (finiteEvaluationRectangle (z j)))
        (hR₀ (finiteEvaluationRectangle (z j))) (hab₀ (finiteEvaluationRectangle (z j)))
        (hbc₀ (finiteEvaluationRectangle (z j))) (hcd₀ (finiteEvaluationRectangle (z j))))]
      with n hg hs ω
    rw [blppLandscapeReadout_of_guard W n (z j) hg ω]
    exact brownianFiniteContinuumEvaluation_eq_readout W z n j hs hg.1
      (blpp_rows_le n (z j)) hg.2 ω
  filter_upwards [eventually_all.mpr hall] with n hn ω
  funext j
  exact hn j ω

/-- The DOV readout is a measurable function of the row environment. -/
theorem measurable_blppLandscapeReadout_env (n : ℕ) (z : DirectedLandscapeDomain) :
    Measurable (fun v : ℤ → C(ℝ, ℝ) =>
      blppLandscapeReadout (fun j (_ : Unit) => v j) n z ()) := by
  by_cases h : BlppGuard n z
  · have he : (fun v : ℤ → C(ℝ, ℝ) => blppLandscapeReadout (fun j (_ : Unit) => v j) n z ()) =
        fun v => brownianPublicContinuumReadout (fun j (_ : Unit) => v j) n (z.val 0) (z.val 1)
          (z.val 2) (z.val 3) h.1 z.property (blpp_rows_le n z) h.2 () :=
      funext fun v => blppLandscapeReadout_of_guard _ n z h ()
    rw [he]
    exact measurable_continuumReadout_rows _ _ _ _ _ _ _ _ _
  · have he : (fun v : ℤ → C(ℝ, ℝ) => blppLandscapeReadout (fun j (_ : Unit) => v j) n z ()) =
        fun _ => 0 :=
      funext fun v => blppLandscapeReadout_of_not_guard _ n z h ()
    rw [he]
    exact measurable_const

/-- The vector of DOV readouts at finitely many points is a.e. measurable. -/
theorem aemeasurable_blppLandscapeReadout_vector {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
    {m : ℕ} (z : Fin m → DirectedLandscapeDomain) (n : ℕ) :
    AEMeasurable (fun ω j => blppLandscapeReadout W n (z j) ω) μ := by
  have hv : Measurable (fun v : ℤ → C(ℝ, ℝ) =>
      fun j => blppLandscapeReadout (fun i (_ : Unit) => v i) n (z j) ()) :=
    Measurable.of_eval fun j => measurable_blppLandscapeReadout_env n (z j)
  have he : (fun ω j => blppLandscapeReadout W n (z j) ω) =
      (fun v : ℤ → C(ℝ, ℝ) => fun j => blppLandscapeReadout (fun i (_ : Unit) => v i) n (z j) ())
        ∘ environmentOf W := by
    funext ω j
    exact blppLandscapeReadout_environmentOf W n (z j) ω
  rw [he]
  exact hv.comp_aemeasurable (aemeasurable_environmentOf μ W hW)

end KPZIdentification.BLPPLandscape

end
