/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.DenseSup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The stationary horizon of Dauvergne–Zhang §2.3

For continuous `f = (f₁, …, f_k)` Dauvergne–Zhang (arXiv:2412.13032, §2.3, after [DV24])
define the last-passage value
`f[i → x] = sup { f_i(π_i) + Σ_{j<i} (f_j(π_j) - f_j(π_{j+1})) : x = π₁ ≥ π₂ ≥ ⋯ ≥ π_i }`
and, for independent two-sided Brownian motions `B_i` with diffusion coefficient `2`
(DZ's convention, §2.2) and slopes `a₁ < ⋯ < a_k`, the `k`-type stationary horizon
`R_i(x) = B[i → x] - B[i → 0]` (DZ (16)).

Splitting off `π₂ = y ≤ x` gives the dynamic-programming form used here (indices from `0`):
`f[0 → x] = f₀(x)`, `f[n+1 → x] = f₀(x) + sup_{y ≤ x} ((f₁, f₂, …)[n → y] - f₀(y))`.
The two agree whenever the suprema are finite, which holds almost surely for the Brownian
input with increasing slopes. Real suprema use Mathlib's convention (`0` when unbounded); with
it every level is continuous for every continuous input (`continuous_runSup`), and measurable.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

/-- The running supremum of a continuous function, as a continuous function. -/
@[expose] noncomputable def runSupCM (g : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨runSup g, continuous_runSup g.continuous⟩

/-- The last-passage values `f[n → ·]` from `(f₀, f₁, …)` (DZ §2.3, dynamic-programming form). -/
@[expose] noncomputable def lppValue : ℕ → (ℕ → C(ℝ, ℝ)) → C(ℝ, ℝ)
  | 0, f => f 0
  | n + 1, f => f 0 + runSupCM (lppValue n (fun j => f (j + 1)) - f 0)

theorem lppValue_zero (f : ℕ → C(ℝ, ℝ)) : lppValue 0 f = f 0 := rfl

theorem lppValue_succ_apply (n : ℕ) (f : ℕ → C(ℝ, ℝ)) (x : ℝ) :
    lppValue (n + 1) f x = f 0 x + ⨆ y : Iic x, (lppValue n (fun j => f (j + 1)) y - f 0 y) :=
  rfl

/-- Measurability of the last-passage values in the input functions. -/
theorem measurable_lppValue {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) {F : Ω → ℕ → C(ℝ, ℝ)}
    (hF : ∀ j, Measurable fun ω => F ω j) : Measurable fun ω => lppValue n (F ω) := by
  induction n generalizing F with
  | zero => exact hF 0
  | succ n ih =>
    have ih' := ih (F := fun ω j => F ω (j + 1)) fun j => hF (j + 1)
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    have hrun : (fun ω => lppValue (n + 1) (F ω) x) = fun ω => F ω 0 x +
        ⨆ q : ℚ, (lppValue n (fun j => F ω (j + 1)) (min (q : ℝ) x) - F ω 0 (min (q : ℝ) x)) := by
      funext ω
      change F ω 0 x + runSup (⇑(lppValue n (fun j => F ω (j + 1))) - ⇑(F ω 0)) x = _
      rw [runSup_eq_rat ((lppValue n (fun j => F ω (j + 1))).continuous.sub (F ω 0).continuous)]
      rfl
    rw [hrun]
    refine ((continuous_eval_const x).measurable.comp (hF 0)).add
      (Measurable.iSup fun q => ?_)
    exact ((continuous_eval_const _).measurable.comp ih').sub
      ((continuous_eval_const _).measurable.comp (hF 0))

/-- A `k`-tuple of functions, extended by `0` to all levels. -/
@[expose] def natExtend {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (j : ℕ) : C(ℝ, ℝ) :=
  if h : j < k then B ⟨j, h⟩ else 0

/-- **DZ (16).** The stationary-horizon map `R_i = B[i → ·] - B[i → 0]`. -/
@[expose] noncomputable def horizon {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (i : Fin k) : C(ℝ, ℝ) :=
  lppValue i (natExtend B) - ContinuousMap.const ℝ (lppValue i (natExtend B) 0)

theorem horizon_apply {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (i : Fin k) (x : ℝ) :
    horizon B i x = lppValue i (natExtend B) x - lppValue i (natExtend B) 0 :=
  rfl

theorem measurable_horizon (k : ℕ) : Measurable (horizon (k := k)) := by
  have hext : ∀ j, Measurable fun B : Fin k → C(ℝ, ℝ) => natExtend B j := by
    intro j
    by_cases h : j < k
    · simp only [natExtend, h, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [natExtend, h, ↓reduceDIte]
      exact measurable_const
  refine Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  have hl := measurable_lppValue (F := fun B : Fin k → C(ℝ, ℝ) => natExtend B) (i : ℕ) hext
  exact ((continuous_eval_const x).measurable.comp hl).sub
    ((continuous_eval_const 0).measurable.comp hl)

open KPZDirectedLandscape.Brownian in
/-- Independent two-sided Brownian motions with diffusion coefficient `2` and slopes `a i`. -/
@[expose] noncomputable def brownianFamilyLaw {k : ℕ} (a : Fin k → ℝ) :
    Measure (Fin k → C(ℝ, ℝ)) :=
  Measure.pi fun i => (brownianLaw 2 (a i) : Measure C(ℝ, ℝ))

/-- **The `k`-type stationary horizon law** with slopes `a` (DZ (16)): the law of
`horizon B` for independent Brownian motions `B_i` of diffusion coefficient `2` and slope
`a i`. -/
@[expose] noncomputable def horizonLaw {k : ℕ} (a : Fin k → ℝ) : Measure (Fin k → C(ℝ, ℝ)) :=
  (brownianFamilyLaw a).map horizon

instance {k : ℕ} (a : Fin k → ℝ) : IsProbabilityMeasure (brownianFamilyLaw a) := by
  unfold brownianFamilyLaw
  infer_instance

instance {k : ℕ} (a : Fin k → ℝ) : IsProbabilityMeasure (horizonLaw a) := by
  unfold horizonLaw
  infer_instance

end KPZIdentification.DZ

end
