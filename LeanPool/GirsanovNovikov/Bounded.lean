/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import TauCeti.Probability.BrownianMotion.GridExponential.Basic
public import TauCeti.Probability.BrownianMotion.Integral.L2
public import TauCeti.Probability.Distributions.Gaussian.Conditional.ChangeOfMeasure
public import TauCeti.Probability.Finance.SimpleStrategy.Approximation
public import TauCeti.Probability.Finance.SimpleStrategy.Energy
public import TauCeti.Probability.Moments.Determinacy
public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
public import TauCeti.MeasureTheory.Function.Lp.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import LeanPool.MathFin.Probability.Martingales.UnifIntegrableL2
public import TauCeti.Probability.Process.ElementaryDensity
public import TauCeti.Probability.BrownianMotion.Integral.Simple

/-!
# Girsanov's theorem for a bounded adapted drift

Let `W` be a Brownian motion and `u` a bounded predictable drift. Under the probability of density
`exp(∫_0^T u dW - ½ ∫_0^T u²)`, the process `W - ∫_0^· u` is a Brownian motion on `[0, T]`.

## Setting and conventions

* `W` is a pre-Brownian motion relative to a raw filtration `ℱ` under `P`
  (`TauCeti.Probability.IsFilteredPreBrownianReal`): no path continuity and no usual
  conditions. Time is `ℝ≥0`, the horizon `T` is finite, the dimension is one.
* The drift `u` is strongly predictable and bounded, `|u| ≤ K`. Novikov's condition is treated
  in `Novikov` and the dimension `d` in `Vector`, both from the
  results of this file.
* `∫_0^r u dW` is Tau Ceti's predictable `L²` integral `l2Integral r`, read as a function
  (`wienerDriftIntegral`, zero if `u` is not square integrable on `(0, r]`). The energy
  `∫_0^r u²` (`wienerDriftEnergy`) and the drift `∫_0^r u` (`wienerDriftShift`) are pathwise
  Bochner integrals for `TauCeti.Probability.timeMeasure r`, Lebesgue measure on `(0, r]`.
* The density is `Z_r = exp(∫_0^r u dW - ½ ∫_0^r u²)` (`wienerDriftDensity`); the Girsanov
  measure is `Q = P.withDensity (ofReal ∘ Z_T)`.
* "Brownian on `[0, T]` under `Q`" means: for `s ≤ t ≤ T` the increment of `W - ∫_0^· u`
  over `(s, t]` has law `N(0, t - s)` under `Q` and is independent of `ℱ s` under `Q`. Increments
  after `T` are not treated (it would need `Z_T` to be `ℱ T`-measurable up to null sets).

## Main results

* `integral_wienerDriftDensity`: `E Z_T = 1`; `isProbabilityMeasure_withDensity_wienerDriftDensity`.
* `setIntegral_wienerDriftDensity_eq`: the martingale property `∫_A Z_r = ∫_A Z_s` for `s ≤ r`
  and `A ∈ ℱ s`.
* `setIntegral_wienerDriftDensity_mul_exp`: the exponential formula
  `∫_A Z_T e^{c ΔX} = e^{c²(t-s)/2} ∫_A Z_T`, `X = W - ∫_0^· u`.
* `withDensity_wienerDriftDensity_inter_preimage`, `hasLaw_sub_withDensity_wienerDriftDensity`,
  `indep_sub_withDensity_wienerDriftDensity`: **Girsanov's theorem** on `[0, T]`.
* **The integral as a process**:
  `aestronglyMeasurable_wienerDriftIntegral` (adapted up to null sets),
  `wienerDriftIntegral_eq_indicator` (`∫_0^s u dW = ∫_0^t 1_{r ≤ s} u dW` for `s ≤ t`),
  Itô's isometry `lintegral_wienerDriftIntegral_sq`, for differences
  `lintegral_wienerDriftIntegral_sub_sq` and for increments
  `lintegral_wienerDriftIntegral_sub_sq_add`; `wienerDriftIntegral_congr_of_eqOn_Ioc` (the
  integral on the horizon `s` only sees `(0, s]`).

## Proof

1. *Grid likelihoods.* For a simple holding on a monotone grid, `Z_r` is Tau Ceti's
   `gridExponential` of the grid clipped at `r` (`wienerDriftDensity_simpleHolding_ae_eq`). Its
   martingale property (`setLIntegral_ofReal_gridExponential_min`) follows from the one-step
   Gaussian change of law `withDensity_exp_apply_of_indep_gaussian`, applied cell by cell to the
   grid clipped to `[s, r]` (`lintegral_mul_ofReal_gridExponential`); heights of empty clipped
   cells need not be measurable. Its second moment is at most `exp (K² r)`.
2. *Approximation.* Tau Ceti's `exists_simpleHolding_eLpNorm_sub_lt_timeMeasure`, with the
   heights truncated at `±K`, gives grid holdings bounded by `K` that converge to `u` in
   time-product `L²` (`exists_simpleHolding_bounded_eLpNorm_sub_lt`). The integrals converge in
   `L²(P)` by the isometry, the energies in `L¹(P)`; along subsequences the densities converge
   almost surely, and the uniform `L²` bound (through `MathFin`'s uniform integrability) passes
   the martingale identity to the limit.
3. *Exponential formula.* For `v = u + c 1_{(s,t]}`, `Z^v_T = Z^u_T e^{c ΔX - c²(t-s)/2}` and
   `Z^v_s = Z^u_s`; the martingale property for `v` and for `u` gives the formula. Moment
   generating functions determine laws (Tau Ceti's `Measure.ext_of_mgf`), which gives the
   Gaussian law of the increment on every past event.

Neither an Itô formula nor a Lévy characterization is used.
The integral of a simple holding is Tau Ceti's (`BrownianMotion/Integral/Simple.lean`).

## Related formalizations

Tau Ceti treats a constant drift (`BrownianMotion/Girsanov.lean`) and drifts on a finite grid
(`BrownianMotion/GridExponential`), which are used here. In Lean Pool, `LeanPool.MathFin` treats
constant, deterministic and simple drifts, `LeanPool.GinibrePoincare` bounded continuous adapted
drifts, and `LeanPool.KPZDirectedLandscape` a positive density that solves the exponential equation
with a continuous drift. Here the drift is strongly predictable, and the density is the
exponential of the stochastic integral. Upstream MathFinLib also proves scalar Girsanov
under Novikov’s condition. That result is absent from the MathFin snapshot in Lean Pool.
See `MathFinLib.girsanov_of_novikov` in commit
`1c02e5d953da1c98c319920a475fce7af62e324a`. This project uses Tau Ceti’s predictable integral
and develops vector and entropy results alongside the scalar theorem.

## References

* I. V. Girsanov, *On transforming a certain class of stochastic processes by absolutely continuous
  substitution of measures*, Theory Probab. Appl. 5 (1960), 285–301, doi:10.1137/1105027.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, doi:10.1007/978-1-4612-0949-2, §3.5 (Theorem 3.5.1 and the
  bounded case of Novikov's condition).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- An adapted process null at time `0` whose increments `X t - X s`, `s ≤ t`, have law
`N(0, t - s)` and are independent of `ℱ s` is a pre-Brownian motion relative to `ℱ`: the
characterisation of `MeasureTheory.Adapted.isFilteredPreBrownianReal` by the increments. -/
theorem _root_.TauCeti.Probability.isFilteredPreBrownianReal_of_hasLaw_sub {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted ℱ X) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hlaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (X t - X s) (gaussianReal 0 (t - s)) P)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P) :
    IsFilteredPreBrownianReal ℱ X P := by
  refine hX.isFilteredPreBrownianReal (fun t ↦ ?_) hindep
  refine (tsub_zero t ▸ hlaw (zero_le (a := t))).congr ?_
  filter_upwards [h0] with ω hω
  simp [hω]

/-! ### Grid likelihoods on cells with possibly unmeasurable empty cells -/

section Grid

variable {σ : ℕ → ℝ≥0} {η : ℕ → Ω → ℝ} {m : ℕ}

/-- A grid likelihood is known at its last date, when the heights of its nonempty cells are
known at their left endpoints. Heights of empty cells play no role. -/
theorem measurable_gridExponential_of_lt (hW : Adapted ℱ W) (hσ : MonotoneOn σ (Iic m))
    (hη : ∀ j < m, σ j < σ (j + 1) → Measurable[ℱ (σ j)] (η j)) :
    Measurable[ℱ (σ m)] (gridExponential σ η W m) := by
  rw [show gridExponential σ η W m = _ from funext (gridExponential_def σ η W m)]
  apply Measurable.exp
  apply Finset.measurable_sum
  intro j hj
  have hjm : j < m := Finset.mem_range.mp hj
  have hle : σ j ≤ σ (j + 1) := hσ (by simp; omega) (by simp; omega) (by omega)
  rcases hle.lt_or_eq with hlt | heq
  · have hj' := (hη j hjm hlt).mono (ℱ.mono (hσ (by simp; omega) (by simp) hjm.le)) le_rfl
    have h₁ := (hW (σ (j + 1))).mono (ℱ.mono (hσ (by simp; omega) (by simp) hjm)) le_rfl
    have h₀ := (hW (σ j)).mono (ℱ.mono (hσ (by simp; omega) (by simp) hjm.le)) le_rfl
    exact (hj'.mul (h₁.sub h₀)).sub ((hj'.pow_const 2).mul_const _ |>.div_const 2)
  · have hz : (fun ω ↦ η j ω * (W (σ (j + 1)) ω - W (σ j) ω) -
        η j ω ^ 2 * ((σ (j + 1) : ℝ) - σ j) / 2) = fun _ ↦ 0 := by
      funext ω
      rw [heq]
      ring
    rw [hz]
    exact measurable_const

/-- **One normalized exponential step.** A nonnegative weight known at `a` keeps its integral
when multiplied by `exp (η (W b - W a) - η² (b - a) / 2)`, for a height `η` known at `a`.
The height need not be bounded or integrable. -/
theorem lintegral_mul_ofReal_exp_step (hW : IsFilteredPreBrownianReal ℱ W P) {a b : ℝ≥0}
    (hab : a ≤ b) {θ : Ω → ℝ} (hθ : Measurable[ℱ a] θ) {v : Ω → ℝ≥0∞}
    (hv : Measurable[ℱ a] v) :
    ∫⁻ ω, v ω * ENNReal.ofReal (exp (θ ω * (W b ω - W a ω) -
      θ ω ^ 2 * ((b : ℝ) - a) / 2)) ∂P = ∫⁻ ω, v ω ∂P := by
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (exp (θ ω * (W b - W a) ω -
    ((b - a : ℝ≥0) : ℝ) * θ ω ^ 2 / 2))
  have hθm : Measurable θ := hθ.mono (ℱ.le a) le_rfl
  have hY : Measurable (W b - W a) := hW.adapted.measurable.sub hW.adapted.measurable
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  have hQ : ∀ A, MeasurableSet[ℱ a] A → P.withDensity f A = P A := fun A hA ↦
    withDensity_exp_apply_of_indep_gaussian (ℱ.le a) hθ (hW.indep_sub hab)
      (hW.hasLaw_sub_of_le hab) hA
  have htrim : (P.withDensity f).trim (ℱ.le a) = P.trim (ℱ.le a) := by
    refine @Measure.ext Ω (ℱ a) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, hQ A hA]
  have hint : ∫⁻ ω, v ω ∂P.withDensity f = ∫⁻ ω, v ω ∂P := by
    rw [← lintegral_trim (ℱ.le a) hv, htrim, lintegral_trim (ℱ.le a) hv]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (hv.mono (ℱ.le a) le_rfl)] at hint
  rw [← hint]
  refine lintegral_congr fun ω ↦ ?_
  simp only [Pi.mul_apply, f, Pi.sub_apply, NNReal.coe_sub hab, mul_comm (v ω)]
  congr 3
  ring

/-- **Grid likelihoods integrate out.** A nonnegative weight known at the first date keeps its
integral when multiplied by a grid likelihood. Only the heights of nonempty cells need to be
known at their left endpoints, and no height needs to be bounded. -/
theorem lintegral_mul_ofReal_gridExponential (hW : IsFilteredPreBrownianReal ℱ W P)
    (hσ : MonotoneOn σ (Iic m))
    (hη : ∀ j < m, σ j < σ (j + 1) → Measurable[ℱ (σ j)] (η j)) {w : Ω → ℝ≥0∞}
    (hw : Measurable[ℱ (σ 0)] w) :
    ∫⁻ ω, w ω * ENNReal.ofReal (gridExponential σ η W m ω) ∂P = ∫⁻ ω, w ω ∂P := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hσ' : MonotoneOn σ (Iic m) := hσ.mono (Iic_subset_Iic.mpr (Nat.le_succ m))
    have hη' : ∀ j < m, σ j < σ (j + 1) → Measurable[ℱ (σ j)] (η j) :=
      fun j hj ↦ hη j (by omega)
    have hle : σ m ≤ σ (m + 1) := hσ (by simp) (by simp) (Nat.le_succ m)
    have hsplit : ∀ ω, w ω * ENNReal.ofReal (gridExponential σ η W (m + 1) ω) =
        (w ω * ENNReal.ofReal (gridExponential σ η W m ω)) *
          ENNReal.ofReal (exp (η m ω * (W (σ (m + 1)) ω - W (σ m) ω) -
            η m ω ^ 2 * ((σ (m + 1) : ℝ) - σ m) / 2)) := fun ω ↦ by
      rw [gridExponential_succ, ENNReal.ofReal_mul (gridExponential_pos _ _ _ _ _).le, mul_assoc]
    simp_rw [hsplit]
    rcases hle.lt_or_eq with hlt | heq
    · have hv : Measurable[ℱ (σ m)] fun ω ↦
          w ω * ENNReal.ofReal (gridExponential σ η W m ω) :=
        (hw.mono (ℱ.mono (hσ' (by simp) (by simp) (Nat.zero_le m))) le_rfl).mul
          (measurable_gridExponential_of_lt hW.adapted hσ' hη').ennreal_ofReal
      rw [lintegral_mul_ofReal_exp_step hW hle (hη m (by omega) hlt) hv, ih hσ' hη']
    · simp only [heq, sub_self, mul_zero, zero_div, exp_zero, ENNReal.ofReal_one,
        mul_one]
      exact ih hσ' hη'

end Grid

/-! ### Clipped grids -/

section Clipped

variable {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {n : ℕ}

/-- A value at `min x r` splits at an intermediate time `s ≤ r`. -/
theorem apply_min_eq_add_sub {E : Type*} [AddCommGroup E] (f : ℝ≥0 → E) {s r : ℝ≥0}
    (hsr : s ≤ r) (x : ℝ≥0) :
    f (min x r) = f (min x s) + f (max s (min x r)) - f s := by
  rcases le_total x s with hxs | hsx
  · rw [min_eq_left (hxs.trans hsr), min_eq_left hxs, max_eq_left hxs]
    abel
  · rw [min_eq_right hsx, max_eq_right (le_min hsx hsr)]
    abel

/-- A grid likelihood clipped at `r` is the product of the likelihoods clipped at `s ≤ r` and
of the cells clipped to `[s, r]`. -/
theorem gridExponential_min_eq_mul (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (n : ℕ) {s r : ℝ≥0}
    (hsr : s ≤ r) (ω : Ω) :
    gridExponential (fun j ↦ min (τ j) r) a W n ω =
      gridExponential (fun j ↦ min (τ j) s) a W n ω *
        gridExponential (fun j ↦ max s (min (τ j) r)) a W n ω := by
  rw [gridExponential_def, gridExponential_def, gridExponential_def, ← exp_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hW₁ := apply_min_eq_add_sub (fun x ↦ W x ω) hsr (τ (j + 1))
  have hW₀ := apply_min_eq_add_sub (fun x ↦ W x ω) hsr (τ j)
  have ht₁ := apply_min_eq_add_sub (fun x : ℝ≥0 ↦ (x : ℝ)) hsr (τ (j + 1))
  have ht₀ := apply_min_eq_add_sub (fun x : ℝ≥0 ↦ (x : ℝ)) hsr (τ j)
  rw [hW₁, hW₀, ht₁, ht₀]
  ring

/-- Clipping a grid at `s` keeps nonempty cells measurable at their left endpoints. -/
theorem measurable_of_min_lt (ha : ∀ j, Measurable[ℱ (τ j)] (a j)) {s : ℝ≥0} {j : ℕ}
    (h : min (τ j) s < min (τ (j + 1)) s) : Measurable[ℱ (min (τ j) s)] (a j) := by
  have hj : τ j < s := by
    by_contra hc
    rw [min_eq_right (not_lt.mp hc)] at h
    exact (min_le_right _ _).not_gt h
  rw [min_eq_left hj.le]
  exact ha j

/-- Clipping a grid to `[s, r]` keeps nonempty cells measurable at their left endpoints. -/
theorem measurable_of_max_min_lt (ha : ∀ j, Measurable[ℱ (τ j)] (a j)) {s r : ℝ≥0} {j : ℕ}
    (h : max s (min (τ j) r) < max s (min (τ (j + 1)) r)) :
    Measurable[ℱ (max s (min (τ j) r))] (a j) := by
  have hj : τ j < r := by
    by_contra hc
    rw [min_eq_right (not_lt.mp hc)] at h
    exact absurd h (not_lt.mpr (max_le_max le_rfl (min_le_right _ _)))
  rw [min_eq_left hj.le]
  exact (ha j).mono (ℱ.mono (le_max_right _ _)) le_rfl

/-- **Martingale property of a grid likelihood.** On an event known at `s ≤ r`, the
likelihood clipped at `r` has the same integral as the likelihood clipped at `s`. -/
theorem setLIntegral_ofReal_gridExponential_min (hW : IsFilteredPreBrownianReal ℱ W P)
    (hτ : Monotone τ) (ha : ∀ j, Measurable[ℱ (τ j)] (a j)) {s r : ℝ≥0} (hsr : s ≤ r)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (gridExponential (fun j ↦ min (τ j) r) a W n ω) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (gridExponential (fun j ↦ min (τ j) s) a W n ω) ∂P := by
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hX : Measurable[ℱ s] (gridExponential (fun j ↦ min (τ j) s) a W n) :=
    (measurable_gridExponential_of_lt hW.adapted
      (fun i _ j _ hij ↦ min_le_min_right s (hτ hij))
      (fun j _ h ↦ measurable_of_min_lt ha h)).mono (ℱ.mono (min_le_right _ _)) le_rfl
  have hw : Measurable[ℱ (max s (min (τ 0) r))] (A.indicator fun ω ↦
      ENNReal.ofReal (gridExponential (fun j ↦ min (τ j) s) a W n ω)) :=
    (hX.ennreal_ofReal.indicator hA).mono (ℱ.mono (le_max_left _ _)) le_rfl
  have hG := lintegral_mul_ofReal_gridExponential hW (m := n)
    (σ := fun j ↦ max s (min (τ j) r)) (η := a)
    (fun i _ j _ hij ↦ max_le_max le_rfl (min_le_min_right r (hτ hij)))
    (fun j _ h ↦ measurable_of_max_min_lt ha h) hw
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm, ← hG]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [indicator_of_mem hω, gridExponential_min_eq_mul τ a n hsr ω,
      ENNReal.ofReal_mul (gridExponential_pos _ _ _ _ _).le]
  · simp [indicator_of_notMem hω]

/-- **Uniform second moment of bounded grid likelihoods.** It depends only on the height bound
and the horizon, not on the grid. -/
theorem lintegral_enorm_sq_gridExponential_min_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hτ : Monotone τ) (ha : ∀ j, Measurable[ℱ (τ j)] (a j)) {K : ℝ}
    (hK : ∀ j ω, |a j ω| ≤ K) (r : ℝ≥0) :
    ∫⁻ ω, ‖gridExponential (fun j ↦ min (τ j) r) a W n ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (exp (K ^ 2 * r)) := by
  have hσ : Monotone fun j ↦ min (τ j) r := fun i j hij ↦ min_le_min_right r (hτ hij)
  have h2 : ∀ j, ∀ ω, |2 * a j ω| ≤ 2 * K := fun j ω ↦ by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hK j ω) zero_le_two
  have hG := lintegral_mul_ofReal_gridExponential hW (m := n)
    (σ := fun j ↦ min (τ j) r) (η := fun j ω ↦ 2 * a j ω)
    (fun i _ j _ hij ↦ hσ hij) (fun j _ h ↦ (measurable_of_min_lt ha h).const_mul 2)
    (w := fun _ ↦ 1) measurable_const
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at hG
  calc ∫⁻ ω, ‖gridExponential (fun j ↦ min (τ j) r) a W n ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (gridExponential (fun j ↦ min (τ j) r)
          (fun j ω ↦ 2 * a j ω) W n ω) * ENNReal.ofReal (exp (K ^ 2 * r)) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have hpos := (gridExponential_pos (fun j ↦ min (τ j) r) a W n ω).le
        rw [← ENNReal.ofReal_mul (gridExponential_pos _ _ _ _ _).le,
          Real.eNorm_eq_ofReal hpos, ← ENNReal.ofReal_pow hpos]
        apply ENNReal.ofReal_le_ofReal
        refine (gridExponential_sq_le (hσ.monotoneOn _) W ω fun j _ ↦ hK j ω).trans ?_
        apply mul_le_mul_of_nonneg_left _ (gridExponential_pos _ _ _ _ _).le
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
        have h₁ : ((min (τ n) r : ℝ≥0) : ℝ) ≤ r := NNReal.coe_le_coe.mpr (min_le_right _ _)
        have h₀ : (0 : ℝ) ≤ ((min (τ 0) r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        linarith
    _ = ENNReal.ofReal (exp (K ^ 2 * r)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hG, one_mul]

end Clipped

/-! ### The density of a drift -/

section Density

/-- The stochastic integral `∫_0^r u dW`: Tau Ceti's predictable `L²` integral of `u` on the
horizon `r`, taken as a function (a representative of its class). It is `0` when `u` is not
square integrable for the predictable measure on `(0, r]`. -/
def wienerDriftIntegral (hW : IsFilteredPreBrownianReal ℱ W P) (r : ℝ≥0)
    (u : ℝ≥0 → Ω → ℝ) : Ω → ℝ :=
  open Classical in
  if h : MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P r) then
    ⇑(hW.l2Integral r (h.toLp _)) else 0

/-- The energy `∫_0^r u(x)² dx` of a drift on the horizon `r`, path by path. -/
def wienerDriftEnergy (r : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ x, u x ω ^ 2 ∂timeMeasure r

theorem wienerDriftEnergy_nonneg (r : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ wienerDriftEnergy r u ω :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The Doléans exponential `exp(∫_0^r u dW - ½ ∫_0^r u²)` of a drift on the horizon `r`. -/
def wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P) (r : ℝ≥0)
    (u : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  exp (wienerDriftIntegral hW r u ω - wienerDriftEnergy r u ω / 2)

theorem wienerDriftIntegral_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P) {r : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ} (h : MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P r)) :
    wienerDriftIntegral hW r u = hW.l2Integral r (h.toLp _) := by
  simp [wienerDriftIntegral, h]

theorem wienerDriftDensity_pos (hW : IsFilteredPreBrownianReal ℱ W P) (r : ℝ≥0)
    (u : ℝ≥0 → Ω → ℝ) (ω : Ω) : 0 < wienerDriftDensity hW r u ω :=
  exp_pos _

/-- A bounded strongly predictable process is square integrable on every finite horizon. -/
theorem memLp_uncurry_of_bound [IsFiniteMeasure P] {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K) (r : ℝ≥0) :
    MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P r) :=
  MemLp.of_bound hu.aestronglyMeasurable K (ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs]
    exact hK p.1 p.2)

/-- A height known at `s` on the cell `(s, t]` is strongly predictable. -/
theorem isStronglyPredictable_indicator_Ioc {s t : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ s] ξ) :
    IsStronglyPredictable ℱ fun x ω ↦ (Ioc s t).indicator (fun _ ↦ ξ ω) x := by
  have h := TauCeti.Finance.isStronglyPredictable_simpleHolding (ℱ := ℱ)
    (τ := fun j ↦ if j = 0 then s else t) (n := 1) (a := fun _ ↦ ξ) (by
      intro j hj
      obtain rfl : j = 0 := by omega
      simpa using hξ)
  have heq : (fun x ω ↦ (Ioc s t).indicator (fun _ ↦ ξ ω) x) =
      TauCeti.Finance.simpleHolding (fun j ↦ if j = 0 then s else t) 1 (fun _ ↦ ξ) := by
    funext x ω
    simp [TauCeti.Finance.simpleHolding_def]
  rw [heq]
  exact h

/-- On a monotone grid, the square of a simple holding is the holding of the squared heights. -/
theorem sq_simpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (x : ℝ≥0) (ω : Ω) :
    TauCeti.Finance.simpleHolding τ n a x ω ^ 2 =
      TauCeti.Finance.simpleHolding τ n (fun j ω ↦ a j ω ^ 2) x ω := by
  by_cases hx : x ∈ Ioc (τ 0) (τ n)
  · obtain ⟨j, hj, hjx⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hx
    rw [TauCeti.Finance.simpleHolding_of_mem_Ioc hτ hj hjx,
      TauCeti.Finance.simpleHolding_of_mem_Ioc hτ hj hjx]
  · rw [TauCeti.Finance.simpleHolding_of_notMem_Ioc hτ hx,
      TauCeti.Finance.simpleHolding_of_notMem_Ioc hτ hx]
    ring

/-- The time integral of a simple holding on the horizon `r` uses the clipped cell lengths. -/
theorem integral_simpleHolding_timeMeasure {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : Monotone τ) (r : ℝ≥0) (ω : Ω) :
    ∫ x, TauCeti.Finance.simpleHolding τ n a x ω ∂timeMeasure r =
      ∑ j ∈ Finset.range n,
        a j ω * (((min (τ (j + 1)) r : ℝ≥0) : ℝ) - (min (τ j) r : ℝ≥0)) := by
  simp only [TauCeti.Finance.simpleHolding_def]
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_const (a j ω)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_comm, measureReal_def,
    timeMeasure_Ioc, ENNReal.toReal_ofReal']
  congr 1
  have hle : τ j ≤ τ (j + 1) := hτ (Nat.le_succ j)
  rcases le_total (τ j) r with hjr | hrj
  · rw [min_eq_left hjr, max_eq_left]
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (le_min hle hjr))
  · rw [min_eq_right hrj, min_eq_right (hrj.trans hle), max_eq_right, sub_self]
    exact sub_nonpos.mpr (NNReal.coe_le_coe.mpr hrj)

/-- On a monotone grid with bounded heights known at their left endpoints, the density of a
simple holding is the grid likelihood clipped at the horizon. -/
theorem wienerDriftDensity_simpleHolding_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : Monotone τ)
    (ha : ∀ j, StronglyMeasurable[ℱ (τ j)] (a j)) {K : ℝ} (hK : ∀ j ω, |a j ω| ≤ K)
    (r : ℝ≥0) :
    wienerDriftDensity hW r (TauCeti.Finance.simpleHolding τ n a) =ᵐ[P]
      gridExponential (fun j ↦ min (τ j) r) a W n := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmem : MemLp (Function.uncurry (TauCeti.Finance.simpleHolding τ n a)) 2
      (ℱ.predictableMeasure P r) :=
    TauCeti.Finance.memLp_simpleHolding_predictableMeasure (fun j _ ↦ ha j)
      (fun j _ ↦ MemLp.of_bound ((ha j).mono (ℱ.le _)).aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK j ω)) r
  filter_upwards [hW.coeFn_l2Integral_simpleHolding (fun i _ j _ hij ↦ hτ hij)
    (fun j _ ↦ ha j) r hmem] with ω hω
  rw [wienerDriftDensity, wienerDriftIntegral_of_memLp hW hmem, hω, gridExponential_def,
    wienerDriftEnergy]
  simp_rw [sq_simpleHolding (fun i _ j _ hij ↦ hτ hij)]
  rw [integral_simpleHolding_timeMeasure hτ, TauCeti.Finance.simpleGains_def,
    Finset.sum_div, ← Finset.sum_sub_distrib]

end Density

/-! ### Bounded grid approximations -/

section Approximation

/-- The value truncation `x ↦ max (-K) (min x K)`, which is `1`-Lipschitz. -/
theorem abs_max_neg_min_sub_le (K x y : ℝ) :
    |max (-K) (min x K) - max (-K) (min y K)| ≤ |x - y| := by
  calc |max (-K) (min x K) - max (-K) (min y K)|
      = |max (min x K) (-K) - max (min y K) (-K)| := by rw [max_comm (-K), max_comm (-K)]
    _ ≤ |min x K - min y K| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |x - y| |K - K| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - y| := by simp

/-- **Bounded grid approximation.** A strongly predictable process bounded by `K ≥ 0` is the
limit in time-product `L²` of simple holdings on globally monotone grids whose heights are
bounded by `K` and known at their left endpoints. -/
theorem exists_simpleHolding_bounded_eLpNorm_sub_lt [IsFiniteMeasure P] {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x ω, |u x ω| ≤ K)
    (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ), Monotone τ ∧
      (∀ j, StronglyMeasurable[ℱ (τ j)] (a j)) ∧ (∀ j ω, |a j ω| ≤ K) ∧
      eLpNorm (fun p ↦ TauCeti.Finance.simpleHolding τ n a p.1 p.2 - u p.1 p.2) 2
        ((timeMeasure T).prod P) < ε := by
  have hmem : MemLp (Function.uncurry u) 2 ((timeMeasure T).prod P) :=
    (ℱ.memLp_predictableMeasure_iff P hu T 2).mp (memLp_uncurry_of_bound hu hK T)
  obtain ⟨n, τ, a, C, -, hτ, ha, -, herr⟩ :=
    ℱ.exists_simpleHolding_eLpNorm_sub_lt_timeMeasure P T hu hmem hε
  let c : ℝ → ℝ := fun x ↦ max (-K) (min x K)
  have ha' : ∀ j, StronglyMeasurable[ℱ (τ (min j n))]
      (fun ω ↦ if j < n then c (a j ω) else 0) := fun j ↦ by
    by_cases hj : j < n
    · simp only [hj, ↓reduceIte]
      rw [min_eq_left hj.le]
      exact (continuous_const.max (continuous_id.min continuous_const)).comp_stronglyMeasurable
        (ha j hj)
    · simp only [hj, ↓reduceIte]
      exact stronglyMeasurable_const
  have hmeas : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      TauCeti.Finance.simpleHolding (fun j ↦ τ (min j n)) n
        (fun j ω ↦ if j < n then c (a j ω) else 0) p.1 p.2 - u p.1 p.2) := by
    simpa only [Pi.sub_def, Function.uncurry_def] using
      (TauCeti.Finance.isStronglyPredictable_simpleHolding (ℱ := ℱ) fun j _ ↦ ha' j).sub hu
  refine ⟨n, fun j ↦ τ (min j n), fun j ω ↦ if j < n then c (a j ω) else 0,
    fun i j hij ↦ hτ.monotoneOn (by simp) (by simp) (min_le_min_right n hij), ha',
    fun j ω ↦ ?_, lt_of_le_of_lt (eLpNorm_mono
      (hmeas.mono ℱ.predictable_le_prod).aestronglyMeasurable fun p ↦ ?_) herr⟩
  · by_cases hj : j < n
    · simp only [hj, ↓reduceIte, c]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self hK0) (min_le_right _ _)⟩
    · simp [hj, hK0]
  · have hτ' : MonotoneOn τ (Set.Iic n) := hτ.monotoneOn
    have hτ'' : MonotoneOn (fun j ↦ τ (min j n)) (Set.Iic n) :=
      fun i _ j _ hij ↦ hτ' (by simp) (by simp) (min_le_min_right n hij)
    have hcu : c (u p.1 p.2) = u p.1 p.2 := by
      have := abs_le.mp (hK p.1 p.2)
      simp only [c]
      rw [min_eq_left this.2, max_eq_right this.1]
    simp only [Real.norm_eq_abs]
    by_cases hx : p.1 ∈ Ioc (τ 0) (τ n)
    · obtain ⟨j, hj, hjx⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hx
      have hjx' : p.1 ∈ Ioc (τ (min j n)) (τ (min (j + 1) n)) := by
        rwa [min_eq_left hj.le, min_eq_left hj]
      rw [TauCeti.Finance.simpleHolding_of_mem_Ioc hτ'' hj hjx',
        TauCeti.Finance.simpleHolding_of_mem_Ioc hτ' hj hjx]
      simp only [hj, ↓reduceIte]
      calc |c (a j p.2) - u p.1 p.2| = |c (a j p.2) - c (u p.1 p.2)| := by rw [hcu]
        _ ≤ |a j p.2 - u p.1 p.2| := abs_max_neg_min_sub_le K _ _
    · have hx' : p.1 ∉ Ioc (τ (min 0 n)) (τ (min n n)) := by simpa using hx
      rw [TauCeti.Finance.simpleHolding_of_notMem_Ioc hτ'' hx',
        TauCeti.Finance.simpleHolding_of_notMem_Ioc hτ' hx]

end Approximation

/-! ### Passage to the limit -/

section Limit

/-- A simple holding with heights bounded by `K ≥ 0` is bounded by `K`. -/
theorem abs_simpleHolding_le {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ j ω, |a j ω| ≤ K)
    (x : ℝ≥0) (ω : Ω) : |TauCeti.Finance.simpleHolding τ n a x ω| ≤ K := by
  by_cases hx : x ∈ Ioc (τ 0) (τ n)
  · obtain ⟨j, hj, hjx⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hx
    rw [TauCeti.Finance.simpleHolding_of_mem_Ioc hτ hj hjx]
    exact hK j ω
  · rw [TauCeti.Finance.simpleHolding_of_notMem_Ioc hτ hx, abs_zero]
    exact hK0

theorem stronglyMeasurable_wienerDriftIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (r : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) : StronglyMeasurable (wienerDriftIntegral hW r u) := by
  unfold wienerDriftIntegral
  split_ifs
  · exact Lp.stronglyMeasurable _
  · exact stronglyMeasurable_const

theorem stronglyMeasurable_wienerDriftEnergy {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) (r : ℝ≥0) :
    StronglyMeasurable (wienerDriftEnergy r u) := by
  have h : StronglyMeasurable (Function.uncurry fun x ω ↦ u x ω ^ 2) :=
    ((hu.mono ℱ.predictable_le_prod).pow 2)
  exact h.integral_prod_left

/-- Time-product `L²` approximation of a bounded drift gives convergence in probability of the
drift integrals on every shorter horizon. -/
theorem tendstoInMeasure_wienerDriftIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K)
    {h : ℕ → ℝ≥0 → Ω → ℝ} (hh : ∀ k, IsStronglyPredictable ℱ (h k)) {L : ℝ}
    (hL : ∀ k x ω, |h k x ω| ≤ L) {q r : ℝ≥0} (hqr : q ≤ r)
    (hlim : Tendsto (fun k ↦ eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 2
      ((timeMeasure r).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ wienerDriftIntegral hW q (h k)) atTop
      (wienerDriftIntegral hW q u) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmem := fun k ↦ memLp_uncurry_of_bound (P := P) (hh k) (hL k) q
  have hmu := memLp_uncurry_of_bound (P := P) hu hK q
  have heq : (fun k ↦ wienerDriftIntegral hW q (h k)) =
      fun k ↦ ⇑(hW.l2Integral q ((hmem k).toLp _)) :=
    funext fun k ↦ wienerDriftIntegral_of_memLp hW (hmem k)
  rw [heq, wienerDriftIntegral_of_memLp hW hmu]
  refine tendstoInMeasure_of_tendsto_Lp ((hW.l2Integral q).continuous.tendsto _ |>.comp ?_)
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem _ hmu).2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun k ↦ ?_
  have hs : StronglyMeasurable[ℱ.predictable]
      (Function.uncurry (h k) - Function.uncurry u) := StronglyMeasurable.sub (hh k) hu
  rw [ℱ.predictableMeasure_def, eLpNorm_trim ℱ.predictable_le_prod hs]
  exact eLpNorm_mono_measure _ (Measure.prod_mono (timeMeasure_mono hqr) le_rfl)

/-- Time-product `L²` approximation of a bounded drift by bounded processes gives convergence
in probability of the energies on every shorter horizon. -/
theorem tendstoInMeasure_wienerDriftEnergy [IsFiniteMeasure P]
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K)
    {h : ℕ → ℝ≥0 → Ω → ℝ} (hh : ∀ k, IsStronglyPredictable ℱ (h k)) {L : ℝ}
    (hL : ∀ k x ω, |h k x ω| ≤ L) {q r : ℝ≥0} (hqr : q ≤ r)
    (hlim : Tendsto (fun k ↦ eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 2
      ((timeMeasure r).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ wienerDriftEnergy q (h k)) atTop (wienerDriftEnergy q u) := by
  set μ := (timeMeasure r).prod P
  set M : ℝ≥0∞ := ENNReal.ofReal (|K| + |L|)
  set C : ℝ≥0∞ := M * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have hlim' : Tendsto (fun k ↦ C * eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 2 μ) atTop
      (𝓝 0) := by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ ↦ bot_le) fun k ↦ ?_
  have hd : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ h k p.1 p.2 - u p.1 p.2) :=
    (StronglyMeasurable.sub (hh k) hu).mono ℱ.predictable_le_prod
  have hpt (ω : Ω) : ‖wienerDriftEnergy q (h k) ω - wienerDriftEnergy q u ω‖ₑ ≤
      ∫⁻ x, M * ‖h k x ω - u x ω‖ₑ ∂timeMeasure q := by
    have hint (v : ℝ≥0 → Ω → ℝ) (hv : IsStronglyPredictable ℱ v) {B : ℝ}
        (hB : ∀ x ω, |v x ω| ≤ B) : Integrable (fun x ↦ v x ω ^ 2) (timeMeasure q) := by
      refine Integrable.of_bound (C := B ^ 2) ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (((hv.mono ℱ.predictable_le_prod).pow 2).comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB x ω) 2
    rw [wienerDriftEnergy, wienerDriftEnergy, ← integral_sub (hint _ (hh k) (hL k))
      (hint _ hu hK)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    have hfac : h k x ω ^ 2 - u x ω ^ 2 = (h k x ω - u x ω) * (h k x ω + u x ω) := by ring
    rw [hfac, eNorm_mul, mul_comm]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans ?_)
    have h₁ := (hL k x ω).trans (le_abs_self L)
    have h₂ := (hK x ω).trans (le_abs_self K)
    linarith
  calc eLpNorm (fun ω ↦ wienerDriftEnergy q (h k) ω - wienerDriftEnergy q u ω) 1 P
      = ∫⁻ ω, ‖wienerDriftEnergy q (h k) ω - wienerDriftEnergy q u ω‖ₑ ∂P :=
        eLpNorm_one_eq_lintegral_eNorm (((stronglyMeasurable_wienerDriftEnergy (hh k) q).sub
          (stronglyMeasurable_wienerDriftEnergy hu q)).aestronglyMeasurable)
    _ ≤ ∫⁻ ω, ∫⁻ x, M * ‖h k x ω - u x ω‖ₑ ∂timeMeasure q ∂P := lintegral_mono hpt
    _ = ∫⁻ p, M * ‖h k p.1 p.2 - u p.1 p.2‖ₑ ∂(timeMeasure q).prod P :=
        (lintegral_prod_symm _ (hd.measurable.eNorm.const_mul M).aemeasurable).symm
    _ = M * eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 1 ((timeMeasure q).prod P) := by
        rw [lintegral_const_mul _ hd.measurable.eNorm,
          eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable]
    _ ≤ M * eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 1 μ := by
        exact mul_le_mul_right (eLpNorm_mono_measure (fun p : ℝ≥0 × Ω ↦ h k p.1 p.2 - u p.1 p.2)
          (show (timeMeasure q).prod P ≤ (timeMeasure r).prod P from
            Measure.prod_mono (timeMeasure_mono hqr) le_rfl)) M
    _ ≤ M * (eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 2 μ *
          μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) := by
        exact mul_le_mul_right
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hd.aestronglyMeasurable) M
    _ = C * eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 2 μ := by
        simp only [C]
        ring


/-- A real function with a finite second lower moment is in `L²`, with the same bound on its
second moment. -/
theorem memLp_two_and_integral_sq_le_of_lintegral {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C) :
    MemLp f 2 P ∧ ∫ ω, f ω ^ 2 ∂P ≤ C := by
  have hsq : ∀ ω, ENNReal.ofReal (f ω ^ 2) = ‖f ω‖ₑ ^ 2 := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ⟨(memLp_two_iff_integrable_sq hf).mpr ⟨hf.pow 2, ?_⟩, ?_⟩
  · refine (lt_of_le_of_lt (le_of_eq ?_) (hC.trans_lt ENNReal.ofReal_lt_top))
    refine lintegral_congr fun ω ↦ ?_
    rw [← hsq, Real.eNorm_eq_ofReal (sq_nonneg _)]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (f ω)) (hf.pow 2)]
    simp_rw [hsq]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hC

/-- **The density is a martingale.** For a bounded strongly predictable drift `u`, `s ≤ r`
and an event `A` known at `s`, the densities on the horizons `r` and `s` have the same
integral on `A`. -/
theorem setIntegral_wienerDriftDensity_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K)
    {s r : ℝ≥0} (hsr : s ≤ r) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, wienerDriftDensity hW r u ω ∂P = ∫ ω in A, wienerDriftDensity hW s u ω ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set K₀ := max K 0
  have hK₀ : ∀ x ω, |u x ω| ≤ K₀ := fun x ω ↦ (hK x ω).trans (le_max_left _ _)
  have hK₀0 : 0 ≤ K₀ := le_max_right _ _
  have happrox : ∀ k : ℕ, ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ), Monotone τ ∧
      (∀ j, StronglyMeasurable[ℱ (τ j)] (a j)) ∧ (∀ j ω, |a j ω| ≤ K₀) ∧
      eLpNorm (fun p ↦ TauCeti.Finance.simpleHolding τ n a p.1 p.2 - u p.1 p.2) 2
        ((timeMeasure r).prod P) < (k : ℝ≥0∞)⁻¹ := fun k ↦
    exists_simpleHolding_bounded_eLpNorm_sub_lt hu hK₀0 hK₀ r
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  choose n τ a hτ ha haK herr using happrox
  set h : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ TauCeti.Finance.simpleHolding (τ k) (n k) (a k)
  have hh : ∀ k, IsStronglyPredictable ℱ (h k) := fun k ↦
    TauCeti.Finance.isStronglyPredictable_simpleHolding fun j _ ↦ ha k j
  have hhK : ∀ k x ω, |h k x ω| ≤ K₀ := fun k ↦
    abs_simpleHolding_le ((hτ k).monotoneOn _) hK₀0 (haK k)
  have hlim : Tendsto (fun k ↦ eLpNorm (fun p ↦ h k p.1 p.2 - u p.1 p.2) 2
      ((timeMeasure r).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun k ↦ (herr k).le
  set G : ℝ≥0 → ℕ → Ω → ℝ := fun q k ↦
    gridExponential (fun j ↦ min (τ k j) q) (a k) W (n k)
  have hGm : ∀ q k, Measurable (G q k) := fun q k ↦
    (measurable_gridExponential_of_lt hW.adapted
      (fun i _ j _ hij ↦ min_le_min_right q (hτ k hij))
      (fun j _ hj ↦ measurable_of_min_lt (fun j ↦ (ha k j).measurable) hj)).mono
      (ℱ.le _) le_rfl
  have hGeq : ∀ q k, wienerDriftDensity hW q (h k) =ᵐ[P] G q k := fun q k ↦
    wienerDriftDensity_simpleHolding_ae_eq hW (hτ k) (ha k) (haK k) q
  have hGsq : ∀ q k, MemLp (G q k) 2 P ∧ ∫ ω, G q k ω ^ 2 ∂P ≤ exp (K₀ ^ 2 * q) :=
    fun q k ↦ memLp_two_and_integral_sq_le_of_lintegral (hGm q k).aestronglyMeasurable
      (exp_pos _).le (lintegral_enorm_sq_gridExponential_min_le hW (hτ k)
        (fun j ↦ (ha k j).measurable) (haK k) q)
  have hsub : ∀ q ≤ r, ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ G q (ns (ms k)) ω) atTop
        (𝓝 (wienerDriftDensity hW q u ω)) := by
    intro q hqr ns hns
    obtain ⟨m₁, hm₁, hae₁⟩ :=
      ((tendstoInMeasure_wienerDriftIntegral hW hu hK₀ hh hhK hqr hlim).comp
        hns).exists_seq_tendsto_ae
    obtain ⟨m₂, hm₂, hae₂⟩ :=
      ((tendstoInMeasure_wienerDriftEnergy hu hK₀ hh hhK hqr hlim).comp
        (hns.comp hm₁.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨m₁ ∘ m₂, ?_⟩
    filter_upwards [hae₁, hae₂, ae_all_iff.2 fun k ↦ hGeq q k] with ω h₁ h₂ h₃
    have h₄ := ((h₁.comp hm₂.tendsto_atTop).sub (h₂.div_const 2)).rexp
    refine h₄.congr fun k ↦ ?_
    rw [← h₃]
    rfl
  have hconv : ∀ q ≤ r, Tendsto (fun k ↦ ∫ ω in A, G q k ω ∂P) atTop
      (𝓝 (∫ ω in A, wienerDriftDensity hW q u ω ∂P)) := by
    intro q hqr
    obtain ⟨ms, hms⟩ := hsub q hqr id tendsto_id
    have hg2 : MemLp (wienerDriftDensity hW q u) 2 P :=
      MathFin.memLp_two_of_subseq_ae_of_sq_bound (fun k ↦ (hGsq q k).1) (hGm q)
        (fun k ↦ (hGsq q k).2) ⟨ms, hms⟩
    exact MathFin.tendsto_setIntegral_of_subseq_ae_of_sq_bound (fun k ↦ (hGsq q k).1)
      (fun k ↦ (hGsq q k).2) (hg2.mono_exponent (by norm_num)) (hsub q hqr) A
  have hstep : ∀ k, ∫ ω in A, G r k ω ∂P = ∫ ω in A, G s k ω ∂P := by
    intro k
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω ↦ (gridExponential_pos _ _ _ _ _).le)
        (hGm r k).aestronglyMeasurable.restrict,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω ↦ (gridExponential_pos _ _ _ _ _).le)
        (hGm s k).aestronglyMeasurable.restrict,
      setLIntegral_ofReal_gridExponential_min hW (hτ k) (fun j ↦ (ha k j).measurable) hsr hA]
  exact tendsto_nhds_unique ((hconv r le_rfl).congr hstep) (hconv s hsr)

end Limit

/-! ### The exponential formula -/

section Exponential

/-- The drift `∫_0^r u(x) dx` of a process, path by path. -/
def wienerDriftShift (r : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ x, u x ω ∂timeMeasure r

theorem integrable_timeSection_of_bound {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) {K : ℝ}
    (hK : ∀ x ω, |u x ω| ≤ K) (r : ℝ≥0) (ω : Ω) :
    Integrable (fun x ↦ u x ω) (timeMeasure r) :=
  Integrable.of_bound (C := K) (((hu.mono ℱ.predictable_le_prod).comp_measurable
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hK x ω)

theorem stronglyMeasurable_wienerDriftShift {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) (r : ℝ≥0) :
    StronglyMeasurable (wienerDriftShift r u) :=
  (hu.mono ℱ.predictable_le_prod).integral_prod_left

/-- The increment of the drift over `(s, t]`, as an integral on a longer horizon. -/
theorem wienerDriftShift_sub {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) {K : ℝ}
    (hK : ∀ x ω, |u x ω| ≤ K) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (ω : Ω) :
    wienerDriftShift t u ω - wienerDriftShift s u ω =
      ∫ x, (Ioc s t).indicator (fun _ ↦ (1 : ℝ)) x * u x ω ∂timeMeasure T := by
  have hi := integrable_timeSection_of_bound hu hK T ω
  have h0s : (0 : ℝ≥0) ≤ s := zero_le
  rw [wienerDriftShift, wienerDriftShift, ← timeMeasure_restrict_of_le htT,
    ← timeMeasure_restrict_of_le (hst.trans htT), ← Ioc_union_Ioc_eq_Ioc h0s hst,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn
      hi.integrableOn, add_sub_cancel_left, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioc s t <;> simp [hx]

/-- The stochastic integral on the horizon `s` only sees the integrand on `(0, s]`. -/
theorem wienerDriftIntegral_congr_of_eqOn_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    {u v : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) (hv : IsStronglyPredictable ℱ v)
    {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K) (hK' : ∀ x ω, |v x ω| ≤ K) {s : ℝ≥0}
    (huv : ∀ x ∈ Ioc 0 s, ∀ ω, v x ω = u x ω) :
    wienerDriftIntegral hW s v = wienerDriftIntegral hW s u := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmu := memLp_uncurry_of_bound (P := P) hu hK s
  have hmv := memLp_uncurry_of_bound (P := P) hv hK' s
  have hae : Function.uncurry v =ᵐ[ℱ.predictableMeasure P s] Function.uncurry u := by
    rw [ℱ.ae_eq_predictableMeasure_iff (P := P) hv.measurable hu.measurable s]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioc_timeMeasure s)] with p hp
    exact huv p.1 hp p.2
  rw [wienerDriftIntegral_of_memLp hW hmv, wienerDriftIntegral_of_memLp hW hmu,
    MemLp.toLp_congr hmv hmu hae]

/-- The density on the horizon `s` only sees the drift on `(0, s]`. -/
theorem wienerDriftDensity_congr (hW : IsFilteredPreBrownianReal ℱ W P)
    {u v : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) (hv : IsStronglyPredictable ℱ v)
    {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K) (hK' : ∀ x ω, |v x ω| ≤ K) {s : ℝ≥0}
    (huv : ∀ x ∈ Ioc 0 s, ∀ ω, v x ω = u x ω) :
    wienerDriftDensity hW s v = wienerDriftDensity hW s u := by
  have hE : wienerDriftEnergy s v = wienerDriftEnergy s u := by
    funext ω
    refine integral_congr_ae ?_
    rw [timeMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [huv x hx ω]
  funext ω
  rw [wienerDriftDensity, wienerDriftDensity,
    wienerDriftIntegral_congr_of_eqOn_Ioc hW hu hv hK hK' huv, hE]

/-- **The exponential formula.** For a bounded strongly predictable drift `u`, times
`s ≤ t ≤ T`, an event `A` known at `s` and a real `c`, the density on the horizon `T` gives the
increment of `W - ∫ u` over `(s, t]` the conditional moment generating function
`exp (c² (t - s) / 2)` of `N(0, t - s)`. -/
theorem setIntegral_wienerDriftDensity_mul_exp (hW : IsFilteredPreBrownianReal ℱ W P)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (c : ℝ) :
    ∫ ω in A, wienerDriftDensity hW T u ω * exp (c * ((W t ω - wienerDriftShift t u ω) -
      (W s ω - wienerDriftShift s u ω))) ∂P =
      exp (c ^ 2 * ((t : ℝ) - s) / 2) * ∫ ω in A, wienerDriftDensity hW T u ω ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set e : ℝ≥0 → ℝ := fun x ↦ (Ioc s t).indicator (fun _ ↦ (1 : ℝ)) x
  set v : ℝ≥0 → Ω → ℝ := fun x ω ↦ u x ω + c * e x
  have he : IsStronglyPredictable ℱ fun x (_ : Ω) ↦ e x :=
    isStronglyPredictable_indicator_Ioc (ξ := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
  have hv : IsStronglyPredictable ℱ v :=
    hu.add (show IsStronglyPredictable ℱ fun x (_ : Ω) ↦ c * e x from he.const_mul c)
  have he1 : ∀ x, |e x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Ioc s t <;> simp [e, hx]
  have hvK : ∀ x ω, |v x ω| ≤ K + |c| := fun x ω ↦ by
    refine (abs_add_le _ _).trans (add_le_add (hK x ω) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) (he1 x)
  have hmu := memLp_uncurry_of_bound (P := P) hu hK T
  have hmv := memLp_uncurry_of_bound (P := P) hv hvK T
  -- The integral of the shifted drift.
  have hI : wienerDriftIntegral hW T v =ᵐ[P]
      fun ω ↦ wienerDriftIntegral hW T u ω + c * (W t ω - W s ω) := by
    let R : Lp ℝ 2 (ℱ.predictableMeasure P T) := indicatorConstLp 2
      (measurableSet_predictable_Ioc_prod s t (𝓕 := ℱ) MeasurableSet.univ) (measure_ne_top _ _) c
    have hsplit : hmv.toLp (Function.uncurry v) = hmu.toLp (Function.uncurry u) + R := by
      apply Lp.ext
      filter_upwards [hmv.coeFn_toLp, Lp.coeFn_add (hmu.toLp (Function.uncurry u)) R,
        hmu.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (c := c)
          (hs := measurableSet_predictable_Ioc_prod s t (𝓕 := ℱ) MeasurableSet.univ)
          (hμs := measure_ne_top (ℱ.predictableMeasure P T) _)] with p h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.add_apply, h₃, h₄]
      by_cases hp : p.1 ∈ Ioc s t
      · rw [Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ p.2))]
        simp [v, e, Function.uncurry, Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem (fun h : p ∈ Ioc s t ×ˢ univ ↦ hp h.1)]
        simp [v, e, Function.uncurry, Set.indicator_of_notMem hp]
    rw [wienerDriftIntegral_of_memLp hW hmv, wienerDriftIntegral_of_memLp hW hmu, hsplit,
      map_add]
    filter_upwards [Lp.coeFn_add (hW.l2Integral T (hmu.toLp _)) (hW.l2Integral T R),
      hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le hst htT MeasurableSet.univ c]
      with ω h₁ h₂
    rw [h₁, Pi.add_apply, h₂]
    simp
  -- The energy of the shifted drift.
  have hE : ∀ ω, wienerDriftEnergy T v ω = wienerDriftEnergy T u ω +
      2 * c * (wienerDriftShift t u ω - wienerDriftShift s u ω) + c ^ 2 * ((t : ℝ) - s) := by
    intro ω
    have hiu := integrable_timeSection_of_bound hu hK T ω
    have hie : Integrable e (timeMeasure T) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
    have hsq : ∀ x, v x ω ^ 2 = u x ω ^ 2 + 2 * c * (e x * u x ω) + c ^ 2 * e x := by
      intro x
      have hee : e x ^ 2 = e x := by by_cases hx : x ∈ Ioc s t <;> simp [e, hx]
      simp only [v]
      linear_combination c ^ 2 * hee
    have hint_e : ∫ x, e x ∂timeMeasure T = (t : ℝ) - s := by
      rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one, measureReal_def,
        timeMeasure_Ioc, min_eq_left htT, ENNReal.toReal_ofReal]
      exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have hiu2 : Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T) :=
      Integrable.of_bound (C := K ^ 2) (hiu.aestronglyMeasurable.pow 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK x ω) 2)
    have hieu : Integrable (fun x ↦ e x * u x ω) (timeMeasure T) :=
      hiu.bdd_mul hie.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact he1 x)
    rw [wienerDriftEnergy, wienerDriftEnergy, wienerDriftShift_sub hu hK hst htT]
    simp_rw [hsq]
    rw [integral_add (f := fun x ↦ u x ω ^ 2 + 2 * c * (e x * u x ω))
      (g := fun x ↦ c ^ 2 * e x) (hiu2.add (hieu.const_mul _)) (hie.const_mul _),
      integral_add (f := fun x ↦ u x ω ^ 2) (g := fun x ↦ 2 * c * (e x * u x ω)) hiu2
        (hieu.const_mul _), integral_const_mul, integral_const_mul, hint_e]
  -- The shifted density.
  have hZ : wienerDriftDensity hW T v =ᵐ[P] fun ω ↦ wienerDriftDensity hW T u ω *
      exp (c * ((W t ω - wienerDriftShift t u ω) - (W s ω - wienerDriftShift s u ω))) *
        exp (-(c ^ 2 * ((t : ℝ) - s) / 2)) := by
    filter_upwards [hI] with ω hω
    rw [wienerDriftDensity, wienerDriftDensity, hω, hE, ← exp_add, ← exp_add]
    congr 1
    ring
  -- The two martingale steps and the congruence on `(0, s]`.
  have hcongr : wienerDriftDensity hW s v = wienerDriftDensity hW s u :=
    wienerDriftDensity_congr hW hu hv (K := K + |c|)
      (fun x ω ↦ (hK x ω).trans (le_add_of_nonneg_right (abs_nonneg c))) hvK
      (fun x hx ω ↦ by
        have : x ∉ Ioc s t := fun h ↦ not_le.mpr h.1 hx.2
        simp [v, e, this])
  have hmart : ∫ ω in A, wienerDriftDensity hW T v ω ∂P =
      ∫ ω in A, wienerDriftDensity hW T u ω ∂P := by
    rw [setIntegral_wienerDriftDensity_eq hW hv hvK (hst.trans htT) hA, hcongr,
      setIntegral_wienerDriftDensity_eq hW hu hK (hst.trans htT) hA]
  calc ∫ ω in A, wienerDriftDensity hW T u ω * exp (c * ((W t ω - wienerDriftShift t u ω) -
        (W s ω - wienerDriftShift s u ω))) ∂P
      = ∫ ω in A, (wienerDriftDensity hW T u ω * exp (c * ((W t ω - wienerDriftShift t u ω) -
          (W s ω - wienerDriftShift s u ω))) * exp (-(c ^ 2 * ((t : ℝ) - s) / 2))) *
            exp (c ^ 2 * ((t : ℝ) - s) / 2) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only
        rw [mul_assoc _ (exp _), ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = (∫ ω in A, wienerDriftDensity hW T v ω ∂P) * exp (c ^ 2 * ((t : ℝ) - s) / 2) := by
        rw [integral_mul_const, integral_congr_ae (ae_restrict_of_ae hZ)]
    _ = _ := by rw [hmart, mul_comm]

end Exponential

/-! ### Girsanov's theorem -/

section Girsanov

variable {u : ℝ≥0 → Ω → ℝ} {K : ℝ}

theorem measurable_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (T : ℝ≥0) : Measurable (wienerDriftDensity hW T u) :=
  ((stronglyMeasurable_wienerDriftIntegral hW T u).measurable.sub
    ((stronglyMeasurable_wienerDriftEnergy hu T).measurable.div_const 2)).exp

/-- On the horizon `0` the density is `1`. -/
theorem wienerDriftDensity_zero_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (u : ℝ≥0 → Ω → ℝ) : wienerDriftDensity hW 0 u =ᵐ[P] 1 := by
  have hI : wienerDriftIntegral hW 0 u =ᵐ[P] 0 := by
    unfold wienerDriftIntegral
    split_ifs
    · rw [IsFilteredPreBrownianReal.l2Integral_zero]
      exact Lp.coeFn_zero _ _ _
    · rfl
  filter_upwards [hI] with ω hω
  simp [wienerDriftDensity, wienerDriftEnergy, timeMeasure_zero, hω]

/-- **Novikov-free normalization.** For a bounded strongly predictable drift, the density
`exp(∫_0^T u dW - ½ ∫_0^T u²)` has expectation one. -/
theorem integral_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    ∫ ω, wienerDriftDensity hW T u ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h := setIntegral_wienerDriftDensity_eq hW hu hK (zero_le : (0 : ℝ≥0) ≤ T)
    (A := univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  exact h.trans ((integral_congr_ae (wienerDriftDensity_zero_ae_eq hW u)).trans (by simp))

theorem integrable_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    Integrable (wienerDriftDensity hW T u) P :=
  Integrable.of_integral_ne_zero (by rw [integral_wienerDriftDensity hW hu hK T]; simp)

/-- The Girsanov measure `Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_wienerDriftDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u)
    (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_wienerDriftDensity hW hu hK T)
      (ae_of_all _ fun ω ↦ (wienerDriftDensity_pos hW T u ω).le),
    integral_wienerDriftDensity hW hu hK T, ENNReal.ofReal_one]

/-- **Girsanov's theorem for a bounded adapted drift, transition form.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, for `s ≤ t ≤ T`, an event `A` known at `s` and the
increment of `X = W - ∫_0^· u` over `(s, t]` factor, the latter with the law `N(0, t - s)`. -/
theorem withDensity_wienerDriftDensity_inter_preimage (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) {s t T : ℝ≥0} (hst : s ≤ t)
    (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {B : Set ℝ} (hB : MeasurableSet B) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω))
        (A ∩ (fun ω ↦ (W t ω - wienerDriftShift t u ω) - (W s ω - wienerDriftShift s u ω)) ⁻¹'
          B) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) A *
        gaussianReal 0 (t - s) B := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)
  set Q := P.withDensity f
  have := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  set Y : Ω → ℝ := fun ω ↦ (W t ω - wienerDriftShift t u ω) - (W s ω - wienerDriftShift s u ω)
  have hY : Measurable Y :=
    ((hW.adapted.measurable).sub (stronglyMeasurable_wienerDriftShift hu t).measurable).sub
      ((hW.adapted.measurable).sub (stronglyMeasurable_wienerDriftShift hu s).measurable)
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hf : Measurable f := (measurable_wienerDriftDensity hW hu T).ennreal_ofReal
  have hZi := integrable_wienerDriftDensity hW hu hK T
  have hQA : (Q A).toReal = ∫ ω in A, wienerDriftDensity hW T u ω ∂P := by
    rw [withDensity_apply _ hAm, ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn
      (ae_of_all _ fun ω ↦ (wienerDriftDensity_pos hW T u ω).le), ENNReal.toReal_ofReal
      (setIntegral_nonneg hAm fun ω _ ↦ (wienerDriftDensity_pos hW T u ω).le)]
  set ν : Measure ℝ := Q A • gaussianReal 0 (t - s)
  set μA : Measure ℝ := (Q.restrict A).map Y
  have hν : ν = μA := by
    refine TauCeti.Measure.ext_of_mgf ?_ (Eventually.of_forall fun c ↦ ?_)
    · have huniv : integrableExpSet id ν = univ := Set.eq_univ_of_forall fun c ↦
        (integrable_exp_mul_gaussianReal (μ := 0) (v := t - s) c).smul_measure
          (measure_ne_top Q A)
      simp [huniv]
    · change mgf id (Q A • gaussianReal 0 (t - s)) c = mgf id ((Q.restrict A).map Y) c
      rw [mgf_smul_measure, mgf_id_gaussianReal, mgf, integral_map hY.aemeasurable
        (by fun_prop), restrict_withDensity hAm, integral_withDensity_eq_integral_toReal_smul hf
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [f, ENNReal.toReal_ofReal (wienerDriftDensity_pos hW T u _).le, smul_eq_mul, id]
      rw [setIntegral_wienerDriftDensity_mul_exp hW hu hK hst htT hA c, hQA]
      simp only [NNReal.coe_sub hst, zero_mul, zero_add]
      ring_nf
  have h := congrArg (fun μ : Measure ℝ ↦ μ B) hν
  simp only [ν, μA, smul_apply, smul_eq_mul, Measure.map_apply hY hB,
    Measure.restrict_apply (hY hB)] at h
  rw [inter_comm, ← h]

/-- **Girsanov's theorem for a bounded adapted drift.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, every increment of `W - ∫_0^· u` over `(s, t]`, with
`s ≤ t ≤ T`, has law `N(0, t - s)`. -/
theorem hasLaw_sub_withDensity_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) {s t T : ℝ≥0} (hst : s ≤ t)
    (htT : t ≤ T) :
    HasLaw (fun ω ↦ (W t ω - wienerDriftShift t u ω) - (W s ω - wienerDriftShift s u ω))
      (gaussianReal 0 (t - s))
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) := by
  have := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  have hY : Measurable fun ω ↦ (W t ω - wienerDriftShift t u ω) -
      (W s ω - wienerDriftShift s u ω) :=
    ((hW.adapted.measurable).sub (stronglyMeasurable_wienerDriftShift hu t).measurable).sub
      ((hW.adapted.measurable).sub (stronglyMeasurable_wienerDriftShift hu s).measurable)
  refine ⟨hY.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hY hB]
  simpa using withDensity_wienerDriftDensity_inter_preimage hW hu hK hst htT
    (A := univ) MeasurableSet.univ hB

/-- **Girsanov's theorem for a bounded adapted drift, independence.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, every increment of `W - ∫_0^· u` over `(s, t]`, with
`s ≤ t ≤ T`, is independent of `ℱ s`. -/
theorem indep_sub_withDensity_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) {s t T : ℝ≥0} (hst : s ≤ t)
    (htT : t ≤ T) :
    Indep (.comap (fun ω ↦ (W t ω - wienerDriftShift t u ω) -
        (W s ω - wienerDriftShift s u ω)) inferInstance) (ℱ s)
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) := by
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨B, hBmeas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hlaw := hasLaw_sub_withDensity_wienerDriftDensity hW hu hK hst htT
  rw [inter_comm, withDensity_wienerDriftDensity_inter_preimage hW hu hK hst htT hA hBmeas,
    ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBmeas, mul_comm]

end Girsanov

/-! ### The integral as a process: horizons, isometry and adaptedness

The integral of a predictable process on a shorter horizon is the integral of its cut, it is known
at its horizon up to null sets, and its increments satisfy Itô's isometry. -/

section BrownianProcess

open TauCeti

/-- The second moment of a real function is the square of its `L²` seminorm. -/
theorem lintegral_eNorm_sq_eq_sq_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf).symm

/-- Tau Ceti's horizon measure `timeMeasure t`, Lebesgue measure on `(0, t]`, is Lebesgue measure
on `[0, t]`. -/
theorem timeMeasure_eq_restrict_Iic (t : ℝ≥0) : timeMeasure t = nnvolume.restrict (Iic t) := by
  rw [timeMeasure_def, ← nnvolume_def]
  have e : Icc (0 : ℝ≥0) t = Iic t := by
    ext x
    simp
  exact Measure.restrict_congr_set (e ▸ Ioc_ae_eq_Icc)

/-- Integrals against the predictable measure on the horizon `t`, iterated in time and `ω`. -/
theorem lintegral_predictableMeasure_eq [SFinite P] (t : ℝ≥0) {F : ℝ≥0 × Ω → ℝ≥0∞}
    (hF : Measurable[ℱ.predictable] F) :
    ∫⁻ p, F p ∂ℱ.predictableMeasure P t = ∫⁻ s in Iic t, ∫⁻ ω, F (s, ω) ∂P ∂nnvolume := by
  rw [ℱ.predictableMeasure_def, lintegral_trim _ hF, timeMeasure_eq_restrict_Iic,
    lintegral_prod _ (hF.mono ℱ.predictable_le_prod le_rfl).aemeasurable]

/-- A predictable process of finite energy on `[0, t]` is in the predictable `L²` space of the
horizon `t`. -/
theorem memLp_predictableMeasure_of_lintegral [SFinite P] {t : ℝ≥0} {u : ℝ≥0 → Ω → ℝ}
    (hu : Measurable[ℱ.predictable] (Function.uncurry u))
    (hE : ∫⁻ s in Iic t, ∫⁻ ω, ‖u s ω‖ₑ ^ 2 ∂P ∂nnvolume ≠ ∞) :
    MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P t) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hus : AEStronglyMeasurable (Function.uncurry u) (ℱ.predictableMeasure P t) :=
    hu.aestronglyMeasurable
  have h2 : eLpNorm (Function.uncurry u) 2 (ℱ.predictableMeasure P t) ^ 2 ≠ ∞ := by
    rw [← lintegral_eNorm_sq_eq_sq_eLpNorm hus,
      lintegral_predictableMeasure_eq t (hu.eNorm.pow_const 2)]
    exact hE
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (lt_top_iff_ne_top.2 (by simpa [ENNReal.pow_eq_top_iff] using h2))

variable [IsProbabilityMeasure P]

/-- **The Brownian integral is adapted**: `∫_0^t f dW`, Tau Ceti's predictable `L²` integral on
the horizon `t`, is almost surely equal to an `𝓕_t`-measurable variable. The integrands whose
integral is adapted form a closed subspace (`isClosed_aestronglyMeasurable`) that contains the
predictable rectangles, which span a dense subspace. Tau Ceti v4.37.0 has this statement
(`Integral/Process.lean`); the proof is given again because an independent kernel check of the
exported Tau Ceti proof runs out of memory. -/
theorem aestronglyMeasurable_l2Integral' (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0)
    (f : Lp ℝ 2 (ℱ.predictableMeasure P t)) :
    AEStronglyMeasurable[ℱ t] (hW.l2Integral t f) P := by
  let S : Submodule ℝ (Lp ℝ 2 (ℱ.predictableMeasure P t)) :=
    (lpMeas ℝ ℝ (ℱ t) 2 P).comap (hW.l2Integral t).toLinearMap
  have hS : IsClosed (S : Set (Lp ℝ 2 (ℱ.predictableMeasure P t))) :=
    (isClosed_aestronglyMeasurable (ℱ.le t)).preimage (hW.l2Integral t).continuous
  have hspan : Submodule.span ℝ {g : Lp ℝ 2 (ℱ.predictableMeasure P t) | ∃ (a b : ℝ≥0)
      (A : Set Ω) (hA : MeasurableSet[ℱ a] A),
      g = indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b hA)
        (measure_ne_top _ _) 1} ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro - ⟨a, b, A, hA, rfl⟩
    change AEStronglyMeasurable[ℱ t] (hW.l2Integral t _) P
    refine AEStronglyMeasurable.congr ?_
      (hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod t a b hA 1).symm
    by_cases hat : a ≤ t
    · have hA' : MeasurableSet[ℱ t] A := ℱ.mono hat _ hA
      have h1 : StronglyMeasurable[ℱ t] (W (max a (min b t))) :=
        ((hW.adapted (max a (min b t))).mono (ℱ.mono (max_le hat (min_le_right _ _)))
          le_rfl).stronglyMeasurable
      have h2 : StronglyMeasurable[ℱ t] (W a) :=
        ((hW.adapted a).mono (ℱ.mono hat) le_rfl).stronglyMeasurable
      exact ((stronglyMeasurable_const.indicator hA').mul (h1.sub h2)).aestronglyMeasurable
    · have e : max a (min b t) = a := max_eq_left ((min_le_right _ _).trans (not_le.1 hat).le)
      simp only [e, sub_self, mul_zero]
      exact aestronglyMeasurable_const
  have htop := ℱ.topologicalClosure_span_indicatorConstLp_Ioc_prod_eq_top
    (ℱ.predictableMeasure P t) (fun _ _ _ _ => measure_ne_top _ _)
    (ℱ.predictableMeasure_singleton_zero_prod P t MeasurableSet.univ)
  have hle : (⊤ : Submodule ℝ (Lp ℝ 2 (ℱ.predictableMeasure P t))) ≤ S := by
    rw [← htop]
    exact Submodule.topologicalClosure_minimal _ hspan hS
  exact hle (Submodule.mem_top (x := f))

/-- The times `≤ s` form a predictable set. -/
theorem measurableSet_predictable_fst_le (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ≤ s} :=
  ℱ.measurable_fst_predictable measurableSet_Iic

omit [IsProbabilityMeasure P] in
/-- Restricting the predictable measure of the horizon `t` to the times `≤ s` gives the horizon
`s ≤ t` (the time `0` carries no mass). -/
theorem predictableMeasure_restrict_fst_le [SFinite P] {s t : ℝ≥0} (hst : s ≤ t) :
    (ℱ.predictableMeasure P t).restrict {p : ℝ≥0 × Ω | p.1 ≤ s} = ℱ.predictableMeasure P s := by
  have h := ℱ.predictableMeasure_restrict P t s
  rw [min_eq_left hst] at h
  rw [← h]
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨measure_mono_null (fun p hp => ?_)
    (ℱ.predictableMeasure_singleton_zero_prod P t MeasurableSet.univ), ?_⟩)
  · simp only [Set.mem_sdiff, mem_ofPred_eq, mem_prod, mem_Ioc, mem_univ, and_true, not_and,
      not_le] at hp
    refine ⟨?_, mem_univ _⟩
    by_contra h0
    exact (not_lt.2 hp.1) (hp.2 (pos_iff_ne_zero.2 h0))
  · rw [sdiff_eq_empty.2 fun p (hp : p ∈ Ioc 0 s ×ˢ (univ : Set Ω)) =>
      (show p.1 ≤ s from hp.1.2)]
    exact measure_empty

omit [IsProbabilityMeasure P] in
private theorem indicator_ae_eq_of_ae_eq [SFinite P] {s t : ℝ≥0} (hst : s ≤ t)
    {f g : ℝ≥0 × Ω → ℝ} (h : f =ᵐ[ℱ.predictableMeasure P s] g) :
    {p : ℝ≥0 × Ω | p.1 ≤ s}.indicator f =ᵐ[ℱ.predictableMeasure P t]
      {p : ℝ≥0 × Ω | p.1 ≤ s}.indicator g := by
  rw [← predictableMeasure_restrict_fst_le hst] at h
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (ae_eq_restrict_iff_indicator_ae_eq (measurableSet_predictable_fst_le ℱ s)).1 h

omit [IsProbabilityMeasure P] in
theorem memLp_indicator_fst_le [SFinite P] {s t : ℝ≥0} (hst : s ≤ t)
    {f : ℝ≥0 × Ω → ℝ} (hf : MemLp f 2 (ℱ.predictableMeasure P s)) :
    MemLp ({p : ℝ≥0 × Ω | p.1 ≤ s}.indicator f) 2 (ℱ.predictableMeasure P t) := by
  rw [memLp_indicator_iff_restrict (measurableSet_predictable_fst_le ℱ s).nullMeasurableSet,
    predictableMeasure_restrict_fst_le hst]
  exact hf

/-- **Extension by zero** from the horizon `s` to a horizon `t ≥ s`. -/
private noncomputable def horizonExtend (P : Measure Ω) [SFinite P] (ℱ : Filtration ℝ≥0 mΩ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Lp ℝ 2 (ℱ.predictableMeasure P s) →L[ℝ] Lp ℝ 2 (ℱ.predictableMeasure P t) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_indicator_fst_le hst (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_indicator_fst_le hst (Lp.memLp (f + g))).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicator_fst_le hst (Lp.memLp f)).toLp _)
            ((memLp_indicator_fst_le hst (Lp.memLp g)).toLp _),
          (memLp_indicator_fst_le hst (Lp.memLp f)).coeFn_toLp,
          (memLp_indicator_fst_le hst (Lp.memLp g)).coeFn_toLp,
          indicator_ae_eq_of_ae_eq hst (Lp.coeFn_add f g)] with p h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
        by_cases hp : p ∈ {p : ℝ≥0 × Ω | p.1 ≤ s}
        · simp only [indicator_of_mem hp, Pi.add_apply]
        · simp only [indicator_of_notMem hp, add_zero]
      map_smul' := fun c f => by
        rw [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(memLp_indicator_fst_le hst (Lp.memLp (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicator_fst_le hst (Lp.memLp f)).toLp _),
          (memLp_indicator_fst_le hst (Lp.memLp f)).coeFn_toLp,
          indicator_ae_eq_of_ae_eq hst (Lp.coeFn_smul c f)] with p h1 h2 h3 h5
        rw [h1, h2, Pi.smul_apply, h3, h5]
        by_cases hp : p ∈ {p : ℝ≥0 × Ω | p.1 ≤ s}
        · simp only [indicator_of_mem hp, Pi.smul_apply]
        · simp only [indicator_of_notMem hp, smul_zero] }
    1 fun f => by
      rw [one_mul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_predictable_fst_le ℱ s).nullMeasurableSet,
        predictableMeasure_restrict_fst_le hst]

omit [IsProbabilityMeasure P] in
private theorem coeFn_horizonExtend [SFinite P] {s t : ℝ≥0} (hst : s ≤ t)
    (f : Lp ℝ 2 (ℱ.predictableMeasure P s)) :
    horizonExtend P ℱ hst f =ᵐ[ℱ.predictableMeasure P t] {p : ℝ≥0 × Ω | p.1 ≤ s}.indicator f :=
  (memLp_indicator_fst_le hst (Lp.memLp f)).coeFn_toLp

/-- **The Brownian integral does not depend on the horizon**: integrating on the horizon `t` the
extension by zero of an integrand of the horizon `s ≤ t` gives its integral on the horizon `s`
(both are determined by their values on the rectangles, `l2Integral_unique`). Tau Ceti v4.37.0 has
this lemma (`Integral/Restriction.lean`), but its kernel recheck, as `lake comparator` does it, runs
out of memory; hence this proof. -/
private theorem l2Integral_horizonExtend (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0}
    (hst : s ≤ t) (f : Lp ℝ 2 (ℱ.predictableMeasure P s)) :
    hW.l2Integral t (horizonExtend P ℱ hst f) = hW.l2Integral s f := by
  have hJ := hW.l2Integral_unique s
    ((hW.l2Integral t).toContinuousLinearMap.comp (horizonExtend P ℱ hst)) (by
      intro a b hab hb A hA
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      have he : horizonExtend P ℱ hst (indicatorConstLp 2
          (measurableSet_predictable_Ioc_prod a b hA) (measure_ne_top _ _) 1) =
            indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b hA)
              (measure_ne_top (ℱ.predictableMeasure P t) _) 1 := by
        refine Lp.ext ?_
        filter_upwards [coeFn_horizonExtend hst (indicatorConstLp 2
            (measurableSet_predictable_Ioc_prod a b hA) (measure_ne_top _ _) (1 : ℝ)),
          indicator_ae_eq_of_ae_eq hst (indicatorConstLp_coeFn (p := 2)
            (hs := measurableSet_predictable_Ioc_prod a b hA)
            (hμs := measure_ne_top (ℱ.predictableMeasure P s) _) (c := (1 : ℝ))),
          indicatorConstLp_coeFn (p := 2) (hs := measurableSet_predictable_Ioc_prod a b hA)
            (hμs := measure_ne_top (ℱ.predictableMeasure P t) _) (c := (1 : ℝ))] with p h1 h2 h3
        rw [h1, h2, h3, indicator_indicator, inter_eq_right.2 fun q (hq : q ∈ Ioc a b ×ˢ A) =>
          (show q.1 ≤ s from hq.1.2.trans hb)]
      rw [he]
      exact hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le hab.le (hb.trans hst) hA 1)
  exact congrArg (fun J : Lp ℝ 2 (ℱ.predictableMeasure P s) →L[ℝ] Lp ℝ 2 P => J f) hJ

/-- **Itô's isometry for differences**, on the horizon `t`:
`E |∫_0^t u dW - ∫_0^t v dW|² = E ∫_0^t |u - v|² ds`. -/
theorem lintegral_wienerDriftIntegral_sub_sq (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0}
    {u v : ℝ≥0 → Ω → ℝ} (hu : Measurable[ℱ.predictable] (Function.uncurry u))
    (hEu : ∫⁻ s in Iic t, ∫⁻ ω, ‖u s ω‖ₑ ^ 2 ∂P ∂nnvolume ≠ ∞)
    (hv : Measurable[ℱ.predictable] (Function.uncurry v))
    (hEv : ∫⁻ s in Iic t, ∫⁻ ω, ‖v s ω‖ₑ ^ 2 ∂P ∂nnvolume ≠ ∞) :
    ∫⁻ ω, ‖wienerDriftIntegral hW t u ω - wienerDriftIntegral hW t v ω‖ₑ ^ 2 ∂P =
      ∫⁻ s in Iic t, ∫⁻ ω, ‖u s ω - v s ω‖ₑ ^ 2 ∂P ∂nnvolume := by
  have hmu := memLp_predictableMeasure_of_lintegral hu hEu
  have hmv := memLp_predictableMeasure_of_lintegral hv hEv
  change ∫⁻ ω, ‖(wienerDriftIntegral hW t u - wienerDriftIntegral hW t v) ω‖ₑ ^ 2 ∂P = _
  rw [lintegral_eNorm_sq_eq_sq_eLpNorm ((stronglyMeasurable_wienerDriftIntegral hW t u).sub
      (stronglyMeasurable_wienerDriftIntegral hW t v)).aestronglyMeasurable,
    wienerDriftIntegral_of_memLp hW hmu, wienerDriftIntegral_of_memLp hW hmv, ← Lp.edist_def,
    LinearIsometry.edist_map, Lp.edist_def, eLpNorm_congr_ae (hmu.coeFn_toLp.sub hmv.coeFn_toLp)]
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hd : Measurable (Function.uncurry u - Function.uncurry v) := hu.sub hv
  rw [← lintegral_eNorm_sq_eq_sq_eLpNorm hd.aestronglyMeasurable,
    lintegral_predictableMeasure_eq t (hd.eNorm.pow_const 2)]
  rfl

/-- **Itô's isometry** on the horizon `t`: `E |∫_0^t u dW|² = E ∫_0^t u² ds`. -/
theorem lintegral_wienerDriftIntegral_sq (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ} (hu : Measurable[ℱ.predictable] (Function.uncurry u))
    (hEu : ∫⁻ s in Iic t, ∫⁻ ω, ‖u s ω‖ₑ ^ 2 ∂P ∂nnvolume ≠ ∞) :
    ∫⁻ ω, ‖wienerDriftIntegral hW t u ω‖ₑ ^ 2 ∂P =
      ∫⁻ s in Iic t, ∫⁻ ω, ‖u s ω‖ₑ ^ 2 ∂P ∂nnvolume := by
  have hmu := memLp_predictableMeasure_of_lintegral hu hEu
  have h := (hW.l2Integral t).norm_map (hmu.toLp _)
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)] at h
  rw [lintegral_eNorm_sq_eq_sq_eLpNorm
      (stronglyMeasurable_wienerDriftIntegral hW t u).aestronglyMeasurable,
    wienerDriftIntegral_of_memLp hW hmu, h, eLpNorm_congr_ae hmu.coeFn_toLp]
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [← lintegral_eNorm_sq_eq_sq_eLpNorm hu.aestronglyMeasurable,
    lintegral_predictableMeasure_eq t (hu.eNorm.pow_const 2)]
  rfl

/-- **The Brownian integral process is adapted**: `∫_0^t u dW` is almost surely equal to an
`𝓕_t`-measurable variable. -/
theorem aestronglyMeasurable_wienerDriftIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (t : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) :
    AEStronglyMeasurable[ℱ t] (wienerDriftIntegral hW t u) P := by
  by_cases hu : MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P t)
  · rw [wienerDriftIntegral_of_memLp hW hu]
    exact aestronglyMeasurable_l2Integral' hW t _
  · simp only [wienerDriftIntegral, hu, ↓reduceDIte]
    exact aestronglyMeasurable_const

/-- The cut integrand `1_{r ≤ s} u`, uncurried. -/
theorem uncurry_indicator_fst_le (u : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    Function.uncurry (fun r ω => {r' : ℝ≥0 | r' ≤ s}.indicator (fun r' => u r' ω) r) =
      {p : ℝ≥0 × Ω | p.1 ≤ s}.indicator (Function.uncurry u) := by
  funext p
  by_cases hp : p.1 ≤ s
  · rw [indicator_of_mem (show p ∈ {p : ℝ≥0 × Ω | p.1 ≤ s} from hp)]
    exact indicator_of_mem (show p.1 ∈ {r' : ℝ≥0 | r' ≤ s} from hp) (fun r' => u r' p.2)
  · rw [indicator_of_notMem (show p ∉ {p : ℝ≥0 × Ω | p.1 ≤ s} from hp)]
    exact indicator_of_notMem (show p.1 ∉ {r' : ℝ≥0 | r' ≤ s} from hp) (fun r' => u r' p.2)

/-- **The integral on a shorter horizon** is the integral of the integrand cut at that time:
`∫_0^s u dW = ∫_0^t 1_{r ≤ s} u dW` for `s ≤ t`. -/
theorem wienerDriftIntegral_eq_indicator (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0}
    (hst : s ≤ t) {u : ℝ≥0 → Ω → ℝ} (hu : MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P s)) :
    wienerDriftIntegral hW s u =
      wienerDriftIntegral hW t fun r ω => {r' : ℝ≥0 | r' ≤ s}.indicator (fun r' => u r' ω) r := by
  have e := uncurry_indicator_fst_le u s
  have hm : MemLp (Function.uncurry
      (fun r ω => {r' : ℝ≥0 | r' ≤ s}.indicator (fun r' => u r' ω) r)) 2
      (ℱ.predictableMeasure P t) := e ▸ memLp_indicator_fst_le hst hu
  have hext : horizonExtend P ℱ hst (hu.toLp _) = hm.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_horizonExtend hst (hu.toLp _), indicator_ae_eq_of_ae_eq hst
      hu.coeFn_toLp, hm.coeFn_toLp] with p h1 h2 h3
    rw [h1, h2, h3, e]
  rw [wienerDriftIntegral_of_memLp hW hu, wienerDriftIntegral_of_memLp hW hm, ← hext,
    l2Integral_horizonExtend]

/-- **The increments of the Brownian integral process**:
`E |∫_0^t u dW - ∫_0^s u dW|² + E ∫_0^s u² = E ∫_0^t u²` for `s ≤ t`. -/
theorem lintegral_wienerDriftIntegral_sub_sq_add (hW : IsFilteredPreBrownianReal ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {u : ℝ≥0 → Ω → ℝ}
    (hu : Measurable[ℱ.predictable] (Function.uncurry u))
    (hE : ∫⁻ r in Iic t, ∫⁻ ω, ‖u r ω‖ₑ ^ 2 ∂P ∂nnvolume ≠ ∞) :
    ∫⁻ ω, ‖wienerDriftIntegral hW t u ω - wienerDriftIntegral hW s u ω‖ₑ ^ 2 ∂P +
        ∫⁻ r in Iic s, ∫⁻ ω, ‖u r ω‖ₑ ^ 2 ∂P ∂nnvolume =
      ∫⁻ r in Iic t, ∫⁻ ω, ‖u r ω‖ₑ ^ 2 ∂P ∂nnvolume := by
  set c : ℝ≥0 → Ω → ℝ := fun r ω => {r' : ℝ≥0 | r' ≤ s}.indicator (fun r' => u r' ω) r
  have hEs : ∫⁻ r in Iic s, ∫⁻ ω, ‖u r ω‖ₑ ^ 2 ∂P ∂nnvolume ≠ ∞ :=
    ne_top_of_le_ne_top hE (lintegral_mono_set (Iic_subset_Iic.2 hst))
  have hc : Measurable[ℱ.predictable] (Function.uncurry c) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [show Function.uncurry c = _ from uncurry_indicator_fst_le u s]
    exact hu.indicator (measurableSet_predictable_fst_le ℱ s)
  have hcE : ∫⁻ r in Iic t, ∫⁻ ω, ‖c r ω‖ₑ ^ 2 ∂P ∂nnvolume ≠ ∞ :=
    ne_top_of_le_ne_top hE (lintegral_mono fun r => lintegral_mono fun ω => by
      simp only [c]
      exact pow_le_pow_left₀ zero_le (eNorm_indicator_le_eNorm_self _ _) 2)
  rw [wienerDriftIntegral_eq_indicator hW hst (memLp_predictableMeasure_of_lintegral hu hEs),
    lintegral_wienerDriftIntegral_sub_sq hW hu hE hc hcE,
    ← Iic_union_Ioc_eq_Iic hst, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
    lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
  have h0 : ∫⁻ r in Iic s, ∫⁻ ω, ‖u r ω - c r ω‖ₑ ^ 2 ∂P ∂nnvolume = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Iic fun r hr => ?_).trans (lintegral_zero)
    simp [c, indicator_of_mem (show r ∈ {r' : ℝ≥0 | r' ≤ s} from hr)]
  have h1 : ∫⁻ r in Ioc s t, ∫⁻ ω, ‖u r ω - c r ω‖ₑ ^ 2 ∂P ∂nnvolume =
      ∫⁻ r in Ioc s t, ∫⁻ ω, ‖u r ω‖ₑ ^ 2 ∂P ∂nnvolume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp [c, indicator_of_notMem (show r ∉ {r' : ℝ≥0 | r' ≤ s} from not_le.2 hr.1)]
  rw [h0, h1, zero_add, add_comm]

end BrownianProcess

end ProbabilityTheory
