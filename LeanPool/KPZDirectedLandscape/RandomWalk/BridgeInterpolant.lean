/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.BridgeIncrementMoment
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-!
# Linearly interpolated simple walks

The clipped step functions give the linear interpolation on each mesh cell.
- Point of reference: Corwin–Hammond §6, Lemmas 2.6–2.7.
-/

@[expose] public section

noncomputable section

namespace RandomWalk

/-- A fractional portion of one clipped interpolation ramp has fourth power
at most the square of the portion's time length (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem walkBridge_subcell_fourth_power_le
    {h d step : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hlimit : d ≤ h)
    (hstep : |step| ≤ 1) :
    ((d / h) * (Real.sqrt h * step)) ^ 4 ≤ d ^ 2 := by
  -- Bound the absolute increment by the ramp's full speed over this fraction.
  have hh0 : 0 ≤ h := le_of_lt hh
  have hdh_nonneg : 0 ≤ d / h := div_nonneg hd hh0
  have hsqrt_nonneg : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have h_abs : |(d / h) * (Real.sqrt h * step)| ≤ (d / h) * Real.sqrt h := by
    calc
      |(d / h) * (Real.sqrt h * step)| = (d / h) * (Real.sqrt h * |step|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdh_nonneg, abs_of_nonneg hsqrt_nonneg]
      _ ≤ (d / h) * (Real.sqrt h * 1) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep hsqrt_nonneg) hdh_nonneg
      _ = (d / h) * Real.sqrt h := by ring
  -- Squaring the bound gives an increment square at most the subcell length.
  have hsq_abs : ((d / h) * (Real.sqrt h * step)) ^ 2 ≤ ((d / h) * Real.sqrt h) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg (mul_nonneg hdh_nonneg hsqrt_nonneg)] using h_abs
  have hsq_rhs : ((d / h) * Real.sqrt h) ^ 2 = d ^ 2 / h := by
    rw [mul_pow, Real.sq_sqrt hh0]
    field_simp [ne_of_gt hh]
  have hsq_rhs_le : ((d / h) * Real.sqrt h) ^ 2 ≤ d := by
    rw [hsq_rhs, div_le_iff₀ hh]
    have hddh : d * d ≤ d * h := mul_le_mul_of_nonneg_left hlimit hd
    simpa [pow_two] using hddh
  have hsq_le_d : ((d / h) * (Real.sqrt h * step)) ^ 2 ≤ d := le_trans hsq_abs hsq_rhs_le
  -- Squaring once more yields the required fourth-power estimate.
  have hfinal : (((d / h) * (Real.sqrt h * step)) ^ 2) ^ 2 ≤ d ^ 2 := by
    rw [sq_le_sq]
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hd]
    exact hsq_le_d
  calc
    ((d / h) * (Real.sqrt h * step)) ^ 4 = (((d / h) * (Real.sqrt h * step)) ^ 2) ^ 2 := by ring
    _ ≤ d ^ 2 := hfinal

/-- The diffusively rescaled linear interpolation of a simple walk on `[0,T]`.
The `i`th clipped ramp contributes its signed step over the `i`th mesh cell.
See Corwin–Hammond §6, Lemmas 2.6–2.7. -/
def walkInterpolant (T : ℝ) (_hT : 0 < T) (m : ℕ) (_hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := x + Real.sqrt (T / m) * ∑ i : Fin m,
    (if e i then (1 : ℝ) else -1) * min 1 (max 0 ((t : ℝ) / (T / m) - i))
  continuous_toFun := by
    -- Each clipped ramp is continuous, and there are finitely many steps.
    fun_prop

/-- The endpoint-filtered words used in the bridge law of Corwin–Hammond §6,
Lemmas 2.6–2.7. -/
def walkBridgeCarrier (m : ℕ) (z : ℤ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun e => walkPosition e m = z)

/-- A nonempty bridge carrier satisfies the cone and parity conditions of
`walkProbability_eq_choose` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkBridgeCarrier_cone_and_parity {m : ℕ} {z : ℤ}
    (h : (walkBridgeCarrier m z).Nonempty) :
    |z| ≤ (m : ℤ) ∧ Even ((m : ℤ) + z) := by
  -- Nonemptiness makes the endpoint probability positive.
  have hp : 0 < walkProbability m z := by
    rw [walkProbability]
    have hc : 0 < (Finset.univ.filter
        (fun e : Fin m → Bool => walkPosition e m = z)).card :=
      Finset.card_pos.mpr (by simpa [walkBridgeCarrier] using h)
    exact div_pos (by exact_mod_cast hc) (by positivity)
  -- The binomial formula vanishes outside the cone and parity class.
  by_contra hn
  rw [walkProbability_eq_choose] at hp
  simp [hn] at hp

/-- Construction of the uniform law on feasible endpoint-filtered words,
pushed forward by the linear interpolation used as the tightness input to the
bridge invariance principle in Corwin–Hammond §6, proof of Lemmas 2.6–2.7. -/
def walkBridgeInterpolantLaw (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (z : ℤ) : MeasureTheory.Measure C(Set.Icc (0 : ℝ) T, ℝ) :=
  MeasureTheory.Measure.map (walkInterpolant T hT m hm x)
    (ProbabilityTheory.uniformOn (walkBridgeCarrier m z : Set (Fin m → Bool)))

/-- For a feasible endpoint the pushforward `walkBridgeInterpolantLaw` is a
probability measure, as required in Corwin–Hammond §6, Lemmas 2.6–2.7. -/
theorem walkBridgeInterpolantLaw_isProbabilityMeasure
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m) (x : ℝ) (z : ℤ)
    (hfeasible : (walkBridgeCarrier m z).Nonempty) :
    MeasureTheory.IsProbabilityMeasure (walkBridgeInterpolantLaw T hT m hm x z) := by
  -- A nonempty finite endpoint carrier has uniform probability one.
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (walkBridgeCarrier m z : Set (Fin m → Bool))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
      (Finset.coe_nonempty.mpr hfeasible)
  -- The interpolant is measurable on the finite word space.
  unfold walkBridgeInterpolantLaw
  infer_instance

/-- The interpolant starts at its prescribed position (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem walkInterpolant_zero (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) :
    walkInterpolant T hT m hm x e ⟨0, ⟨le_rfl, hT.le⟩⟩ = x := by
  -- Every clipped ramp vanishes at time zero.
  simp only [walkInterpolant, ContinuousMap.coe_mk, zero_div, zero_sub]
  simp

/-- On a mesh cell the ramps give the completed steps and one fractional step
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem clippedRamp_sum_grid_cell {m k : ℕ} (hk : k < m) (w : Fin m → ℝ)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (∑ i : Fin m, w i * min 1 (max 0 ((k : ℝ) + θ - (i : ℝ)))) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), w i) +
        θ * w ⟨k, hk⟩ := by
  classical
  -- Compare each ramp with the indicators of a completed and a current step.
  have hterm (i : Fin m) :
      w i * min 1 (max 0 ((k : ℝ) + θ - (i : ℝ))) =
        (if i.val < k then w i else 0) +
        (if i = ⟨k, hk⟩ then θ * w i else 0) := by
    rcases lt_trichotomy i.val k with hlt | heq | hgt
    · have hcast : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      have hne : i ≠ (⟨k, hk⟩ : Fin m) := fun h => hlt.ne (congrArg Fin.val h)
      simp only [ite_eq_left hlt, ite_eq_right hne, add_zero]
      rw [min_eq_left (le_trans (by linarith : 1 ≤ (k : ℝ) + θ - i) (le_max_right _ _)),
        mul_one]
    · have hi : i = (⟨k, hk⟩ : Fin m) := Fin.ext heq
      subst i
      simp only [lt_self_iff_false, ite_false, ite_true, zero_add]
      rw [show (k : ℝ) + θ - (k : ℝ) = θ by ring,
        max_eq_right hθ₀, min_eq_right hθ₁, mul_comm]
    · have hcast : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      have hne : i ≠ (⟨k, hk⟩ : Fin m) := fun h => hgt.ne (congrArg Fin.val h).symm
      simp only [ite_eq_right hgt.asymm, ite_eq_right hne, add_zero]
      rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]
  -- Sum the indicators over the full set of step indices.
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp

/-- The value of the interpolant in a mesh cell is the rescaled lattice value
plus the fractional rescaled step (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_cell (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) (t : Set.Icc (0 : ℝ) T)
    (k : ℕ) (hk : k < m) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ht : (t : ℝ) / (T / m) = (k : ℝ) + θ) :
    walkInterpolant T hT m hm x e t =
      x + Real.sqrt (T / m) *
        ((walkPosition e k : ℝ) + θ * (if e ⟨k, hk⟩ then 1 else -1)) := by
  -- Apply the ramp identity and cast the signed lattice sum.
  change x + Real.sqrt (T / m) * _ = _
  simp_rw [ht]
  rw [clippedRamp_sum_grid_cell hk _ hθ₀ hθ₁]
  simp only [walkPosition, Int.cast_sum]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  cases e i <;> norm_num

/-- Two times in one cell satisfy the deterministic fractional-step estimate
used for the tightness input to the bridge invariance principle in Corwin–Hammond
§6, proof of Lemmas 2.6–2.7. -/
theorem walkInterpolant_subcell_fourth_power_le
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m) (x : ℝ) (e : Fin m → Bool)
    (s t : Set.Icc (0 : ℝ) T) (k : ℕ) (hk : k < m)
    (hs : (k : ℝ) * (T / m) ≤ (s : ℝ)) (hst : (s : ℝ) ≤ (t : ℝ))
    (ht : (t : ℝ) ≤ ((k : ℝ) + 1) * (T / m)) :
    (walkInterpolant T hT m hm x e t - walkInterpolant T hT m hm x e s) ^ 4 ≤
      ((t : ℝ) - (s : ℝ)) ^ 2 := by
  let h := T / (m : ℝ)
  have hh : 0 < h := div_pos hT (by exact_mod_cast hm)
  -- Both endpoints use the same ramp, including the cell boundaries.
  have hs₀ : 0 ≤ (s : ℝ) / h - k :=
    sub_nonneg.mpr ((le_div_iff₀ hh).mpr hs)
  have ht₁ : (t : ℝ) / h - k ≤ 1 := by
    linarith [(div_le_iff₀ hh).mpr ht]
  have hst' : (s : ℝ) / h - k ≤ (t : ℝ) / h - k :=
    sub_le_sub_right (div_le_div_of_nonneg_right hst hh.le) _
  rw [walkInterpolant_cell T hT m hm x e t k hk _ (hs₀.trans hst') ht₁ (by dsimp [h]; ring),
    walkInterpolant_cell T hT m hm x e s k hk _ hs₀ (hst'.trans ht₁) (by dsimp [h]; ring)]
  -- Subtract the two fractions and use the unit size of a signed step.
  let b : ℝ := if e ⟨k, hk⟩ then 1 else -1
  have hb : |b| ≤ 1 := by dsimp [b]; split <;> norm_num
  have hd : (t : ℝ) - (s : ℝ) ≤ h := by
    change (t : ℝ) ≤ ((k : ℝ) + 1) * h at ht
    change (k : ℝ) * h ≤ (s : ℝ) at hs
    linarith only [hs, ht]
  convert walkBridge_subcell_fourth_power_le hh (sub_nonneg.mpr hst) hd hb using 2
  change x + Real.sqrt h * ((walkPosition e k : ℝ) + ((t : ℝ) / h - k) * b) -
    (x + Real.sqrt h * ((walkPosition e k : ℝ) + ((s : ℝ) / h - k) * b)) = _
  rw [sub_div]
  ring

/-- Grid points belong to the compact time interval of Corwin–Hammond §6,
Lemmas 2.6–2.7. -/
def walkMeshTime (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (k : ℕ) (hk : k ≤ m) : Set.Icc (0 : ℝ) T :=
  ⟨(k : ℝ) * (T / m), by
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    refine ⟨by positivity, ?_⟩
    calc
      (k : ℝ) * (T / m) ≤ (m : ℝ) * (T / m) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = T := by field_simp⟩

/-- At every grid point, including the terminal point, the interpolant agrees
with the rescaled walk (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkInterpolant_mesh (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (x : ℝ) (e : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    walkInterpolant T hT m hm x e (walkMeshTime T hT m hm k hk) =
      x + Real.sqrt (T / m) * (walkPosition e k : ℝ) := by
  have hh : 0 < T / (m : ℝ) := div_pos hT (by exact_mod_cast hm)
  have htime : (walkMeshTime T hT m hm k hk : ℝ) / (T / m) = (k : ℝ) := by
    change (k : ℝ) * (T / m) / (T / m) = _
    exact mul_div_cancel_right₀ _ hh.ne'
  -- Interior grid points have zero current-cell fraction.
  rcases lt_or_eq_of_le hk with hlt | heq
  · rw [walkInterpolant_cell T hT m hm x e _ k hlt 0 le_rfl zero_le_one
      (by rw [htime, add_zero]), zero_mul, add_zero]
  -- At the right endpoint every ramp is complete.
  · subst k
    change x + Real.sqrt (T / m) * (∑ i : Fin m, _ * min 1 (max 0
      ((walkMeshTime T hT m hm m hk : ℝ) / (T / m) - i))) = _
    rw [htime]
    have hramp (i : Fin m) : min 1 (max 0 ((m : ℝ) - i)) = 1 := by
      have hi : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
      exact min_eq_left ((by linarith : 1 ≤ (m : ℝ) - i).trans (le_max_right _ _))
    simp only [hramp, mul_one, walkPosition, Int.cast_sum, Finset.filter_true_of_mem
      (fun (i : Fin m) _ => i.isLt)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    cases e i <;> norm_num

open MeasureTheory

/-- Integration against the bridge interpolant law is the uniform average
over its finite endpoint carrier (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem walkBridgeInterpolantLaw_integral
    (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m) (x : ℝ) (z : ℤ)
    (hfeasible : (walkBridgeCarrier m z).Nonempty)
    (F : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) (hF : Measurable F) :
    Integrable F (walkBridgeInterpolantLaw T hT m hm x z) ∧
      (∫ f, F f ∂walkBridgeInterpolantLaw T hT m hm x z) =
        (∑ e ∈ walkBridgeCarrier m z, F (walkInterpolant T hT m hm x e)) /
          ((walkBridgeCarrier m z).card : ℝ) := by
  -- Pull the observable back to the finite word space.
  let g := walkInterpolant T hT m hm x
  let S := walkBridgeCarrier m z
  have hg : Measurable g := Measurable.of_discrete
  have hi : IntegrableOn (F ∘ g) (S : Set (Fin m → Bool)) Measure.count :=
    IntegrableOn.finset
  change Integrable F (Measure.map g (ProbabilityTheory.uniformOn ↑S)) ∧ _
  have hu : Integrable (F ∘ g) (ProbabilityTheory.uniformOn ↑S) := by
    exact hi.smul_measure (by simpa [Measure.count_apply_finset, S] using hfeasible.ne_empty)
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hg.aemeasurable).2 hu, ?_⟩
  -- The normalized counting integral is the sum divided by the carrier size.
  change (∫ f, F f ∂Measure.map g (ProbabilityTheory.uniformOn ↑S)) = _
  rw [integral_map hg.aemeasurable hF.aestronglyMeasurable]
  change (∫ e, (F ∘ g) e ∂((Measure.count (S : Set (Fin m → Bool)))⁻¹ •
    Measure.count.restrict ↑S)) = _
  rw [integral_smul_measure, setIntegral_finset S hi, Measure.count_apply_finset]
  simp [measureReal_def, ENNReal.toReal_inv, div_eq_inv_mul, g, S]

private theorem threePiece {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b c : Ω → ℝ} {u v w C : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hia : Integrable (fun ω => a ω ^ 4) μ)
    (hib : Integrable (fun ω => b ω ^ 4) μ)
    (hic : Integrable (fun ω => c ω ^ 4) μ)
    (hint : Integrable (fun ω => (a ω + b ω + c ω) ^ 4) μ)
    (hma : (∫ ω, a ω ^ 4 ∂μ) ≤ C * u ^ 2)
    (hmb : (∫ ω, b ω ^ 4 ∂μ) ≤ C * v ^ 2)
    (hmc : (∫ ω, c ω ^ 4 ∂μ) ≤ C * w ^ 2) :
    (∫ ω, (a ω + b ω + c ω) ^ 4 ∂μ) ≤ 27 * C * (u + v + w) ^ 2 := by
  -- Apply the squared Cauchy bound twice.
  have hcs (x y z : ℝ) :
      (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hpoint (x y z : ℝ) :
      (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
    have h₁ := hcs x y z
    have h₂ := hcs (x ^ 2) (y ^ 2) (z ^ 2)
    have h₃ := mul_self_le_mul_self (sq_nonneg (x + y + z)) h₁
    nlinarith only [h₂, h₃]
  -- Integrate the pointwise majorant and add the three moment estimates.
  have hab : Integrable (fun ω => a ω ^ 4 + b ω ^ 4) μ := hia.add hib
  have hmajor : Integrable (fun ω => 27 * (a ω ^ 4 + b ω ^ 4 + c ω ^ 4)) μ :=
    (hab.add hic).const_mul 27
  calc
    (∫ ω, (a ω + b ω + c ω) ^ 4 ∂μ) ≤
        ∫ ω, 27 * (a ω ^ 4 + b ω ^ 4 + c ω ^ 4) ∂μ :=
      integral_mono hint hmajor (fun ω => hpoint (a ω) (b ω) (c ω))
    _ = 27 * ((∫ ω, a ω ^ 4 ∂μ) + (∫ ω, b ω ^ 4 ∂μ) + (∫ ω, c ω ^ 4 ∂μ)) := by
      rw [integral_const_mul, integral_add hab hic, integral_add hia hib]
    _ ≤ 27 * (C * u ^ 2 + C * v ^ 2 + C * w ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hma hmb) hmc) (by norm_num)
    _ ≤ 27 * C * (u + v + w) ^ 2 := by
      nlinarith only [mul_nonneg hC (mul_nonneg hu hv),
        mul_nonneg hC (mul_nonneg hv hw), mul_nonneg hC (mul_nonneg hw hu)]

private theorem cell_bounds (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (s : Set.Icc (0 : ℝ) T) :
    let k := min ⌊(s : ℝ) / (T / m)⌋₊ (m - 1)
    k < m ∧ (k : ℝ) * (T / m) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ ((k : ℝ) + 1) * (T / m) := by
  let h := T / (m : ℝ)
  have hh : 0 < h := div_pos hT (by exact_mod_cast hm)
  let k := min ⌊(s : ℝ) / h⌋₊ (m - 1)
  change k < m ∧ (k : ℝ) * h ≤ (s : ℝ) ∧ (s : ℝ) ≤ ((k : ℝ) + 1) * h
  -- Use the floor cell, clipping the terminal time to the last cell.
  refine ⟨(min_le_right _ _).trans_lt (by omega), (le_div_iff₀ hh).mp ?_, ?_⟩
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (div_nonneg s.property.1 hh.le))
  · apply (div_le_iff₀ hh).mp
    by_cases hk : ⌊(s : ℝ) / h⌋₊ ≤ m - 1
    · exact (Nat.lt_floor_add_one _).le.trans_eq (by rw [show k = _ from min_eq_left hk])
    · have hk' : k + 1 = m := by dsimp [k]; omega
      have hmh : (m : ℝ) * h = T := by dsimp [h]; field_simp
      rw [← Nat.cast_one, ← Nat.cast_add, hk']
      exact (div_le_iff₀ hh).mpr (hmh.symm ▸ (show (s : ℝ) ≤ T from s.property.2))

private theorem increment_three {T : ℝ} (μ : Measure C(Set.Icc (0 : ℝ) T, ℝ))
    (C : ℝ) (hC : 0 ≤ C) (p q r s : Set.Icc (0 : ℝ) T)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) (hrs : (r : ℝ) ≤ s)
    (hi : ∀ a b : Set.Icc (0 : ℝ) T, Integrable (fun f => (f b - f a) ^ 4) μ)
    (hp : (∫ f, (f q - f p) ^ 4 ∂μ) ≤ C * ((q : ℝ) - p) ^ 2)
    (hq : (∫ f, (f r - f q) ^ 4 ∂μ) ≤ C * ((r : ℝ) - q) ^ 2)
    (hr : (∫ f, (f s - f r) ^ 4 ∂μ) ≤ C * ((s : ℝ) - r) ^ 2) :
    (∫ f, (f s - f p) ^ 4 ∂μ) ≤ 27 * C * ((s : ℝ) - p) ^ 2 := by
  -- Telescope both the path increments and their time lengths.
  have htel (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
      f q - f p + (f r - f q) + (f s - f r) = f s - f p := by ring
  have hsum : (q : ℝ) - p + ((r : ℝ) - q) + ((s : ℝ) - r) = (s : ℝ) - p := by ring
  have hint : Integrable
      (fun f : C(Set.Icc (0 : ℝ) T, ℝ) =>
        (f q - f p + (f r - f q) + (f s - f r)) ^ 4) μ := by
    simpa only [htel] using hi p s
  simpa only [htel, hsum] using threePiece μ
    (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqr) (sub_nonneg.mpr hrs) hC
    (hi p q) (hi q r) (hi r s) hint hp hq hr

private theorem continuous_increment_bound (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (hm₂ : 2 ≤ m) (x : ℝ) (z : ℤ) (hz : (walkBridgeCarrier m z).Nonempty)
    (C : ℝ) (hC : 1 ≤ C)
    (hlattice : ∀ a d : ℕ, a + d ≤ m → 2 * d ≤ m →
      (∑ e ∈ walkBridgeCarrier m z,
        ((walkPosition e (a + d) - walkPosition e a : ℤ) : ℝ) ^ 4) /
        ((walkBridgeCarrier m z).card : ℝ) ≤ C * (d : ℝ) ^ 2) :
    ∀ s t : Set.Icc (0 : ℝ) T,
      Integrable (fun f => (f t - f s) ^ 4) (walkBridgeInterpolantLaw T hT m hm x z) ∧
      (∫ f, (f t - f s) ^ 4 ∂walkBridgeInterpolantLaw T hT m hm x z) ≤
        27 * (27 * C) * dist s t ^ 2 := by
  let μ := walkBridgeInterpolantLaw T hT m hm x z
  let h := T / (m : ℝ)
  have hh : 0 < h := div_pos hT (by exact_mod_cast hm)
  have havg (s t : Set.Icc (0 : ℝ) T) :=
    walkBridgeInterpolantLaw_integral T hT m hm x z hz (fun f => (f t - f s) ^ 4)
      (((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)).pow_const 4)
  have hi (s t : Set.Icc (0 : ℝ) T) : Integrable (fun f => (f t - f s) ^ 4) μ :=
    (havg s t).1
  -- Transfer a short lattice block using the mesh identity and diffusive scaling.
  let grid := walkMeshTime T hT m hm
  have hshort (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) (hlen : 2 * (b - a) ≤ m) :
      (∫ f, (f (grid b hb) - f (grid a (hab.trans hb))) ^ 4 ∂μ) ≤
        C * ((grid b hb : ℝ) - (grid a (hab.trans hb) : ℝ)) ^ 2 := by
    have hlat := hlattice a (b - a) (by omega) hlen
    rw [Nat.add_sub_of_le hab] at hlat
    rw [(havg (grid a (hab.trans hb)) (grid b hb)).2]
    have hterm (e : Fin m → Bool) :
        (walkInterpolant T hT m hm x e (grid b hb) -
          walkInterpolant T hT m hm x e (grid a (hab.trans hb))) ^ 4 =
        h ^ 2 * ((walkPosition e b - walkPosition e a : ℤ) : ℝ) ^ 4 := by
      rw [walkInterpolant_mesh, walkInterpolant_mesh, Int.cast_sub]
      change (x + Real.sqrt h * _ - (x + Real.sqrt h * _)) ^ 4 = _
      rw [show ∀ u v : ℝ, x + Real.sqrt h * u - (x + Real.sqrt h * v) =
        Real.sqrt h * (u - v) from fun u v => by ring, mul_pow,
        show Real.sqrt h ^ 4 = h ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide,
          pow_mul, Real.sq_sqrt hh.le]]
    simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]
    have htime : ((grid b hb : ℝ) - (grid a (hab.trans hb) : ℝ)) =
        (↑(b - a) : ℝ) * h := by
      change (b : ℝ) * h - (a : ℝ) * h = _
      rw [Nat.cast_sub hab, sub_mul]
    rw [htime]
    exact (mul_le_mul_of_nonneg_left hlat (sq_nonneg h)).trans_eq (by ring)
  -- Split any lattice block into at most three pieces of length at most m/2.
  have hgrid (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
      (∫ f, (f (grid b hb) - f (grid a (hab.trans hb))) ^ 4 ∂μ) ≤
        (27 * C) * ((grid b hb : ℝ) - (grid a (hab.trans hb) : ℝ)) ^ 2 := by
    let j := min b (a + m / 2)
    let k := min b (j + m / 2)
    have haj : a ≤ j := by dsimp [j]; omega
    have hjk : j ≤ k := by dsimp [j, k]; omega
    have hkb : k ≤ b := min_le_left _ _
    have hgrid_le (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) :
        (grid i (hij.trans hj) : ℝ) ≤ grid j hj :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le
    have h₁ := hshort a j haj (hjk.trans (hkb.trans hb)) (by dsimp [j]; omega)
    have h₂ := hshort j k hjk (hkb.trans hb) (by dsimp [k]; omega)
    have h₃ := hshort k b hkb hb (by dsimp [j, k]; omega)
    exact increment_three μ C (by linarith) _ _ _ _
      (hgrid_le a j haj _) (hgrid_le j k hjk _) (hgrid_le k b hkb _) hi h₁ h₂ h₃
  -- A fractional piece is bounded pathwise, so its normalized average has the same bound.
  have hcell (s t : Set.Icc (0 : ℝ) T) (k : ℕ) (hk : k < m)
      (hs : (k : ℝ) * h ≤ (s : ℝ)) (hst : (s : ℝ) ≤ (t : ℝ))
      (ht : (t : ℝ) ≤ ((k : ℝ) + 1) * h) :
      (∫ f, (f t - f s) ^ 4 ∂μ) ≤ 27 * C * ((t : ℝ) - s) ^ 2 := by
    rw [(havg s t).2]
    have hcard : 0 < ((walkBridgeCarrier m z).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hz
    apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ ∑ _e ∈ walkBridgeCarrier m z, ((t : ℝ) - s) ^ 2 :=
        Finset.sum_le_sum fun e _ =>
          walkInterpolant_subcell_fourth_power_le T hT m hm x e s t k hk hs hst ht
      _ = ((t : ℝ) - s) ^ 2 * ((walkBridgeCarrier m z).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hcard.le
        have hscale : 1 ≤ 27 * C := by linarith
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hscale (sq_nonneg ((t : ℝ) - s))
  -- For ordered times, use one cell or the two boundary pieces and the middle grid block.
  have hordered (s t : Set.Icc (0 : ℝ) T) (hst : (s : ℝ) ≤ (t : ℝ)) :
      (∫ f, (f t - f s) ^ 4 ∂μ) ≤ 27 * (27 * C) * ((t : ℝ) - s) ^ 2 := by
    let i := min ⌊(s : ℝ) / h⌋₊ (m - 1)
    let j := min ⌊(t : ℝ) / h⌋₊ (m - 1)
    obtain ⟨hi', hs₀, hs₁⟩ := cell_bounds T hT m hm s
    obtain ⟨hj', ht₀, ht₁⟩ := cell_bounds T hT m hm t
    change i < m at hi'
    change j < m at hj'
    have hij : i ≤ j := min_le_min
      (Nat.floor_mono (div_le_div_of_nonneg_right hst hh.le)) le_rfl
    rcases lt_or_eq_of_le hij with hij | hij
    · let p := grid (i + 1) (by omega)
      let q := grid j hj'.le
      have hp : (p : ℝ) = ((i : ℝ) + 1) * h := by
        change (↑(i + 1) : ℝ) * h = _
        push_cast
        rfl
      have hpq : (p : ℝ) ≤ q := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le
      have hsp : (s : ℝ) ≤ p := hp ▸ hs₁
      exact increment_three μ (27 * C) (by positivity) s p q t hsp hpq ht₀ hi
        (hcell s p i hi' hs₀ hsp hp.le) (hgrid (i + 1) j hij hj'.le)
        (hcell q t j hj' le_rfl ht₀ ht₁)
    · change (t : ℝ) ≤ ((j : ℝ) + 1) * h at ht₁
      rw [← hij] at ht₁
      exact (hcell s t i hi' hs₀ hst ht₁).trans (by gcongr; linarith)
  -- Reverse the increment for the opposite order and use the even fourth power.
  intro s t
  refine ⟨hi s t, ?_⟩
  change (∫ f, (f t - f s) ^ 4 ∂μ) ≤ _
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hordered s t hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    simp_rw [show ∀ f : C(Set.Icc (0 : ℝ) T, ℝ), (f t - f s) ^ 4 =
      (f s - f t) ^ 4 from fun f => by ring]
    exact hordered t s hts

open Filter
open scoped Topology

/-- The constructed interpolated bridge laws satisfy a uniform eventual fourth
moment estimate, supplying the tightness input to the bridge invariance
principle in Corwin–Hammond §6, proof of Lemmas 2.6–2.7. -/
theorem walkBridgeInterpolantLaw_eventually_fourth_moment
    (T : ℝ) (hT : 0 < T) (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (z : ℕ → ℤ) (x : ℕ → ℝ) (z₀ : ℝ)
    (hfeasible : ∀ n, (walkBridgeCarrier (m n) (z n)).Nonempty)
    (hm_tendsto : Tendsto m atTop atTop)
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (T / (m n : ℝ))) atTop (𝓝 z₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s t : Set.Icc (0 : ℝ) T,
      Integrable (fun f => (f t - f s) ^ 4)
        (walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z n)) ∧
      (∫ f, (f t - f s) ^ 4 ∂walkBridgeInterpolantLaw T hT (m n) (hm n) (x n) (z n)) ≤
        C * dist s t ^ 2 := by
  -- Convert the endpoint limit to the normalization of the accepted lattice estimate.
  have hz' : Tendsto (fun n => (z n : ℝ) / Real.sqrt (m n : ℝ)) atTop
      (𝓝 (z₀ / Real.sqrt T)) := by
    apply (hz.div_const (Real.sqrt T)).congr
    intro n
    rw [Real.sqrt_div hT.le]
    field_simp [(Real.sqrt_pos.2 hT).ne']
  obtain ⟨C, _, hC⟩ := walkBridge_increment_fourth_moment m z _ hm_tendsto (fun n
    => (walkBridgeCarrier_cone_and_parity (hfeasible n)).2) hz'
  refine ⟨27 * (27 * max C 1), by positivity, ?_⟩
  filter_upwards [hC, hm_tendsto.eventually_ge_atTop 2] with n hn hm₂
  -- Use the same enlarged constant for the lattice and fractional estimates.
  apply continuous_increment_bound T hT (m n) (hm n) hm₂ (x n) (z n) (hfeasible n)
    (max C 1) (le_max_right _ _)
  intro a d had hd
  exact (hn a d had hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end RandomWalk

end

end
