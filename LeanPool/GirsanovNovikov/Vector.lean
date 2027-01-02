/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong, The Tau Ceti contributors
-/
module

public import LeanPool.GirsanovNovikov.Novikov
public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Girsanov's theorem in dimension `d`

Girsanov's theorem for a Brownian motion and a predictable drift `u` with values in `ℝ^d`, with the
density `exp(∫_0^T ⟨u, dW⟩ - ½ ∫_0^T |u|²)`, first for bounded drifts and then under Novikov's
condition.

## Setting and conventions

* `ℝ^d` is `ι → ℝ` for a finite type `ι`. `W : ι → ℝ≥0 → Ω → ℝ` is a coordinate vector
  pre-Brownian motion relative to a raw filtration `ℱ` (`IsFilteredPreBrownianVector'`):
  independent pre-Brownian coordinates, each adapted, and the **vector** increment
  `(Wᵢ t - Wᵢ s)ᵢ` independent of `ℱ s`. This is a Tau Ceti predicate,
  `IsFilteredPreBrownianVector` (`Vector/Filtered.lean`), not in Tau Ceti v4.37.0; independence
  of each coordinate increment separately would not suffice. No path continuity is assumed.
* The drift has strongly predictable coordinates `uᵢ`. `∫_0^T ⟨u, dW⟩ = ∑ᵢ ∫_0^T uᵢ dWᵢ` with
  Tau Ceti's predictable `L²` integral of each coordinate, and `∫_0^T |u|² = ∑ᵢ ∫_0^T uᵢ²`. The
  density `wienerDriftDensityVec` is the product of the coordinate densities of
  `Bounded`, that is `exp(∑ᵢ ∫_0^T uᵢ dWᵢ - ½ ∑ᵢ ∫_0^T uᵢ²)`
  (`wienerDriftDensityVec_eq_exp`).
* Novikov's condition in dimension `d`: every coordinate has square integrable paths on `(0, T]`
  almost surely, and `exp (½ ∑ᵢ ∫_0^T uᵢ²)` is integrable.
* "`W - ∫_0^· u` is a `d`-dimensional Brownian motion on `[0, T]` under `Q`" means: for
  `s ≤ t ≤ T` the vector increment over `(s, t]` has the law `N(0, t - s)^⊗ι` under `Q`, so that
  its coordinates are independent `N(0, t - s)`, and it is independent of `ℱ s` under `Q`.
  Increments after `T` are not treated.

## Main results

* `lintegral_mul_ofReal_exp_sum_step`: one Gaussian change of law in dimension `d`.
* `exists_simpleHolding_common_grid`, `exists_simpleHolding_common_bounded_eLpNorm_sub_lt`:
  finitely many simple holdings live on one common grid; bounded approximation on it.
* `setIntegral_wienerDriftDensityVec_eq`, `integral_wienerDriftDensityVec`: the density of a
  bounded vector drift has expectation one and satisfies the martingale integral identity.
* `setIntegral_wienerDriftDensityVec_mul_exp`: the joint conditional moment generating function
  `∫_A Z_T e^{⟨c, ΔX⟩} = e^{|c|² (t - s) / 2} ∫_A Z_T`.
* `withDensity_wienerDriftDensityVec_inter_preimage`,
  `hasLaw_sub_withDensity_wienerDriftDensityVec`, `indep_sub_withDensity_wienerDriftDensityVec`:
  **Girsanov's theorem in dimension `d`** for a bounded drift.
* `integral_wienerDriftDensityVec_of_novikov`, `setIntegral_wienerDriftDensityVec_eq_of_novikov`,
  `hasLaw_sub_withDensity_wienerDriftDensityVec_of_novikov`,
  `indep_sub_withDensity_wienerDriftDensityVec_of_novikov`: the same under Novikov's condition.

## Proof

1. *One step.* For heights `θᵢ` known at `a`, the pair (heights, weight) is independent of the
   vector increment over `(a, b]`, whose law is `N(0, b - a)^⊗ι`; Tonelli on the product law and
   Fubini on the product Gaussian give `E[v e^{⟨θ, ΔW⟩ - |θ|² (b - a) / 2}] = E v`.
2. *Common grid.* The coordinates are approximated (`Bounded`) on their own grids; the
   sorted union of the grid points is a common grid on which each holding is a simple holding
   with the value at the right endpoint of each common cell as height, known at its left endpoint.
   The product of the coordinate grid likelihoods is then a martingale (step 1, cell by cell), with
   second moment at most `exp (d K² r)`.
3. *Limit and exponential formula* as in `Bounded`, coordinate by coordinate, with
   `v = u + c 1_{(s, t]}` for `c ∈ ℝ^ι`.
4. *Law.* For a continuous linear form `L = ⟨c, ·⟩`, the formula gives the moment generating
   function of the image of `Q|_A ∘ ΔX⁻¹` under `L`; Tau Ceti's `Measure.ext_of_mgf` identifies it
   with the image of `Q A · N(0, t - s)^⊗ι`, and Mathlib's `Measure.ext_of_charFunDual` (the
   Cramér–Wold device) gives `Q (A ∩ ΔX⁻¹ B) = Q A · N(0, t - s)^⊗ι B`: componentwise
   independence goes through the joint conditional moment generating function.
5. *Novikov.* Coordinatewise truncation and the abstract lemmas of `Novikov`, applied to
   `M n = ∑ᵢ ∫ u_{n,i} dWᵢ` and `V n = ∑ᵢ ∫ u_{n,i}²`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, doi:10.1007/978-1-4612-0949-2, §3.5 (Theorem 3.5.1 in dimension `d`,
  Corollary 3.5.13).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- `W` is a **coordinate vector pre-Brownian motion relative to the filtration `ℱ`**: its
coordinates are independent pre-Brownian motions adapted to `ℱ`, and for `s ≤ t` the vector
increment `(W i t - W i s)ᵢ` is independent of `ℱ s`. This copies the Tau Ceti predicate
`TauCeti.Probability.IsFilteredPreBrownianVector` in `Vector/Filtered.lean` from commit
`d3e01b8dddab765838b0ec4d912805a6d919cc28`, with the same fields and an explicit measure
argument. The predicate is absent from the pinned Tau Ceti v4.37.0. -/
structure IsFilteredPreBrownianVector' (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop extends IsPreBrownianVector W P where
  /-- Each coordinate is adapted to `ℱ`. -/
  adapted : ∀ i, Adapted ℱ (W i)
  /-- The vector increment `(W i t - W i s)ᵢ` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t →
    Indep (.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance) (ℱ s) P

namespace IsFilteredPreBrownianVector'

/-- Each coordinate of a vector pre-Brownian motion relative to `ℱ` is a pre-Brownian motion
relative to `ℱ`. -/
theorem isFilteredPreBrownianReal (hW : IsFilteredPreBrownianVector' ℱ W P) (i : ι) :
    IsFilteredPreBrownianReal ℱ (W i) P where
  toIsPreBrownianReal := hW.isPreBrownianReal i
  adapted := hW.adapted i
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    have hfun : W i t - W i s = (fun x : ι → ℝ ↦ x i) ∘ fun ω i ↦ W i t ω - W i s ω := by
      funext ω
      simp
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

theorem measurable_sub (hW : IsFilteredPreBrownianVector' ℱ W P) (s t : ℝ≥0) :
    Measurable fun ω i ↦ W i t ω - W i s ω :=
  measurable_pi_iff.2 fun i ↦ ((hW.adapted i t).mono (ℱ.le t) le_rfl).sub
    ((hW.adapted i s).mono (ℱ.le s) le_rfl)

end IsFilteredPreBrownianVector'

/-! ### One Gaussian step in dimension `d` -/

section Step

private theorem integral_exp_mul_sub_gaussianReal (c : ℝ) (v : ℝ≥0) :
    ∫ y, exp (c * y - c ^ 2 * v / 2) ∂gaussianReal 0 v = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) c
  simp only [mgf, id, zero_mul, zero_add] at h
  simp_rw [sub_eq_add_neg, exp_add, integral_mul_const, h, ← exp_add]
  ring_nf
  simp

/-- The Gaussian exponential of a fixed vector integrates to one against the product Gaussian
law. -/
private theorem lintegral_ofReal_exp_sum_pi_gaussianReal [Fintype ι] (c : ι → ℝ) (v : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (exp (∑ i, (c i * y i - c i ^ 2 * v / 2)))
      ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 v) = 1 := by
  have hint : ∀ i, Integrable (fun y ↦ exp (c i * y - c i ^ 2 * v / 2)) (gaussianReal 0 v) :=
    fun i ↦ by
      simp_rw [sub_eq_add_neg, exp_add]
      exact (integrable_exp_mul_gaussianReal (c i)).mul_const _
  simp_rw [exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ fun y ↦ Finset.prod_nonneg fun i _ ↦ (exp_pos _).le),
    integral_fintype_prod_eq_prod (f := fun i y ↦ exp (c i * y - c i ^ 2 * v / 2))]
  simp [integral_exp_mul_sub_gaussianReal]

/-- **One normalized exponential step in dimension `d`.** A nonnegative weight known at `a` keeps
its integral when multiplied by `exp (∑ᵢ θᵢ (Wᵢ b - Wᵢ a) - ∑ᵢ θᵢ² (b - a) / 2)`, for heights
`θᵢ` known at `a`. The heights need not be bounded or integrable. -/
theorem lintegral_mul_ofReal_exp_sum_step [Fintype ι] (hW : IsFilteredPreBrownianVector' ℱ W P)
    {a b : ℝ≥0} (hab : a ≤ b) {θ : ι → Ω → ℝ} (hθ : ∀ i, Measurable[ℱ a] (θ i))
    {v : Ω → ℝ≥0∞} (hv : Measurable[ℱ a] v) :
    ∫⁻ ω, v ω * ENNReal.ofReal (exp (∑ i, (θ i ω * (W i b ω - W i a ω) -
      θ i ω ^ 2 * ((b : ℝ) - a) / 2))) ∂P = ∫⁻ ω, v ω ∂P := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  set Y : Ω → ι → ℝ := fun ω i ↦ W i b ω - W i a ω
  set Ξ : Ω → (ι → ℝ) × ℝ≥0∞ := fun ω ↦ (fun i ↦ θ i ω, v ω)
  have hΞa : Measurable[ℱ a] Ξ :=
    Measurable.prodMk (m := ℱ a) ((@measurable_pi_iff _ _ _ (ℱ a) _ _).2 hθ) hv
  have hΞ : Measurable Ξ := hΞa.mono (ℱ.le a) le_rfl
  have hY : Measurable Y := hW.measurable_sub a b
  have hind : IndepFun Ξ Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (hW.indep_sub hab).symm hΞa.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hΞ.aemeasurable hY.aemeasurable).1 hind
  have hlawY : P.map Y = Measure.pi fun _ ↦ gaussianReal 0 (b - a) :=
    (hW.toIsPreBrownianVector.hasLaw_sub_pi hab).map_eq
  set F : (ι → ℝ) × ℝ≥0∞ → (ι → ℝ) → ℝ≥0∞ := fun x y ↦
    x.2 * ENNReal.ofReal (exp (∑ i, (x.1 i * y i - x.1 i ^ 2 * ((b : ℝ) - a) / 2)))
  have hF : Measurable (Function.uncurry F) := by
    unfold F
    fun_prop
  calc ∫⁻ ω, v ω * ENNReal.ofReal (exp (∑ i, (θ i ω * (W i b ω - W i a ω) -
        θ i ω ^ 2 * ((b : ℝ) - a) / 2))) ∂P
      = ∫⁻ p, Function.uncurry F p ∂(P.map fun ω ↦ (Ξ ω, Y ω)) := by
        rw [lintegral_map hF (hΞ.prodMk hY)]
        rfl
    _ = ∫⁻ x, ∫⁻ y, F x y ∂(P.map Y) ∂(P.map Ξ) := by
        rw [hmap, lintegral_prod _ hF.aemeasurable]
        rfl
    _ = ∫⁻ x, x.2 ∂(P.map Ξ) := by
        refine lintegral_congr fun x ↦ ?_
        have hmeas : Measurable fun y : ι → ℝ ↦ ENNReal.ofReal (exp (∑ i, (x.1 i * y i -
            x.1 i ^ 2 * ((b : ℝ) - a) / 2))) :=
          (Measurable.exp (Finset.measurable_sum _ fun i _ ↦
            ((measurable_pi_apply i).const_mul _).sub_const _)).ennreal_ofReal
        rw [lintegral_const_mul _ hmeas, hlawY]
        have h := lintegral_ofReal_exp_sum_pi_gaussianReal x.1 (b - a)
        rw [NNReal.coe_sub hab] at h
        rw [h, mul_one]
    _ = ∫⁻ ω, v ω ∂P := lintegral_map measurable_snd hΞ

end Step

/-! ### Products of grid likelihoods on a common grid -/

section Grid

variable [Fintype ι]

/-- **Products of grid likelihoods integrate out.** A nonnegative weight known at the first date
keeps its integral when multiplied by the product over the coordinates of grid likelihoods on a
common grid. Only the heights of nonempty cells need to be known at their left endpoints. -/
theorem lintegral_mul_ofReal_prod_gridExponential (hW : IsFilteredPreBrownianVector' ℱ W P)
    {σ : ℕ → ℝ≥0} {η : ι → ℕ → Ω → ℝ} {m : ℕ} (hσ : MonotoneOn σ (Iic m))
    (hη : ∀ i, ∀ j < m, σ j < σ (j + 1) → Measurable[ℱ (σ j)] (η i j)) {w : Ω → ℝ≥0∞}
    (hw : Measurable[ℱ (σ 0)] w) :
    ∫⁻ ω, w ω * ENNReal.ofReal (∏ i, gridExponential σ (η i) (W i) m ω) ∂P =
      ∫⁻ ω, w ω ∂P := by
  induction m with
  | zero => simp [gridExponential_zero]
  | succ m ih =>
    have hσ' : MonotoneOn σ (Iic m) := hσ.mono (Iic_subset_Iic.mpr (Nat.le_succ m))
    have hη' : ∀ i, ∀ j < m, σ j < σ (j + 1) → Measurable[ℱ (σ j)] (η i j) :=
      fun i j hj ↦ hη i j (by omega)
    have hle : σ m ≤ σ (m + 1) := hσ (by simp) (by simp) (Nat.le_succ m)
    have hsplit : ∀ ω, w ω * ENNReal.ofReal (∏ i, gridExponential σ (η i) (W i) (m + 1) ω) =
        (w ω * ENNReal.ofReal (∏ i, gridExponential σ (η i) (W i) m ω)) *
          ENNReal.ofReal (exp (∑ i, (η i m ω * (W i (σ (m + 1)) ω - W i (σ m) ω) -
            η i m ω ^ 2 * ((σ (m + 1) : ℝ) - σ m) / 2))) := fun ω ↦ by
      simp_rw [gridExponential_succ]
      rw [Finset.prod_mul_distrib, ← exp_sum, ENNReal.ofReal_mul
        (Finset.prod_nonneg fun i _ ↦ (gridExponential_pos _ _ _ _ _).le), mul_assoc]
    simp_rw [hsplit]
    rcases hle.lt_or_eq with hlt | heq
    · have hv : Measurable[ℱ (σ m)] fun ω ↦
          w ω * ENNReal.ofReal (∏ i, gridExponential σ (η i) (W i) m ω) :=
        (hw.mono (ℱ.mono (hσ' (by simp) (by simp) (Nat.zero_le m))) le_rfl).mul
          (Finset.measurable_prod _ fun i _ ↦
            measurable_gridExponential_of_lt (hW.adapted i) hσ' (hη' i)).ennreal_ofReal
      rw [lintegral_mul_ofReal_exp_sum_step hW hle (fun i ↦ hη i m (by omega) hlt) hv,
        ih hσ' hη']
    · simp only [heq, sub_self, mul_zero, zero_div, Finset.sum_const_zero, exp_zero,
        ENNReal.ofReal_one, mul_one]
      exact ih hσ' hη'

variable {τ : ℕ → ℝ≥0} {a : ι → ℕ → Ω → ℝ} {n : ℕ}

/-- **Martingale property of a product of grid likelihoods.** On an event known at `s ≤ r`, the
product clipped at `r` has the same integral as the product clipped at `s`. -/
theorem setLIntegral_ofReal_prod_gridExponential_min (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hτ : Monotone τ) (ha : ∀ i j, Measurable[ℱ (τ j)] (a i j)) {s r : ℝ≥0} (hsr : s ≤ r)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (∏ i, gridExponential (fun j ↦ min (τ j) r) (a i) (W i) n ω) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal
        (∏ i, gridExponential (fun j ↦ min (τ j) s) (a i) (W i) n ω) ∂P := by
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hX : Measurable[ℱ s] fun ω ↦ ∏ i, gridExponential (fun j ↦ min (τ j) s) (a i) (W i) n ω :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_gridExponential_of_lt (hW.adapted i)
      (fun i _ j _ hij ↦ min_le_min_right s (hτ hij))
      (fun j _ h ↦ measurable_of_min_lt (ha i) h)).mono (ℱ.mono (min_le_right _ _)) le_rfl
  have hw : Measurable[ℱ (max s (min (τ 0) r))] (A.indicator fun ω ↦ ENNReal.ofReal
      (∏ i, gridExponential (fun j ↦ min (τ j) s) (a i) (W i) n ω)) :=
    (hX.ennreal_ofReal.indicator hA).mono (ℱ.mono (le_max_left _ _)) le_rfl
  have hG := lintegral_mul_ofReal_prod_gridExponential hW (m := n)
    (σ := fun j ↦ max s (min (τ j) r)) (η := a)
    (fun i _ j _ hij ↦ max_le_max le_rfl (min_le_min_right r (hτ hij)))
    (fun i j _ h ↦ measurable_of_max_min_lt (ha i) h) hw
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm, ← hG]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [indicator_of_mem hω]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (gridExponential_pos _ _ _ _ _).le),
      ← Finset.prod_mul_distrib]
    simp_rw [gridExponential_min_eq_mul τ _ n hsr ω]
  · simp [indicator_of_notMem hω]

/-- **Uniform second moment of products of bounded grid likelihoods.** -/
theorem lintegral_enorm_sq_prod_gridExponential_min_le (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hτ : Monotone τ) (ha : ∀ i j, Measurable[ℱ (τ j)] (a i j)) {K : ℝ}
    (hK : ∀ i j ω, |a i j ω| ≤ K) (r : ℝ≥0) :
    ∫⁻ ω, ‖∏ i, gridExponential (fun j ↦ min (τ j) r) (a i) (W i) n ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (exp (Fintype.card ι * (K ^ 2 * r))) := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  have hσ : Monotone fun j ↦ min (τ j) r := fun i j hij ↦ min_le_min_right r (hτ hij)
  have hG := lintegral_mul_ofReal_prod_gridExponential hW (m := n)
    (σ := fun j ↦ min (τ j) r) (η := fun i j ω ↦ 2 * a i j ω)
    (fun i _ j _ hij ↦ hσ hij) (fun i j _ h ↦ (measurable_of_min_lt (ha i) h).const_mul 2)
    (w := fun _ ↦ 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at hG
  calc ∫⁻ ω, ‖∏ i, gridExponential (fun j ↦ min (τ j) r) (a i) (W i) n ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (∏ i, gridExponential (fun j ↦ min (τ j) r)
          (fun j ω ↦ 2 * a i j ω) (W i) n ω) * ENNReal.ofReal (exp (Fintype.card ι * (K ^ 2 * r)))
            ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have hpos : 0 ≤ ∏ i, gridExponential (fun j ↦ min (τ j) r) (a i) (W i) n ω :=
          Finset.prod_nonneg fun i _ ↦ (gridExponential_pos _ _ _ _ _).le
        rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (gridExponential_pos _ _ _ _ _).le),
          Real.eNorm_eq_ofReal hpos, ← ENNReal.ofReal_pow hpos]
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.prod_pow, Real.exp_natCast_mul, ← Finset.card_univ, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) fun i _ ↦ ?_
        refine (gridExponential_sq_le (hσ.monotoneOn _) _ ω fun j _ ↦ hK i j ω).trans ?_
        apply mul_le_mul_of_nonneg_left _ (gridExponential_pos _ _ _ _ _).le
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
        have h₁ : ((min (τ n) r : ℝ≥0) : ℝ) ≤ r := NNReal.coe_le_coe.mpr (min_le_right _ _)
        have h₀ : (0 : ℝ) ≤ ((min (τ 0) r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        linarith
    _ = ENNReal.ofReal (exp (Fintype.card ι * (K ^ 2 * r))) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hG, one_mul]

end Grid

/-! ### A common grid for finitely many simple holdings -/

section CommonGrid

open TauCeti.Finance

/-- A simple holding takes one value on an interval `(y, z]` that contains no grid point in its
interior. -/
theorem simpleHolding_eq_of_forall_notMem_Ioo {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    {y z x x' : ℝ≥0} (hτ : ∀ j ≤ n, τ j ∉ Ioo y z) (hx : x ∈ Ioc y z) (hx' : x' ∈ Ioc y z)
    (ω : Ω) : simpleHolding τ n a x ω = simpleHolding τ n a x' ω := by
  simp only [simpleHolding_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j < n := Finset.mem_range.1 hj
  have key : ∀ p ∈ Ioc y z, p ∈ Ioc (τ j) (τ (j + 1)) ↔ τ j ≤ y ∧ z ≤ τ (j + 1) := by
    intro p hp
    have h₀ := hτ j hj.le
    have h₁ := hτ (j + 1) hj
    simp only [mem_Ioo, not_and_or, not_lt] at h₀ h₁
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨h₀.resolve_right fun h ↦ (hlo.trans_le hp.2).not_ge h, ?_⟩
      exact h₁.resolve_left fun h ↦ (hp.1.trans_le hhi).not_ge h
    · rintro ⟨hlo, hhi⟩
      exact ⟨hlo.trans_lt hp.1, hp.2.trans hhi⟩
  by_cases h : τ j ≤ y ∧ z ≤ τ (j + 1)
  · rw [indicator_of_mem ((key x hx).2 h), indicator_of_mem ((key x' hx').2 h)]
  · rw [indicator_of_notMem fun h' ↦ h ((key x hx).1 h'),
      indicator_of_notMem fun h' ↦ h ((key x' hx').1 h')]

/-- **A common grid.** Finitely many simple holdings on monotone grids are simple holdings on one
common monotone grid: the height of a common cell is the value of the holding at its right
endpoint, and it is known at the left endpoint of the common cell. -/
theorem exists_simpleHolding_common_grid {κ : Type*} [Finite κ] {τ : κ → ℕ → ℝ≥0} {n : κ → ℕ}
    {a : κ → ℕ → Ω → ℝ} (hτ : ∀ i, Monotone (τ i))
    (ha : ∀ i j, StronglyMeasurable[ℱ (τ i j)] (a i j)) :
    ∃ (N : ℕ) (σ : ℕ → ℝ≥0), Monotone σ ∧
      (∀ i k, StronglyMeasurable[ℱ (σ k)] fun ω ↦ simpleHolding (τ i) (n i) (a i) (σ (k + 1)) ω) ∧
      ∀ i, simpleHolding σ N (fun k ω ↦ simpleHolding (τ i) (n i) (a i) (σ (k + 1)) ω) =
        simpleHolding (τ i) (n i) (a i) := by
  classical
  have := Fintype.ofFinite κ
  set S : Finset ℝ≥0 := insert 0 (Finset.univ.biUnion fun i ↦ (Finset.range (n i + 1)).image (τ i))
  have hS : ∀ i, ∀ j ≤ n i, τ i j ∈ S := fun i j hj ↦ Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2
      ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩⟩)
  set L := S.card
  have hL : 0 < L := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  set e := S.orderEmbOfFin rfl
  set σ : ℕ → ℝ≥0 := fun k ↦ e ⟨min k (L - 1), by omega⟩
  set N := L - 1
  have hσ : Monotone σ := fun k k' hkk' ↦ e.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hkk'))
  have hσl : ∀ l (hl : l < L), σ l = e ⟨l, hl⟩ := fun l hl ↦ by
    simp only [σ, min_eq_left (Nat.le_sub_one_of_lt hl)]
  have hmem : ∀ p ∈ S, ∃ l < L, p = σ l := fun p hp ↦ by
    have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    obtain ⟨⟨l, hl⟩, rfl⟩ := this
    exact ⟨l, hl, (hσl l hl).symm⟩
  have hbounds : ∀ p ∈ S, σ 0 ≤ p ∧ p ≤ σ N := fun p hp ↦ by
    obtain ⟨l, hl, rfl⟩ := hmem p hp
    exact ⟨hσ (Nat.zero_le _), hσ (Nat.le_sub_one_of_lt hl)⟩
  have hgap : ∀ k < N, ∀ p ∈ S, p ∉ Ioo (σ k) (σ (k + 1)) := by
    rintro k hk p hp ⟨h₁, h₂⟩
    obtain ⟨l, hl, rfl⟩ := hmem p hp
    rw [hσl k (by omega), hσl l hl] at h₁
    rw [hσl l hl, hσl (k + 1) (by omega)] at h₂
    have h₁' := e.lt_iff_lt.1 h₁
    have h₂' := e.lt_iff_lt.1 h₂
    simp only [Fin.mk_lt_mk] at h₁' h₂'
    omega
  have hleft : ∀ k, ∀ p ∈ S, p < σ (k + 1) → p ≤ σ k := by
    intro k p hp hlt
    by_cases hk : k < N
    · by_contra hc
      exact hgap k hk p hp ⟨lt_of_not_ge hc, hlt⟩
    · have : σ k = σ N := by
        simp only [σ]
        congr 2
        omega
      rw [this]
      exact (hbounds p hp).2
  refine ⟨N, σ, hσ, fun i k ↦ ?_, fun i ↦ ?_⟩
  · simp only [simpleHolding_def]
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    by_cases hx : σ (k + 1) ∈ Ioc (τ i j) (τ i (j + 1))
    · simp only [indicator_of_mem hx]
      exact (ha i j).mono (ℱ.mono (hleft k _ (hS i j (Finset.mem_range.1 hj).le) hx.1))
    · simp only [indicator_of_notMem hx]
      exact stronglyMeasurable_const
  · funext x ω
    by_cases hx : x ∈ Ioc (σ 0) (σ N)
    · obtain ⟨k, hk, hxk⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hx
      rw [simpleHolding_of_mem_Ioc (hσ.monotoneOn _) hk hxk]
      exact simpleHolding_eq_of_forall_notMem_Ioo (fun j hj ↦ hgap k hk _ (hS i j hj))
        ⟨hxk.1.trans_le hxk.2, le_rfl⟩ hxk ω
    · rw [simpleHolding_of_notMem_Ioc (hσ.monotoneOn _) hx, simpleHolding_of_notMem_Ioc
        ((hτ i).monotoneOn _) fun h ↦ hx ⟨(hbounds _ (hS i 0 (Nat.zero_le _))).1.trans_lt h.1,
          h.2.trans (hbounds _ (hS i (n i) le_rfl)).2⟩]

/-- **Bounded grid approximation on a common grid.** Finitely many strongly predictable processes
bounded by `K ≥ 0` are approximated in time-product `L²` by simple holdings on one common grid,
with heights bounded by `K` and known at the left endpoints of their cells. -/
theorem exists_simpleHolding_common_bounded_eLpNorm_sub_lt [Finite ι] [IsFiniteMeasure P]
    {u : ι → ℝ≥0 → Ω → ℝ} (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i x ω, |u i x ω| ≤ K) (r : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (σ : ℕ → ℝ≥0) (b : ι → ℕ → Ω → ℝ), Monotone σ ∧
      (∀ i k, StronglyMeasurable[ℱ (σ k)] (b i k)) ∧ (∀ i k ω, |b i k ω| ≤ K) ∧
      ∀ i, eLpNorm (fun p ↦ simpleHolding σ N (b i) p.1 p.2 - u i p.1 p.2) 2
        ((timeMeasure r).prod P) < ε := by
  choose n τ a hτ ha haK herr using fun i ↦
    exists_simpleHolding_bounded_eLpNorm_sub_lt (P := P) (hu i) hK0 (hK i) r hε
  obtain ⟨N, σ, hσ, hb, heq⟩ := exists_simpleHolding_common_grid (ℱ := ℱ) hτ ha
  refine ⟨N, σ, fun i k ω ↦ simpleHolding (τ i) (n i) (a i) (σ (k + 1)) ω, hσ, hb,
    fun i k ω ↦ abs_simpleHolding_le ((hτ i).monotoneOn _) hK0 (haK i) _ ω, fun i ↦ ?_⟩
  rw [heq i]
  exact herr i

end CommonGrid

/-! ### Finite sums in measure -/

/-- A finite sum of sequences converging in measure converges in measure, on a finite measure
space. -/
theorem tendstoInMeasure_finset_sum [IsFiniteMeasure P] {κ : Type*} (s : Finset κ)
    {f : κ → ℕ → Ω → ℝ} {g : κ → Ω → ℝ} (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (g i))
    (hm : ∀ i n, AEStronglyMeasurable (f i n) P) :
    TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s, f i n ω) atTop fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine TendstoInMeasure.continuous_comp₂ (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (φ := fun x y ↦ x + y) (by fun_prop)
      (Eventually.of_forall fun n ↦
        (hm i n).add (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hm j n))

/-! ### The density of a vector drift -/

section Density

variable [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ}

/-- The Doléans exponential `exp(∑ᵢ ∫_0^r uᵢ dWᵢ - ½ ∫_0^r |u|²)` of a vector drift on the
horizon `r`, as the product of the coordinate densities (`wienerDriftDensityVec_eq_exp`). -/
def wienerDriftDensityVec (hW : IsFilteredPreBrownianVector' ℱ W P) (r : ℝ≥0)
    (u : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ i, wienerDriftDensity (hW.isFilteredPreBrownianReal i) r (u i) ω

theorem wienerDriftDensityVec_eq_exp (hW : IsFilteredPreBrownianVector' ℱ W P) (r : ℝ≥0)
    (u : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    wienerDriftDensityVec hW r u ω = exp (∑ i, wienerDriftIntegral (hW.isFilteredPreBrownianReal i)
      r (u i) ω - (∑ i, wienerDriftEnergy r (u i) ω) / 2) := by
  rw [wienerDriftDensityVec, Finset.sum_div, ← Finset.sum_sub_distrib, exp_sum]
  rfl

theorem wienerDriftDensityVec_pos (hW : IsFilteredPreBrownianVector' ℱ W P) (r : ℝ≥0)
    (u : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : 0 < wienerDriftDensityVec hW r u ω :=
  Finset.prod_pos fun _ _ ↦ wienerDriftDensity_pos _ r _ ω

theorem measurable_wienerDriftDensityVec (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) (r : ℝ≥0) :
    Measurable (wienerDriftDensityVec hW r u) :=
  Finset.measurable_prod _ fun i _ ↦ measurable_wienerDriftDensity _ (hu i) r

/-- **The density of a bounded vector drift is a martingale.** For bounded strongly predictable
coordinates `uᵢ`, `s ≤ r` and an event `A` known at `s`, the densities on the horizons `r` and
`s` have the same integral on `A`. -/
theorem setIntegral_wienerDriftDensityVec_eq (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK : ∀ i x ω, |u i x ω| ≤ K)
    {s r : ℝ≥0} (hsr : s ≤ r) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, wienerDriftDensityVec hW r u ω ∂P =
      ∫ ω in A, wienerDriftDensityVec hW s u ω ∂P := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  set K₀ := max K 0
  have hK₀ : ∀ i x ω, |u i x ω| ≤ K₀ := fun i x ω ↦ (hK i x ω).trans (le_max_left _ _)
  have hK₀0 : 0 ≤ K₀ := le_max_right _ _
  have happrox : ∀ k : ℕ, ∃ (N : ℕ) (σ : ℕ → ℝ≥0) (b : ι → ℕ → Ω → ℝ), Monotone σ ∧
      (∀ i j, StronglyMeasurable[ℱ (σ j)] (b i j)) ∧ (∀ i j ω, |b i j ω| ≤ K₀) ∧
      ∀ i, eLpNorm (fun p ↦ TauCeti.Finance.simpleHolding σ N (b i) p.1 p.2 - u i p.1 p.2) 2
        ((timeMeasure r).prod P) < (k : ℝ≥0∞)⁻¹ := fun k ↦
    exists_simpleHolding_common_bounded_eLpNorm_sub_lt hu hK₀0 hK₀ r
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  choose N σ b hσ hb hbK herr using happrox
  set h : ℕ → ι → ℝ≥0 → Ω → ℝ := fun k i ↦ TauCeti.Finance.simpleHolding (σ k) (N k) (b k i)
  have hh : ∀ k i, IsStronglyPredictable ℱ (h k i) := fun k i ↦
    TauCeti.Finance.isStronglyPredictable_simpleHolding fun j _ ↦ hb k i j
  have hhK : ∀ k i x ω, |h k i x ω| ≤ K₀ := fun k i ↦
    abs_simpleHolding_le ((hσ k).monotoneOn _) hK₀0 (hbK k i)
  have hlim : ∀ i, Tendsto (fun k ↦ eLpNorm (fun p ↦ h k i p.1 p.2 - u i p.1 p.2) 2
      ((timeMeasure r).prod P)) atTop (𝓝 0) := fun i ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun k ↦ (herr k i).le
  set G : ℝ≥0 → ℕ → Ω → ℝ := fun q k ω ↦
    ∏ i, gridExponential (fun j ↦ min (σ k j) q) (b k i) (W i) (N k) ω
  have hGm : ∀ q k, Measurable (G q k) := fun q k ↦ Finset.measurable_prod _ fun i _ ↦
    (measurable_gridExponential_of_lt (hW.adapted i)
      (fun _ _ j _ hij ↦ min_le_min_right q (hσ k hij))
      (fun j _ hj ↦ measurable_of_min_lt (fun j ↦ (hb k i j).measurable) hj)).mono
      (ℱ.le _) le_rfl
  have hGeq : ∀ q k, wienerDriftDensityVec hW q (h k) =ᵐ[P] G q k := fun q k ↦ by
    filter_upwards [ae_all_iff.2 fun i ↦ wienerDriftDensity_simpleHolding_ae_eq
      (hW.isFilteredPreBrownianReal i) (hσ k) (hb k i) (hbK k i) q] with ω hω
    exact Finset.prod_congr rfl fun i _ ↦ hω i
  have hGsq : ∀ q k, MemLp (G q k) 2 P ∧
      ∫ ω, G q k ω ^ 2 ∂P ≤ exp (Fintype.card ι * (K₀ ^ 2 * q)) := fun q k ↦
    memLp_two_and_integral_sq_le_of_lintegral (hGm q k).aestronglyMeasurable (exp_pos _).le
      (lintegral_enorm_sq_prod_gridExponential_min_le hW (hσ k)
        (fun i j ↦ (hb k i j).measurable) (hbK k) q)
  have hsub : ∀ q ≤ r, ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ G q (ns (ms k)) ω) atTop
        (𝓝 (wienerDriftDensityVec hW q u ω)) := by
    intro q hqr ns hns
    have hL : TendstoInMeasure P (fun k ω ↦ ∑ i, (wienerDriftIntegral
        (hW.isFilteredPreBrownianReal i) q (h k i) ω - wienerDriftEnergy q (h k i) ω / 2))
        atTop fun ω ↦ ∑ i, (wienerDriftIntegral (hW.isFilteredPreBrownianReal i) q (u i) ω -
          wienerDriftEnergy q (u i) ω / 2) := by
      refine tendstoInMeasure_finset_sum _ (fun i _ ↦ ?_) fun i k ↦
        ((stronglyMeasurable_wienerDriftIntegral _ q _).measurable.sub
          ((stronglyMeasurable_wienerDriftEnergy (hh k i) q).measurable.div_const
            2)).aestronglyMeasurable
      exact TendstoInMeasure.continuous_comp₂
        (tendstoInMeasure_wienerDriftIntegral (hW.isFilteredPreBrownianReal i) (hu i) (hK₀ i)
          (fun k ↦ hh k i) (fun k ↦ hhK k i) hqr (hlim i))
        (tendstoInMeasure_wienerDriftEnergy (hu i) (hK₀ i) (fun k ↦ hh k i) (fun k ↦ hhK k i)
          hqr (hlim i)) (φ := fun x y ↦ x - y / 2) (by fun_prop) (Eventually.of_forall fun k ↦
        ((stronglyMeasurable_wienerDriftIntegral _ q _).measurable.sub
          ((stronglyMeasurable_wienerDriftEnergy (hh k i) q).measurable.div_const
            2)).aestronglyMeasurable)
    obtain ⟨ms, hms, hae⟩ := (hL.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    filter_upwards [hae, ae_all_iff.2 fun k ↦ hGeq q k] with ω h₁ h₂
    have hexp : ∀ (v : ι → ℝ≥0 → Ω → ℝ), wienerDriftDensityVec hW q v ω =
        exp (∑ i, (wienerDriftIntegral (hW.isFilteredPreBrownianReal i) q (v i) ω -
          wienerDriftEnergy q (v i) ω / 2)) := fun v ↦ by
      rw [wienerDriftDensityVec_eq_exp, Finset.sum_sub_distrib, Finset.sum_div]
    rw [hexp u]
    refine ((continuous_exp.tendsto _).comp h₁).congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [← h₂, hexp]
  have hconv : ∀ q ≤ r, Tendsto (fun k ↦ ∫ ω in A, G q k ω ∂P) atTop
      (𝓝 (∫ ω in A, wienerDriftDensityVec hW q u ω ∂P)) := by
    intro q hqr
    obtain ⟨ms, hms⟩ := hsub q hqr id tendsto_id
    have hg2 : MemLp (wienerDriftDensityVec hW q u) 2 P :=
      MathFin.memLp_two_of_subseq_ae_of_sq_bound (fun k ↦ (hGsq q k).1) (hGm q)
        (fun k ↦ (hGsq q k).2) ⟨ms, hms⟩
    exact MathFin.tendsto_setIntegral_of_subseq_ae_of_sq_bound (fun k ↦ (hGsq q k).1)
      (fun k ↦ (hGsq q k).2) (hg2.mono_exponent (by norm_num)) (hsub q hqr) A
  have hG0 : ∀ q k, 0 ≤ᵐ[P.restrict A] G q k := fun q k ↦
    ae_of_all _ fun ω ↦ Finset.prod_nonneg fun i _ ↦ (gridExponential_pos _ _ _ _ _).le
  have hstep : ∀ k, ∫ ω in A, G r k ω ∂P = ∫ ω in A, G s k ω ∂P := by
    intro k
    rw [integral_eq_lintegral_of_nonneg_ae (hG0 r k) (hGm r k).aestronglyMeasurable.restrict,
      integral_eq_lintegral_of_nonneg_ae (hG0 s k) (hGm s k).aestronglyMeasurable.restrict,
      setLIntegral_ofReal_prod_gridExponential_min hW (hσ k) (fun i j ↦ (hb k i j).measurable)
        hsr hA]
  exact tendsto_nhds_unique ((hconv r le_rfl).congr hstep) (hconv s hsr)

/-- On the horizon `0` the density of a vector drift is `1`. -/
theorem wienerDriftDensityVec_zero_ae_eq (hW : IsFilteredPreBrownianVector' ℱ W P)
    (u : ι → ℝ≥0 → Ω → ℝ) : wienerDriftDensityVec hW 0 u =ᵐ[P] 1 := by
  filter_upwards [ae_all_iff.2 fun i ↦ wienerDriftDensity_zero_ae_eq
    (hW.isFilteredPreBrownianReal i) (u i)] with ω hω
  simp [wienerDriftDensityVec, hω]

/-- **Normalization in dimension `d`.** For bounded strongly predictable coordinates, the
density `exp(∑ᵢ ∫_0^T uᵢ dWᵢ - ½ ∫_0^T |u|²)` has expectation one. -/
theorem integral_wienerDriftDensityVec (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK : ∀ i x ω, |u i x ω| ≤ K) (T : ℝ≥0) :
    ∫ ω, wienerDriftDensityVec hW T u ω ∂P = 1 := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  have h := setIntegral_wienerDriftDensityVec_eq hW hu hK (zero_le : (0 : ℝ≥0) ≤ T)
    (A := univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  exact h.trans ((integral_congr_ae (wienerDriftDensityVec_zero_ae_eq hW u)).trans (by simp))

theorem integrable_wienerDriftDensityVec (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK : ∀ i x ω, |u i x ω| ≤ K) (T : ℝ≥0) :
    Integrable (wienerDriftDensityVec hW T u) P :=
  Integrable.of_integral_ne_zero (by rw [integral_wienerDriftDensityVec hW hu hK T]; simp)

/-- The Girsanov measure of a bounded vector drift is a probability measure. -/
theorem isProbabilityMeasure_withDensity_wienerDriftDensityVec
    (hW : IsFilteredPreBrownianVector' ℱ W P) (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ}
    (hK : ∀ i x ω, |u i x ω| ≤ K) (T : ℝ≥0) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_wienerDriftDensityVec hW hu hK T)
      (ae_of_all _ fun ω ↦ (wienerDriftDensityVec_pos hW T u ω).le),
    integral_wienerDriftDensityVec hW hu hK T, ENNReal.ofReal_one]

end Density

/-! ### The exponential formula in dimension `d` -/

section Exponential

variable {W₁ : ℝ≥0 → Ω → ℝ}

/-- **Shifting a drift by a constant on a cell.** For a bounded strongly predictable drift `u`,
`s ≤ t ≤ T` and a real `c`, the density of `u + c 1_{(s, t]}` on the horizon `T` is that of `u`
times `exp (c ΔX - c² (t - s) / 2)`, where `ΔX` is the increment of `W - ∫_0^· u` over
`(s, t]`. -/
theorem wienerDriftDensity_add_indicator_ae_eq (hW : IsFilteredPreBrownianReal ℱ W₁ P)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) {K : ℝ} (hK : ∀ x ω, |u x ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (c : ℝ) :
    wienerDriftDensity hW T (fun x ω ↦ u x ω + c * (Ioc s t).indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[P]
      fun ω ↦ wienerDriftDensity hW T u ω *
        exp (c * ((W₁ t ω - wienerDriftShift t u ω) - (W₁ s ω - wienerDriftShift s u ω))) *
          exp (-(c ^ 2 * ((t : ℝ) - s) / 2)) := by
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
  have hI : wienerDriftIntegral hW T v =ᵐ[P]
      fun ω ↦ wienerDriftIntegral hW T u ω + c * (W₁ t ω - W₁ s ω) := by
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
  filter_upwards [hI] with ω hω
  rw [wienerDriftDensity, wienerDriftDensity, hω, hE, ← exp_add, ← exp_add]
  congr 1
  ring

variable [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ}

/-- **The exponential formula in dimension `d`.** For bounded strongly predictable coordinates
`uᵢ`, times `s ≤ t ≤ T`, an event `A` known at `s` and `c ∈ ℝ^ι`, the density on the horizon `T`
gives the increment of `X = W - ∫_0^· u` over `(s, t]` the conditional moment generating function
`exp (|c|² (t - s) / 2)` of `N(0, (t - s) I)`. -/
theorem setIntegral_wienerDriftDensityVec_mul_exp (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK : ∀ i x ω, |u i x ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (c : ι → ℝ) :
    ∫ ω in A, wienerDriftDensityVec hW T u ω * exp (∑ i, c i * ((W i t ω -
      wienerDriftShift t (u i) ω) - (W i s ω - wienerDriftShift s (u i) ω))) ∂P =
      exp (∑ i, c i ^ 2 * ((t : ℝ) - s) / 2) * ∫ ω in A, wienerDriftDensityVec hW T u ω ∂P := by
  set e : ℝ≥0 → ℝ := fun x ↦ (Ioc s t).indicator (fun _ ↦ (1 : ℝ)) x
  set v : ι → ℝ≥0 → Ω → ℝ := fun i x ω ↦ u i x ω + c i * e x
  have he : IsStronglyPredictable ℱ fun x (_ : Ω) ↦ e x :=
    isStronglyPredictable_indicator_Ioc (ξ := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
  have hv : ∀ i, IsStronglyPredictable ℱ (v i) := fun i ↦
    (hu i).add (show IsStronglyPredictable ℱ fun x (_ : Ω) ↦ c i * e x from he.const_mul (c i))
  have he1 : ∀ x, |e x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Ioc s t <;> simp [e, hx]
  set C := K + ∑ i, |c i|
  have hCK : ∀ i, K + |c i| ≤ C := fun i ↦
    by linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i)]
  have hvK : ∀ i x ω, |v i x ω| ≤ C := fun i x ω ↦ by
    refine (abs_add_le _ _).trans ((add_le_add (hK i x ω) ?_).trans (hCK i))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he1 x)
  have hK' : ∀ i x ω, |u i x ω| ≤ C := fun i x ω ↦
    (hK i x ω).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hCK i))
  have hZ : wienerDriftDensityVec hW T v =ᵐ[P] fun ω ↦ wienerDriftDensityVec hW T u ω *
      exp (∑ i, c i * ((W i t ω - wienerDriftShift t (u i) ω) -
        (W i s ω - wienerDriftShift s (u i) ω))) *
        exp (-(∑ i, c i ^ 2 * ((t : ℝ) - s) / 2)) := by
    filter_upwards [ae_all_iff.2 fun i ↦ wienerDriftDensity_add_indicator_ae_eq
      (hW.isFilteredPreBrownianReal i) (hu i) (hK i) hst htT (c i)] with ω hω
    simp only [wienerDriftDensityVec]
    rw [Finset.prod_congr rfl fun i _ ↦ hω i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← exp_sum, ← exp_sum, ← Finset.sum_neg_distrib]
  have hcongr : wienerDriftDensityVec hW s v = wienerDriftDensityVec hW s u := by
    funext ω
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [wienerDriftDensity_congr (hW.isFilteredPreBrownianReal i) (hu i) (hv i) (K := C) (hK' i)
      (hvK i) (fun x hx ω ↦ by
        have : x ∉ Ioc s t := fun h ↦ not_le.mpr h.1 hx.2
        simp [v, e, this])]
  have hmart : ∫ ω in A, wienerDriftDensityVec hW T v ω ∂P =
      ∫ ω in A, wienerDriftDensityVec hW T u ω ∂P := by
    rw [setIntegral_wienerDriftDensityVec_eq hW hv hvK (hst.trans htT) hA, hcongr,
      setIntegral_wienerDriftDensityVec_eq hW hu hK (hst.trans htT) hA]
  calc ∫ ω in A, wienerDriftDensityVec hW T u ω * exp (∑ i, c i * ((W i t ω -
        wienerDriftShift t (u i) ω) - (W i s ω - wienerDriftShift s (u i) ω))) ∂P
      = ∫ ω in A, (wienerDriftDensityVec hW T u ω * exp (∑ i, c i * ((W i t ω -
          wienerDriftShift t (u i) ω) - (W i s ω - wienerDriftShift s (u i) ω))) *
            exp (-(∑ i, c i ^ 2 * ((t : ℝ) - s) / 2))) *
              exp (∑ i, c i ^ 2 * ((t : ℝ) - s) / 2) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only
        rw [mul_assoc _ (exp _), ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = (∫ ω in A, wienerDriftDensityVec hW T v ω ∂P) *
          exp (∑ i, c i ^ 2 * ((t : ℝ) - s) / 2) := by
        rw [integral_mul_const, integral_congr_ae (ae_restrict_of_ae hZ)]
    _ = _ := by rw [hmart, mul_comm]

end Exponential

/-! ### Girsanov's theorem in dimension `d` -/

section Girsanov

variable [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ}

private theorem integrable_exp_sum_mul_pi_gaussianReal (c : ι → ℝ) (v : ℝ≥0) :
    Integrable (fun y : ι → ℝ ↦ exp (∑ i, c i * y i))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v) := by
  simp_rw [exp_sum]
  exact Integrable.fintype_prod (f := fun i y ↦ exp (c i * y))
    fun i ↦ integrable_exp_mul_gaussianReal (c i)

private theorem integral_exp_sum_mul_pi_gaussianReal (c : ι → ℝ) (v : ℝ≥0) :
    ∫ y : ι → ℝ, exp (∑ i, c i * y i) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 v) =
      exp (∑ i, c i ^ 2 * v / 2) := by
  simp_rw [exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i y ↦ exp (c i * y))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (c i)
  simp only [mgf, id, zero_mul, zero_add] at h
  rw [h]
  ring_nf

/-- **Girsanov's theorem in dimension `d`, transition form.** For bounded strongly predictable
coordinates `uᵢ`, under `Q = exp(∑ᵢ ∫_0^T uᵢ dWᵢ - ½ ∫_0^T |u|²) · P`, for `s ≤ t ≤ T` an event
`A` known at `s` and the increment `ΔX` of `X = W - ∫_0^· u` over `(s, t]` factor, the latter with
the law `N(0, t - s)^⊗ι`. -/
theorem withDensity_wienerDriftDensityVec_inter_preimage (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK : ∀ i x ω, |u i x ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω))
        (A ∩ (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
          (W i s ω - wienerDriftShift s (u i) ω)) ⁻¹' B) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) A *
        Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s)) B := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)
  set Q := P.withDensity f
  have := isProbabilityMeasure_withDensity_wienerDriftDensityVec hW hu hK T
  set Y : Ω → ι → ℝ := fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
    (W i s ω - wienerDriftShift s (u i) ω)
  have hY : Measurable Y := measurable_pi_iff.2 fun i ↦
    ((((hW.adapted i t).mono (ℱ.le t) le_rfl)).sub
      (stronglyMeasurable_wienerDriftShift (hu i) t).measurable).sub
      ((((hW.adapted i s).mono (ℱ.le s) le_rfl)).sub
        (stronglyMeasurable_wienerDriftShift (hu i) s).measurable)
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hf : Measurable f := (measurable_wienerDriftDensityVec hW hu T).ennreal_ofReal
  have hZi := integrable_wienerDriftDensityVec hW hu hK T
  have hQA : (Q A).toReal = ∫ ω in A, wienerDriftDensityVec hW T u ω ∂P := by
    rw [withDensity_apply _ hAm, ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn
      (ae_of_all _ fun ω ↦ (wienerDriftDensityVec_pos hW T u ω).le), ENNReal.toReal_ofReal
      (setIntegral_nonneg hAm fun ω _ ↦ (wienerDriftDensityVec_pos hW T u ω).le)]
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)
  set ν : Measure (ι → ℝ) := Q A • γ
  set μA : Measure (ι → ℝ) := (Q.restrict A).map Y
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top Q A) (measure_lt_top γ _)⟩
  have hexpm : ∀ c : ι → ℝ, Measurable fun y : ι → ℝ ↦ exp (∑ i, c i * y i) := fun c ↦ by
    fun_prop
  have hmgfA : ∀ c : ι → ℝ, ∫ y, exp (∑ i, c i * y i) ∂μA =
      (Q A).toReal * exp (∑ i, c i ^ 2 * ((t : ℝ) - s) / 2) := by
    intro c
    rw [integral_map hY.aemeasurable (hexpm c).aestronglyMeasurable, restrict_withDensity hAm,
      integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [f, ENNReal.toReal_ofReal (wienerDriftDensityVec_pos hW T u _).le, smul_eq_mul, Y]
    rw [setIntegral_wienerDriftDensityVec_mul_exp hW hu hK hst htT hA c, hQA, mul_comm]
  have hmgfν : ∀ c : ι → ℝ, ∫ y, exp (∑ i, c i * y i) ∂ν =
      (Q A).toReal * exp (∑ i, c i ^ 2 * ((t : ℝ) - s) / 2) := by
    intro c
    rw [integral_smul_measure, integral_exp_sum_mul_pi_gaussianReal, NNReal.coe_sub hst,
      smul_eq_mul]
  have hν : ν = μA := by
    classical
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    congr 1
    set c : ι → ℝ := fun i ↦ L fun j ↦ if i = j then 1 else 0
    have hL : ∀ y, L y = ∑ i, c i * y i := fun y ↦ by
      rw [show L y = (L : (ι → ℝ) →ₗ[ℝ] ℝ) y from rfl, LinearMap.pi_apply_eq_sum_univ]
      simp [c, smul_eq_mul, mul_comm]
    have hLm : Measurable L := L.continuous.measurable
    have hsc : ∀ r : ℝ, (fun y : ι → ℝ ↦ exp (r * L y)) =
        fun y ↦ exp (∑ i, (r * c i) * y i) := fun r ↦ by
      funext y
      rw [hL, Finset.mul_sum]
      simp_rw [mul_assoc]
    refine TauCeti.Measure.ext_of_mgf ?_ (Eventually.of_forall fun r ↦ ?_)
    · have huniv : integrableExpSet id (ν.map L) = univ := Set.eq_univ_of_forall fun r ↦ by
        change Integrable (fun z ↦ exp (r * id z)) (ν.map L)
        rw [integrable_map_measure (by fun_prop) hLm.aemeasurable]
        have h := (integrable_exp_sum_mul_pi_gaussianReal (fun i ↦ r * c i) (t - s)).smul_measure
          (measure_ne_top Q A)
        simpa [Function.comp_def, hsc] using h
      simp [huniv]
    · simp only [mgf, id]
      rw [integral_map hLm.aemeasurable (by fun_prop), integral_map hLm.aemeasurable (by fun_prop),
        hsc, hmgfν, hmgfA]
  have h := congrArg (fun μ : Measure (ι → ℝ) ↦ μ B) hν
  simp only [ν, μA, smul_apply, smul_eq_mul, Measure.map_apply hY hB,
    Measure.restrict_apply (hY hB)] at h
  rw [inter_comm, h]

/-- **Girsanov's theorem in dimension `d`, the law.** Under
`Q = exp(∑ᵢ ∫_0^T uᵢ dWᵢ - ½ ∫_0^T |u|²) · P`, the increment of `W - ∫_0^· u` over `(s, t]`,
`s ≤ t ≤ T`, has the law `N(0, t - s)^⊗ι`: its coordinates are independent `N(0, t - s)`. -/
theorem hasLaw_sub_withDensity_wienerDriftDensityVec (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK : ∀ i x ω, |u i x ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    HasLaw (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
        (W i s ω - wienerDriftShift s (u i) ω))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s))
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) := by
  have := isProbabilityMeasure_withDensity_wienerDriftDensityVec hW hu hK T
  have hY : Measurable fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
      (W i s ω - wienerDriftShift s (u i) ω) := measurable_pi_iff.2 fun i ↦
    ((((hW.adapted i t).mono (ℱ.le t) le_rfl)).sub
      (stronglyMeasurable_wienerDriftShift (hu i) t).measurable).sub
      ((((hW.adapted i s).mono (ℱ.le s) le_rfl)).sub
        (stronglyMeasurable_wienerDriftShift (hu i) s).measurable)
  refine ⟨hY.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hY hB]
  simpa using withDensity_wienerDriftDensityVec_inter_preimage hW hu hK hst htT
    (A := univ) MeasurableSet.univ hB

/-- **Girsanov's theorem in dimension `d`, independence.** Under
`Q = exp(∑ᵢ ∫_0^T uᵢ dWᵢ - ½ ∫_0^T |u|²) · P`, the increment of `W - ∫_0^· u` over `(s, t]`,
`s ≤ t ≤ T`, is independent of `ℱ s`. -/
theorem indep_sub_withDensity_wienerDriftDensityVec (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i)) {K : ℝ} (hK : ∀ i x ω, |u i x ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    Indep (.comap (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
        (W i s ω - wienerDriftShift s (u i) ω)) inferInstance) (ℱ s)
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) := by
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨B, hBmeas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hlaw := hasLaw_sub_withDensity_wienerDriftDensityVec hW hu hK hst htT
  rw [inter_comm, withDensity_wienerDriftDensityVec_inter_preimage hW hu hK hst htT hA hBmeas,
    ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBmeas, mul_comm]

end Girsanov

/-! ### Novikov's condition in dimension `d` -/

section Novikov

variable [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Novikov's condition in dimension `d` on a horizon gives it on every shorter horizon. -/
theorem integrable_exp_sum_wienerDriftEnergy_of_le (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    {q r : ℝ≥0} (hqr : q ≤ r)
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure r))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy r (u i) ω) / 2)) P) :
    Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy q (u i) ω) / 2)) P := by
  refine hnov.mono' ((Finset.measurable_sum _ fun i _ ↦
    (stronglyMeasurable_wienerDriftEnergy (hu i) q).measurable).div_const
      2).exp.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 hsq] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  gcongr with i
  exact wienerDriftEnergy_le_of_le hqr (hω i)

/-- Novikov's condition in dimension `d` gives Novikov's condition for each coordinate. -/
theorem integrable_exp_wienerDriftEnergy_of_sum (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    {r : ℝ≥0} (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy r (u i) ω) / 2)) P)
    (i : ι) : Integrable (fun ω ↦ exp (wienerDriftEnergy r (u i) ω / 2)) P := by
  refine hnov.mono' ((stronglyMeasurable_wienerDriftEnergy (hu i) r).measurable.div_const
    2).exp.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  gcongr
  exact Finset.single_le_sum (fun j _ ↦ wienerDriftEnergy_nonneg r (u j) ω) (Finset.mem_univ i)

/-- **Novikov's condition in dimension `d`: the truncated densities.** If the paths of the
coordinates are square integrable on `(0, T]` and `E exp (½ ∫_0^T |u|²) < ∞`, then for `q ≤ T`
the density of `u` on the horizon `q` has expectation one, and the densities of the coordinatewise
truncations converge to it in `L¹`. -/
theorem lintegral_wienerDriftDensityVec_eq_one_and_tendsto
    (hW : IsFilteredPreBrownianVector' ℱ W P) (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P) {q : ℝ≥0}
    (hqT : q ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (wienerDriftDensityVec hW q u ω) ∂P = 1 ∧
      Tendsto (fun n : ℕ ↦ ∫⁻ ω, ‖wienerDriftDensityVec hW q
        (fun i x ω ↦ max (-(n : ℝ)) (min (u i x ω) n)) ω - wienerDriftDensityVec hW q u ω‖ₑ ∂P)
        atTop (𝓝 0) := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  have hsq' : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure q) := fun i ↦
    (hsq i).mono fun ω hω ↦ hω.mono_measure (timeMeasure_mono hqT)
  have hnov' := integrable_exp_sum_wienerDriftEnergy_of_le hu hqT hsq hnov
  have hnovi := integrable_exp_wienerDriftEnergy_of_sum hu hnov'
  set v : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n i x ω ↦ max (-(n : ℝ)) (min (u i x ω) n)
  have hv : ∀ n i, IsStronglyPredictable ℱ (v n i) := fun n i ↦
    isStronglyPredictable_max_neg_min (hu i) n
  have hvK : ∀ n i x ω, |v n i x ω| ≤ n := fun n i x ω ↦ abs_max_neg_min_le_natCast n _
  have hIm : ∀ i n, AEStronglyMeasurable
      (wienerDriftIntegral (hW.isFilteredPreBrownianReal i) q (v n i)) P := fun i n ↦
    (stronglyMeasurable_wienerDriftIntegral _ q _).aestronglyMeasurable
  have hEm : ∀ i n, AEStronglyMeasurable (wienerDriftEnergy q (v n i)) P := fun i n ↦
    (stronglyMeasurable_wienerDriftEnergy (hv n i) q).aestronglyMeasurable
  have hI := tendstoInMeasure_finset_sum Finset.univ (fun i _ ↦
    tendstoInMeasure_wienerDriftIntegral_max_neg_min (hW.isFilteredPreBrownianReal i) (hu i)
      (hsq' i) (hnovi i)) hIm
  have hE := tendstoInMeasure_finset_sum Finset.univ (fun i _ ↦
    tendstoInMeasure_wienerDriftEnergy_max_neg_min (P := P) (hu i) (hsq' i)) hEm
  have hVle : ∀ n, (fun ω ↦ ∑ i, wienerDriftEnergy q (v n i) ω) ≤ᵐ[P]
      fun ω ↦ ∑ i, wienerDriftEnergy q (u i) ω := fun n ↦ by
    filter_upwards [ae_all_iff.2 hsq'] with ω hω
    exact Finset.sum_le_sum fun i _ ↦ wienerDriftEnergy_max_neg_min_le (hω i) n
  have hv0 : 0 ≤ᵐ[P] fun ω ↦ ∑ i, wienerDriftEnergy q (u i) ω :=
    ae_of_all _ fun ω ↦ Finset.sum_nonneg fun i _ ↦ wienerDriftEnergy_nonneg q (u i) ω
  have hone : ∀ n, ∀ a : ℝ, 0 < a → a ≤ 1 → ∫⁻ ω, ENNReal.ofReal (exp (a *
      (∑ i, wienerDriftIntegral (hW.isFilteredPreBrownianReal i) q (v n i) ω) -
        a ^ 2 * (∑ i, wienerDriftEnergy q (v n i) ω) / 2)) ∂P = 1 := by
    intro n a ha _
    have hav : ∀ i, IsStronglyPredictable ℱ fun x ω ↦ a * v n i x ω := fun i ↦
      (hv n i).const_mul a
    have haK : ∀ i x ω, |a * v n i x ω| ≤ |a| * n := fun i x ω ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvK n i x ω) (abs_nonneg a)
    have h1 := integral_wienerDriftDensityVec hW hav haK q
    rw [← ENNReal.ofReal_one, ← h1, ofReal_integral_eq_lintegral_ofReal
      (integrable_wienerDriftDensityVec hW hav haK q)
      (ae_of_all _ fun ω ↦ (wienerDriftDensityVec_pos hW q _ ω).le)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i ↦ wienerDriftIntegral_const_mul_ae_eq
      (hW.isFilteredPreBrownianReal i) (memLp_uncurry_of_bound (hv n i) (hvK n i) q) a]
      with ω hω
    rw [wienerDriftDensityVec_eq_exp]
    simp_rw [hω, wienerDriftEnergy_const_mul, ← Finset.mul_sum]
  have hnovl : ∫⁻ ω, ENNReal.ofReal (exp ((∑ i, wienerDriftEnergy q (u i) ω) / 2)) ∂P ≠ ∞ :=
    hnov'.lintegral_lt_top.ne
  have hMm : ∀ n, AEStronglyMeasurable (fun ω ↦
      ∑ i, wienerDriftIntegral (hW.isFilteredPreBrownianReal i) q (v n i) ω) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hIm i n
  have hVm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ i, wienerDriftEnergy q (v n i) ω) P :=
    fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hEm i n
  simp_rw [wienerDriftDensityVec_eq_exp]
  exact ⟨lintegral_ofReal_exp_sub_half_eq_one hMm hVm hI hE hVle hv0 hnovl hone,
    tendsto_lintegral_enorm_exp_sub_half hMm hVm hI hE hVle hv0 hnovl hone⟩

/-- **Novikov's condition in dimension `d`: normalization.** -/
theorem integral_wienerDriftDensityVec_of_novikov (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P) :
    ∫ ω, wienerDriftDensityVec hW T u ω ∂P = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω ↦ (wienerDriftDensityVec_pos hW T u ω).le)
    (measurable_wienerDriftDensityVec hW hu T).aestronglyMeasurable,
    (lintegral_wienerDriftDensityVec_eq_one_and_tendsto hW hu hsq hnov le_rfl).1,
    ENNReal.toReal_one]

theorem integrable_wienerDriftDensityVec_of_novikov (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P) :
    Integrable (wienerDriftDensityVec hW T u) P :=
  Integrable.of_integral_ne_zero (by
    rw [integral_wienerDriftDensityVec_of_novikov hW hu hsq hnov]
    simp)

/-- Under Novikov's condition, the Girsanov measure of a vector drift is a probability measure. -/
theorem isProbabilityMeasure_withDensity_wienerDriftDensityVec_of_novikov
    (hW : IsFilteredPreBrownianVector' ℱ W P) (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    (lintegral_wienerDriftDensityVec_eq_one_and_tendsto hW hu hsq hnov le_rfl).1]⟩

/-- **Novikov's condition in dimension `d`: the density is a martingale.** -/
theorem setIntegral_wienerDriftDensityVec_eq_of_novikov (hW : IsFilteredPreBrownianVector' ℱ W P)
    (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P)
    {s r : ℝ≥0} (hsr : s ≤ r) (hrT : r ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, wienerDriftDensityVec hW r u ω ∂P = ∫ ω in A, wienerDriftDensityVec hW s u ω ∂P := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  set v : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n i x ω ↦ max (-(n : ℝ)) (min (u i x ω) n)
  have hv : ∀ n i, IsStronglyPredictable ℱ (v n i) := fun n i ↦
    isStronglyPredictable_max_neg_min (hu i) n
  have hvK : ∀ n i x ω, |v n i x ω| ≤ n := fun n i x ω ↦ abs_max_neg_min_le_natCast n _
  have hlim : ∀ q ≤ T, Tendsto (fun n ↦ ∫ ω in A, wienerDriftDensityVec hW q (v n) ω ∂P) atTop
      (𝓝 (∫ ω in A, wienerDriftDensityVec hW q u ω ∂P)) := by
    intro q hqT
    obtain ⟨h1, hL⟩ := lintegral_wienerDriftDensityVec_eq_one_and_tendsto hW hu hsq hnov hqT
    have hzi : Integrable (wienerDriftDensityVec hW q u) P := by
      refine ⟨(measurable_wienerDriftDensityVec hW hu q).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun ω ↦ (wienerDriftDensityVec_pos hW q u ω).le), h1]
      exact ENNReal.one_lt_top
    exact tendsto_integral_of_L1 _ hzi.aestronglyMeasurable.restrict
      (Eventually.of_forall fun n ↦ (integrable_wienerDriftDensityVec hW (hv n) (hvK n)
        q).restrict)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ ↦ bot_le)
        fun n ↦ setLIntegral_le_lintegral _ _)
  exact tendsto_nhds_unique ((hlim r hrT).congr fun n ↦
    setIntegral_wienerDriftDensityVec_eq hW (hv n) (hvK n) hsr hA) (hlim s (hsr.trans hrT))

/-- **Girsanov's theorem in dimension `d` under Novikov's condition, transition form.** -/
theorem withDensity_wienerDriftDensityVec_inter_preimage_of_novikov
    (hW : IsFilteredPreBrownianVector' ℱ W P) (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω))
        (A ∩ (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
          (W i s ω - wienerDriftShift s (u i) ω)) ⁻¹' B) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) A *
        Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s)) B := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  set v : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n i x ω ↦ max (-(n : ℝ)) (min (u i x ω) n)
  have hv : ∀ n i, IsStronglyPredictable ℱ (v n i) := fun n i ↦
    isStronglyPredictable_max_neg_min (hu i) n
  have hvK : ∀ n i x ω, |v n i x ω| ≤ n := fun n i x ω ↦ abs_max_neg_min_le_natCast n _
  obtain ⟨h1, hL⟩ := lintegral_wienerDriftDensityVec_eq_one_and_tendsto hW hu hsq hnov le_rfl
  have hY : ∀ w : ι → ℝ≥0 → Ω → ℝ, (∀ i, IsStronglyPredictable ℱ (w i)) →
      Measurable fun ω i ↦ (W i t ω - wienerDriftShift t (w i) ω) -
        (W i s ω - wienerDriftShift s (w i) ω) := fun w hw ↦ measurable_pi_iff.2 fun i ↦
    ((((hW.adapted i t).mono (ℱ.le t) le_rfl)).sub
      (stronglyMeasurable_wienerDriftShift (hw i) t).measurable).sub
      ((((hW.adapted i s).mono (ℱ.le s) le_rfl)).sub
        (stronglyMeasurable_wienerDriftShift (hw i) s).measurable)
  refine withDensity_inter_preimage_of_tendsto
    (fun n ↦ measurable_wienerDriftDensityVec hW (hv n) T)
    (measurable_wienerDriftDensityVec hW hu T) (fun n ω ↦ (wienerDriftDensityVec_pos hW T _ ω).le)
    (fun ω ↦ (wienerDriftDensityVec_pos hW T u ω).le)
    (fun n ↦ integrable_wienerDriftDensityVec hW (hv n) (hvK n) T)
    (integrable_wienerDriftDensityVec_of_novikov hW hu hsq hnov) hL (fun n ↦ hY _ (hv n))
    (hY u hu) ?_ (ℱ.le s A hA) (fun n B hB ↦
      withDensity_wienerDriftDensityVec_inter_preimage hW (hv n) (hvK n) hst htT hA hB) hB
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hY _ (hv n)).aestronglyMeasurable) ?_
  filter_upwards [ae_all_iff.2 hsq] with ω hω
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  exact (tendsto_const_nhds.sub (tendsto_wienerDriftShift_max_neg_min (hu i) htT (hω i))).sub
    (tendsto_const_nhds.sub (tendsto_wienerDriftShift_max_neg_min (hu i) (hst.trans htT) (hω i)))

/-- **Girsanov's theorem in dimension `d` under Novikov's condition, the law.** -/
theorem hasLaw_sub_withDensity_wienerDriftDensityVec_of_novikov
    (hW : IsFilteredPreBrownianVector' ℱ W P) (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    HasLaw (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
        (W i s ω - wienerDriftShift s (u i) ω))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s))
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) := by
  have := isProbabilityMeasure_withDensity_wienerDriftDensityVec_of_novikov hW hu hsq hnov
  have hY : Measurable fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
      (W i s ω - wienerDriftShift s (u i) ω) := measurable_pi_iff.2 fun i ↦
    ((((hW.adapted i t).mono (ℱ.le t) le_rfl)).sub
      (stronglyMeasurable_wienerDriftShift (hu i) t).measurable).sub
      ((((hW.adapted i s).mono (ℱ.le s) le_rfl)).sub
        (stronglyMeasurable_wienerDriftShift (hu i) s).measurable)
  refine ⟨hY.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hY hB]
  simpa using withDensity_wienerDriftDensityVec_inter_preimage_of_novikov hW hu hsq hnov hst htT
    (A := univ) MeasurableSet.univ hB

/-- **Girsanov's theorem in dimension `d` under Novikov's condition, independence.** -/
theorem indep_sub_withDensity_wienerDriftDensityVec_of_novikov
    (hW : IsFilteredPreBrownianVector' ℱ W P) (hu : ∀ i, IsStronglyPredictable ℱ (u i))
    (hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    Indep (.comap (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
        (W i s ω - wienerDriftShift s (u i) ω)) inferInstance) (ℱ s)
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) := by
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨B, hBmeas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hlaw := hasLaw_sub_withDensity_wienerDriftDensityVec_of_novikov hW hu hsq hnov hst htT
  rw [inter_comm, withDensity_wienerDriftDensityVec_inter_preimage_of_novikov hW hu hsq hnov hst
    htT hA hBmeas, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBmeas,
    mul_comm]

end Novikov

end ProbabilityTheory
