/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonChangeOfIntensity
public import TauCeti.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-!
# Equivalence and singularity of infinite products of Poisson laws

Laws of sequences of independent Poisson counts, `⊗_i Po(m_i)` on `ℕ → ℕ`, are either equivalent
or mutually singular (Kakutani's dichotomy). This file proves the two cases that arise when the
intensities are changed by factors `φ_i`:

## Main results

* `ProbabilityTheory.mutuallySingular_infinitePi_poissonMeasure`: for `m > 0` and a constant factor
  `φ ≠ 1`, the laws `⊗ Po(m)` and `⊗ Po(φ m)` are mutually singular. The strong law of large
  numbers (`ae_tendsto_avg_infinitePi`) separates them through the empirical mean.
* `ProbabilityTheory.infinitePi_poissonMeasure_eq_withDensity` and
  `infinitePi_poissonMeasure_equivalent`: if `φ_i = 1` outside a finite set `I`, then
  `⊗ Po(φ_i m_i)` has density `∏_{i ∈ I} dPo(φ_i m_i)/dPo(m_i)(ω_i)` with respect to
  `⊗ Po(m_i)`, and for positive factors the two laws are equivalent.
* `ProbabilityTheory.infinitePi_poissonMeasure_equivalent_iff`: if the intensities and the factors
  are eventually constant, equal to `m₀` and `g`, the laws are equivalent iff `g = 1`.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948) 214–224,
  doi:10.2307/1969123.
-/

@[expose] public section

open MeasureTheory Real Finset Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- **Strong law of large numbers for i.i.d. counts**: under the product law `P^ℕ` on `ℕ → ℕ`,
`(1/n) ∑_{k<n} ω k → E_P[k]` almost surely (Mathlib's `strong_law_ae_real` applied to the
coordinates, which are independent and identically distributed under `Measure.infinitePi`). -/
theorem ae_tendsto_avg_infinitePi (P : Measure ℕ) [IsProbabilityMeasure P]
    (hP : Integrable (fun n : ℕ => (n : ℝ)) P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (∑ k ∈ range n, (ω k : ℝ)) / n) atTop (𝓝 (∫ k, (k : ℝ) ∂P)) := by
  set μ := Measure.infinitePi fun _ : ℕ => P
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) => (ω i : ℝ)) μ :=
    iIndepFun_infinitePi (X := fun _ (n : ℕ) => (n : ℝ)) fun _ => measurable_from_nat
  have hmap (i : ℕ) : μ.map (fun ω => ω i) = P := Measure.infinitePi_map_eval _ i
  have hm (i : ℕ) : Measurable fun ω : ℕ → ℕ => (ω i : ℝ) :=
    measurable_from_nat.comp (measurable_pi_apply i)
  have hint : Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ)) μ := by
    rw [← hmap 0] at hP
    exact hP.comp_measurable (measurable_pi_apply 0)
  have hid (i : ℕ) : IdentDistrib (fun ω : ℕ → ℕ => (ω i : ℝ)) (fun ω => (ω 0 : ℝ)) μ μ :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, by
      have h (j : ℕ) : μ.map (fun ω => (ω j : ℝ)) = P.map (fun n : ℕ => (n : ℝ)) := by
        rw [← hmap j, Measure.map_map measurable_from_nat (measurable_pi_apply j)]
        rfl
      rw [h, h]⟩
  have h := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → ℕ) => (ω i : ℝ)) hint
    (fun i j hij => hind.indepFun hij) hid
  have hmean : ∫ ω, (ω 0 : ℝ) ∂μ = ∫ k, (k : ℝ) ∂P := by
    conv_rhs => rw [← hmap 0]
    exact (integral_map (measurable_pi_apply (X := fun _ : ℕ => ℕ) 0).aemeasurable
      measurable_from_nat.aestronglyMeasurable).symm
  simpa [hmean] using h

/-- Under i.i.d. `Po(r)` counts, the empirical intensity `(1/n) ∑_{k<n} ω k` tends to `r`
almost surely. -/
theorem ae_tendsto_avg_infinitePi_poissonMeasure (r : ℝ≥0) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => poissonMeasure r),
      Tendsto (fun n : ℕ => (∑ k ∈ range n, (ω k : ℝ)) / n) atTop (𝓝 r) := by
  have h := ae_tendsto_avg_infinitePi (poissonMeasure r)
    (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one |>.congr
      (by simp))
  rwa [TauCeti.Probability.integral_natCast_poissonMeasure] at h

/-- **Infinite products of Poisson laws with different intensities are mutually singular.**
For `m > 0` and `φ ≠ 1` (including `φ = 0`), `⊗ Po(m)` and `⊗ Po(φ m)` are mutually singular: by
the strong law of large numbers the empirical mean `(1/n) ∑_{k<n} ω k` tends to `m` almost
surely under the first law and to `φ m` under the second, and the set where it tends to `m`
separates them. -/
theorem mutuallySingular_infinitePi_poissonMeasure {m φ : ℝ≥0} (hm : 0 < m) (hφ : φ ≠ 1) :
    Measure.infinitePi (fun _ : ℕ => poissonMeasure m) ⟂ₘ
      Measure.infinitePi (fun _ : ℕ => poissonMeasure (φ * m)) := by
  rw [Measure.mutuallySingular_iff_disjoint_ae, Filter.disjoint_iff]
  refine ⟨_, ae_tendsto_avg_infinitePi_poissonMeasure m, _,
    ae_tendsto_avg_infinitePi_poissonMeasure (φ * m), Set.disjoint_left.2 fun ω hω hω' => ?_⟩
  have h : ((φ * m : ℝ≥0) : ℝ) = m := (tendsto_nhds_unique hω hω').symm
  push_cast at h
  have hm' : (m : ℝ) ≠ 0 := by positivity
  exact hφ (by exact_mod_cast (mul_eq_right₀ hm').1 h)

/-- **Change of finitely many intensities.** If `m i ≠ 0` for every `i` and `φ i = 1` outside a
finite set `I`, then `⊗ Po(φ_i m_i)` has density `∏_{i ∈ I} dPo(φ_i m_i)/dPo(m_i)(ω_i)` with
respect to `⊗ Po(m_i)`. Compare `mutuallySingular_infinitePi_poissonMeasure` for a constant
factor `φ ≠ 1`. -/
theorem infinitePi_poissonMeasure_eq_withDensity {m φ : ℕ → ℝ≥0} (hm : ∀ i, m i ≠ 0)
    {I : Finset ℕ} (hφ : ∀ i ∉ I, φ i = 1) :
    Measure.infinitePi (fun i ↦ Po(φ i * m i)) =
      (Measure.infinitePi (fun i ↦ Po(m i))).withDensity
        (fun ω ↦ ENNReal.ofReal (∏ i ∈ I, poissonLR (m i) (φ i * m i) (ω i))) := by
  classical
  symm
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  set J := s ∪ I
  set D : (J → ℕ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (∏ i : J, poissonLR (m i) (φ i * m i) (y i))
  have hD (ω : ℕ → ℕ) : ENNReal.ofReal (∏ i ∈ I, poissonLR (m i) (φ i * m i) (ω i)) =
      D (J.restrict ω) := by
    simp only [D, Finset.restrict]
    congr 1
    rw [Finset.prod_coe_sort J (fun i ↦ poissonLR (m i) (φ i * m i) (ω i))]
    refine Finset.prod_subset Finset.subset_union_right fun i _ hi ↦ ?_
    simp [hφ i hi, poissonLR, div_self (show (m i : ℝ) ≠ 0 by exact_mod_cast hm i)]
  set t' : J → Set ℕ := fun i ↦ if (i : ℕ) ∈ s then t i else Set.univ
  have hB : Set.pi (↑s) t = J.restrict ⁻¹' Set.univ.pi t' := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_preimage, Set.mem_univ, true_implies,
      Finset.restrict, t']
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi
      have := h ⟨i, Finset.mem_union_left _ hi⟩
      simpa [hi] using this
  have hBm : MeasurableSet (Set.univ.pi t') := .of_discrete
  rw [withDensity_apply _ (hB ▸ (measurable_restrict _) hBm), hB]
  simp_rw [hD]
  rw [← lintegral_indicator ((measurable_restrict _) hBm)]
  change ∫⁻ ω, (Set.univ.pi t').indicator D (@Finset.restrict ℕ (fun _ ↦ ℕ) J ω) ∂_ = _
  rw [lintegral_restrict_infinitePi (μ := fun i ↦ Po(m i)) (s := J)
      (f := (Set.univ.pi t').indicator D) .of_discrete, lintegral_indicator hBm,
    ← withDensity_apply _ hBm,
    ← pi_poissonMeasure_eq_withDensity (fun i : J ↦ hm i) (fun i : J ↦ φ i * m i),
    Measure.pi_pi]
  rw [Finset.prod_coe_sort J (fun i ↦ Po(φ i * m i) (if i ∈ s then t i else Set.univ))]
  refine (Finset.prod_subset Finset.subset_union_left fun i _ hi ↦ ?_).symm.trans ?_
  · simp [hi]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

/-- If the factors are positive and equal `1` outside a finite set, `⊗ Po(φ_i m_i)` and
`⊗ Po(m_i)` are equivalent (each is absolutely continuous with respect to the other). -/
theorem infinitePi_poissonMeasure_equivalent {m φ : ℕ → ℝ≥0} (hm : ∀ i, m i ≠ 0)
    (hφ0 : ∀ i, 0 < φ i) {I : Finset ℕ} (hφ : ∀ i ∉ I, φ i = 1) :
    Measure.infinitePi (fun i ↦ Po(φ i * m i)) ≪ Measure.infinitePi (fun i ↦ Po(m i)) ∧
      Measure.infinitePi (fun i ↦ Po(m i)) ≪ Measure.infinitePi (fun i ↦ Po(φ i * m i)) := by
  refine ⟨?_, ?_⟩
  · rw [infinitePi_poissonMeasure_eq_withDensity hm hφ]
    exact withDensity_absolutelyContinuous _ _
  · have hm' : ∀ i, φ i * m i ≠ 0 := fun i ↦ mul_ne_zero (hφ0 i).ne' (hm i)
    have hφ' : ∀ i ∉ I, (φ i)⁻¹ = 1 := fun i hi ↦ by rw [hφ i hi, inv_one]
    have h1 : ∀ i, (φ i)⁻¹ * (φ i * m i) = m i := fun i ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (hφ0 i).ne', one_mul]
    have := infinitePi_poissonMeasure_eq_withDensity hm' hφ'
    simp_rw [h1] at this
    rw [this]
    exact withDensity_absolutelyContinuous _ _

/-- Shifting the coordinates of a product measure by `K` gives the product of the shifted
factors. -/
theorem infinitePi_map_add_right {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (K : ℕ) :
    (Measure.infinitePi μ).map (fun ω i ↦ ω (i + K)) =
      Measure.infinitePi (fun i ↦ μ (i + K)) := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun _ _ ↦ ht _)]
  have : (fun (ω : ℕ → X) i ↦ ω (i + K)) ⁻¹' ((s : Set ℕ).pi t) =
      ((s.map (addRightEmbedding K) : Finset ℕ) : Set ℕ).pi (fun j ↦ t (j - K)) := by
    ext ω
    simp
  rw [this, Measure.infinitePi_pi _ (fun i _ ↦ ht _), prod_map]
  simp

/-- **Equivalence criterion for eventually constant intensities.** If `m i = m₀` and `φ i = g`
for every `i ≥ K`, with `m i ≠ 0` and `φ i > 0` for every `i`, then `⊗ Po(φ_i m_i)` and
`⊗ Po(m_i)` are equivalent iff `g = 1`. -/
theorem infinitePi_poissonMeasure_equivalent_iff {m φ : ℕ → ℝ≥0} (hm : ∀ i, m i ≠ 0)
    (hφ0 : ∀ i, 0 < φ i) {K : ℕ} {m₀ g : ℝ≥0} (hmK : ∀ i, K ≤ i → m i = m₀)
    (hφK : ∀ i, K ≤ i → φ i = g) :
    (Measure.infinitePi (fun i ↦ Po(φ i * m i)) ≪ Measure.infinitePi (fun i ↦ Po(m i)) ∧
      Measure.infinitePi (fun i ↦ Po(m i)) ≪ Measure.infinitePi (fun i ↦ Po(φ i * m i))) ↔
      g = 1 := by
  constructor
  · rintro ⟨h, -⟩
    by_contra hg
    have hm₀ : 0 < m₀ := pos_iff_ne_zero.2 (hmK K le_rfl ▸ hm K)
    have hmap := h.map (μ := Measure.infinitePi (fun i ↦ Po(φ i * m i)))
      (f := fun ω i ↦ ω (i + K)) (by fun_prop)
    rw [infinitePi_map_add_right, infinitePi_map_add_right] at hmap
    have e1 : (fun i ↦ Po(φ (i + K) * m (i + K))) = fun _ ↦ Po(g * m₀) := by
      ext1 i; rw [hφK _ (by omega), hmK _ (by omega)]
    have e2 : (fun i ↦ Po(m (i + K))) = fun _ ↦ Po(m₀) := by
      ext1 i; rw [hmK _ (by omega)]
    rw [e1, e2] at hmap
    have h0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hmap
      (mutuallySingular_infinitePi_poissonMeasure hm₀ hg).symm
    exact IsProbabilityMeasure.ne_zero _ h0
  · rintro rfl
    exact infinitePi_poissonMeasure_equivalent hm hφ0 (I := range K) fun i hi ↦
      hφK i (by simpa using hi)

end ProbabilityTheory
