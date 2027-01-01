/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Necessity

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Atomic Fourier transforms and the obstruction from a negative correlation

We realize summable nonnegative arrays of mass one as probabilities on the real
line. For signed arrays Fourier uniqueness forces every fiber sum to be nonnegative
if the transform is characteristic. This also applies to the difference frequencies
in a squared modulus.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace Dugue

section Atomic

variable {ι : Type*} (x : ι → ℝ) (a : ι → ℝ)

/-- The Fourier series of an absolutely summable array at real locations. -/
def atomicFourier (u : ℝ) : ℂ :=
  ∑' i, (a i : ℂ) * Complex.exp ((u : ℂ) * x i * Complex.I)

theorem summable_atomicFourier_terms (ha : Summable a) (u : ℝ) :
    Summable (fun i ↦ (a i : ℂ) * Complex.exp ((u : ℂ) * x i * Complex.I)) := by
  refine Summable.of_norm_bounded ha.norm fun i ↦ ?_
  rw [norm_mul, Complex.norm_real, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Internal component of the Dugué power-domain formalization. -/
def atoms : Measure ℝ := Measure.sum fun i ↦ ENNReal.ofReal (a i) • Measure.dirac (x i)

private theorem atoms_mass (ha : Summable a) (hp : ∀ i, 0 ≤ a i) :
    atoms x a univ = ENNReal.ofReal (∑' i, a i) := by
  rw [atoms, Measure.sum_apply _ MeasurableSet.univ, ENNReal.ofReal_tsum_of_nonneg hp ha]
  simp

private theorem atoms_finite (ha : Summable a) (hp : ∀ i, 0 ≤ a i) :
    IsFiniteMeasure (atoms x a) := ⟨by rw [atoms_mass x a ha hp]; exact ENNReal.ofReal_lt_top⟩

private theorem atoms_singleton (ha : Summable a) (hp : ∀ i, 0 ≤ a i) (y : ℝ) :
    (atoms x a).real {y} = ∑' i, {j | x j = y}.indicator a i := by
  let S := {j | x j = y}
  have h : ∀ i, 0 ≤ S.indicator a i := fun i ↦ indicator_nonneg (fun i _ ↦ hp i) _
  have he : atoms x a {y} = ENNReal.ofReal (∑' i, S.indicator a i) := by
    rw [atoms, Measure.sum_apply _ (measurableSet_singleton _),
      ENNReal.ofReal_tsum_of_nonneg h (ha.indicator S)]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : x i = y <;> simp [S, hi]
  rw [Measure.real, he, ENNReal.toReal_ofReal (tsum_nonneg h)]

private theorem charFun_atoms (ha : Summable a) (hp : ∀ i, 0 ≤ a i) :
    charFun (atoms x a) = atomicFourier x a := by
  have := atoms_finite x a ha hp
  funext u
  have hi := (BoundedContinuousFunction.innerProbChar u).integrable (atoms x a)
  rw [charFun_eq_integral_innerProbChar]
  unfold atoms at hi ⊢
  rw [integral_sum_measure hi, atomicFourier]
  refine tsum_congr fun i ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp _), Complex.real_smul]
  simp [BoundedContinuousFunction.innerProbChar_apply]

theorem atomicFourier_characteristic (ha : Summable a) (hp : ∀ i, 0 ≤ a i)
    (hm : (∑' i, a i) = 1) : IsCharacteristic (atomicFourier x a) := by
  have h : IsProbabilityMeasure (atoms x a) :=
    ⟨by rw [atoms_mass x a ha hp, hm, ENNReal.ofReal_one]⟩
  exact ⟨⟨atoms x a, h⟩, charFun_atoms x a ha hp⟩

/-- For signed weights, the mass at a location is the sum over its whole fiber.
Adding the absolute weights to both sides allows uniqueness for positive finite measures. -/
theorem atomicFourier_fiber_nonneg (ha : Summable a) (hc : IsCharacteristic (atomicFourier x a))
    (y : ℝ) : 0 ≤ ∑' i, {j | x j = y}.indicator a i := by
  obtain ⟨μ, hμ⟩ := hc
  let b i := |a i|
  let c i := a i + b i
  have hb : Summable b := ha.abs
  have hbp : ∀ i, 0 ≤ b i := fun _ ↦ abs_nonneg _
  have hc : Summable c := ha.add hb
  have hcp : ∀ i, 0 ≤ c i := fun _ ↦ add_abs_nonneg _
  have := atoms_finite x b hb hbp
  have := atoms_finite x c hc hcp
  have he : (μ : Measure ℝ) + atoms x b = atoms x c := by
    apply Measure.ext_of_charFun
    funext u
    have h (ρ τ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure τ] :
        charFun (ρ + τ) u = charFun ρ u + charFun τ u := by
      simp_rw [charFun_eq_integral_innerProbChar]
      exact integral_add_measure (BoundedContinuousFunction.integrable _ _)
        (BoundedContinuousFunction.integrable _ _)
    rw [h, hμ, charFun_atoms x b hb hbp, charFun_atoms x c hc hcp]
    unfold atomicFourier
    rw [← (summable_atomicFourier_terms x a ha u).tsum_add
      (summable_atomicFourier_terms x b hb u)]
    exact tsum_congr fun i ↦ by simp [c, add_mul]
  have he' := congrArg (fun ρ : Measure ℝ ↦ ρ.real {y}) he
  rw [measureReal_add_apply, atoms_singleton x b hb hbp y, atoms_singleton x c hc hcp y] at he'
  let S := {j | x j = y}
  have hm : (μ : Measure ℝ).real {y} = ∑' i, S.indicator a i := by
    apply add_right_cancel (b := ∑' i, S.indicator b i)
    rw [he', ← (ha.indicator S).tsum_add (hb.indicator S)]
    simp [S, c, Set.indicator_add]
  rw [← hm]
  exact measureReal_nonneg

/-- Squaring a modulus takes the Fourier transform of the array of pairwise differences. -/
theorem atomicFourier_sq (ha : Summable a) (u : ℝ) :
    ((‖atomicFourier x a u‖ ^ 2 : ℝ) : ℂ) =
      atomicFourier (fun p : ι × ι ↦ x p.1 - x p.2) (fun p ↦ a p.1 * a p.2) u := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold atomicFourier
  rw [Complex.conj_tsum, tsum_mul_tsum_of_summable_norm
    (summable_atomicFourier_terms x a ha u).norm
    (by simpa using (summable_atomicFourier_terms x a ha u).norm)]
  refine tsum_congr fun p ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    Complex.ofReal_sub, Complex.ofReal_mul, mul_sub, sub_mul, mul_neg]
  rw [sub_eq_add_neg, Complex.exp_add]
  ring

end Atomic

section Lattice

variable {σ : Type*}

/-- Additive projection of lattice exponents to real locations. -/
def frequency (ω : σ → ℝ) (n : σ →₀ ℕ) : ℝ := n.sum fun i k ↦ (k : ℝ) * ω i

@[simp] theorem frequency_zero (ω : σ → ℝ) : frequency ω 0 = 0 := by simp [frequency]

theorem frequency_add (ω : σ → ℝ) (n m : σ →₀ ℕ) :
    frequency ω (n + m) = frequency ω n + frequency ω m :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

theorem frequency_injective [Finite σ] {ω : σ → ℝ} (hω : LinearIndependent ℚ ω) :
    Function.Injective (frequency ω) := by
  let := Fintype.ofFinite σ
  intro n m h
  have hsum (k : σ →₀ ℕ) : (∑ i, (k i : ℚ) • ω i) = frequency ω k := by
    rw [frequency, Finsupp.sum_fintype _ _ (by simp)]
    simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have he := Fintype.linearIndependent_iffₛ.mp hω (fun i ↦ (n i : ℚ)) (fun i ↦ (m i : ℚ))
    ((hsum n).trans (h.trans (hsum m).symm))
  ext i
  exact Nat.cast_injective (R := ℚ) (he i)

/-- There are arbitrarily many rationally independent real frequencies. -/
theorem exists_independent_frequencies (σ : Type*) [Finite σ] :
    ∃ ω : σ → ℝ, LinearIndependent ℚ ω := by
  let B := Module.Free.chooseBasis ℚ ℝ
  have : Infinite (Module.Free.ChooseBasisIndex ℚ ℝ) := by
    apply not_finite_iff_infinite.mp
    intro hfin
    have : Countable ℝ := Function.Injective.countable B.equivFun.injective
    exact ENNReal.top_ne_zero (Real.volume_univ.symm.trans (Set.countable_univ.measure_zero volume))
  let := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  let j := Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℚ ℝ)
  exact ⟨_, B.linearIndependent.comp (fun i ↦ j (e i).val)
    (j.injective.comp (Fin.val_injective.comp e.injective))⟩

theorem exists_injective_frequency (σ : Type*) [Finite σ] :
    ∃ ω : σ → ℝ, Function.Injective (frequency ω) := by
  obtain ⟨ω, hω⟩ := exists_independent_frequencies σ
  exact ⟨ω, frequency_injective hω⟩

variable (ω : σ → ℝ) (a : (σ →₀ ℕ) → ℝ)

/-- Internal component of the Dugué power-domain formalization. -/
def latticeFourier : ℝ → ℂ := atomicFourier (frequency ω) a

theorem latticeFourier_characteristic (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    (hm : (∑' n, a n) = 1) : IsCharacteristic (latticeFourier ω a) :=
  atomicFourier_characteristic _ a ha hp hm

theorem latticeFourier_nonneg (hω : Function.Injective (frequency ω)) (ha : Summable a)
    (hc : IsCharacteristic (latticeFourier ω a)) (b : σ →₀ ℕ) : 0 ≤ a b := by
  have h := atomicFourier_fiber_nonneg (frequency ω) a ha hc (frequency ω b)
  rw [tsum_eq_single b] at h
  · simpa using h
  · intro n hn
    exact indicator_of_notMem
      (show n ∉ {j | frequency ω j = frequency ω b} from fun he ↦ hn (hω he)) _

theorem latticeFourier_sq_characteristic (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    (hm : (∑' n, a n) = 1) :
    IsCharacteristic (fun u ↦ ((‖latticeFourier ω a u‖ ^ 2 : ℝ) : ℂ)) := by
  simp_rw [latticeFourier, atomicFourier_sq _ _ ha]
  have hab := summable_mul_of_summable_norm ha.norm ha.norm
  exact atomicFourier_characteristic _ _ hab (fun p ↦ mul_nonneg (hp _) (hp _))
    (by rw [← ha.tsum_mul_tsum ha hab, hm, one_mul])

/-- The difference fiber at the location of `b` consists of all pairs `(b+n,n)`. -/
theorem latticeFourier_sq_not_characteristic (hω : Function.Injective (frequency ω))
    (ha : Summable a) (hneg : ∃ b, (∑' n, a (b + n) * a n) < 0) :
    ¬ IsCharacteristic (fun u ↦ ((‖latticeFourier ω a u‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨b, hb⟩ := hneg
  intro hc
  simp_rw [latticeFourier, atomicFourier_sq _ _ ha] at hc
  let x := fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ frequency ω p.1 - frequency ω p.2
  let c := fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ a p.1 * a p.2
  have h := atomicFourier_fiber_nonneg x c (summable_mul_of_summable_norm ha.norm ha.norm)
    hc (frequency ω b)
  let j := fun n ↦ (b + n, n)
  have hj : Function.Injective j := fun _ _ he ↦ congrArg Prod.snd he
  let v := {p | x p = frequency ω b}.indicator c
  have hs : Function.support v ⊆ Set.range j := by
    rintro ⟨k, n⟩ hk
    have hkn : frequency ω k - frequency ω n = frequency ω b := by
      by_contra hne
      exact hk (indicator_of_notMem (show (k,n) ∉ {p | x p = frequency ω b} from hne) _)
    have he : k = b + n := hω (by rw [frequency_add, ← hkn, sub_add_cancel])
    exact ⟨n, by simp [j, he]⟩
  have hv (n) : v (j n) = a (b + n) * a n := by simp [v, j, x, c, frequency_add]
  have hv' : (∑' n, a (b + n) * a n) = ∑' p, v p := (tsum_congr fun n ↦ (hv n).symm).trans
    (hj.tsum_eq hs)
  exact hb.not_ge (hv'.symm ▸ h)

end Lattice
end Dugue
