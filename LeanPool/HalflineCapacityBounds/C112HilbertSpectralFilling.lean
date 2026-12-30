/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertFilledObservable
public import LeanPool.HalflineCapacityBounds.C112Filling

/-! Actual positive-spectrum filling for a bounded self-adjoint observable
with trace-class positive part. -/

@[expose] public section


noncomputable section
open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ENNReal
namespace C112.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

omit [CompleteSpace H] in
private theorem tsum_particleDiagonal_eq_trace_toReal (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (hf : positiveParticleTrace b G ≠ ∞) :
    (∑' i, particleDiagonal b G i) = (positiveParticleTrace b G).toReal := by
  have hs := summable_particleDiagonal_of_trace_ne_top b hG hf
  rw [positiveParticleTrace_eq_ofReal_tsum b hG hs,
    ENNReal.toReal_ofReal (tsum_nonneg (particleDiagonal_nonneg b hG))]

private theorem selected_positive_modes_are_eigenvectors
    (b : HilbertBasis ι ℂ H) {D : H →L[ℂ] H}
    (hD : IsSelfAdjoint D) (hf : positiveParticleTrace b D⁺ ≠ ∞)
    {i : DensityEigenIndex D⁺} (hi : 0 < densityOccupation D⁺ i) :
    let hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
    let e := densityEigenBasis b hp hf
    D (e i) = (densityOccupation D⁺ i : ℂ) • e i := by
  intro hp e
  apply apply_eq_smul_of_posPart_apply_eq_smul D hD
  · exact_mod_cast hi.ne'
  · exact densityEigenBasis_eigen b hp hf i

/-- Arbitrarily large strictly positive trial spaces force infinitely many
strictly positive indices in the actual compact positive-part eigenbasis. -/
theorem positiveModeIndices_infinite_of_trials (b : HilbertBasis ι ℂ H)
    {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hf : positiveParticleTrace b D⁺ ≠ ∞)
    (htrial : ∀ n : ℕ, ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] H,
      ∀ x, x ≠ 0 → 0 < (inner ℂ (D (f x)) (f x)).re) :
    {i : DensityEigenIndex D⁺ | 0 < densityOccupation D⁺ i}.Infinite := by
  classical
  let hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  let e := densityEigenBasis b hp hf
  let w := densityOccupation D⁺
  intro hfinite
  let s := hfinite.toFinset
  obtain ⟨f, hform⟩ := htrial (s.card + 1)
  let L : EuclideanSpace ℂ (Fin (s.card + 1)) →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi (fun i => (innerSL ℂ (e i.val)).toLinearMap.comp f.toLinearMap)
  have hker : L.ker ≠ ⊥ := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hdim
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hcoeff (i : DensityEigenIndex D⁺) : inner ℂ (e i) (D⁺ (f z)) = 0 := by
    have hsym : inner ℂ (D⁺ (e i)) (f z) = inner ℂ (e i) (D⁺ (f z)) :=
      hp.isSymmetric (e i) (f z)
    rw [← hsym, densityEigenBasis_eigen b hp hf]
    by_cases hi : 0 < w i
    · have his : i ∈ s := hfinite.mem_toFinset.mpr hi
      have hj := congrFun (LinearMap.mem_ker.mp hz) ⟨i, his⟩
      change inner ℂ (e i) (f z) = 0 at hj
      rw [inner_smul_left, hj, mul_zero]
    · have hw : densityOccupation D⁺ i = 0 :=
        le_antisymm (le_of_not_gt hi) (densityOccupation_nonneg _ hp i)
      rw [hw, Complex.ofReal_zero, zero_smul, inner_zero_left]
  have hd0 : D⁺ (f z) = 0 := by
    apply e.repr.injective
    ext i
    simp only [HilbertBasis.repr_apply_apply, hcoeff, inner_zero_right]
  have hsplit : D (f z) = D⁺ (f z) - D⁻ (f z) := by
    rw [← sub_apply, CFC.posPart_sub_negPart D hD]
  have hzpos := hform z hz0
  rw [hsplit, hd0, zero_sub, inner_neg_left, Complex.neg_re] at hzpos
  have hneg := nonneg_iff_isPositive.mp (CFC.negPart_nonneg D)
  exact (not_lt_of_ge (hneg.re_inner_nonneg_left (f z))) (neg_pos.mp hzpos)

/-- Exact unrestricted fixed-particle filling by a finite projection onto
genuine positive eigenvectors, with multiplicity and ties retained. -/
theorem fixedParticle_exact_filling (b : HilbertBasis ι ℂ H)
    {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hf : positiveParticleTrace b D⁺ ≠ ∞)
    (hinfinite : {i : DensityEigenIndex D⁺ | 0 < densityOccupation D⁺ i}.Infinite)
    (N : ℕ) :
    ∃ s : Finset (DensityEigenIndex D⁺), s.card = N ∧
      (∀ i ∈ s, 0 < densityOccupation D⁺ i) ∧
      (∀ i ∈ s, ∀ j ∉ s, densityOccupation D⁺ j ≤ densityOccupation D⁺ i) ∧
      IsGreatest {value : ℝ | ∃ G : H →L[ℂ] H,
        G.IsPositive ∧ (1 - G).IsPositive ∧ positiveParticleTrace b G = (N : ℝ≥0∞) ∧
        signedObservableTrace b D G = value}
        (∑ i ∈ s, densityOccupation D⁺ i) := by
  classical
  let hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  let e := densityEigenBasis b hp hf
  let w := densityOccupation D⁺
  have hw := densityOccupation_nonneg D⁺ hp
  have hsum := summable_densityOccupation_of_trace_ne_top b hp hf
  obtain ⟨s, hcard, hpos, hlead⟩ := C112.exists_leading_positive_modes hsum hinfinite N
  refine ⟨s, hcard, hpos, hlead, ?_, ?_⟩
  · refine ⟨filledDensity e s, filledDensity_positive e s, filledDensity_pauli e.orthonormal s,
    ?_, ?_⟩
    · rw [positiveParticleTrace_filledDensity b e.orthonormal s, hcard]
    · exact signedObservableTrace_filledDensity b D e.orthonormal s w
        (fun i hi => selected_positive_modes_are_eigenvectors b hD hf (hpos i hi))
  · intro value hvalue
    obtain ⟨G, hG, hC, hN, hval⟩ := hvalue
    have hGfinite : positiveParticleTrace b G ≠ ∞ := by simp [hN]
    have he : positiveParticleTrace e G = (N : ℝ≥0∞) := by
      rwa [← positiveParticleTrace_basis_independent b e hG]
    have hef : positiveParticleTrace e G ≠ ∞ := by simp [he]
    have hdiag := summable_particleDiagonal_of_trace_ne_top e hG hef
    have hocc := particleDiagonal_pauli_bounds e hG hC
    have hmass : (∑' i, particleDiagonal e G i) ≤ s.card := by
      rw [tsum_particleDiagonal_eq_trace_toReal e hG hef, he, ENNReal.toReal_natCast, hcard]
    obtain ⟨r, hr, hleft, hright⟩ :
        ∃ r : ℝ, 0 ≤ r ∧ (∀ i ∈ s, r ≤ w i) ∧ (∀ j ∉ s, w j ≤ r) := by
      by_cases hne : s.Nonempty
      · obtain ⟨k, hk, hmin⟩ := s.exists_min_image w hne
        exact ⟨w k, hw k, hmin, hlead k hk⟩
      · have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        refine ⟨∑' i, w i, tsum_nonneg hw, ?_, fun j _ => ?_⟩
        · simp [hs]
        · exact hsum.le_tsum j (fun i _ => hw i)
    rw [← hval]
    apply (signedObservableTrace_le_weighted_positive_occupation b hD hG hGfinite hf).trans
    exact C112.leading_occupation_bound hw hsum (fun i => (hocc i).1)
      (fun i => (hocc i).2) hdiag s hmass r hr hleft hright

/-- No finite-mean Pauli density attains the full positive trace when the
positive spectrum contains infinitely many modes. -/
theorem finiteMean_signedObservableTrace_lt_capacity (b : HilbertBasis ι ℂ H)
    {D G : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hG : G.IsPositive)
    (hC : (1 - G).IsPositive) (hGfinite : positiveParticleTrace b G ≠ ∞)
    (hf : positiveParticleTrace b D⁺ ≠ ∞)
    (hinfinite : {i : DensityEigenIndex D⁺ | 0 < densityOccupation D⁺ i}.Infinite) :
    signedObservableTrace b D G < (positiveParticleTrace b D⁺).toReal := by
  let hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  let e := densityEigenBasis b hp hf
  have hef : positiveParticleTrace e G ≠ ∞ := by
    rwa [← positiveParticleTrace_basis_independent b e hG]
  have hdiag := summable_particleDiagonal_of_trace_ne_top e hG hef
  have hocc := particleDiagonal_pauli_bounds e hG hC
  rw [← tsum_densityOccupation_eq_trace_toReal b hp hf]
  apply (signedObservableTrace_le_weighted_positive_occupation b hD hG hGfinite hf).trans_lt
  exact C112.finite_occupation_lt_total (densityOccupation_nonneg D⁺ hp)
    (summable_densityOccupation_of_trace_ne_top b hp hf) hinfinite
    (fun i => (hocc i).1) (fun i => (hocc i).2) hdiag

private theorem positive_cutoff_attained (b : HilbertBasis ι ℂ H)
    {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hf : positiveParticleTrace b D⁺ ≠ ∞)
    (s : Finset (DensityEigenIndex D⁺)) :
    ∃ N : ℕ, ∃ G : H →L[ℂ] H, G.IsPositive ∧ (1 - G).IsPositive ∧
      positiveParticleTrace b G = (N : ℝ≥0∞) ∧
      signedObservableTrace b D G = ∑ i ∈ s, densityOccupation D⁺ i := by
  classical
  let hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  let e := densityEigenBasis b hp hf
  let w := densityOccupation D⁺
  have hw := densityOccupation_nonneg D⁺ hp
  let t := s.filter fun i => 0 < w i
  have hts (i : DensityEigenIndex D⁺) (hi : i ∈ t) : 0 < w i :=
    (Finset.mem_filter.mp hi).2
  have heq : ∑ i ∈ t, w i = ∑ i ∈ s, w i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < w i
    · simp [hi]
    · simp [le_antisymm (le_of_not_gt hi) (hw i)]
  refine ⟨t.card, filledDensity e t, filledDensity_positive e t, filledDensity_pauli
    e.orthonormal t,
    positiveParticleTrace_filledDensity b e.orthonormal t, ?_⟩
  rw [← heq]
  exact signedObservableTrace_filledDensity b D e.orthonormal t w
    (fun i hi => selected_positive_modes_are_eigenvectors b hD hf (hts i hi))

/-- The finite positive trace is the exact supremum over all finite-mean Pauli
densities. Finite-rank positive-mode fillings approach it. -/
theorem finiteMean_capacity_isLUB (b : HilbertBasis ι ℂ H)
    {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hf : positiveParticleTrace b D⁺ ≠ ∞) :
    IsLUB {value : ℝ | ∃ G : H →L[ℂ] H,
      G.IsPositive ∧ (1 - G).IsPositive ∧ positiveParticleTrace b G ≠ ∞ ∧
        signedObservableTrace b D G = value}
      (positiveParticleTrace b D⁺).toReal := by
  classical
  let hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
  let e := densityEigenBasis b hp hf
  have hw := densityOccupation_nonneg D⁺ hp
  have hsum := summable_densityOccupation_of_trace_ne_top b hp hf
  rw [← tsum_densityOccupation_eq_trace_toReal b hp hf]
  constructor
  · intro value hvalue
    obtain ⟨G, hG, hC, hGfinite, hval⟩ := hvalue
    rw [← hval]
    apply (signedObservableTrace_le_weighted_positive_occupation b hD hG hGfinite hf).trans
    apply (summable_weighted_occupation b hp hG hf hGfinite).tsum_le_tsum _ hsum
    intro i
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (particleDiagonal_pauli_bounds e hG hC i).2 (hw i)
  · intro ub hub
    apply le_of_tendsto hsum.hasSum
    apply Filter.Eventually.of_forall
    intro s
    obtain ⟨N, G, hG, hC, hN, hval⟩ := positive_cutoff_attained b hD hf s
    exact hub ⟨G, hG, hC, by simp [hN], hval⟩

/-- The same capacity is the supremum of the expectations available across
the exact integer-particle sectors. -/
theorem fixedParticle_capacity_isLUB (b : HilbertBasis ι ℂ H)
    {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (hf : positiveParticleTrace b D⁺ ≠ ∞) :
    IsLUB {value : ℝ | ∃ N : ℕ, ∃ G : H →L[ℂ] H,
      G.IsPositive ∧ (1 - G).IsPositive ∧ positiveParticleTrace b G = (N : ℝ≥0∞) ∧
        signedObservableTrace b D G = value}
      (positiveParticleTrace b D⁺).toReal := by
  constructor
  · intro value hvalue
    obtain ⟨N, G, hG, hC, hN, hval⟩ := hvalue
    exact (finiteMean_capacity_isLUB b hD hf).1 ⟨G, hG, hC, by simp [hN], hval⟩
  · intro ub hub
    have hp := nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)
    rw [← tsum_densityOccupation_eq_trace_toReal b hp hf]
    apply le_of_tendsto (summable_densityOccupation_of_trace_ne_top b hp hf).hasSum
    exact Filter.Eventually.of_forall fun s => hub (positive_cutoff_attained b hD hf s)


end C112.Hilbert
