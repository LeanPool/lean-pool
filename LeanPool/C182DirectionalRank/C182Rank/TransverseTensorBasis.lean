/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseTensorSynthesis

/-! Product orthonormality for the actual transverse spatial L² basis, and an
explicit compact-frequency certificate for every arbitrary superposition. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory FourierTransform Set
open scoped FourierTransform ENNReal ComplexInnerProductSpace
/-- The complex L² space on the transverse tensor coordinates. -/
abbrev TensorL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (TensorSpace d))

/-- A choice of coefficients that represent a vector of the transverse orthonormal basis. -/
def basisCoeff {a : ℝ} (ha : 0 < a) (M J : ℕ) (j : Fin J) : Fin J → ℂ :=
  Classical.choose ((transverseOrthobasis ha M J j).property : (transverseOrthobasis ha M J j).val ∈
    LinearMap.range (transversePacketLp ha M J))

/-- The transverse wave for a vector of the orthonormal basis. -/
def basisWave {a : ℝ} (ha : 0 < a) (M J : ℕ) (j : Fin J) : ℝ → ℂ :=
  transversePacket a M (basisCoeff ha M J j)

/-- The Fourier amplitude for a vector of the transverse orthonormal basis. -/
def basisDensity {a : ℝ} (ha : 0 < a) (M J : ℕ) (j : Fin J) : ℝ → ℂ :=
  transverseAmplitude a M (basisCoeff ha M J j)

theorem basis_wave_rep {a : ℝ} (ha : 0 < a) (M J : ℕ) (j : Fin J) :
    ((transverseOrthobasis ha M J j).val : ℝ → ℂ) =ᵐ[volume] basisWave ha M J j := by
  have he : transversePacketLp ha M J (basisCoeff ha M J j) = (transverseOrthobasis ha M J j).val :=
    Classical.choose_spec ((transverseOrthobasis ha M J j).property : (transverseOrthobasis ha M J
        j).val ∈
      LinearMap.range (transversePacketLp ha M J))
  exact he ▸ (transverse_packet_memLp ha M (basisCoeff ha M J j)).coeFn_toLp

theorem basis_wave_gram {a : ℝ} (ha : 0 < a) (M J : ℕ) (j k : Fin J) :
    (∫ y, inner ℂ (basisWave ha M J j y) (basisWave ha M J k y)) = (if j = k then 1 else 0) := by
  let V (i : Fin J) := (transverseOrthobasis ha M J i).val
  have h := (orthonormal_iff_ite.mp (transverseOrthobasis ha M J).orthonormal) j k
  change inner ℂ (V j) (V k) = _ at h
  rw [L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [basis_wave_rep ha M J j,basis_wave_rep ha M J k] with y hj hk
  rw [← hj,← hk]

theorem tensor_wave_gram {a : ℝ} (ha : 0 < a) (M J d : ℕ) (j k : Fin d → Fin J) :
    (∫ y : TensorSpace d,
      inner ℂ (∏ i, basisWave ha M J (j i) (y i)) (∏ i, basisWave ha M J (k i) (y i))) =
      (if j = k then 1 else 0) := by
  classical
  have he (y : TensorSpace d) :
      inner ℂ (∏ i, basisWave ha M J (j i) (y i)) (∏ i, basisWave ha M J (k i) (y i)) =
      ∏ i, inner ℂ (basisWave ha M J (j i) (y i)) (basisWave ha M J (k i) (y i)) := by
    simp only [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  simp_rw [he]
  rw [tensor_integral d (fun i r => inner ℂ (basisWave ha M J (j i) r) (basisWave ha M J (k i) r))]
  simp_rw [basis_wave_gram]
  by_cases h : j = k
  · subst k
    simp
  · have hne : ∃ i, j i ≠ k i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := hne
    have h0 : (if j i = k i then (1:ℂ) else 0) = 0 := ite_eq_right hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0,ite_eq_right h]

/-- Tensor products of the transverse basis waves, regarded as L² vectors. -/
def tensorOrthonormalFamily {a : ℝ} (ha : 0 < a) (M J d : ℕ)
    (j : Fin d → Fin J) : TensorL2 d :=
  (tensor_memLp d (fun i => basisWave ha M J (j i))
    (fun i => transverse_packet_memLp ha M (basisCoeff ha M J (j i)))).toLp _

theorem tensor_family_orthonormal {a : ℝ} (ha : 0 < a) (M J d : ℕ) :
    Orthonormal ℂ (tensorOrthonormalFamily ha M J d) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro j k
  rw [L2.inner_def,← tensor_wave_gram ha M J d j k]
  apply integral_congr_ae
  unfold tensorOrthonormalFamily
  filter_upwards [MemLp.coeFn_toLp (tensor_memLp d (fun i => basisWave ha M J (j i))
    (fun i => transverse_packet_memLp ha M (basisCoeff ha M J (j i)))),
    MemLp.coeFn_toLp (tensor_memLp d (fun i => basisWave ha M J (k i))
    (fun i => transverse_packet_memLp ha M (basisCoeff ha M J (k i))))] with y hj hk
  rw [hj,hk]

theorem actual_tensor_frequency {a B : ℝ} (ha : 0 < a) (M d : ℕ) (hb : 5 * a * ((M : ℝ) + 1) ≤ B)
    (c : (Fin d → Fin (M + 1)) → ℂ) :
    let f := tensorFrequency d (M+1) (basisDensity ha M (M+1)) c
    Integrable f ∧ MemLp f 2 ∧ (∀ x : TensorSpace d, (∃ i, x i ∉ Icc (-B) B) → f x = 0) ∧
      (∀ y : TensorSpace d, (𝓕⁻ f : TensorSpace d → ℂ) y = tensorSpatial d (M+1) (basisWave ha M
          (M+1)) c y) := by
  intro f
  have h1 (j : Fin (M+1)) := transverseAmplitude_L1 a M (basisCoeff ha M (M+1) j)
  have h2 (j : Fin (M+1)) := transverseAmplitude_L2 a M (basisCoeff ha M (M+1) j)
  have hsup (j : Fin (M+1)) := (actual_transverse_packets ha M hb).2 (basisCoeff ha M (M+1)
      j) |>.2.2.1
  refine ⟨tensor_frequency_L1 d _ _ h1 c,tensor_frequency_L2 d _ _ h2 c,
      tensor_frequency_support d _ _ hsup c,?_⟩
  intro y
  rw [show f = tensorFrequency d (M+1) (basisDensity ha M (M+1)) c from rfl,
    tensor_frequency_inverse d _ (basisDensity ha M (M+1)) h1 c y]
  have he (j : Fin (M+1)) : (𝓕⁻ (basisDensity ha M (M+1) j) : ℝ → ℂ) = basisWave ha M (M+1) j :=
    funext (transverseAmplitude_inverse ha M (basisCoeff ha M (M+1) j))
  simp only [he]

end C182Rank
