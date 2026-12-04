/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertPauliSplit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The genuine nonnegative extended particle trace in an arbitrary fixed Hilbert
basis. The perturbation is the actual supported Hilbert operator `lift f M`.
No algebraic trace on the ambient, possibly infinite-dimensional space is used.
The global basis-independence of the positive trace is outside this module. -/

@[expose] public section

noncomputable section
open Matrix InnerProductSpace
open scoped ComplexOrder ENNReal
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- Real diagonal expectations in a genuine Hilbert basis. -/
def particleDiagonal (b : HilbertBasis ι ℂ H) (G : H →L[ℂ] H) (k : ι) : ℝ :=
  (inner ℂ (b k) (G (b k))).re

/-- Fixed-basis diagonal positive particle trace, allowing infinite values. For
positive G each summand is its nonnegative diagonal expectation. -/
def positiveParticleTrace (b : HilbertBasis ι ℂ H) (G : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (particleDiagonal b G k)

omit [CompleteSpace H] in
theorem particleDiagonal_nonneg (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (k : ι) :
    0 ≤ particleDiagonal b G k := by
  exact hG.re_inner_nonneg_right (b k)

omit [CompleteSpace H] in
theorem particleDiagonal_add (b : HilbertBasis ι ℂ H) (G A : H →L[ℂ] H) (k : ι) :
    particleDiagonal b (G + A) k = particleDiagonal b G k + particleDiagonal b A k := by
  simp [particleDiagonal, inner_add_right]

omit [CompleteSpace H] in
theorem particleDiagonal_real_smul (b : HilbertBasis ι ℂ H)
    (r : ℝ) (A : H →L[ℂ] H) (k : ι) :
    particleDiagonal b (r • A) k = r * particleDiagonal b A k := by
  simp [particleDiagonal, inner_smul_right_eq_smul]

omit [CompleteSpace H] in
/-- The positive trace is the supremum of all finite diagonal sums, with no
enumeration, finite-ambient assumption, or finiteness restriction. -/
theorem positiveParticleTrace_eq_iSup (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) :
    positiveParticleTrace b G =
      ⨆ s : Finset ι, ENNReal.ofReal (∑ k ∈ s, particleDiagonal b G k) := by
  unfold positiveParticleTrace
  rw [tsum_eq_iSup_sum]
  congr 1
  ext s
  exact (ENNReal.ofReal_sum_of_nonneg (fun k _ => particleDiagonal_nonneg b hG k)).symm

/-- Parseval computes the entire infinite-basis diagonal of the actual finite
rank perturbation. The basis need not contain the two supported vectors. -/
theorem hasSum_lift_diagonal (b : HilbertBasis ι ℂ H) {f : Fin 2 → H}
    (hf : Orthonormal ℂ f) (M : H2) :
    HasSum (fun k => inner ℂ (b k) (lift f M (b k))) (Matrix.trace M) := by
  have h : HasSum
      (fun k => ∑ i : Fin 2, ∑ j : Fin 2,
        M i j * (inner ℂ (f j) (b k) * inner ℂ (b k) (f i)))
      (∑ i : Fin 2, ∑ j : Fin 2, M i j * inner ℂ (f j) (f i)) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    exact (b.hasSum_inner_mul_inner (f j) (f i)).mul_left (M i j)
  convert h using 1
  · ext k
    simp [lift_apply, inner_add_right, inner_smul_right, add_mul, mul_assoc]
  · simp [orthonormal_iff_ite.mp hf, Matrix.trace]

theorem hasSum_particleDiagonal_lift (b : HilbertBasis ι ℂ H) {f : Fin 2 → H}
    (hf : Orthonormal ℂ f) (M : H2) :
    HasSum (particleDiagonal b (lift f M)) (Matrix.trace M).re := by
  exact Complex.hasSum_re (hasSum_lift_diagonal b hf M)

omit [CompleteSpace H] in
/-- A finite genuine positive trace entails real diagonal summability; this is
derived from the extended trace, not supplied as a separate hypothesis. -/
theorem summable_particleDiagonal_of_trace_ne_top (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    Summable (particleDiagonal b G) := by
  have h := ENNReal.summable_toReal hfinite
  simpa only [ENNReal.toReal_ofReal (particleDiagonal_nonneg b hG _)] using h

omit [CompleteSpace H] in
theorem positiveParticleTrace_eq_ofReal_tsum (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (hsum : Summable (particleDiagonal b G)) :
    positiveParticleTrace b G = ENNReal.ofReal (∑' k, particleDiagonal b G k) := by
  exact (ENNReal.ofReal_tsum_of_nonneg (particleDiagonal_nonneg b hG) hsum).symm

/-- Full fixed-basis positive particle trace preservation for the actual
supported trace-zero perturbation. Positivity of both densities is genuine.
No finite-dimensionality of the ambient Hilbert space is assumed. -/
theorem positiveParticleTrace_lift_preserved (b : HilbertBasis ι ℂ H)
    (G : H →L[ℂ] H) (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞)
    {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2)
    (htrace : Matrix.trace M = 0) (r : ℝ)
    (hpert : (G + r • lift f M).IsPositive) :
    positiveParticleTrace b (G + r • lift f M) = positiveParticleTrace b G := by
  have hg := summable_particleDiagonal_of_trace_ne_top b hG hfinite
  have ha := hasSum_particleDiagonal_lift b hf M
  rw [htrace, Complex.zero_re] at ha
  have hp : HasSum (particleDiagonal b (G + r • lift f M))
      (∑' k, particleDiagonal b G k) := by
    have h := hg.hasSum.add (ha.mul_left r)
    convert h using 1
    · ext k
      rw [particleDiagonal_add, particleDiagonal_real_smul]
    · simp
  rw [positiveParticleTrace_eq_ofReal_tsum b hpert hp.summable,
    positiveParticleTrace_eq_ofReal_tsum b hG hg, hp.tsum_eq]

/-- The same identity also holds for an infinite positive particle trace.
A summable finite-rank change cannot turn a nonsummable positive diagonal into
a summable positive diagonal. -/
theorem positiveParticleTrace_lift_preserved_extended (b : HilbertBasis ι ℂ H)
    (G : H →L[ℂ] H) (hG : G.IsPositive)
    {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2)
    (htrace : Matrix.trace M = 0) (r : ℝ)
    (hpert : (G + r • lift f M).IsPositive) :
    positiveParticleTrace b (G + r • lift f M) = positiveParticleTrace b G := by
  by_cases hfinite : positiveParticleTrace b G ≠ ∞
  · exact positiveParticleTrace_lift_preserved b G hG hfinite hf M htrace r hpert
  · have hg : positiveParticleTrace b G = ∞ := not_ne_iff.mp hfinite
    rw [hg]
    by_contra hpfinite
    have hp := summable_particleDiagonal_of_trace_ne_top b hpert hpfinite
    have ha := (hasSum_particleDiagonal_lift b hf M).summable.mul_left r
    have hsum : Summable (particleDiagonal b G) := by
      convert hp.sub ha using 1
      ext k
      rw [particleDiagonal_add, particleDiagonal_real_smul, add_sub_cancel_right]
    exact hfinite hsum.tsum_ofReal_ne_top

theorem positiveParticleTrace_lift_sub_preserved (b : HilbertBasis ι ℂ H)
    (G : H →L[ℂ] H) (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞)
    {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2)
    (htrace : Matrix.trace M = 0) (r : ℝ)
    (hpert : (G - r • lift f M).IsPositive) :
    positiveParticleTrace b (G - r • lift f M) = positiveParticleTrace b G := by
  have hp : (G + (-r) • lift f M).IsPositive := by
    simpa only [neg_smul, sub_eq_add_neg] using hpert
  simpa only [neg_smul, sub_eq_add_neg] using
    positiveParticleTrace_lift_preserved b G hG hfinite hf M htrace (-r) hp

/-- Both actual positive perturbations preserve the full fixed-basis particle
trace, and therefore retain its finiteness and any prescribed number value. -/
theorem positiveParticleTrace_lift_add_sub_preserved (b : HilbertBasis ι ℂ H)
    (G : H →L[ℂ] H) (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞)
    {f : Fin 2 → H} (hf : Orthonormal ℂ f) (M : H2)
    (htrace : Matrix.trace M = 0) (r : ℝ)
    (hplus : (G + r • lift f M).IsPositive)
    (hminus : (G - r • lift f M).IsPositive) :
    positiveParticleTrace b (G + r • lift f M) = positiveParticleTrace b G ∧
    positiveParticleTrace b (G - r • lift f M) = positiveParticleTrace b G :=
  ⟨positiveParticleTrace_lift_preserved b G hG hfinite hf M htrace r hplus,
    positiveParticleTrace_lift_sub_preserved b G hG hfinite hf M htrace r hminus⟩

/-- Join the accepted Hilbert/form-domain split to the genuine particle trace.
The two unbounded resource conclusions are still only supported form increments,
not preservation of the full extended resource traces. -/
theorem two_eigenvector_particle_form_split (b : HilbertBasis ι ℂ H)
    (G : H →L[ℂ] H) (hp : G.IsPositive) (hc : (1 - G).IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞)
    (D : Submodule ℂ H) (E Q : PositiveForm D) (f : Fin 2 → D)
    (hf : Orthonormal ℂ (fun i => (f i : H))) (occ : Fin 2 → ℝ)
    (heig : ∀ i, G (f i) = (occ i : ℂ) • (f i : H))
    (hocc : ∀ i, 0 < occ i ∧ occ i < 1) :
    ∃ (M : H2) (ε : ℝ),
      M.IsHermitian ∧ M ≠ 0 ∧ 0 < ε ∧ Matrix.trace M = 0 ∧
      formIncrement E f M = 0 ∧ formIncrement Q f M = 0 ∧
      (G + ε • lift (fun i => (f i : H)) M).IsPositive ∧
      (1 - (G + ε • lift (fun i => (f i : H)) M)).IsPositive ∧
      (G - ε • lift (fun i => (f i : H)) M).IsPositive ∧
      (1 - (G - ε • lift (fun i => (f i : H)) M)).IsPositive ∧
      positiveParticleTrace b (G + ε • lift (fun i => (f i : H)) M) =
        positiveParticleTrace b G ∧
      positiveParticleTrace b (G - ε • lift (fun i => (f i : H)) M) =
        positiveParticleTrace b G := by
  obtain ⟨M, hM, hM0, ht, hE, hQ⟩ := two_resources_nonzero
    (formMatrix E f) (formMatrix Q f) (formMatrix_hermitian E f) (formMatrix_hermitian Q f)
  obtain ⟨ε, hε, hplus, hcplus, hminus, hcminus⟩ := global_fractional_perturb G hp hc
    (fun i => (f i : H)) hf occ heig hocc M hM
  have hnumber := positiveParticleTrace_lift_add_sub_preserved b G hp hfinite hf M ht ε
    hplus hminus
  refine ⟨M, ε, hM, hM0, hε, ht, ?_, ?_, hplus, hcplus, hminus, hcminus,
    hnumber.1, hnumber.2⟩
  · rw [formIncrement_lift E hf, hE]
  · rw [formIncrement_lift Q hf, hQ]

end C112.Hilbert
