/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertResourceCutoffs

/-! A genuine cutoff/form bridge. Its hypotheses specify vector approximation
and actual form pairings, never a density trace or its desired preservation.
Physical E/Q spectral-cutoff instantiation remains a separate analytic task. -/

@[expose] public section

noncomputable section
open Matrix InnerProductSpace Filter
open scoped ComplexOrder ENNReal Topology
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- An actual bounded-cutoff representation of a positive form on its domain.
No orthonormality of resource-transformed vectors is required. This interface
also applies to restriction of a closed form to a common E/Q form domain. -/
structure FormCutoffRepresentation (D : Submodule ℂ H) (E : PositiveForm D) where
  /-- The bounded approximants to the form root on the ambient Hilbert space. -/
  cutoffs : ResourceCutoffs (H := H)
  /-- The complex-linear map whose inner product represents the form on its domain. -/
  root : D →ₗ[ℂ] H
  pairing : ∀ x y, E.form x y = inner ℂ (root x) (root y)
  converges : ∀ x : D, Tendsto (fun n => cutoffs.cutoff n (x : H)) atTop (𝓝 (root x))

omit [CompleteSpace H] in
/-- The whole cutoff matrix trace converges to the actual domain-form pairing.
It is derived from convergence of resource vectors and finite matrix sums. -/
theorem resourceGram_trace_tendsto {D : Submodule ℂ H} {E : PositiveForm D}
    (R : FormCutoffRepresentation D E) (f : Fin 2 → D) (M : H2) :
    Tendsto (fun n => Matrix.trace (resourceGram (R.cutoffs.cutoff n) (fun i => (f i : H)) * M))
      atTop (𝓝 (Matrix.trace (formMatrix E f * M))) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, resourceGram, vectorGram,
    formMatrix]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  rw [R.pairing]
  exact ((R.converges (f i)).inner (R.converges (f j))).mul tendsto_const_nhds

/-- Actual finite extended resource trace preservation from a represented
unbounded form. Zero form pairing is converted into a limiting trace increment,
not assumed to be the full resource-trace conclusion. -/
theorem positiveResourceTrace_form_preserved (b : HilbertBasis ι ℂ H)
    (G : H →L[ℂ] H) (hG : G.IsPositive)
    {D : Submodule ℂ H} {E : PositiveForm D} (R : FormCutoffRepresentation D E)
    (hfinite : positiveResourceTrace b R.cutoffs G ≠ ∞)
    (f : Fin 2 → D) (hf : Orthonormal ℂ (fun i => (f i : H)))
    (M : H2) (hzero : formIncrement E f M = 0) (r : ℝ)
    (hpert : (G + r • lift (fun i => (f i : H)) M).IsPositive) :
    positiveResourceTrace b R.cutoffs (G + r • lift (fun i => (f i : H)) M) =
      positiveResourceTrace b R.cutoffs G := by
  have ht : Matrix.trace (formMatrix E f * M) = 0 := by
    rwa [formIncrement_lift E hf] at hzero
  have hc := (Complex.continuous_re.tendsto _).comp (resourceGram_trace_tendsto R f M)
  rw [ht, Complex.zero_re] at hc
  exact positiveResourceTrace_preserved b R.cutoffs G hG hfinite
    (fun i => (f i : H)) M r hc hpert

/-- DRE9's actual two-resource perturbation retains both full positive cutoff
resource traces and the particle trace, with global positive contractions.
The physical representation of E/Q and membership of f in the common domain
are still explicit hypotheses. -/
theorem two_eigenvector_resource_trace_split (b : HilbertBasis ι ℂ H)
    (G : H →L[ℂ] H) (hp : G.IsPositive) (hc : (1 - G).IsPositive)
    (hnumber : positiveParticleTrace b G ≠ ∞)
    (D : Submodule ℂ H) (E Q : PositiveForm D)
    (RE : FormCutoffRepresentation D E) (RQ : FormCutoffRepresentation D Q)
    (hEfinite : positiveResourceTrace b RE.cutoffs G ≠ ∞)
    (hQfinite : positiveResourceTrace b RQ.cutoffs G ≠ ∞)
    (f : Fin 2 → D) (hf : Orthonormal ℂ (fun i => (f i : H))) (occ : Fin 2 → ℝ)
    (heig : ∀ i, G (f i) = (occ i : ℂ) • (f i : H))
    (hocc : ∀ i, 0 < occ i ∧ occ i < 1) :
    ∃ (M : H2) (ε : ℝ), M.IsHermitian ∧ M ≠ 0 ∧ 0 < ε ∧
      (G + ε • lift (fun i => (f i : H)) M).IsPositive ∧
      (1 - (G + ε • lift (fun i => (f i : H)) M)).IsPositive ∧
      (G - ε • lift (fun i => (f i : H)) M).IsPositive ∧
      (1 - (G - ε • lift (fun i => (f i : H)) M)).IsPositive ∧
      positiveParticleTrace b (G + ε • lift (fun i => (f i : H)) M) = positiveParticleTrace b G ∧
      positiveParticleTrace b (G - ε • lift (fun i => (f i : H)) M) = positiveParticleTrace b G ∧
      positiveResourceTrace b RE.cutoffs (G + ε • lift (fun i => (f i : H)) M) =
        positiveResourceTrace b RE.cutoffs G ∧
      positiveResourceTrace b RE.cutoffs (G - ε • lift (fun i => (f i : H)) M) =
        positiveResourceTrace b RE.cutoffs G ∧
      positiveResourceTrace b RQ.cutoffs (G + ε • lift (fun i => (f i : H)) M) =
        positiveResourceTrace b RQ.cutoffs G ∧
      positiveResourceTrace b RQ.cutoffs (G - ε • lift (fun i => (f i : H)) M) =
        positiveResourceTrace b RQ.cutoffs G := by
  obtain ⟨M, ε, hM, hM0, hε, ht, hE, hQ, hp1, hc1, hp2, hc2, hn1, hn2⟩ :=
    two_eigenvector_particle_form_split b G hp hc hnumber D E Q f hf occ heig hocc
  have hp2' : (G + (-ε) • lift (fun i => (f i : H)) M).IsPositive := by
    simpa only [neg_smul, sub_eq_add_neg] using hp2
  refine ⟨M, ε, hM, hM0, hε, hp1, hc1, hp2, hc2, hn1, hn2,
    positiveResourceTrace_form_preserved b G hp RE hEfinite f hf M hE ε hp1,
    ?_, positiveResourceTrace_form_preserved b G hp RQ hQfinite f hf M hQ ε hp1, ?_⟩
  · simpa only [neg_smul, sub_eq_add_neg] using
      positiveResourceTrace_form_preserved b G hp RE hEfinite f hf M hE (-ε) hp2'
  · simpa only [neg_smul, sub_eq_add_neg] using
      positiveResourceTrace_form_preserved b G hp RQ hQfinite f hf M hQ (-ε) hp2'

end C112.Hilbert
