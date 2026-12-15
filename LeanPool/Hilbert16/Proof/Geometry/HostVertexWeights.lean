/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostWeightInterpolation

/-! # Actual interpolation values at source vertices

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213.
DAG node: `G05_HostVertexWeights`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily

/-- The A and B slices are nonzero: their common variable part has degree `2s`.
Source: §2.1, lines 170–179. Adding a constant does not change natural degree. -/
theorem sourceSlice_ne_zero {s : ℕ} (hs : 2 ≤ s) (y : ℝ) :
    atHeight (SamplingData.APolynomial s) y ≠ 0 ∧
      atHeight (SamplingData.BPolynomial s) y ≠ 0 := by
  have hp (c : ℝ) :
      (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 + Polynomial.C c ≠ 0 := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    simp only [Polynomial.natDegree_add_C, Polynomial.natDegree_pow,
      Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0),
      ChebyshevData.T, Polynomial.Chebyshev.natDegree_T, Polynomial.natDegree_zero] at hd
    omega
  have ha : atHeight (SamplingData.APolynomial s) y =
      (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 +
        Polynomial.C (y ^ 2 - 1) := by
    apply Polynomial.funext
    intro x
    rw [(sourceSlice_eval s x y).1]
    simp [ChebyshevData.A, ChebyshevData.q, ChebyshevData.f]
    ring
  have hb : atHeight (SamplingData.BPolynomial s) y =
      (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 +
        Polynomial.C (ChebyshevData.H s y - 1) := by
    apply Polynomial.funext
    intro x
    rw [(sourceSlice_eval s x y).2]
    simp [ChebyshevData.B, ChebyshevData.q, ChebyshevData.f]
    ring
  exact ⟨ha ▸ hp _, hb ▸ hp _⟩

/-- Every actual corner belongs to the actual interpolation grid, including bottom B=C
corners. Source: §§2.1–2.2, lines 185–199. Use the geometric upper-row enumeration or
the bottom equation C=0; slice nonvanishing allows `Polynomial.mem_roots`. -/
theorem vertex_mem_interpolationRows {s : ℕ} (d : Data s) (k : Edge s) :
    ∃ j : Fin (2 * s + 1),
      d.labeling.geometry.vertex k = ((d.labeling.geometry.vertex k).1, rowHeight s j) ∧
        (d.labeling.geometry.vertex k).1 ∈ interpolationRows s j := by
  classical
  have hv := d.labeling.geometry.vertex_range ▸
    (Set.mem_range_self k : d.labeling.geometry.vertex k ∈ Set.range d.labeling.geometry.vertex)
  rcases hv with h | h
  · obtain ⟨j, l, hj⟩ := (d.labeling.geometry.upper_iff _).mp h
    let r : Fin (2 * s + 1) := ⟨j.val + 1, by omega⟩
    have hr : r.val ≠ 0 := by dsimp [r]; omega
    have hy : rowHeight s r = ChebyshevData.level s j := by
      simp [rowHeight, r]
    refine ⟨r, ?_, ?_⟩
    · rw [hj, hy]
    · rw [interpolationRows, ite_eq_right hr]
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots (sourceSlice_ne_zero d.two_le _).1).mpr
      change (atHeight (SamplingData.APolynomial s) (rowHeight s r)).eval _ = 0
      rw [(sourceSlice_eval _ _ _).1, hy]
      simpa only [hj] using h.1
  · have hy : (d.labeling.geometry.vertex k).2 = ChebyshevData.bottomLevel := by
      have hc := h.2
      change ChebyshevData.bottomLevel - (d.labeling.geometry.vertex k).2 = 0 at hc
      linarith
    refine ⟨0, ?_, ?_⟩
    · apply Prod.ext
      · rfl
      · simpa [rowHeight] using hy
    · simp only [interpolationRows, Fin.val_zero, ↓reduceIte]
      apply Finset.mem_union_right
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots (sourceSlice_ne_zero d.two_le _).2).mpr
      change (atHeight (SamplingData.BPolynomial s) ChebyshevData.bottomLevel).eval _ = 0
      rw [(sourceSlice_eval _ _ _).2, ← hy]
      exact h.1

/-- The specified squared interpolants take the incoming ratio and the outgoing value one
at each vertex. Source: §2.2, lines 199–213. Grid membership permits interpolation;
vertex injectivity collapses the table sum and distinct incident labels select the values. -/
theorem hostVertexWeights {s : ℕ} (d : Data s) (τ : ℝ)
    (hτ : |τ| < ratioRadius d) (k : Edge s) :
    MvPolynomial.eval (InvariantSaddles.coordinates (d.labeling.geometry.vertex k))
      (weight d (component d.labeling.geometry (previous k)) τ) = perturbedRatio d τ k ∧
    MvPolynomial.eval (InvariantSaddles.coordinates (d.labeling.geometry.vertex k))
      (weight d (component d.labeling.geometry k) τ) = 1 := by
  obtain ⟨j, hj, hx⟩ := vertex_mem_interpolationRows d k
  have he (F : PerturbationFamily.Component) :=
    (sourceWeightInterpolation d τ hτ F).2 j _ hx
  have hc : InvariantSaddles.coordinates (d.labeling.geometry.vertex k) =
      (fun i : Fin 2 ↦ if i = 0 then (d.labeling.geometry.vertex k).1 else rowHeight s j) := by
    have hy := congrArg Prod.snd hj
    ext i
    fin_cases i <;> simp [InvariantSaddles.coordinates, hy]
  simp only [nodalValue_at_vertex d _ τ j _ k hj] at he
  rw [hc, he, he]
  simp [d.labeling.incident_distinct k]

end Hilbert16.HostSourceFamily
