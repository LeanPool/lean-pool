/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxData
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundaryCuts

/-!
# Helpers for `extraction_coarse`: the coarse data of a walk and the sum over nonzero boundary
coefficients
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem coarse_data (π : RoadPair P g n) (S rObs K Hw m : ℕ) (hm : 4 < m) (hHw : Hw = 4 * (m + 2))
    (hK : 4 * Hw + 8 ≤ K) (x : World π.U (Bool × ℤ)) (hx : CutProp π (apOf π S rObs K Hw m) x)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    (hstep : ∀ k, k < γ.length → abDist g n (γ.support.getD k 0) (γ.support.getD (k + 1) 0) ≤ 1)
    (hfar : ∃ t, exitMark g n (K : ℝ) γ 1 = some t) :
    ∃ (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ),
      CoarseData π S rObs K Hw m x γ m' t c ea ℓ u := by
  classical
  have hH1 : 1 ≤ Hw := by omega
  have hcut : ∀ t e, terminalArcStart g n (Hw : ℝ) γ t = some e → t ≤ γ.length →
      ∃ c, (fun t => markCut π (apOf π S rObs K Hw m) γ t x) t = some c ∧ e ≤ c ∧ c ≤ t := by
    intro t e harc ht
    obtain ⟨c, ℓ, u, face, hc, -⟩ := hx γ t e harc ht hstep
    obtain ⟨e', ℓ', he', -, hec, hct, -⟩ := markCut_spec π (apOf π S rObs K Hw m) γ x hc
    have : e' = e := by
      have h1 : terminalArcStart g n (Hw : ℝ) γ t = some e' := he'
      rw [harc] at h1
      exact (Option.some.inj h1).symm
    subst this
    exact ⟨c, hc, hec, hct⟩
  obtain ⟨m', t, c, ea, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    coarse_marks g n K Hw hK hH1 γ hstep (fun t => markCut π (apOf π S rObs K Hw m) γ t x) hcut hfar
  have key : ∀ i : ℕ, ∃ (ℓ : Bool × ℤ) (u : ℤ), i ≤ m' →
      (markWall π (apOf π S rObs K Hw m) γ (t i) x = some ℓ ∧
        markCutOccurrence π (apOf π S rObs K Hw m) γ (t i) (c i) ℓ x = some u) ∧
      (∃ face : Face, ℓ = selectedWall π (apOf π S rObs K Hw m)
        (cellOf g n (γ.support.getD (t i) 0)) face x) ∧
      ((u : ℤ) : ℝ) ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0)) ℓ x := by
    intro i
    by_cases hi : i ≤ m'
    · obtain ⟨t0, -, -, hlt, -⟩ := exitMark_succ_spec g n (K : ℝ) γ (h1 i hi)
      have hle : t i ≤ γ.length := by
        rw [SimpleGraph.Walk.length_support] at hlt
        omega
      obtain ⟨c', ℓ, u, face, hmc, -, hℓ, hmw, hmo, hwin⟩ := hx γ (t i) (ea i) (h3 i hi) hle hstep
      have hcc : c' = c i := by
        have := h8 i hi
        rw [hmc] at this
        exact Option.some.inj this
      subst hcc
      exact ⟨ℓ, u, fun _ => ⟨⟨hmw, hmo⟩, ⟨face, hℓ⟩, hwin⟩⟩
    · exact ⟨(false, 0), 0, fun h => absurd h hi⟩
  choose ℓ u hℓu using key
  refine ⟨m', t, c, ea, ℓ, u, ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ?_, ?_, ?_⟩⟩
  · intro i hi
    have := h8 i hi
    exact ⟨this, (hℓu i hi).1.1, (hℓu i hi).1.2⟩
  · intro i hi
    exact (hℓu i hi).2.1
  · intro i hi
    exact (hℓu i hi).2.2

theorem tail_mult (m' : ℕ) (R : Finset ℕ) (hR : R ⊆ Finset.range m') (b : ℕ → ℝ)
    (hb : ∀ i, b i = if i < m' ∧ i ∉ R then 1 else 0) (w : ℕ → ℤ × ℤ) (M₀ : ℝ)
    (hw : ∀ z : ℤ × ℤ, (((Finset.range m' \ R).filter (fun i => w i = z)).card : ℝ) ≤ M₀)
    (hw' : ∀ z : ℤ × ℤ, (((Finset.range m' \ R).filter (fun i => w (i + 1) = z)).card : ℝ) ≤ M₀)
    (Z : Finset (ℤ × ℤ)) (hZ : ∀ i, i ≤ m' → w i ∈ Z) (h : ℤ × ℤ → ℝ) (hh : ∀ z, 0 ≤ h z) :
    ∑ i ∈ (Finset.range (m' + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))),
      h (w i) ≤
      2 * (M₀ * ∑ z ∈ Z, h z) := by
  classical
  obtain ⟨-, -, h3⟩ := boundary_cuts m' R hR (fun _ => (0 : ℝ)) (fun _ => 0) b hb
  set I := (Finset.range (m' + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))) with hI
  set S := Finset.range m' \ R with hS
  have hsub : I ⊆ S ∪ S.image (· + 1) := by
    intro i hi
    rcases h3 i hi with ⟨h1, h2⟩ | ⟨h1, h2, h3'⟩
    · exact Finset.mem_union_left _ (by simp [hS, h1, h2])
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨i - 1, ?_, by omega⟩
      simp [hS, h2, h3']
  have hA : ∑ i ∈ S, h (w i) ≤ M₀ * ∑ z ∈ Z, h z := by
    apply sum_le_mul_sum_of_fiber S w Z _ M₀ hw h hh
    intro i hi
    exact hZ i (by simp [hS] at hi; omega)
  have hB : ∑ i ∈ S, h (w (i + 1)) ≤ M₀ * ∑ z ∈ Z, h z := by
    apply sum_le_mul_sum_of_fiber S (fun i => w (i + 1)) Z _ M₀ hw' h hh
    intro i hi
    exact hZ (i + 1) (by simp [hS] at hi; omega)
  have himg : ∑ i ∈ S.image (· + 1), h (w i) = ∑ i ∈ S, h (w (i + 1)) :=
    Finset.sum_image (fun a _ b _ hab => by simpa using hab)
  have hunion := Finset.sum_union_inter (s₁ := S) (s₂ := S.image (· + 1)) (f := fun i => h (w i))
  have hinter : 0 ≤ ∑ i ∈ S ∩ S.image (· + 1), h (w i) := Finset.sum_nonneg (fun _ _ => hh _)
  calc ∑ i ∈ I, h (w i) ≤ ∑ i ∈ S ∪ S.image (· + 1), h (w i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hh _)
    _ ≤ ∑ i ∈ S, h (w i) + ∑ i ∈ S.image (· + 1), h (w i) := by linarith
    _ ≤ 2 * (M₀ * ∑ z ∈ Z, h z) := by rw [himg]; linarith

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
