/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePathAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparseListCount

/-!
# Helpers for `sparse_path`: the assembly

With the constant `C₀` of `sparse_list_count`, the sum over the `q` classes of the union
bound of `SparsePathAux` gives the list version with the constant `3 q C₀`; the walk version
follows because the support of a walk of length at most `L` is a list of travel at most `L`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.SparsePathAux

/-- The statement of `sparse_path`, proved from `sparse_list_count`. -/
theorem sparse_path_aux.{v} (q : ℕ+) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (A : ℤ × ℤ → Set Ω), (∀ z, MeasurableSet (A z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepSet (fun z : {z : ℤ × ℤ // col z = r} => A z) P) →
        ∀ p : ℝ, (∀ z, P (A z) ≤ ENNReal.ofReal p) →
          (∀ L : ℕ,
            ∫⁻ ω, ⨆ (y : ℤ × ℤ) (γ : AhlbergHoffman.grid.Walk 0 y) (_ : γ.length ≤ L),
                ∑ z ∈ γ.support.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω ∂P ≤
              ENNReal.ofReal (C * ((L : ℝ) + 1) * Real.sqrt p)) ∧
          (∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l
                  ((0, 0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1) * Real.sqrt p)) := by
  obtain ⟨C₀, hC₀, hcount⟩ := AhlbergHoffman.Strict.Improvement.sparse_list_count
  refine ⟨3 * (q : ℕ) * C₀, by positivity, ?_⟩
  intro Ω _ P _ A hA col hind p hp
  -- reduce to `0 ≤ p`
  obtain ⟨p', hp'0, hp', hsq⟩ : ∃ p' : ℝ, 0 ≤ p' ∧ (∀ z, P (A z) ≤ ENNReal.ofReal p') ∧
      Real.sqrt p' = Real.sqrt p := by
    by_cases h : 0 ≤ p
    · exact ⟨p, h, hp, rfl⟩
    · have h' : p ≤ 0 := (not_le.mp h).le
      refine ⟨0, le_rfl, fun z => ?_, ?_⟩
      · simpa [ENNReal.ofReal_of_nonpos h'] using hp z
      · rw [Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h']
  have hlist : ∀ R : ℕ,
      ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
          (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l
            ((0, 0) :: l)).sum ≤ (R : ℤ)),
          ∑ z ∈ l.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω ∂P ≤
        ENNReal.ofReal (3 * (q : ℕ) * C₀ * ((R : ℝ) + 1) * Real.sqrt p) := by
    intro R
    calc _ ≤ ∫⁻ ω, dom A col R ⌊2 * (C₀ * ((R : ℝ) + 1) * Real.sqrt p')⌋₊ ω ∂P :=
          lintegral_mono fun ω =>
            iSup₂_le fun l hl => pointwise_le A col R _ ω l hl
      _ ≤ ENNReal.ofReal (3 * (q : ℕ) * (C₀ * ((R : ℝ) + 1) * Real.sqrt p')) :=
          lintegral_dom_le P A hA col hind hp'0 hp' hC₀ hcount R
      _ = _ := by
          rw [hsq]
          congr 1
          ring
  refine ⟨fun L => ?_, hlist⟩
  calc _ ≤ ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
          (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l
            ((0, 0) :: l)).sum ≤ (L : ℤ)),
          ∑ z ∈ l.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
        refine lintegral_mono fun ω => ?_
        refine iSup_le fun y => iSup_le fun γ => iSup_le fun hγ => ?_
        refine le_iSup_of_le γ.support (le_iSup_of_le ?_ le_rfl)
        have h1 : travel (0, 0) γ.support = dist1 0 (0, 0) + γ.length := travel_support γ _
        have h2 : dist1 0 (0, 0) = 0 := dist1_self _
        have h3 : (γ.length : ℤ) ≤ L := by exact_mod_cast hγ
        change travel (0, 0) γ.support ≤ (L : ℤ)
        omega
    _ ≤ _ := hlist L

end AhlbergHoffman.Strict.Improvement.SparsePathAux
