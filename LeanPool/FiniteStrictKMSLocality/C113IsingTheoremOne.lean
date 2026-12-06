/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113IsingWidthLower
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalIsingUpper

/-! C113 v0.5 Theorem 1, Eqs. (11)–(14), on the physical spin chain. -/

@[expose] public section

open Filter Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Topology

noncomputable section

namespace C113

/-- Width bounds attainable by any complete strict-KMS jump family with positive centered noise. -/
def physicalNoiseWidths {n : ℕ} (M : JW.SpinMatrix n) : Set ℕ :=
  {k | ∃ q : Type, ∃ e : Fintype q,
    let _ := e
    ∃ (B : JW.SpinMatrix n) (L : q → JW.SpinMatrix n),
      B.IsHermitian ∧ SpinJumpsAtMost k L ∧ StrictPhysicalKMS M B L ∧ 0 < centeredNoiseStrength L}

/-- Width bounds attainable by any complete strict-KMS jump family with full-spin convergence. -/
def physicalPrimitiveWidths {n : ℕ} (M : JW.SpinMatrix n) : Set ℕ :=
  {k | ∃ q : Type, ∃ e : Fintype q,
    let _ := e
    ∃ (B : JW.SpinMatrix n) (L : q → JW.SpinMatrix n),
      B.IsHermitian ∧ SpinJumpsAtMost k L ∧ StrictPhysicalKMS M B L ∧ ConvergesToGibbs M B L}

/-- The sharp attainable widths of the physical positive open Ising chain.
Both minima range over complete GKSL jump families of arbitrary finite cardinality,
including overlapping supports, with no support constraint on the coherent term. -/
theorem physical_ising_sharp_jump_width {n : ℕ} (hn : 2 ≤ n + 1)
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ s, 0 < h s) (hJ : ∀ s, 0 < J s) (hβ : 0 < β) :
    let M := KMSCovariance.gibbsWeight β (JW.physicalHamiltonian h J)
    IsLeast (physicalNoiseWidths M) ((n + 1) / 2 + 1) ∧
      IsLeast (physicalPrimitiveWidths M) ((n + 1) / 2 + 1) := by
  let M := KMSCovariance.gibbsWeight β (JW.physicalHamiltonian h J)
  let k := (n + 1) / 2 + 1
  have hk : k ≤ n + 1 := by dsimp [k]; omega
  have hk' : n + 1 < 2 * k := by dsimp [k]; omega
  have hM : M.PosDef := KMSCovariance.gibbsWeight_posDef β (JW.physicalHamiltonian_hermitian h J)
  obtain ⟨L, B, _, _, _, hL, hLs, hLt, _, _, _, _, hB, _, hK, _, hlim⟩ :=
    JW.exists_physical_ising_primitive_boundary h J β hh hJ hβ hk hk'
  let jumps : PUnit → JW.SpinMatrix (n + 1) := fun _ => L
  have hwidth : SpinJumpsAtMost k jumps := fun _ => ⟨0, by simpa using hk, by simpa using hLs⟩
  have hpos : 0 < centeredNoiseStrength jumps := by
    apply (centeredNoiseStrength_pos_iff jumps).mpr
    exact ⟨PUnit.unit, by simpa [jumps, KMSCovariance.center, hLt] using hL⟩
  have hconverges : ConvergesToGibbs M B jumps := fun Y _ hY => hlim Y hY
  constructor
  · refine ⟨⟨PUnit, inferInstance, B, jumps, hB, hwidth, hK, hpos⟩, ?_⟩
    intro w hwide
    by_contra! hlt
    obtain ⟨q, e, B', L', hB', hW', hK', hN'⟩ := hwide
    let _ := e
    have hc := physical_ising_narrow_jumps_center_zero hh hJ hβ (by omega)
      B' hB' L' hW' hK'
    obtain ⟨i, hi⟩ := (centeredNoiseStrength_pos_iff L').mp hN'
    exact hi (hc i)
  · refine ⟨⟨PUnit, inferInstance, B, jumps, hB, hwidth, hK, hconverges⟩, ?_⟩
    intro w hwide
    by_contra! hlt
    obtain ⟨q, e, B', L', hB', hW', hK', hP'⟩ := hwide
    let _ := e
    have hc := physical_ising_narrow_jumps_center_zero hh hJ hβ (by omega)
      B' hB' L' hW' hK'
    exact strict_kms_trace_centered_jumps_zero_no_common_limit hM L' hc hK' ⟨_, hP'⟩

/-- Equation (12) in the infimum form, with the previous theorem proving attainment. -/
theorem physical_ising_sharp_jump_width_minima {n : ℕ} (hn : 2 ≤ n + 1)
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ s, 0 < h s) (hJ : ∀ s, 0 < J s) (hβ : 0 < β) :
    let M := KMSCovariance.gibbsWeight β (JW.physicalHamiltonian h J)
    sInf (physicalNoiseWidths M) = (n + 1) / 2 + 1 ∧
      sInf (physicalPrimitiveWidths M) = (n + 1) / 2 + 1 := by
  simpa only using (physical_ising_sharp_jump_width hn h J β hh hJ hβ).imp
    IsLeast.csInf_eq IsLeast.csInf_eq

end C113
