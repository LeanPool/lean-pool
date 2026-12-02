/-
Copyright (c) 2026 Sirui Lu and QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Tactic.TypeStar

/-!
# Wolf's subperipheral spectral modulus and maximal Jordan dimension

For a finite-dimensional complex endomorphism `T`, Wolf denotes by `μ` the
largest modulus of an eigenvalue in the open unit disc, and by `d_μ` the
largest Jordan-block dimension (equivalently, `maxGenEigenspaceIndex`) among
subperipheral eigenvalues of modulus `μ`.  This file gives both quantities
shared definitions using `Module.End.HasEigenvalue` and
`Module.End.maxGenEigenspaceIndex`.

The empty case is totalized by `μ = 0` and `d_μ = 0`.  When the subperipheral
spectrum is nonempty, finiteness shows that both extrema are attained, with
`μ < 1` and `1 ≤ d_μ`.  Notice that `μ = 0` does *not* imply that this
spectrum is empty: it may consist only of the zero eigenvalue, in which case
`d_μ = T.maxGenEigenspaceIndex 0 ≥ 1`.

Source: Wolf (2012), Chapter 8, Theorem "Asymptotic convergence I",
local source `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines
1225--1228.
-/

@[expose] public section

noncomputable section

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Wolf's **subperipheral spectrum**: eigenvalues in the open unit disc. -/
def subperipheralSpectrum (T : Module.End ℂ V) : Set ℂ :=
  {z | T.HasEigenvalue z ∧ ‖z‖ < 1}

/-- Wolf's `μ`: the largest modulus of a subperipheral eigenvalue.

The supremum is `0` when the subperipheral spectrum is empty. -/
def subperipheralModulus (T : Module.End ℂ V) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖z‖) '' T.subperipheralSpectrum)

/-- The convention for an empty subperipheral spectrum is `μ = 0`. -/
theorem subperipheralModulus_eq_zero_of_empty (T : Module.End ℂ V)
    (hT : T.subperipheralSpectrum = ∅) : T.subperipheralModulus = 0 := by
  simp [subperipheralModulus, hT]

variable [FiniteDimensional ℂ V]

/-- The subperipheral spectrum of a finite-dimensional endomorphism is finite. -/
theorem subperipheralSpectrum_finite (T : Module.End ℂ V) :
    T.subperipheralSpectrum.Finite := by
  apply T.finite_hasEigenvalue.subset
  intro z hz
  exact hz.1

/-- Spectral form of Wolf's definition in finite dimension. -/
theorem mem_subperipheralSpectrum_iff_mem_spectrum (T : Module.End ℂ V) {z : ℂ} :
    z ∈ T.subperipheralSpectrum ↔ z ∈ spectrum ℂ T ∧ ‖z‖ < 1 := by
  simp only [subperipheralSpectrum, Set.mem_ofPred_eq,
    Module.End.hasEigenvalue_iff_mem_spectrum]

/-- When the subperipheral spectrum is nonempty, some eigenvalue realizes
Wolf's largest modulus `μ`. -/
theorem exists_norm_eq_subperipheralModulus (T : Module.End ℂ V)
    (hT : T.subperipheralSpectrum.Nonempty) :
    ∃ z ∈ T.subperipheralSpectrum, ‖z‖ = T.subperipheralModulus := by
  have hfinite : ((fun z : ℂ ↦ ‖z‖) '' T.subperipheralSpectrum).Finite :=
    T.subperipheralSpectrum_finite.image _
  have hnonempty : ((fun z : ℂ ↦ ‖z‖) '' T.subperipheralSpectrum).Nonempty :=
    hT.image _
  have hmem := hnonempty.csSup_mem hfinite
  rcases hmem with ⟨z, hz, hnorm⟩
  exact ⟨z, hz, hnorm⟩

/-- Every subperipheral eigenvalue has modulus at most Wolf's `μ`. -/
theorem norm_le_subperipheralModulus (T : Module.End ℂ V) {z : ℂ}
    (hz : z ∈ T.subperipheralSpectrum) : ‖z‖ ≤ T.subperipheralModulus := by
  apply le_csSup
  · exact (T.subperipheralSpectrum_finite.image _).bddAbove
  · exact ⟨z, hz, rfl⟩

/-- Wolf's `μ` is nonnegative, including under the empty-set convention. -/
theorem subperipheralModulus_nonneg (T : Module.End ℂ V) :
    0 ≤ T.subperipheralModulus := by
  by_cases hT : T.subperipheralSpectrum.Nonempty
  · obtain ⟨z, hz, hnorm⟩ := T.exists_norm_eq_subperipheralModulus hT
    rw [← hnorm]
    exact norm_nonneg z
  · rw [T.subperipheralModulus_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hT)]

/-- If there is a subperipheral eigenvalue, Wolf's `μ` remains strictly
inside the unit disc. -/
theorem subperipheralModulus_lt_one (T : Module.End ℂ V)
    (hT : T.subperipheralSpectrum.Nonempty) : T.subperipheralModulus < 1 := by
  rw [subperipheralModulus,
    (T.subperipheralSpectrum_finite.image _).csSup_lt_iff (hT.image _)]
  intro r hr
  rcases hr with ⟨z, hz, rfl⟩
  exact hz.2

/-- Wolf's subperipheral modulus is at most one, including when the
subperipheral spectrum is empty and the convention gives `μ = 0`. -/
theorem subperipheralModulus_le_one (T : Module.End ℂ V) :
    T.subperipheralModulus ≤ 1 := by
  by_cases hT : T.subperipheralSpectrum.Nonempty
  · exact (T.subperipheralModulus_lt_one hT).le
  · rw [T.subperipheralModulus_eq_zero_of_empty
      (Set.not_nonempty_iff_eq_empty.mp hT)]
    exact zero_le_one

/-- Exact qualification of the `μ = 0` case: the subperipheral spectrum is
empty or contains only the zero eigenvalue. -/
theorem subperipheralModulus_eq_zero_iff (T : Module.End ℂ V) :
    T.subperipheralModulus = 0 ↔ ∀ z ∈ T.subperipheralSpectrum, z = 0 := by
  constructor
  · intro hμ z hz
    have hle := T.norm_le_subperipheralModulus hz
    rw [hμ] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg z))
  · intro hzero
    by_cases hT : T.subperipheralSpectrum.Nonempty
    · obtain ⟨z, hz, hnorm⟩ := T.exists_norm_eq_subperipheralModulus hT
      rw [← hnorm, hzero z hz, norm_zero]
    · exact T.subperipheralModulus_eq_zero_of_empty
        (Set.not_nonempty_iff_eq_empty.mp hT)

omit [FiniteDimensional ℂ V] in
/-- Strict positivity of `μ` implies that the subperipheral spectrum is
nonempty. -/
theorem subperipheralSpectrum_nonempty_of_subperipheralModulus_pos
    (T : Module.End ℂ V) (hμ : 0 < T.subperipheralModulus) :
    T.subperipheralSpectrum.Nonempty := by
  by_contra hempty
  rw [T.subperipheralModulus_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hempty)] at hμ
  exact lt_irrefl 0 hμ

/-! ### Wolf's `d_μ`: largest Jordan-block dimension at modulus `μ` -/

/-- Wolf's `d_μ`: the largest generalized-eigenspace index (equivalently, the
largest Jordan-block dimension) among subperipheral eigenvalues of modulus
`T.subperipheralModulus`.

Totalized by `0` when the subperipheral spectrum is empty.
Source: Wolf (2012), Chapter 8, Theorem "Asymptotic convergence I", local
source `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 1227--1228. -/
def subperipheralMaxJordanDim (T : Module.End ℂ V) : ℕ :=
  sSup ((fun z : ℂ ↦ T.maxGenEigenspaceIndex z) ''
    {z | z ∈ T.subperipheralSpectrum ∧ ‖z‖ = T.subperipheralModulus})

omit [FiniteDimensional ℂ V] in
/-- The convention for an empty subperipheral spectrum is `d_μ = 0`. -/
theorem subperipheralMaxJordanDim_eq_zero_of_empty (T : Module.End ℂ V)
    (hT : T.subperipheralSpectrum = ∅) : T.subperipheralMaxJordanDim = 0 := by
  have hempty : {z | z ∈ T.subperipheralSpectrum ∧ ‖z‖ = T.subperipheralModulus} = ∅ := by
    ext z
    simp [hT]
  simp [subperipheralMaxJordanDim, hempty]

/-- When the subperipheral spectrum is nonempty, some subperipheral eigenvalue
of modulus `μ` attains Wolf's `d_μ`. -/
theorem exists_mem_subperipheralSpectrum_maxGenEigenspaceIndex_eq
    (T : Module.End ℂ V) (hT : T.subperipheralSpectrum.Nonempty) :
    ∃ z ∈ T.subperipheralSpectrum, ‖z‖ = T.subperipheralModulus ∧
      T.maxGenEigenspaceIndex z = T.subperipheralMaxJordanDim := by
  let S : Set ℂ := {z | z ∈ T.subperipheralSpectrum ∧ ‖z‖ = T.subperipheralModulus}
  have hS_fin : S.Finite := T.subperipheralSpectrum_finite.subset fun _ h ↦ h.1
  have hS_ne : S.Nonempty := by
    obtain ⟨z, hz, hnorm⟩ := T.exists_norm_eq_subperipheralModulus hT
    exact ⟨z, hz, hnorm⟩
  have hmem := (hS_ne.image (fun z : ℂ ↦ T.maxGenEigenspaceIndex z)).csSup_mem (hS_fin.image _)
  rcases hmem with ⟨z, ⟨hz, hnorm⟩, hidx⟩
  exact ⟨z, hz, hnorm, hidx⟩

/-- Every subperipheral eigenvalue of modulus `μ` has generalized-eigenspace
index at most `d_μ`. -/
theorem maxGenEigenspaceIndex_le_subperipheralMaxJordanDim (T : Module.End ℂ V) {z : ℂ}
    (hz : z ∈ T.subperipheralSpectrum) (hnorm : ‖z‖ = T.subperipheralModulus) :
    T.maxGenEigenspaceIndex z ≤ T.subperipheralMaxJordanDim := by
  let S : Set ℂ := {w | w ∈ T.subperipheralSpectrum ∧ ‖w‖ = T.subperipheralModulus}
  have hS_fin : S.Finite := T.subperipheralSpectrum_finite.subset fun _ h ↦ h.1
  exact le_csSup (hS_fin.image _).bddAbove ⟨z, ⟨hz, hnorm⟩, rfl⟩

/-- Whenever the subperipheral spectrum is nonempty, Wolf's `d_μ` is at least
one. -/
theorem one_le_subperipheralMaxJordanDim (T : Module.End ℂ V)
    (hT : T.subperipheralSpectrum.Nonempty) : 1 ≤ T.subperipheralMaxJordanDim := by
  obtain ⟨z, hz, -, hidx⟩ := T.exists_mem_subperipheralSpectrum_maxGenEigenspaceIndex_eq hT
  rw [← hidx]
  by_contra hlt
  have h0 : T.maxGenEigenspaceIndex z = 0 := by omega
  have hmax : T.maxGenEigenspace z = ⊥ := by
    rw [T.maxGenEigenspace_eq z, h0]
    simp
  have hbot : T.eigenspace z = ⊥ :=
    le_bot_iff.mp (hmax ▸ Module.End.eigenspace_le_maxGenEigenspace)
  exact hz.1 hbot

end Module.End
