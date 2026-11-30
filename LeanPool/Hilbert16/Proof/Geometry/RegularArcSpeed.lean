/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Smooth speed on a regular planar arc

Source: the tangent-speed argument in §2.2, lines 205–213 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G05_RegularArcSpeed`.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Topology
namespace Hilbert16

/-- A smooth field positively tangent to a regular arc has a C¹ scalar speed near
the closed parameter interval. Take the Euclidean scalar product with the tangent,
divide by its squared length, and restrict to the open set where the tangent is nonzero.
Finite-order smoothness is local, so the original total curve is C² on an open
neighborhood of the interval. The quotient recovers every prescribed tangent multiple,
including zero at the endpoints. -/
theorem regularArcSpeed (c : ℝ → ℝ × ℝ) (V : (ℝ × ℝ) → ℝ × ℝ)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c r)
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, deriv c r ≠ 0)
    (hV : ContDiff ℝ 1 V) (hzero : V (c 0) = 0) (hone : V (c 1) = 0)
    (htan : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ b : ℝ, 0 < b ∧ V (c r) = b • deriv c r) :
    ∃ (a : ℝ → ℝ) (Uc Ua : Set ℝ),
      IsOpen Uc ∧ IsOpen Ua ∧ Icc (0 : ℝ) 1 ⊆ Uc ∧ Icc (0 : ℝ) 1 ⊆ Ua ∧
      ContDiffOn ℝ 2 c Uc ∧ ContDiffOn ℝ 1 a Ua ∧
      a 0 = 0 ∧ a 1 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < a r) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, V (c r) = a r • deriv c r) := by
  let Uc := {r | ContDiffAt ℝ 2 c r}
  have hUc : IsOpen Uc := isOpen_iff_mem_nhds.mpr fun r hr ↦
    (show ContDiffAt ℝ 2 c r from hr).eventually (by simp)
  have hcU : ContDiffOn ℝ 2 c Uc := fun r hr ↦ (show ContDiffAt ℝ 2 c r from hr).contDiffWithinAt
  have hd : ContDiffOn ℝ 1 (deriv c) Uc := hcU.deriv_of_isOpen hUc (by norm_num)
  let Ua := Uc ∩ (deriv c) ⁻¹' ({0}ᶜ)
  have hUa : IsOpen Ua := hd.continuousOn.isOpen_inter_preimage hUc isOpen_compl_singleton
  have hsub : Icc (0 : ℝ) 1 ⊆ Ua := fun r hr ↦ ⟨hc r hr, hreg r hr⟩
  let a := fun r ↦ ((V (c r)).1 * (deriv c r).1 + (V (c r)).2 * (deriv c r).2) /
    ((deriv c r).1 ^ 2 + (deriv c r).2 ^ 2)
  have hden (r : ℝ) (hr : r ∈ Ua) : (deriv c r).1 ^ 2 + (deriv c r).2 ^ 2 ≠ 0 := by
    intro hz
    have hx : (deriv c r).1 = 0 := by nlinarith [sq_nonneg (deriv c r).2]
    have hy : (deriv c r).2 = 0 := by nlinarith [sq_nonneg (deriv c r).1]
    exact hr.2 (Prod.ext hx hy)
  have hv : ContDiffOn ℝ 1 (fun r ↦ V (c r)) Ua :=
    hV.comp_contDiffOn ((hcU.of_le (by norm_num)).mono inter_subset_left)
  have hdU := hd.mono (show Ua ⊆ Uc from inter_subset_left)
  have ha : ContDiffOn ℝ 1 a Ua :=
    ((hv.fst.mul hdU.fst).add (hv.snd.mul hdU.snd)).div
      ((hdU.fst.pow 2).add (hdU.snd.pow 2)) hden
  have heq (r b : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hb : V (c r) = b • deriv c r) :
      a r = b := by
    dsimp [a]
    rw [hb]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    apply (div_eq_iff (hden r (hsub hr))).mpr
    ring
  have ha0 := heq 0 0 (by norm_num) (by simpa using hzero)
  have ha1 := heq 1 0 (by norm_num) (by simpa using hone)
  refine ⟨a, Uc, Ua, hUc, hUa, hc, hsub, hcU, ha, ha0, ha1, ?_, ?_⟩
  · intro r hr
    obtain ⟨b, hb, hbt⟩ := htan r hr
    rwa [heq r b ⟨hr.1.le, hr.2.le⟩ hbt]
  · intro r hr
    by_cases h0 : r = 0
    · subst r
      simp [ha0, hzero]
    by_cases h1 : r = 1
    · subst r
      simp [ha1, hone]
    obtain ⟨b, _, hbt⟩ := htan r ⟨lt_of_le_of_ne hr.1 (Ne.symm h0),
      lt_of_le_of_ne hr.2 h1⟩
    rwa [heq r b hr hbt]

end Hilbert16
