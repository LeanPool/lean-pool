/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Orientation of a regular plane level arc, including its endpoints

Source: expansion of §2.2, line 205, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G01E_OrientedLevelArc`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set

/-- A level arc whose horizontal velocity and vertical normal have opposite signs
is regular and positively oriented by the quarter-turn of its gradient.

Source: §2.2, line 205. Differentiate the constant composite on `[a,b]`.
Unique differentiability of a nondegenerate closed interval gives the same
zero derivative at both endpoints. Write the resulting linear relation in the
coordinate basis and solve it with positive multiplier `-x'/∂yF`. -/
theorem orientedLevelArc (F : ℝ × ℝ → ℝ) (e : ℝ → ℝ × ℝ)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hF : DifferentiableAt ℝ F (e t)) (he : DifferentiableAt ℝ e t)
    (hzero : ∀ u ∈ Icc a b, F (e u) = 0)
    (hsign : (deriv e t).1 * fderiv ℝ F (e t) (0, 1) < 0) :
    deriv e t ≠ 0 ∧ ∃ d : ℝ, 0 < d ∧
      deriv e t = d • (-fderiv ℝ F (e t) (0, 1), fderiv ℝ F (e t) (1, 0)) := by
  let L := fderiv ℝ F (e t)
  let v := deriv e t
  have hz : L v = 0 := by
    have hc := (hF.hasFDerivAt.comp_hasDerivAt t he.hasDerivAt).hasDerivWithinAt
      (s := Icc a b)
    have hconst : HasDerivWithinAt (fun u ↦ F (e u)) 0 (Icc a b) t :=
      (hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr_of_mem hzero ht
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hc hconst
  have hlin : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
    calc
      L v = L (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg L (by ext <;> simp)
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have hv : v.1 ≠ 0 := by
    intro h
    change v.1 * L (0, 1) < 0 at hsign
    rw [h, zero_mul] at hsign
    exact (lt_irrefl 0) hsign
  have hL : L (0, 1) ≠ 0 := by
    intro h
    change v.1 * L (0, 1) < 0 at hsign
    rw [h, mul_zero] at hsign
    exact (lt_irrefl 0) hsign
  refine ⟨fun h ↦ hv (congrArg Prod.fst h), -v.1 / L (0, 1), ?_, ?_⟩
  · rcases mul_neg_iff.mp hsign with h | h
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h.1) h.2
    · exact div_pos (neg_pos.mpr h.1) h.2
  · change v = (-v.1 / L (0, 1)) • (-L (0, 1), L (1, 0))
    apply Prod.ext <;> simp only [Prod.smul_mk, smul_eq_mul]
    · field_simp
    · rw [hlin] at hz
      apply (mul_left_inj' hL).mp
      field_simp
      nlinarith

end Hilbert16
