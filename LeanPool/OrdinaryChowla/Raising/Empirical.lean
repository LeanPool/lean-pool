/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Hull
public import LeanPool.OrdinaryChowla.Erase.Concentration
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Finite approximation of a convex hull by empirical averages

We use a deterministic choice of successive atoms. At each step a weighted
linear functional on the closed hull can be minimized up to the net mesh
by a single member of the net. Summing exponentials of the signed real
and imaginary coordinate discrepancies gives the uniform error bound.
-/

@[expose] public section
noncomputable section
open Finset
open Real (exp log)

namespace Chowla.Raise.Empirical

open Levels

/-- Positions and two binary choices indexing the empirical coordinates. -/
abbrev Axis (h : ℕ) := Fin h × Bool × Bool

variable {h : ℕ} {W : Waves} {a : Word} {D : Finset Word} {η t : ℝ}

/-- Both signs of both real coordinates at every point of a block. -/
def axis (j : Axis h) : Word →L[ℝ] ℝ :=
  let π : Word →L[ℝ] ℂ := ContinuousLinearMap.proj j.1.val
  let g := if j.2.1 then Complex.reCLM.comp π else Complex.imCLM.comp π
  if j.2.2 then g else -g

lemma axis_bound (j : Axis h) (v : Word) : |axis j v| ≤ ‖v j.1.val‖ := by
  rcases j with ⟨i, b, c⟩
  cases b <;> cases c <;> simp [axis, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

lemma norm_le_of_axes {v : Word} {M : ℝ} (hb : ∀ j : Axis h, axis j v ≤ M) (i : Fin h) :
    ‖v i.val‖ ≤ 2 * M := by
  have hr : |(v i.val).re| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i, true, false)), hb (i, true, true)⟩
  have hi : |(v i.val).im| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i, false, false)), hb (i, false, true)⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hr hi).trans_eq (two_mul M).symm)

/-- Approximate minimization of a linear functional over the closed hull. -/
lemma choose_atom (hD : D.Nonempty)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (w : Axis h → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ d ∈ D, (∑ j, w j * axis j (d - a)) ≤ η * ∑ j, w j := by
  let L : Word → ℝ := fun v => ∑ j, w j * axis j v
  obtain ⟨d, hd, hmin⟩ := exists_min_image D L hD
  have hsub : W.atoms ⊆ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro v hv
    obtain ⟨u, hu, hh⟩ := hnet v hv
    have h : L u - L v ≤ η * ∑ j, w j := by
      unfold L
      rw [← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub, ← map_sub, mul_comm η]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((axis_bound j _).trans (hh _ j.1.isLt))) (hw j)
    exact sub_le_iff_le_add.mpr ((hmin u hu).trans (by linarith))
  have hc : Continuous L :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (axis j).continuous
  have hv : Convex ℝ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro x hx y hy b c hb hc hbc
    change L d - _ ≤ L x at hx
    change L d - _ ≤ L y at hy
    change L d - _ ≤ L (b • x + c • y)
    have he : L (b • x + c • y) = b * L x + c * L y := by
      simp only [L, map_add, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    have h₁ := add_le_add (mul_le_mul_of_nonneg_left hx hb) (mul_le_mul_of_nonneg_left hy hc)
    rwa [← add_mul, hbc, one_mul] at h₁
  have hl : L d - η * ∑ j, w j ≤ L a :=
    closedConvexHull_min hsub hv (isClosed_le continuous_const hc) ha
  refine ⟨d, hd, ?_⟩
  simp only [map_sub, mul_sub, sum_sub_distrib]
  exact sub_le_comm.mp hl

/-- Sum of the exponentials of all signed errors. -/
def potential (h : ℕ) (t : ℝ) (v : Word) : ℝ := ∑ j : Axis h, exp (t * axis j v)

lemma step (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1 / 3) (v : Word) :
    ∃ d ∈ D, potential h t (v + (d - a)) ≤ potential h t v * exp (t * η + 9 * t ^ 2) := by
  let w := fun j : Axis h => exp (t * axis j v)
  have hw (j : Axis h) : 0 ≤ w j := (Real.exp_pos _).le
  obtain ⟨d, hd, hlin⟩ := choose_atom hD hnet ha w hw
  have hab (j : Axis h) : |axis j (d - a)| ≤ 3 := by
    refine (axis_bound j _).trans ?_
    rw [Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith [W.bound (hmem d hd) j.1.val, Waves.hull_bound ha j.1.val]
  refine ⟨d, hd, ?_⟩
  calc
    _ ≤ ∑ j, w j * (1 + t * axis j (d - a) + 9 * t ^ 2) := by
      refine sum_le_sum fun j _ => ?_
      rw [map_add, mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Erase.exp_le_quadratic
        (by rwa [abs_of_nonneg ht] : |t| ≤ 1 / 3) (hab j)) (hw j)
    _ = (∑ j, w j) * (1 + 9 * t ^ 2) + t * ∑ j, w j * axis j (d - a) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ (∑ j, w j) * ((t * η + 9 * t ^ 2) + 1) := by
      linarith [mul_le_mul_of_nonneg_left hlin ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sum_nonneg fun j _ => hw j)

lemma empirical (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1 / 3) (n : ℕ) :
    ∃ f : Fin n → D, potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t * η + 9 * t ^ 2)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [potential, Axis]
    linarith
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨d, hd, hstep⟩ := step hD hmem hnet ha ht ht' (∑ i, ((f i).val - a))
    refine ⟨Fin.cons (α := fun _ => D) ⟨d, hd⟩ f, ?_⟩
    rw [Fin.sum_univ_succ, add_comm]
    refine hstep.trans ((mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul]

end Chowla.Raise.Empirical
