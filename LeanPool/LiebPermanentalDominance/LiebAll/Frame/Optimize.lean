/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Frame.Compact
public import LeanPool.LiebPermanentalDominance.LiebAll.Frame.Response
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Existence of the frame multiplier

Maximize on a trace section. On its upper face, moving toward zero
improves the objective since x times its response is bounded by s.
-/

public section

namespace Lieb.Frame
open Matrix Finset Filter Set Topology
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {M r s R : ℝ}

/-- The real diagonal entry of the covariance matrix induced by the given factor and input. -/
@[expose] noncomputable def row (V X : Mat n) (i : Fin n) := (V * X * Vᴴ) i i |>.re

/-- The frame response weights evaluated on the diagonal covariance entries. -/
@[expose] noncomputable def weights (V X : Mat n) (r s : ℝ) (i : Fin n) :=
  response r s (row V X i)

/-- The sum of row potentials penalized by the trace of the input. -/
@[expose] noncomputable def objective (V : Mat n) (r s M : ℝ) (X : Mat n) :=
  (∑ i, potential r s (row V X i)) - M * X.trace.re

theorem row_nonneg (V : Mat n) {X : Mat n} (hX : X.PosSemidef) (i : Fin n) :
    0 ≤ row V X i :=
  (Complex.nonneg_iff.mp ((hX.mul_mul_conjTranspose_same V).diag_nonneg (i := i))).1

theorem row_line (V X Y : Mat n) (i : Fin n) (t : ℝ) :
    row V (X + t • Y) i = row V X i + t * row V Y i := by
  simp only [row, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]

theorem trace_line (X Y : Mat n) (t : ℝ) :
    (X + t • Y).trace.re = X.trace.re + t * Y.trace.re := by
  simp [Matrix.trace_smul]

theorem continuous_objective (V : Mat n) (r M : ℝ) (hs : 0 < s) :
    Continuous (objective V r s M) := by
  have hp : Continuous (potential r s) :=
    continuous_iff_continuousAt.mpr fun x => (potential_deriv r x hs).continuousAt
  unfold objective row
  fun_prop

theorem objective_deriv (V X Y : Mat n) (r M : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => objective V r s M (X + t • Y))
      ((∑ i, weights V X r s i * row V Y i) - M * Y.trace.re) 0 := by
  simp only [objective, row_line, trace_line]
  have hd (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t*y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x)
  refine HasDerivAt.sub (HasDerivAt.fun_sum fun i _ => ?_) ((hd _ _).const_mul _)
  have h := hd (row V X i) (row V Y i)
  simpa [weights, Function.comp_def] using (potential_deriv r _ hs).comp 0 h

theorem direction {V X : Mat n} (hs : 0 < s)
    (hmax : IsMaxOn (objective V r s M) (sectionAt n R) X)
    (Y : Mat n) (hY : ∀ᶠ t : ℝ in 𝓝[>] 0, X + t • Y ∈ sectionAt n R) :
    ∑ i, weights V X r s i * row V Y i ≤ M * Y.trace.re := by
  apply sub_nonpos.mp
  apply nonpos_deriv (objective_deriv V X Y r M hs)
  filter_upwards [hY] with t ht
  simp only [zero_smul, add_zero]
  exact hmax ht

theorem inward {V X : Mat n} (hs : 0 < s) (hX : X ∈ sectionAt n R)
    (hmax : IsMaxOn (objective V r s M) (sectionAt n R) X) :
    M * X.trace.re ≤ ∑ i, weights V X r s i * row V X i := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, X + t • -X ∈ sectionAt n R := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    constructor
    · rw [show X + t • -X = (1-t) • X by rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg]]
      exact hX.1.smul (sub_nonneg.mpr (le_of_lt ht'))
    · rw [trace_line, Matrix.trace_neg, Complex.neg_re]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht)
        (neg_nonpos.mpr (Complex.nonneg_iff.mp hX.1.trace_nonneg).1))).trans hX.2
  have hu := direction hs hmax (-X) h
  simpa [row, sum_neg_distrib] using hu


/-- The uniform weighted row bound on positive semidefinite inputs in terms of their trace. -/
@[expose] def Capped (V : Mat n) (q : Fin n → ℝ) (M : ℝ) : Prop :=
  ∀ Y : Mat n, Y.PosSemidef → ∑ i, q i * row V Y i ≤ M * Y.trace.re

theorem exists_multiplier (V : Mat n) (hM : 0 < M) (hr : r ≤ s) (hs : 0 < s) :
    ∃ X : Mat n, X.PosSemidef ∧ Capped V (weights V X r s) M ∧
      M * X.trace.re = ∑ i, weights V X r s i * row V X i := by
  let R : ℝ := (n*s + 1) / M
  have hR : 0 < R := by unfold R; positivity
  have h0 : (0 : Mat n) ∈ sectionAt n R := ⟨PosSemidef.zero, by simpa using hR.le⟩
  obtain ⟨X,hX,hmax⟩ := (compact_section hR.le).exists_isMaxOn ⟨_,h0⟩
    (continuous_objective V r M hs).continuousOn
  have hi := inward hs hX hmax
  have hint : X.trace.re < R := by
    have hd : ∑ i, weights V X r s i * row V X i ≤ ∑ _ : Fin n, s :=
      sum_le_sum fun i _ => response_cap hr hs _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
    apply (lt_div_iff₀ hM).mpr
    linarith
  have hc : Capped V (weights V X r s) M := by
    intro Y hY
    apply direction hs hmax
    have he : ∀ᶠ t : ℝ in 𝓝 0, X.trace.re + t * Y.trace.re < R :=
      (show Continuous (fun t : ℝ => X.trace.re + t * Y.trace.re) by fun_prop).continuousAt
        |>.eventually (gt_mem_nhds (by simpa using hint))
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨hX.1.add (hY.smul (show 0 ≤ t from le_of_lt ht)),
      by rw [trace_line]; exact le_of_lt ht'⟩
  exact ⟨X,hX.1,hc,le_antisymm hi (hc X hX.1)⟩

end Lieb.Frame
