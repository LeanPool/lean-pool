/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleClockAux

/-!
# Pathwise covariance of the concatenated rule

Source: Part V, Definition 3.2 and Section 3.3. If `z' = (i m) z`, the patch `k` of the shifted
configuration
`ω ∘ edgeShift z'` is the patch `k + i m` of `ω` (`edgeShift_add`), so the occurrence labels of the
shifted road are
`S' k = S (k + i m) - S (i m)` (`label_shift`). Every occurrence coordinate and every clock
parameter lies in a block
`[S' k, S' (k + 1)]`, and on that block the two roads agree up to the translation by `z'`, the label
shift
`S (i m)` and the clock shift `i`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleCovarianceAux

/-- The lattice point of a multiple `a • z` is `a` times the lattice point of `z`. -/
theorem toPlane_zsmul (a : ℤ) (z : ℤ × ℤ) : toPlane (a • z) = (a : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The lattice vector `z'` of the covariance statement is the multiple `(i m) • z`. -/
theorem shift_eq_smul {n : ℕ+} {d : Plane} {m : ℕ} {z : ℤ × ℤ}
    (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d) {i : ℤ} {z' : ℤ × ℤ}
    (hz' : toPlane z' = (n : ℝ) • ((i : ℝ) • d)) : z' = (i * (m : ℤ)) • z := by
  have h : toPlane z' = toPlane ((i * (m : ℤ)) • z) := by
    rw [hz', toPlane_zsmul, smul_comm, ← hzd, smul_smul]
    push_cast
    rw [mul_comm]
  have h0 : (toPlane z') 0 = (toPlane ((i * (m : ℤ)) • z)) 0 := by rw [h]
  have h1 : (toPlane z') 1 = (toPlane ((i * (m : ℤ)) • z)) 1 := by rw [h]
  change (z'.1 : ℝ) = (((i * (m : ℤ)) • z).1 : ℝ) at h0
  change (z'.2 : ℝ) = (((i * (m : ℤ)) • z).2 : ℝ) at h1
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- Two integer sequences with the same increments, shifted by `c`, differ by a constant. -/
theorem label_shift (S S' : ℤ → ℤ) (c : ℤ) (h0 : S' 0 = 0)
    (h : ∀ k : ℤ, S' (k + 1) - S' k = S (k + c + 1) - S (k + c)) :
    ∀ k : ℤ, S' k = S (k + c) - S c := by
  intro k
  induction k using Int.induction_on with
  | zero => simp [h0]
  | succ k ih =>
    have := h k
    have e : k + 1 + c = k + c + 1 := by ring
    rw [e]
    omega
  | pred k ih =>
    have := h (-(k : ℤ) - 1)
    have e1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    have e2 : -(k : ℤ) - 1 + c + 1 = -(k : ℤ) + c := by ring
    rw [e1, e2] at this
    omega

/-- The patch `k` of the shifted configuration is the patch `k + i m` of `ω`. -/
theorem config_shift (ω : Config) (z z' : ℤ × ℤ) (c : ℤ) (hz' : z' = c • z) (k : ℤ) :
    (ω ∘ Bridge.edgeShift z') ∘ Bridge.edgeShift (k • z) = ω ∘ Bridge.edgeShift ((k + c) • z) := by
  funext e
  have h : (k + c) • z = z' + k • z := by rw [add_smul, hz', add_comm]
  change ω (Bridge.edgeShift z' (Bridge.edgeShift (k • z) e)) = ω (Bridge.edgeShift ((k + c) • z) e)
  rw [h, Bridge.edgeShift_add, Equiv.Perm.mul_apply]

/-- Pathwise covariance of the concatenated rule under the period shift. -/
theorem covariance_main (n : ℕ+) (d : Plane)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d)
    (γ : Config → grid.Walk 0 z)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m))
    (ω : Config) (i : ℤ) (z' : ℤ × ℤ) (hz' : toPlane z' = (n : ℝ) • ((i : ℝ) • d)) :
    ∃ k : ℤ, (∀ j : ℤ, (rule ω).val.1 (j + k) = (rule (ω ∘ Bridge.edgeShift z')).val.1 j + z') ∧
      ∀ t : ℝ, (rule ω).val.2 (t + k) = (rule (ω ∘ Bridge.edgeShift z')).val.2 t + i := by
  have hzeq : z' = (i * (m : ℤ)) • z := shift_eq_smul hzd hz'
  set c : ℤ := i * (m : ℤ) with hc_def
  obtain ⟨S, hS0, hSL, hv, hc⟩ := hrule ω
  obtain ⟨S', hS'0, hS'L, hv', hc'⟩ := hrule (ω ∘ Bridge.edgeShift z')
  have hcfg := config_shift ω z z' c hzeq
  -- the lengths of the patches agree
  have hlen : ∀ k : ℤ, (γ ((ω ∘ Bridge.edgeShift z') ∘ Bridge.edgeShift (k • z))).length =
      (γ (ω ∘ Bridge.edgeShift ((k + c) • z))).length := fun k => by rw [hcfg k]
  have hL : ∀ k : ℤ, 1 ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length := fun k =>
    ConcatRuleClockAux.one_le_length hz _
  -- the labels of the shifted road
  have hlab : ∀ k : ℤ, S' k = S (k + c) - S c := by
    refine label_shift S S' c hS'0 fun k => ?_
    rw [hS'L k, hSL (k + c), hlen k]
    ring
  have hS'inc : ∀ k : ℤ, S' k + 1 ≤ S' (k + 1) := fun k => by
    have := hL (k + c)
    rw [hS'L k, hlen k]
    omega
  refine ⟨S c, fun j => ?_, fun t => ?_⟩
  · -- vertices: locate the patch of `j`
    obtain ⟨k, hk1, hk2⟩ := ConcatRuleClockAux.exists_label_Ico S' hS'inc (j : ℝ)
    have hk1' : S' k ≤ j := by exact_mod_cast hk1
    have hk2' : j < S' (k + 1) := by exact_mod_cast hk2
    set j' : ℕ := (j - S' k).toNat with hj'
    have hjj : j = S' k + (j' : ℤ) := by omega
    have hjle : j' ≤ (γ (ω ∘ Bridge.edgeShift ((k + c) • z))).length := by
      have := hS'L k
      rw [hlen k] at this
      omega
    have h1 := hv' k j' (by rw [hlen k]; exact hjle)
    have h2 := hv (k + c) j' hjle
    have hidx : j + S c = S (k + c) + (j' : ℤ) := by rw [hjj, hlab k]; ring
    rw [hidx, h2, hjj, h1, hcfg k, add_smul, hzeq]
    abel
  · -- clock: locate the patch of `t`
    obtain ⟨k, hk1, hk2⟩ := ConcatRuleClockAux.exists_label_Ico S' hS'inc t
    have hSk : (S (k + c) : ℝ) = (S' k : ℝ) + (S c : ℝ) := by
      rw [hlab k]; push_cast; ring
    have hSk1 : (S (k + c + 1) : ℝ) = (S' (k + 1) : ℝ) + (S c : ℝ) := by
      have e : k + 1 + c = k + c + 1 := by ring
      have := hlab (k + 1)
      rw [e] at this
      rw [this]; push_cast; ring
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have e1 := hc' k t hk1 hk2.le
    have e2 := hc (k + c) (t + (S c : ℝ)) (by rw [hSk]; linarith) (by rw [hSk1]; linarith)
    rw [e2, e1, hlen k, hSk]
    have e3 : t + (S c : ℝ) - ((S' k : ℝ) + (S c : ℝ)) = t - (S' k : ℝ) := by ring
    rw [e3]
    have hcm : ((c : ℤ) : ℝ) = (i : ℝ) * (m : ℝ) := by rw [hc_def]; push_cast; ring
    push_cast
    rw [add_div, add_div, hcm]
    field_simp
    ring

end AhlbergHoffman.Strict.Improvement.ConcatRuleCovarianceAux
