/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173StoppedGridBounds
public import LeanPool.C173.C173Call37ReplacementCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Native projected increment replacement without a noise-energy lemma

Candidate for a fixed continuous reference trajectory. The scalar path and
force are instantiated by a site or a difference of two sites.
-/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped NNReal Topology Interval

namespace C173.Call37

/-- The weighted physical square correction tends to zero pathwise, for
any initial segment of each grid. The state increment, not the noise
increment, supplies the vanishing maximum. -/
theorem projected_grid_square_error_tendsto {J : Type*} {l : Filter J}
    {x f : ℝ → ℝ} {τ : ℝ} (_hτ : 0 ≤ τ)
    (hx : ContinuousOn x (Icc 0 τ)) (hf : ContinuousOn f (Icc 0 τ))
    {n k : J → ℕ} {t : J → ℕ → ℝ≥0} {δ : J → ℝ}
    (hk : ∀ a, k a ≤ n a) (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - (t a j : ℝ) ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0)) (b : J → ℕ → ℝ)
    (hb : ∀ a j, j < k a → b a j =
      (x (t a (j + 1)) - x (t a j)) + ∫ s in (t a j : ℝ)..(t a (j + 1) : ℝ), f s) :
    Tendsto (fun a ↦ ∑ j ∈ range (k a),
      ((x (t a (j+1))-x (t a j))^2 - (b a j)^2)) l (𝓝 0) := by
  obtain ⟨M₀,hM₀⟩ := isCompact_Icc.bddAbove_image hf.norm
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  let D (a : J) : ℝ := C173.gridMaxIncrement x (t a) (n a)
  have hD : Tendsto D l (𝓝 0) := C173.gridMax_increment_tendsto hx ht hend hm hlim
  let B (a : J) := (2*D a + M*δ a)*M
  have hBT : Tendsto (fun a ↦ B a*τ) l (𝓝 0) := by
    simpa only [B,mul_zero,zero_mul,add_zero] using
      ((((tendsto_const_nhds (x := (2:ℝ))).mul hD).add
        ((tendsto_const_nhds (x := M)).mul hlim)).mul
        (tendsto_const_nhds (x := M))).mul (tendsto_const_nhds (x := τ))
  apply squeeze_zero_norm' _ hBT
  apply Eventually.of_forall
  intro a
  have hB : 0 ≤ B a := by
    exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))
      (mul_nonneg hM (hδ a))) hM
  refine (norm_sum_le (range (k a))
    (fun j ↦ (x (t a (j+1))-x (t a j))^2 - (b a j)^2)).trans ?_
  calc
    _ ≤ ∑ j ∈ range (k a), B a * ((t a (j+1) : ℝ)-(t a j : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hjk := mem_range.1 hj
      have hjn := hjk.trans_le (hk a)
      let h := (t a (j+1) : ℝ)-(t a j : ℝ)
      let d := x (t a (j+1))-x (t a j)
      let F := ∫ s in (t a j : ℝ)..(t a (j+1) : ℝ), f s
      have hstep : (t a j : ℝ) ≤ t a (j+1) := by exact_mod_cast ht a (Nat.le_succ j)
      have hh : 0 ≤ h := sub_nonneg.mpr hstep
      have hEnd : (t a (j+1) : ℝ) ≤ τ := by
        rw [← hend a]; exact_mod_cast ht a hjn
      have hF : |F| ≤ M*h := by
        have h' := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := f) (a := (t a j : ℝ)) (b := (t a (j+1) : ℝ)) (C := M)
          (fun s hs ↦ by
            rw [uIoc_of_le hstep] at hs
            exact (hM₀ ⟨s,⟨(t a j).coe_nonneg.trans hs.1.le,hs.2.trans hEnd⟩,rfl⟩).trans
              (le_max_left _ _))
        simpa only [F,Real.norm_eq_abs,abs_of_nonneg hh,h] using h'
      have hd : |d| ≤ D a := by
        have hsup := Finset.le_sup
          (f := fun j => Real.toNNReal |x (t a (j+1))-x (t a j)|)
          (mem_range.mpr hjn)
        have hf' := NNReal.coe_le_coe.mpr hsup
        rw [Real.coe_toNNReal _ (abs_nonneg _)] at hf'
        exact hf'
      have hp := physical_square_two_sided d F (b a j) (D a) M h (δ a)
        (hb a j hjk) hM hh (hm a j hjn)
        (abs_le.mp hd).1 (abs_le.mp hd).2 (abs_le.mp hF).1 (abs_le.mp hF).2
      change ‖d^2-(b a j)^2‖ ≤ B a*h
      rw [Real.norm_eq_abs,abs_le]
      simpa only [B,mul_assoc] using hp
    _ = B a * (t a (k a) : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (t a j : ℝ)), h0, sub_zero]
    _ ≤ B a*τ := mul_le_mul_of_nonneg_left
      (by rw [← hend a]; exact_mod_cast ht a (hk a)) hB

end C173.Call37
