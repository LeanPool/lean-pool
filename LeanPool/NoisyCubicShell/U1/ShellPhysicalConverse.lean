/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ShellConverse

/-! # Shell Physical Converse -/

@[expose] public section

namespace U1.Chi
open Finset Filter
open scoped Topology
noncomputable section

variable {H : Type*} [Fintype H]

/-- The full finite physical joint mass, retaining a correlated thermal-pattern variable. -/
def cubeJoint (r : ℕ) (μ : H → ℝ) (d : ℝ) (h : H → CubeSites r → Bool) (z : H → Bool) :=
  let v := cubeLabel r
  let L := fun i => encode (basisCoord v 1 (labelV v 1 i))
  let c := encode (basisCoord v 1 (centerV v 1))
  withHeat μ (fun τ => target d L c (h τ) (z τ))

/--
Joint reference law with the same heat distribution and uniform independent target and word.
-/
def cubeJointReference (r : ℕ) (μ : H → ℝ) :=
  withHeat μ (fun (_ : H) (_ : (CubeSites r → Bool) × Bool) => fair (CubeSites r) / 2)

/-- Marginalized physical joint mass for a specified target bit and observed shell word. -/
def cubeTargetAtom (r : ℕ) (μ : H → ℝ) (d : ℝ) (h : H → CubeSites r → Bool) (z : H → Bool)
    (b : Bool) : (CubeSites r → Bool) → ℝ :=
  let v := cubeLabel r
  let L := fun i => encode (basisCoord v 1 (labelV v 1 i))
  let c := encode (basisCoord v 1 (centerV v 1))
  averaged μ (fun τ y => target d L c (h τ) (z τ) (y, b))

/-- Physical Bayes risk from the shell alone, with the thermal variables hidden. -/
def cubeRisk (r : ℕ) (μ : H → ℝ) (d : ℝ) (h : H → CubeSites r → Bool) (z : H → Bool) : ℝ :=
  let p := cubeTargetAtom r μ d h z false
  let n := cubeTargetAtom r μ d h z true
  1 - success p n (mapRule p n)

theorem cubeJoint_eq (r : ℕ) (μ : H → ℝ) (hm : Valid μ) (d : ℝ) (hd : |d| ≤ 1)
    (h : H → CubeSites r → Bool) (z : H → Bool) :
    pearson (cubeJoint r μ d h z) (cubeJointReference r μ) =
      cubeW r 0 (d ^ 2) + cubeW r 1 (d ^ 2) :=
  (cubic_shell_eq3 r μ hm d hd h z).2

theorem cubeRisk_target_bound (r : ℕ) (μ : H → ℝ) (hm : Valid μ) (d : ℝ)
    (h : H → CubeSites r → Bool) (z : H → Bool) :
    1 / 2 - cubeRisk r μ d h z ≤ Real.sqrt (cubeW r 1 (d ^ 2)) / 2 :=
  by
  have hb := cubic_shell_bayes r μ hm d h z
  dsimp only [cubeRisk]
  have hb' :
    success (cubeTargetAtom r μ d h z false) (cubeTargetAtom r μ d h z true)
          (mapRule (cubeTargetAtom r μ d h z false) (cubeTargetAtom r μ d h z true)) -
        1 / 2 ≤
      Real.sqrt (cubeW r 1 (d ^ 2)) / 2 :=
    hb
  linarith only [hb']

theorem cubeRisk_advantage_nonneg (r : ℕ) (μ : H → ℝ) (hm : Valid μ) (d : ℝ)
    (h : H → CubeSites r → Bool) (z : H → Bool) : 0 ≤ 1 / 2 - cubeRisk r μ d h z :=
  by
  have hn : ∑ y, (cubeTargetAtom r μ d h z false y + cubeTargetAtom r μ d h z true y) = 1 :=
    by
    simp only [cubeTargetAtom, averaged, ← sum_add_distrib, ← mul_add, target_split]
    rw [sum_comm]
    simp only [← mul_sum, shell_total, mul_one, hm.2]
  have hh :=
    signed_mass_advantage (cubeTargetAtom r μ d h z false) (cubeTargetAtom r μ d h z true) hn
  have hnon :
    0 ≤ (∑ y, |cubeTargetAtom r μ d h z false y - cubeTargetAtom r μ d h z true y|) / 2 :=
    div_nonneg (sum_nonneg fun y _ => abs_nonneg _) (by norm_num)
  unfold cubeRisk
  dsimp only
  linarith

/-- Explicit weak-channel advantage bound for the physical shell, assuming the stated
nonzero-label relation-count inequality. The estimate holds for any finite joint heat law. -/
theorem cubeRisk_inverse_side (r : ℕ) (μ : H → ℝ) (hm : Valid μ) (d : ℝ)
    (h : H → CubeSites r → Bool) (z : H → Bool) {a₀ : ℝ} (ha : biasScale r (d ^ 2) ≤ a₀)
    (ha₁ : a₀ < 1)
    (hcount :
      ∀ k : ℕ,
        0 < k →
          (relationCount (cubeLabel r) 1 k : ℝ) ≤
            (16 * k / sideLength r) * (192 * Real.exp 1 * sideLength r) ^ k) :
    0 ≤ 1 / 2 - cubeRisk r μ d h z ∧
      1 / 2 - cubeRisk r μ d h z ≤ Real.sqrt (16 / sideLength r * (a₀ / (1 - a₀) ^ 2)) / 2 :=
  by
  exact
    ⟨cubeRisk_advantage_nonneg r μ hm d h z,
      (cubeRisk_target_bound r μ hm d h z).trans
        (div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (cubeW_marked_le r 1 (sq_nonneg _) ha ha₁ hcount))
          (by norm_num))⟩

/-- Thm. 1(1) joint smoothing on the actual shell, with both analytic counting inputs
displayed separately. Each radius may use a different joint finite heat distribution. -/
theorem cubeJoint_weak_bias_tendsto {H : ℕ → Type*} [∀ r, Fintype (H r)] (μ : ∀ r, H r → ℝ)
    (hm : ∀ r, Valid (μ r)) (d : ℕ → ℝ) (hd : ∀ᶠ r in atTop, |d r| ≤ 1)
    (h : ∀ r, H r → CubeSites r → Bool) (z : ∀ r, H r → Bool) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₁ : a₀ < 1) (ha : ∀ᶠ r in atTop, biasScale r (d r ^ 2) ≤ a₀)
    (hzero :
      ∀ᶠ r in atTop,
        ∀ k : ℕ,
          0 < k →
            (relationCount (cubeLabel r) 0 k : ℝ) ≤ (192 * Real.exp 1 * sideLength r) ^ k)
    (hcount :
      ∀ᶠ r in atTop,
        ∀ k : ℕ,
          0 < k →
            (relationCount (cubeLabel r) 1 k : ℝ) ≤
              (16 * k / sideLength r) * (192 * Real.exp 1 * sideLength r) ^ k)
    (hfixed : ∀ j, Tendsto (fun r => weightedCount (cubeLabel r) 0 (d r ^ 2) j) atTop (𝓝 0)) :
    Tendsto
      (fun r => pearson (cubeJoint r (μ r) (d r) (h r) (z r)) (cubeJointReference r (μ r)))
      atTop (𝓝 0) :=
  by
  have hb : ∀ᶠ r in atTop, 0 ≤ d r ^ 2 ∧ biasScale r (d r ^ 2) ≤ a₀ :=
    ha.mono fun r hw => ⟨sq_nonneg (d r), hw⟩
  have h0 := cubeW_zero_tendsto (fun r => d r ^ 2) ha₀ ha₁ hb hzero hfixed
  have h1 := cubeW_marked_tendsto (fun r => d r ^ 2) 1 ha₁ hb hcount
  rw [← zero_add (0 : ℝ)]
  apply (h0.add h1).congr'
  exact hd.mono fun r he => (cubeJoint_eq r (μ r) (hm r) (d r) he (h r) (z r)).symm

end
end U1.Chi
