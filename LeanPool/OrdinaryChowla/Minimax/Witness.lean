/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Separation
public import LeanPool.OrdinaryChowla.Raising.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A witness for a failed hull approximation

The local rows and the restrictions of any global competitor are in the
same hull. Thus half their difference is again a cost-one mixture. Testing
this mixture against itself uses precisely the threshold η²/4, without
an approximation to the closed hull.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N : ℕ} {P : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ : ℝ}

/-- Pointwise mean of the words with weights `w`. -/
def mixture (w : P → ℝ) (v : ∀ _ : P, Block N) : Block N :=
  fun n => cav w (fun p => v p n)

/-- The required special case of detection for arbitrary bounded input words. -/
def Witness (W : Waves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (T : Set (Block N)) (η τ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W P N 1 v → ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
    η ^ 2 / 4 ≤ ‖pair B (mixture w v)‖ → ∃ f ∈ T, τ ≤ ‖pair B f‖

/-- Unit complex rotations of words from the test set. -/
def rotations (T : Set (Block N)) : Set (Block N) :=
  {g | ∃ f ∈ T, ∃ z : ℂ, ‖z‖ = 1 ∧ g = z • f}

theorem rotations_bound (hT : ∀ f ∈ T, ∀ i, ‖f i‖ ≤ 1) :
    ∀ f ∈ rotations T, ∀ i, ‖f i‖ ≤ 1 := by
  rintro _ ⟨f, hf, z, hz, rfl⟩ i
  rw [Pi.smul_apply, norm_smul, hz, one_mul]
  exact hT f hf i

theorem pair_smul_left (x y : Block N) (r : ℝ) :
    pair (r • x) y = (r : ℂ) * pair x y := by
  simp only [pair, Pi.smul_apply, Complex.real_smul, mul_assoc, mul_cav]

theorem pair_smul_right (x y : Block N) (z : ℂ) :
    pair x (z • y) = pair x y * conj z := by
  unfold pair
  rw [← cav_mul]
  exact cav_congr fun i => by rw [Pi.smul_apply, smul_eq_mul, map_mul]; ring

private theorem rotate {x f : Block N} (hf : f ∈ T) (hτ : 0 < τ)
    (h : τ ≤ ‖pair ((1 / 2 : ℝ) • x) f‖) :
    ∃ g ∈ rotations T, τ ≤ (pair x g).re := by
  rw [pair_smul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  let z := pair x f
  have hz : 0 < ‖z‖ := by unfold z; linarith
  let c := z / (‖z‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne']
  refine ⟨c • f, ⟨f, hf, c, hc, rfl⟩, ?_⟩
  rw [pair_smul_right]
  have he : z * conj c = (‖z‖ : ℂ) := by
    unfold c
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  change τ ≤ (z * conj c).re
  rw [he, Complex.ofReal_re]
  change τ ≤ 1 / 2 * ‖z‖ at h
  linarith

theorem unit_rows (hp : ∀ p ∈ P, 0 < p) (hv : LocalRows W P N 1 v) (p : P) (i : Fin N) :
    ‖v p i‖ ≤ 1 := by
  obtain ⟨a, ha, he⟩ := hv p ⟨i.val % p.val, Nat.mod_lt _ (hp p p.property)⟩
  rw [he i rfl]
  exact ha.bound zero_le_one _

theorem unit_mixture (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (i : Fin N) : ‖mixture w v i‖ ≤ 1 :=
  norm_cav_le hw hw1 fun p => unit_rows hp hv p i

/-- Half the difference between a witness block and the initial block of `a`. -/
def differences (v : ∀ _ : P, Block N) (a : Word) : ∀ _ : P, Block N :=
  fun p => (1 / 2 : ℝ) • (v p - front N a)

theorem differences_local (hr : Relative W) (hp : ∀ p ∈ P, 0 < p)
    (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull) :
    LocalRows W P N 1 (differences v a) := by
  intro p b
  obtain ⟨c, ⟨x, hx, rfl⟩, he⟩ := hv p b
  have hb : read b.val a ∈ W.hull :=
    Waves.hull_map (read b.val) (continuous_pi fun n => continuous_apply (b.val + n))
      (by intros; rfl) (fun _ => hr.read_mem _) ha
  let y := dilate p.val (read b.val a)
  have hy : y ∈ W.hull := Waves.hull_dilate hb (hp p p.property)
  let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-y)
  have hz : z ∈ W.hull :=
    convex_closedConvexHull hx (Waves.hull_neg hy) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, ⟨z, hz, (one_smul ℝ _).symm⟩, ?_⟩
  intro n hn
  have hny : y (n.val / p.val) = a n.val := by
    unfold y dilate Raise.read
    rw [← hn, Nat.mod_add_div]
  simp only [differences, z, front, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    he n hn, one_smul, hny, smul_add, smul_neg, sub_eq_add_neg]

theorem mixture_differences (hw1 : ∑ p, w p = 1) (v : ∀ _ : P, Block N) (a : Word) :
    mixture w (differences v a) = (1 / 2 : ℝ) • (mixture w v - front N a) := by
  funext n
  simp only [mixture, differences, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
    mul_cav, cav_sub, cav_const hw1]

theorem Witness.residual (h : Witness W P N w T η τ)
    (hr : Relative W) (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hτ : 0 < τ) (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull)
    (he : η ^ 2 < energy (front N a - mixture w v)) :
    ∃ g ∈ rotations T, τ ≤ (pair (mixture w v - front N a) g).re := by
  have hu := differences_local hr hp hv ha
  let B := mixture w (differences v a)
  have hB : ∀ i, ‖B i‖ ≤ 1 := unit_mixture hp hw hw1 hu
  have he' : η ^ 2 / 4 ≤ ‖pair B B‖ := by
    rw [pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _)]
    unfold B
    rw [mixture_differences hw1, energy_smul, energy_comm]
    linarith only [he]
  obtain ⟨f, hf, hf'⟩ := h _ hu B hB he'
  unfold B at hf'
  rw [mixture_differences hw1] at hf'
  exact rotate hf hτ hf'

end Chowla.Minimax
