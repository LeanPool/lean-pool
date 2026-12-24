/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.FiniteCoding
public import LeanPool.ConservedThermalRegister.CarryCode

/-! # Exact charge entropy accounting at an arbitrary window, with genuine carries -/

@[expose] public section

namespace C200.Entropy.Pulse
open Code Finset
noncomputable section

/-- The charge of a zero-started window in an ambient register, reconstructed without
the raw digits from the shorter native charge and both signed endpoint coordinates. -/
def readWindow (d s n : ℕ) (a : U3.G n) (c : Carry) : U3.G d :=
  blockValue d s n (fun i => U3.bit ((addressEquiv n).symm a i)) + residual d s c

theorem readWindow_actual {d s n : ℕ} (hd : s + n ≤ d) (x : Fin n → ℤ) :
    readWindow d s n (U3.Q x) (normalize n x (0, 0)).2 = blockValue d s n x := by
  obtain e := block_conservation hd x (0, 0)
  have b : (addressEquiv n).symm (U3.Q x) = (normalize n x (0, 0)).1 := by
    apply (addressEquiv n).injective
    rw [Equiv.apply_symm_apply]; exact (local_address n x).symm
  simp only [readWindow, b]; simp only [residual, Int.cast_zero, zero_mul, add_zero] at e
  exact e.symm

private theorem frame_subsum (V : Finset ℤ) : ∑ a : V, frame a.val ≤ 1 := by
  rw [←Finset.attach_eq_univ, Finset.sum_attach]; exact frame_budget V

/-- A finite source may label arbitrary integer digits and need not have independent
coordinates. The original global-window entropy is controlled by its own local charge
plus the expected code cost of the two actual terminal coordinates. -/
theorem window_entropy {X : Type*} [Fintype X] {d s n : ℕ} (hd : s + n ≤ d)
    (x : X → Fin n → ℤ) (P : X → ℝ) (hp : ∀ a, 0 ≤ P a) (hn : ∑ a, P a = 1) {b : ℝ} (hb : 0 < b) :
    H (push P (fun a => blockValue d s n (x a))) ≤ H (push P (fun a => U3.Q (x a))) +
       2 * Real.log 2 + 4 * Real.log b +
       (8 * (∑ a, P a * (∑ i : Fin n, (|(x a i : ℝ)| + 1))) + 8) / b := by
  classical
  let q := fun a => U3.Q (x a)
  let c := fun a => (normalize n (x a) (0, 0)).2
  let f := fun a => blockValue d s n (x a)
  let V := univ.image (fun a => (c a).1)
  let W := univ.image (fun a => (c a).2)
  let D := U3.G n × ↥V × ↥W
  let desc : X → D := fun a => (q a, ⟨(c a).1, mem_image_of_mem _ (mem_univ a)⟩,
    ⟨(c a).2, mem_image_of_mem _ (mem_univ a)⟩)
  let dec : D → U3.G d := fun v => readWindow d s n v.1 (v.2.1.val, v.2.2.val)
  let R : D → ℝ := fun v => push P q v.1 * (frame v.2.1.val * frame v.2.2.val)
  have nn (g) := push_nonneg hp q g
  have hh : ∑ g, push P q g = 1 := (push_sum P q).trans hn
  have rn : ∑ v, R v ≤ 1 := by
    change (∑ v : U3.G n × ↥V × ↥W, push P q v.1 * (frame v.2.1.val * frame v.2.2.val)) ≤ 1
    rw [Fintype.sum_prod_type]; simp_rw [←mul_sum]
    rw [←sum_mul, hh, one_mul, Fintype.sum_prod_type]; simp_rw [←mul_sum]; rw [←sum_mul]
    exact (mul_le_mul (frame_subsum V) (frame_subsum W)
      (sum_nonneg (fun a _ => (frame_pos a.val).le)) zero_le_one).trans_eq (one_mul _)
  have pos (a) (ha : 0 < P a) : 0 < push P q (q a) := ha.trans_le (atom_le_push hp q a)
  have base := descriptor_bound hp hn desc dec f (fun a => readWindow_actual hd (x a))
    (R := R) (fun z => mul_nonneg (nn _) (mul_nonneg (frame_pos _).le (frame_pos _).le)) rn
    (fun a ha => mul_pos (pos a ha) (mul_pos (frame_pos _) (frame_pos _)))
  have one (a) : P a * (-Real.log (R (desc a))) ≤
      P a * (-Real.log (push P q (q a))) + P a * (2 * Real.log 2 + 4 * Real.log b + 8 / b)
      + P a * (∑ i : Fin n, (|(x a i : ℝ)| + 1)) * (8 / b) := by
    rcases (hp a).eq_or_lt with z|z
    · simp [←z]
    · change P a * (- Real.log (push P q (q a) * (frame (c a).1 * frame (c a).2))) ≤ _
      rw [Real.log_mul (pos a z).ne' (mul_pos (frame_pos _) (frame_pos _)).ne',
          Real.log_mul (frame_pos _).ne' (frame_pos _).ne']
      have a1 := frame_length (c a).1 hb
      have b1 := frame_length (c a).2 hb
      have t : |((c a).1 : ℝ)| + |((c a).2 : ℝ)| ≤ 4 * ∑ i : Fin n,
        (|(x a i : ℝ)| + 1) := terminal_l1 n (x a)
      have tt := mul_le_mul_of_nonneg_right t (le_of_lt (inv_pos.mpr hb))
      apply le_trans (b := P a * ((-Real.log (push P q (q a))) + (2 * Real.log 2 + 4 * Real.log b
        + 8 / b) +
          (∑ i : Fin n, (|(x a i : ℝ)| + 1)) * (8 / b)))
      · apply mul_le_mul_of_nonneg_left _ z.le
        simp only [div_eq_mul_inv] at *; linarith
      · ring_nf; rfl
  have ss := sum_le_sum (s := univ) (fun a _ => one a)
  simp only [sum_add_distrib, ←sum_mul, hn, one_mul] at ss
  have hH : H (push P q) = ∑ a, P a * (-Real.log (push P q (q a))) := push_mean P q _
  change H (push P f) ≤ H (push P q) + 2 * Real.log 2 + 4 * Real.log b + _
  rw [hH]
  simp only [div_eq_mul_inv] at *
  simp only [sum_add_distrib] at *
  linarith [base.trans ss]
end
end C200.Entropy.Pulse
