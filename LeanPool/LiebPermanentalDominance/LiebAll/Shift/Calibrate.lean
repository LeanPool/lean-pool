/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Scan
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Slopes

/-! # Affine witnesses with prescribed gain and retention -/

public section
namespace Lieb.Shift
open Scalar Real MeasureTheory

theorem good_all (i : ℕ) (hi : i < 40) : (row i).good = true := by
  have h : (List.range 40).all (fun j => (row j).good) = true := by decide +kernel
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem scaled {d : ℝ → ℝ} (hd : Gaussian.Radial d) {u : ℝ} (hu : 0 ≤ u) :
    Gaussian.Radial (fun r => u*d r) := by
  refine ⟨measurable_const.mul hd.meas, fun n => ?_, fun k => ?_⟩
  · simp_rw [mul_left_comm _ u]
    exact (hd.integ n).const_mul u
  · simp_rw [mul_left_comm _ u]
    rw [integral_const_mul]
    exact mul_nonneg hu (hd.mass k)

theorem Cell.witness {c : Cell} (hg : c.good = true) (hp : c.pass = true)
    {u : ℝ} (hl : c.l.val ≤ u) (hu : u ≤ c.U.val) (h₂ : u ≤ 2) :
    ∃ p : Witness u, exp (Response.f u) ≤ p.G 1 ∧ Response.g u ≤ p.prob := by
  have hc := regular hg
  have hu₀ := c.l.nonneg.trans hl
  obtain ⟨d,⟨_,C,hC⟩,h,hR⟩ := correction hc hp
  have hb : 0 ≤ c.slope u := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hu c.s.nonneg).trans hc.2.1)
  let p : Witness u :=
    ⟨c.t.val,c.base u,c.slope u,fun r => u*d r,c.t.nonneg,hc.1.le,
      add_pos_of_pos_of_nonneg (sub_pos.mpr hc.1)
        (mul_nonneg hu₀ (add_nonneg c.B.nonneg c.s.nonneg)), hb,
      ⟨‖u‖ * C, fun r hr => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC r hr) (norm_nonneg _)⟩,
      scaled hR hu₀, fun r hr => h r hr u hl hu⟩
  have he : p.G 1 = 1+c.B.val*u := by change c.G u 1 = _; unfold G base slope; ring
  refine ⟨p,?_,?_⟩
  · rw [Response.f,ite_eq_left h₂,he]
    exact gain hg hu₀ hu
  rw [Response.g]
  split
  · rw [Witness.prob, le_div_iff₀ (p.pos zero_le_one),he,mul_comm]
    exact slope_le hg hl hu
  · exact p.prob_mem.1

theorem witness_far {u : ℝ} (hu : 2 < u) :
    ∃ p : Witness u, exp (Response.f u) ≤ p.G 1 ∧ Response.g u ≤ p.prob := by
  have hp : 0 < u := by linarith
  have hR : Gaussian.Radial (fun _ => 0) := by
    exact ⟨measurable_const,fun _ => by simp,fun _ => by simp⟩
  let p : Witness u :=
    ⟨1,u,0,fun _ => 0,zero_le_one,le_rfl,hp,le_rfl,⟨0,by simp⟩,hR,fun r _ =>
      ⟨u,hp,by field_simp; linarith,by field_simp; linarith⟩⟩
  refine ⟨p,?_,?_⟩
  · have he : exp (69/100) ≤ 2 := by
      let x : Frac := ⟨69,100,by decide⟩
      have h₁ := Frac.exp_up (x := x) (by decide +kernel)
      have h₂ : x.up.le 2 = true := by decide +kernel
      have h := h₁.trans (Frac.le_iff.mp h₂)
      norm_num [x,Frac.val_mk] at h
      exact h
    rw [Response.f, ite_eq_right (not_le.mpr hu), exp_add, exp_log (by positivity)]
    change _ ≤ u + 0*1
    nlinarith
  · rw [Response.g,ite_eq_right (not_lt.mpr hu.le)]
    exact p.prob_mem.1

theorem locate {u : ℝ} (hu : 0 ≤ u) (h₂ : u ≤ 2) :
    ∃ i : ℕ, i < 40 ∧ (row i).l.val ≤ u ∧ u ≤ (row i).U.val := by
  let i := min ⌊20*u⌋₊ 39
  have hlo : (i:ℝ) ≤ 20*u := (Nat.cast_le.mpr (min_le_left _ _)).trans
    (Nat.floor_le (by positivity))
  have hhi : 20*u ≤ (i:ℝ)+1 := by
    unfold i
    rw [Nat.cast_min]
    rcases le_total (⌊20*u⌋₊:ℝ) (↑(39:ℕ):ℝ) with h|h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h]; push_cast; linarith
  refine ⟨i, Nat.lt_succ_of_le (min_le_right _ _), ?_, ?_⟩ <;>
    simp only [row,endpoint,Frac.val_mk] <;> push_cast <;> linarith

end Lieb.Shift
