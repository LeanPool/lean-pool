/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Cubic
public import LeanPool.Gichev.Extension.PencilFive

/-!
# Necessary rank conditions for a pencil of harmonic quintics
-/

@[expose] public section

noncomputable section
namespace Conic.Five
open Niven (Q)
open MvPolynomial
variable {a b c : ℝ} {x : Vec}

theorem s₁ (s : Simple a b c) : Simple b a c := ⟨s.nb, s.na, s.nc, s.ab.symm, s.bc, s.ac⟩
theorem s₂ (s : Simple a b c) : Simple c a b := ⟨s.nc, s.na, s.nb, s.ac.symm, s.bc.symm, s.ab⟩

/-- The linear functional on a cubic block appearing in all three rows of `T`. -/
def measure (x : Vec) := 3 * x 0 + x 1 + x 2

theorem block_zero (s : Simple a b c) (h : T a b c x = 0) (hm : measure x = 0) : x = 0 := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  unfold measure at hm
  simp only [T₀, T₁, T₂, hm, mul_zero, add_zero, Pi.zero_apply] at h₀ h₁ h₂
  have h' : (7 * a + b + c) * (3 * x 0) = 0 := by linear_combination 3 * h₀
  obtain ⟨u, v, w⟩ := sparse h' h₁ h₂ (by intro h; apply s.ab; linarith)
    (by intro h; apply s.ac; linarith) (by intro h; apply s.bc; linarith) hm
  funext i; fin_cases i <;> simp <;> linarith

theorem regular (s : Simple a b c) (hd : D a b c ≠ 0) (h : T a b c x = 0) : x = 0 := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp only [T₀, T₁, T₂, Pi.zero_apply] at h₀ h₁ h₂
  apply block_zero s h
  have hh : 6 * D a b c * measure x = 0 := by
    unfold D measure
    linear_combination 3 * (3 * a + 5 * b + c) * (3 * a + b + 5 * c) * h₀+
      (7 * a + b + c) * (3 * a + b + 5 * c) * h₁ + (7 * a + b + c) * (3 * a + 5 * b + c) * h₂
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hd)

/-- Evaluation at the all-ones vector plus twice the sum of the three axis evaluations. -/
def score (p : Form) := eval ![1, 1, 1] p +
    2 * (eval ![1, 0, 0] p + eval ![0, 1, 0] p + eval ![0, 0, 1] p)

theorem score_eq (x y z : Vec) (r : ℝ) :
    score (cube x y z r) = measure x + measure y + measure z + r := by
  simp [score, cube, Q, measure]; ring

/-- At least two of the three permuted cubic block determinants vanish. -/
def Two (a b c : ℝ) :=
  (D a b c = 0 ∧ D b a c = 0) ∨ (D a b c = 0 ∧ D c a b = 0) ∨ (D b a c = 0 ∧ D c a b = 0)

theorem score_zero (s : Simple a b c) (h : ¬Two a b c)
    {p : Form} (hp : p.IsHomogeneous 3) (hz : lap (Q a b c * p) = 0)
    (h₀ : score p = 0) : p = 0 := by
  obtain ⟨x, y, z, r, rfl, hx, hy, hz', hr⟩ := cube_kernel hp hz
  rw [score_eq] at h₀
  have M : measure 0 = 0 := by simp [measure]
  have zero : cube 0 0 0 0 = 0 := by simp [cube, Q]
  by_cases ha : D a b c = 0
  · have ye := regular (s₁ s) (fun hh => h (Or.inl ⟨ha, hh⟩)) hy
    have ze := regular (s₂ s) (fun hh => h (Or.inr (Or.inl ⟨ha, hh⟩))) hz'
    have re := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (by norm_num) (nonzero_trace s ha))
    rw [ye, ze, re, M] at h₀
    rw [ye, ze, re, block_zero s hx (by linarith), zero]
  have xe := regular s ha hx
  by_cases hb : D b a c = 0
  · have ze := regular (s₂ s) (fun hh => h (Or.inr (Or.inr ⟨hb, hh⟩))) hz'
    have hn : a + b + c ≠ 0 := by rw [add_comm a b]; exact nonzero_trace (s₁ s) hb
    have re := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (by norm_num) hn)
    rw [xe, ze, re, M] at h₀
    rw [xe, ze, re, block_zero (s₁ s) hy (by linarith), zero]
  have ye := regular (s₁ s) hb hy
  rw [xe, ye, M] at h₀
  by_cases hc : D c a b = 0
  · have hn : a + b + c ≠ 0 := by rw [add_comm _ c, ← add_assoc]; exact nonzero_trace (s₂ s) hc
    have re := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (by norm_num) hn)
    rw [xe, ye, re, block_zero (s₂ s) hz' (by linarith), zero]
  have ze := regular (s₂ s) hc hz'
  rw [ze, M] at h₀
  rw [xe, ye, ze, show r = 0 by linarith, zero]

theorem two_required (s : Simple a b c) {p q : Form}
    (hp : p.IsHomogeneous 3) (hq : q.IsHomogeneous 3)
    (ph : lap (Q a b c * p) = 0) (qh : lap (Q a b c * q) = 0) (hi : LinearIndependent ℝ ![p, q]) :
    Two a b c := by
  by_contra hn
  rw [LinearIndependent.pair_iff] at hi
  have he : score q • p + (-score p) • q = 0 := by
    apply score_zero s hn
    · simp only [smul_eq_C_mul]
      exact (hp.C_mul _).add (hq.C_mul _)
    · rw [mul_add, mul_smul_comm, mul_smul_comm, lap_combo, ph, qh, smul_zero, smul_zero, add_zero]
    · simp only [score, map_add, smul_eval]; ring
  have qz := score_zero s hn hq qh (hi _ _ he).1
  exact one_ne_zero (hi 0 1 (by simp [qz])).2
end Conic.Five
end
