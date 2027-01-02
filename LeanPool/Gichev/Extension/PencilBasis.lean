/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CubicRank
public import LeanPool.Gichev.Extension.Parameters

/-!
# A basis for the pencil associated to a quadratic cone
-/

@[expose] public section

noncomputable section
namespace Conic.Five
open Niven (Q)
open MvPolynomial
variable {a b c : ℝ} {x y : Vec}

theorem rank_one (s : Simple a b c) (h : T a b c x = 0) (h' : T a b c y = 0)
    (hy : y ≠ 0) : ∃ t : ℝ, x = t • y := by
  let t := measure x / measure y
  have hn : measure y ≠ 0 := fun h₀ => hy (block_zero s h' h₀)
  have he : T a b c (x - t • y) = T a b c x - t • T a b c y := by
    funext i; fin_cases i <;> simp [T] <;> ring
  have hm : measure (x - t • y) = 0 := by
    have hh : t * measure y = measure x := div_mul_cancel₀ _ hn
    simp only [measure, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
    linear_combination -hh
  rw [h, h', smul_zero, sub_zero] at he
  exact ⟨t, sub_eq_zero.mp (block_zero s he hm)⟩

/-- Candidate kernel vector for the first cubic block of the normalized cone. -/
def col (a b : ℝ) : Vec := ![A a b, B a b, Cc a b]

theorem column {a b : ℝ} (h : Roots a b) : col a b ≠ 0 ∧ T a b 1 (col a b) = 0 := by
  have h₀ : A a b ≠ 0 := mul_ne_zero (left_ne_zero_of_mul h.neg.ne) h.factors.1
  have he := (harmonic_pair h.1 h.2).1
  have eq : U a b = Q a b 1 * cube (col a b) 0 0 0 := by
    simp [U, F, Q, cube, col]; ring
  change lap (U a b) = 0 at he
  rw [eq, lap_cube] at he
  exact ⟨fun hz => h₀ (congrFun hz 0),
    (cube_zero ((mul_eq_zero.mp he).resolve_left (by norm_num))).1⟩

theorem Roots.flip (h : Roots a b) : Roots b a := by
  unfold Roots; rw [add_comm b a, mul_comm b a]; exact h

theorem Roots.simple (h : Roots a b) : Simple a b 1 := by
  obtain ⟨s, hs, eq⟩ := h.list
  obtain ⟨_, ha, hb⟩ := ordered hs
  have h₁ : A₀ s ≠ 1 := by
    obtain ⟨l, u, l', u'⟩ := a_bounds
    rcases hs with rfl|rfl <;> linarith
  rcases eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact ⟨ha.ne', hb.ne, one_ne_zero, by linarith, h₁, by linarith⟩
  · exact ⟨hb.ne, ha.ne', one_ne_zero, by linarith, by linarith, h₁⟩

theorem span (h : Roots a b) {p : Form} (hp : p.IsHomogeneous 3)
    (hz : lap (Q a b 1 * p) = 0) :
    ∃ r s : ℝ, Q a b 1 * p = r • U a b + s • V a b := by
  obtain ⟨x, y, z, t, rfl, hx, hy, hz', ht⟩ := cube_kernel hp hz
  obtain ⟨h₁, h₂⟩ := (simultaneous h.simple.ab).mpr h
  have hn : D 1 a b ≠ 0 := no_three h.simple h₁ h₂
  have ze := regular (s₂ h.simple) hn hz'
  have te := (mul_eq_zero.mp ht).resolve_left
    (mul_ne_zero (by norm_num) (nonzero_trace h.simple h₁))
  obtain ⟨r, hr⟩ := rank_one h.simple hx (column h).2 (column h).1
  obtain ⟨s, hs⟩ := rank_one (s₁ h.simple) hy (column h.flip).2 (column h.flip).1
  refine ⟨r, s, ?_⟩
  rw [ze, te, hr, hs]
  simp [U, V, F, Q, cube, col, smul_eq_C_mul]
  ring

theorem basis_pair (h : Roots a b) :
    LinearIndependent ℝ ![U a b, V a b] ∧ lap (U a b) = 0 ∧ lap (V a b) = 0 ∧
    (U a b).IsHomogeneous 5 ∧ (V a b).IsHomogeneous 5 ∧ Q a b 1 ∣ U a b ∧ Q a b 1 ∣ V a b := by
  have eq := harmonic_pair h.1 h.2
  have hu : U a b = Q a b 1 * cube (col a b) 0 0 0 := by simp [U, F, Q, cube, col]; ring
  have hv : V a b = Q a b 1 * cube 0 (col b a) 0 0 := by simp [V, F, Q, cube, col]; ring
  refine ⟨?_, eq.1, eq.2, F_homogeneous _ _ _ _ _ _, F_homogeneous _ _ _ _ _ _, ⟨_, hu⟩, ⟨_, hv⟩⟩
  rw [LinearIndependent.pair_iff]
  intro s t he
  have e := congrArg (eval ![1, 0, 0]) he
  have f := congrArg (eval ![0, 1, 0]) he
  simp [smul_eval, U, V, F_eval] at e f
  have h₀ : A a b ≠ 0 := mul_ne_zero h.simple.na h.factors.1
  have h₁ : A b a ≠ 0 := mul_ne_zero h.simple.nb h.factors.2
  exact ⟨e.resolve_right (fun he => h₀ (he.resolve_left h.simple.na)),
    f.resolve_right (fun hf => h₁ (hf.resolve_left h.simple.nb))⟩
end Conic.Five
end
