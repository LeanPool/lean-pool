/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.LiftModes
public import LeanPool.Gichev.Three.Odd

/-!
# Intersections of odd spherical harmonics
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

open Finset ForgetDB.Harmonics
lemma opposite {n : ℕ} {p : Signed.Form} (h : Signed.Harmonic n p) (e : Odd n)
    (x : Fin 3 → ℝ) : MvPolynomial.eval (-x) p = -MvPolynomial.eval x p := by
  have H := h.1.eval_smul (-1 : ℝ) x
  rw [e.neg_one_pow, neg_one_smul, neg_one_mul] at H
  exact H

theorem must_meet {n m : ℕ} {f g : V} (hn : Odd n) (hm : Odd m)
    (hp : Represents n f) (hq : Represents m g) :
    ∃ x y t, Unit3 x y t ∧ f x y t = 0 ∧ g x y t = 0 ∧
        f (-x) (-y) (-t) = 0 ∧ g (-x) (-y) (-t) = 0 := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  let A (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![MvPolynomial.eval x p, MvPolynomial.eval x q]
  have ca : Continuous A := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact MvPolynomial.continuous_eval p
    exact MvPolynomial.continuous_eval q
  have oa : ∀ x, A (-x) = -A x := by
    intro x;funext i
    fin_cases i
    · exact opposite hp hn x
    exact opposite hq hm x
  obtain ⟨v, hv, hz⟩ := OddZero.odd_zero A ca oa
  have E : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := E
  let a := ∑ j, (v j) ^ 2
  have ha : 0 < a := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  let d := (Real.sqrt a)⁻¹
  have U (r : ℝ) (hr : r ^ 2 * a = 1) : Unit3 (r * v 0) (r * v 1) (r * v 2) := by
    rw [show a = _ from Fin.sum_univ_three (fun j => (v j) ^ 2)] at hr
    unfold Unit3; linear_combination hr
  have dd : d ^ 2 * a = 1 := by unfold d;rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  have Z (r : ℝ) (hr : r ^ 2 * a = 1) : f (r * v 0) (r * v 1) (r * v 2) = 0 ∧
      g (r * v 0) (r * v 1) (r * v 2) = 0 := by
    have H : ![r * v 0, r * v 1, r * v 2] = r • v := by funext j;fin_cases j <;> rfl
    have z1 : MvPolynomial.eval v p = 0 := congrFun hz 0
    have z2 : MvPolynomial.eval v q = 0 := congrFun hz 1
    rw [←ep _ _ _ (U r hr), ←eq _ _ _ (U r hr), H, hp.1.eval_smul, hq.1.eval_smul, z1, z2]
    simp
  exact ⟨_, _, _, U d dd, (Z d dd).1, (Z d dd).2, by simpa only [neg_mul] using
    (Z (-d) (by rw [neg_sq, dd]))⟩
end SplitRoots
