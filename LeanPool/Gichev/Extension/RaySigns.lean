/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.RayMasks

/-!
# Sampling signs on rays
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Prescribe

/-- The chosen signs agree with the leading angular term wherever it is nonzero. -/
def Fits (k l : ℕ) (B : ℝ) (s : ℕ → ℝ) :=
  ∀ j < 2 * k, (s j = 1 ∨ s j = -1) ∧
    (B * sn l (ray k j) ≠ 0 → s j = sgn (B * sn l (ray k j)))

/-- Negative alternating sum of the signs on the `2 * k` sampled rays. -/
def balance (k : ℕ) (s : ℕ → ℝ) := -∑ j ∈ range (2 * k), (-1 : ℝ) ^ j * s j

lemma sgn_of_mul {x y : ℝ} (h : 0 < x * y) : sgn x = sgn y := by
  rcases mul_pos_iff.mp h with ⟨p, q⟩|⟨p, q⟩
  · simp [sgn, p, q]
  simp [sgn, not_lt.mpr p.le, not_lt.mpr q.le, p, q]

lemma sgn_of_ne {x : ℝ} (h : x ≠ 0) : sgn x = 1 ∨ sgn x = -1 := by
  rcases h.lt_or_gt with h|h
  · simp [sgn, not_lt.mpr h.le, h]
  simp [sgn, h]

variable {k l : ℕ} {B : ℝ} {D : ℤ} {s : ℕ → ℝ}

theorem extreme (hk : k > 0) (hl : l > 0) (hb : B ≠ 0) (hd : D.natAbs = k.gcd l) :
    ∃ s, Fits k l B s ∧ balance k s = D * 2 := by
  obtain ⟨V, M, J, H⟩ := (spectrum (D:=D) hk hl hb).mpr (Or.inr (dvd_of_eq hd))
  obtain ⟨r, ⟨⟨⟨c, per⟩, hw⟩, sign⟩, hr⟩ :=
    (((J.regular.and H).and (stabilized hk J)).and self_mem_nhdsWithin).exists
  have v : Loop (V r) := ⟨c, by simpa using per 0⟩
  have hn := trace_nonzero hk per hw
  have h := (normalize (show 0 < r from hr) v hn).mp hw
  refine ⟨fun j => sgn (V r (ray k j)), ?_, (crossing hk v h).symm⟩
  intro j _
  refine ⟨sgn_of_ne (hn _ (ray_zero hk j)), fun he => sgn_of_mul ?_⟩
  rw [← J.leading]
  exact sign _ (ray_zero hk j) l ⟨by rwa [J.leading], fun i hi => J.low i hi _⟩

lemma sample (hk : 0 < k) (hs : Fits k l B s) (j : ℕ) (hj : j < 2 * k)
    {r : ℝ} (hr : 0 < r) :
    0 < MvPolynomial.eval (pt (rayPt r (ray k j))) (select k s) * s j := by
  by_cases small : j < k
  · rw [select_eq _ small, mul_assoc]
    apply mul_pos (light small hr.ne')
    split <;> rcases (hs j hj).1 with h|h <;> rw [h] <;> simp [hr]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp small)
  have ik : i < k := by omega
  rw [anti hk, select_eq _ ik, mul_assoc]
  apply mul_pos (light ik (neg_ne_zero.mpr hr.ne'))
  rcases (hs i (by omega)).1 with h|h <;> rcases (hs (i + k) hj).1 with e|e <;>
    norm_num [e, h, hr]
end Prescribe
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
