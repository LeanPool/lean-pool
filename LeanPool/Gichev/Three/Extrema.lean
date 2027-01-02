/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.High

/-!
# Minimum transverse counts in higher dimensions
-/

@[expose] public section

noncomputable section
namespace Extremal
open MvPolynomial Finset ForgetDB.Harmonics.Signed.Gichev.Higher
variable {j n : ℕ}

/-- Assign each equation a coordinate, skipping the fourth coordinate on the polar axis. -/
def embed : Rows j → Vars j :=
  Sum.elim (fun i => Sum.inl i.castSucc) Sum.inr
/-- The system of coordinate linear forms vanishing simultaneously on the polar axis. -/
def linear (j : ℕ) (i : Rows j) : Poly (Vars j) := X (embed i)

lemma lin_z (x : Space j) (i : Rows j) : val (linear j i) x = x (embed i) := by
  simp [val, linear]

lemma off_axis (x : Space j) (h : ∀ i, x (embed i) = 0) : x = x (.inl 3) • axisPt j := by
  funext i
  rcases i with i|i
  · have h0 : x (.inl 0) = 0 := h (.inl 0)
    have h1 : x (.inl 1) = 0 := h (.inl 1)
    have h2 : x (.inl 2) = 0 := h (.inl 2)
    fin_cases i <;> simp [h0, h1, h2, axisPt]
  have hi : x (.inr i) = 0 := h (.inr i)
  simp [hi, axisPt]

lemma linear_exact (x : Space j) :
    Roots (linear j) x ↔ x = axisPt j ∨ x = -axisPt j := by
  constructor
  · rintro ⟨hn, hx⟩
    have H := off_axis x (fun i => (lin_z x i).symm.trans (hx i))
    have hh : x (.inl 3) ^ 2 = 1 := by
      conv at hn => lhs; arg 2; ext i; rw [H]
      simpa [axisPt, Pi.single_apply] using hn
    rcases sq_eq_one_iff.mp hh with he|he
    · left;simpa [he] using H
    right;simpa [he] using H
  have he (i : Rows j) : embed i ≠ .inl 3 := by
    rcases i with i|i
    · fin_cases i <;> simp [embed]
    simp [embed]
  rintro (rfl|rfl) <;> constructor
  · simp [axisPt, Pi.single_apply]
  · intro i;rw [lin_z];simp [axisPt, he]
  · simp [axisPt, Pi.single_apply]
  intro i;rw [lin_z];simp [axisPt, he]

lemma linear_reg (x : Space j) (h : Roots (linear j) x) : Simple (linear j) x := by
  intro v ht hv
  have hv3 : v (.inl 3) = 0 := by
    rcases (linear_exact x).mp h with rfl|rfl <;> simpa [axisPt, Pi.single_apply] using ht
  have h0 (i : Rows j) : v (embed i) = 0 := by
    have hi := hv i
    simp_rw [lin_z] at hi
    exact (diff x v _).unique hi
  rw [off_axis v h0, hv3, zero_smul]

/-- Each equation of the system is represented by a homogeneous harmonic form of degree n. -/
def Harm (j n : ℕ) (p : Rows j → Poly (Vars j)) := ∀ i, Solid n (p i)

lemma two_poles {j n : ℕ} (h : Odd n) :
    ∃ p, Harm j n p ∧ (∀ x, Roots p x ↔ x = axisPt j ∨ x = -axisPt j) ∧
        ∀ x, Roots p x → Simple p x := by
  obtain ⟨d, rfl⟩ := h
  by_cases hd : d = 0
  · subst d; exact ⟨linear j, fun i => single _, linear_exact, linear_reg⟩
  exact ⟨family j d 1, solidFamily (by omega), odd_case (by omega), regular (by omega)⟩

lemma no_poles {j n : ℕ} (hn : 0 < n) (h : Even n) :
    ∃ p, Harm j n p ∧ ∀ x, ¬Roots p x := by
  obtain ⟨d, hd⟩ := h
  rw [←two_mul] at hd
  subst n
  exact ⟨family j d 0, solidFamily (by omega), fun x hx =>
    even_empty (d:=d) (by omega) ((rootsEq x).mp hx)⟩

/-- S^(3+j). Even degrees admit an empty intersection. In odd degrees every
tuple has at least two distinct roots, and one tuple has exactly two, both simple. -/
theorem sphere_min (j n : ℕ) (hn : 0 < n) :
    (Even n → ∃ p, Harm j n p ∧ ∀ x, ¬Roots p x) ∧
    (Odd n → (∀ p, Harm j n p → ∃ x, x ≠ -x ∧ Roots p x ∧ Roots p (-x)) ∧
      ∃ p, Harm j n p ∧ (∀ x, Roots p x ↔ x = axisPt j ∨ x = -axisPt j) ∧
         ∀ x, Roots p x → Simple p x) := by
  refine ⟨no_poles hn, fun ho => ⟨?_, two_poles ho⟩⟩
  intro p hp
  exact antipodes (m:=j + 3) (by simp [Vars];omega) (by simp [Rows];omega)
    p (fun _ => n) (fun i => (hp i).1) (fun _ => ho)

end Extremal
