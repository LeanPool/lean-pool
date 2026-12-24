/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceTicketNativeLow

/-! # Face Ticket Native High -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

theorem faceTicketSite_inj (axis : CubicPrime) (normal origin : ℤ) :
    Function.Injective (fun ij : ℕ × ℕ => faceTicketSite axis normal origin ij.1 ij.2) :=
  by
  intro p q h
  have ha := congrArg (axisCoordinate (tangentA axis)) h
  have hb := congrArg (axisCoordinate (tangentB axis)) h
  rw [faceTicketSite_tangentA, faceTicketSite_tangentA] at ha
  rw [faceTicketSite_tangentB, faceTicketSite_tangentB] at hb
  exact Prod.ext (by omega) (by omega)

theorem reverse_window_residue (origin b : ℤ) (L d i : ℕ) (hb : 0 ≤ b ∧ b < (d : ℤ))
    (h : i ∈ intervalResidueFiber (-origin) L d ((-b) % (d : ℤ))) :
    (origin - (i : ℤ)) % (d : ℤ) = b :=
  by
  have h' := (mem_filter.mp h).2
  have he : -(origin - (i : ℤ)) ≡ -b [ZMOD (d : ℤ)] :=
    by
    change -(origin - (i : ℤ)) % (d : ℤ) = (-b) % (d : ℤ)
    simpa [neg_sub, sub_eq_add_neg, add_comm] using h'
  have hf := (Int.neg_modEq_neg.mp he).eq
  rwa [Int.emod_eq_of_lt hb.1 hb.2] at hf

/--
The two uniform high lifts left after the two tangent residues of a face ticket are revealed.
-/
def faceHighFiber (origin b₁ b₂ : ℤ) (L n : ℕ) : Finset (ℕ × ℕ) :=
  intervalResidueFiber (-origin) L (2 ^ n) ((-b₁) % resolution n) ×ˢ
    intervalResidueFiber (-origin) L (2 ^ n) ((-b₂) % resolution n)

theorem faceHigh_same_residue (axis : CubicPrime) (normal origin b₁ b₂ : ℤ) (L n : ℕ)
    {p q : ℕ × ℕ} (hb₁ : 0 ≤ b₁ ∧ b₁ < resolution n) (hb₂ : 0 ≤ b₂ ∧ b₂ < resolution n)
    (hp : p ∈ faceHighFiber origin b₁ b₂ L n) (hq : q ∈ faceHighFiber origin b₁ b₂ L n) :
    siteResidue n (faceTicketSite axis normal origin p.1 p.2) =
      siteResidue n (faceTicketSite axis normal origin q.1 q.2) :=
  by
  have hp₁ := reverse_window_residue origin b₁ L (2 ^ n) p.1 hb₁ (mem_product.mp hp).1
  have hq₁ := reverse_window_residue origin b₁ L (2 ^ n) q.1 hb₁ (mem_product.mp hq).1
  have hp₂ := reverse_window_residue origin b₂ L (2 ^ n) p.2 hb₂ (mem_product.mp hp).2
  have hq₂ := reverse_window_residue origin b₂ L (2 ^ n) q.2 hb₂ (mem_product.mp hq).2
  change (origin - (p.1 : ℤ)) % resolution n = b₁ at hp₁
  change (origin - (q.1 : ℤ)) % resolution n = b₁ at hq₁
  change (origin - (p.2 : ℤ)) % resolution n = b₂ at hp₂
  change (origin - (q.2 : ℤ)) % resolution n = b₂ at hq₂
  cases axis <;> simp [siteResidue, faceTicketSite, hp₁, hq₁, hp₂, hq₂]

/-- Specify a high-lift scalar in the genuine F₂(t) label field. -/
def faceHighAtom (axis : CubicPrime) (normal origin b₁ b₂ : ℤ) (L n : ℕ) (s : RF) :
    Finset (ℕ × ℕ) := by
  classical
    exact
    (faceHighFiber origin b₁ b₂ L n).filter
      (fun ij =>
        siteM (siteQuotient n (faceTicketSite axis normal origin ij.1 ij.2)) ^ (2 ^ n : ℕ) =
          s)

theorem faceHighAtom_card_le_one (axis : CubicPrime) (normal origin b₁ b₂ : ℤ) (L n : ℕ)
    (s : RF) (hb₁ : 0 ≤ b₁ ∧ b₁ < resolution n) (hb₂ : 0 ≤ b₂ ∧ b₂ < resolution n) :
    (faceHighAtom axis normal origin b₁ b₂ L n s).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro p hp q hq
  have h₁ := (mem_filter.mp hp).2
  have h₂ := (mem_filter.mp hq).2
  have hr :=
    faceHigh_same_residue axis normal origin b₁ b₂ L n hb₁ hb₂ (mem_filter.mp hp).1
      (mem_filter.mp hq).1
  exact
    faceTicketSite_inj axis normal origin (lift_scalar_inj_if_residue n hr (h₁.trans h₂.symm))

/-- Native high-lift atom bound after both tangent residues are exposed. No two
distinct tickets on the chosen face can supply the specified scalar. -/
theorem faceHighAtom_probability (axis : CubicPrime) (normal origin b₁ b₂ : ℤ) (L n : ℕ)
    (s : RF) (hL : 2 ^ n ≤ L) (hb₁ : 0 ≤ b₁ ∧ b₁ < resolution n)
    (hb₂ : 0 ≤ b₂ ∧ b₂ < resolution n) :
    ((faceHighAtom axis normal origin b₁ b₂ L n s).card : ℝ) /
        ((faceHighFiber origin b₁ b₂ L n).card : ℝ) ≤
      (2 * ((2 : ℕ) ^ n : ℝ) / (L : ℝ)) ^ 2 :=
  by
  have h := faceHighAtom_card_le_one axis normal origin b₁ b₂ L n s hb₁ hb₂
  have hn : 0 < resolution n := by unfold resolution; positivity
  have h₁ : 0 ≤ (-b₁) % resolution n ∧ (-b₁) % resolution n < resolution n :=
    ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  have h₂ : 0 ≤ (-b₂) % resolution n ∧ (-b₂) % resolution n < resolution n :=
    ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  have hh : ((faceHighAtom axis normal origin b₁ b₂ L n s).card : ℝ) ≤ 1 := by
    exact_mod_cast h
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
  simpa [faceHighFiber, Nat.cast_pow] using
    high_pair_ticket_atom_bound (-origin) (-origin) _ _ L (2 ^ n) (by positivity) hL h₁ h₂

end
end U1.Chi
