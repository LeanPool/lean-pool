/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Trace

/-! # Grouping of points by their residue and signs -/

@[expose] public section

namespace Sept.Binary
noncomputable section
open Finset Polynomial
variable {E ι : Type} [Field E] [CharP E 2]

/-- Interpret a Boolean sign choice as zero or one in the residue field. -/
def bit (e : Bool) : E := if e then 1 else 0
/-- The normalized trace equations for all points in a pair of sign groups. -/
def Groups (I : Finset ι) (x : ι → E) (r s k l p q : E) (f g : ι → Bool) :=
  ∀ i ∈ I, TraceRow (x i) r s (k + bit (f i)) (l + bit (g i))
    (p + bit (f i) * (k ^ 2 + k)) (q + bit (g i) * (l ^ 2 + l))

/-- The subset of indices with a prescribed pair of Boolean sign tags. -/
def part (I : Finset ι) (f g : ι → Bool) (a b : Bool) :=
  (I.filter fun i ↦ f i = a).filter fun i ↦ g i = b
theorem part_count (I : Finset ι) (f g : ι → Bool) :
    (part I f g false false).card + (part I f g false true).card +
    (part I f g true false).card + (part I f g true true).card = I.card := by
  have H (s : Finset ι) (p : ι → Bool) :
      (s.filter fun i ↦ p i = false).card + (s.filter fun i ↦ p i = true).card = s.card := by
    simpa using split_card s (fun i ↦ p i = false)
  unfold part
  rw [Nat.add_assoc (_ + _) _ _, H, H, H]

variable {I : Finset ι} {x : ι → E} {r s k l p q : E} {f g : ι → Bool}

omit [CharP E 2] in
theorem Groups.row (h : Groups I x r s k l p q f g) (a b : Bool) :
    ∀ i ∈ part I f g a b, TraceRow (x i) r s (k + bit a) (l + bit b)
      (p + bit a * (k ^ 2 + k)) (q + bit b * (l ^ 2 + l)) := by
  intro i hi
  obtain ⟨hi, hg⟩ := mem_filter.mp hi
  obtain ⟨hi, hf⟩ := mem_filter.mp hi
  rw [← hf, ← hg]; exact h i hi

theorem Groups.bound (h : Groups I x r s k l p q f g) (hx : Function.Injective x) (a b : Bool) :
    (part I f g a b).card ≤ 2 := tt_bound _ hx _ _ _ _ _ _ (h.row a b)

theorem Groups.noZero (h : Groups I x r s k l p q f g) (hx : Function.Injective x) :
    I.card ≤ 6 := by
  have D (a b : Bool) (ha : 1 < (part I f g a b).card) :
      A r s (k + bit a) (l + bit b) (p + bit a * (k ^ 2 + k)) (q + bit b * (l ^ 2 + l)) = 0 ∧
        k + bit a + (l + bit b) ≠ 0 := by
    obtain ⟨H, -, H'⟩ := tt_double _ hx _ _ _ _ _ _ (h.row a b) ha
    exact ⟨H, H'⟩
  have Opp (a b : Bool) (ha : 1 < (part I f g a b).card)
      (hb : 1 < (part I f g (!a) (!b)).card) : k + bit a + (l + bit b) = 1 := by
    obtain ⟨h1, hne⟩ := D _ _ ha
    have h2 := (D _ _ hb).1
    have he : (k + bit a + (l + bit b)) ^ 2 * (k + bit a + (l + bit b) + 1) = 0 := by
      unfold A at h1 h2
      cases a <;> cases b <;> simp only [bit, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false] at h1 h2 ⊢ <;>
        linear_combination (norm := (clear * -; grind only)) h1 + h2
    have H := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hne)
    grind only
  have h0 := h.bound hx false false
  have h1 := h.bound hx false true
  have h2 := h.bound hx true false
  have h3 := h.bound hx true true
  have hc := part_count I f g
  by_contra! h7
  by_cases he : k + l = 0
  · have hn : (part I f g false false).card ≤ 1 := by
      by_contra! H; exact (D _ _ H).2 (by simpa [bit] using he)
    have hm : (part I f g true true).card ≤ 1 := by
      by_contra! H; apply (D _ _ H).2; simp [bit]; grind only
    omega
  by_cases h' : k + l = 1
  · have hn : (part I f g false true).card ≤ 1 := by
      by_contra! H; apply (D _ _ H).2; simp [bit]; grind only
    have hm : (part I f g true false).card ≤ 1 := by
      by_contra! H; apply (D _ _ H).2; simp [bit]; grind only
    omega
  have hd : (part I f g false false).card + (part I f g true true).card ≤ 3 := by
    by_contra! H
    exact h' (by simpa [bit] using Opp false false (by omega) (by simp; omega))
  have hr := Opp false true (by omega) (by simp; omega)
  simp [bit] at hr; grind only

theorem Groups.equations (h : Groups I x r s r l (r ^ 4 +
  r ^ 2) q f g) (hx : Function.Injective x) :
    TT.casesTT (part I f g false false).card (part I f g false true).card
      (part I f g true false).card (part I f g true true).card r s l q := by
  have H (a b : Bool) := tt_need _ hx r s l q (bit a) (bit b) (h.row a b)
  exact ⟨H false false, H false true, H true false, H true true⟩

theorem Groups.five (h : Groups I x r s r s (r ^ 4 + r ^ 2) (s ^ 4 + s ^ 2) f g)
    (hx : Function.Injective x) (hr : r ≠ 0) (hs : s ≠ 0) (hc : I.card = 5) :
    r ^ 4 + r = 0 ∧ s ^ 4 + s = 0 ∧ (r + 1) * (s + 1) = 0 :=
  TT.solve5 r s hr hs _ _ _ _ (h.bound hx false false) (h.bound hx false true)
    (h.bound hx true false) (h.bound hx true true) ((part_count I f g).trans hc) (h.equations hx)

theorem Groups.small (h : Groups I x 1 1 1 l p q f g) (hx : Function.Injective x) (hl : l ^ 2 +
  l = 0) :
    I.card ≤ 4 := by
  by_contra! h5
  have H (i) (hi : i ∈ I) : x i ^4 + x i = 0 := by
    have h1 := (tt_reduce (h i hi)).1
    have h2 := congrArg (·^2) h1
    have h3 : l = 0 ∨ l = 1 := by
      have hh : l * (l + 1) = 0 := by linear_combination hl
      rcases mul_eq_zero.mp hh with hh|hh
      · exact Or.inl hh
      · right; grind only
    rcases h3 with rfl | rfl <;> cases hf : f i <;> cases hg : g i <;>
      simp only [hf, hg, bit, Bool.false_eq_true, ite_true, ite_false] at h1 h2 <;> grind only
  have hd := vanishes I hx (X ^ 4 + X) (by compute_degree) h5 (by simpa using H)
  apply one_ne_zero (α := E)
  simpa [coeff_add, coeff_X_pow, coeff_X] using congrArg (fun p : E[X] ↦ p.coeff 4) hd

theorem Groups.six (h : Groups I x r s r l (r ^ 4 + r ^ 2) q f g)
    (hx : Function.Injective x) (hr : r ≠ 0) (hs : s ≠ 0) (hc : I.card = 6) : False := by
  obtain ⟨h1, h2,
    h3⟩ := TT.solve6 r s l q hr hs _ _ _ _ (h.bound hx false false) (h.bound hx false true)
    (h.bound hx true false) (h.bound hx true true) ((part_count I f g).trans hc) (h.equations hx)
  have he : r = 1 := by grind only
  have he' : s = 1 := by grind only
  subst r s
  have hh := h.small hx h3
  omega
end
end Sept.Binary
