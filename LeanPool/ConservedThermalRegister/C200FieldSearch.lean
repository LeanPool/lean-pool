/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BinaryWords
public import Mathlib.Algebra.Field.IsField

/-! # Binary-field construction by certified finite searches
The native alphabet is enumerated by appending each bit, not via a choice-based
finite-field instance.  Quotients appear only in the correctness theorem. -/

@[expose] public section

namespace C200.Coding.Resource.Binary
open Polynomial
/-- All words in a deterministic two-way extension order. -/
def alphabet : (w : ℕ) → List (Word w)
  | 0 => [#v[]]
  | w + 1 => let a := alphabet w; a.map (fun x => x.push 0) ++ a.map (fun x => x.push 1)
theorem alphabet_length (w : ℕ) : (alphabet w).length = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [alphabet, ih, pow_succ, Nat.mul_two]
theorem mem_alphabet {w : ℕ} (a : Word w) : a∈alphabet w := by
  induction w with
  | zero => have : a = #v[] := by ext i hi; omega
            simp [alphabet, this]
  | succ w ih =>
    have h : a.back = 0 ∨ a.back = 1 := by
      generalize a.back = b; fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hp := Vector.push_pop_back a
    obtain h|h := h
    · rw [h] at hp; simp only [alphabet, List.mem_append, List.mem_map]
      exact Or.inl ⟨a.pop, ih _, hp⟩
    · rw [h] at hp; simp only [alphabet, List.mem_append, List.mem_map]
      exact Or.inr ⟨a.pop, ih _, hp⟩
/-- All-zero word. -/
def zeroWord (w : ℕ) : Word w := Vector.replicate w 0
/-- Truncated unit (positive widths give a genuine unit word). -/
def oneWord (w : ℕ) : Word w := Vector.ofFn fun i => if i.val = 0 then 1 else 0
theorem val_zero {w : ℕ} (g : Word w) : val g (zeroWord w) = 0 := by
  have : vpoly (zeroWord w) = 0 := by ext i; by_cases h : i < w <;> simp [vector_coeff, zeroWord, h]
  simp [val, this]
theorem val_one {w : ℕ} (hw : 0 < w) (g : Word w) : val g (oneWord w) = 1 := by
  have : vpoly (oneWord w) = 1 := by
    ext i
    by_cases hi : i = 0
    · subst i; simp [vector_coeff, oneWord, hw]
    · by_cases hh : i < w <;> simp [vector_coeff, oneWord, hi, hh, coeff_one]
  simp [val, this]
/-- Search the full word alphabet for a multiplicative inverse. -/
def seek {w : ℕ} (g a : Word w) : Option (Word w) :=
  (alphabet w).find? fun b => decide ((multiply g a b).1 = oneWord w)
/-- Test a modulus: every nonzero residue must have an inverse. -/
def accepted {w : ℕ} (g : Word w) : Bool :=
  (alphabet w).all fun a => decide (a = zeroWord w) || (seek g a).isSome
/-- Retrieve the first accepted monic modulus at this width. -/
def fieldSearch (w : ℕ) : Option (Word w) := (alphabet w).find? accepted
theorem seek_spec {w : ℕ} (g a : Word w) : (seek g a).isSome = true ↔
    ∃ b, (multiply g a b).1 = oneWord w := by
  simp [seek, List.find?_isSome, mem_alphabet]
theorem accepted_iff {w : ℕ} (hw : 0 < w) (g : Word w) :
    accepted g = true ↔ IsField (AdjoinRoot (modulus g)) := by
  have hn : Nontrivial (AdjoinRoot (modulus g)) :=
    AdjoinRoot.nontrivial _ (by rw [mod_degree]; exact_mod_cast Nat.ne_of_gt hw)
  constructor
  · intro h
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro x hx
    obtain ⟨a, rfl⟩ := (word_bijective g).surjective x
    have ha : a ≠ zeroWord w := by intro ha; exact hx (ha ▸ val_zero g)
    have ht := (List.all_eq_true.mp h) a (mem_alphabet a)
    have hs : (seek g a).isSome = true := by simpa [ha] using ht
    obtain ⟨b, hb⟩ := (seek_spec g a).mp hs
    exact ⟨val g b, ((multiply_spec g a b).1).symm.trans ((congrArg (val g) hb).trans (val_one hw
      g))⟩
  · intro h; apply List.all_eq_true.mpr; intro a _
    by_cases ha : a = zeroWord w
    · simp [ha]
    simp only [ha, decide_false, Bool.false_or]
    apply (seek_spec g a).mpr
    have hn' : val g a ≠ 0 := fun hz => ha ((word_bijective g).injective (hz.trans (val_zero
      g).symm))
    obtain ⟨v, hv⟩ := h.mul_inv_cancel hn'
    obtain ⟨b, rfl⟩ := (word_bijective g).surjective v
    exact ⟨b, (word_bijective g).injective (((multiply_spec g a b).1).trans (hv.trans (val_one hw
      g).symm))⟩
/-- Existence uses a finite-field primitive element purely as a proof of totality.
No minpoly or power-basis choice is evaluated by the native search. -/
theorem fieldSearch_total {w : ℕ} (hw : 0 < w) : (fieldSearch w).isSome = true := by
  classical
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 w)
  let P := minpoly (ZMod 2) b.gen
  have hm : P.Monic := minpoly.monic b.isIntegral_gen
  have hd : P.natDegree = w := b.natDegree_minpoly.trans (b.finrank.symm.trans
    (GaloisField.finrank 2 hw.ne'))
  let g : Word w := Vector.ofFn fun i => P.coeff i.val
  have hop : modulus g = P := by simpa [modulus, g, vpoly] using monic_split P hm hd
  let : Fact (Irreducible (modulus g)) := ⟨hop ▸ minpoly.irreducible b.isIntegral_gen⟩
  apply List.find?_isSome.mpr
  exact ⟨g, mem_alphabet g, (accepted_iff hw g).mpr (Field.toIsField _)⟩
/-- The chosen bit vector defines a finite field, never a reducible quotient. -/
theorem fieldSearch_sound {w : ℕ} (hw : 0 < w) {g : Word w} (hg : fieldSearch w = some g) :
    IsField (AdjoinRoot (modulus g)) :=
  (accepted_iff hw g).mp (List.find?_some hg)
end C200.Coding.Resource.Binary
