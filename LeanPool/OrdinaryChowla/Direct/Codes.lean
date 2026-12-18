/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.System
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite indexing of a family of polynomial orbits

Each family has one fixed observable. Combining finitely many families
retains a logarithmic entropy bound, with constants depending on the
chosen families. The zero word is added separately.
-/

@[expose] public section
open Finset Real
open scoped BigOperators

namespace Chowla.Direct

/-- Logarithmic size parameter for the label sets. -/
noncomputable def size (h : ℕ) (η : ℝ) := 1 + log h + log (1 / η)

lemma one_le_size {h : ℕ} {η : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ size h η := by
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have h2 : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by simpa)
  unfold size
  linarith [log_nonneg h1, log_nonneg h2]

/-- A label determines all values on an initial interval to the stated
accuracy. Labels need not be populated. -/
def LogCodes {X : Type*} (v : X → ℤ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ n : ℕ, log n ≤ C * size h η ∧
      ∃ label : X → Fin n, ∀ x y, label x = label y →
        ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η

/-- A collection of orbits with one common observable. -/
structure Family where
  /-- Parameters indexing this family of words. -/
  Param : Type
  /-- Complex sequence on the integers associated to each parameter. -/
  word : Param → ℤ → ℂ
  bounded : ∀ x t, ‖word x t‖ ≤ 1
  affine : ∀ x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word y n = word x (u + p * n)

namespace Family

variable {ι : Type*} (W : ι → Family)

/-- A choice of family and word with an extra index for the zero sequence. -/
abbrev Index := Option (Σ i, (W i).Param)

/-- Sequence represented by an index, with `none` representing zero. -/
def value : Index W → ℤ → ℂ
  | none => 0
  | some ⟨i, x⟩ => (W i).word x

/-- Test source obtained by adjoining zero to all the families. -/
def source : Wave.Source where
  tests := Set.range (value W)
  zero := ⟨none, rfl⟩
  bound := by
    rintro _ ⟨_ | ⟨i, x⟩, rfl⟩ t
    · simp [value]
    · exact (W i).bounded x t
  affine := by
    rintro _ u p hp ⟨_ | ⟨i, x⟩, rfl⟩
    · exact ⟨none, rfl⟩
    · obtain ⟨y, hy⟩ := (W i).affine x u p hp
      exact ⟨some ⟨i, y⟩, funext hy⟩

lemma mem_source (i : ι) (x : (W i).Param) :
    (W i).word x ∈ (source W).tests := ⟨some ⟨i, x⟩, rfl⟩

theorem logCodes [Finite ι] (hc : ∀ i, LogCodes (W i).word) :
    LogCodes (value W) := by
  let _ := Fintype.ofFinite ι
  choose C hC hlabels using hc
  let B := ∑ i, C i
  let K := (Fintype.card ι : ℝ) + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun i _ => (hC i).le
  refine ⟨B + K, by linarith, ?_⟩
  intro h hh η hη hη1
  let R := size h η
  have hR : 1 ≤ R := one_le_size hh hη hη1
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  choose n hn tag htag using fun i => hlabels i h hh η hη hη1
  let Y := Option (Σ i, Fin (n i))
  let f : Index W → Y
    | none => none
    | some ⟨i, x⟩ => some ⟨i, tag i x⟩
  refine ⟨Fintype.card Y, ?_, (Fintype.equivFin Y) ∘ f, ?_⟩
  · apply (log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card Y)).mpr
    have hbound (i : ι) : (n i : ℝ) ≤ exp (B * R) := by
      apply le_exp_of_log_le
      exact (hn i).trans (mul_le_mul_of_nonneg_right
        (single_le_sum (f := C) (fun j _ => (hC j).le) (mem_univ i)) hR0)
    have h1 : 1 ≤ exp (B * R) := one_le_exp_iff.mpr (mul_nonneg hB hR0)
    have hK' : K ≤ exp (K * R) :=
      (le_mul_of_one_le_right (by linarith) hR).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ = (∑ i, (n i : ℝ)) + 1 := by simp [Y, Fintype.card_sigma]
      _ ≤ (∑ _i : ι, exp (B * R)) + exp (B * R) :=
        add_le_add (sum_le_sum fun i _ => hbound i) h1
      _ = exp (B * R) * K := by simp [K]; ring
      _ ≤ exp (B * R) * exp (K * R) := mul_le_mul_of_nonneg_left hK' (exp_pos _).le
      _ = _ := by rw [← exp_add, ← add_mul]
  · intro x y hxy t ht
    have he : f x = f y := (Fintype.equivFin Y).injective hxy
    rcases x with _ | ⟨i, x⟩ <;> rcases y with _ | ⟨j, y⟩
    · simpa only [value, sub_self, norm_zero] using hη.le
    · cases he
    · cases he
    · have hsig : (⟨i, tag i x⟩ : Σ i, Fin (n i)) = ⟨j, tag j y⟩ := Option.some.inj he
      obtain ⟨rfl, hxy'⟩ := Sigma.mk.inj hsig
      exact htag i x y (eq_of_heq hxy') t ht

end Family
end Chowla.Direct
