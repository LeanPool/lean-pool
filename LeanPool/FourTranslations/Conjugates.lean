/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

/-
Adapted from version 1.1.0 of * A four - piece lower bound for dissections between noncongruent
regular polygons*, https://github.com / kanicoro0 / regular - polygon - dissection / tree/
757b4a18eea87584707afe09edc34cd3d36325cd, under Apache 2.0. The upstream port isolates the
cyclotomic sign argument and transports a square under the two embeddings.
-/

public import LeanPool.FourTranslations.Cotangent
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.AdjoinRoot

/-! # Comparing two embeddings of a cyclotomic field

Use a pair of embeddings into the complex numbers. There is no need to
extend their action to an automorphism of the ambient complex field.
-/
@[expose] public section

namespace FourTranslations
open scoped ComplexConjugate Real
noncomputable section
namespace Conjugates
open Polynomial


variable {E : Type} [Field E] {i j : E →+* ℂ}

/-- A point of the graph of two embeddings. -/
def Links (i j : E →+* ℂ) (x y : ℂ) : Prop := ∃ a, i a = x ∧ j a = y

namespace Links
variable {x y u v : ℂ}

theorem unique (a : Links i j x y) (b : Links i j x v) : y = v := by
  classical
  obtain ⟨z, eq, rfl⟩ := a
  obtain ⟨w, eq', rfl⟩ := b
  exact congrArg j (i.injective (eq.trans eq'.symm))

theorem congr (a : Links i j x y) (l : x = u) (r : y = v) : Links i j u v := l ▸ r ▸ a

theorem nat (n : ℕ) : Links i j n n := ⟨n, map_natCast i _, map_natCast j _⟩
theorem one : Links i j 1 1 := ⟨1, map_one _, map_one _⟩
theorem two : Links i j 2 2 := ⟨2, map_ofNat _ _, map_ofNat _ _⟩

theorem add (a : Links i j x y) (b : Links i j u v) : Links i j (x + u) (y + v) := by
  classical
  obtain ⟨z, rfl, rfl⟩ := a
  obtain ⟨w, rfl, rfl⟩ := b
  exact ⟨z + w, map_add _ _ _, map_add _ _ _⟩

theorem sub (a : Links i j x y) (b : Links i j u v) : Links i j (x - u) (y - v) := by
  classical
  obtain ⟨z, rfl, rfl⟩ := a
  obtain ⟨w, rfl, rfl⟩ := b
  exact ⟨z - w, map_sub _ _ _, map_sub _ _ _⟩

theorem mul (a : Links i j x y) (b : Links i j u v) : Links i j (x * u) (y * v) := by
  classical
  obtain ⟨z, rfl, rfl⟩ := a
  obtain ⟨w, rfl, rfl⟩ := b
  exact ⟨z * w, map_mul _ _ _, map_mul _ _ _⟩

theorem div (a : Links i j x y) (b : Links i j u v) : Links i j (x / u) (y / v) := by
  classical
  obtain ⟨z, rfl, rfl⟩ := a
  obtain ⟨w, rfl, rfl⟩ := b
  exact ⟨z / w, map_div₀ _ _ _, map_div₀ _ _ _⟩

theorem pow (a : Links i j x y) (n : ℕ) : Links i j (x ^ n) (y ^ n) := by
  classical
  obtain ⟨z, rfl, rfl⟩ := a
  exact ⟨z ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem inv (a : Links i j x y) : Links i j x⁻¹ y⁻¹ := by
  classical
  obtain ⟨z, rfl, rfl⟩ := a
  exact ⟨z⁻¹, map_inv₀ _ _, map_inv₀ _ _⟩

theorem star_unit (a : Links i j x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Links i j (conj x) (conj y) :=
  a.inv.congr (Complex.inv_eq_conj hx) (Complex.inv_eq_conj hy)

end Links

/-- Real numbers with a real image under the second embedding. -/
def realImage (i j : E →+* ℂ) : Subfield ℝ :=
  ((Complex.ofRealHom.fieldRange.comap j).map i).comap Complex.ofRealHom

/-- The real numbers on which both embeddings agree. -/
def fixed (i j : E →+* ℂ) : Subfield ℝ :=
  ((i.eqLocusField j).map i).comap Complex.ofRealHom

theorem mem_real {x : ℝ} : x ∈ realImage i j ↔ ∃ y : ℝ, Links i j x y := by
  classical
  constructor
  · rintro ⟨z, ⟨y, e⟩, h⟩
    exact ⟨y, z, h, e.symm⟩
  rintro ⟨y, z, h, e⟩
  exact ⟨z, ⟨y, e.symm⟩, h⟩

theorem mem_fixed {x : ℝ} : x ∈ fixed i j ↔ Links i j x x := by
  classical
  constructor
  · rintro ⟨z, e, h⟩
    exact ⟨z, h, (show i z = j z from e).symm.trans h⟩
  rintro ⟨z, h, e⟩
  exact ⟨z, h.trans e.symm, h⟩

theorem step_primitive {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (step n) n := by
  classical
  convert Complex.isPrimitiveRoot_exp n h.ne' using 1
  rw [step, rot, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  congr 1
  ring

/-- Two embeddings of the same adjoined root. -/
theorem pair {n s : ℕ} (hn : 0 < n) (hs : s.Coprime n) :
    ∃ (E : Type) (_ : Field E) (i j : E →+* ℂ), Links i j (step n) (step n ^ s) := by
  classical
  let P := cyclotomic n ℚ
  have irr : Irreducible P := cyclotomic.irreducible_rat hn
  let _ : Fact (Irreducible P) := ⟨irr⟩
  let _ : NeZero (n : ℚ) := ⟨by positivity⟩
  have root (z : ℂ) (h : IsPrimitiveRoot z n) : aeval z P = 0 := by
    rw [show P = _ from h.minpoly_eq_cyclotomic_of_irreducible irr, minpoly.aeval]
  have a := root _ (step_primitive hn)
  have b := root _ ((step_primitive hn).pow_of_coprime _ hs)
  exact ⟨AdjoinRoot P, inferInstance, AdjoinRoot.lift (algebraMap ℚ ℂ) _ a,
    AdjoinRoot.lift (algebraMap ℚ ℂ) _ b, AdjoinRoot.root P, AdjoinRoot.lift_root a,
    AdjoinRoot.lift_root b⟩

theorem step_pow (n q : ℕ) : step n ^ q = rot (2 * (q : ℝ) / n * π) := by
  classical
  rw [step, rot,← Complex.exp_natCast_mul, rot]
  push_cast
  congr 1
  ring

theorem step_reduce {m q : ℕ} (hq : 0 < q) : step (m * q) ^ q = step m := by
  classical
  rw [step_pow, step, Nat.cast_mul, mul_div_mul_right _ _ (by positivity : (q : ℝ) ≠ 0)]

theorem step_mod {n : ℕ} (hn : 0 < n) (q : ℕ) : step n ^ q = step n ^ (q % n) := by
  classical
  have := pow_mod_orderOf (step n) q
  rw [(step_primitive hn).eq_orderOf.symm] at this
  exact this.symm

@[simp] theorem step_four : step 4 = Complex.I := by
  apply Complex.ext <;> simp [step, show 2 / (4 : ℝ) * π = π / 2 by ring]

namespace Links

theorem reduce {m n s : ℕ} (a : Links i j (step n) (step n ^ s))
    (hn : 0 < n) (d : m ∣ n) : Links i j (step m) (step m ^ s) := by
  classical
  obtain ⟨q, rfl⟩ := d
  have hq := Nat.pos_of_mul_pos_left hn
  have e := step_reduce (m := m) hq
  apply (a.pow q).congr e
  rw [← pow_mul, Nat.mul_comm s, pow_mul, e]

theorem fourth {w : ℂ} (a : Links i j Complex.I w) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Links i j Complex.I ((ε : ℂ) * Complex.I) := by
  classical
  have e : w ^ 2 = Complex.I ^ 2 := by
    have h : Links i j (-1) (-1) := ⟨-1, by simp, by simp⟩
    rw [Complex.I_sq]
    exact ((a.pow 2).congr Complex.I_sq rfl).unique h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl | rfl
  · exact ⟨1,.inl rfl, by simpa using a⟩
  exact ⟨-1,.inr rfl, by simpa using a⟩

variable {x y : ℂ} {ε : ℝ} (a : Links i j x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
  (sign : ε = 1 ∨ ε = -1) (hi : Links i j Complex.I ((ε : ℂ) * Complex.I))

include a hx hy in
theorem re : Links i j x.re y.re := by
  classical
  have f (z : ℂ) : (z + conj z) / 2 = (z.re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  exact ((a.add (a.star_unit hx hy)).div two).congr (f x) (f y)

include a hx hy sign hi

theorem im : Links i j x.im (↑(ε * y.im) : ℂ) := by
  classical
  have f (z : ℂ) : (z - conj z) / (2 * Complex.I) = (z.im : ℂ) := by
    rw [Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    apply (div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mpr
    ring
  apply ((a.sub (a.star_unit hx hy)).div (two.mul hi)).congr (f x)
  rcases sign with rfl | rfl <;> simp [f, div_neg]

theorem cot : Links i j (slope x) (↑(ε * slope y) : ℂ) := by
  classical
  have b := (one.add (a.re hx hy)).div (a.im hx hy sign hi)
  rcases sign with rfl | rfl <;> simpa [slope, div_neg] using b

omit a hx hy

include sign hi in
theorem real_turn {m : ℕ} {z : ℂ} (a : Links i j (step m) z) (hz : ‖z‖ = 1) :
    2 / (m : ℝ) ∈ allowed (realImage i j) :=
  ⟨mem_real.mpr ⟨_, a.re (rot_norm _) hz⟩, mem_real.mpr ⟨_, a.im (rot_norm _) hz sign hi⟩⟩

omit sign hi in
theorem fixed_turn {m : ℕ} (a : Links i j (step m) (step m))
    (hI : Links i j Complex.I Complex.I) : 2 / (m : ℝ) ∈ allowed (fixed i j) := by
  classical
  have b := a.im (rot_norm _) (rot_norm _) (ε := 1) (.inl rfl) (by simpa using hI)
  rw [one_mul] at b
  exact ⟨mem_fixed.mpr (a.re (rot_norm _) (rot_norm _)), mem_fixed.mpr b⟩

end Links

end Conjugates
end
end FourTranslations
