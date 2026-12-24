/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdFixedGrid
public import Mathlib.Algebra.Order.Floor.Semifield

/-! # Three-pass integer cold row assembly
The Gaussian endpoints are each evaluated once into two dense signed vectors and an
origin cell; the full-partition upper bound is summed once; all digits and their residual
are then computed once. No rational divisions or transcendental calls occur after
coefficient generation. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset
/-- Dense native storage preserving both signs and the independent zero site. -/
structure SiteArray (A : Type) (b : ℕ) where
  /-- The entry for the zero rotor value. -/
  origin : A
  /-- The entries for positive rotor values. -/
  pos : Vector A b
  /-- The entries for negative rotor values. -/
  neg : Vector A b
/-- Evaluate exactly one function application per cell into persistent dense arrays. -/
def SiteArray.build {A : Type} {b : ℕ} (f : Sites b → A) : SiteArray A b :=
  ⟨f none, Vector.ofFn (fun i => f (some (i, true))),
    Vector.ofFn (fun i => f (some (i, false)))⟩
/-- Read back the uniquely addressed signed cell. -/
def SiteArray.get {A : Type} {b : ℕ} (a : SiteArray A b) : Sites b → A
  | none => a.origin
  | some (i, true) => a.pos[i]
  | some (i, false) => a.neg[i]
@[simp]
theorem SiteArray.get_build {A : Type} {b : ℕ} (f : Sites b → A) (i : Sites b) :
    (SiteArray.build f).get i = f i := by
  cases i with
  | none => rfl
  | some x => obtain ⟨j, k⟩ := x; cases k <;> simp [SiteArray.build, SiteArray.get]
/-- Positive partition tick count on the single common grid; the first term includes
both geometric tails and so must not be silently rounded down. -/
def denTicks {b : ℕ} (v : Sites b → ℕ × ℕ) : ℕ :=
  2 * shortTicks b + ∑ i, (v i).2
/-- One Euclidean division, rounding down, per retained Gaussian digit. -/
def remTicks {b : ℕ} (N U : ℕ) (v : Sites b → ℕ × ℕ) (i : Sites b) : ℕ :=
  (N * (v i).1) / U
/-- True three-pass cached construction of a full normalized lattice row. -/
def buildColdRow (B : Box) (b : ℕ) : SiteArray ℕ b :=
  let v := SiteArray.build (fixedCell B b)
  let U := denTicks v.get;
  let N := 2 ^ b
  let a := SiteArray.build (remTicks N U v.get)
  let residual := N - ∑ i, a.get i
  SiteArray.build (fun i => a.get i + if i = none then residual else 0)
private theorem denTicks_pos {b : ℕ} (v : Sites b → ℕ × ℕ) : 0 < denTicks v := by
  dsimp [denTicks, shortTicks]; positivity
private theorem denTicks_eq {B : Box} (lo : 0 < B.cold) (hi : 0 < B.hot) (b : ℕ) :
    (denTicks (fixedCell B b) : ℚ) / gridSize b = partitionUp b (nativeCell B b b) :=
  by
  let v := fixedCell B b; let cell := nativeCell B b b
  have val (i) : ((v i).2 : ℚ) / gridSize b = (cell i).2 :=
    congrArg Prod.snd (fixedCell_decode lo hi b i)
  have st : (shortTicks b : ℚ) / gridSize b = (1 / 2 : ℚ) ^ b := by
    rw [scale_split, div_pow, one_pow]; push_cast; field_simp [shortTicks]
  dsimp [denTicks, partitionUp]
  push_cast
  rw [add_div, Finset.sum_div,
    show (2 : ℚ) * shortTicks b / gridSize b = 2 * ((shortTicks b : ℚ) / gridSize b) by ring,
    st]
  exact congrArg (2 * (1 / 2 : ℚ) ^ b + ·) (sum_congr rfl fun i _ => val i)
private theorem rawDigits_eq {B : Box} (lo : 0 < B.cold) (hi : 0 < B.hot) (b : ℕ)
    (i : Sites b) :
    remTicks (2 ^ b) (denTicks (fixedCell B b)) (fixedCell B b) i =
      digits (nativeCell B b b) (2 ^ b) i :=
  by
  let v := fixedCell B b; let cell := nativeCell B b b; let U := denTicks v;
  let N : ℕ := 2 ^ b
  have coeff : ((v i).1 : ℚ) / gridSize b = (cell i).1 :=
    congrArg Prod.fst (fixedCell_decode lo hi b i)
  have den : (U : ℚ) / gridSize b = partitionUp b cell := denTicks_eq lo hi b
  have sp : 0 < (gridSize b : ℚ) := by dsimp [gridSize]; positivity
  have up : 0 < (U : ℚ) := by exact_mod_cast denTicks_pos v
  change N * (v i).1 / U = ⌊(N : ℚ) * (max 0 (cell i).1 / partitionUp b cell)⌋₊
  rw [← coeff, ← den, max_eq_right (by positivity),
    show
      (N : ℚ) * (((v i).1 / gridSize b) / ((U : ℚ) / gridSize b)) =
        (N * (v i).1 : ℕ) / (U : ℚ)
      by push_cast; field_simp]
  rw [Nat.floor_div_natCast, Nat.floor_natCast]
/-- The actual emitted integer array agrees with the row of the true-law DigitCertificate
at every lattice point, not just with the ordered list of its probabilities. -/
theorem buildColdRow_eq {B : Box} (lo : 0 < B.cold) (hi : 0 < B.hot) (b : ℕ) (i : Sites b) :
    (buildColdRow B b).get i = filled (nativeCell B b b) (2 ^ b) i :=
  by
  have v : (SiteArray.build (fixedCell B b)).get = fixedCell B b :=
    funext (SiteArray.get_build _)
  simp only [buildColdRow, SiteArray.get_build, v, rawDigits_eq lo hi, filled]
/-- Operand bounds for every Euclidean digit read, explicitly before division. -/
theorem row_operand_size {B : Box} (lo : 0 < B.cold) (hi : 0 < B.hot) (b : ℕ) :
    0 < denTicks (fixedCell B b) ∧
      denTicks (fixedCell B b) ≤ (2 * b + 3) * gridSize b ∧
        ∀ i : Sites b, 2 ^ b * (fixedCell B b i).1 ≤ 2 ^ (b + (b + (b + 1) + 4)) :=
  by
  have card : Fintype.card (Sites b) = 2 * b + 1 := by simp [Sites, Nat.mul_comm]
  have s : shortTicks b ≤ gridSize b := by
    rw [scale_split]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨denTicks_pos _, ?_, ?_⟩
  · have bound := sum_le_sum (s := univ) (fun (i : Sites b) _ => (fixedCell_size lo hi b i).2)
    simp only [sum_const, card_univ, card, nsmul_eq_mul] at bound
    dsimp [denTicks]
    nlinarith [Nat.mul_le_mul_left 2 s]
  · intro i
    rw [pow_add]; exact Nat.mul_le_mul_left _ (fixedCell_size lo hi b i).1
end C200.Coding.Resource
