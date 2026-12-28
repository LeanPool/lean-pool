/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Expansion

/-! # Recovery with a label and the common phase -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- Apply the turn identified by the sender to the receiver column. -/
def corrected (z y : ℂ) (v : UniformCell2) (a : Fin 4) : UniformCell2 :=
  rotor a (branch z y v a)

theorem correction (z y : ℂ) (v : UniformCell2) (a : Fin 4) :
    corrected z y v a = (-(conj z * y)) • v := by
  rw [corrected, factor, rotor_scale, twice]
  split <;> simp

/-- The residual phase depends only on the two conventions, never on the input. -/
def residual (z y : ℂ) : ℂ := -2 * (conj z * y)

theorem residual_unit {z y : ℂ} (hz : balanced z) (hy : balanced y) :
    conj (residual z y) * residual z y = 1 := by
  calc
    _ = 4 * (conj z * z) * (conj y * y) := by simp [residual, show (2 : ℂ) = 1 + 1 by ring]; ring
    _ = 1 := by rw [hz, hy]; norm_num

theorem common_phase (z y : ℂ) (v : UniformCell2) (a : Fin 4) :
    (2 : ℂ) • corrected z y v a = residual z y • v := by
  rw [correction, smul_smul]
  congr 1
  unfold residual
  ring

/-- Reverse the common phase as well as the normalization. -/
theorem exact_recovery {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (v : UniformCell2) (a : Fin 4) :
    conj (residual z y) • ((2 : ℂ) • corrected z y v a) = v := by
  rw [common_phase, smul_smul, residual_unit hz hy, one_smul]

theorem matched {z : ℂ} (hz : balanced z) (v : UniformCell2) (a : Fin 4) :
    corrected z z v a = (-(1 / 2 : ℂ)) • v := by
  rw [correction, hz]

/-- Twice the unnormalized amplitude with its common minus sign removed. -/
def decode (a : Fin 4) (u : UniformCell2) : UniformCell2 := (-2 : ℂ) • rotor a u

theorem recover {z : ℂ} (hz : balanced z) (v : UniformCell2) (a : Fin 4) :
    decode a (branch z z v a) = v := by
  change (-2 : ℂ) • corrected z z v a = v
  rw [matched hz, smul_smul]
  norm_num

theorem encode_decode {z : ℂ} (hz : balanced z) (a : Fin 4) (u : UniformCell2) :
    branch z z (decode a u) a = u := by
  rw [factor, decode, rotor_scale, twice, hz, smul_smul]
  split <;> norm_num

/-- Every output column can occur at every label for some input. -/
theorem branch_bijective {z : ℂ} (hz : balanced z) (a : Fin 4) :
    Function.Bijective (fun v => branch z z v a) :=
  ⟨(show Function.LeftInverse (decode a) (fun v => branch z z v a) from
    fun v => recover hz v a).injective, fun u => ⟨decode a u, encode_decode hz a u⟩⟩

/-- No linearity or continuity assumption is needed for uniqueness. -/
theorem decoder_unique {z : ℂ} (hz : balanced z) (a : Fin 4)
    (D : UniformCell2 → UniformCell2) (h : ∀ v, D (branch z z v a) = v) :
    D = decode a := by
  funext u
  simpa only [encode_decode hz] using h (decode a u)

theorem decode_injective : Function.Injective decode := by
  intro a b h
  have e := congrFun (congrFun h ![1, 0]) 0
  have f := congrFun (congrFun h ![1, 0]) 1
  fin_cases a <;> fin_cases b <;>
    try rfl
  all_goals
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    have fr := congrArg Complex.re f
    have fi := congrArg Complex.im f
    have both := And.intro (And.intro er ei) (And.intro fr fi)
    norm_num [decode, (turns _).1, (turns _).2.1, (turns _).2.2.1,
      (turns _).2.2.2] at both

/-- A classical message used for exact inversion must distinguish the four labels. -/
theorem message_injective {z : ℂ} (hz : balanced z) {M : Type}
    (send : Fin 4 → M) (D : M → UniformCell2 → UniformCell2)
    (h : ∀ a v, D (send a) (branch z z v a) = v) : Function.Injective send := by
  intro a b e
  apply decode_injective
  rw [← decoder_unique hz a _ (h a), ← decoder_unique hz b _ (h b), e]

theorem message_size {z : ℂ} (hz : balanced z) {M : Type} [Fintype M]
    (send : Fin 4 → M) (D : M → UniformCell2 → UniformCell2)
    (h : ∀ a v, D (send a) (branch z z v a) = v) :
    4 ≤ Fintype.card M := by
  simpa using Fintype.card_le_of_injective send (message_injective hz send D h)

/-- Binary encoding of the four labels. -/
def bits (a : Fin 4) : Bool × Bool :=
  ![(false, false), (false, true), (true, false), (true, true)] a

/-- Read the two message bits in the same order. -/
def label (b : Bool × Bool) : Fin 4 :=
  if b.1 then (if b.2 then 3 else 2) else (if b.2 then 1 else 0)

theorem bits_label (b : Bool × Bool) : bits (label b) = b := by
  rcases b with ⟨_ | _, _ | _⟩ <;> rfl

theorem label_bits (a : Fin 4) : label (bits a) = a := by
  fin_cases a <;> rfl

theorem two_bits {z : ℂ} (hz : balanced z) (v : UniformCell2) (a : Fin 4) :
    decode (label (bits a)) (branch z z v a) = v := by
  rw [label_bits, recover hz]

end C19Teleportation
