/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Axis

/-! # The cabin state type and its ports -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

/-- The internal state type with an index, two bits, an auxiliary `T` and twelve spare registers of
size `n*n`. -/
@[internal] def Cabin (n : ℕˢ) (T : Obj.{0}) : Obj :=
  (HFin n ×ᵢ fixed Bool) ×ᵢ fixed Bool ×ᵢ T ×ᵢ (fixed (Fin 12) ⟶ᵢ HFin (n*n))

/-- A port from `S` onto a cabin. -/
abbrev Air (S : Obj.{0}) (n : ℕˢ) (T : Obj.{0}) : Type :=
  HP S (Cabin n T)

instance {n : ℕˢ} {T : Obj.{0}} [HIdx T] : HIdx (Cabin n T) :=
  ⟨★ᵢ[T](inferInstance), ★ᵢ[T](inferInstance)⟩

variable {S T : Obj.{0}} {n : ℕˢ}

namespace Air

/-- The port onto the index and first bit of a cabin. -/
@[internal] def mix (a : Air S n T) : HP S (HFin n ×ᵢ fixed Bool) :=
  ★(a.sub .fst)

/-- The port onto the second bit of a cabin. -/
@[internal] def probe (a : Air S n T) : HP S (fixed Bool) :=
  ★(a.sub (.sub .snd .fst))

/-- The port onto the auxiliary component `T` of a cabin. -/
@[internal] def tank (a : Air S n T) : HP S T :=
  ★(a.sub (.sub .snd (.sub .snd .fst)))

/-- The port onto the `i`-th spare register, of size `n*n`. -/
@[internal] def spare (a : Air S n T) (i : fixed (Fin 12)) : HP S (HFin (n*n)) :=
  ★(a.sub (.sub .snd (.sub .snd (.sub .snd (.coord _ i)))))

/-- A port of size `m`, a divisor of `n*n`, taken inside the `i`-th spare register. -/
@[internal] def wing (a : Air S n T) (i : fixed (Fin 12)) {m : ℕˢ} (h : m ∣ n * n) :
    HP S (HFin m) :=
  hpSub (a.spare i) ★(Classical.choice (Port.exists_port (by simpa using h)))

example (a : Air S n T) : HP S (HFin (n*n)) := a.spare 1

variable (a : Air S n T) (i : fixed (Fin 12))

lemma orth_mix_probe : hpOrth a.mix a.probe := by
  standardize
  exact (Port.fst_orth_snd.sub_right _).inside _

lemma orth_mix_tank : hpOrth a.mix a.tank := by
  standardize
  exact (Port.fst_orth_snd.sub_right _).inside _

lemma orth_probe_tank : hpOrth a.probe a.tank := by
  standardize
  exact ((Port.fst_orth_snd.sub_right _).inside _).inside _

lemma orth_mix_spare : hpOrth a.mix (a.spare i) := by
  standardize
  exact (Port.fst_orth_snd.sub_right _).inside _

lemma orth_probe_spare : hpOrth a.probe (a.spare i) := by
  standardize
  exact ((Port.fst_orth_snd.sub_right _).inside _).inside _

lemma orth_tank_spare : hpOrth a.tank (a.spare i) := by
  standardize
  exact (((Port.fst_orth_snd.sub_right _).inside _).inside _).inside _

variable {i}

lemma orth_spare {j : fixed (Fin 12)} (h : i ≠ j) : hpOrth (a.spare i) (a.spare j) := by
  standardize with h
  exact ((((Port.coord_orth _ h).inside _).inside _).inside _).inside _

end Air

lemma hpOrth.sub_left {A B C : Obj.{0}} {x : HP S A} {y : HP S B}
    (h : hpOrth x y) (z : HP A C) : hpOrth (hpSub x z) y := by
  standardize with h
  exact h.sub_left _

lemma hpOrth.sub_right {A B C : Obj.{0}} {x : HP S A} {y : HP S B}
    (h : hpOrth x y) (z : HP B C) : hpOrth x (hpSub y z) :=
  (h.symm.sub_left z).symm

namespace Air

variable (a : Air S n T) (i : fixed (Fin 12)) {m : ℕˢ} (h : m ∣ n * n)

lemma orth_mix_wing : hpOrth a.mix (a.wing i h) :=
  (a.orth_mix_spare i).sub_right _

lemma orth_probe_wing : hpOrth a.probe (a.wing i h) :=
  (a.orth_probe_spare i).sub_right _

lemma orth_tank_wing : hpOrth a.tank (a.wing i h) :=
  (a.orth_tank_spare i).sub_right _

variable {i h}

lemma orth_wing {j : fixed (Fin 12)} {m' : ℕˢ} {h' : m' ∣ n * n} (hne : i ≠ j) :
    hpOrth (a.wing i h) (a.wing j h') :=
  ((a.orth_spare hne).sub_left _).sub_right _

end Air

/-- The identity port of the cabin onto itself. -/
@[internal] def cabinAir (n : ℕˢ) (T : Obj.{0}) : Air (Cabin n T) n T :=
  ★(Port.full (Equiv.refl _))

lemma hcard_Cabin :
    hcard (Cabin n T) = (n*2) * (2 * (hcard T * (n*n)^(12:ℕ))) := by
  standardize
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  simp

end OAI.NumberTheory.RankCircuits.Pas
