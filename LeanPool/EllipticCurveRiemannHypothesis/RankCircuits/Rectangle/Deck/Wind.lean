/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Deck.Ink
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Winds: unit scalars at each chip and their operators -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

/-- A choice, at every chip of the atlas, of a unit of the local field. -/
@[reducible] def Wind := ∀ c : A.Chip, c.P.Fˣ

variable {A} {I : Type}
namespace Wind

/-- The pointwise product of two winds. -/
def mul (a b : A.Wind) : A.Wind := a*b
/-- The wind equal to `1` at every chip. -/
def one : A.Wind := 1
/-- The pointwise inverse of a wind. -/
def inv (a : A.Wind) : A.Wind := a⁻¹

/-- Scalar pen. -/
def pen (a : A.Wind) : A.Rod I I :=
  fun c => (a c : c.P.F) • LinearMap.id

lemma comm (a : A.Wind) (r : A.Rod I I) : Rod.comp (pen a) r = Rod.comp r (pen a) := by
  funext c; apply LinearMap.ext; intro x
  exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) _ _ _).map_smul
    (r c) (a c : c.P.F) x).symm

end Wind

end Atlas
end

namespace Params
variable (z : Params) {p : HPrime}

/-- The internal object of winds of the atlas at the prime `p`. -/
@[internal] def winds (p : HPrime) := ★[A := z.atlas p](A.Wind)

/-- The type of elements of the internal object of winds at `p`. -/
abbrev Wind (p) := (z.winds p).El
variable {z}

namespace Wind
instance : One (z.Wind p) := ⟨★(Atlas.Wind.one)⟩
instance : Mul (z.Wind p) := ⟨fun a b => ★(Atlas.Wind.mul a b)⟩
instance : Inv (z.Wind p) := ⟨fun a => ★(Atlas.Wind.inv a)⟩

instance : CommGroup (z.Wind p) where
  mul_one := by standardize; exact mul_one
  one_mul := by standardize; exact one_mul
  mul_assoc := by standardize; exact mul_assoc
  mul_comm := by standardize; exact mul_comm
  inv_mul_cancel := by standardize; exact inv_mul_cancel

/-- The operator given by multiplication by the wind `a`. -/
@[internal] def pen (a : z.Wind p) : z.Pen p := ★(Atlas.Wind.pen a)

variable (a b : z.Wind p)

lemma pen_mul : (a*b).pen = a.pen*b.pen := by
  standardize
  funext c; apply LinearMap.ext; intro x
  exact mul_smul (a c : c.P.F) (b c : c.P.F) x
lemma pen_one : (1 : z.Wind p).pen = 1 := by
  standardize
  funext c; apply LinearMap.ext; intro x
  exact one_smul c.P.F x

lemma comm (r : z.Pen p) : a.pen*r = r*a.pen := by
  standardize; exact Atlas.Wind.comm ..

end Wind

/-- The image of the lattice family `K` under multiplication by the wind `a`. -/
@[internal] abbrev Wind.blow (a : z.Wind p) (K : z.soil p) := a.pen.send K

/-- `a ◃ K` is notation for `Wind.blow a K`, the image of the lattice family `K` under
multiplication by `a`. -/
scoped infixr:73 " ◃ " => Wind.blow

namespace Wind
variable (a b : z.Wind p) (K L : z.soil p) (r : z.Pen p)

lemma send (K) : a.pen.send K = a ◃ K := rfl
lemma mul : (a*b) ◃ K = a ◃ b ◃ K := by rw [blow,pen_mul,Rod.mul_send]
lemma one : 1 ◃ K = K := by rw [blow,pen_one,Rod.one_send]
lemma inv : a⁻¹ ◃ a ◃ K = K := by rw [← mul,inv_mul_cancel,one]
lemma inv' : a ◃ a⁻¹ ◃ K = K := by rw [← mul,mul_inv_cancel,one]

lemma mono : Monotone (blow a) := a.pen.send_mono
lemma le_iff : a ◃ K ≤ a ◃ L ↔ K ≤ L := by
  exact ⟨fun h => by simpa [inv] using (a⁻¹).mono h, fun h => a.mono h⟩

lemma le_left : a ◃ K ≤ L ↔ K ≤ a⁻¹ ◃ L := by rw [← a.le_iff K,a.inv']
lemma le_right : K ≤ a ◃ L ↔ a⁻¹ ◃ K ≤ L := by rw [← a.le_iff (a⁻¹ ◃ _),a.inv']

lemma pull : a.pen.pull K = a⁻¹ ◃ K := by
  apply eq_of_forall_le_iff; intro; rw [← le_left, ← send,Rod.adjoint]

lemma sup : a ◃ (K ⊔ L) = a ◃ K ⊔ a ◃ L := a.pen.send_sup ..
lemma inf : a ◃ (K ⊓ L) = a ◃ K ⊓ a ◃ L := by
  apply eq_of_forall_le_iff; intro; simp only [_root_.le_inf_iff,a.le_right]

lemma swap : a ◃ b ◃ K = b ◃ a ◃ K := by rw [← mul,mul_comm,mul]

lemma send_blow : r.send (a ◃ K) = a ◃ r.send K := by
  rw [← send, ← Rod.mul_send, ← comm,Rod.mul_send]
lemma pull_blow : r.pull (a ◃ K) = a ◃ r.pull K := by
  apply eq_of_forall_le_iff; intro; rw [← Rod.adjoint,le_right, ← send_blow,Rod.adjoint,
    ← le_right]
lemma sends : r.Sends (a ◃ K) (a ◃ L) ↔ r.Sends K L := by
  rw [← Rod.send_iff,send_blow,le_iff,Rod.send_iff]

lemma vol : z.vol (a ◃ K) (a ◃ L) = z.vol K L := by
  rw [← a.send L, ← Rod.vol,pull,inv]

end Wind

end Params
end OAI.NumberTheory.RankCircuits.Square
