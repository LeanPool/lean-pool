/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.HalfPhysical

/-! # Physical Dyadic

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open C179 A62U5.RoundTwo
noncomputable section
variable {B : Type} [Field B] [CharZero B] [Algebra B ℂ]
/-- Every dyadic denominator, using actual numerical half angles. The entire
field tower and embeddings are built here, rather than passed in a chart. -/
theorem rootOfHalf (a : Cell → ℝ) (D : Cell ⊕ Cell → B)
    (realize : ∀ i, algebraMap B ℂ (D i) = halfRad a i) (dn : ∀ i, D i ≠ 0)
    (det : Detects D 2) (r : ℕ) (z : B) (prim : IsPrimitiveRoot z (2 ^ r)) :
    RootInput a (2^r) := by
  let K := Generated (B:=B) (halfVal a)
  let L := lifted (B:=B) (halfVal a)
  let S := signField B L
  let f : S →+* ℂ := (Generated (B:=B) (halfVal a)).val.toRingHom.comp S.val.toRingHom
  let : Algebra S ℂ := f.toAlgebra
  have pw (i) := (halfVal_pow a i).trans (realize i).symm
  have sq (i) : L i ^ 2 = algebraMap B K (D i) := Subtype.ext (pw i)
  have apart (k : Cell) : D (.inl k) ≠ D (.inr k) := by
    intro e; have h := congrArg (algebraMap B ℂ) e
    rw [realize,realize] at h
    change (((Real.cosh (a k)+1)/2 : ℝ):ℂ) = (((Real.cosh (a k)-1)/2 : ℝ):ℂ) at h
    have := Complex.ofReal_injective h
    linarith
  have cls := actual_half_classes D L dn sq apart (generated_top _ (by decide : 0<2) _ pw) det
  apply Or.inr; constructor
  apply physicalPrimeChart (B:=S) (pow_pos (by decide) r) (halfX D L) _ (algebraMap B S z)
    (prim.map_of_injective (algebraMap B S).injective) _
  · intro k
    change f (halfX D L k) = _
    have h := congrArg (Generated (B:=B) (halfVal a)).val (halfX_sq D L sq k)
    change _ = f (halfX D L k) at h
    rw [← h]
    change (((Real.cosh (a k/2) : ℝ):ℂ) + ((Real.sinh (a k/2) : ℝ):ℂ))^2 = _
    exact_mod_cast (show (Real.cosh (a k/2)+Real.sinh (a k/2))^2 = Real.exp (a k) by
      rw [Real.cosh_add_sinh, ←Real.exp_natCast_mul]; congr 1; push_cast; ring)
  · intro p hp hd
    have e := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
    exact e ▸ cls
end
end C179F
