/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.PhysicalRadicals

/-! # Half Physical

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open IntermediateField C179 A62U5.RoundTwo
noncomputable section
/-- The sampled half-distance cosh and sinh values, viewed as complex numbers. -/
def halfVal (a : Cell → ℝ) : Cell ⊕ Cell → ℂ :=
  Sum.elim (fun k => ((Real.cosh (a k/2) : ℝ):ℂ)) (fun k => ((Real.sinh (a k/2) : ℝ):ℂ))
/-- The half-angle radicands computed from the full-distance cosh samples. -/
def halfRad (a : Cell → ℝ) : Cell ⊕ Cell → ℂ :=
  Sum.elim (fun k => ((Real.cosh (a k)+1)/2 : ℝ)) (fun k => ((Real.cosh (a k)-1)/2 : ℝ))
theorem halfVal_pow (a : Cell → ℝ) (i : Cell ⊕ Cell) : halfVal a i ^ 2 = halfRad a i := by
  cases i with
  | inl k =>
    change (((Real.cosh (a k / 2) : ℝ):ℂ))^2=(((Real.cosh (a k)+1)/2 : ℝ):ℂ)
    exact_mod_cast (show Real.cosh (a k/2)^2=(Real.cosh (a k)+1)/2 by
      have h := Real.cosh_two_mul (a k/2);rw [show 2*(a k/2)=a k by ring] at h
      linarith [Real.cosh_sq_sub_sinh_sq (a k/2)])
  | inr k =>
    change (((Real.sinh (a k / 2) : ℝ):ℂ))^2=(((Real.cosh (a k)-1)/2 : ℝ):ℂ)
    exact_mod_cast (show Real.sinh (a k/2)^2=(Real.cosh (a k)-1)/2 by
      have h := Real.cosh_two_mul (a k/2);rw [show 2*(a k/2)=a k by ring] at h
      linarith [Real.cosh_sq_sub_sinh_sq (a k/2)])

variable {B : Type} [Field B] [CharZero B] [Algebra B ℂ]
/-- Signed original sinh columns from actual positive/real half-angle roots,
using flips in the joint generated field, not independent changes to repeated entries. -/
def signOfHalf (a : Cell → ℝ) (D : Cell ⊕ Cell → B)
    (realize : ∀ i, algebraMap B ℂ (D i) = halfRad a i)
    (dn : ∀ i, D i ≠ 0) (det : Detects D 2) : SignChart a 1 := by
  classical
  let K := Generated (B:=B) (halfVal a)
  let L := lifted (B:=B) (halfVal a)
  let f := algebraMap B K
  let S := f.fieldRange
  let c (k : Cell) : S := ⟨f (D (.inl k)+D (.inr k)), ⟨_,rfl⟩⟩
  let J (k : Cell) := 2*L (.inl k)*L (.inr k)
  have pw (i) := (halfVal_pow a i).trans (realize i).symm
  have sq (i) : L i ^ 2 = f (D i) := Subtype.ext (pw i)
  have nz (i) : L i ≠ 0 := by
    intro h
    have := sq i
    rw [h,zero_pow two_ne_zero] at this
    exact dn i ((map_eq_zero f).mp this.symm)
  have acts (k : Cell) : MoveAt S J k := by
    let p := Sum.inr (α:=Cell) k
    let v (t : Cell ⊕ Cell) : Fin 2 := if t=p then 1 else 0
    obtain ⟨σ,hσ⟩ := rotations_from_prime_tests (q:=2) (by decide) D L dn sq (-1)
      (IsPrimitiveRoot.neg_one 0 (by decide)) (generated_top _ (by decide : 0<2) _ pw)
      (fun q hp hd => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd ▸ det) v
    have two : σ (2:K)=2 := map_ofNat σ 2
    refine ⟨σ.toRingEquiv,?_,?_,?_⟩
    · rintro ⟨_,b,rfl⟩; exact σ.commutes b
    · change σ (J k) ≠ J k
      have flip : σ (J k) = -J k := by simp [J, map_mul, hσ, v, p, two]
      rw [flip]
      intro e
      have h : 2 * J k = 0 := by linear_combination -e
      exact (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (nz _)) (nz _))) h
    · intro i hi; change σ (J i)=J i
      simp [J,map_mul,hσ,v,p,hi,two]
  refine { K := K, S := S, C := c, J := J, moveO := fun r => acts _, moveM := fun r => acts _,
           embed := (Generated (B:=B) (halfVal a)).val.toRingHom, evalC := ?_, evalJ := ?_ }
  · intro k
    change algebraMap B ℂ (D (.inl k)+D (.inr k)) = _
    rw [map_add,realize,realize]
    simp [halfRad]; ring
  · intro k
    change (2:ℂ)*((Real.cosh (a k/2) : ℝ):ℂ)*((Real.sinh (a k/2) : ℝ):ℂ)=_
    simp only [Nat.cast_one,one_mul]
    have halfAngle :
        2 * Real.cosh (a k / 2) * Real.sinh (a k / 2) = Real.sinh (a k) := by
      calc
        _ = Real.sinh (2 * (a k / 2)) := by
          rw [Real.sinh_two_mul]
          ring
        _ = _ := congrArg Real.sinh (by ring)
    exact_mod_cast halfAngle
end
end C179F
