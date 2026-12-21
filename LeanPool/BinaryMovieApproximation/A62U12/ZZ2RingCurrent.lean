/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ1ReachGreen
public import Mathlib.Data.ZMod.Basic

/-! A finite periodic current estimate, without passing to the infinite walk or
discarding seam-crossing paths. All bounds are uniform over the starting row. -/

@[expose] public section
noncomputable section
namespace A62U12.Work
open A62U12.Palm
variable {N : ℕ} [NeZero N]
/-- Killed operator of the ring walk with forward rate `2n` and backward rate `n`. -/
def ringRes (n : ℝ) (v : ZMod N → ℝ) (x : ZMod N) :=
  (1+3*n)*v x - 2*n*v (x+1) - n*v (x-1)

theorem shift_sum (g : ZMod N → ℝ) (x : ZMod N) : (∑ y, g (y+x)) = ∑ y, g y :=
  Equiv.sum_comp (Equiv.addRight x) g

theorem arc_diff (a g j : ZMod N → ℝ) (a0 : ∀ x, 0 ≤ a x) (g0 : ∀ x, 0 ≤ g x)
    (am : ∑ x, a x = 1) (div : ∀ x, j x - j (x - 1) = a x - g x) (x y : ZMod N) :
    j y - j x ≤ 1 := by
  let k := (y-x).val
  let f (t : ℕ) : ZMod N := x + (t:ZMod N) + 1
  have telescope (i : ℕ) : j (x+(i:ZMod N)) - j x ≤ ∑ t ∈ Finset.range i, a (f t) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ,←add_assoc]
      have hd := div (f i)
      have e : f i-1=x+(i:ZMod N) := by simp [f]
      rw [e] at hd
      change j (f i) - j x ≤ _
      linarith only [ih,hd,g0 (f i)]
  have inj : Set.InjOn f (↑(Finset.range k) : Set ℕ) := by
    intro i hi t ht eq
    have hN := (y-x).val_lt
    have eq' : (i:ZMod N) = (t:ZMod N) := by simpa [f] using eq
    have hi' : i < k := Finset.mem_range.mp hi
    have ht' : t < k := Finset.mem_range.mp ht
    simpa only [ZMod.val_natCast_of_lt (hi'.trans hN),
      ZMod.val_natCast_of_lt (ht'.trans hN)] using congrArg ZMod.val eq'
  have bound := Finset.sum_le_univ_sum_of_nonneg (s:=(Finset.range k).image f) a0
  rw [Finset.sum_image inj,am] at bound
  have h := (telescope k).trans bound
  simpa [k,ZMod.natCast_zmod_val] using h

theorem green_node (C : Clock (ZMod N)) (n : ℝ) (res : ∀ v x, C.res v x = ringRes n v x)
    (x : ZMod N) :
    (2*n*C.g x - n*C.g (x+1)) - (2*n*C.g (x-1) - n*C.g x) = C.a x - C.g x := by
  let v (y : ZMod N) : ℝ := if y=x then 1 else 0
  have e₁ (y : ZMod N) : (y+1=x) ↔ y=x-1 := eq_sub_iff_add_eq.symm
  have e₂ (y : ZMod N) : (y-1=x) ↔ y=x+1 := sub_eq_iff_eq_add
  have h := C.green_pair v
  simp only [res,ringRes,v,e₁,e₂,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at h
  linarith only [h]

theorem cyclic_green_peak (C : Clock (ZMod N)) {n : ℝ} (hn : 0 < n)
    (res : ∀ v x, C.res v x = ringRes n v x) (x : ZMod N) :
    C.g x ≤ 1/(N:ℝ) + 1/n := by
  let j (y : ZMod N) := 2*n*C.g y - n*C.g (y+1)
  have hg := green_law C.K C.a C.stochastic C.nonneg C.unitStart C.startNonneg C.rateNonneg
  change (∑ y, C.g y)=1 ∧ _ at hg
  have div (y : ZMod N) : j y-j (y-1)=C.a y-C.g y := by simpa [j] using green_node C n res y
  have spread := arc_diff C.a C.g j C.startNonneg hg.2 C.unitStart div
  have total : (∑ y, j y)=n := by
    simp only [j,Finset.sum_sub_distrib,←Finset.mul_sum,shift_sum,hg.1,mul_one]; ring
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ C.g Finset.univ_nonempty
  have peak : n*C.g b ≤ j b := by
    dsimp [j]; linarith only [mul_le_mul_of_nonneg_left (hb (b+1) (Finset.mem_univ _)) hn.le]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (g:=fun y => j y + 1) fun y _ =>
    show j b ≤ j y+1 by linarith only [spread y b]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Finset.sum_add_distrib,
      total,mul_one] at bound
  have hN : (0:ℝ) < N := by exact_mod_cast (NeZero.pos N)
  apply (hb x (Finset.mem_univ _)).trans
  field_simp [hn.ne',hN.ne']
  nlinarith only [bound, mul_le_mul_of_nonneg_left peak hN.le]

theorem second_ring_band (C : Clock (ZMod N)) {n : ℝ} (hn : 0 < n)
    (res : ∀ v x, C.res v x = ringRes n v x) (band : Finset (ZMod N)) :
    (∑ x ∈ band, (renew C).g x) ≤ band.card*(1/(N:ℝ)+1/n) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=band) (g:=fun _ =>
    1/(N:ℝ)+1/n) fun x _ =>
    cyclic_green_peak (renew C) hn res x
end A62U12.Work
