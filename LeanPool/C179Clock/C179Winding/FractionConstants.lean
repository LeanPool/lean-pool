/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.ActualExponentialODE
public import LeanPool.C179Clock.C179Winding.FractionTransport
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Fraction Constants

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.FractionConstants
open C179Winding.ActualExponentialODE C179Winding.FractionTransport PowerSeries
local notation "S" => PowerSeries ℂ
local notation "F" => FractionRing S

/-- The derivation extended from the power-series domain to its fraction field. -/
abbrev δ : Derivation ℂ F F := extend (K:=F) D
local notation "j" => algebraMap S F

/-- Clear only a power of the uniformizer; the remaining denominator is
genuinely a unit of the power-series ring by its nonzero leading coefficient. -/
theorem clear_pole (x : F) : ∃ n : ℕ, ∃ a : S, (j X)^n * x = j a := by
  obtain ⟨f,g,hg,rfl⟩ := IsFractionRing.div_surjective S x
  have hg0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
  have hu : IsUnit g.divXPowOrder := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    exact isUnit_iff_ne_zero.mpr (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hg0)
  obtain ⟨u,hu⟩ := hu
  refine ⟨g.order.toNat,f*↑(u⁻¹),?_⟩
  have hgu : X^g.order.toNat * (u:S)=g := by rw [hu,PowerSeries.X_pow_order_mul_divXPowOrder]
  have hg' : j g≠0 := (map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr hg0
  have hgmap : j g=(j X)^g.order.toNat*j (u:S) := by
    calc
      j g = j (X^g.order.toNat*(u:S)) := congrArg j hgu.symm
      _ = _ := by rw [map_mul,map_pow]
  rw [mul_div_assoc',div_eq_iff hg',map_mul,hgmap]
  have hInv : j (u⁻¹:Sˣ) * j (u:S)=1 := by rw [← map_mul]; simp
  linear_combination (norm := ring) -(j f*(j X)^g.order.toNat)*hInv

private theorem euler_coeff (f : S) (n : ℕ) :
    (D f * PowerSeries.X).coeff n = (n:ℂ)* f.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_mul_X,coeff_D]; push_cast; ring

theorem euler_only_monomial (f : S) (n : ℕ)
    (he : D f * PowerSeries.X = (n : S) * f) : f = PowerSeries.C (f.coeff n)*PowerSeries.X^n := by
  ext k
  have h:=congrArg (PowerSeries.coeff (R:=ℂ) k) he
  rw [euler_coeff,coeff_natCast_mul] at h
  rw [coeff_C_mul_X_pow]
  split <;> rename_i eq
  · subst k; rfl
  · have hn : (k:ℂ) ≠ (n:ℂ) := by exact_mod_cast eq
    exact (mul_eq_zero.mp (show ((k:ℂ)-n)*f.coeff k = 0 by linear_combination h)).resolve_left
      (sub_ne_zero.mpr hn)

/-- For the actual fraction-field derivation, the entire constant field is
exactly the embedded complex numbers, not just a subfield of constants. -/
theorem fraction_constant_iff (x : F) : δ x=0 ↔ ∃ c : ℂ, x=algebraMap ℂ F c := by
  constructor
  · intro hx
    obtain ⟨n,f,hf⟩ := clear_pole x
    have X0 : j PowerSeries.X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr PowerSeries.X_ne_zero
    have hX : δ (j PowerSeries.X)=1 := by
      rw [extends_base]
      change j (MvPowerSeries.pderiv () (MvPowerSeries.X ()))=1
      rw [MvPowerSeries.pderiv_X_self,map_one]
    have hd : δ (j f) = x*((n:F)*(j PowerSeries.X)^(n-1)) := by
      rw [← hf,δ.leibniz,hx,smul_zero,zero_add,δ.leibniz_pow,hX]
      simp only [nsmul_eq_mul,smul_eq_mul,mul_one]
    have hj : j (D f * PowerSeries.X) = j ((n:S)*f) := by
      rw [map_mul,map_mul,map_natCast,← extends_base D f,hd,← hf]
      cases n with
      | zero => simp
      | succ n => simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ]; ring
    have hmono := euler_only_monomial f n (IsFractionRing.injective S F hj)
    refine ⟨f.coeff n,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n X0)
    rw [hf,IsScalarTower.algebraMap_apply ℂ S F,PowerSeries.algebraMap_eq]
    calc
      j f = j (PowerSeries.C (f.coeff n)*PowerSeries.X^n) := congrArg j hmono
      _ = _ := by rw [map_mul,map_pow,mul_comm]
  · rintro ⟨c,rfl⟩; exact δ.map_algebraMap c
end C179Winding.FractionConstants
