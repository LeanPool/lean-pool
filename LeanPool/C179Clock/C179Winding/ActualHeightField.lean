/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.FormalHostEquation
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs

/-! # Actual Height Field

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.ActualHeightField
open C179Winding.ScalarTaylorGerm C179Winding.FormalHostEquation C179Analytic.PrincipalComplexHost
  Polynomial
open scoped UpperHalfPlane Topology
local notation "S" => PowerSeries ℂ
local notation "F" => FractionRing S

/-- Genuine field of rational functions in the one actual height series
inside the fraction field of the full formal Taylor series ring. -/
@[expose] def heightField (c : ℂ) : IntermediateField ℂ F :=
  IntermediateField.adjoin ℂ {algebraMap S F (jet c id)}

private theorem value_C (a : ℂ) : algebraMap S F (PowerSeries.C a) = algebraMap ℂ F a := by
  exact (IsScalarTower.algebraMap_apply ℂ S F a).symm

theorem actual_host_exp_algebraic (x : ℝ) (p : ℍ) {c : ℂ} (hc : c ≠ 0)
    (ha : AnalyticAt ℂ (b1NativeHeightLog x p) c) :
    IsAlgebraic (heightField c)
      (algebraMap S F (jet c (fun z => Complex.exp (b1NativeHeightLog x p z)))) := by
  let W := jet c (fun z => Complex.exp (b1NativeHeightLog x p z))
  let Z := jet c id
  let K := heightField c
  let j : S →+* F := algebraMap S F
  let z : K := ⟨j Z,IntermediateField.mem_adjoin_simple_self ℂ _⟩
  let h : K := algebraMap ℂ K (p.im : ℂ)
  let q : K := algebraMap ℂ K ((((x-p.re : ℝ) : ℂ)^2)+(p.im:ℂ)^2)
  have hz : Z≠0 := by
    intro he
    have h0 := congrArg PowerSeries.constantCoeff he
    rw [jet_zero_value,PowerSeries.constantCoeff_zero] at h0
    exact hc h0
  have hhz : h*z≠0 := by
    apply mul_ne_zero
    · exact (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr
        (Complex.ofReal_ne_zero.mpr p.im_ne_zero)
    · intro hh
      have he : j Z = 0 := congrArg Subtype.val hh
      exact hz (IsFractionRing.injective S F (he.trans (map_zero j).symm))
  let B : K[X] := C (h*z)*X^2 - C (q+z^2)*X + C (h*z)
  refine ⟨B,?_,?_⟩
  · intro hf
    have he := congrArg (fun v : K[X] => v.coeff 0) hf
    simp [B,hhz] at he
  · have hr := (actual_host_exp_formal x p hc ha).2
    have he := congrArg j hr
    change aeval (j W) B=0
    have h₁ : algebraMap K F h = j (PowerSeries.C (p.im : ℂ)) := (value_C _).symm
    have h₂ : algebraMap K F q = j (PowerSeries.C ((((x-p.re : ℝ) : ℂ)^2)+(p.im:ℂ)^2)) :=
      (value_C _).symm
    have h₃ : algebraMap K F z = j Z := rfl
    simp only [B,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,h₁,h₂,h₃]
    simpa only [map_add,map_sub,map_mul,map_pow,map_zero,W,Z] using he

end C179Winding.ActualHeightField
