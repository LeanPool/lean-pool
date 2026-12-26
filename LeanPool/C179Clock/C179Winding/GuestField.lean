/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.GuestExp
public import LeanPool.C179Clock.C179Winding.FiveTermFormalFit
public import LeanPool.C179Clock.C179Winding.FractionConstants
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs

/-! # Guest Field

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.GuestField
open C179Winding.RealMeasuredTaylor C179Winding.GuestExp C179Winding.FiveTermFormalFit
open C179Winding.FractionTransport C179Winding.FractionConstants
open C179Analytic.FourGeneratorRecurrence Polynomial Set
local notation "S" => PowerSeries ℂ
local notation "F" => FractionRing S
local notation "j" => algebraMap S F

/-- The four acquired recurrence functions are shared by all 13 slots.
No replacement tuple is chosen after selecting a slot. -/
@[expose] def commonFour {c : ℝ} (G : Fin 4 → analyticFuncs c) : IntermediateField ℂ F :=
  IntermediateField.adjoin ℂ (range fun i => j (realComplexMap c (G i)))

private theorem coordinate_value {c : ℝ} (G : Fin 4 → analyticFuncs c)
    (r : MvPolynomial (Fin 4) ℚ) :
    j ((MvPolynomial.eval₂Hom qSeries (fun i => realComplexMap c (G i))) r) ∈ commonFour G := by
  let K := commonFour G
  let v : Fin 4 → K := fun i => ⟨_,IntermediateField.subset_adjoin ℂ _ (mem_range_self i)⟩
  let q := (algebraMap ℂ K).comp (Rat.castHom ℂ)
  let u : K := (MvPolynomial.eval₂Hom q v) r
  have e : (u : F)=j ((MvPolynomial.eval₂Hom qSeries (fun i => realComplexMap c (G i))) r) := by
    change (algebraMap K F) ((MvPolynomial.eval₂Hom q v) r)=_
    rw [MvPolynomial.map_eval₂Hom,MvPolynomial.map_eval₂Hom]
    have hq : (algebraMap K F).comp q=(algebraMap S F).comp qSeries := Subsingleton.elim _ _
    rw [hq]; rfl
  exact e ▸ u.property

/-- For each genuine guest time whose cosh is the recorded coordinate in the
same four generators, its exponential is a nonzero root of a native monic
quadratic over that common field and solves the native logarithmic ODE. -/
theorem guest_exp_over_four {c : ℝ} (b : analyticFuncs c) (G : Fin 4 → analyticFuncs c)
    (r : MvPolynomial (Fin 4) ℚ)
    (hr : (MvPolynomial.eval₂Hom qSeries (fun i => realComplexMap c (G i))) r =
      realComplexMap c (coshFun b)) :
    let E := j (realComplexMap c (eFun b))
    E≠0 ∧ IsAlgebraic (commonFour G) E ∧ δ E= E*δ (j (realComplexMap c b)) := by
  dsimp only
  obtain ⟨hne,hd,he⟩ := true_guest_ode_and_quadratic b
  refine ⟨(map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr hne,?_,?_⟩
  · let K := commonFour G
    have hc : j (realComplexMap c (coshFun b))∈K := by rw [← hr]; exact coordinate_value G r
    let Cb : K := ⟨_,hc⟩
    let poly : K[X] := X^2-C (2*Cb)*X+1
    refine ⟨poly,?_,?_⟩
    · intro h
      have hh := congrArg (fun p : K[X] => p.coeff 0) h
      simp [poly] at hh
    · have hC : algebraMap K F Cb=j (realComplexMap c (coshFun b)) := rfl
      change aeval _ poly=0
      simpa only [poly,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat,map_one,
        map_zero,hC] using congrArg j he
  · rw [extends_base,extends_base,←map_mul]
    exact congrArg j hd
end C179Winding.GuestField
