/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitSets

/-! How conjugation carries the representatives: check in coordinates,
simplifying the gauge action using the antidiagonal shape in each simple factor. -/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.Monopole.Orbit

open Spinor CalibratedOrbit
open scoped ComplexConjugate

theorem jLift_a (i : CalibratedOrbit) (k : Fin 3) : (CoveringGaugeGroup.pr k i.jLift).a = 0 := by
  cases i <;> fin_cases k <;> simp [jLift]

private def D (g : Sp1) : Fin 2 → ℂ := ![g.b, -conj g.b]

private def S (g : Sp1) : Fin 3 → ℂ :=
  ![g.b * g.b, g.b * (-conj g.b), (-conj g.b) * (-conj g.b)]

private theorem m (g : Sp1) (h : g.a = 0) (i k) :
    Sp1.mat g i k = if k = 1 - i then D g i else 0 := by
  fin_cases i <;> fin_cases k <;> simp [D,h]

private theorem s (g : Sp1) (h : g.a = 0) (i k) :
    square (Sp1.mat g) i k = if k = 2 - i then S g i else 0 := by
  fin_cases i <;> fin_cases k <;> simp [square,h,S]

theorem j_v0 (i : CalibratedOrbit) :
    gaugeLift0 i.jLift i.v = j i.rev.v := by
  refine Spinor.ext fun w => ?_
  rcases w with ⟨a,b,c⟩ | ⟨a,b,c⟩
  all_goals
    simp [-Fin.sum_univ_two, gaugeLift0_inl, gaugeLift0_inr,
      s _ (jLift_a i _), m _ (jLift_a i _), jSign, Weight.flip]
    cases i <;> simp [jLift, rev, CalibratedOrbit.coord, regular, singular, D, S, diagEntry]
  all_goals fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [kappa, map_ofNat]

end Yamabe.Monopole.Orbit

end

end ExoticFourSphere
