/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.TorusLieCoord
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorAct

/-!
Infinitesimal torus weights on Spinor.
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Monopole.Spinor
open Complex (I)

theorem act_lie (t : TorusAngles) (v : Spinor) (w : Weight) :
    act (TorusAngles.lie t) v w = I * w.eval t * v w := by
  have d (r i k) : doubleMat r (TorusAngles.lie t) i k =
      if i = k then I * (![1,-1] i : ℤ) * t r.castSucc else 0 := by
    fin_cases i <;> fin_cases k <;> simp [doubleMat, cart, upper]
  have p (i k) : tripMat (TorusAngles.lie t) i k =
      if i = k then I * (![2,0,-2] i : ℤ) * t 1 else 0 := by
    fin_cases i <;> fin_cases k <;> simp [tripMat, cart, upper] <;> ring
  have c (i) : charge (TorusAngles.lie t) i = I * (![1,-1] i : ℤ) * t 3 := by
    fin_cases i <;> simp [charge]
  rcases w with ⟨a,b,z⟩|⟨a,b,z⟩
  · simp [act_inl, d, Weight.eval_apply, Fin.sum_univ_four, Weight.coeff]
    ring
  · simp [act_inr, d, p, c, Weight.eval_apply, Fin.sum_univ_four, Weight.coeff]
    ring

theorem herm_lie (t : TorusAngles) (v : Spinor) (w : Weight) :
    herm (TorusAngles.lie t) v w = w.eval t * v w := by
  simp [herm_def, act_lie, ← mul_assoc]

end Yamabe.Monopole.Spinor

end

end ExoticFourSphere
