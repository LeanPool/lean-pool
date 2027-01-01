/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.NativeSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Low-energy C19 modes cannot hide at the lattice cutoff

The positive face-bond summands of the exact C19 symbol bound every principal
momentum coordinate. This is a necessary global estimate for a Weyl count:
the local Taylor expansion alone cannot exclude remote Brillouin modes.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- Positive face offset along one cubic axis. -/
def positiveFace (axis : Fin 3) : C19Neighbor :=
  ⟨2 * axis.val, by omega⟩

theorem positive_face_weight (axis : Fin 3) :
    c19Weight (positiveFace axis) = 2 := by
  fin_cases axis <;> norm_num [positiveFace, c19Weight]

theorem positive_face_phase (k : LatticeMomentum) (axis : Fin 3) :
    c19PhaseAngle k (positiveFace axis) = k axis := by
  fin_cases axis <;>
    simp [positiveFace, c19PhaseAngle, c19Coord, Fin.sum_univ_succ]

/-- Every positive face bond contributes a nonnegative summand; one such
summand already bounds the exact full face-plus-edge transport symbol. -/
theorem face_symbol_lower (k : LatticeMomentum) (axis : Fin 3) :
    4 * (1 - Real.cos (k axis)) ≤ c19TransportSymbol k := by
  have hterm :
      c19Weight (positiveFace axis) *
          Complex.normSq (1 - c19Character k (positiveFace axis)) ≤
        c19TransportSymbol k := by
    unfold c19TransportSymbol
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun d : C19Neighbor => c19Weight d *
        Complex.normSq (1 - c19Character k d))
      (fun d _ => mul_nonneg (le_of_lt (c19_weight_positive d))
        (Complex.normSq_nonneg _))
      (Finset.mem_univ _)
  rw [positive_face_weight, c19Character,
    normSq_one_sub_exp_I, positive_face_phase] at hterm
  nlinarith

/-- On the principal Brillouin chart, the exact C19 symbol controls each
coordinate quadratically. No long-wave premise is assumed. -/
theorem principal_axis_bound (k : LatticeMomentum) (axis : Fin 3)
    (hprincipal : |k axis| ≤ Real.pi) :
    8 / Real.pi ^ 2 * (k axis) ^ 2 ≤ c19TransportSymbol k := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq hprincipal
  have hface := face_symbol_lower k axis
  apply le_trans ?_ hface
  calc
    8 / Real.pi ^ 2 * (k axis) ^ 2 =
        4 * (2 / Real.pi ^ 2 * (k axis) ^ 2) := by ring
    _ ≤ 4 * (1 - Real.cos (k axis)) := by nlinarith

/-- A threshold on the exact symbol confines every principal momentum
coordinate to a shrinking band; this excludes lattice-edge impostors. -/
theorem low_energy_principal_axis (k : LatticeMomentum) (axis : Fin 3)
    (threshold : ℝ) (hprincipal : |k axis| ≤ Real.pi)
    (henergy : c19TransportSymbol k ≤ threshold) :
    8 / Real.pi ^ 2 * (k axis) ^ 2 ≤ threshold :=
  (principal_axis_bound k axis hprincipal).trans henergy

/-- Within the principal chart there is no second zero hidden at the
Brillouin boundary. This is a necessary, but not sufficient, counting gate. -/
theorem principal_zero_unique (k : LatticeMomentum)
    (hprincipal : ∀ axis, |k axis| ≤ Real.pi)
    (hzero : c19TransportSymbol k = 0) :
    k = fun _ => 0 := by
  funext axis
  have h := principal_axis_bound k axis (hprincipal axis)
  rw [hzero] at h
  have hp : 0 < (8 : ℝ) / Real.pi ^ 2 := by positivity
  have hsq : (k axis) ^ 2 = 0 := by nlinarith [sq_nonneg (k axis)]
  nlinarith

end
end WeylC19
