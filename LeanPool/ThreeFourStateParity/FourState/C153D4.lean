/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153CenteredParity
/-! # The exact (D.4) smoothed difference inequality -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.SlowParity

open IntegerSmoothing FastSmoothing

theorem conv_atom_left (a : ℤ) (f : Mass) : conv (atom a) f = shift a f := by
  ext x
  rw [conv_apply, tsum_eq_single a]
  · simp
  · intro j hj
    simp [hj]

namespace PathLaw

/-- Convolution by a path's endpoint mass is the exact mixture of shifts. -/
theorem conv_push_hasSum {ι : Type*} (P : PathLaw ι) (f : Mass) :
    HasSum (fun i ↦ P.weight i • shift (P.value i : ℤ) f)
      (conv P.pushMass f) := by
  simpa only [map_smul, convFixedRight_apply, conv_atom_left] using
    P.pushMass_hasSum.mapL (convFixedRight f)

private theorem linearShift_hasSum {ι : Type*} {P : PathLaw ι}
    {M J : Bool → ℝ} (hM : ∀ b, P.Moment (classMassTest b) (M b))
    (hJ : ∀ b, P.Moment (classFirstTest b) (J b)) (m : ℝ) (f : Mass) :
    HasSum (fun i ↦ P.weight i • linearParityShift m (P.value i) f)
      (classLinearShift m true f (M true) (J true) +
        classLinearShift m false f (M false) (J false)) := by
  have hh (b : Bool) : HasSum
      (fun i ↦ P.weight i •
        classLinearShift m b f (classMassTest b (P.value i)) (classFirstTest b (P.value i)))
      (classLinearShift m b f (M b) (J b)) := by
    let c := parityCenter m b
    have hl : HasSum (fun i ↦ P.weight i *
        ((classFirstTest b (P.value i) - (c : ℝ) * classMassTest b (P.value i)) / 2))
        ((J b - (c : ℝ) * M b) / 2) := by
      convert ((hJ b).sub ((hM b).mul_left (c : ℝ))).div_const 2 using 1
      funext i
      ring
    have hU := ((hM b).smul_const (shift c f)).add
      (hl.smul_const (shift c (diffTwo f)))
    convert hU using 1
    · funext i
      simp only [classLinearShift, smul_add, smul_smul, c]
    · rfl
  convert (hh true).add (hh false) using 1
  funext i
  rw [linearParityShift_split, smul_add]

/-- The error about a common linear baseline for one probability law.
The exact scalar is variance/4 plus 1/8. -/
theorem parity_baseline_error {ι : Type*} {P : PathLaw ι} {m v : ℝ}
    {M J : Bool → ℝ} (hM : ∀ b, P.Moment (classMassTest b) (M b))
    (hJ : ∀ b, P.Moment (classFirstTest b) (J b))
    (hV : P.Moment (fun x ↦ ((x : ℝ) - m) ^ 2) v) (f : Mass) :
    ‖conv P.pushMass f -
      (classLinearShift m true f (M true) (J true) +
        classLinearShift m false f (M false) (J false))‖ ≤
      (v / 4 + 1 / 8) * ‖diffTwo (diffTwo f)‖ := by
  have hr := (P.conv_push_hasSum f).sub (linearShift_hasSum hM hJ m f)
  let g (i : ι) := P.weight i • (shift (P.value i : ℤ) f - linearParityShift m (P.value i) f)
  have heq : (fun j ↦ P.weight j • shift (P.value j : ℤ) f -
      P.weight j • linearParityShift m (P.value j) f) = g := by
    funext j
    dsimp only [g]
    rw [smul_sub]
  rw [heq] at hr
  rw [← hr.tsum_eq]
  have hB : HasSum (fun i ↦ P.weight i * (((P.value i : ℝ) - m) ^ 2 / 4 + 1 / 8) *
          ‖diffTwo (diffTwo f)‖) ((v / 4 + 1 / 8) * ‖diffTwo (diffTwo f)‖) := by
    convert ((hV.div_const 4).add (P.total.div_const 8)).mul_right
      ‖diffTwo (diffTwo f)‖ using 1
    funext i
    ring
  apply tsum_of_norm_bounded hB
  intro i
  dsimp only [g]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_translate_error m (P.value i) f) (P.nonneg i)

/-- The printed (D.4) inequality for the actual convolved endpoint masses:
equal mass and first moment on each parity class eliminate both baseline terms. -/
theorem parity_smooth_difference {ι κ : Type*} {P : PathLaw ι} {Q : PathLaw κ}
    {m v v' : ℝ} {M J : Bool → ℝ}
    (hPM : ∀ b, P.Moment (classMassTest b) (M b))
    (hPJ : ∀ b, P.Moment (classFirstTest b) (J b))
    (hPV : P.Moment (fun x ↦ ((x : ℝ) - m) ^ 2) v)
    (hQM : ∀ b, Q.Moment (classMassTest b) (M b))
    (hQJ : ∀ b, Q.Moment (classFirstTest b) (J b))
    (hQV : Q.Moment (fun x ↦ ((x : ℝ) - m) ^ 2) v') (f : Mass) :
    ‖conv (P.pushMass - Q.pushMass) f‖ ≤
      ((v + v') / 4 + 1 / 4) * ‖diffTwo (diffTwo f)‖ := by
  let S := classLinearShift m true f (M true) (J true) +
    classLinearShift m false f (M false) (J false)
  have hk : conv (P.pushMass - Q.pushMass) f =
      (conv P.pushMass f - S) - (conv Q.pushMass f - S) := by
    calc
      _ = convFixedRight f (P.pushMass - Q.pushMass) := rfl
      _ = _ := by rw [map_sub, convFixedRight_apply, convFixedRight_apply]; abel
  rw [hk]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (parity_baseline_error hPM hPJ hPV f)
    (parity_baseline_error hQM hQJ hQV f)).trans_eq (by ring)

end PathLaw
end C153.SlowParity
