/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitLateSupport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual all-orders local smoothness of the general curved literal H. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)
lemma contDiffAt_rad (n : WithTop ℕ∞) (z : ℝ) (hz : P.d < z) :
    ContDiffAt ℝ n P.rad z := by
  exact (contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).sqrt
    (ne_of_gt (mul_pos (lt_trans P.d_pos hz) (sub_pos.mpr hz)))
lemma contDiffAt_m (n : WithTop ℕ∞) (z : ℝ) (hz : P.d < z) :
    ContDiffAt ℝ n P.m z := by
  have he : P.m=(fun u => (u+P.rad u)/2) := funext P.m_formula
  rw [he]
  exact (contDiffAt_id.add (P.contDiffAt_rad n z hz)).div_const 2
lemma contDiffAt_Cap (n : WithTop ℕ∞) (z : ℝ) (hz : P.d < z) :
    ContDiffAt ℝ n P.Cap z :=
  (contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul (P.contDiffAt_m n z hz))
lemma contDiffAt_Y (n : WithTop ℕ∞) (z : ℝ) (hz : P.d < z) :
    ContDiffAt ℝ n P.Y z := by
  have hb : ContDiffAt ℝ n P.B z :=
    contDiffAt_const.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
      (ne_of_gt (P.den_pos z (le_of_lt (lt_trans P.d_pos hz))))
  have he : P.Y=(fun u => P.alpha*(u*P.B u)+(P.beta-P.alpha)*P.a*P.m u) := by
    funext u; dsimp [Y,C149.ScalarSupportMax.outputValue,B,a,m]; ring
  rw [he]
  exact (contDiffAt_const.mul (contDiffAt_id.mul hb)).add
    (contDiffAt_const.mul (P.contDiffAt_m n z hz))
lemma contDiffAt_localInv (n : WithTop ℕ∞) (z : ℝ) (hz : P.d < z) :
    ContDiffAt ℝ n (P.localInv z hz) (P.Cap z) := by
  let hs := (P.hasStrictDerivAt_Cap z hz).hasStrictFDerivAt_equiv (ne_of_gt (P.cp_pos z hz))
  let e := hs.toOpenPartialHomeomorph P.Cap
  have hat : e.symm (P.Cap z)=z := P.localInv_at z hz
  change ContDiffAt ℝ n e.symm (P.Cap z)
  apply e.contDiffAt_symm_deriv (ne_of_gt (P.cp_pos z hz))
    hs.image_mem_toOpenPartialHomeomorph_target
  · change HasDerivAt P.Cap (P.cp z) (e.symm (P.Cap z))
    rw [hat]; exact (P.hasStrictDerivAt_Cap z hz).hasDerivAt
  · change ContDiffAt ℝ n P.Cap (e.symm (P.Cap z))
    rw [hat]; exact P.contDiffAt_Cap n z hz
lemma contDiffAt_H_capacity (n : WithTop ℕ∞) (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    ContDiffAt ℝ n P.H (P.Cap z) := by
  have hzd := lt_of_le_of_lt P.zs_mem.1 hz
  have hy : ContDiffAt ℝ n P.Y (P.localInv z hzd (P.Cap z)) := by
    rw [P.localInv_at z hzd]; exact P.contDiffAt_Y n z hzd
  exact (hy.comp (P.Cap z) (P.contDiffAt_localInv n z hzd)).congr_of_eventuallyEq
    (P.H_eventuallyEq_inverse z hz hz1)
lemma contDiffAt_H_late (n : WithTop ℕ∞) (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) :
    ContDiffAt ℝ n P.H x := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  simpa only [he] using P.contDiffAt_H_capacity n z hz.1 hz.2
lemma contDiffAt_H_contact (n : WithTop ℕ∞) (hqp : P.q < P.p) (hc : 0 < P.c)
  (hab : P.alpha < P.beta) :
    ContDiffAt ℝ n P.H (P.contactInput hqp hc hab) :=
  P.contDiffAt_H_late n _ (P.contactInput_mem hqp hc hab)

end C149.GeneralQubitScalar.Params
