/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalCapacityCore

/-! # Monotonicity of append capacities -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierDiagonalCapacity
open FourierJointSelector

theorem stdAppendFrac_antitone (M lam ε : ℝ) (K T : ℕ)
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hKT : K ≤ T) :
    stdAppendFrac M lam ε T≤stdAppendFrac M lam ε K := by
  have hlog : Real.log (8*(K:ℝ))≤Real.log (8*(T:ℝ)) :=
    Real.log_le_log (by positivity : (0:ℝ)<8*(K:ℝ)) (by exact_mod_cast Nat.mul_le_mul_left 8 hKT)
  have hM0 : 0<M:=by linarith
  have hgap : 0<macroGap M:=by
    unfold macroGap
    have hlogM : 0<Real.log (2*M):=Real.log_pos (by linarith)
    positivity
  have hd : jointD M (8*(K:ℝ))≤jointD M (8*(T:ℝ)):=div_le_div_of_nonneg_right hlog hgap.le
  unfold stdAppendFrac stdAppendPrice
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hd hM0.le]

theorem stdAppendCapacity_dominates (M lam ε : ℝ) (K T : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hKT : K ≤ T) :
    20≤(stdAppendCapacity M lam ε T:ℝ)*stdAppendFrac M lam ε K :=
  (stdAppendCapacity_size M lam ε T).trans
      (mul_le_mul_of_nonneg_left (stdAppendFrac_antitone M lam ε K T hM hK hKT) (by positivity))

end FourierDiagonalCapacity

end
end FourierBank
