/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzqReversedGuard

/-! Supports the binary-movie formalization, beginning with `native_guard_inverse`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
theorem native_guard_inverse {K B u s m : ℝ} (hK : 1 ≤ K) (peak : ∀ i, exits C i ≤ K / s ^ 2)
    (hu : 0 < u) (hs : 0 < s) (hs1 : s ≤ 1) (hm : 0 < m) (hl : 2 * s ≤ B)
    (small : 6 * (3 + (2 / u) * (2 + Real.log K)) * Real.sqrt s ≤ B ^ 2 * m / 2) (o : X) (ho : b o =
        false) (i :
      Inside b)
    (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
    (past : ∀ (j : Inside (opp b)) (k : Inside b), g j k ≤ ∑ l,
      propM (killedQ (priorPass (reversedRival C) (opp b))) u j l)
    (a : Inside b → X → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1)
    (early : u * (∫ t in B - s..B, successDensity (palmPass C b g hg) a t) ≤ u * m * s / 16)
    (late : 9 * (u * m * s) / 16 ≤ u * (∫ t in B..B + s, successDensity (palmPass C b g hg) a t)) :
    B^2*m/(4*s)≤dissipation C := by
  have cap : 1≤K/s^2 := (one_le_div (sq_pos_of_pos
    hs)).mpr (by nlinarith [sq_nonneg (1-s),mul_nonneg hs.le (sub_nonneg.mpr hs1)])
  have guard (j : Inside (opp b)) (k : Inside b) : C.π j*g j k≤ageRow (priorPass C
    (opp b)) u j := by
    have e:=past j k;rw [reverse_survival_is_guard] at e;simpa [mul_comm] using
        (le_div_iff₀ (C.positive j)).mp e
  have le:=guarded_signal_lower C b cap peak hu hs hm hl o ho i g hg guard a ha early late
  let A:=2/u
  have hA : 0≤A:=by dsimp [A];positivity
  have hr:=Real.log_nonneg hK
  have hslog:=Real.log_nonneg (show 1≤1/s from (one_le_div hs).mpr hs1)
  have lr : Real.log (K/s^2)=Real.log K+2*Real.log (1/s) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_div one_ne_zero hs.ne',
        Real.log_one];ring
  rw [lr] at le
  have hq : 0≤3+A*(2+Real.log K) := by positivity
  have lb : (B^2*m/2)/s-(3+A*(2+Real.log K))*(1+Real.log (1/s))≤dissipation C := by
    change _-A*(1+(Real.log K+2*Real.log (1/s)))-3≤_ at le
    rw [show (B^2*m/2)/s=B^2*m/(2*s) by ring]
    nlinarith only [le,hA,hslog,mul_nonneg (mul_nonneg hA hr) hslog]
  convert A62U12.inverse_cost_after_log hq hs hs1 small lb using 1; ring
end A62U12.Ideal
