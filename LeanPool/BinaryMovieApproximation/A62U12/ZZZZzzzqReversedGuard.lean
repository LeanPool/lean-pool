/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzpPalmGuardJoin

/-! Supports the binary-movie formalization, beginning with `reverseRate`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Time-reversed jump rate computed from reversed stationary flux. -/
def reverseRate (i j : X) := flux C j i/C.π i
omit [DecidableEq X] in
theorem reverse_flux (i j : X) : C.π i*reverseRate C i j=flux C j i := by
  unfold reverseRate;field_simp [(C.positive i).ne']
omit [DecidableEq X] in
theorem reverse_exits (i : X) : (∑ j,reverseRate C i j)=exits C i := by
  apply mul_left_cancel₀ (C.positive i).ne';simp only [Finset.mul_sum,reverse_flux,exits]
  exact (C.stationary i).symm
/-- Rival formed from stationary reversal of the original jump rates. -/
def reversedRival : Rival X where
  π:=C.π
  rate:=reverseRate C
  positive:=C.positive
  norm:=C.norm
  nonneg i j:=div_nonneg (mul_nonneg (C.positive _).le (C.nonneg ..)) (C.positive _).le
  loop i:=by simp [reverseRate,flux,C.loop]
  live i:=by rw [reverse_exits];exact C.live i
  reciprocal i j h:=by
    have pos:=pos_of_mul_pos_right ((div_pos_iff_of_pos_right
      (C.positive i)).mp h) (C.positive j).le
    exact div_pos (mul_pos (C.positive i) (C.reciprocal j i pos)) (C.positive j)
  stationary i:=by simp only [reverse_flux];exact (C.stationary i).symm
variable (d : X → Bool)
theorem killed_reversal (i j : Inside d) :
    C.π i*killedQ (priorPass C d) i j=C.π j*killedQ (priorPass (reversedRival C) d) j i := by
  by_cases h : i=j
  · subst j;simp only [killedQ,priorPass,color_loss,ite_true,mul_sub]
    change C.π i*C.rate i i-C.π i*exits C i=C.π i*reverseRate C i i-C.π i*∑ j,reverseRate C i j
    rw [reverse_flux,reverse_exits];rfl
  · simp only [killedQ,h,Ne.symm h,ite_false,sub_zero]
    exact (reverse_flux C j i).symm
theorem reverse_propagator (u : ℝ) (i j : Inside d) :
    C.π i*propM (killedQ (priorPass C d)) u i j=C.π j*propM (killedQ (priorPass
      (reversedRival C) d)) u j i := by
  let M := u • killedQ (priorPass C d);let N:=u • killedQ (priorPass (reversedRival C) d)
  have basic (i j : Inside d) : C.π i*M i j=C.π j*N j i := by
    dsimp [M,N];linear_combination u*(killed_reversal C d i j)
  have powr (n : ℕ) (i j : Inside d) : C.π i*(M^n) i j=C.π j*(N^n) j i := by
    induction n generalizing i j with
    | zero => by_cases h : i=j <;> simp [h,Ne.symm]
    | succ n ih =>
      rw [pow_succ M,pow_succ' N,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro k _
      calc
        _=(C.π i*(M^n) i k)*M k j := by ring
        _=(C.π k*M k j)*(N^n) k i := by rw [ih];ring
        _=_ := by rw [basic];ring
  have s1 := ((Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂:=ℝ) M) i) j).mul_left (C.π i))
  have s2 := ((Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂:=ℝ) N) j) i).mul_left (C.π j))
  apply HasSum.unique s1;apply s2.congr_fun;intro n
  change C.π i*((n.factorial:ℝ)⁻¹*(M^n) i j)=C.π j*((n.factorial:ℝ)⁻¹*(N^n) j i)
  linear_combination ((n.factorial:ℝ)⁻¹)*(powr n i j)
theorem reverse_survival_is_guard (u : ℝ) (j : Inside d) :
    ∑ k,propM (killedQ (priorPass (reversedRival C) d)) u j k = ageRow (priorPass C
      d) u j/C.π j := by
  apply (eq_div_iff (C.positive _).ne').mpr
  unfold ageRow;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro k _
  change _=C.π k*propM (killedQ (priorPass C d)) u k j
  rw [mul_comm,reverse_propagator]
end A62U12.Ideal
