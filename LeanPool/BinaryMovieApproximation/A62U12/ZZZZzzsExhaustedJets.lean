/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzrScoreGenerator

/-! Supports the binary-movie formalization, beginning with `launchTest`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Take an ordinary stationary mean of the degree-zero output coefficient. -/
def launchTest (v : JetSite X → ℝ) : Mat (JetSite X)→L[ℝ]ℝ := LinearMap.toContinuousLinearMap
  {toFun := fun M => ordinaryJet C (testM M v)
   map_add' := by intro a b;simp [testM,ordinaryJet,add_mul,mul_add,Finset.sum_add_distrib]
   map_smul' := by intro a M;simp [testM,ordinaryJet,Finset.mul_sum,mul_left_comm,mul_assoc]}
omit [DecidableEq X] in
theorem launch_apply (v : JetSite X → ℝ) (M : Mat (JetSite X)) :
    launchTest C v M=ordinaryJet C (testM M v) := rfl
theorem square_power (n : ℕ) :
    launchTest C (terminalJet 2) ((jetGenerator C)^(n+2))=0 := by
  rw [launch_apply,pow_succ,test_product,jet_on_square,base_powers_vanish]
omit [Fintype X] [DecidableEq X] in
theorem terminal_zero : terminalJet (X:=X) 0=baseJet (fun _ => 1) := rfl
theorem probability_powers (n : ℕ) : launchTest C (terminalJet 0) ((jetGenerator C)^(n+1))=0 := by
  rw [launch_apply,terminal_zero,base_powers_vanish]
theorem scalar_series (v : JetSite X → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹*t^n)*launchTest C v ((jetGenerator C)^n))
       (launchTest C v (propM (jetGenerator C) t)) := by
  have h := (launchTest C v).hasSum (propM_hasSum (jetGenerator C) t)
  simpa only [Function.comp_apply, smul_pow, smul_smul, map_smul, smul_eq_mul] using h
theorem stationary_horizon_mass (t : ℝ) :
    launchTest C (terminalJet 0) (propM (jetGenerator C) t)=1 := by
  have h := scalar_series C (terminalJet 0) t
  have hz (n : ℕ) (hn : n ∉ Finset.range 1) :
      ((n.factorial:ℝ)⁻¹*t^n)*launchTest C (terminalJet 0) ((jetGenerator C)^n)=0 := by
    cases n with
    | zero => simp at hn
    | succ n => rw [probability_powers,mul_zero]
  rw [h.unique (hasSum_sum_of_ne_finset_zero hz)]
  simp [launch_apply,tested_identity,ordinaryJet,terminalJet,C.norm]
theorem stationary_horizon_square (t : ℝ) :
    launchTest C (terminalJet 2) (propM (jetGenerator C) t) =
      t * ∑ i, C.π i * localEnergy C i := by
  have h := scalar_series C (terminalJet 2) t
  have hz (n : ℕ) (hn : n ∉ Finset.range 2) :
    ((n.factorial : ℝ)⁻¹ * t ^ n) * launchTest C (terminalJet 2) ((jetGenerator C) ^ n) = 0 := by
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_add_of_le (show 2 ≤ n by simpa only [Finset.mem_range, not_lt] using hn)
    rw [add_comm 2 k, square_power, mul_zero]
  rw [h.unique (hasSum_sum_of_ne_finset_zero hz)]
  simp [Finset.sum_range_succ, launch_apply, tested_identity, ordinaryJet, terminalJet,
    jet_on_square, baseJet]
theorem cap_jet (t : ℝ) (n : ℕ) (k : Fin 3) :
    routeInt n t (fun ls r => ∑ i,C.π i*(horizonD C 0 r i ls*(horizonS C r i ls)^k.val))=
    launchTest C (terminalJet k) (partialP (stillGen C) (∑ j,jumpJet C j) n t) := by
  rw [←integral_strata];apply route_congr;intro ls r
  unfold launchTest;change _=∑ i,C.π i*_
  apply Finset.sum_congr rfl;intro i _;congr 1
  simpa [polyAt] using (scored_route C 0 r ls k i).symm
end A62U12.Ideal
