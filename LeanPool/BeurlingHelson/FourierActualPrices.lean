/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.M8Exponent
public import LeanPool.BeurlingHelson.FourierConcreteGates
public import LeanPool.BeurlingHelson.FourierListTermination

/-! # Logarithmic bounds for capacities and list lengths -/

@[expose] public section
namespace FourierBank

namespace FourierActualPrices
open FourierM8Exponent FourierConcreteGates FourierListCompression FourierListTermination
open FourierMeasureGates FourierSmoothGate FourierJointSelector

/-- Literal compression capacity, not an asymptotic proxy. -/
theorem compression_capacity_log (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) :
    Real.log ((compressionCapacity M c:ℝ)+2) ≤
      (8192*M/m8theta M c)*Real.log ((M+m8eta M)/(m8eta M))+22 := by
  let E := (8192*M/m8theta M c)*Real.log ((M+m8eta M)/(m8eta M))
  have hm : 0<M := by linarith
  have heta : 0<m8eta M := by unfold m8eta; positivity
  have htheta : 0<m8theta M c := by unfold m8theta; positivity
  have hratio : 1≤(M+m8eta M)/(m8eta M) := (le_div_iff₀ heta).2 (by linarith)
  have hE : 0≤E := mul_nonneg (by positivity) (Real.log_nonneg hratio)
  have hEq : compressionFrac M c=Real.exp (-E) := by unfold compressionFrac E; congr 1; ring
  unfold compressionCapacity
  rw [hEq]
  exact log_capacity_ceiling E hE

/-- Literal append capacity including the joint macro entropy price. -/
theorem append_capacity_log (M c : ℝ) (K : ℕ) (hM : 1 ≤ M) (hc : 0 < c) (hK : 1 ≤ K) :
    Real.log ((appendCapacity M c K:ℝ)+2) ≤
      (jointC M (c/M)+jointD M (8*(K:ℝ)))*M+22 := by
  let E := (jointC M (c/M)+jointD M (8*(K:ℝ)))*M
  have hm : 0<M := by linarith
  have hK' : (1:ℝ)≤K := by exact_mod_cast hK
  have hc1 : 0≤jointC M (c/M) := by unfold jointC; positivity
  have hd1 : 0≤jointD M (8*(K:ℝ)) := by
    unfold jointD macroGap
    have hl : 0<Real.log (2*M) := Real.log_pos (by linarith)
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hE : 0≤E := mul_nonneg (add_nonneg hc1 hd1) hm.le
  have hEq : appendFraction M c K=Real.exp (-E) := by unfold appendFraction E; congr 1; ring
  unfold appendCapacity
  rw [hEq]
  exact log_capacity_ceiling E hE

/-- Exact dependence on the number of levels and compression capacity. -/
theorem list_length_log (J R L : ℕ) (hJ : J ≤ R * L) :
    Real.log ((J:ℝ)+1)≤Real.log ((R:ℝ)+2)+Real.log ((L:ℝ)+1) := by
  have hJ' : (J:ℝ)≤(R:ℝ)*(L:ℝ) := by exact_mod_cast hJ
  have hR0 : (0:ℝ)≤R := by positivity
  have hL0 : (0:ℝ)≤L := by positivity
  have hbound : (J:ℝ)+1≤((R:ℝ)+2)*((L:ℝ)+1) := by nlinarith
  calc
    _ ≤ Real.log (((R:ℝ)+2)*((L:ℝ)+1)) := Real.log_le_log (by positivity) hbound
    _ = _ := Real.log_mul (by positivity) (by positivity)

/-- The actual finite kernel family count, as a logarithmic inequality. -/
theorem concrete_gate_log (J h : ℕ) (M δ : ℝ) :
    Real.log (8*(Fintype.card (GateLabel J h M δ):ℝ))≤
      Real.log 16+Real.log ((h:ℝ)+1)+((h:ℝ)+1)*Real.log ((J:ℝ)+1)+
          2*Real.log ((meshN M (smoothEps δ):ℝ)+1) := by
  let Z := (meshN M (smoothEps δ):ℝ)+1
  let T := (Fintype.card (GateLabel J h M δ):ℝ)
  have hT : 0<T := by
      dsimp [T]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card (GateLabel J h M δ))
  have hCard := gateLabel_card J h M δ
  have hC : T≤((h:ℝ)+1)*((J:ℝ)+1)^h*((J:ℝ)+1)*2*Z^2 := by
    unfold T Z
    exact_mod_cast hCard
  have hP : 8*T≤16*(((h:ℝ)+1)*(((J:ℝ)+1)^(h+1))*Z^2) := by
    rw [pow_succ]
    nlinarith only [hC]
  calc
    _ ≤ Real.log (16*(((h:ℝ)+1)*(((J:ℝ)+1)^(h+1))*Z^2)) := Real.log_le_log (by positivity) hP
    _ = _ := by
      rw [Real.log_mul (by norm_num : (16:ℝ)≠0) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
          (by positivity),Real.log_pow,Real.log_pow]
      push_cast
      ring

end FourierActualPrices

end FourierBank
