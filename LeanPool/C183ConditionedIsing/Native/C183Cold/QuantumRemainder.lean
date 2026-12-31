/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.MinorTail

/-! The cut remainder is compared to the literal domino quantum of CP29,
not merely to a nominal exponential or to a hypothesis about the odds. -/

@[expose] public section

namespace C183Cold
noncomputable section

open Classical Finset C183X C183Dipole in
theorem normalized_quantum_factor (β J t : ℝ) :
    quantum β J t*Real.exp (β*activationEnergy J t) =
      (1-Real.exp (-4*β*t))^3*(1+Real.exp (-4*β*t)) := by
  let u := Real.exp (-4*β*t)
  have u0 : u≠0 := (Real.exp_pos _).ne'
  have m8 : Real.exp (-8*β*t)=u^2 := by
    unfold u
    rw [←Real.exp_natCast_mul]
    congr 1
    ring
  have p8 : Real.exp (8*β*t)=(u^2)⁻¹ := by
    rw [←m8,←Real.exp_neg]
    congr 1
    ring
  have p4 : Real.exp (4*β*t)=u⁻¹ := by
    unfold u
    rw [←Real.exp_neg]
    congr 1
    ring
  have e : Real.exp (-12*β*J)*Real.exp (β*activationEnergy J t)=u^2 := by
    rw [←Real.exp_add,←m8]
    congr 1
    unfold activationEnergy
    ring
  unfold quantum
  rw [Real.sinh_eq,Real.sinh_eq,p8,show -(8*β*t) = -8*β*t by ring,m8,p4,
    show -(4*β*t) = -4*β*t by ring]
  change 2*Real.exp (-12*β*J)*(((u^2)⁻¹-u^2)/2-2*((u⁻¹-u)/2))*
    Real.exp (β*activationEnergy J t)=(1-u)^3*(1+u)
  calc
    _ = (Real.exp (-12*β*J)*Real.exp (β*activationEnergy J t))*
        ((u^2)⁻¹-u^2-2*(u⁻¹-u)) := by ring
    _ = _ := by
      rw [e]
      field_simp [u0]
      ring

open Classical Finset C183X C183Dipole in
theorem quantum_lower_normalized {β J t : ℝ} (h : Real.exp (-4 * β * t) ≤ 1 / 2) :
    1/8≤quantum β J t*Real.exp (β*activationEnergy J t) := by
  rw [normalized_quantum_factor]
  have u := (Real.exp_pos (-4*β*t)).le
  have q : (1/2:ℝ)^3≤(1-Real.exp (-4*β*t))^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have f : (1-Real.exp (-4*β*t))^3≤
      (1-Real.exp (-4*β*t))^3*(1+Real.exp (-4*β*t)) :=
    le_mul_of_one_le_right (pow_nonneg (by linarith) _) (by linarith)
  exact (by norm_num : (1/8:ℝ)≤(1/2:ℝ)^3).trans (q.trans f)

variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
theorem strict_remainder_at_actual_quantum {β J t : ℝ} (β0 : 0 < β) (t0 : 0 < t) (td : t ≤ J)
    (L8 : 8 ≤ L) (small : Real.exp (-4 * β * t) ≤ 1 / 2) (a : Mark L) :
    |actualOdds β J t a-twoMinorOdds β J t a| / quantum β J t ≤
      8*(2:ℝ)^(L*L)*Real.exp (-β*(thirdEnergyGap J t L-activationEnergy J t)) := by
  have q := quantum_positive (J:=J) β0 t0
  apply (div_le_iff₀ q).mpr
  have h := normalized_minor_remainder β0.le t0.le td L8 a
  have e := quantum_lower_normalized (J:=J) small
  have d : 1≤8*quantum β J t*Real.exp (β*activationEnergy J t) := by nlinarith only [e]
  calc
    _ ≤ |actualOdds β J t a-twoMinorOdds β J t a| *
        (8*quantum β J t*Real.exp (β*activationEnergy J t)) :=
      le_mul_of_one_le_right (abs_nonneg _) d
    _ = 8*quantum β J t*(|actualOdds β J t a-twoMinorOdds β J t a| *
        Real.exp (β*activationEnergy J t)) := by ring
    _ ≤ _ := by
      have v := mul_le_mul_of_nonneg_left h (show 0≤8*quantum β J t by positivity)
      convert v using 1; ring

open Classical Finset C183X C183Dipole in
/-- Uniform bound on the entire magnitude orbit, by deterministic control
of the true thermal sums. The volume-dependent prefactor is retained. -/
theorem strict_orbit_quantum_remainder {β J t : ℝ} (β0 : 0 < β) (t0 : 0 < t) (td : t ≤ J)
    (L8 : 8 ≤ L) (small : Real.exp (-4 * β * t) ≤ 1 / 2) (a : Mark L) (c : Code L) :
    |actualOdds β J t (rowAction c a)-twoMinorOdds β J t (rowAction c a)| / quantum β J t ≤
      8*(2:ℝ)^(L*L)*Real.exp (-β*(thirdEnergyGap J t L-activationEnergy J t)) :=
  strict_remainder_at_actual_quantum β0 t0 td L8 small _

end
end C183Cold
