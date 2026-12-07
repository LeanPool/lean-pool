/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FastGenerator
public import Mathlib.Tactic

/-! Bit Reset for the selected C153 scope. -/

@[expose] public section

noncomputable section
namespace CXS61Lean3.BitReset
open Finset Matrix

/-- Actual Bernoulli(p) masses on the two reset phases. -/
def bitMass (p : ℝ) (a : Fin 2) : ℝ := if a = 0 then 1-p else p

/-- A physical phase change contributes exactly one displacement. -/
def jump (a b : Fin 2) : ℝ := if a = b then 0 else 1

/-- The product mass of three independent Bernoulli reset phases. -/
def tripleMass (p : ℝ) (x : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  bitMass p x.1 * bitMass p x.2.1 * bitMass p x.2.2

/-- The product mass of two independent pairs of Bernoulli reset phases. -/
def quadrupleMass (p : ℝ) (x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℝ :=
  bitMass p x.1.1 * bitMass p x.1.2 * bitMass p x.2.1 * bitMass p x.2.2

theorem bitMass_nonnegative {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 2) :
    0 ≤ bitMass p a := by
  fin_cases a <;> simp [bitMass] <;> linarith

theorem tripleMass_nonnegative {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin 2 × Fin 2 × Fin 2) : 0 ≤ tripleMass p x := by
  exact mul_nonneg (mul_nonneg (bitMass_nonnegative hp0 hp1 _) (bitMass_nonnegative hp0 hp1 _))
    (bitMass_nonnegative hp0 hp1 _)

theorem tripleMass_sum (p : ℝ) : ∑ x, tripleMass p x = 1 := by
  norm_num [tripleMass, bitMass, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- A genuine normalized probability law of three independent reset bits. -/
def triplePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2 × Fin 2 × Fin 2) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (tripleMass p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => tripleMass_nonnegative hp0 hp1 x),
      tripleMass_sum]
    simp)

theorem triplePMF_real (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 2 × Fin 2 × Fin 2) :
    (triplePMF p hp0 hp1 x).toReal = tripleMass p x := by
  exact ENNReal.toReal_ofReal (tripleMass_nonnegative hp0 hp1 x)

/-- Exact positive zero-boundary smoothing: the free center contributes 2 Bernoulli(p).
This is a finite-law identity, not a supplied conditional-distribution assumption. -/
theorem zero_boundary_factor (p : ℝ) (f : ℝ → ℝ) :
    ∑ x : Fin 2 × Fin 2 × Fin 2,
      (if x.1 = 0 ∧ x.2.2 = 0 then
        tripleMass p x * f (jump x.1 x.2.1 + jump x.2.1 x.2.2) else 0) =
      (1-p)^2 * ((1-p)*f 0 + p*f 2) := by
  norm_num [tripleMass,bitMass,jump,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem first_jump_mean (p : ℝ) :
    ∑ x : Fin 2 × Fin 2 × Fin 2, tripleMass p x * jump x.1 x.2.1 =
      2*p*(1-p) := by
  norm_num [tripleMass,bitMass,jump,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem second_jump_mean (p : ℝ) :
    ∑ x : Fin 2 × Fin 2 × Fin 2, tripleMass p x * jump x.2.1 x.2.2 =
      2*p*(1-p) := by
  norm_num [tripleMass,bitMass,jump,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem adjacent_jump_product (p : ℝ) :
    ∑ x : Fin 2 × Fin 2 × Fin 2,
      tripleMass p x * (jump x.1 x.2.1 * jump x.2.1 x.2.2) = p*(1-p) := by
  norm_num [tripleMass,bitMass,jump,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem adjacent_jump_covariance (p : ℝ) :
    (∑ x : Fin 2 × Fin 2 × Fin 2,
      tripleMass p x * (jump x.1 x.2.1 * jump x.2.1 x.2.2)) -
    (∑ x : Fin 2 × Fin 2 × Fin 2, tripleMass p x * jump x.1 x.2.1) *
    (∑ x : Fin 2 × Fin 2 × Fin 2, tripleMass p x * jump x.2.1 x.2.2) =
      p*(1-p)*(1-2*p)^2 := by
  rw [adjacent_jump_product,first_jump_mean,second_jump_mean]
  ring

/-- Exact finite-event second moment of the physical two-jump count. -/
theorem two_jump_second_moment (p : ℝ) :
    ∑ x : Fin 2 × Fin 2 × Fin 2,
      tripleMass p x * (jump x.1 x.2.1 + jump x.2.1 x.2.2)^2 = 6*p*(1-p) := by
  norm_num [tripleMass,bitMass,jump,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring


/-- Disjoint reset increments have exactly factored product moments. -/
theorem disjoint_jump_product (p : ℝ) :
    ∑ x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      quadrupleMass p x * (jump x.1.1 x.1.2 * jump x.2.1 x.2.2) =
      (2*p*(1-p))^2 := by
  norm_num [quadrupleMass,bitMass,jump,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

/-- A nondegenerate asymmetric reset law has positively correlated neighboring displacements. -/
theorem adjacent_jump_covariance_strict {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hhalf : p ≠ 1 / 2) :
    0 < (∑ x : Fin 2 × Fin 2 × Fin 2,
      tripleMass p x * (jump x.1 x.2.1 * jump x.2.1 x.2.2)) -
    (∑ x : Fin 2 × Fin 2 × Fin 2, tripleMass p x * jump x.1 x.2.1) *
    (∑ x : Fin 2 × Fin 2 × Fin 2, tripleMass p x * jump x.2.1 x.2.2) := by
  rw [adjacent_jump_covariance]
  apply mul_pos (mul_pos hp0 (sub_pos.mpr hp1))
  apply sq_pos_of_ne_zero
  intro h
  apply hhalf
  linarith

/-- The exact latent dependence coefficient in the physical rate coordinates. -/
theorem physical_covariance (h M : ℝ) (hs : h + M ≠ 0) :
    (h/(h+M))*(1-h/(h+M))*(1-2*(h/(h+M)))^2 =
      h*M*(M-h)^2/(h+M)^4 := by
  field_simp
  ring

/-- Direct reset-bit bridge to the actual fast uniformization kernel. -/
theorem physical_bitMass (h M : ℝ) (hs : h + M ≠ 0) (a : Fin 2) :
    bitMass (h/(h+M)) a = Fast.fastStationary h M a := by
  fin_cases a <;> simp [bitMass,Fast.fastStationary]
  field_simp
  ring

theorem physical_triple_path (h M : ℝ) (hs : h + M ≠ 0)
    (a b c : Fin 2) :
    Fast.fastStationary h M a * Fast.fastUniform h M 1 b a *
      Fast.fastUniform h M 1 c b = tripleMass (h/(h+M)) (a,b,c) := by
  simp only [Fast.fast_uniform_reset, ite_self,mul_one,tripleMass]
  rw [physical_bitMass h M hs,physical_bitMass h M hs,physical_bitMass h M hs]

/-- Actual two-reset displacement law obtained by summing the triple-bit probabilities. -/
def twoCount (x : Fin 2 × Fin 2 × Fin 2) : Fin 3 :=
  if x.1 = x.2.1 then (if x.2.1 = x.2.2 then 0 else 1)
  else (if x.2.1 = x.2.2 then 1 else 2)

/-- The mass of exactly `j` phase changes across two successive resets sharing the middle phase.
-/
def twoMass (p : ℝ) (j : Fin 3) : ℝ :=
  ∑ x : Fin 2 × Fin 2 × Fin 2, if twoCount x = j then tripleMass p x else 0

/-- The exact time-one uniformization endpoint masses, convolved twice. -/
def iidTwoMass (p : ℝ) : Fin 3 → ℝ :=
  ![(1-2*p*(1-p))^2, 4*p*(1-p)*(1-2*p*(1-p)), 4*(p*(1-p))^2]

theorem twoMass_explicit (p : ℝ) :
    twoMass p = ![1-3*p*(1-p),2*p*(1-p),p*(1-p)] := by
  ext j
  fin_cases j <;>
    norm_num [twoMass,twoCount,tripleMass,bitMass,Fintype.sum_prod_type,Fin.sum_univ_two]
    <;> ring

/-- Independent copies of the one-reset displacement, represented by four iid bits. -/
def iidCount (x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Fin 3 :=
  if x.1.1 = x.1.2 then (if x.2.1 = x.2.2 then 0 else 1)
  else (if x.2.1 = x.2.2 then 1 else 2)

theorem iidTwoMass_actual_product (p : ℝ) (j : Fin 3) :
    iidTwoMass p j = ∑ x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      if iidCount x = j then quadrupleMass p x else 0 := by
  fin_cases j <;>
    norm_num [iidTwoMass,iidCount,quadrupleMass,bitMass,Fintype.sum_prod_type,Fin.sum_univ_two]
    <;> ring

theorem twoMass_nonnegative {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin 3) :
    0 ≤ twoMass p j := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact tripleMass_nonnegative hp0 hp1 x
  · exact le_refl _

theorem twoMass_sum (p : ℝ) : ∑ j, twoMass p j = 1 := by
  rw [twoMass_explicit]
  norm_num [Fin.sum_univ_succ]
  ring

/-- The normalized law of the number of phase changes across two successive resets. -/
def twoEndpointPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (twoMass p j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => twoMass_nonnegative hp0 hp1 j),twoMass_sum]
    simp)

theorem twoEndpointPMF_real (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin 3) :
    (twoEndpointPMF p hp0 hp1 j).toReal = twoMass p j := by
  exact ENNReal.toReal_ofReal (twoMass_nonnegative hp0 hp1 j)

/-- A new exact semigroup-defect polynomial for the real uniformized reset process. -/
theorem two_reset_defect (p z : ℝ) :
    (∑ j : Fin 3, (twoMass p j-iidTwoMass p j)*z^(j:ℕ)) =
      p*(1-p)*(1-2*p)^2*(z-1)^2 := by
  rw [twoMass_explicit]
  norm_num [iidTwoMass,Fin.sum_univ_succ]
  ring

/-- Exact endpoint total variation after two reset opportunities against two iid endpoints.
This concerns the actual discrete uniformized law, not continuous observation time. -/
theorem two_reset_total_variation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1/2:ℝ)*(∑ j : Fin 3, |twoMass p j-iidTwoMass p j|) =
      2*p*(1-p)*(1-2*p)^2 := by
  have hd : 0 ≤ p*(1-p)*(1-2*p)^2 := by positivity
  rw [twoMass_explicit]
  have h0 : 1-3*p*(1-p)-(1-2*p*(1-p))^2 = p*(1-p)*(1-2*p)^2 := by ring
  have h1 : 2*p*(1-p)-4*p*(1-p)*(1-2*p*(1-p)) = -(2*(p*(1-p)*(1-2*p)^2)) := by ring
  have h2 : p*(1-p)-4*(p*(1-p))^2 = p*(1-p)*(1-2*p)^2 := by ring
  simp only [Fin.sum_univ_three]
  change (1/2:ℝ) * (|1-3*p*(1-p)-(1-2*p*(1-p))^2| +
    |2*p*(1-p)-4*p*(1-p)*(1-2*p*(1-p))| +
    |p*(1-p)-4*(p*(1-p))^2|) = _
  simp only [h0,h1,h2,abs_neg,abs_of_nonneg hd,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

end CXS61Lean3.BitReset
