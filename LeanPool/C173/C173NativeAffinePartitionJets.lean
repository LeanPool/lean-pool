/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeAffinePartition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Genuine physical Gibbs partition jets, with no negative model -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped BigOperators

namespace C173.Call47

variable {ι : Type*} [Fintype ι]

/-- The literal partition jet: the signed direction potential divided by
temperature, raised to the indicated order against the original Gibbs weight. -/
def nativeAffinePartitionJet (K D : ι → ι → ℝ) (T u du : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x, (-quarticPotential (fun _ ↦ du) 0 D x/T)^n *
    gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x

/-- The zero-order jet is the actual finite-volume partition function. -/
theorem nativeAffinePartitionJet_zero (K D : ι → ι → ℝ) (T u du t : ℝ) :
    nativeAffinePartitionJet K D T u du 0 t =
      gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T := by
  simp only [nativeAffinePartitionJet, pow_zero, one_mul, gibbsNormalizer]

/-- The first jet is exactly the signed derivative integral used in the
native first directional score. -/
theorem nativeAffinePartitionJet_one (K D : ι → ι → ℝ) (T u du t : ℝ) :
    nativeAffinePartitionJet K D T u du 1 t =
       ∫ x, (-quarticPotential (fun _ ↦ du) 0 D x/T) *
         gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x := by
  simp only [nativeAffinePartitionJet, pow_one]

private theorem integrable_gaussian_volume {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (-c * radiusSq x)) := by
  rw [volume_pi]
  simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
    Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_exp_neg_mul_sq hc)

/-- Uniform finite-volume integral bounds at every order and the actual
derivative from order (n) to (n + 1) on the unchanged physical interval.
The only domination premise is the positive quadratic lower margin of
the literal potential. No negative quartic density is introduced. -/
theorem native_affine_partition_jet_hasDerivWithinAt (K D : ι → ι → ℝ)
    {T u du m : ℝ} (hT : 0 < T) (hm : 0 < m) {s : Set ℝ} (hs : Convex ℝ s)
    (hCo : ∀ t ∈ s, ∀ x, m * radiusSq x ≤
      quarticPotential (fun _ ↦ u + t * du) 0 (affineStiffness K D t) x) (n : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ s, |nativeAffinePartitionJet K D T u du n t| ≤ C ∧
      HasDerivWithinAt (nativeAffinePartitionJet K D T u du n)
        (nativeAffinePartitionJet K D T u du (n + 1) t) s t := by
  let F (t : ℝ) (x : ι → ℝ) := gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x
  let A (x : ι → ℝ) := -quarticPotential (fun _ ↦ du) 0 D x/T
  let f (k : ℕ) (t : ℝ) (x : ι → ℝ) := A x ^ k * F t x
  let c := m/(2*T)
  let B := (absEntries D/2 + |du|/4)/T
  have hc : 0 < c := by dsimp only [c]; positivity
  have hEnt : 0 ≤ absEntries D := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hF (t : ℝ) (ht : t ∈ s) (x : ι → ℝ) : F t x ≤ Real.exp (-(2*c)*radiusSq x) := by
    unfold F gibbsWeight
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(m*radiusSq x)/T := div_le_div_of_nonneg_right (neg_le_neg (hCo t ht x)) hT.le
      _ = _ := by dsimp only [c]; ring
  have hA (x : ι → ℝ) : |A x| ≤ B*(1+radiusSq x)^2 := by
    let r := radiusSq x
    have hr : 0 ≤ r := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have h1 : r ≤ (1+r)^2 := by nlinarith only [hr, sq_nonneg r]
    have h2 : r^2 ≤ (1+r)^2 := by nlinarith only [hr]
    change |(-quarticPotential (fun _ ↦ du) 0 D x)/T| ≤ B*(1+r)^2
    rw [abs_div, abs_neg, abs_of_pos hT]
    calc
      _ ≤ (absEntries D/2*r+(|du|/4)*r^2)/T :=
        div_le_div_of_nonneg_right (abs_dirPotential_le D du x) hT.le
      _ ≤ ((absEntries D/2)*(1+r)^2+(|du|/4)*(1+r)^2)/T :=
        div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))) hT.le
      _ = _ := by dsimp only [B]; ring
  let C (k : ℕ) := B^k * ((2*k).factorial : ℝ)/c^(2*k)*Real.exp c
  let g (k : ℕ) (x : ι → ℝ) := C k * Real.exp (-c*radiusSq x)
  have hC (k : ℕ) : 0 ≤ C k := by unfold C; positivity
  have hg (k : ℕ) : Integrable (g k) := (integrable_gaussian_volume hc).const_mul _
  have hb (k : ℕ) (t : ℝ) (ht : t ∈ s) (x : ι → ℝ) : ‖f k t x‖ ≤ g k x := by
    let r := radiusSq x
    have hr : 0 ≤ r := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hPow := Real.pow_div_factorial_le_exp (c*(1+r)) (by positivity) (2*k)
    have hs₁ : (1+r)^(2*k) ≤ ((2*k).factorial : ℝ)/c^(2*k)*Real.exp (c*(1+r)) := by
      rw [mul_pow] at hPow
      have hn : (0 : ℝ) < (2*k).factorial := by positivity
      have hh := (div_le_iff₀ hn).mp hPow
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hc (2*k))).mpr
      simpa only [mul_comm] using hh
    have hk : |A x|^k ≤ B^k * (1+r)^(2*k) := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hA x) k
      simpa only [mul_pow, pow_mul] using hh
    have hFpos : 0 ≤ F t x := Real.exp_nonneg _
    rw [Real.norm_eq_abs]
    change |A x ^ k * F t x| ≤ _
    rw [abs_mul, abs_pow, abs_of_nonneg hFpos]
    calc
      _ ≤ (B^k * (1+r)^(2*k)) * Real.exp (-(2*c)*r) :=
        mul_le_mul hk (hF t ht x) hFpos (by positivity)
      _ ≤ (B^k * (((2*k).factorial : ℝ)/c^(2*k)*Real.exp (c*(1+r)))) *
          Real.exp (-(2*c)*r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₁ (by positivity))
          (Real.exp_nonneg _)
      _ = g k x := by
        have he : c*(1+r) + -(2*c)*r = c + (-c*r) := by ring
        unfold g C
        change _ = B^k * ((2*k).factorial : ℝ)/c^(2*k)*Real.exp c*Real.exp (-c*r)
        have he' : Real.exp (c*(1+r))*Real.exp (-(2*c)*r) =
            Real.exp c*Real.exp (-c*r) := by rw [← Real.exp_add, he, Real.exp_add]
        calc
          _ = (B^k*((2*k).factorial : ℝ)/c^(2*k)) *
              (Real.exp (c*(1+r))*Real.exp (-(2*c)*r)) := by ring
          _ = _ := by rw [he']; ring
  have hae (k : ℕ) (t : ℝ) : AEStronglyMeasurable (f k t) volume := by
    have hAcont : Continuous A := by unfold A quarticPotential; fun_prop
    exact ((hAcont.pow k).mul
      (continuous_gibbsWeight (fun _ ↦ u + t * du) 0
        (affineStiffness K D t) T)).aestronglyMeasurable
  have hi (k : ℕ) (t : ℝ) (ht : t ∈ s) : Integrable (f k t) :=
    (hg k).mono' (hae k t) (Eventually.of_forall (hb k t ht))
  refine ⟨∫ x, g n x, integral_nonneg (fun _ ↦ mul_nonneg (hC n) (Real.exp_nonneg _)), ?_⟩
  intro t ht
  refine ⟨?_, ?_⟩
  · change |∫ x, f n t x| ≤ ∫ x, g n x
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae (hi n t ht).abs (hg n) (Eventually.of_forall (fun x ↦ by
        simpa only [Real.norm_eq_abs] using hb n t ht x)))
  · exact hasDerivWithinAt_integral_on_segment_of_derivative_bound hs ht (hi n) (hg (n + 1))
      (Eventually.of_forall (fun x q hq ↦ by
        refine ⟨?_, hb (n + 1) q hq x⟩
        have h := (hasDerivWithinAt_gibbsWeight_affine K D T u du x s q).const_mul ((A x)^n)
        simpa only [f, F, A, pow_succ, mul_assoc] using h))

end C173.Call47
