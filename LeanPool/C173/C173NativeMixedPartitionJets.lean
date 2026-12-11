/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeAffinePartitionJets
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Genuine mixed Gibbs normalization jets on the physical graph chart -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped Topology BigOperators

namespace C173.Call47
open RootDensity

/-- Native trap, graph spring and centered quartic parameters, in the
order ((a,k,u)) of the frozen physical chart. -/
abbrev NativeGraphParams := ℝ × ℝ × ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The actual centered graph potential, also used for a signed
direction when it appears as a polynomial multiplier, not as a law. -/
def nativeGraphPotential (θ : NativeGraphParams) (x : ι → ℝ) : ℝ :=
  quarticPotential (fun _ ↦ θ.2.2) 0 (harmonicGraphMatrix G θ.1 θ.2.1) x

/-- The product of signed direction potentials accompanying a word of
mixed differentiations of the original Boltzmann weight. -/
def nativeGraphPartitionMultiplier (T : ℝ) : List NativeGraphParams → (ι → ℝ) → ℝ
  | [] => fun _ ↦ 1
  | v :: w => fun x ↦ (-nativeGraphPotential G v x/T) * nativeGraphPartitionMultiplier T w x

/-- Actual mixed Gibbs partition jet. An ordered word lists the
inserted differentiation directions, which may be distinct. -/
def nativeGraphMixedPartitionJet (T : ℝ) (w : List NativeGraphParams)
    (θ : NativeGraphParams) : ℝ :=
  ∫ x, nativeGraphPartitionMultiplier G T w x *
    gibbsWeight (fun _ ↦ θ.2.2) 0 (harmonicGraphMatrix G θ.1 θ.2.1) T x

/-- The empty word is the unchanged physical Gibbs normalizer. -/
theorem nativeGraphMixedPartitionJet_nil (T : ℝ) (θ : NativeGraphParams) :
    nativeGraphMixedPartitionJet G T [] θ =
      gibbsNormalizer (fun _ ↦ θ.2.2) 0 (harmonicGraphMatrix G θ.1 θ.2.1) T := by
  simp only [nativeGraphMixedPartitionJet, nativeGraphPartitionMultiplier, one_mul, gibbsNormalizer]

private theorem continuous_graphPotential_param (x : ι → ℝ) :
    Continuous (fun θ ↦ nativeGraphPotential G θ x) := by
  simp only [nativeGraphPotential, quarticPotential, harmonicGraphMatrix,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem continuous_multiplier (T : ℝ) (w : List NativeGraphParams) :
    Continuous (nativeGraphPartitionMultiplier G T w) := by
  induction w with
  | nil => exact continuous_const
  | cons v w hw =>
    have h : Continuous (nativeGraphPotential G v) := by
      unfold nativeGraphPotential quarticPotential
      fun_prop
    exact (h.neg.div_const T).mul hw

private theorem multiplier_bound {T : ℝ} (hT : 0 < T) (w : List NativeGraphParams) :
    ∃ C ≥ 0, ∀ x, |nativeGraphPartitionMultiplier G T w x| ≤
      C * (1 + radiusSq x) ^ (2 * w.length) := by
  induction w with
  | nil => exact ⟨1, zero_le_one, fun x ↦ by simp [nativeGraphPartitionMultiplier]⟩
  | cons v w ih =>
    obtain ⟨C, hC, h⟩ := ih
    let D := harmonicGraphMatrix G v.1 v.2.1
    let c := (absEntries D/2+|v.2.2|/4)/T
    have hD : 0 ≤ absEntries D := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
    have hc : 0 ≤ c := by unfold c; positivity
    refine ⟨c * C, mul_nonneg hc hC, fun x ↦ ?_⟩
    let r := radiusSq x
    have hr : 0 ≤ r := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have h1 : r ≤ (1 + r) ^ 2 := by nlinarith only [hr, sq_nonneg r]
    have h2 : r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith only [hr]
    have hv : |(-nativeGraphPotential G v x)/T| ≤ c * (1 + r) ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hT]
      apply (div_le_div_of_nonneg_right (abs_dirPotential_le D v.2.2 x) hT.le).trans
      calc
        _ ≤ ((absEntries D/2) * (1 + r) ^ 2 + (|v.2.2|/4) * (1 + r) ^ 2)/T :=
          div_le_div_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 (by positivity))) hT.le
        _ = _ := by unfold c; ring
    rw [nativeGraphPartitionMultiplier, abs_mul, List.length_cons, Nat.mul_succ, pow_add]
    exact (mul_le_mul hv (h x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem graph_potential_coercive {a₀ : ℝ} {θ : NativeGraphParams}
    (ha : a₀ ≤ θ.1) (hk : 0 ≤ θ.2.1) (hu : 0 ≤ θ.2.2) (x : ι → ℝ) :
    a₀/2 * radiusSq x ≤ nativeGraphPotential G θ x := by
  have hr : 0 ≤ radiusSq x := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hp := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) hr).trans
    (harmonicGraphMatrix_coercive G _ hk x)
  have hq : 0 ≤ ∑ i, θ.2.2 * (x i) ^ 4 := sum_nonneg (fun _ _ ↦ by positivity)
  simp only [nativeGraphPotential, quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero,
    zero_div, add_zero] at hp ⊢
  linarith only [hp, hq]

omit [DecidableEq ι] in
private theorem integrable_graph_gaussian {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (-c * radiusSq x)) := by
  rw [volume_pi]
  simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
    Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_exp_neg_mul_sq hc)

private theorem graph_partition_mixed_bound {T amin : ℝ} (hT : 0 < T) (ha : 0 < amin)
    (w : List NativeGraphParams) :
    ∃ A : (ι → ℝ) → ℝ, Integrable A ∧
      ∀ θ : NativeGraphParams, amin ≤ θ.1 → 0 ≤ θ.2.1 → 0 ≤ θ.2.2 → ∀ x,
        ‖nativeGraphPartitionMultiplier G T w x *
          gibbsWeight (fun _ ↦ θ.2.2) 0 (harmonicGraphMatrix G θ.1 θ.2.1) T x‖ ≤ A x := by
  obtain ⟨C, hC, h⟩ := multiplier_bound G hT w
  let c := amin/(4 * T)
  have hc : 0 < c := by unfold c; positivity
  let n := 2 * w.length
  let B := (n.factorial : ℝ)/c ^ n
  refine ⟨fun x ↦ (C * B * Real.exp c) * Real.exp (-c * radiusSq x),
    (integrable_graph_gaussian hc).const_mul _, fun θ h₁ h₂ h₃ x ↦ ?_⟩
  let r := radiusSq x
  have hr : 0 ≤ r := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hj := Real.pow_div_factorial_le_exp (c * (1 + r)) (by positivity) n
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hj' := (div_le_iff₀ hn).mp hj
  rw [mul_pow] at hj'
  have hpoly : (1 + r) ^ n ≤ B * Real.exp (c * (1 + r)) := by
    unfold B
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hc n)).mpr
    simpa only [mul_comm] using hj'
  have hV := graph_potential_coercive G h₁ h₂ h₃ x
  let f := gibbsWeight (fun _ ↦ θ.2.2) 0 (harmonicGraphMatrix G θ.1 θ.2.1) T x
  have hf₀ : 0 ≤ f := Real.exp_nonneg _
  have hf : f ≤ Real.exp (-(2 * c) * r) := by
    apply Real.exp_le_exp.mpr
    change (-nativeGraphPotential G θ x)/T ≤ _
    calc
      _ ≤ -(amin/2 * radiusSq x)/T := div_le_div_of_nonneg_right (neg_le_neg hV) hT.le
      _ = _ := by unfold c r; ring
  change ‖nativeGraphPartitionMultiplier G T w x * f‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf₀]
  calc
    _ ≤ (C * (B * Real.exp (c * (1 + r)))) * Real.exp (-(2 * c) * r) :=
      mul_le_mul ((h x).trans (mul_le_mul_of_nonneg_left hpoly hC)) hf hf₀ (by positivity)
    _ = _ := by
      have he : Real.exp (c * (1 + r)) * Real.exp (-(2 * c) * r) = Real.exp c * Real.exp (-c
        * r) := by
        rw [← Real.exp_add, show c * (1 + r) + -(2 * c) * r=c + (-c * r) by ring, Real.exp_add]
      change _ = C * B * Real.exp c * Real.exp (-c * r)
      calc
        _ = C * B * (Real.exp (c * (1 + r)) * Real.exp (-(2 * c) * r)) := by ring
        _ = _ := by rw [he]; ring

/-- Every actual mixed partition jet is jointly continuous on a physical
parameter chart with a common positive trap margin. The common Gaussian
domination is derived from the Gibbs potential, not assumed. -/
theorem nativeGraphMixedPartitionJet_continuousOn {T amin : ℝ}
    (hT : 0 < T) (ha : 0 < amin) (w : List NativeGraphParams) {s : Set NativeGraphParams}
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2) :
    ContinuousOn (nativeGraphMixedPartitionJet G T w) s := by
  intro θ hθ
  obtain ⟨A, hA, h⟩ := graph_partition_mixed_bound G hT ha w
  let f (z : NativeGraphParams) (x : ι → ℝ) :=
    nativeGraphPartitionMultiplier G T w x *
      gibbsWeight (fun _ ↦ z.2.2) 0 (harmonicGraphMatrix G z.1 z.2.1) T x
  change Tendsto (fun z ↦ ∫ x, f z x) (𝓝[s] θ) (𝓝 (∫ x, f θ x))
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := f) A ?_ ?_ hA ?_
  · exact Eventually.of_forall (fun (z : NativeGraphParams) ↦ ((continuous_multiplier G T w).mul
      (continuous_gibbsWeight (fun _ ↦ z.2.2) 0 (harmonicGraphMatrix G z.1 z.2.1)
        T)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨h₁, h₂, h₃⟩ := hBox z hz
    exact Eventually.of_forall (h z h₁ h₂ h₃)
  · exact Eventually.of_forall (fun x ↦
      (show Continuous (fun z ↦ f z x) from
        continuous_const.mul (Real.continuous_exp.comp ((continuous_graphPotential_param G
          x).neg.div_const T))).continuousWithinAt)

/-- Differentiating a mixed-word partition jet along another physical
segment inserts its actual new direction. Fixed directions in the word
need not equal the current segment direction. -/
theorem nativeGraphMixedPartitionJet_segment_deriv {T amin : ℝ}
    (hT : 0 < T) (ha : 0 < amin) (w : List NativeGraphParams) {s : Set ℝ} (hs : Convex ℝ s)
    (a v : NativeGraphParams) {t : ℝ} (ht : t ∈ s)
    (hBox : ∀ z ∈ s, amin ≤ (a + z • v).1 ∧ 0 ≤ (a + z • v).2.1 ∧ 0 ≤ (a + z • v).2.2) :
    HasDerivWithinAt (fun z : ℝ ↦ nativeGraphMixedPartitionJet G T w (a + z • v))
      (nativeGraphMixedPartitionJet G T (v::w) (a + t • v)) s t := by
  obtain ⟨A, hA, hAb⟩ := graph_partition_mixed_bound G hT ha w
  obtain ⟨B, hB, hBb⟩ := graph_partition_mixed_bound G hT ha (v::w)
  let f (z : ℝ) (x : ι → ℝ) := nativeGraphPartitionMultiplier G T w x *
    gibbsWeight (fun _ ↦ (a + z • v).2.2) 0 (harmonicGraphMatrix G (a + z • v).1 (a + z •
      v).2.1) T x
  let f' (z : ℝ) (x : ι → ℝ) := nativeGraphPartitionMultiplier G T (v::w) x *
    gibbsWeight (fun _ ↦ (a + z • v).2.2) 0 (harmonicGraphMatrix G (a + z • v).1 (a + z •
      v).2.1) T x
  have hf (z : ℝ) (hz : z ∈ s) : Integrable (f z) := by
    obtain ⟨h₁, h₂, h₃⟩ := hBox z hz
    exact hA.mono' ((continuous_multiplier G T w).mul
      (continuous_gibbsWeight (fun _ ↦ (a + z • v).2.2) 0
        (harmonicGraphMatrix G (a + z • v).1 (a + z • v).2.1) T)).aestronglyMeasurable
      (Eventually.of_forall (hAb _ h₁ h₂ h₃))
  have hMatrix (z : ℝ) : harmonicGraphMatrix G (a + z • v).1 (a + z • v).2.1 =
      affineStiffness (harmonicGraphMatrix G a.1 a.2.1) (harmonicGraphMatrix G v.1 v.2.1) z :=
    (harmonicGraphMatrix_affine G a.1 a.2.1 v.1 v.2.1 z).symm
  have hd (z : ℝ) (x : ι → ℝ) : HasDerivWithinAt (fun z ↦ f z x) (f' z x) s z := by
    have h := (hasDerivWithinAt_gibbsWeight_affine (harmonicGraphMatrix G a.1 a.2.1)
      (harmonicGraphMatrix G v.1 v.2.1) T a.2.2 v.2.2 x s z).const_mul
        (nativeGraphPartitionMultiplier G T w x)
    apply (h.congr (fun y _ ↦ by simp only [f, hMatrix]; rfl)
      (by simp only [f, hMatrix]; rfl)).congr_deriv
    have hu : (a + z • v).2.2 = a.2.2 + z * v.2.2 := rfl
    simp only [f', nativeGraphPartitionMultiplier, nativeGraphPotential, hMatrix, hu]
    change _ = _
    ring
  exact hasDerivWithinAt_integral_on_segment_of_derivative_bound hs ht hf hB
    (Eventually.of_forall fun x z hz ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := hBox z hz
      exact ⟨hd z x, hBb _ h₁ h₂ h₃ x⟩)

end C173.Call47
