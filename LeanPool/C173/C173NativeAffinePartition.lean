/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedActionScores
public import LeanPool.C173.C173PosteriorPhysicalSegment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Actual signed affine Gibbs partition derivatives on a physical segment -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Matrix Set Finset
open scoped BigOperators Topology

namespace C173.Call47
open RootDensity

variable {ι : Type*} [Fintype ι]

private theorem dirPotential_affine (K D : ι → ι → ℝ) (u du s : ℝ) (x : ι → ℝ) :
    quarticPotential (fun _ ↦ u + s * du) 0 (affineStiffness K D s) x =
      quarticPotential (fun _ ↦ u) 0 K x + s * quarticPotential (fun _ ↦ du) 0 D x := by
  have hk : (∑ i, ∑ j, affineStiffness K D s i j * x i * x j) =
      (∑ i, ∑ j, K i j * x i * x j) + s * (∑ i, ∑ j, D i j * x i * x j) := by
    simp only [affineStiffness, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hu : (∑ i, (u + s * du) * x i ^ 4) = (∑ i, u * x i ^ 4) + s * (∑ i, du * x i ^ 4) := by
    simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, hk, hu]
  ring

/-- The derivative of the actual unnormalized Boltzmann density in an
affine signed physical direction. This algebra uses no probabilistic
interpretation or integrability outside the parameter interval. -/
theorem hasDerivWithinAt_gibbsWeight_affine (K D : ι → ι → ℝ) (T u du : ℝ)
    (x : ι → ℝ) (s : Set ℝ) (a : ℝ) :
    HasDerivWithinAt (fun t ↦ gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x)
      ((-quarticPotential (fun _ ↦ du) 0 D x/T) *
        gibbsWeight (fun _ ↦ u + a * du) 0 (affineStiffness K D a) T x) s a := by
  let V := quarticPotential (fun _ ↦ u) 0 K x
  let W := quarticPotential (fun _ ↦ du) 0 D x
  have h := ((((hasDerivWithinAt_id a s).mul_const W).const_add V).neg.div_const T).exp
  have hfun : (fun t ↦ gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x) =
      (fun t ↦ Real.exp (-(V + t * W)/T)) := by
    funext t
    rw [gibbsWeight, dirPotential_affine]
  rw [hfun]
  change HasDerivWithinAt (fun t ↦ Real.exp (-(V + t * W)/T))
    ((-W/T) * gibbsWeight (fun _ ↦ u + a * du) 0 (affineStiffness K D a) T x) s a
  rw [gibbsWeight, dirPotential_affine]
  simpa only [Pi.neg_apply, id_eq, one_mul, V, W, mul_comm] using h

/-- The Gaussian in the squared coordinate radius is integrable for every positive rate. -/
theorem integrable_exp_neg_radius_volume {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (-c * radiusSq x)) := by
  rw [volume_pi]
  simpa only [radiusSq, Finset.mul_sum, Real.exp_sum] using
    Integrable.fintype_prod (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_exp_neg_mul_sq hc)

/-- Signed one-state direction potential bounded by the actual squared radius
and its square. -/
theorem abs_dirPotential_le (D : ι → ι → ℝ) (du : ℝ) (x : ι → ℝ) :
    |quarticPotential (fun _ ↦ du) 0 D x| ≤
      absEntries D / 2 * radiusSq x + (|du| / 4) * (radiusSq x) ^ 2 := by
  have hx (i : ι) : (x i) ^ 2 ≤ radiusSq x :=
    single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i)
  have hr : 0 ≤ radiusSq x := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hprod (i j : ι) : |x i * x j| ≤ radiusSq x := by
    rw [abs_mul]
    nlinarith only [hx i, hx j, sq_abs (x i), sq_abs (x j), sq_nonneg (|x i|-|x j|)]
  have hq : |∑ i, ∑ j, D i j * x i * x j| ≤ absEntries D * radiusSq x := by
    calc
      _ ≤ ∑ i, |∑ j, D i j * x i * x j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |D i j * x i * x j| := sum_le_sum (fun _ _ ↦ abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |D i j| * radiusSq x := sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ by
        rw [mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left (hprod i j) (abs_nonneg _)))
      _ = _ := by simp only [absEntries, sum_mul]
  have hh : (∑ i, (x i) ^ 4) ≤ (radiusSq x) ^ 2 := by
    calc
      _ ≤ ∑ i, (x i) ^ 2 * radiusSq x := sum_le_sum (fun i _ ↦ by
        rw [show (x i) ^ 4 = (x i) ^ 2 * (x i) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (hx i) (sq_nonneg _))
      _ = _ := by rw [← sum_mul]; exact (pow_two _).symm
  have hc : |∑ i, du * (x i) ^ 4| ≤ |du| * (radiusSq x) ^ 2 := by
    have hh₀ : 0 ≤ ∑ i, (x i) ^ 4 := sum_nonneg (fun _ _ ↦ by positivity)
    rw [← mul_sum, abs_mul, abs_of_nonneg hh₀]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hq' := div_le_div_of_nonneg_right hq (by norm_num : (0 : ℝ) ≤ 2)
  have hc' := div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 4)
  linarith only [hq', hc']

/-- Uniform domination of all actual signed Gibbs partition derivatives
on the same physical convex segment. -/
theorem native_affine_partition_uniform_derivative_bound (K D : ι → ι → ℝ)
    {T u du m : ℝ} (hT : 0 < T) (hm : 0 < m) {s : Set ℝ} (hs : Convex ℝ s)
    (hCo : ∀ t ∈ s, ∀ x, m * radiusSq x ≤
      quarticPotential (fun _ ↦ u + t * du) 0 (affineStiffness K D t) x) :
    let Z (t : ℝ) := gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T
    let Z' (t : ℝ) := ∫ x, (-quarticPotential (fun _ ↦ du) 0 D x/T) *
      gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x
    ∃ C ≥ 0, ∀ a ∈ s, 0 < Z a ∧ HasDerivWithinAt Z (Z' a) s a ∧ |Z' a| ≤ C := by
  let F (t : ℝ) (x : ι → ℝ) := gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x
  let W := quarticPotential (fun _ ↦ du) 0 D
  let c := (m/T)/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hEnt : 0 ≤ absEntries D := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have hG := integrable_exp_neg_radius_volume (ι := ι) (show 0 < m/T by positivity)
  have hExp (t : ℝ) (ht : t ∈ s) (x : ι → ℝ) : F t x ≤ Real.exp (-(m/T) * radiusSq x) := by
    unfold F gibbsWeight
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(m * radiusSq x)/T :=
        div_le_div_of_nonneg_right (neg_le_neg (hCo t ht x)) hT.le
      _ = _ := by ring
  have hF (t : ℝ) (ht : t ∈ s) : Integrable (F t) :=
    hG.mono' (continuous_gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t)
      T).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (show 0 ≤ F t x from Real.exp_nonneg _)]
        exact hExp t ht x)
  let B := (absEntries D/2 + |du|/4)/T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let A (x : ι → ℝ) := (B * (1 + 2/c ^ 2)) * Real.exp (-c * radiusSq x)
  have hA : Integrable A := (integrable_exp_neg_radius_volume hc).const_mul _
  have hBd (x : ι → ℝ) : |(-W x)/T| ≤ B * (1 + (radiusSq x) ^ 2) := by
    let r := radiusSq x
    have hr : 0 ≤ r := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have h1 : r ≤ 1 + r ^ 2 := by nlinarith only [sq_nonneg (r-1/2)]
    have h2 : r ^ 2 ≤ 1 + r ^ 2 := by linarith
    rw [abs_div, abs_neg, abs_of_pos hT]
    calc
      _ ≤ (absEntries D/2 * r + (|du|/4) * r ^ 2)/T :=
        div_le_div_of_nonneg_right (abs_dirPotential_le D du x) hT.le
      _ ≤ ((absEntries D/2) * (1 + r ^ 2) + (|du|/4) * (1 + r ^ 2))/T :=
        div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))) hT.le
      _ = _ := by dsimp only [B, r]; ring
  have hAbsorb (r : ℝ) (hr : 0 ≤ r) :
      1 + r ^ 2 ≤ (1 + 2/c ^ 2) * Real.exp (c * r) := by
    have hp := Real.pow_div_factorial_le_exp (c * r) (mul_nonneg hc.le hr) 2
    norm_num [Nat.factorial] at hp
    have hpow : (c * r) ^ 2 ≤ 2 * Real.exp (c * r) := by linarith only [hp]
    have hpow' : r ^ 2 ≤ (2/c ^ 2) * Real.exp (c * r) := by
      calc
        _ = (c * r) ^ 2/c ^ 2 := by field_simp [hc.ne']
        _ ≤ (2 * Real.exp (c * r))/c ^ 2 := div_le_div_of_nonneg_right hpow (sq_nonneg _)
        _ = _ := by ring
    have hexp : 1 ≤ Real.exp (c * r) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hc.le hr)
    calc
      _ ≤ Real.exp (c * r) + (2/c ^ 2) * Real.exp (c * r) := add_le_add hexp hpow'
      _ = _ := by ring
  have hDer : ∀ᵐ x : ι → ℝ, ∀ t ∈ s,
      HasDerivWithinAt (fun z ↦ F z x) ((-W x/T) * F t x) s t ∧
      ‖(-W x/T) * F t x‖ ≤ A x := by
    filter_upwards with x t ht
    refine ⟨hasDerivWithinAt_gibbsWeight_affine K D T u du x s t, ?_⟩
    let r := radiusSq x
    have hr : 0 ≤ r := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hFN : 0 ≤ F t x := Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hFN]
    calc
      _ ≤ (B * (1 + r ^ 2)) * Real.exp (-(m/T) * r) :=
        mul_le_mul (hBd x) (hExp t ht x) hFN (by positivity)
      _ ≤ (B * ((1 + 2/c ^ 2) * Real.exp (c * r))) * Real.exp (-(m/T) * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAbsorb r hr) hB)
          (Real.exp_nonneg _)
      _ = A x := by
        have he : c * r + -(m/T) * r = -c * r := by dsimp [c]; ring
        unfold A
        rw [← he, Real.exp_add]
        ring
  have hA₀ (x : ι → ℝ) : 0 ≤ A x := by dsimp [A]; positivity
  refine ⟨∫ x, A x, integral_nonneg hA₀, fun a ha ↦ ⟨integral_exp_pos (hF a ha),
    hasDerivWithinAt_integral_on_segment_of_derivative_bound hs ha hF hA hDer, ?_⟩⟩
  have hm : AEStronglyMeasurable (fun x : ι → ℝ ↦ (-W x/T) * F a x) volume := by
    have hW : Continuous W := by unfold W quarticPotential; fun_prop
    exact ((hW.neg.div_const T).mul
      (continuous_gibbsWeight (fun _ ↦ u + a * du) 0 (affineStiffness K D a)
        T)).aestronglyMeasurable
  have hBd := hDer.mono (fun x hx ↦ (hx a ha).2)
  have hDom := hA.mono' hm hBd
  change |∫ x, (-W x/T) * F a x| ≤ ∫ x, A x
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae hDom.abs hA (by
      filter_upwards [hBd] with x hx
      simpa only [Real.norm_eq_abs] using hx))

/-- Positive physical partition and its actual signed derivative on a
convex parameter interval with a common positive harmonic lower margin.
The margin is used to prove all integral domination, not assumed as
differentiability of the partition. -/
theorem native_affine_partition_pos_and_derivative (K D : ι → ι → ℝ)
    {T u du m : ℝ} (hT : 0 < T) (hm : 0 < m) {s : Set ℝ} (hs : Convex ℝ s)
    {a : ℝ} (ha : a ∈ s)
    (hCo : ∀ t ∈ s, ∀ x, m * radiusSq x ≤
      quarticPotential (fun _ ↦ u + t * du) 0 (affineStiffness K D t) x) :
    0 < gibbsNormalizer (fun _ ↦ u + a * du) 0 (affineStiffness K D a) T ∧
    HasDerivWithinAt (fun t ↦ gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T)
      (∫ x, (-quarticPotential (fun _ ↦ du) 0 D x/T) *
        gibbsWeight (fun _ ↦ u + a * du) 0 (affineStiffness K D a) T x) s a := by
  obtain ⟨C, _, h⟩ := native_affine_partition_uniform_derivative_bound K D hT hm hs hCo
  exact ⟨(h a ha).1, (h a ha).2.1⟩

/-- On a nonempty compact physical convex segment, the native partition
is bounded away from zero and its actual derivative is uniformly
bounded. These are consequences of the physical margin. -/
theorem native_affine_partition_compact_bounds (K D : ι → ι → ℝ)
    {T u du m : ℝ} (hT : 0 < T) (hm : 0 < m) {s : Set ℝ} (hs : Convex ℝ s)
    (hsc : IsCompact s) (hsn : s.Nonempty)
    (hCo : ∀ t ∈ s, ∀ x, m * radiusSq x ≤
      quarticPotential (fun _ ↦ u + t * du) 0 (affineStiffness K D t) x) :
    let Z (t : ℝ) := gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T
    let Z' (t : ℝ) := ∫ x, (-quarticPotential (fun _ ↦ du) 0 D x/T) *
      gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T x
    ∃ z > 0, ∃ C ≥ 0, ∀ t ∈ s, z ≤ Z t ∧ |Z' t| ≤ C := by
  let Z (t : ℝ) := gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K D t) T
  obtain ⟨C, hC, h⟩ := native_affine_partition_uniform_derivative_bound K D hT hm hs hCo
  have hZ : ContinuousOn Z s := fun t ht ↦ (h t ht).2.1.continuousWithinAt
  obtain ⟨t, ht, hmin⟩ := hsc.exists_isMinOn hsn hZ
  exact ⟨Z t, (h t ht).1, C, hC, fun r hr ↦ ⟨hmin hr, (h r hr).2.2⟩⟩


/-- The matrix along the literal graph chart is the affine matrix
along its signed trap and spring directions. -/
theorem harmonicGraphMatrix_affine [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (a k da dk t : ℝ) :
    affineStiffness (harmonicGraphMatrix G a k) (harmonicGraphMatrix G da dk) t =
      harmonicGraphMatrix G (a + t * da) (k + t * dk) := by
  ext i j
  simp only [affineStiffness, harmonicGraphMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Positive partition and literal first derivative of the *actual graph
Gibbs model* on any convex physical affine segment. The asserted lower
trap margin and nonnegative spring/quartic strengths are physical
parameter bounds; no derivative or domination is assumed. -/
theorem native_graph_affine_partition_pos_and_derivative [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {T a k u da dk du amin : ℝ}
    (hT : 0 < T) (hm : 0 < amin) {s : Set ℝ} (hs : Convex ℝ s) {b : ℝ} (hb : b ∈ s)
    (hPhysical : ∀ t ∈ s, amin ≤ a + t * da ∧ 0 ≤ k + t * dk ∧ 0 ≤ u + t * du) :
    let Z (t : ℝ) := gibbsNormalizer (fun _ ↦ u + t * du) 0 (harmonicGraphMatrix G (a + t *
      da) (k + t * dk)) T
    0 < Z b ∧ HasDerivWithinAt Z (∫ x, (-quarticPotential (fun _ ↦ du) 0
        (harmonicGraphMatrix G da dk) x/T) *
      gibbsWeight (fun _ ↦ u + b * du) 0 (harmonicGraphMatrix G (a + b * da) (k + b * dk)) T
        x) s b := by
  have hC : ∀ t ∈ s, ∀ x, (amin/2) * radiusSq x ≤
      quarticPotential (fun _ ↦ u + t * du) 0
        (affineStiffness (harmonicGraphMatrix G a k) (harmonicGraphMatrix G da dk) t) x := by
    intro t ht x
    obtain ⟨ha, hk, hu⟩ := hPhysical t ht
    have hr : 0 ≤ radiusSq x := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hq : (amin/2) * radiusSq x ≤
        quarticPotential 0 0 (harmonicGraphMatrix G (a + t * da) (k + t * dk)) x :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) hr).trans
        (harmonicGraphMatrix_coercive G _ hk x)
    rw [harmonicGraphMatrix_affine]
    have hh : 0 ≤ ∑ i, (u + t * du) * (x i) ^ 4 := sum_nonneg (fun _ _ ↦ by positivity)
    simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, zero_div,
      add_zero] at hq ⊢
    linarith only [hq, hh]
  simpa only [harmonicGraphMatrix_affine] using
    native_affine_partition_pos_and_derivative
      (harmonicGraphMatrix G a k) (harmonicGraphMatrix G da dk) hT (by positivity : 0 < amin/2)
        hs hb hC

end C173.Call47
