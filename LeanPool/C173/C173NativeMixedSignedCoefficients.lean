/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeMixedLikelihood
public import LeanPool.C173.C173NativePhysicalEndpointClock
public import LeanPool.C173.C173QuarticEnvelope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed quadratic bounds for the literal native B5 action -/
@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory Set Finset
open scoped BigOperators NNReal

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι : Type*} [Fintype ι]

/-- Sum of absolute entries; convenient finite majorant of the linear force. -/
def absEntries (A : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, |A i j|

/-- Actual linear force of matrix (A) in coordinate (i). -/
def linearForce (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * x j

private theorem radius_nonneg (x : ι → ℝ) : 0 ≤ radiusSq x :=
  sum_nonneg (fun _ _ ↦ sq_nonneg _)

private theorem abs_coord_le_root_radius (x : ι → ℝ) (i : ι) :
    |x i| ≤ Real.sqrt (radiusSq x) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i))

private theorem linear_row_abs_le (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :
    |linearForce A x i| ≤ (∑ j, |A i j|) * Real.sqrt (radiusSq x) := by
  unfold linearForce
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, sum_mul]
  exact sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (abs_coord_le_root_radius x j)
    (abs_nonneg _))

/-- Pairing of two actual matrix forces, bounded by their absolute entry
masses and the literal physical squared radius. -/
theorem abs_linear_force_pair_le (A B : ι → ι → ℝ) (x : ι → ℝ) :
    |∑ i, linearForce A x i * linearForce B x i| ≤ absEntries A * absEntries B * radiusSq x := by
  let r := Real.sqrt (radiusSq x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ha (i : ι) : (∑ j, |A i j|) ≤ absEntries A :=
    single_le_sum (fun l _ ↦ sum_nonneg (fun j _ ↦ abs_nonneg (A l j))) (mem_univ i)
  have hi (i : ι) : |linearForce A x i * linearForce B x i| ≤
      (absEntries A * radiusSq x) * (∑ j, |B i j|) := by
    rw [abs_mul]
    calc
      _ ≤ (absEntries A * r) * ((∑ j, |B i j|) * r) :=
        mul_le_mul ((linear_row_abs_le A x i).trans (mul_le_mul_of_nonneg_right (ha i) hr))
          (linear_row_abs_le B x i) (abs_nonneg _) (mul_nonneg (sum_nonneg
            (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))) hr)
      _ = _ := by
        have hq : r * r = radiusSq x := by
          rw [← pow_two]
          exact Real.sq_sqrt (radius_nonneg x)
        calc
          _ = (absEntries A * (r * r)) * (∑ j, |B i j|) := by ring
          _ = _ := by rw [hq]
  calc
    _ ≤ ∑ i, |linearForce A x i * linearForce B x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (absEntries A * radiusSq x) * (∑ j, |B i j|) := sum_le_sum (fun i _ ↦ hi i)
    _ = _ := by rw [← mul_sum]; unfold absEntries; ring

/-- Lower bound for the literal perturbation potential at each of the
two negative endpoint terms of (B5). No sign restriction is imposed on
the quadratic perturbation entries. -/
theorem mixed_endpoint_potential_lower (K₀ K : ι → ι → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (x : ι → ℝ) :
    -(stiffnessShiftSize K₀ K * radiusSq x / 2) ≤
      quarticPotential (fun _ ↦ u) 0 K x - quarticPotential 0 0 K₀ x := by
  have hx (i : ι) : (x i) ^ 2 ≤ radiusSq x :=
    single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i)
  have hb (i j : ι) : |x i * x j| ≤ radiusSq x := by
    rw [abs_mul]
    nlinarith only [hx i, hx j, sq_abs (x i), sq_abs (x j), sq_nonneg (|x i|-|x j|)]
  have he (i j : ι) :
      -(|K i j - K₀ i j| * radiusSq x) ≤ (K i j - K₀ i j) * x i * x j := calc
    _ ≤ -(|K i j - K₀ i j| * |x i * x j|) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (hb i j) (abs_nonneg _))
    _ = -|(K i j - K₀ i j) * x i * x j| := by simp only [abs_mul, mul_assoc]
    _ ≤ _ := neg_abs_le _
  have hsum : -(stiffnessShiftSize K₀ K * radiusSq x) ≤
      ∑ i, ∑ j, (K i j - K₀ i j) * x i * x j := by
    simp only [stiffnessShiftSize, sum_mul, ← sum_neg_distrib]
    exact sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ he i j))
  have hc : 0 ≤ ∑ i, u * (x i) ^ 4 := sum_nonneg fun _ _ ↦ mul_nonneg hu (by positivity)
  simp only [sub_mul, sum_sub_distrib] at hsum
  simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, zero_div]
  linarith only [hsum, hc]

/-- The sign-sensitive constant trace term is bounded above by the
same literal total absolute entry change used in the native likelihood. -/
theorem mixed_trace_le (K₀ K : ι → ι → ℝ) :
    (∑ i, (K i i-K₀ i i)) ≤ stiffnessShiftSize K₀ K := by
  unfold stiffnessShiftSize
  exact sum_le_sum (fun i _ ↦ (le_abs_self _).trans <|
    single_le_sum (fun j _ ↦ abs_nonneg (K i j-K₀ i j)) (mem_univ i))

/-- Difference of square forces in the signed harmonic quadratic sector;
the negative-square contribution is bounded by its exact absolute expansion. -/
theorem abs_quadratic_force_difference_le (K₀ K : ι → ι → ℝ) (x : ι → ℝ) :
    |∑ i, ((linearForce K x i) ^ 2 - (linearForce K₀ x i) ^ 2)| ≤
      (2 * absEntries K₀ * stiffnessShiftSize K₀ K + (stiffnessShiftSize K₀ K) ^ 2) *
        radiusSq x := by
  let D (i j : ι) := K i j-K₀ i j
  have hlin (i : ι) : linearForce K x i = linearForce K₀ x i + linearForce D x i := by
    simp only [linearForce, D, sub_mul, sum_sub_distrib]
    ring
  have he : (∑ i, ((linearForce K x i) ^ 2 - (linearForce K₀ x i) ^ 2)) =
      2 * (∑ i, linearForce K₀ x i * linearForce D x i) +
        ∑ i, linearForce D x i * linearForce D x i := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ ↦ by rw [hlin i]; ring)
  have hρ : absEntries D = stiffnessShiftSize K₀ K := rfl
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (absEntries K₀ * absEntries D * radiusSq x) +
        (absEntries D * absEntries D * radiusSq x) :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_linear_force_pair_le K₀ D x) (by norm_num))
        (abs_linear_force_pair_le D D x)
    _ = _ := by rw [hρ]; ring

private theorem harmonic_graph_linear_spring [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (a k : ℝ) (x : ι → ℝ) (i : ι) :
    linearForce (harmonicGraphMatrix G a k) x i =
      a * x i + k * spring (G.adjMatrix ℝ) x i := by
  change ((harmonicGraphMatrix G a k) *ᵥ x) i = _
  rw [harmonicGraphMatrix, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    G.lapMatrix_mulVec_apply']
  have hSp : (∑ j ∈ G.neighborFinset i, (x i - x j)) = spring (G.adjMatrix ℝ) x i := by
    rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    simp only [spring, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [hSp]

/-- Pointwise bulk bound for the exact B5 force terms and the local
(3u/2) correction. The spring estimate preserves (9NTu/(8a)), and
only the signed quadratic error receives the stated entry-norm bound. -/
theorem native_mixed_bulk_le [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (K₀ : ι → ι → ℝ) {a k u T : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (hu : 0 ≤ u) (hT : 0 < T) (x : ι → ℝ) :
    let K := harmonicGraphMatrix G a k
    let ρ := stiffnessShiftSize K₀ K
    (3 * u/2) * radiusSq x -
      (∑ i, extraForce K₀ K u x i * quarticForce K₀ 0 0 x i)/(2 * T) -
      (∑ i, (extraForce K₀ K u x i) ^ 2)/(4 * T) ≤
      9 * (Fintype.card ι : ℝ) * T * u/(8 * a) +
        ((2 * absEntries K₀ * ρ + ρ ^ 2)/(4 * T)) * radiusSq x := by
  let K := harmonicGraphMatrix G a k
  let ρ := stiffnessShiftSize K₀ K
  let V := linearForce K x
  let V₀ := linearForce K₀ x
  let F := extraForce K₀ K u x
  let bulk (i : ι) := (3 * u/2) * (x i) ^ 2 - ((V i + u * (x i) ^ 3) ^ 2-(V i) ^ 2)/(4 * T)
  let quad (i : ι) := (V i) ^ 2-(V₀ i) ^ 2
  have hF (i : ι) : F i = V i - V₀ i + u * (x i) ^ 3 := by
    simp only [F, V, V₀, extraForce, Call33.deltaForce, linearForce, sub_mul, sum_sub_distrib]
  have hV (i : ι) : quarticForce K₀ 0 0 x i = V₀ i := by
    simp only [V₀, quarticForce, linearForce, Pi.zero_apply, zero_mul, add_zero]
  have hb : (∑ i, bulk i) ≤ 9 * (Fintype.card ι : ℝ) * T * u/(8 * a) := by
    have hs (i j : ι) : G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := by
      exact (G.isSymm_adjMatrix (α := ℝ)).apply j i
    have hp (i j : ι) : 0 ≤ G.adjMatrix ℝ i j := by
      rw [SimpleGraph.adjMatrix_apply]
      split <;> positivity
    simpa only [bulk, V, K, harmonic_graph_linear_spring] using
      quartic_bulk_le hs hp ha hk hu hT x
  have hq :=
    (neg_abs_le (∑ i, quad i)).trans' (neg_le_neg
      (abs_quadratic_force_difference_le K₀ K x))
  change -( (2 * absEntries K₀ * ρ + ρ ^ 2) * radiusSq x) ≤ ∑ i, quad i at hq
  have hdecomp : (3 * u/2) * radiusSq x -
      (∑ i, F i * quarticForce K₀ 0 0 x i)/(2 * T) - (∑ i, (F i) ^ 2)/(4 * T) =
      (∑ i, bulk i) - (∑ i, quad i)/(4 * T) := by
    simp only [radiusSq, mul_sum, sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [hF i, hV i]
    dsimp only [bulk, quad]
    field_simp [hT.ne']
    ring
  change (3 * u/2) * radiusSq x -
    (∑ i, F i * quarticForce K₀ 0 0 x i)/(2 * T) - (∑ i, (F i) ^ 2)/(4 * T) ≤ _
  rw [hdecomp]
  have hh := div_le_div_of_nonneg_right hq (show 0 ≤ 4 * T by positivity)
  calc
    _ ≤ 9 * (Fintype.card ι : ℝ) * T * u/(8 * a) -
      (-((2 * absEntries K₀ * ρ + ρ ^ 2) * radiusSq x))/(4 * T) := sub_le_sub hb hh
    _ = _ := by ring

end C173.Call47
