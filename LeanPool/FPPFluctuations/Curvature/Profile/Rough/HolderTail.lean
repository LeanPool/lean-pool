/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A stretched exponential increment estimate implies a Hölder tail by dyadic chaining
(pl:2592–2595).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private noncomputable def dyadicMesh (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

/-- Node of the unit interval dyadic grid, indexed in increasing order. -/
private noncomputable def roughDyadicNode (j : ℕ) (k : ℤ) : ℝ := (k : ℝ) * (1 / 2 : ℝ) ^ j

private theorem dyadicMesh_pos (j : ℕ) : 0 < dyadicMesh j := by
  unfold dyadicMesh
  positivity

private theorem dyadicMesh_step (j : ℕ) : dyadicMesh (j + 1) = dyadicMesh j / 2 := by
  simp only [dyadicMesh, pow_succ]
  ring

private theorem dyadicMesh_mul_pow (j : ℕ) : (2 : ℝ) ^ j * dyadicMesh j = 1 := by
  rw [dyadicMesh, ← mul_pow]
  norm_num

private theorem roughDyadicNode_mem (j : ℕ) (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ (2 : ℤ) ^ j) :
    roughDyadicNode j k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (by exact_mod_cast hk) (dyadicMesh_pos j).le, ?_⟩
  change (k : ℝ) * dyadicMesh j ≤ 1
  rw [← dyadicMesh_mul_pow j]
  have hh : (k : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hk'
  exact mul_le_mul_of_nonneg_right hh (dyadicMesh_pos j).le

private theorem roughDyadicNode_sub (j : ℕ) (k : ℤ) :
    roughDyadicNode j (k + 1) - roughDyadicNode j k = (1 / 2 : ℝ) ^ j := by
  simp only [roughDyadicNode, Int.cast_add, Int.cast_one]
  ring

private noncomputable def dyadicIndex (x : ℝ) (j : ℕ) : ℤ := ⌊x / dyadicMesh j⌋

private theorem dyadicIndex_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ dyadicIndex x j ∧ dyadicIndex x j ≤ (2 : ℤ) ^ j := by
  refine ⟨Int.le_floor.mpr (by simpa using div_nonneg hx.1 (dyadicMesh_pos j).le), ?_⟩
  have h := (Int.floor_le (x / dyadicMesh j)).trans
    ((div_le_iff₀ (dyadicMesh_pos j)).mpr ((dyadicMesh_mul_pow j).symm ▸ hx.2))
  exact_mod_cast h

private theorem dyadicIndex_step (x : ℝ) (j : ℕ) :
    dyadicIndex x (j + 1) = 2 * dyadicIndex x j ∨
      dyadicIndex x (j + 1) = 2 * dyadicIndex x j + 1 := by
  let z := x / dyadicMesh j
  have he : x / dyadicMesh (j + 1) = 2 * z := by
    rw [dyadicMesh_step]
    dsimp [z]
    ring
  change ⌊x / dyadicMesh (j + 1)⌋ = 2 * ⌊z⌋ ∨
    ⌊x / dyadicMesh (j + 1)⌋ = 2 * ⌊z⌋ + 1
  rw [he]
  have hl : 2 * ⌊z⌋ ≤ ⌊2 * z⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith only [Int.floor_le z]
  have hu : ⌊2 * z⌋ < 2 * ⌊z⌋ + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith only [Int.lt_floor_add_one z]
  omega

private theorem tendsto_dyadicMesh : Tendsto dyadicMesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem tendsto_dyadicApprox (x : ℝ) :
    Tendsto (fun j => roughDyadicNode j (dyadicIndex x j)) atTop (𝓝 x) := by
  have h₁ (j : ℕ) : roughDyadicNode j (dyadicIndex x j) ≤ x := by
    exact (le_div_iff₀ (dyadicMesh_pos j)).mp (Int.floor_le (x / dyadicMesh j))
  have h₂ (j : ℕ) : x - dyadicMesh j ≤ roughDyadicNode j (dyadicIndex x j) := by
    have h := (div_lt_iff₀ (dyadicMesh_pos j)).mp (Int.lt_floor_add_one (x / dyadicMesh j))
    change x - dyadicMesh j ≤ (⌊x / dyadicMesh j⌋ : ℝ) * dyadicMesh j
    linarith only [h]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_dyadicMesh)
    tendsto_const_nhds h₂ h₁

private theorem dyadicMesh_rpow (α : ℝ) (j : ℕ) :
    (dyadicMesh j) ^ α = ((1 / 2 : ℝ) ^ α) ^ j := by
  rw [dyadicMesh, ← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by
    norm_num)]

private theorem roughDyadicNode_double (j : ℕ) (k : ℤ) :
    roughDyadicNode (j + 1) (2 * k) = roughDyadicNode j k := by
  change ((2 * k : ℤ) : ℝ) * dyadicMesh (j + 1) = (k : ℝ) * dyadicMesh j
  simp only [Int.cast_mul, Int.cast_ofNat, dyadicMesh_step]
  ring

private theorem dyadic_approx_error (f : ℝ → ℝ) (hf : Continuous f)
    {q A : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hA : 0 ≤ A)
    (hgrid : ∀ (j : ℕ) (k : ℤ), 0 ≤ k → k < (2 : ℤ) ^ j →
      |f (roughDyadicNode j (k + 1)) - f (roughDyadicNode j k)| ≤ A * q ^ j)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |f (roughDyadicNode n (dyadicIndex x n)) - f x| ≤ A * q ^ n / (1 - q) := by
  rw [← Real.dist_eq]
  apply dist_le_of_le_geometric_of_tendsto q A hq' _ (hf.continuousAt.tendsto.comp
    (tendsto_dyadicApprox x)) n
  intro j
  rw [Real.dist_eq, Function.comp_apply, Function.comp_apply]
  rcases dyadicIndex_step x j with he | he
  · rw [he, roughDyadicNode_double, sub_self, abs_zero]
    positivity
  · have hk : 0 ≤ 2 * dyadicIndex x j := by
      exact mul_nonneg (by norm_num) (dyadicIndex_bounds hx j).1
    have hk' : 2 * dyadicIndex x j < (2 : ℤ) ^ (j + 1) := by
      have hh := (dyadicIndex_bounds hx (j + 1)).2
      omega
    rw [he, ← roughDyadicNode_double j (dyadicIndex x j), abs_sub_comm]
    exact (hgrid (j + 1) _ hk hk').trans (by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hq _) hq'.le) hA)

private theorem exists_dyadicMesh_bracket {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ n : ℕ, dyadicMesh (n + 1) < d ∧ d ≤ dyadicMesh n := by
  have hex : ∃ n : ℕ, dyadicMesh (n + 1) < d := by
    obtain ⟨n, hn⟩ := (tendsto_dyadicMesh.eventually (gt_mem_nhds hd)).exists
    exact ⟨n, (dyadicMesh_step n ▸ div_le_self (dyadicMesh_pos n).le (by norm_num)).trans_lt hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => simpa only [dyadicMesh, pow_zero] using hd'
  | succ n =>
    exact le_of_not_gt (Nat.find_min hex (h ▸ Nat.lt_succ_self n))

private theorem dyadicIndex_near {x y : ℝ} (hxy : x ≤ y) {j : ℕ}
    (h : y - x ≤ dyadicMesh j) :
    dyadicIndex x j ≤ dyadicIndex y j ∧ dyadicIndex y j ≤ dyadicIndex x j + 1 := by
  refine ⟨Int.floor_mono (div_le_div_of_nonneg_right hxy (dyadicMesh_pos j).le), ?_⟩
  rw [dyadicIndex, dyadicIndex, ← Int.floor_add_one]
  apply Int.floor_mono
  rw [← sub_le_iff_le_add', ← sub_div, div_le_one (dyadicMesh_pos j)]
  exact h

/-- Bounds on adjacent grid nodes control every increment, by rounding down at each level. -/
private theorem rough_dyadic_holder (α : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (f : ℝ → ℝ), Continuous f → ∀ A : ℝ, 0 ≤ A →
      (∀ (j : ℕ) (k : ℤ), 0 ≤ k → k < (2 : ℤ) ^ j →
        |f (roughDyadicNode j (k + 1)) - f (roughDyadicNode j k)| ≤ A * ((1 / 2 : ℝ) ^ α) ^ j) →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |f x - f y| ≤ K * A * |x - y| ^ α := by
  let q := (1 / 2 : ℝ) ^ α
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let K := (1 + 2 / (1 - q)) / q
  have hK : 1 ≤ K := by
    apply (le_div_iff₀ hq).mpr
    linarith only [hq', div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (sub_nonneg.mpr hq'.le)]
  refine ⟨K, hK, fun f hf A hA hgrid x hx y hy => ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases hxy.lt_or_eq with hxy' | rfl
  · have hd : 0 < y - x := sub_pos.mpr hxy'
    obtain ⟨n, hsmall, hlarge⟩ :=
      exists_dyadicMesh_bracket hd (sub_le_self y hx.1 |>.trans hy.2)
    let i := dyadicIndex x n
    let j := dyadicIndex y n
    obtain ⟨hij, hji⟩ := dyadicIndex_near hxy hlarge
    have hmid : |f (roughDyadicNode n i) - f (roughDyadicNode n j)| ≤ A * q ^ n := by
      change i ≤ j at hij
      change j ≤ i + 1 at hji
      rcases hij.eq_or_lt with he | hne
      · rw [he, sub_self, abs_zero]
        positivity
      · have he : j = i + 1 := by omega
        have hj := (dyadicIndex_bounds hy n).2
        change j ≤ (2 : ℤ) ^ n at hj
        rw [he, abs_sub_comm]
        exact hgrid n i (dyadicIndex_bounds hx n).1 (by omega)
    have hleft := dyadic_approx_error f hf hq.le hq' hA hgrid hx n
    have hright := dyadic_approx_error f hf hq.le hq' hA hgrid hy n
    have hpow : q ^ (n + 1) ≤ |x - y| ^ α := by
      rw [← dyadicMesh_rpow α, abs_sub_comm, abs_of_nonneg hd.le]
      exact Real.rpow_le_rpow (dyadicMesh_pos _).le hsmall.le hα.le
    calc
      |f x - f y| ≤ |f x - f (roughDyadicNode n i)| +
          |f (roughDyadicNode n i) - f (roughDyadicNode n j)| +
          |f (roughDyadicNode n j) - f y| :=
        (abs_sub_le (f x) (f (roughDyadicNode n j)) (f y)).trans
          (add_le_add (abs_sub_le _ _ _) le_rfl)
      _ ≤ A * q ^ n / (1 - q) + A * q ^ n + A * q ^ n / (1 - q) :=
        add_le_add (add_le_add (by rwa [abs_sub_comm]) hmid) hright
      _ = K * A * q ^ (n + 1) := by
        dsimp [K]
        rw [pow_succ]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg (zero_le_one.trans hK) hA)
  · rw [sub_self, abs_zero]
    positivity

private theorem measurable_rough_holder_event {Ω : Type} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ)
    (hX : ∀ ω, Continuous fun x => X x ω) (hm : ∀ x, Measurable (X x))
    {α : ℝ} (hα : 0 < α) (a w A : ℝ) :
    MeasurableSet {ω | ∃ x ∈ Icc a (a + w), ∃ y ∈ Icc a (a + w), x ≠ y ∧
      A * |x - y| ^ α < |X x ω - X y ω|} := by
  let I := Icc a (a + w)
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable S := hSc.to_subtype
  let E (p : S × S) : Set Ω := {ω |
    A * |((p.1 : I) : ℝ) - ((p.2 : I) : ℝ)| ^ α <
      |X (p.1 : I) ω - X (p.2 : I) ω|}
  have hne (x y : ℝ) (ω : Ω) (h : A * |x - y| ^ α < |X x ω - X y ω|) :
      x ≠ y := by
    rintro rfl
    simp only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero, lt_self_iff_false] at h
  have heq : {ω | ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ A * |x - y| ^ α < |X x ω - X y ω|} =
      ⋃ p, E p := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, y, hy, _, hxy⟩
      let U : Set (I × I) := {q | A * |(q.1 : ℝ) - q.2| ^ α < |X q.1 ω - X q.2 ω|}
      have hU : IsOpen U := by
        have h₁ : Continuous (fun q : I × I => (q.1 : ℝ)) :=
          continuous_subtypeVal.comp continuous_fst
        have h₂ : Continuous (fun q : I × I => (q.2 : ℝ)) :=
          continuous_subtypeVal.comp continuous_snd
        exact isOpen_lt (continuous_const.mul ((h₁.sub h₂).abs.rpow_const (fun _ => Or.inr hα.le)))
          (((hX ω).comp h₁).sub ((hX ω).comp h₂)).abs
      obtain ⟨q, hq, hqu⟩ := (hSd.prod hSd).exists_mem_open hU ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
      exact ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), hqu⟩
    · rintro ⟨p, hp⟩
      exact ⟨p.1.val, p.1.val.property, p.2.val, p.2.val.property, hne _ _ ω hp, hp⟩
  rw [heq]
  exact MeasurableSet.iUnion fun p => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hm (p.1 : I)).sub (hm (p.2 : I))))

private theorem rough_two_pow_le_exp (j : ℕ) :
    (2 : ℝ) ^ j ≤ Real.exp (j : ℝ) := by
  rw [← mul_one (j : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)]) _

private theorem rough_geometric_tail_bound (C a d : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hd : 1 ≤ d) (hdecay : 2 ≤ a * (d - 1)) (j : ℕ) :
    (2 : ℝ) ^ j * (C * Real.exp (-(a * d ^ j))) ≤
      (C * Real.exp (-a)) * (1 / 2 : ℝ) ^ j := by
  have hpow : 1 + j * (d - 1) ≤ d ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [mul_le_mul_of_nonneg_right ih (zero_le_one.trans hd),
        mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (sq_nonneg (d - 1))]
  have hh : -(a * d ^ j) ≤ -a - 2 * j := by
    nlinarith only [mul_le_mul_of_nonneg_left hpow ha,
      mul_le_mul_of_nonneg_right hdecay (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  calc
    _ ≤ Real.exp (j : ℝ) * (C * Real.exp (-a - 2 * j)) :=
      mul_le_mul (rough_two_pow_le_exp j)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hC)
        (by positivity) (Real.exp_nonneg _)
    _ = (C * Real.exp (-a)) * Real.exp (-(j : ℝ)) := by
      rw [mul_left_comm, ← Real.exp_add, show (j : ℝ) + (-a - 2 * j) = -a + -(j : ℝ) by ring,
        Real.exp_add, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_neg, ← mul_one (j : ℝ), Real.exp_natCast_mul, ← inv_pow, one_div]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)])) _

private theorem rough_measure_dyadic_union {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (E : (j : ℕ) → Fin (2 ^ j) → Set Ω) (C a d : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hd : 1 ≤ d) (hdecay : 2 ≤ a * (d - 1))
    (hE : ∀ j k, Q (E j k) ≤ ENNReal.ofReal (C * Real.exp (-(a * d ^ j)))) :
    Q (⋃ j, ⋃ k, E j k) ≤ ENNReal.ofReal (2 * C * Real.exp (-a)) := by
  refine (measure_iUnion_le _).trans ((tsum_le_tsum (g := fun j => ENNReal.ofReal ((C *
    Real.exp (-a)) * (1 / 2 : ℝ) ^ j)) fun j => ?_).trans ?_)
  · refine (measure_iUnion_fintype_le Q (E j)).trans ((Finset.sum_le_sum fun k _ => hE j k).trans
    ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
        Nat.cast_ofNat]
    exact ENNReal.ofReal_le_ofReal (rough_geometric_tail_bound C a d hC ha hd hdecay j)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_left
    _),
      tsum_mul_left, tsum_geometric_two]
    ring_nf
    exact le_rfl

private theorem rough_affine_dist (a w : ℝ) (hw : 0 ≤ w) (x y : ℝ) :
    |a + w * x - (a + w * y)| = w * |x - y| := by
  rw [show a + w * x - (a + w * y) = w * (x - y) by ring, abs_mul, abs_of_nonneg hw]

private theorem rough_dyadic_threshold (α w z : ℝ) (hw : 0 ≤ w) (j : ℕ) :
    (z * ((1 / 2 : ℝ) ^ (α - 1 / 2)) ^ j) * Real.sqrt (w * (1 / 2 : ℝ) ^ j) =
      (z * Real.sqrt w) * ((1 / 2 : ℝ) ^ α) ^ j := by
  rw [Real.sqrt_mul hw, Real.sqrt_eq_rpow ((1 / 2 : ℝ) ^ j),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm (j : ℝ),
    Real.rpow_mul_natCast (by norm_num), mul_assoc z, ← mul_left_comm (Real.sqrt w),
    ← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
    sub_add_cancel, mul_assoc]

/-- Abstract Hölder chaining (g:holder proof pl:2592–2594, remark pl:2595). -/
theorem holder_tail_of_increment_tail (c C θ α : ℝ) (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ)
    (hα : 0 < α) (hα' : α < 1 / 2) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (X : ℝ → Ω → ℝ), (∀ ω, Continuous fun x => X x ω) →
      (∀ x, Measurable (X x)) → ∀ a w : ℝ, 0 < w →
      (∀ x ∈ Set.Icc a (a + w), ∀ y ∈ Set.Icc a (a + w), x ≠ y → ∀ v : ℝ, 1 ≤ v →
        Q {ω | v * Real.sqrt |x - y| < |X x ω - X y ω|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) →
      ∀ v : ℝ, 1 ≤ v →
        MeasurableSet {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α < |X x ω - X y ω|} ∧
        Q {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α < |X x ω - X y ω|} ≤
          ENNReal.ofReal (C' * Real.exp (-(c' * v ^ θ))) := by
  obtain ⟨K, hK, hchain⟩ := rough_dyadic_holder α hα
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let b := (1 / 2 : ℝ) ^ (α - 1 / 2)
  have hb : 1 < b := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num)
    (sub_neg.mpr hα')
  let d := b ^ θ
  have hd : 1 < d := Real.one_lt_rpow hb hθ
  let L := max 1 ((2 / (c * (d - 1))) ^ θ⁻¹)
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let c' := c / K ^ θ
  have hc' : 0 < c' := div_pos hc (Real.rpow_pos_of_pos hK0 _)
  let C' := max (2 * C) (Real.exp (c' * (K * L) ^ θ))
  refine ⟨c', C', hc', (by positivity), ?_⟩
  intro Ω _ Q _ X hX hm a w hw hinc v hv
  let H : Set Ω := {ω | ∃ x ∈ Icc a (a + w), ∃ y ∈ Icc a (a + w), x ≠ y ∧
    v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α < |X x ω - X y ω|}
  refine ⟨measurable_rough_holder_event X hX hm hα a w _, ?_⟩
  change Q H ≤ _
  by_cases hv' : K * L ≤ v
  · let z := v / K
    have hz : L ≤ z := (le_div_iff₀ hK0).mpr (by simpa only [mul_comm] using hv')
    have hz1 : 1 ≤ z := hL.trans hz
    have hdecay : 2 ≤ (c * z ^ θ) * (d - 1) := by
      have hl := Real.rpow_le_rpow (by positivity : 0 ≤ (2 / (c * (d - 1))) ^ θ⁻¹)
        ((le_max_right _ _).trans hz) hθ.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ.ne', Real.rpow_one] at hl
      have hh := (div_le_iff₀ (mul_pos hc (sub_pos.mpr hd))).mp hl
      simpa only [mul_left_comm, mul_assoc] using hh
    let xj (j : ℕ) (k : ℤ) := a + w * roughDyadicNode j k
    let E (j : ℕ) (k : Fin (2 ^ j)) : Set Ω := {ω |
      (z * Real.sqrt w) * ((1 / 2 : ℝ) ^ α) ^ j <
        |X (xj j ((k : ℕ) + 1)) ω - X (xj j k) ω|}
    have hxj (j : ℕ) (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ (2 : ℤ) ^ j) :
        xj j k ∈ Icc a (a + w) := by
      have h := roughDyadicNode_mem j k hk hk'
      exact ⟨le_add_of_nonneg_right (mul_nonneg hw.le h.1),
        add_le_add_right (mul_le_of_le_one_right hw.le h.2) _⟩
    have hE (j : ℕ) (k : Fin (2 ^ j)) :
        Q (E j k) ≤ ENNReal.ofReal (C * Real.exp (-((c * z ^ θ) * d ^ j))) := by
      have hi : (k : ℤ) < (2 : ℤ) ^ j := by exact_mod_cast k.isLt
      have hdist : |xj j ((k : ℕ) + 1) - xj j k| = w * (1 / 2 : ℝ) ^ j := by
        simp only [xj, rough_affine_dist a w hw.le, roughDyadicNode_sub,
          abs_of_pos (show 0 < (1 / 2 : ℝ) ^ j by positivity)]
      have hne : xj j ((k : ℕ) + 1) ≠ xj j k := by
        intro he
        rw [he, sub_self, abs_zero] at hdist
        exact (show 0 < w * (1 / 2 : ℝ) ^ j by positivity).ne' hdist.symm
      have hbz : 1 ≤ z * b ^ j :=
        le_mul_of_one_le_right (zero_le_one.trans hz1) (one_le_pow₀ hb.le)
          |>.trans' hz1
      have h := hinc _ (hxj j _ (by positivity) (by omega))
        _ (hxj j _ (by positivity) hi.le) hne _ hbz
      rw [hdist, rough_dyadic_threshold α w z hw.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by positivity), mul_comm (j : ℝ), Real.rpow_mul_natCast (by
          positivity),
        ← mul_assoc] at h
      exact h
    have hsub : H ⊆ ⋃ j, ⋃ k, E j k := by
      intro ω hω
      by_contra hn
      have hgood (j : ℕ) (k : ℤ) (hk : 0 ≤ k) (hk' : k < (2 : ℤ) ^ j) :
          |X (xj j (k + 1)) ω - X (xj j k) ω| ≤ (z * Real.sqrt w) * ((1 / 2 : ℝ) ^ α) ^ j := by
        have hkNat : k.toNat < 2 ^ j := by
          exact_mod_cast (show (k.toNat : ℤ) < (2 : ℤ) ^ j by rwa [Int.toNat_of_nonneg hk])
        let i : Fin (2 ^ j) := ⟨k.toNat, hkNat⟩
        have hi : ((i : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
        have hnot : ω ∉ E j i := fun hmem => hn (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hmem⟩⟩)
        apply le_of_not_gt
        simpa only [E, mem_ofPred_eq, Nat.cast_add, Nat.cast_one, hi] using hnot
      obtain ⟨x, hx, y, hy, _, hbnd⟩ := hω
      let x' := (x - a) / w
      let y' := (y - a) / w
      have hunit (u : ℝ) (hu : u ∈ Icc a (a + w)) : (u - a) / w ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hu.1) hw.le, (div_le_one hw).mpr (sub_le_iff_le_add.mpr
          (by simpa only [add_comm] using hu.2))⟩
      have h' := hchain (fun u => X (a + w * u) ω)
        ((hX ω).comp (continuous_const.add (continuous_const.mul continuous_id)))
        (z * Real.sqrt w) (by positivity) hgood x' (hunit x hx) y' (hunit y hy)
      have hxx : a + w * x' = x := by dsimp [x']; field_simp; ring
      have hyy : a + w * y' = y := by dsimp [y']; field_simp; ring
      have hxy : |x' - y'| = |x - y| / w := by
        rw [← hxx, ← hyy, rough_affine_dist a w hw.le]
        field_simp
      rw [hxx, hyy, hxy, Real.div_rpow (abs_nonneg _) hw.le] at h'
      apply (not_lt_of_ge h') ?_
      convert hbnd using 1
      rw [Real.sqrt_eq_rpow]
      have hwp := Real.rpow_sub hw (1 / 2) α
      rw [hwp]
      dsimp [z]
      field_simp
    have he : c * z ^ θ = c' * v ^ θ := by
      rw [Real.div_rpow (zero_le_one.trans hv) hK0.le]
      dsimp [c']
      ring
    refine (measure_mono hsub).trans ((rough_measure_dyadic_union Q E C (c * z ^ θ) d
      hC.le (by positivity) hd.le hdecay hE).trans ?_)
    rw [he, mul_assoc 2]
    apply ENNReal.ofReal_le_ofReal
    simpa only [← mul_assoc] using
      mul_le_mul_of_nonneg_right (le_max_left (2 * C) (Real.exp (c' * (K * L) ^ θ)))
        (Real.exp_nonneg _)
  · refine (measure_mono (subset_univ H)).trans ?_
    rw [measure_univ]
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hv) (le_of_not_ge hv') hθ.le
    have hmajor : 1 ≤ C' * Real.exp (-(c' * v ^ θ)) := calc
      1 ≤ Real.exp (c' * (K * L) ^ θ + -(c' * v ^ θ)) :=
        Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hpow hc'.le])
      _ ≤ C' * Real.exp (-(c' * v ^ θ)) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hmajor

end FPPCurvature
