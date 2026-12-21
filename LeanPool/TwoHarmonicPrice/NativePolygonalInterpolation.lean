/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Interpolation of a finite node history on the normalized clock -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace C201.AppendixB.Path

/-- Gives the piecewise linear hat with value one at its integer center. -/
def nativePolygonalHat (x : ℝ) (k : ℕ) : ℝ :=
  max 0 (1 - |x - (k : ℝ)|)

private theorem hat_continuous (k : ℕ) : Continuous (fun x : ℝ ↦ nativePolygonalHat x k) := by
  unfold nativePolygonalHat
  fun_prop

/-- The piecewise affine interpolant of the given tuple, including both endpoints.
With zero transitions this is the constant path at the only node. -/
def nativePolygonalInterpolation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (p : Fin (n + 1) → E) : C(NativePolygonalClock, E)
    where
  toFun t := ∑ k : Fin (n + 1), nativePolygonalHat ((n : ℝ) * (t : ℝ)) k • p k
  continuous_toFun := by
    apply continuous_finsetSum _
    intro k _
    exact
      (hat_continuous k).comp (continuous_const.mul continuous_subtypeVal) |>.smul
        continuous_const

theorem nativePolygonalInterpolation_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) : Continuous (nativePolygonalInterpolation (E := E) n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change
    Continuous
      (fun q : (Fin (n + 1) → E) × NativePolygonalClock ↦
        ∑ k : Fin (n + 1), nativePolygonalHat ((n : ℝ) * (q.2 : ℝ)) k • q.1 k)
  apply continuous_finsetSum _
  intro k _
  exact
    ((hat_continuous k).comp
          (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))).smul
      ((continuous_apply k).comp continuous_fst)

theorem nativePolygonalInterpolation_measurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) :
    Measurable (nativePolygonalInterpolation (E := E) n) :=
  (nativePolygonalInterpolation_continuous n).measurable

/-- The normalized date of a stored node. The case n=0 uses date zero. -/
def nativePolygonalNodeDate (n : ℕ) (i : Fin (n + 1)) : NativePolygonalClock :=
  ⟨(i.val : ℝ) / (n : ℝ), div_nonneg (by positivity) (by positivity),
    by
    by_cases h : n = 0
    · simp [h]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
      exact_mod_cast Nat.le_of_lt_succ i.isLt⟩

private theorem nodeDate_scale (n : ℕ) (i : Fin (n + 1)) :
    (n : ℝ) * (nativePolygonalNodeDate n i : ℝ) = (i.val : ℝ) := by
  by_cases h : n = 0
  · subst n
    have : i = 0 := Fin.eq_zero i
    subst i
    simp
  · change (n : ℝ) * ((i.val : ℝ) / (n : ℝ)) = (i.val : ℝ)
    field_simp

/-- The polygonal map reads back the actual node at every original grid point. -/
theorem nativePolygonalInterpolation_at_node {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (p : Fin (n + 1) → E) (i : Fin (n + 1)) :
    nativePolygonalInterpolation n p (nativePolygonalNodeDate n i) = p i := by
  classical
  change
    (∑ k : Fin (n + 1),
        nativePolygonalHat ((n : ℝ) * (nativePolygonalNodeDate n i : ℝ)) k • p k) =
      _
  rw [nodeDate_scale, Finset.sum_eq_single i]
  · simp [nativePolygonalHat]
  · intro j _ hji
    have hval : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    have hgap : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne hval with hj | hj
      · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
        rw [abs_of_nonpos (by linarith)]
        linarith
    simp [nativePolygonalHat, max_eq_left (sub_nonpos.mpr hgap)]
  · simp

private theorem exists_cell {n : ℕ} (hn : 0 < n) (t : NativePolygonalClock) :
    ∃ i : Fin n, (i.val : ℝ) ≤ (n : ℝ) * (t : ℝ) ∧ (n : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1 := by
  let x := (n : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) t.property.1
  have hxn : x ≤ (n : ℝ) := by
    dsimp [x]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left t.property.2 (show (0 : ℝ) ≤ n by positivity)
  by_cases ht : x = (n : ℝ)
  · have hi : n - 1 < n := by omega
    have hs : (n - 1 : ℕ) + 1 = n := by omega
    have hs' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hs
    exact
      ⟨⟨n - 1, hi⟩, by change _ ≤ x; rw [ht]; linarith, by change x ≤ _; rw [ht]; linarith⟩
  · have hlt : x < (n : ℝ) := lt_of_le_of_ne hxn ht
    exact ⟨⟨⌊x⌋₊, (Nat.floor_lt hx0).2 hlt⟩, Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩

/-- Affine readback between two adjacent nodes in the normalized window. -/
theorem nativePolygonalInterpolation_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (p : Fin (n + 1) → E) (i : Fin n) (t : NativePolygonalClock)
    (hl : (i.val : ℝ) ≤ (n : ℝ) * (t : ℝ)) (hu : (n : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1) :
    let r : ℝ := (n : ℝ) * (t : ℝ) - (i.val : ℝ)
    nativePolygonalInterpolation n p t = (1 - r) • p i.castSucc + r • p i.succ := by
  classical
  dsimp only
  let x : ℝ := (n : ℝ) * (t : ℝ)
  have hval : (i.succ.val : ℝ) = (i.val : ℝ) + 1 := by simp
  have hj : i.castSucc ≠ i.succ := fun h ↦
    by
    have hv := congrArg Fin.val h
    simp at hv
  change (∑ k : Fin (n + 1), nativePolygonalHat x k • p k) = _
  rw [←
    Finset.sum_subset (s₁ := { i.castSucc, i.succ }) (Finset.subset_univ _)
      (by
        intro k _ hk
        have hne₁ : k.val ≠ i.val := fun h ↦
          hk (by simp [Fin.ext (show k.val = i.castSucc.val from h)])
        have hne₂ : k.val ≠ i.val + 1 := fun h ↦
          hk (by simp [Fin.ext (show k.val = i.succ.val from h)])
        have hgap : 1 ≤ |x - (k.val : ℝ)| := by
          by_cases hki : k.val < i.val
          · have h : (k.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hki
            rw [abs_of_nonneg (by change (0 : ℝ) ≤ _; linarith [show (i.val : ℝ) ≤ x from hl])]
            linarith [show (i.val : ℝ) ≤ x from hl]
          · have hki' : i.val + 2 ≤ k.val := by omega
            have h : (i.val : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast hki'
            rw [abs_of_nonpos (by linarith [show x ≤ (i.val : ℝ) + 1 from hu])]
            linarith [show x ≤ (i.val : ℝ) + 1 from hu]
        simp [nativePolygonalHat, max_eq_left (sub_nonpos.mpr hgap)]),
    Finset.sum_pair hj]
  have hl' : (i.val : ℝ) ≤ x := hl
  have hu' : x ≤ (i.val : ℝ) + 1 := hu
  have hleft : nativePolygonalHat x i.castSucc = 1 - (x - (i.val : ℝ)) := by
    change max 0 (1 - |x - (i.val : ℝ)|) = _
    rw [abs_of_nonneg (sub_nonneg.mpr hl'), max_eq_right (by linarith)]
  have hright : nativePolygonalHat x i.succ = x - (i.val : ℝ) := by
    unfold nativePolygonalHat
    rw [hval, abs_of_nonpos (sub_nonpos.mpr hu'), max_eq_right (by linarith)]
    ring
  rw [hleft, hright]

private theorem affine_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : dist x z ≤ B) (hy : dist y z ≤ B) :
    dist ((1-r) • x + r • y) z ≤ B := by
  rw [dist_eq_norm] at hx hy ⊢
  have he : (1-r) • z + r • z = z := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hd : (1-r) • x + r • y - z = (1-r) • (x-z) + r • (y-z) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, he]
  rw [hd]
  calc
    _ ≤ ‖(1-r) • (x-z)‖ + ‖r • (y-z)‖ := norm_add_le _ _
    _ = (1-r) * ‖x-z‖ + r * ‖y-z‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1), abs_of_nonneg hr0]
    _ ≤ (1-r) * B + r * B := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr1)) (mul_le_mul_of_nonneg_left hy hr0)
    _ = B := by ring

private theorem cell_node_distance {n : ℕ} (i : Fin n) (t : NativePolygonalClock)
    (hl : (i.val : ℝ) ≤ (n : ℝ) * (t : ℝ)) (hu : (n : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1) :
    dist (nativePolygonalNodeDate n i.castSucc) t ≤ 1 / (n : ℝ) ∧
      dist (nativePolygonalNodeDate n i.succ) t ≤ 1 / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have left := nodeDate_scale n i.castSucc
  have right := nodeDate_scale n i.succ
  change (n : ℝ) * (nativePolygonalNodeDate n i.castSucc : ℝ) = (i.val : ℝ) at left
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at right
  constructor
  · rw [Subtype.dist_eq, Real.dist_eq, le_div_iff₀ hn, ← abs_of_pos hn, ← abs_mul, abs_le,
      sub_mul]
    constructor <;> nlinarith
  · rw [Subtype.dist_eq, Real.dist_eq, le_div_iff₀ hn, ← abs_of_pos hn, ← abs_mul, abs_le,
      sub_mul]
    constructor <;> nlinarith

/-- Uniform convergence of the paths sampled at all nodes, together with vanishing
mesh, gives convergence of their deterministic polygonal interpolants in the sup metric. -/
theorem nativePolygonalInterpolation_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ → ℕ} (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j ↦ 1 / (N j : ℝ)) atTop (𝓝 0)) (A : ℕ → NativePolygonalClock → E)
    (g : C(NativePolygonalClock, E)) (hA : TendstoUniformly A g atTop) :
    Tendsto
      (fun j ↦
        nativePolygonalInterpolation (N j) (fun i ↦ A j (nativePolygonalNodeDate (N j) i)))
      atTop (𝓝 g) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous g.continuous)
      (ε / 4) (by positivity)
  have hsmall := hmesh.eventually (gt_mem_nhds hδ)
  have hu := Metric.tendstoUniformly_iff.1 hA (ε / 4) (by positivity)
  filter_upwards [hsmall, hu] with j hj hju
  apply
    lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ ε / 2 by positivity)).2 ?_) (by linarith)
  intro t
  obtain ⟨i, hi, hi'⟩ := exists_cell (hN j) t
  obtain ⟨ha, hb⟩ := cell_node_distance i t hi hi'
  have ht' (k : Fin (N j + 1))
    (hk : dist (nativePolygonalNodeDate (N j) k) t ≤ 1 / (N j : ℝ)) :
    dist (A j (nativePolygonalNodeDate (N j) k)) (g t) ≤ ε / 2 := by
    have h₁ := hju (nativePolygonalNodeDate (N j) k)
    have h₂ := hmod (hk.trans_lt hj)
    have h₁' :
      dist (A j (nativePolygonalNodeDate (N j) k)) (g (nativePolygonalNodeDate (N j) k)) <
        ε / 4 :=
      (dist_comm _ _).trans_lt h₁
    exact (dist_triangle _ (g (nativePolygonalNodeDate (N j) k)) _).trans (by linarith)
  rw [nativePolygonalInterpolation_cell _ i _ hi hi']
  exact affine_dist_le (sub_nonneg.mpr hi) (by linarith) (ht' i.castSucc ha) (ht' i.succ hb)

end C201.AppendixB.Path
