/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.CoreRotation

/-! # Spatial control by weighted lattice paths -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein
open scoped BigOperators
noncomputable section

/-- Translate a lattice site by an integer distance along one coordinate axis. -/
def along (x : CubicSite) (j : Fin 3) (k : ℤ) : CubicSite :=
  fun l => x l + if l = j then k else 0

private theorem along_zero (x : CubicSite) (j : Fin 3) : along x j 0 = x := by
  funext l
  by_cases eq : l = j <;> simp [along, eq]

private theorem along_add (x : CubicSite) (j : Fin 3) (a b : ℤ) :
    along (along x j a) j b = along x j (a + b) := by
  funext l
  by_cases eq : l = j <;> simp [along, eq, add_assoc]

/-- Any finite collection of positive face bonds in one direction is
bounded by the available spring budget. -/
def FaceBudget (v : Rydberg.Native.Profile) (budget : ℝ) : Prop :=
  ∀ (j : Fin 3) (sites : Finset CubicSite),
    ∑ x ∈ sites, ‖v (along x j 1) - v x‖ ^ 2 ≤ budget

theorem face_budget_from_native_spring (v : Rydberg.Native.Profile) (budget : ℝ)
    (spring : ∀ sites : Finset CubicSite, ∑ x ∈ sites, ∑ d : C19Neighbor,
      c19Weight d * ‖v (infiniteGeometry.neighbor x d) - v x‖ ^ 2 ≤ budget) :
    FaceBudget v budget := by
  intro j sites
  let d : C19Neighbor := ⟨2 * j.val, by have := j.isLt; omega⟩
  have step (x : CubicSite) : infiniteGeometry.neighbor x d = along x j 1 := by
    funext l
    fin_cases j <;> fin_cases l <;> rfl
  have weight : c19Weight d = 2 := by
    change (if 2 * j.val < 6 then (2 : ℝ) else 1) = 2
    rw [ite_eq_left (by have := j.isLt; omega)]
  have leSpring (x : CubicSite) : ‖v (along x j 1) - v x‖ ^ 2 ≤
      ∑ k : C19Neighbor, c19Weight k * ‖v (infiniteGeometry.neighbor x k) - v x‖ ^ 2 := by
    calc
      _ ≤ c19Weight d * ‖v (infiniteGeometry.neighbor x d) - v x‖ ^ 2 := by
        rw [step, weight]
        nlinarith only [sq_nonneg ‖v (along x j 1) - v x‖]
      _ ≤ _ := Finset.single_le_sum
        (f := fun k : C19Neighbor => c19Weight k * ‖v (infiniteGeometry.neighbor x k) - v x‖ ^ 2)
        (fun k _ => mul_nonneg (by exact (LeanDirac.c19_weight_positive _).le) (sq_nonneg _))
        (Finset.mem_univ d)
  exact (Finset.sum_le_sum fun x _ => leSpring x).trans (spring sites)

private theorem path_nonnegative (v : Rydberg.Native.Profile) (budget : ℝ)
    (bound : FaceBudget v budget) (x : CubicSite) (j : Fin 3) (n : ℕ) :
    ‖v (along x j n) - v x‖ ^ 2 ≤ (n : ℝ) * budget := by
  let site : ℕ ↪ CubicSite :=
    ⟨fun k => along x j k, fun a b e => by
      have h := congrFun e j
      change x j + (if j = j then (a : ℤ) else 0) = x j + (if j = j then (b : ℤ) else 0) at h
      simpa using h⟩
  let diff (k : ℕ) : ℂ := v (along x j (k + 1)) - v (along x j k)
  have telescope : ∑ k ∈ Finset.range n, diff k = v (along x j n) - v x := by
    induction n with
    | zero => simp [along_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [diff, Nat.cast_add_one]
      abel
  have pathBudget := bound j ((Finset.range n).map site)
  rw [Finset.sum_map] at pathBudget
  change (∑ k ∈ Finset.range n,
    ‖v (along (along x j (k : ℤ)) j 1) - v (along x j (k : ℤ))‖ ^ 2) ≤ budget at pathBudget
  have alongBudget : ∑ k ∈ Finset.range n, ‖diff k‖ ^ 2 ≤ budget := by
    simpa only [along_add, diff, Nat.cast_add_one] using pathBudget
  have cauchy :
      (∑ k ∈ Finset.range n, ‖diff k‖) ^ 2 ≤ (n : ℝ) * (∑ k ∈ Finset.range n, ‖diff k‖ ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
      (fun k => ‖diff k‖)
  rw [← telescope]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (cauchy.trans (mul_le_mul_of_nonneg_left alongBudget (by positivity)))

private theorem path_integer (v : Rydberg.Native.Profile) (budget : ℝ)
    (bound : FaceBudget v budget) (x : CubicSite) (j : Fin 3) (k : ℤ) :
    ‖v (along x j k) - v x‖ ^ 2 ≤ |(k : ℝ)| * budget := by
  cases k with
  | ofNat n => simpa using path_nonnegative v budget bound x j n
  | negSucc n =>
    have h := path_nonnegative v budget bound (along x j (.negSucc n)) j (n + 1)
    rw [along_add, show (Int.negSucc n) + (↑(n + 1) : ℤ) = 0 by omega, along_zero,
      norm_sub_rev] at h
    have hcast : (↑(Int.negSucc n) : ℝ) = -(↑(n + 1) : ℝ) := by
      simp [Int.cast_negSucc]
    rw [hcast, abs_neg, abs_of_nonneg (by positivity)]
    exact h

/-- The face-spring budget controls each site relative to the core.
No global mass gap is needed for this weighted estimate. -/
theorem regulator_path_control (v : Rydberg.Native.Profile) (budget : ℝ)
    (hbudget : 0 ≤ budget) (bound : FaceBudget v budget) (i : CubicSite) :
    Complex.normSq (v i) ≤ 2 * Complex.normSq (v 0) + 18 * latticeRadius i * budget := by
  let x := along 0 0 (i 0)
  let y := along x 1 (i 1)
  have last : along y 2 (i 2) = i := by
    funext j
    fin_cases j <;> simp [x, y, along]
  let cap := Real.sqrt (latticeRadius i * budget)
  have radius := mul_nonneg (lattice_radius_nonnegative i) hbudget
  have turn (z : CubicSite) (j : Fin 3) :
      ‖v (along z j (i j)) - v z‖ ≤ cap :=
    Real.le_sqrt_of_sq_le ((path_integer v budget bound z j (i j)).trans
      (mul_le_mul_of_nonneg_right (lattice_coordinate_le_radius i j) hbudget))
  have hx : ‖v x - v 0‖ ≤ cap := turn 0 0
  have hy : ‖v y - v x‖ ≤ cap := turn x 1
  have hi : ‖v i - v y‖ ≤ cap := by simpa only [last] using turn y 2
  have triangle (a b : ℂ) : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (a - b) b)
  have norm : ‖v i‖ ≤ ‖v 0‖ + 3 * cap := by
    linarith only [triangle (v i) (v y), triangle (v y) (v x), triangle (v x) (v 0), hx, hy, hi]
  have square := pow_le_pow_left₀ (norm_nonneg _) norm 2
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have capSq : cap ^ 2 = latticeRadius i * budget := Real.sq_sqrt radius
  nlinarith only [square, capSq, sq_nonneg (‖v 0‖ - 3 * cap)]

/-- Product of the reference drift and a transverse regulator perturbation. -/
def driftTimesRegulator (s : ℝ) (n : ℕ) (v : Rydberg.Native.Profile) (i : CubicSite) : ℂ :=
  (rotateOut (coreCarrier s) (n + 1) (resident s (n + 1)) i -
    rotateOut (coreCarrier s) n (resident s n) i) * v i

theorem area_drift_from_regulator (s : ℝ) (n : ℕ) (u v : Rydberg.Native.Profile) (i : CubicSite) :
    Rydberg.Native.area (rotateOut (coreCarrier s) (n + 1) (resident s (n + 1))) (radialProfile
      s) u v i -
      Rydberg.Native.area (rotateOut (coreCarrier s) n (resident s n)) (radialProfile s) u v i =
      -driftTimesRegulator s n v i := by
  unfold Rydberg.Native.area driftTimesRegulator
  ring

/-- The part of the area perturbation caused by changing the resident
phase has an order-cubic multiplier estimate against a live χ profile.
The energy budget includes the core pin and the face-spring budget. -/
theorem drift_multiplier_bound_on_quiet_source :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ (n : ℕ) (v : Rydberg.Native.Profile)
      (budget energy : ℝ), 0 ≤ budget → budget ≤ energy → FaceBudget v budget →
      s * Complex.normSq (v 0) ≤ energy →
      Summable (fun i => Complex.normSq (driftTimesRegulator s n v i)) ∧
        (∑' i, Complex.normSq (driftTimesRegulator s n v i)) ≤ K * s ^ 6 * energy := by
  obtain ⟨δ, hδ, K, hK, weighted⟩ := weighted_resident_drift_on_quiet_source
  refine ⟨min δ 1, lt_min hδ zero_lt_one, 20 * K, by positivity,
    fun s hs n v B En hB hEn face core => ?_⟩
  have Enpos := hB.trans hEn
  have small : s ≤ 1 := hs.2.le.trans (min_le_right _ _)
  have source : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  obtain ⟨summable, hsum⟩ := weighted s source n
  have point (i : CubicSite) : Complex.normSq (v i) ≤ (20 * En / s) * (1 + latticeRadius i) := by
    have control := mul_le_mul_of_nonneg_left (regulator_path_control v B hB face i) hs.1.le
    have b : s * B ≤ En := (by simpa using mul_le_mul_of_nonneg_right small hB : s * B ≤ B).trans
      hEn
    have b' := mul_le_mul_of_nonneg_left b (lattice_radius_nonnegative i)
    have positive := mul_nonneg Enpos (lattice_radius_nonnegative i)
    have h : s * Complex.normSq (v i) ≤ (20 * En) * (1 + latticeRadius i) := by
      nlinarith only [control, core, b', positive, Enpos]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hs.1).2 (by nlinarith only [h])
  have localBound (i : CubicSite) :
      Complex.normSq (driftTimesRegulator s n v i) ≤ (20 * En / s) * weightedResidentDrift s n i
        := by
    unfold driftTimesRegulator weightedResidentDrift
    rw [Complex.normSq_mul]
    refine (mul_le_mul_of_nonneg_left (point i) (Complex.normSq_nonneg _)).trans_eq ?_
    ring
  have upper := summable.mul_left (20 * En / s)
  have actual := upper.of_nonneg_of_le (fun i => Complex.normSq_nonneg (driftTimesRegulator s n v
    i))
    localBound
  refine ⟨actual, ?_⟩
  calc
    _ ≤ ∑' i, (20 * En / s) * weightedResidentDrift s n i := actual.tsum_le_tsum localBound upper
    _ = (20 * En / s) * (∑' i, weightedResidentDrift s n i) := summable.tsum_mul_left _
    _ ≤ (20 * En / s) * (K * s ^ 7) := mul_le_mul_of_nonneg_left hsum (by positivity [hs.1])
    _ = (20 * K) * s ^ 6 * En := by field_simp [hs.1.ne']

/-- Weighted pairing of face and edge differences of two profiles. -/
def directedBondForm (v : Rydberg.Native.Profile) (sites : Finset CubicSite) : ℝ :=
  ∑ x ∈ sites, ∑ d : C19Neighbor, c19Weight d * ‖v (infiniteGeometry.neighbor x d) - v x‖ ^ 2

theorem directed_bond_form_upper_bound (v : Rydberg.Native.Profile) (sites : Finset CubicSite)
    (mass : Summable (fun i => Complex.normSq (v i))) :
    directedBondForm v sites ≤ 96 * (∑' i, Complex.normSq (v i)) := by
  let total := ∑' i, Complex.normSq (v i)
  have own : (∑ x ∈ sites, ‖v x‖ ^ 2) ≤ total := by
    simpa only [total, Complex.normSq_eq_norm_sq] using
      mass.sum_le_tsum sites (fun i _ => Complex.normSq_nonneg (v i))
  have direction (d : C19Neighbor) : (∑ x ∈ sites,
      ‖v (infiniteGeometry.neighbor x d) - v x‖ ^ 2) ≤ 4 * total := by
    let e : CubicSite ↪ CubicSite := ⟨fun x => infiniteGeometry.neighbor x d, by
      intro x y eq
      funext j
      have h := congrFun eq j
      change x j + c19Coord j d = y j + c19Coord j d at h
      exact add_right_cancel h⟩
    have translated : (∑ x ∈ sites, ‖v (infiniteGeometry.neighbor x d)‖ ^ 2) ≤ total := by
      have h := mass.sum_le_tsum (sites.map e) (fun i _ => Complex.normSq_nonneg (v i))
      rw [Finset.sum_map] at h
      change (∑ x ∈ sites, Complex.normSq (v (infiniteGeometry.neighbor x d))) ≤ total at h
      simpa only [Complex.normSq_eq_norm_sq] using h
    have term (x : CubicSite) :
        ‖v (infiniteGeometry.neighbor x d) - v x‖ ^ 2 ≤
          2 * ‖v (infiniteGeometry.neighbor x d)‖ ^ 2 + 2 * ‖v x‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (v (infiniteGeometry.neighbor x d)) (v x)) 2
      nlinarith only [h, sq_nonneg (‖v (infiniteGeometry.neighbor x d)‖ - ‖v x‖)]
    refine (Finset.sum_le_sum fun x _ => term x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [translated, own]
  unfold directedBondForm
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have wt (d : C19Neighbor) : 0 ≤ c19Weight d := by exact (LeanDirac.c19_weight_positive _).le
  calc
    _ ≤ ∑ d : C19Neighbor, c19Weight d * (4 * total) :=
      Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (direction d) (wt d))
    _ = _ := by
      rw [← Finset.sum_mul, show (∑ d : C19Neighbor, c19Weight d) = 24 by
        norm_num [Fin.sum_univ_succ, c19Weight, LeanDirac.c19Weight]]
      ring

/-- The perturbation of the actual directed bond differences due to
background phase drift has uniformly small squared norm on every
finite portion of the lattice. -/
theorem area_drift_bond_control :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ (n : ℕ) (v : Rydberg.Native.Profile)
      (budget energy : ℝ), 0 ≤ budget → budget ≤ energy → FaceBudget v budget →
      s * Complex.normSq (v 0) ≤ energy → ∀ sites,
      directedBondForm (driftTimesRegulator s n v) sites ≤ K * s ^ 6 * energy := by
  obtain ⟨ε, hε, K, hK, h⟩ := drift_multiplier_bound_on_quiet_source
  refine ⟨ε, hε, 96 * K, by positivity, fun s hs n v budget energy hb he face core sites => ?_⟩
  obtain ⟨summable, bound⟩ := h s hs n v budget energy hb he face core
  refine (directed_bond_form_upper_bound _ sites summable).trans ?_
  nlinarith only [bound]

private theorem squared_norm_change (a b : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    |‖a + b‖ ^ 2 - ‖a‖ ^ 2| ≤ δ * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 := by
  have difference : |‖a + b‖ - ‖a‖| ≤ ‖b‖ := by
    simpa using abs_norm_sub_norm_le (a + b) a
  have square : |‖a + b‖ ^ 2 - ‖a‖ ^ 2| ≤ 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by
    rw [show ‖a + b‖ ^ 2 - ‖a‖ ^ 2 = (‖a + b‖ - ‖a‖) * (‖a + b‖ + ‖a‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a + b‖ + ‖a‖)]
    have h := mul_le_mul difference (show ‖a + b‖ + ‖a‖ ≤ 2 * ‖a‖ + ‖b‖ by
      linarith only [norm_add_le a b]) (by positivity) (by positivity)
    nlinarith only [h]
  have young : 2 * ‖a‖ * ‖b‖ ≤ δ * ‖a‖ ^ 2 + δ⁻¹ * ‖b‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hδ
    rw [mul_add, ←mul_assoc δ δ⁻¹, mul_inv_cancel₀ hδ.ne', one_mul]
    nlinarith only [sq_nonneg (δ * ‖a‖ - ‖b‖)]
  linarith only [square, young, show (1 + δ⁻¹) * ‖b‖ ^ 2 = ‖b‖ ^ 2 + δ⁻¹ * ‖b‖ ^ 2 by ring]

theorem directed_bond_form_relative_change (p q : Rydberg.Native.Profile)
    (sites : Finset CubicSite) (δ : ℝ) (hδ : 0 < δ) :
    |directedBondForm p sites - directedBondForm q sites| ≤
      δ * directedBondForm q sites + (1 + δ⁻¹) * directedBondForm (fun i => p i - q i) sites := by
  let edge (v : Rydberg.Native.Profile) (x : CubicSite) (k : C19Neighbor) :=
    v (infiniteGeometry.neighbor x k) - v x
  have edgeChange (x k) : edge (fun i => p i - q i) x k = edge p x k - edge q x k := by
    unfold edge
    ring
  have each (x k) :
      |c19Weight k * ‖edge p x k‖ ^ 2 - c19Weight k * ‖edge q x k‖ ^ 2| ≤
        δ * (c19Weight k * ‖edge q x k‖ ^ 2) + (1 + δ⁻¹) * (c19Weight k * ‖edge (fun i => p i - q
          i) x k‖ ^ 2) := by
    have hwt : 0 ≤ c19Weight k := by exact (LeanDirac.c19_weight_positive _).le
    have h := squared_norm_change (edge q x k) (edge (fun i => p i - q i) x k) δ hδ
    rw [edgeChange, add_sub_cancel] at h
    rw [← edgeChange] at h
    rw [← mul_sub, abs_mul, abs_of_nonneg hwt]
    calc
      _ ≤ c19Weight k * (δ * ‖edge q x k‖ ^ 2 + (1 + δ⁻¹) * ‖edge (fun i => p i - q i) x k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h hwt
      _ = _ := by ring
  simp only [directedBondForm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => each x k))

/-- A single native timestep changes the reciprocal area quadratic
form relatively by at most a cubic power of the source strength,
provided the stated core, spring and area budgets are available. -/
theorem quiet_area_form_relative_drift :
    ∃ ε > 0, ∃ K ≥ 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ (n : ℕ) (u v : Rydberg.Native.Profile)
      (budget energy : ℝ) (sites : Finset CubicSite),
      let old := Rydberg.Native.area (rotateOut (coreCarrier s) n (resident s n)) (radialProfile
        s) u v
      let new := Rydberg.Native.area (rotateOut (coreCarrier s) (n + 1) (resident s (n + 1)))
        (radialProfile s) u v
      0 ≤ budget → budget ≤ energy → FaceBudget v budget →
      s * Complex.normSq (v 0) ≤ energy → directedBondForm old sites ≤ energy →
      |directedBondForm new sites - directedBondForm old sites| ≤ K * s ^ 3 * energy := by
  obtain ⟨δ, hδ, K, hK, drift⟩ := area_drift_bond_control
  refine ⟨min δ 1, lt_min hδ zero_lt_one, 1 + 2 * K, by positivity,
    fun s hs n u v B En sites hb he face core area => ?_⟩
  let p := Rydberg.Native.area (rotateOut (coreCarrier s) (n + 1) (resident s (n + 1)))
    (radialProfile s) u v
  let q := Rydberg.Native.area (rotateOut (coreCarrier s) n (resident s n)) (radialProfile s) u v
  change directedBondForm q sites ≤ En at area
  change |directedBondForm p sites - directedBondForm q sites| ≤ _
  have small : s ≤ 1 := hs.2.le.trans (min_le_right _ _)
  have source : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hs3 : 0 < s ^ 3 := pow_pos hs.1 _
  have translated : directedBondForm (fun i => p i - q i) sites =
      directedBondForm (driftTimesRegulator s n v) sites := by
    have h : (fun i => p i - q i) = fun i => -driftTimesRegulator s n v i := by
      funext i
      exact area_drift_from_regulator s n u v i
    rw [h]
    simp only [directedBondForm, neg_sub_neg, norm_sub_rev]
  have work := directed_bond_form_relative_change p q sites (s ^ 3) hs3
  rw [translated] at work
  have h := drift s source n v B En hb he face core sites
  have s6 : s ^ 6 ≤ s ^ 3 := by
    have cp := pow_le_one₀ hs.1.le small (n := 3)
    nlinarith only [mul_le_mul_of_nonneg_left cp hs3.le]
  calc
    _ ≤ s ^ 3 * En + (1 + (s ^ 3)⁻¹) * (K * s ^ 6 * En) := work.trans
      (add_le_add (mul_le_mul_of_nonneg_left area hs3.le)
        (mul_le_mul_of_nonneg_left h (by positivity)))
    _ = s ^ 3 * En + K * (s ^ 6 + s ^ 3) * En := by field_simp [hs.1.ne']
    _ ≤ (1 + 2 * K) * s ^ 3 * En := by
      nlinarith only [mul_le_mul_of_nonneg_left s6 (mul_nonneg hK (hb.trans he))]

end
end Rydberg.Quiet
