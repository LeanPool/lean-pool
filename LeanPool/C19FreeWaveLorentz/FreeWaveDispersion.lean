/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Original port from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The sharp sixth-order estimates and axis/face-diagonal witness are pinned
in the source at commit a0e5f05fb39a14968fe1dbcc4c5116a4c390ee7a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.PacketBand
public import LeanPool.LatticeDiracDerivation.LatticeArtifacts
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Direction-independent fourth order and a uniform C19 angular bound -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open BigOperators

/-- For phases in the small band, the sixth-order cosine remainder has
a sign as well as a magnitude bound. -/
theorem centered_bond_quartic_bounds (x : ℝ) (hx : |x| ≤ 1) :
    x ^ 2 - x ^ 4 / 12 ≤ 2 * (1 - Real.cos x) ∧
      2 * (1 - Real.cos x) ≤ x ^ 2 - x ^ 4 / 12 + x ^ 6 / 360 := by
  by_cases hzero : x = 0
  · simp [hzero]
  have hne : (0 : ℝ) ≠ x := fun h => hzero h.symm
  have hdiff (i : ℕ) : iteratedDerivWithin i Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv i Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
  have h₁ : iteratedDeriv 1 Real.cos 0 = 0 := by
    exact (by simp : iteratedDeriv 1 Real.cos 0 = 0)
  have h₂ : iteratedDeriv 2 Real.cos 0 = -1 := by
    simp
  have h₃ : iteratedDeriv 3 Real.cos 0 = 0 := by
    simp [show 3 = 2 * 1 + 1 by decide]
  have h₄ : iteratedDeriv 4 Real.cos 0 = 1 := by
    simp [show 4 = 2 * 2 by decide]
  have h₅ : iteratedDeriv 5 Real.cos 0 = 0 := by
    simp [show 5 = 2 * 2 + 1 by decide]
  have hpoly : taylorWithinEval Real.cos 5 (Set.uIcc 0 x) 0 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    rw [taylor_within_apply]
    simp_rw [hdiff]
    norm_num [Finset.sum_range_succ, h₁, h₂, h₃, h₄, h₅]
    ring
  obtain ⟨y, hy, hrest⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 5) hne Real.contDiff_cos.contDiffOn
  have hylo : -1 ≤ y := (le_min (by norm_num) (abs_le.mp hx).1).trans hy.1.le
  have hyhi : y ≤ 1 := hy.2.le.trans (max_le (by norm_num) (abs_le.mp hx).2)
  have hcos : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h₆ : iteratedDeriv 6 Real.cos y = -Real.cos y := by
    rw [show 6 = 2 * 3 by decide, Real.iteratedDeriv_even_cos]
    norm_num
  rw [hpoly, show 5 + 1 = 6 by decide, h₆] at hrest
  norm_num [Nat.factorial] at hrest
  constructor <;> nlinarith [mul_nonneg hcos (pow_nonneg (sq_nonneg x) 3),
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (pow_nonneg (sq_nonneg x) 3)]

private theorem c19_bond_square_le (k : LeanDirac.LatticeMomentum)
    (n : LeanDirac.C19Neighbor) :
    LeanDirac.c19PhaseAngle k n ^ 2 ≤ 2 * momentumNormSq k := by
  have hInt : (∑ j : Fin 3, LeanDirac.c19Coord j n ^ 2) ≤ (2 : ℤ) := by
    fin_cases n <;> decide
  have hReal : (∑ j : Fin 3, ((LeanDirac.c19Coord j n : ℤ) : ℝ) ^ 2) ≤ 2 := by
    exact_mod_cast hInt
  have hs : ∑ j : Fin 3, k j ^ 2 = momentumNormSq k := by
    simp [Fin.sum_univ_three, momentumNormSq]
  unfold LeanDirac.c19PhaseAngle
  calc
    _ ≤ (∑ j : Fin 3, ((LeanDirac.c19Coord j n : ℤ) : ℝ) ^ 2) *
        (∑ j : Fin 3, k j ^ 2) := by
      simpa only [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin 3 => k j) (fun j => (LeanDirac.c19Coord j n : ℝ)))
    _ ≤ _ := by
      rw [hs]
      exact mul_le_mul_of_nonneg_right hReal (by unfold momentumNormSq; positivity)

theorem transport_le_quadratic (k : LeanDirac.LatticeMomentum) :
    LeanDirac.c19TransportSymbol k ≤ 12 * momentumNormSq k := by
  change LeanDirac.c19TransportSymbol k ≤ LeanDirac.c19QuadraticSymbol k
  rw [LeanDirac.c19_quadratic_symbol_is_phase_square_sum]
  unfold LeanDirac.c19TransportSymbol
  simp_rw [LeanDirac.c19Character, LeanDirac.normSq_one_sub_exp_I]
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (by linarith [Real.one_sub_sq_div_two_le_cos (x := LeanDirac.c19PhaseAngle k n)])
    (LeanDirac.c19_weight_positive n).le

/-- The direction-dependent part begins at sixth order, uniformly over the
whole admissible cube. The two common leading terms are isotropic. -/
theorem transport_quartic_bounds (k : LeanDirac.LatticeMomentum)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hsmall : 2 * r ≤ 1) :
    12 * momentumNormSq k - momentumNormSq k ^ 2 ≤ LeanDirac.c19TransportSymbol k ∧
      LeanDirac.c19TransportSymbol k ≤
        12 * momentumNormSq k - momentumNormSq k ^ 2 + momentumNormSq k ^ 3 / 15 := by
  let p := LeanDirac.c19PhaseAngle k
  let w := LeanDirac.c19Weight
  let q := momentumNormSq k
  have hquad : (∑ n, w n * p n ^ 2) = 12 * q :=
    (LeanDirac.c19_quadratic_symbol_is_phase_square_sum k).symm
  have hquart : (∑ n, w n * p n ^ 4) = 12 * q ^ 2 := c19_fourth_moment k
  have hpoly : (∑ n, w n * (p n ^ 2 - p n ^ 4 / 12)) = 12 * q - q ^ 2 := by
    simp_rw [mul_sub, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hquad, hquart]
    ring
  have hrest : (∑ n, w n * (p n ^ 6 / 360)) ≤ q ^ 3 / 15 := by
    calc
      _ ≤ ∑ n, w n * (p n ^ 4 * (2 * q / 360)) := by
        apply Finset.sum_le_sum
        intro n _
        apply mul_le_mul_of_nonneg_left _ (LeanDirac.c19_weight_positive n).le
        have h := mul_le_mul_of_nonneg_left (c19_bond_square_le k n)
          (pow_nonneg (sq_nonneg (p n)) 2)
        nlinarith only [h]
      _ = _ := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, hquart]
        ring
  have hbond (n : LeanDirac.C19Neighbor) :=
    centered_bond_quartic_bounds (p n)
      ((LeanDirac.c19_phase_angle_abs_le_two_mul k r hr hk n).trans hsmall)
  have hs : LeanDirac.c19TransportSymbol k = ∑ n, w n * (2 * (1 - Real.cos (p n))) := by
    simp [LeanDirac.c19TransportSymbol, LeanDirac.c19Character,
      LeanDirac.normSq_one_sub_exp_I, w, p]
  rw [hs]
  constructor
  · rw [← hpoly]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (hbond n).1 (LeanDirac.c19_weight_positive n).le
  · calc
      _ ≤ ∑ n, w n * ((p n ^ 2 - p n ^ 4 / 12) + p n ^ 6 / 360) :=
        Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (hbond n).2 (LeanDirac.c19_weight_positive n).le
      _ ≤ _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, hpoly]
        exact add_le_add le_rfl hrest

theorem transport_equal_wavelength_bound (k k' : LeanDirac.LatticeMomentum)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hk' : ∀ j, |k' j| ≤ r)
    (hsmall : 2 * r ≤ 1) (hequal : momentumNormSq k = momentumNormSq k') :
    |LeanDirac.c19TransportSymbol k - LeanDirac.c19TransportSymbol k'| ≤
      momentumNormSq k ^ 3 / 15 := by
  have h := transport_quartic_bounds k r hr hk hsmall
  have h' := transport_quartic_bounds k' r hr hk' hsmall
  rw [← hequal] at h'
  exact abs_le.mpr ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩

private theorem low_phase_square_difference (x y : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    (25 / 36 : ℝ) * |x ^ 2 - y ^ 2| ≤ |2 * (Real.cos y - Real.cos x)| := by
  wlog h : y ≤ x generalizing x y
  · simpa only [abs_sub_comm (y ^ 2) (x ^ 2),
      show 2 * (Real.cos x - Real.cos y) = -(2 * (Real.cos y - Real.cos x)) by ring, abs_neg]
      using this y x hy hx (le_of_not_ge h)
  let a := (x + y) / 2
  let b := (x - y) / 2
  have hlo (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : 5 * u / 6 ≤ Real.sin u := by
    have hp := pow_le_pow_left₀ hu hu' 2
    have hh := mul_le_mul_of_nonneg_left hp hu
    nlinarith only [Real.sin_ge_sub_cube hu, hh]
  have ha : 0 ≤ a := by dsimp [a]; linarith [hx.1,hy.1]
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hsa := hlo a ha (by dsimp [a]; linarith [hx.2,hy.2])
  have hsb := hlo b hb (by dsimp [b]; linarith [hx.2,hy.1])
  have hprod := mul_le_mul hsa hsb (by positivity : 0 ≤ 5 * b / 6)
    (hsa.trans' (by positivity))
  have hcos : 2 * (Real.cos y - Real.cos x) = 4 * Real.sin a * Real.sin b := by
    conv_lhs =>
      rw [show y = a - b by dsimp [a,b]; ring, show x = a + b by dsimp [a,b]; ring]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hs : 0 ≤ x ^ 2 - y ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hy.1 h 2)
  rw [abs_of_nonneg hs, hcos, abs_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) ((by positivity : 0 ≤ 5 * a / 6).trans hsa))
      ((by positivity : 0 ≤ 5 * b / 6).trans hsb))]
  dsimp [a,b] at hprod
  nlinarith only [hprod]

/-- The all-direction sixth-order bound holds for squared centered frequencies of two
equal-wavelength modes on the same branch. Both phases lie in `[0, 1]` and satisfy
the centered dispersion law at a common positive time step. -/
theorem centered_equal_wavelength_bound (branch : PropagatingBranch)
    (k k' : LeanDirac.LatticeMomentum) (r dt θ θ' : ℝ)
    (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hk' : ∀ j, |k' j| ≤ r)
    (hsmall : 2 * r ≤ 1) (hequal : momentumNormSq k = momentumNormSq k')
    (hdt : 0 < dt) (hθ : θ ∈ Set.Icc 0 1) (hθ' : θ' ∈ Set.Icc 0 1)
    (hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch k)
    (hlaw' : 2 * (1 - Real.cos θ') = dt ^ 2 * branchNativeSq branch k') :
    |(θ / dt) ^ 2 - (θ' / dt) ^ 2| ≤ (12 / 125 : ℝ) * momentumNormSq k ^ 3 := by
  have hd : 0 < dt ^ 2 := sq_pos_of_pos hdt
  have he : 2 * (Real.cos θ' - Real.cos θ) =
      dt ^ 2 * (LeanDirac.c19TransportSymbol k - LeanDirac.c19TransportSymbol k') := by
    unfold branchNativeSq at hlaw hlaw'
    linear_combination hlaw - hlaw'
  have h := low_phase_square_difference θ θ' hθ hθ'
  rw [he, abs_mul, abs_of_nonneg hd.le] at h
  have hle := transport_equal_wavelength_bound k k' r hr hk hk' hsmall hequal
  have hmult := mul_le_mul_of_nonneg_left hle hd.le
  rw [div_pow, div_pow, ← sub_div, abs_div, abs_of_nonneg hd.le]
  apply (div_le_iff₀ hd).2
  linarith only [h,hmult]

private theorem c19_sixth_moment_cartesian (k : LeanDirac.LatticeMomentum) :
    let x := k 0 ^ 2
    let y := k 1 ^ 2
    let z := k 2 ^ 2
    let s := x + y + z
    LeanDirac.freeFermionC19SixthPhaseMoment k =
      12 * s ^ 3 + 24 * (s * (x * y + x * z + y * z) - 6 * x * y * z) := by
  dsimp only
  simp only [LeanDirac.freeFermionC19SixthPhaseMoment, LeanDirac.c19PhaseAngle,
    Fin.sum_univ_ofNat]
  norm_num [LeanDirac.c19Weight, LeanDirac.c19Coord]
  ring

/-- The sixth weighted bond moment ranges from 12 to 18 times the sixth power of the
wave number. The axis and face diagonal attain the two endpoints. -/
theorem c19_sixth_moment_sharp_bounds (k : LeanDirac.LatticeMomentum) :
    12 * momentumNormSq k ^ 3 ≤ LeanDirac.freeFermionC19SixthPhaseMoment k ∧
      LeanDirac.freeFermionC19SixthPhaseMoment k ≤ 18 * momentumNormSq k ^ 3 := by
  let x := k 0 ^ 2
  let y := k 1 ^ 2
  let z := k 2 ^ 2
  let s := x + y + z
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hz : 0 ≤ z := sq_nonneg _
  have hs : 0 ≤ s := add_nonneg (add_nonneg hx hy) hz
  have hxyz : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx hy) hz
  have hlower : 0 ≤ s * (x * y + x * z + y * z) - 6 * x * y * z := by
    dsimp only [s]
    nlinarith only [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)),
      mul_nonneg hz (sq_nonneg (x - y)), hxyz]
  have hupper : 4 * (s * (x * y + x * z + y * z) - 6 * x * y * z) ≤ s ^ 3 := by
    have hxy : x + y = s - z := by dsimp only [s]; ring
    have hre : s * (x * y + x * z + y * z) - 6 * x * y * z =
        (s - 6 * z) * (x * y) + s * z * (s - z) := by
      rw [← hxy]
      ring
    rw [hre]
    by_cases h : 0 ≤ s - 6 * z
    · have hpair : 4 * (x * y) ≤ (s - z) ^ 2 := by
        rw [← hxy]
        nlinarith only [sq_nonneg (x - y)]
      have hpair' := mul_le_mul_of_nonneg_left hpair h
      have hz' : 0 ≤ 4 * s - 9 * z := by linarith only [h, hz]
      have hpos : 0 ≤ z * (s * (4 * s - 9 * z) + 6 * z ^ 2) := by positivity
      nlinarith only [hpair', hpos]
    · have hn : (s - 6 * z) * (x * y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (mul_nonneg hx hy)
      have ht : 4 * z * (s - z) ≤ s ^ 2 := by nlinarith only [sq_nonneg (s - 2 * z)]
      have ht' := mul_le_mul_of_nonneg_left ht hs
      nlinarith only [hn, ht']
  rw [c19_sixth_moment_cartesian]
  change 12 * s ^ 3 ≤ 12 * s ^ 3 + 24 * (s * (x * y + x * z + y * z) - 6 * x * y * z) ∧
    12 * s ^ 3 + 24 * (s * (x * y + x * z + y * z) - 6 * x * y * z) ≤ 18 * s ^ 3
  exact ⟨by linarith only [hlower], by linarith only [hupper]⟩

/-- Enclose the sixth-order bond polynomial by the signed eighth-order remainder. -/
theorem centered_bond_sixth_bounds (x : ℝ) (hx : |x| ≤ 1) :
    x ^ 2 - x ^ 4 / 12 + x ^ 6 / 360 - x ^ 8 / 20160 ≤ 2 * (1 - Real.cos x) ∧
      2 * (1 - Real.cos x) ≤ x ^ 2 - x ^ 4 / 12 + x ^ 6 / 360 := by
  by_cases hzero : x = 0
  · simp [hzero]
  have hne : (0 : ℝ) ≠ x := fun h => hzero h.symm
  have hdiff (i : ℕ) : iteratedDerivWithin i Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv i Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
  have h₃ : iteratedDeriv 3 Real.cos 0 = 0 := by simp [show 3 = 2 * 1 + 1 by decide]
  have h₄ : iteratedDeriv 4 Real.cos 0 = 1 := by simp [show 4 = 2 * 2 by decide]
  have h₅ : iteratedDeriv 5 Real.cos 0 = 0 := by simp [show 5 = 2 * 2 + 1 by decide]
  have h₆ : iteratedDeriv 6 Real.cos 0 = -1 := by simp [show 6 = 2 * 3 by decide]
  have h₇ : iteratedDeriv 7 Real.cos 0 = 0 := by simp [show 7 = 2 * 3 + 1 by decide]
  have hpoly : taylorWithinEval Real.cos 7 (Set.uIcc 0 x) 0 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
    rw [taylor_within_apply]
    simp_rw [hdiff]
    norm_num [Finset.sum_range_succ, h₃, h₄, h₅, h₆, h₇]
    ring
  obtain ⟨y, hy, hrest⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 7) hne Real.contDiff_cos.contDiffOn
  have hylo : -1 ≤ y := (le_min (by norm_num) (abs_le.mp hx).1).trans hy.1.le
  have hyhi : y ≤ 1 := hy.2.le.trans (max_le (by norm_num) (abs_le.mp hx).2)
  have hcos : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h₈ : iteratedDeriv 8 Real.cos y = Real.cos y := by
    rw [show 8 = 2 * 4 by decide, Real.iteratedDeriv_even_cos]
    norm_num
  rw [hpoly, show 7 + 1 = 8 by decide, h₈] at hrest
  norm_num [Nat.factorial] at hrest
  constructor <;> nlinarith only [hrest,
    mul_nonneg hcos (pow_nonneg (sq_nonneg x) 4),
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (pow_nonneg (sq_nonneg x) 4)]

/-- Two-sided native C19 transport expansion through the sixth-order term. -/
theorem c19_transport_sixth_bounds (k : LeanDirac.LatticeMomentum)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hsmall : 2 * r ≤ 1) :
    let s := momentumNormSq k
    let main := 12 * s - s ^ 2 + LeanDirac.freeFermionC19SixthPhaseMoment k / 360
    main - s ^ 4 / 560 ≤ LeanDirac.c19TransportSymbol k ∧
      LeanDirac.c19TransportSymbol k ≤ main := by
  let p := LeanDirac.c19PhaseAngle k
  let w := LeanDirac.c19Weight
  let s := momentumNormSq k
  let c := LeanDirac.freeFermionC19SixthPhaseMoment k
  let poly n := p n ^ 2 - p n ^ 4 / 12 + p n ^ 6 / 360
  have hquad : (∑ n, w n * p n ^ 2) = 12 * s :=
    (LeanDirac.c19_quadratic_symbol_is_phase_square_sum k).symm
  have hquart : (∑ n, w n * p n ^ 4) = 12 * s ^ 2 := c19_fourth_moment k
  have hsix : (∑ n, w n * p n ^ 6) = c := rfl
  have hpoly : (∑ n, w n * poly n) = 12 * s - s ^ 2 + c / 360 := by
    dsimp only [poly]
    simp_rw [mul_add, mul_sub, ← mul_div_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      hquad, hquart, hsix]
    ring
  have hs : 0 ≤ s := by unfold s momentumNormSq; positivity
  have hrest : (∑ n, w n * p n ^ 8 / 20160) ≤ s ^ 4 / 560 := by
    calc
      _ ≤ ∑ n, w n * p n ^ 6 * (2 * s) / 20160 := by
        apply Finset.sum_le_sum
        intro n _
        apply div_le_div_of_nonneg_right _ (by norm_num)
        have h := mul_le_mul_of_nonneg_left (c19_bond_square_le k n)
          (mul_nonneg (LeanDirac.c19_weight_positive n).le (pow_nonneg (sq_nonneg (p n)) 3))
        nlinarith only [h]
      _ = c * (2 * s) / 20160 := by rw [← Finset.sum_div, ← Finset.sum_mul, hsix]
      _ ≤ 18 * s ^ 3 * (2 * s) / 20160 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (c19_sixth_moment_sharp_bounds k).2 (by positivity))
          (by norm_num)
      _ = _ := by ring
  have hbond (n : LeanDirac.C19Neighbor) :=
    centered_bond_sixth_bounds (p n)
      ((LeanDirac.c19_phase_angle_abs_le_two_mul k r hr hk n).trans hsmall)
  have hsymbol : LeanDirac.c19TransportSymbol k = ∑ n, w n * (2 * (1 - Real.cos (p n))) := by
    simp [LeanDirac.c19TransportSymbol, LeanDirac.c19Character,
      LeanDirac.normSq_one_sub_exp_I, w, p]
  change 12 * s - s ^ 2 + c / 360 - s ^ 4 / 560 ≤ LeanDirac.c19TransportSymbol k ∧
    LeanDirac.c19TransportSymbol k ≤ 12 * s - s ^ 2 + c / 360
  rw [hsymbol, ← hpoly]
  constructor
  · calc
      _ ≤ (∑ n, w n * poly n) - ∑ n, w n * p n ^ 8 / 20160 := sub_le_sub_left hrest _
      _ = ∑ n, w n * (poly n - p n ^ 8 / 20160) := by
        simp_rw [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (hbond n).1 (LeanDirac.c19_weight_positive n).le
  · exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (hbond n).2 (LeanDirac.c19_weight_positive n).le

/-- At equal wavelength the leading directional spread is at most one sixtieth of
the sixth power of the wave number, plus an explicit eighth-order remainder. -/
theorem c19_transport_equal_wavelength_sharp (k k' : LeanDirac.LatticeMomentum)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hk' : ∀ j, |k' j| ≤ r)
    (hsmall : 2 * r ≤ 1) (hequal : momentumNormSq k = momentumNormSq k') :
    |LeanDirac.c19TransportSymbol k - LeanDirac.c19TransportSymbol k'| ≤
      momentumNormSq k ^ 3 / 60 + momentumNormSq k ^ 4 / 560 := by
  have h := c19_transport_sixth_bounds k r hr hk hsmall
  have h' := c19_transport_sixth_bounds k' r hr hk' hsmall
  dsimp only at h h'
  have hm := c19_sixth_moment_sharp_bounds k
  have hm' := c19_sixth_moment_sharp_bounds k'
  rw [← hequal] at h' hm'
  exact abs_le.mpr ⟨by linarith only [h.1, h'.2, hm.1, hm'.2],
    by linarith only [h.2, h'.1, hm.2, hm'.1]⟩

/-- The face diagonal and axis attain the leading spread of the native symbol,
within the same eighth-order remainder as the uniform upper bound. -/
theorem c19_axis_face_direction_gap (v r : ℝ) (hr : 0 ≤ r) (hsmall : 2 * r ≤ 1)
    (ha : ∀ j, |axialMomentum (Real.sqrt 2 * v) j| ≤ r)
    (hf : ∀ j, |(![v, v, 0] : LeanDirac.LatticeMomentum) j| ≤ r) :
    let s := momentumNormSq (axialMomentum (Real.sqrt 2 * v))
    s ^ 3 / 60 - s ^ 4 / 560 ≤ LeanDirac.c19TransportSymbol ![v, v, 0] -
      LeanDirac.c19TransportSymbol (axialMomentum (Real.sqrt 2 * v)) := by
  obtain ⟨hsize, ha6, hf6⟩ := c19_sixth_moment_axis_face v
  have ideal : momentumNormSq (axialMomentum (Real.sqrt 2 * v)) = 2 * v ^ 2 := by
    calc
      _ = momentumNormSq ![v, v, 0] := hsize
      _ = _ := by norm_num [momentumNormSq, Matrix.cons_val_two]; ring
  have a := (c19_transport_sixth_bounds _ r hr ha hsmall).2
  have f := (c19_transport_sixth_bounds _ r hr hf hsmall).1
  dsimp only at a f ⊢
  change LeanDirac.freeFermionC19SixthPhaseMoment _ = _ at ha6 hf6
  rw [ideal, ha6] at a
  rw [← hsize, ideal, hf6] at f
  rw [ideal]
  linarith only [a, f]

/-- A tighter bound for squared centered frequencies at the same positive time step.
The wave vectors have equal magnitude and both centered phases lie in the low phase band. -/
theorem centered_equal_wavelength_sharp (branch : PropagatingBranch)
    (k k' : LeanDirac.LatticeMomentum) (r dt θ θ' : ℝ)
    (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hk' : ∀ j, |k' j| ≤ r)
    (hsmall : 2 * r ≤ 1) (hequal : momentumNormSq k = momentumNormSq k')
    (hdt : 0 < dt) (hθ : θ ∈ Set.Icc 0 1) (hθ' : θ' ∈ Set.Icc 0 1)
    (hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch k)
    (hlaw' : 2 * (1 - Real.cos θ') = dt ^ 2 * branchNativeSq branch k') :
    |(θ / dt) ^ 2 - (θ' / dt) ^ 2| ≤
      (36 / 25 : ℝ) * (momentumNormSq k ^ 3 / 60 + momentumNormSq k ^ 4 / 560) := by
  have hd : 0 < dt ^ 2 := sq_pos_of_pos hdt
  have he : 2 * (Real.cos θ' - Real.cos θ) =
      dt ^ 2 * (LeanDirac.c19TransportSymbol k - LeanDirac.c19TransportSymbol k') := by
    unfold branchNativeSq at hlaw hlaw'
    linear_combination hlaw - hlaw'
  have h := low_phase_square_difference θ θ' hθ hθ'
  rw [he, abs_mul, abs_of_nonneg hd.le] at h
  have hle := c19_transport_equal_wavelength_sharp k k' r hr hk hk' hsmall hequal
  have hmult := mul_le_mul_of_nonneg_left hle hd.le
  rw [div_pow, div_pow, ← sub_div, abs_div, abs_of_nonneg hd.le]
  apply (div_le_iff₀ hd).2
  nlinarith only [h, hmult]

end
end LeanLorentz
