/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellGridWindow
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Cosine Window -/

@[expose] public section
noncomputable section

open Set Finset MeasureTheory

namespace C181Broader

/-- The three Laurent coefficients of the cosine window in one coordinate. -/
def fixedCellCosineFactor {d : ℕ} (i : Fin d) : LaurentCoeffs d :=
  AddMonoidAlgebra.single (Pi.single i (-1)) (1 / 4) +
    AddMonoidAlgebra.single 0 (1 / 2) +
    AddMonoidAlgebra.single (Pi.single i 1) (1 / 4)

/-- The literal tensor of the one-coordinate cosine windows, as a Laurent
coefficient vector using the normalized physical torus convention. -/
def fixedCellCosineCoeffs (d m : ℕ) : LaurentCoeffs d :=
  ∏ i : Fin d, fixedCellCosineFactor i ^ m

/-- Its actual pointwise real representative. -/
def fixedCellCosineWindow {d : ℕ} (m : ℕ) (z : UnitAddTorus (Fin d)) : ℝ :=
  (fixedCellLaurentAt z (fixedCellCosineCoeffs d m)).re

private theorem fixedCell_one_axis_char {d : ℕ} (z : UnitAddTorus (Fin d))
    (i : Fin d) (a : ℤ) :
    UnitAddTorus.mFourier (Pi.single i a) z = fourier a (z i) := by
  classical
  change (∏ j : Fin d, fourier ((Pi.single i a : LaurentModes d) j) (z j)) = _
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j hj hji
    rw [Pi.single_eq_of_ne hji, fourier_zero]
  · simp

private theorem fixedCell_cosine_factor_value {d : ℕ} (i : Fin d) (y : Fin d → ℝ) :
    fixedCellLaurentAt (fun j => (y j : UnitAddCircle)) (fixedCellCosineFactor i) =
      ((Real.cos (Real.pi * y i))^2 : ℝ) := by
  simp only [fixedCellCosineFactor, map_add, fixedCellLaurentAt,
    AddMonoidAlgebra.lift_single, smul_eq_mul]
  let z : UnitAddTorus (Fin d) := fun j => (y j : UnitAddCircle)
  change (1 / 4 : ℂ) * UnitAddTorus.mFourier (Pi.single i (-1)) z +
    (1 / 2 : ℂ) * UnitAddTorus.mFourier 0 z +
    (1 / 4 : ℂ) * UnitAddTorus.mFourier (Pi.single i 1) z = _
  rw [fixedCell_one_axis_char z i (-1), fixedCell_one_axis_char z i 1,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one]
  change (1 / 4 : ℂ) * fourier (-1) (y i : UnitAddCircle) + (1 / 2 : ℂ) +
    (1 / 4 : ℂ) * fourier 1 (y i : UnitAddCircle) = _
  simp only [fourier_coe_apply]
  have p : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (y i : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * y i : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have q : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (-1 : ℤ) * (y i : ℂ) / (1 : ℝ) =
      ((-(2 * Real.pi * y i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [p, q, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  have tr := Real.cos_two_mul (Real.pi * y i)
  rw [show 2 * Real.pi * y i = 2 * (Real.pi * y i) by ring, tr]
  push_cast
  ring

/-- Exact real value, not an estimate or a change of frequency convention. -/
theorem fixedCell_cosine_window_value {d m : ℕ} (y : Fin d → ℝ) :
    fixedCellLaurentAt (fun i => (y i : UnitAddCircle)) (fixedCellCosineCoeffs d m) =
      ((∏ i : Fin d, ((Real.cos (Real.pi * y i))^2)^m : ℝ) : ℂ) := by
  simp only [fixedCellCosineCoeffs, map_prod, map_pow, fixedCell_cosine_factor_value,
    ← Complex.ofReal_pow, ← Complex.ofReal_prod]

private theorem fixedCell_cosine_sq_antitone {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1 / 2)
    (hab : a ≤ b) : (Real.cos (Real.pi * b))^2 ≤ (Real.cos (Real.pi * a))^2 := by
  have h1 : 0 ≤ Real.pi * a := mul_nonneg Real.pi_pos.le ha
  have h2 : Real.pi * b ≤ Real.pi / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  have h3 : Real.pi * a ≤ Real.pi * b := mul_le_mul_of_nonneg_left hab Real.pi_pos.le
  have h4 : 0 ≤ Real.cos (Real.pi * b) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [h1, h3, Real.pi_pos], h2⟩
  exact pow_le_pow_left₀ h4
    (Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith only [h2, Real.pi_pos]) h3) 2

private theorem fixedCell_cosine_abs_arg (a : ℝ) :
    Real.cos (Real.pi * |a|) = Real.cos (Real.pi * a) := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), mul_neg, Real.cos_neg]

private theorem fixedCell_cosine_grid_rep_abs {d m : ℕ} (y : Fin d → ℝ) :
    |fixedCellCosineWindow m (fun i => (y i : UnitAddCircle))| =
      ∏ i : Fin d, ((Real.cos (Real.pi * y i))^2)^m := by
  rw [fixedCellCosineWindow, fixedCell_cosine_window_value, Complex.ofReal_re]
  exact abs_of_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _)

/-- Normalized Haar measure on the unit circle for the fixed-cell cosine window. -/
local instance windowHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The measured grid-window bound for the literal tensor cosine, on exactly
the closed complement of the actual physical angular aperture. The geometric input
is the actual interior coordinate cube, not a spectral or leakage premise. -/
theorem fixedCell_cosine_grid_leakage {d m Q : ℕ}
    (hQ : 0 < Q) {L : ℝ} (hL : 0 < L) (H : Set (PhysicalSpace d))
    {r : ℝ} (hr : 0 ≤ r)
    (hCube : ∀ y : Fin d → ℝ, (∀ i, |y i| < r) →
      (fun i => (y i : UnitAddCircle)) ∈ interior (fixedCellAngularWindow (inv_pos.mpr hL) H))
    (g : UnitAddTorus (Fin d) → ℂ) (hg : Continuous g) :
    let rho := ((Real.cos (Real.pi * r))^2)^m
    let sigma := (((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^d)^m
    sigma^2 * (∫ z in (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ,
      ‖(fixedCellCosineWindow m z : ℂ) * g ((Q : ℤ) • z)‖^2) ≤
      ((Q : ℝ)^d * rho^2) * ∫ z, ‖(fixedCellCosineWindow m z : ℂ) * g ((Q : ℤ) • z)‖^2 := by
  classical
  dsimp only
  have cw : Continuous (fixedCellCosineWindow (d:=d) m) :=
    Complex.continuous_re.comp (fixedCellLaurentAt_continuous _)
  apply fixedCell_grid_exterior_weighted_window hQ hL H g hg _ cw _ _ (by positivity)
  · intro z hz
    let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))
    let y := (e z).val
    have rep : (fun i => (y i : UnitAddCircle)) = z := e.symm_apply_apply z
    have bound (i : Fin d) : |y i| ≤ 1 / 2 := by
      have t := (e z).property i
      refine abs_le.mpr ⟨t.1.le, ?_⟩
      linarith only [t.2]
    have viol : ∃ i, r ≤ |y i| := by
      by_contra! h
      apply hz
      rw [← rep]
      exact hCube y h
    obtain ⟨i, hi⟩ := viol
    rw [← rep, fixedCell_cosine_grid_rep_abs]
    calc
      (∏ j : Fin d, ((Real.cos (Real.pi * y j))^2)^m)
          ≤ ∏ j ∈ ({i} : Finset (Fin d)), ((Real.cos (Real.pi * y j))^2)^m :=
        Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
          (fun _ _ => pow_nonneg (sq_nonneg _) _)
          (fun _ _ _ => pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _))
      _ = ((Real.cos (Real.pi*|y i|))^2)^m := by
        rw [Finset.prod_singleton, fixedCell_cosine_abs_arg]
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _)
        (fixedCell_cosine_sq_antitone hr (bound i) hi) _
  · intro x hx
    have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q from hQ)
    have invBound : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
    have cell : x ∈ centralSpatialCell (inv_pos.mpr (inv_pos.mpr hQr)) := by
      simpa only [inv_inv] using hx
    have each (i : Fin d) : |x.ofLp i| ≤ (Q : ℝ)⁻¹ / 2 := by
      have t := (centralSpatialCell_inv_iff (inv_pos.mpr hQr) x).mp cell i
      exact abs_le.mpr ⟨t.1.le, t.2⟩
    change _ ≤ |fixedCellCosineWindow m (fun i => (x.ofLp i : UnitAddCircle))|
    rw [fixedCell_cosine_grid_rep_abs]
    calc
      (((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^d)^m =
          ∏ i : Fin d, ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^m := by
        let A := (Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2
        change (A^d)^m = ∏ _ : Fin d, A^m
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc
          (A^d)^m = A^(d * m) := (pow_mul A d m).symm
          _ = A^(m * d) := congrArg (fun j : ℕ => A^j) (Nat.mul_comm d m)
          _ = (A^m)^d := pow_mul A m d
      _ ≤ _ := by
        apply Finset.prod_le_prod₀
        · intro i hi
          positivity
        · intro i hi
          rw [← fixedCell_cosine_abs_arg (x.ofLp i)]
          exact pow_le_pow_left₀ (sq_nonneg _)
            (fixedCell_cosine_sq_antitone (abs_nonneg _) (by linarith only [invBound]) (each i)) _

private def fixedCellWidth {d : ℕ} (p : LaurentCoeffs d) (degree : Fin d → ℕ) : Prop :=
  ∀ k ∈ p.coeff.support, ∀ i, (k i).natAbs ≤ degree i

private theorem fixedCell_width_single {d : ℕ} (k : LaurentModes d) (c : ℂ)
    (D : Fin d → ℕ) (hk : ∀ i, (k i).natAbs ≤ D i) :
    fixedCellWidth (AddMonoidAlgebra.single k c) D := by
  classical
  intro j hj i
  have e : j = k := Finset.mem_singleton.mp
    (Finsupp.support_single_subset (by simpa only [AddMonoidAlgebra.coeff_single] using hj))
  simpa only [e] using hk i

private theorem fixedCell_width_add {d : ℕ} {p q : LaurentCoeffs d} {D : Fin d → ℕ}
    (hp : fixedCellWidth p D) (hq : fixedCellWidth q D) : fixedCellWidth (p + q) D := by
  classical
  intro k hk
  have hs : k ∈ (p.coeff + q.coeff).support := by simpa only [AddMonoidAlgebra.coeff_add] using hk
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact hp k h
  · exact hq k h

private theorem fixedCell_width_mul {d : ℕ} {p q : LaurentCoeffs d}
    {D E : Fin d → ℕ} (hp : fixedCellWidth p D) (hq : fixedCellWidth q E) :
    fixedCellWidth (p * q) (fun i => D i + E i) := by
  classical
  intro k hk i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
    ((AddMonoidAlgebra.support_coeff_mul_subset p q) hk)
  exact (Int.natAbs_add_le (a i) (b i)).trans (Nat.add_le_add (hp a ha i) (hq b hb i))

private theorem fixedCell_width_one {d : ℕ} :
    fixedCellWidth (1 : LaurentCoeffs d) (fun _ => 0) := by
  rw [AddMonoidAlgebra.one_def]
  exact fixedCell_width_single (0 : LaurentModes d) (1 : ℂ) (fun _ => 0) (fun i => by simp)

private theorem fixedCell_cosine_axis_width {d m : ℕ} (i : Fin d) :
    fixedCellWidth ((fixedCellCosineFactor i)^m) (fun j => if j=i then m else 0) := by
  classical
  have base : fixedCellWidth (fixedCellCosineFactor i) (fun j => if j=i then 1 else 0) := by
    apply fixedCell_width_add (fixedCell_width_add _ _) _
    all_goals
      apply fixedCell_width_single
      intro j
      by_cases h : j=i
      · subst j; simp
      · simp [h, Pi.single_eq_of_ne]
  induction m with
  | zero => simpa only [pow_zero, ite_self] using (fixedCell_width_one (d:=d))
  | succ m ih =>
    rw [pow_succ]
    convert fixedCell_width_mul ih base using 1
    ext j
    by_cases h : j=i <;> simp [h]

/-- The exact coefficient support is in the lattice cube [-m,m]^d. This
bounds the frequencies of the actual window, not its sampled values. -/
theorem fixedCell_cosine_support {d m : ℕ} (k : LaurentModes d)
    (hk : k ∈ (fixedCellCosineCoeffs d m).coeff.support) :
    ∀ i, (k i).natAbs ≤ m := by
  classical
  have hs (T : Finset (Fin d)) :
      fixedCellWidth (∏ j ∈ T, fixedCellCosineFactor j ^ m) (fun i => if i ∈ T then m else 0) := by
    induction T using Finset.induction_on with
    | empty => simpa using (fixedCell_width_one (d:=d))
    | @insert i T h ih =>
      rw [Finset.prod_insert h]
      convert fixedCell_width_mul (fixedCell_cosine_axis_width i) ih using 1
      ext j
      by_cases hji : j=i
      · subst j; simp [h]
      · simp [hji]
  have hm : k ∈ (∏ j : Fin d, fixedCellCosineFactor j ^ m).coeff.support := by
    simpa only [fixedCellCosineCoeffs] using hk
  simpa using hs Finset.univ k hm

end C181Broader
