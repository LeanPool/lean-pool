/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeTorusGram
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeWeightedLaurent
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeTorusGram
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic approximation of the true finite weighted monic minima -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Pointwise
namespace C181Broader

private theorem monic_log_gap {d n : ℕ} {F : Set (Fin d → ℝ)}
    (E : Set (UnitAddTorus (Fin d))) (s u : ℝ) {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) {O L : ℝ} (hO : 0 < O) (hL : 0 < L)
    (hmin : ∀ p, fixedCellMonic F n k p → O ≤ cor3NegativeCellEnergy E s u n p)
    (hatt : ∃ p, fixedCellMonic F n k p ∧ cor3NegativeCellEnergy E s u n p = O)
    (hE : MeasurableSet E)
    (henv : ∀ p, fixedCellMonic F n k p →
      (cor3NegativeWeightedSup E s u n p) ^ 2 ≤ L * cor3NegativeCellEnergy E s u n p) :
    0 ≤ 2 * cor3NegativeMonicLog F E s u n k-Real.log O ∧
      2 * cor3NegativeMonicLog F E s u n k-Real.log O ≤ Real.log L := by
  let B := sInf (cor3NegativeMonicValues F E s u n k)
  have hB : 0 < B := cor3_negative_monic_inf_pos E s u hk
  have hlo : O ≤ B^2 := by
    apply (Real.sqrt_le_left hB.le).1
    apply le_csInf (monicValues_nonempty E s u hk)
    intro a ha
    rcases ha with ⟨p, hp, rfl⟩
    have ap : 0 < cor3NegativeWeightedSup E s u n p :=
      hB.trans_le (csInf_le (monicValues_bdd E s u k) ⟨p, hp, rfl⟩)
    exact (Real.sqrt_le_left ap.le).2
      ((hmin p hp).trans (cor3_negative_energy_le_sup_sq hE s u p))
  have hhi : B^2 ≤ L * O := by
    rcases hatt with ⟨p, hp, he⟩
    have hle : B ≤ cor3NegativeWeightedSup E s u n p :=
      csInf_le (monicValues_bdd E s u k) ⟨p, hp, rfl⟩
    exact (pow_le_pow_left₀ hB.le hle _).trans ((henv p hp).trans_eq (congrArg (L*·) he))
  have hlog₁ := Real.log_le_log hO hlo
  have hlog₂ := Real.log_le_log (pow_pos hB _) hhi
  rw [Real.log_pow] at hlog₁ hlog₂
  rw [Real.log_mul hL.ne' hO.ne'] at hlog₂
  norm_num at hlog₁ hlog₂
  change 0 ≤ 2 * Real.log B-Real.log O ∧ 2 * Real.log B-Real.log O ≤ Real.log L
  exact ⟨by linarith only [hlog₁], by linarith only [hlog₂]⟩

private theorem monic_degree_bound {d n : ℕ} {F : Set (Fin d → ℝ)} {D : ℝ}
    (hD : ∀ x ∈ F, ∀ i, |x i| ≤ D) {k : LaurentModes d} {p : LaurentCoeffs d}
    (hp : fixedCellMonic F n k p) {j : LaurentModes d} (hj : j ∈ p.coeff.support)
    (i : Fin d) : (j i).natAbs ≤ ⌈(n : ℝ) * D⌉₊ := by
  obtain ⟨x, hx, he⟩ := mem_smul_set.mp ((hp.2 j hj).1)
  have h := congrFun he i
  change (n : ℝ) * x i = (j i : ℝ) at h
  have hh : |(j i : ℝ)| ≤ (n : ℝ) * D := by
    rw [← h, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hD x hx i) (Nat.cast_nonneg n)
  rw [← Int.cast_abs, ← Nat.cast_natAbs] at hh
  exact_mod_cast hh.trans (Nat.le_ceil ((n : ℝ) * D))

private theorem arc_poly_quantitative {d n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D) :
    (fixedCellArcPoly ⌈(n : ℝ) * D⌉₊)^d ≤
      (fixedCellArcPoly 0 * (D + 2)^2)^d * (n : ℝ)^(2 * d) := by
  let m := ⌈(n : ℝ) * D⌉₊
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have n₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have mt : (m : ℝ) + 1 ≤ (D + 2) * (n : ℝ) := by
    have hi := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * D from mul_nonneg np.le hD)
    nlinarith only [hi, n₁]
  have ha : fixedCellArcPoly m ≤ (fixedCellArcPoly 0 * (D + 2)^2) * (n : ℝ)^2 := by
    rw [fixedCell_arc_poly_eq]
    simpa only [mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) mt 2)
        fixedCell_arc_poly_base_pos.le
  have hp : 0 ≤ fixedCellArcPoly m := by
    rw [fixedCell_arc_poly_eq]
    exact mul_nonneg fixedCell_arc_poly_base_pos.le (sq_nonneg _)
  simpa only [mul_pow, pow_mul] using pow_le_pow_left₀ hp ha d

/-- The explicit base of the exterior arc-inequality polynomial. -/
def cor3NegativeRoofArcBase : ℝ := 2 * Real.pi * fixedCellTrigArcFactor 0 (Real.pi / 16)

/-- Uniform finite-cell logarithmic approximation of the actual negative
torus determinant, on all of its original grade. The error is controlled
mode-by-mode by log(C·n^(2d)), with C independent of n, s, and u. -/
theorem cor3_negative_torus_finite_log_error {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) {D M : ℝ} (hD : 0 ≤ D)
    (hbox : ∀ x ∈ F, ∀ i, |x i| ≤ D) (hball : F ⊆ Metric.closedBall 0 M)
    {L s u : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (H : Set (PhysicalSpace d)) (hH : IsCompact H) (hcv : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL)) :
    let hh := inv_pos.mpr hL
    let U := fixedCellAngularWindow hh H
    let E := (interior U)ᶜ
    let z := Real.exp (-(u * s * (n : ℝ)))
    let V := (volume : Measure (Fin d → ℝ)).real (Metric.closedBall 0 (M + 1))
    let C := max 1 (max ((cor3NegativeRoofArcBase * (D + 2)^2)^d) (V^2))
    ∃ (K : Finset (LaurentModes d)) (a : ℝ),
      (∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n) ∧
      IsEq10SpatialAction (eq10TorusInside hh K H inside) z a ∧
      0 ≤ a + 2 * (∑ k ∈ K, cor3NegativeMonicLog F E s u n k) ∧
      a + 2 * (∑ k ∈ K, cor3NegativeMonicLog F E s u n k) ≤
        (K.card : ℝ) * (Real.log C + (2 * (d : ℝ)) * Real.log (n : ℝ)) := by
  classical
  intro hh U E z V C
  obtain ⟨K, e, hK, he, ha, hact⟩ :=
    cor3_negative_torus_graded_action (n:=n) hd F hF hL hs hu H hH hcv hSmall inside
  let O (k : LaurentModes d) := eq50FixedCellWeightedOptimalSq F Uᶜ n z k
  let a := -∑ j, Real.log (O (e j).val)
  let W := C * (n : ℝ)^(2 * d)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW : 0 < W := mul_pos hC (pow_pos np _)
  have hE : MeasurableSet E := isOpen_interior.measurableSet.compl
  have hKcard : (K.card : ℝ) ≤ V * (n : ℝ)^d :=
    (div_le_iff₀ (pow_pos np _)).1 (fixedCell_grade_volume_bound hn hball K
      (fun k hk ↦ (hK k).1 hk))
  have hi (j : Fin K.card) :
      0 ≤ 2 * cor3NegativeMonicLog F E s u n (e j).val - Real.log (O (e j).val) ∧
      2 * cor3NegativeMonicLog F E s u n (e j).val - Real.log (O (e j).val) ≤ Real.log W := by
    obtain ⟨p, hp, hval, hO⟩ := ha j
    have hmin (q : LaurentCoeffs d) (hq : fixedCellMonic F n (e j).val q) :
        O (e j).val ≤ cor3NegativeCellEnergy E s u n q := by
      rw [negative_energy_eq_weighted_exterior hL H hH hcv inside s u]
      exact csInf_le (show BddBelow (eq50FixedCellWeightedEnergyValues F Uᶜ n z (e j).val) from
        ⟨0, by rintro _ ⟨w, _, rfl⟩; exact integral_nonneg (fun _ ↦ sq_nonneg _)⟩)
        ⟨q, hq, rfl⟩
    refine monic_log_gap E s u ((hK _).1 (e j).property) hO hW hmin ⟨p, hp, hval⟩ hE ?_
    intro q hq
    let m := ⌈(n : ℝ) * D⌉₊
    have hDq := cor3_negative_sup_sq_le_energy (n:=n) hL hs hu H hcv hSmall q m
      (fun k hk i ↦ monic_degree_bound hbox hq hk i)
    have hA₁ : (fixedCellArcPoly 0 * (D + 2)^2)^d ≤ C :=
      (le_max_left ((cor3NegativeRoofArcBase * (D + 2)^2)^d) (V^2)).trans (le_max_right 1 _)
    have hA₂ : V^2 ≤ C :=
      (le_max_right ((cor3NegativeRoofArcBase * (D + 2)^2)^d) (V^2)).trans (le_max_right 1 _)
    have hArc : (fixedCellArcPoly m)^d ≤ W :=
      (arc_poly_quantitative (d:=d) hn hD).trans
        (mul_le_mul_of_nonneg_right hA₁ (pow_nonneg np.le _))
    have hCard : (q.coeff.support.card : ℝ)^2 ≤ W := by
      have hsub : q.coeff.support ⊆ K := fun k hk ↦ (hK k).2 (hq.2 k hk).1
      have hc : (q.coeff.support.card : ℝ) ≤ (K.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card
        hsub)
      have hqV := pow_le_pow_left₀ (Nat.cast_nonneg q.coeff.support.card) (hc.trans hKcard) 2
      rw [mul_pow, ← pow_mul, mul_comm d 2] at hqV
      exact hqV.trans (mul_le_mul_of_nonneg_right hA₂ (pow_nonneg np.le _))
    exact hDq.trans (mul_le_mul_of_nonneg_right
      (max_le (max_le hW.le hArc) hCard) (le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦
          sq_nonneg _)))))
  have heq : a + 2 * (∑ k ∈ K, cor3NegativeMonicLog F E s u n k) =
      ∑ j, (2 * cor3NegativeMonicLog F E s u n (e j).val - Real.log (O (e j).val)) := by
    rw [← fixedCell_sum_lex_equiv e (cor3NegativeMonicLog F E s u n),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [a]
    ring
  refine ⟨K, a, hK, @hact, ?_⟩
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun j _ ↦ (hi j).1), ?_⟩
  calc
    _ ≤ ∑ _j : Fin K.card, Real.log W := Finset.sum_le_sum (fun j _ ↦ (hi j).2)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [W]
      rw [Real.log_mul hC.ne' (pow_ne_zero _ np.ne'), Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- The actual grade-sized logarithmic overhead vanishes at the original
n^(d+1) action scale, once bounded by the checked uniform polynomial log
factor. This is independent of directional/roof integrability. -/
theorem cor3_negative_grade_log_error_tendsto {d : ℕ} {F : Set (Fin d → ℝ)} {M : ℝ}
    (hball : F ⊆ Metric.closedBall 0 M) (K : ℕ → Finset (LaurentModes d))
    (hK : ∀ n k, k ∈ K n → k ∈ fixedCellLaurentGrade F n)
    {C : ℝ} (hC : 1 ≤ C) (err : ℕ → ℝ)
    (he : ∀ n > 0, 0 ≤ err n ∧ err n ≤
      ((K n).card : ℝ) * (Real.log C + (2 * (d : ℝ)) * Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ err n / (n : ℝ)^(d + 1)) atTop (𝓝 0) := by
  let V := (volume : Measure (Fin d → ℝ)).real (Metric.closedBall 0 (M + 1))
  let cap (n : ℕ) := V * (Real.log C / (n : ℝ) + (2 * (d : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)))
  have exp0 : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log C)
  have log0 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have cap₀ : Tendsto cap atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (exp0.add (log0.const_mul (2 * (d : ℝ)))).const_mul V
  apply squeeze_zero' ?_ ?_ cap₀
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_nonneg (he n hn).1 (pow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have nR : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have n₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log C + (2 * (d : ℝ)) * Real.log (n : ℝ) :=
      add_nonneg (Real.log_nonneg hC) (mul_nonneg (by positivity) (Real.log_nonneg n₁))
    have hcard := fixedCell_grade_volume_bound hn hball (K n) (hK n)
    apply (div_le_div_of_nonneg_right (he n hn).2 (pow_nonneg nR _)).trans
    rw [pow_succ, ← div_mul_div_comm]
    exact (mul_le_mul_of_nonneg_right hcard (div_nonneg hlog nR)).trans_eq (by
      simp only [cap, V, add_div, mul_div_assoc])

end C181Broader
