/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.GridLaw
public import LeanPool.C185WholeSquare.C185Scan.Screen

/-! The finite-volume error with the explicit original critical-scale
power. The short cylinder's fourth-order envelope is stated explicitly. -/

@[expose] public section

noncomputable section
open C185Square MeasureTheory Set
namespace C185Scan

theorem radial_extra_gap {L : ℕ} (u : Cell L) (a m : ℕ) (hm : a + 1 ≤ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    collaredMass u (a+1) (a+1) μ s - collaredMass u m m μ s
      ≤ ((m-(a+1) : ℕ) : ℝ) * (2*(oneBlock 1 μ).real (active s)
        * collaredMass u a a μ s) := by
  let C := 2*(oneBlock 1 μ).real (active s) * collaredMass u a a μ s
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    let j := m-1
    have j1 : j+1=m := by dsimp [j]; omega
    have j2 : j+2=m+1 := by dsimp [j]; omega
    have hl := collar_gap u j μ s
    rw [j1,j2] at hl
    have hj : a ≤ j := by dsimp [j]; omega
    have hmono := collared_antitone u μ s hj hj
    have cq : 0 ≤ 2*(oneBlock 1 μ).real (active s) :=
      mul_nonneg (by norm_num) measureReal_nonneg
    have hstep := hl.trans (mul_le_mul_of_nonneg_left hmono cq)
    change _ ≤ C at hstep
    change _ ≤ ((m+1-(a+1) : ℕ) : ℝ)*C
    change _ ≤ ((m-(a+1) : ℕ) : ℝ)*C at ih
    have hnum : m+1-(a+1) = m-(a+1)+1 := by omega
    rw [hnum,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem good_card_le_square (N m K : ℕ) (H : K ≤ m) :
    ((good N m K H).card : ℝ) ≤ ((N+1 : ℕ) : ℝ)^2 := by
  have h := bad_add_good N m K H
  have ho : (good N m K H).card ≤ (N+1-K)^2 := by omega
  exact_mod_cast (ho.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

/-- With a genuine fourth-order radius-seven envelope, the original fixed
eight collar differs from independent full-block counting by a boundary
term plus an explicit fifth-order interior term on the same square. -/
theorem physical_finite_error {N m L : ℕ} (H : winLen L ≤ m) (hN : m ≤ N + 1)
    (u : Cell L) {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s C : ℝ} (T : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (hr : s ≤ r)
    (_hC : 0 ≤ C) (h7 : collaredMass u 7 7 μ s ≤ C * s ^ 4) :
    (grid N μ).real {x | countScan u (squareField N s x) ≠
      countIsolated (m:=m) u (squareField N s x)} ≤
      C * (((N+1 : ℕ) : ℝ)^2 * (winLen L : ℝ) / ((m : ℝ)+1)
         + 2*((m : ℝ)+1)*((N+1 : ℕ) : ℝ)) * s^4
      + 4*c*C*((m-8 : ℕ) : ℝ)*((N+1 : ℕ) : ℝ)^2*s^5 := by
  let A : ℝ := ((N+1 : ℕ) : ℝ)
  let badGeom : ℝ := A^2*(winLen L : ℝ)/((m : ℝ)+1)+2*((m : ℝ)+1)*A
  have hb : 0 ≤ badGeom := by dsimp [badGeom,A]; positivity
  have h8 : collaredMass u 8 8 μ s ≤ C*s^4 :=
    (collared_antitone u μ s (by decide : 7≤8) (by decide : 7≤8)).trans h7
  have hm8 : 8≤m := by unfold winLen at H; omega
  have hg := radial_extra_gap u 7 m hm8 μ s
  have hactive := active_mass_bound T hs hr
  have hp : 0 ≤ collaredMass u 7 7 μ s := measureReal_nonneg
  have hc : 0 ≤ ((m-8 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hg' : collaredMass u 8 8 μ s - collaredMass u m m μ s ≤
      4*c*C*((m-8 : ℕ) : ℝ)*s^5 := by
    calc
      _ ≤ ((m-8 : ℕ) : ℝ) * (2*(oneBlock 1 μ).real (active s)*collaredMass u 7 7 μ s) := hg
      _ ≤ ((m-8 : ℕ) : ℝ) * (4*(c*s)*(C*s^4)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact mul_le_mul (by linarith) h7 hp (by positivity [T.slope.le])
      _ = _ := by ring
  have hgap : 0 ≤ collaredMass u 8 8 μ s-collaredMass u m m μ s :=
    sub_nonneg.mpr (collared_antitone u μ s hm8 hm8)
  have hm := scan_coupling_bound (N:=N) H u μ s
  have hbad := mul_le_mul (bad_real_bound N m (winLen L) H hN) h8
    (show 0 ≤ collaredMass u 8 8 μ s from measureReal_nonneg) hb
  have hgood := mul_le_mul (good_card_le_square N m (winLen L) H) hg' hgap
    (show 0 ≤ A^2 by positivity)
  refine hm.trans ((add_le_add hbad hgood).trans_eq ?_)
  ring

end C185Scan
