/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.OnePlaneScalar
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

/-! C149/C003-B DRE43 scalar support on the exact compact angle interval.
The endpoint λ = a is a continuous extension of source (43.2), whose printed
definition uses λ < a. This module proves no physical rank bound. -/

@[expose] public section


noncomputable section

namespace C149.ScalarSupportMax
open C149.OnePlaneScalar

/-- Baseline transmitted mass at overlap c. -/
def aValue (c : ℝ) : ℝ := 1-c^2
/-- Transmitted mass as a function of overlap and scalar angle. -/
def bValue (c z : ℝ) : ℝ := aValue c/(aValue c+c^2*z)
/-- Scalar input cost of a two-weight angle. -/
def capacity (p q alpha beta z : ℝ) : ℝ :=
  alpha*z+(beta-alpha)*mPlus p q z
/-- Scalar output value of a two-weight angle. -/
def outputValue (p q c alpha beta z : ℝ) : ℝ :=
  alpha*z*bValue c z+(beta-alpha)*aValue c*mPlus p q z
/-- Scalar output value less lambda times its input cost. -/
def supportObjective (p q c alpha beta lambda z : ℝ) : ℝ :=
  outputValue p q c alpha beta z-lambda*capacity p q alpha beta z

theorem supportObjective_eq_source_formula (p q c alpha beta lambda z : ℝ) :
    supportObjective p q c alpha beta lambda z =
      alpha*(bValue c z-lambda)*z +
        (beta-alpha)*(aValue c-lambda)*mPlus p q z := by
  unfold supportObjective outputValue capacity
  ring

private theorem interval_nonempty (p q : ℝ) (hpq1 : p + q = 1) :
    (Set.Icc (4*p*q) 1).Nonempty := by
  have h : 4*p*q≤1 := by nlinarith [sq_nonneg (p-q)]
  exact ⟨1, ⟨h, le_refl 1⟩⟩

private theorem denominator_ne_zero (p q c : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ) (hz : z ∈ Set.Icc (4 * p * q) 1) :
    aValue c+c^2*z≠0 := by
  have hpq : 0<p*q := mul_pos hp hq
  have hz0 : 0≤z := by nlinarith [hz.1]
  have hc2 : c^2<1 := by nlinarith
  have hprod : 0≤c^2*z := mul_nonneg (sq_nonneg c) hz0
  have hden : 0<aValue c+c^2*z := by dsimp [aValue]; linarith
  exact ne_of_gt hden

private theorem supportObjective_continuousOn
    (p q c alpha beta lambda : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ContinuousOn (supportObjective p q c alpha beta lambda)
      (Set.Icc (4*p*q) 1) := by
  let s := Set.Icc (4*p*q) 1
  have hden : ∀ z∈s, aValue c+c^2*z≠0 := by
    intro z hz
    exact denominator_ne_zero p q c hp hq hc0 hc1 z hz
  have hb : ContinuousOn (bValue c) s := by
    change ContinuousOn (fun z => aValue c/(aValue c+c^2*z)) s
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · exact hden
  have hm : ContinuousOn (mPlus p q) s := by
    unfold mPlus
    fun_prop
  unfold supportObjective outputValue capacity
  fun_prop

theorem exists_max (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ z∈Set.Icc (4*p*q) 1,
      ∀ w∈Set.Icc (4*p*q) 1,
        supportObjective p q c alpha beta lambda w ≤
          supportObjective p q c alpha beta lambda z := by
  have hn : (Set.Icc (4*p*q) 1).Nonempty :=
    interval_nonempty p q hpq1
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc).exists_isMaxOn hn
    (supportObjective_continuousOn p q c alpha beta lambda hp hq hc0 hc1)
  exact ⟨z,hz,hmax⟩

/-- A scalar angle maximizing the supporting-line objective. -/
def maximizer (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) : ℝ :=
  Classical.choose (exists_max p q c alpha beta lambda hp hq hpq1 hc0 hc1)

/-- Maximum value of the supporting-line objective on admissible angles. -/
def supportMax (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) : ℝ :=
  supportObjective p q c alpha beta lambda
    (maximizer p q c alpha beta lambda hp hq hpq1 hc0 hc1)

theorem maximizer_mem_interval (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    maximizer p q c alpha beta lambda hp hq hpq1 hc0 hc1 ∈
      Set.Icc (4*p*q) 1 :=
  (Classical.choose_spec
    (exists_max p q c alpha beta lambda hp hq hpq1 hc0 hc1)).1

theorem objective_le_supportMax (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (z : ℝ) (hz : z ∈ Set.Icc (4 * p * q) 1) :
    supportObjective p q c alpha beta lambda z ≤
      supportMax p q c alpha beta lambda hp hq hpq1 hc0 hc1 := by
  exact (Classical.choose_spec
    (exists_max p q c alpha beta lambda hp hq hpq1 hc0 hc1)).2 z hz

theorem zAngle_mem_interval (p q t : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    zAngle p q t ∈ Set.Icc (4*p*q) 1 :=
  zAngle_bounds p q t hp hq hqp.le hpq1 ht.1 ht.2

theorem zAngle_zero (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq1 : p + q = 1) :
    zAngle p q 0=1 := by
  unfold zAngle kMass lMass hZero hOne
  have hp0 : p≠0 := ne_of_gt hp
  have hq0 : q≠0 := ne_of_gt hq
  have hk : p*q/q=p := by field_simp
  have hl : p*q/p=q := by field_simp
  simp only [mul_zero, sub_zero, mul_one,
    add_zero, zero_add, hk, hl]
  exact hpq1

theorem mPlus_one (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hpq1 : p + q = 1) :
    mPlus p q 1=p := by
  have hm := mPlus_eq_max_masses p q 0 hp hq hqp hpq1
    (by norm_num) (by norm_num)
  rw [zAngle_zero p q hp hq hpq1] at hm
  have hk : kMass p q 0=p := by
    simp [kMass,hZero, div_eq_iff (ne_of_gt hq)]
  have hl : lMass p q 0=q := by
    simp [lMass,hOne, div_eq_iff (ne_of_gt hp)]
    ring
  rw [hk,hl,max_eq_left hqp] at hm
  exact hm

theorem bValue_one (c : ℝ) (hc : c < 1) (hc0 : 0 ≤ c) :
    bValue c 1=aValue c := by
  have ha : aValue c≠0 := by
    have : c^2<1 := by nlinarith
    dsimp [aValue]
    linarith
  unfold bValue aValue
  have hs : (1-c^2+c^2*1)=1 := by ring
  rw [hs]
  ring

theorem supportObjective_one (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    supportObjective p q c alpha beta lambda 1 =
      (alpha*q+beta*p)*(aValue c-lambda) := by
  rw [supportObjective_eq_source_formula,
    mPlus_one p q hp hq hqp hpq1,
    bValue_one c hc1 hc0]
  calc
    alpha*(aValue c-lambda)*1 +
        (beta-alpha)*(aValue c-lambda)*p =
      (alpha*(p+q)+(beta-alpha)*p)*(aValue c-lambda) := by
        rw [hpq1]
        ring
    _ = (alpha*q+beta*p)*(aValue c-lambda) := by ring

theorem supportMax_anchor (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (alpha*q+beta*p)*(aValue c-lambda) ≤
      supportMax p q c alpha beta lambda hp hq hpq1 hc0 hc1 := by
  have hz : (1:ℝ)∈Set.Icc (4*p*q) 1 := by
    have h : 4*p*q≤1 := by nlinarith [sq_nonneg (p-q)]
    exact ⟨h,le_refl 1⟩
  rw [← supportObjective_one p q c alpha beta lambda hp hq hqp hpq1 hc0 hc1]
  exact objective_le_supportMax p q c alpha beta lambda hp hq hpq1 hc0 hc1 1 hz

theorem supportMax_rank_premises (p q c alpha beta lambda : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hpq1 : p + q = 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hba : alpha ≤ beta)
    (hla : lambda ≤ aValue c) :
    2*supportMax p q c alpha beta lambda hp hq hpq1 hc0 hc1 ≥
      (alpha+beta)*(aValue c-lambda) ∧
    supportMax p q c alpha beta lambda hp hq hpq1 hc0 hc1 ≥
      alpha*(aValue c-lambda) := by
  have hanchor := supportMax_anchor p q c alpha beta lambda
    hp hq hqp hpq1 hc0 hc1
  have hA : 0≤aValue c-lambda := sub_nonneg.mpr hla
  have hmul : 0≤(beta-alpha)*(p-q) :=
    mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hqp)
  have hmul2 : 0≤(beta-alpha)*p :=
    mul_nonneg (sub_nonneg.mpr hba) hp.le
  have hid1 : 2*(alpha*q+beta*p)-(alpha+beta) =
      (beta-alpha)*(p-q) := by
    calc
      _ = (beta-alpha)*(p-q)+(alpha+beta)*(p+q-1) := by ring
      _ = _ := by rw [hpq1]; ring
  have hid2 : (alpha*q+beta*p)-alpha = (beta-alpha)*p := by
    calc
      _ = (beta-alpha)*p+alpha*(p+q-1) := by ring
      _ = _ := by rw [hpq1]; ring
  have hscaled1 := congrArg (fun x : ℝ => x*(aValue c-lambda)) hid1
  have hscaled2 := congrArg (fun x : ℝ => x*(aValue c-lambda)) hid2
  constructor
  · nlinarith [mul_nonneg hmul hA]
  · nlinarith [mul_nonneg hmul2 hA]

end C149.ScalarSupportMax
