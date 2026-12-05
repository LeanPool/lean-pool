/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Tactic.IntervalCases
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Lines
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Spatial

/-! Literal spin supports on the torus. A strict majority is not an
assumption about a phase: here it is exactly the native sector predicate. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- The finite set of sites with the specified spin sign. -/
def colorSites (s : Mark L) (sign : Bool) : Finset (Point L) :=
  Finset.univ.filter (fun z=>s z.1 z.2=sign)
open Classical Finset C183X C183Dipole in
/-- Columns containing a site with the specified spin sign. -/
def colorCols (s : Mark L) (sign : Bool) : Finset (ZMod L) :=
  (colorSites s sign).image Prod.fst
open Classical Finset C183X C183Dipole in
/-- Rows containing a site with the specified spin sign. -/
def colorRows (s : Mark L) (sign : Bool) : Finset (ZMod L) :=
  (colorSites s sign).image Prod.snd

open Classical Finset C183X C183Dipole in
theorem color_site_iff (s : Mark L) (sign : Bool) (p : Point L) :
    p∈colorSites s sign ↔ s p.1 p.2=sign := by simp [colorSites]

open Classical Finset C183X C183Dipole in
theorem color_col_iff (s : Mark L) (sign : Bool) (x : ZMod L) :
    x∈colorCols s sign ↔ ∃ y,s x y=sign := by
  unfold colorCols
  constructor
  · intro h
    obtain ⟨⟨x',y⟩,hm,e⟩ := mem_image.mp h
    change x'=x at e
    subst x'
    exact ⟨y,(color_site_iff s sign (x,y)).mp hm⟩
  · rintro ⟨y,h⟩
    exact mem_image.mpr ⟨(x,y),(color_site_iff s sign (x,y)).mpr h,rfl⟩

open Classical Finset C183X C183Dipole in
theorem color_row_iff (s : Mark L) (sign : Bool) (y : ZMod L) :
    y∈colorRows s sign ↔ ∃ x,s x y=sign := by
  unfold colorRows
  constructor
  · intro h
    obtain ⟨⟨x,y'⟩,hm,e⟩ := mem_image.mp h
    change y'=y at e
    subst y'
    exact ⟨x,(color_site_iff s sign (x,y)).mp hm⟩
  · rintro ⟨x,h⟩
    exact mem_image.mpr ⟨(x,y),(color_site_iff s sign (x,y)).mpr h,rfl⟩

open Classical Finset C183X C183Dipole in
theorem color_card_rectangle (s : Mark L) (sign : Bool) :
    (colorSites s sign).card≤(colorCols s sign).card*(colorRows s sign).card := by
  rw [←Finset.card_product]
  apply card_le_card
  intro p hp
  exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,mem_image_of_mem Prod.snd hp⟩

open Classical Finset C183X C183Dipole in
theorem color_card_col_width (s : Mark L) (sign : Bool) :
    (colorSites s sign).card≤(colorCols s sign).card*L := by
  apply (color_card_rectangle s sign).trans
  have h : (colorRows s sign).card≤L := by
    simpa only [ZMod.card] using Finset.card_le_univ (colorRows s sign)
  exact Nat.mul_le_mul_left _ h

open Classical Finset C183X C183Dipole in
theorem color_card_row_width (s : Mark L) (sign : Bool) :
    (colorSites s sign).card≤(colorRows s sign).card*L := by
  apply (color_card_rectangle s sign).trans
  rw [Nat.mul_comm (colorCols s sign).card]
  have h : (colorCols s sign).card≤L := by
    simpa only [ZMod.card] using Finset.card_le_univ (colorCols s sign)
  exact Nat.mul_le_mul_left _ h

open Classical Finset C183X C183Dipole in
theorem magnet_card_formula (s : Mark L) (sign : Bool) :
    spin sign*magnet s=2*((colorSites s sign).card:ℝ)-(L:ℝ)^2 := by
  unfold magnet
  simp only [mul_sum]
  rw [←Fintype.sum_prod_type (fun z : Point L=>spin sign*spin (s z.1 z.2))]
  have eq (z : Point L) : spin sign*spin (s z.1 z.2)=
      2*(if s z.1 z.2=sign then (1:ℝ) else 0)-1 := by
    cases sign <;> cases s z.1 z.2 <;> norm_num [spin]
  simp only [eq,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
    ZMod.card,Nat.cast_mul,mul_one]
  rw [←Finset.sum_filter]
  simp only [colorSites,sum_const,nsmul_eq_mul,mul_one,pow_two]

open Classical Finset C183X C183Dipole in
theorem real_color_many_cols {s : Mark L} {sign : Bool} (h : 0 < spin sign * magnet s) :
    (L:ℝ)<2*((colorCols s sign).card:ℝ) := by
  rw [magnet_card_formula] at h
  have cnt : ((colorSites s sign).card:ℝ)≤((colorCols s sign).card:ℝ)*(L:ℝ) := by
    exact_mod_cast color_card_col_width s sign
  have lp : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  exact (mul_lt_mul_iff_right₀ lp).mp (by nlinarith only [h,cnt])

open Classical Finset C183X C183Dipole in
theorem real_color_many_rows {s : Mark L} {sign : Bool} (h : 0 < spin sign * magnet s) :
    (L:ℝ)<2*((colorRows s sign).card:ℝ) := by
  rw [magnet_card_formula] at h
  have cnt : ((colorSites s sign).card:ℝ)≤((colorRows s sign).card:ℝ)*(L:ℝ) := by
    exact_mod_cast color_card_row_width s sign
  have lp : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  exact (mul_lt_mul_iff_right₀ lp).mp (by nlinarith only [h,cnt])

open Classical Finset C183X C183Dipole in
theorem partial_rows_count_cut (s : Mark L) (F : Finset (ZMod L))
    (h : ∀ y ∈ F, ∃ x x', s x y ≠ s x' y) : 2*(F.card:ℝ)≤cutX s := by
  rw [cutX_rows]
  calc
    _ = ∑ _ ∈ F,(2:ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ y∈F,rowCut s y := sum_le_sum (fun y hy=>line_lower (fun x=>s x y) (h y hy))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _=>line_nonnegative (fun x=>s x y))

open Classical Finset C183X C183Dipole in
theorem partial_cols_count_cut (s : Mark L) (F : Finset (ZMod L))
    (h : ∀ x ∈ F, ∃ y y', s x y ≠ s x y') : 2*(F.card:ℝ)≤cutY s := by
  rw [cutY_cols]
  calc
    _ = ∑ _ ∈ F,(2:ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ x∈F,colCut s x := sum_le_sum (fun x hx=>line_lower (s x) (h x hx))
    _ ≤ _ :=
      sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>line_nonnegative (s x))

open Classical Finset C183X C183Dipole in
theorem multiply_three_requires_four {r c : ℕ} (h : 3 ≤ r * c) : 4≤r+c := by
  by_contra! p
  have rp : 0<r := by by_contra! d; simp [Nat.eq_zero_of_le_zero d] at h
  have cp : 0<c := by by_contra! d; simp [Nat.eq_zero_of_le_zero d] at h
  have rr : r≤2 := by omega
  have cc : c≤2 := by omega
  interval_cases r <;> interval_cases c <;> omega

open Classical Finset C183X C183Dipole in
theorem strict_large_support_cut {s : Mark L} {sign : Bool} (L8 : 8 ≤ L)
    (major : 0 < spin sign * magnet s) (minors : 3 ≤ (colorSites s (!sign)).card) :
    8≤totalCut s := by
  have Lr : (8:ℝ)≤(L:ℝ) := by exact_mod_cast L8
  have nh := cutX_nonneg s
  have nv := cutY_nonneg s
  by_cases hrow : ∃ y,∀ x,s x y= !sign
  · obtain ⟨y,fy⟩ := hrow
    have cut := partial_cols_count_cut s (colorCols s sign) (by
      intro x hx
      obtain ⟨y',h'⟩ := (color_col_iff s sign x).mp hx
      refine ⟨y,y',?_⟩
      rw [fy,h']
      cases sign <;> decide)
    have big := real_color_many_cols major
    unfold totalCut
    linarith
  by_cases hcol : ∃ x,∀ y,s x y= !sign
  · obtain ⟨x,fx⟩ := hcol
    have cut := partial_rows_count_cut s (colorRows s sign) (by
      intro y hy
      obtain ⟨x',h'⟩ := (color_row_iff s sign y).mp hy
      refine ⟨x,x',?_⟩
      rw [fx,h']
      cases sign <;> decide)
    have big := real_color_many_rows major
    unfold totalCut
    linarith
  have hX : 2*((colorRows s (!sign)).card:ℝ)≤cutX s := by
    apply partial_rows_count_cut
    intro y hy
    obtain ⟨x,hx⟩ := (color_row_iff s (!sign) y).mp hy
    have nn : ∃ x',s x' y≠ !sign := by by_contra! q; exact hrow ⟨y,q⟩
    obtain ⟨x',hx'⟩ := nn
    exact ⟨x',x,hx ▸ hx'⟩
  have hY : 2*((colorCols s (!sign)).card:ℝ)≤cutY s := by
    apply partial_cols_count_cut
    intro x hx
    obtain ⟨y,hy⟩ := (color_col_iff s (!sign) x).mp hx
    have nn : ∃ y',s x y'≠ !sign := by by_contra! q; exact hcol ⟨x,q⟩
    obtain ⟨y',hy'⟩ := nn
    exact ⟨y',y,hy ▸ hy'⟩
  have bc := multiply_three_requires_four (minors.trans (color_card_rectangle s (!sign)))
  have bc' : (4:ℝ)≤((colorCols s (!sign)).card:ℝ)+((colorRows s (!sign)).card:ℝ) := by
    exact_mod_cast bc
  unfold totalCut
  linarith

open Classical Finset C183X C183Dipole in
/-- The energy lower bound for strict-majority words with at least three minority spins. -/
def thirdEnergyGap (J t : ℝ) (L : ℕ) : ℝ :=
  min (16*J-12*t) (4*(L:ℝ)*(J-t))

open Classical Finset C183X C183Dipole in
theorem strict_large_support_energy {J t : ℝ} (t0 : 0 ≤ t) (td : t ≤ J)
    {s : Mark L} {sign : Bool} (L8 : 8 ≤ L)
    (major : 0 < spin sign * magnet s) (minors : 3 ≤ (colorSites s (!sign)).card) :
    thirdEnergyGap J t L≤cutEnergy J t s := by
  have bound := strict_large_support_cut L8 major minors
  have yn := cutY_nonneg s
  by_cases h : cutY s=0
  · have pos : 0<cutX s := by unfold totalCut at bound; linarith
    have wall := horizontal_winding_wall h pos
    apply (min_le_right _ _).trans
    unfold cutEnergy
    rw [h,mul_zero,add_zero]
    have m := mul_le_mul_of_nonneg_left wall (sub_nonneg.mpr td)
    nlinarith only [m]
  · have b := vertical_positive_two (lt_of_le_of_ne yn (Ne.symm h))
    apply (min_le_left _ _).trans
    unfold cutEnergy
    have a := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr td)
    have v := mul_le_mul_of_nonneg_left b t0
    unfold totalCut at a
    nlinarith only [a,v]

end
end C183Cold
