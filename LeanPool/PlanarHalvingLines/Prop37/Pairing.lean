/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop37.Resampling
public import LeanPool.PlanarHalvingLines.Prop37.LabelExclusion

/-! # Transport and paired slope cells -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem transport {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ x, 0 < μ x)
    (R : Finset ι) (A B : ι → Finset ι) (hself : ∀ g ∈ R, g ∈ A g)
    (hAB : ∀ g ∈ R, ∀ g' ∈ B g, A g = B g') :
    ∑ g ∈ R, μ g * Real.logb 2 ((∑ x ∈ A g, μ x + ∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x) ≤
      1 / Real.log 2 * ∑ g', μ g' * (if ∃ g ∈ R, g' ∈ B g then (1 : ℝ) else 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hApos : ∀ g ∈ R, 0 < ∑ x ∈ A g, μ x := fun g hg =>
    lt_of_lt_of_le (hμ g) (single_le_sum (fun x _ => (hμ x).le) (hself g hg))
  have hfil : ∀ s : Finset ι, (univ.filter fun g' => g' ∈ s) = s := fun s => by ext; simp
  have h1 : ∀ g ∈ R, μ g * Real.logb 2 ((∑ x ∈ A g, μ x + ∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x) ≤
      1 / Real.log 2 * ∑ g', (if g' ∈ B g then μ g' * (μ g / ∑ x ∈ A g, μ x) else 0) := by
    intro g hg
    have ha := hApos g hg
    have hb : 0 ≤ ∑ x ∈ B g, μ x := sum_nonneg fun x _ => (hμ x).le
    have hlog : Real.logb 2 ((∑ x ∈ A g, μ x + ∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x) ≤
        (∑ x ∈ B g, μ x) / (∑ x ∈ A g, μ x) / Real.log 2 := by
      unfold Real.logb
      apply div_le_div_of_nonneg_right _ hlog2.le
      have hp : 0 < (∑ x ∈ A g, μ x + ∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x := by positivity
      have h2 := Real.log_le_sub_one_of_pos hp
      have e : (∑ x ∈ A g, μ x + ∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x - 1 =
          (∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x := by field_simp; ring
      linarith
    have e2 : ∑ g', (if g' ∈ B g then μ g' * (μ g / ∑ x ∈ A g, μ x) else 0) =
        (∑ x ∈ B g, μ x) * (μ g / ∑ x ∈ A g, μ x) := by
      rw [← sum_filter, hfil, sum_mul]
    rw [e2]
    calc μ g * Real.logb 2 ((∑ x ∈ A g, μ x + ∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x)
        ≤ μ g * ((∑ x ∈ B g, μ x) / (∑ x ∈ A g, μ x) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog (hμ g).le
      _ = 1 / Real.log 2 * ((∑ x ∈ B g, μ x) * (μ g / ∑ x ∈ A g, μ x)) := by
          field_simp
  calc ∑ g ∈ R, μ g * Real.logb 2 ((∑ x ∈ A g, μ x + ∑ x ∈ B g, μ x) / ∑ x ∈ A g, μ x)
      ≤ ∑ g ∈ R, 1 / Real.log 2 *
          ∑ g', (if g' ∈ B g then μ g' * (μ g / ∑ x ∈ A g, μ x) else 0) := sum_le_sum h1
    _ = 1 / Real.log 2 * ∑ g', ∑ g ∈ R,
          (if g' ∈ B g then μ g' * (μ g / ∑ x ∈ A g, μ x) else 0) := by
        rw [← mul_sum, sum_comm]
    _ ≤ 1 / Real.log 2 * ∑ g', μ g' * (if ∃ g ∈ R, g' ∈ B g then (1 : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun g' _ => ?_) (by positivity)
        by_cases hex : ∃ g ∈ R, g' ∈ B g
        · obtain ⟨g0, hg0, hg0'⟩ := hex
          rw [ite_eq_left ⟨g0, hg0, hg0'⟩, mul_one]
          have hBpos : 0 < ∑ x ∈ B g', μ x := by
            rw [← hAB g0 hg0 g' hg0']; exact hApos g0 hg0
          calc ∑ g ∈ R, (if g' ∈ B g then μ g' * (μ g / ∑ x ∈ A g, μ x) else 0)
              = ∑ g ∈ R, (if g' ∈ B g then μ g' / (∑ x ∈ B g', μ x) * μ g else 0) := by
                refine sum_congr rfl fun g hg => ?_
                split_ifs with h
                · rw [hAB g hg g' h]; ring
                · rfl
            _ = μ g' / (∑ x ∈ B g', μ x) * ∑ g ∈ R.filter (fun g => g' ∈ B g), μ g := by
                rw [sum_filter, mul_sum]
                refine sum_congr rfl fun g _ => ?_
                split_ifs <;> simp
            _ ≤ μ g' / (∑ x ∈ B g', μ x) * ∑ x ∈ B g', μ x := by
                refine mul_le_mul_of_nonneg_left
                  (sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) (fun x _ _ => (hμ x).le))
                  (div_nonneg (hμ g').le hBpos.le)
                rw [mem_filter] at hg
                rw [← hAB g hg.1 g' hg.2]; exact hself g hg.1
            _ = μ g' := by field_simp
        · rw [ite_eq_right hex, mul_zero]
          refine le_of_eq (sum_eq_zero fun g hg => ?_)
          rw [ite_eq_right (fun h => hex ⟨g, hg, h⟩)]

open Classical in
theorem Qc_fst_dcell (π : Proc N Φ C) (l : ℕ) (g : Φ) (j : ℕ) (g' : Φ) :
    (Qc π l g j g').1 = Covariance.dcell j (xN π l g g') := by
  simp only [Qc, Proc.cellAt, Rectangles.dyadicCell]
  unfold Covariance.dcell xN
  rw [mul_div_assoc]

open Classical in
theorem half_side {t t' : ℝ} {j : ℕ} (h0 : Covariance.dcell j t = Covariance.dcell j t')
    (h1 : Covariance.dcell (j + 1) t ≠ Covariance.dcell (j + 1) t') :
    (t < Covariance.dleft j t + 1 / 2 ^ (j + 1) ∧ Covariance.dleft j t + 1 / 2 ^ (j + 1) ≤ t') ∨
    (t' < Covariance.dleft j t + 1 / 2 ^ (j + 1) ∧ Covariance.dleft j t + 1 / 2 ^ (j + 1) ≤ t) := by
  have e1 := Eq37.dcell_succ_div j t
  have e2 := Eq37.dcell_succ_div j t'
  rw [← h0] at e2
  have hpos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hmid : Covariance.dleft j t + 1 / 2 ^ (j + 1) =
      (2 * (Covariance.dcell j t : ℝ) + 1) / 2 ^ (j + 1) := by
    unfold Covariance.dleft; rw [pow_succ]; field_simp
  have fx : ((Covariance.dcell (j + 1) t : ℤ) : ℝ) ≤ 2 ^ (j + 1) * t := Int.floor_le _
  have fx' : 2 ^ (j + 1) * t < ((Covariance.dcell (j + 1) t : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have fy : ((Covariance.dcell (j + 1) t' : ℤ) : ℝ) ≤ 2 ^ (j + 1) * t' := Int.floor_le _
  have fy' : 2 ^ (j + 1) * t' < ((Covariance.dcell (j + 1) t' : ℤ) : ℝ) +
      1 := Int.lt_floor_add_one _
  rw [hmid]
  rcases (by omega : (Covariance.dcell (j + 1) t = 2 * Covariance.dcell j t ∧
      Covariance.dcell (j + 1) t' = 2 * Covariance.dcell j t + 1) ∨
      (Covariance.dcell (j + 1) t = 2 * Covariance.dcell j t + 1 ∧
      Covariance.dcell (j + 1) t' = 2 * Covariance.dcell j t)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : ((Covariance.dcell (j + 1) t : ℤ) : ℝ) = 2 * (Covariance.dcell j t : ℝ) := by
      rw [ha]; push_cast; ring
    have hb' : ((Covariance.dcell (j + 1) t' : ℤ) : ℝ) = 2 * (Covariance.dcell j t : ℝ) + 1 := by
      rw [hb]; push_cast; ring
    left
    constructor
    · rw [lt_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith
  · have ha' : ((Covariance.dcell (j + 1) t : ℤ) : ℝ) = 2 * (Covariance.dcell j t : ℝ) + 1 := by
      rw [ha]; push_cast; ring
    have hb' : ((Covariance.dcell (j + 1) t' : ℤ) : ℝ) = 2 * (Covariance.dcell j t : ℝ) := by
      rw [hb]; push_cast; ring
    right
    constructor
    · rw [lt_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith

open Classical in
theorem xsep {π : Proc N Φ C} {κx : ℝ} {l j : ℕ} {g g' : Φ} (hnm : ¬ NearMid π κx l g j)
    (hg' : g' ∈ other π l g j) : κx / 2 ^ j ≤ |xN π l g g - xN π l g g'| := by
  unfold NearMid at hnm
  push Not at hnm
  unfold other at hg'
  rw [mem_filter] at hg'
  obtain ⟨-, hQ, hne⟩ := hg'
  have d0 : Covariance.dcell j (xN π l g g) = Covariance.dcell j (xN π l g g') := by
    rw [← Qc_fst_dcell, ← Qc_fst_dcell, hQ]
  have d1 : Covariance.dcell (j + 1) (xN π l g g) ≠ Covariance.dcell (j + 1) (xN π l g g') := by
    rw [← Qc_fst_dcell, ← Qc_fst_dcell]; exact fun h => hne h.symm
  rcases half_side d0 d1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_neg (by linarith)] at hnm
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)] at hnm
    rw [abs_of_pos (by linarith)]
    linarith

open Classical in
/-- The numerical rset used in the prop3 7 estimate. -/
def Rset (π : Proc N Φ C) (l : ℕ) (g : Φ) (j : ℕ) : Finset Φ :=
  univ.filter fun g' => π.hist l g' = π.hist l g ∧ π.cOf l g' = π.cOf l g ∧
    (Qc π l g j g').1 = (Qc π l g j g).1 ∧
    |π.sy (π.cOf l g) (π.P g') - π.sy (π.cOf l g) (π.P g)| ≤
      π.rootH (π.hist l g) (π.cOf l g) / 2 ^ j

open Classical in
theorem Qat_sub_Rset {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) :
    Eq37.Qat π l g j ⊆ Rset π l g j := by
  intro g' hg'
  unfold Eq37.Qat at hg'
  rw [mem_filter] at hg'
  obtain ⟨hA, hQ⟩ := hg'
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Eq37.mem_atom'.1 hA
  unfold Rset
  rw [mem_filter]
  refine ⟨mem_univ _, h1, h2, congrArg Prod.fst hQ, ?_⟩
  have hQ2 := congrArg Prod.snd hQ
  simp only [Qc, Proc.cellAt, Rectangles.dyadicCell] at hQ2
  have hH0 : 0 < π.rootH (π.hist l g) (π.cOf l g) := π.rootH_pos (Proc.good_of_flag hH l g)
  have hlt := Int.abs_sub_lt_one_of_floor_eq_floor hQ2
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : (2 : ℝ) ^ j * (π.y (π.P g') - π.sc (π.cOf l g) * π.x (π.P g') -
        π.rootY l (π.hist l g) (π.cOf l g) (π.vOf l g)) / π.rootH (π.hist l g) (π.cOf l g) -
      (2 : ℝ) ^ j * (π.y (π.P g) - π.sc (π.cOf l g) * π.x (π.P g) -
        π.rootY l (π.hist l g) (π.cOf l g) (π.vOf l g)) / π.rootH (π.hist l g) (π.cOf l g) =
      (2 : ℝ) ^ j * (π.sy (π.cOf l g) (π.P g') - π.sy (π.cOf l g) (π.P g)) /
        π.rootH (π.hist l g) (π.cOf l g) := by
    unfold Proc.sy; ring
  rw [e, abs_div, abs_mul, abs_of_pos hp, abs_of_pos hH0, div_lt_one hH0] at hlt
  rw [le_div_iff₀ hp]
  linarith

open Classical in
theorem heavy_pair2 {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {dep : C → ℕ}
    {ν K ca δK Λ : ℝ} {l : ℕ} {g : Φ} {j : ℕ} (hreg : Proc.Regular hH l g)
    (hj : j < Proc.leafDepth hH l g) (hbe : ¬ BeBig π T dep ν K l g)
    (ha : aSeg π T dep l g ≤ ca * K) (hC : 0 ≤ π.Cc) (hD0 : 0 ≤ π.Dsc l g)
    (hD : π.Dsc l g ≤ δK) (hΛ : ca * K + ν * K + (π.Cc + 1) * δK ≤ Λ * K)
    (hbig : (2 : ℝ) ^ (-π.Dsc l g) * ∑ x ∈ π.atom l g, π.μ x < ∑ x ∈ other π l g j, π.μ x) :
    (2 : ℝ) ^ (-(Λ * K)) ≤ MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (2 * Xn π l g j g) ∧
      (2 : ℝ) ^ (-(Λ * K)) ≤ MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (2 * Xn π l g j g +
          1) := by
  have hs : π.selected l g := hreg.1
  have hgA : g ∈ π.atom l g := π.self_mem_atom l g hs
  have hZ := Eq37.atom_mass_pos hs
  have hhm := hm_pos π l g
  set Z := ∑ x ∈ π.atom l g, π.μ x with hZdef
  set D := π.Dsc l g with hDdef
  have hδK : 0 ≤ δK := hD0.trans hD
  have hse : (2 : ℝ) ^ (-(ca * K + ν * K)) ≤ Z / hm π l g := by
    have h1 : (2 : ℝ) ^ (-(aSeg π T dep l g + ν * K)) ≤ sigEl π l g := not_lt.1 hbe
    have h2 : (2 : ℝ) ^ (-(ca * K + ν * K)) ≤ (2 : ℝ) ^ (-(aSeg π T dep l g + ν * K)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact h2.trans (h1.trans (Eq37.sigEl_le hs))
  have hsep0 : 0 ≤ Z / hm π l g := div_nonneg hZ.le hhm.le
  have hθ1 : (2 : ℝ) ^ (-(Λ * K)) ≤ (2 : ℝ) ^ (-(π.Cc * D)) * (2 : ℝ) ^ (-(ca * K + ν * K)) := by
    rw [← Real.rpow_add two_pos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : π.Cc * D ≤ (π.Cc + 1) * δK := by nlinarith
    linarith
  have hθ2 : (2 : ℝ) ^ (-(Λ * K)) ≤ (2 : ℝ) ^ (-D) * (2 : ℝ) ^ (-(ca * K + ν * K)) := by
    rw [← Real.rpow_add two_pos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : D ≤ (π.Cc + 1) * δK := by nlinarith
    linarith
  set n := Xn π l g j g with hn
  have hpar : ∀ x, Xn π l g (j + 1) x / 2 = Xn π l g j x := fun x =>
    (Eq37.dyadic_Xn π l g).parent j x
  have hc1 : (2 : ℝ) ^ (-(Λ * K)) ≤
      MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (Xn π l g (j + 1) g) := by
    have hsub : ∀ x ∈ Eq37.leafset hH l g, Xn π l g (j + 1) x = Xn π l g (j + 1) g := by
      intro x hx
      have hxA : x ∈ π.atom l g := (Finset.mem_filter.1 hx).1
      exact Eq37.Xn_eq_of_Qc hH hxA hgA (congrArg Prod.fst (Eq37.leafset_Qc hH (by omega) hx))
    refine le_trans ?_ (Eq37.mass_ge_of_sub _ (sig_nonneg π l g) _ _ _ hsub)
    have hsig : ∑ x ∈ Eq37.leafset hH l g, sig π l g x =
        (∑ x ∈ Eq37.leafset hH l g, π.μ x) / hm π l g := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x hx =>
        Eq37.sig_of_hist (Eq37.hist_of_mem (Finset.mem_filter.1 hx).1)
    rw [hsig]
    have hleaf := Eq37.leaf_mass_le hH hs
    have hlm : (2 : ℝ) ^ (-(π.Cc * D)) ≤ Proc.leafMass hH l g := hreg.2.2
    have hlm0 : 0 ≤ (2 : ℝ) ^ (-(π.Cc * D)) := Real.rpow_nonneg (by norm_num) _
    calc (2 : ℝ) ^ (-(Λ * K)) ≤ (2 : ℝ) ^ (-(π.Cc * D)) * (2 : ℝ) ^ (-(ca * K + ν * K)) := hθ1
      _ ≤ Proc.leafMass hH l g * (Z / hm π l g) := mul_le_mul hlm hse (by positivity)
          (le_trans hlm0 hlm)
      _ = Proc.leafMass hH l g * Z / hm π l g := by ring
      _ ≤ (∑ x ∈ Eq37.leafset hH l g, π.μ x) / hm π l g :=
          div_le_div_of_nonneg_right hleaf hhm.le
  have hc2 : (2 : ℝ) ^ (-(Λ * K)) ≤ (∑ x ∈ other π l g j, π.μ x) / hm π l g := by
    have h0 : 0 ≤ (2 : ℝ) ^ (-D) := Real.rpow_nonneg (by norm_num) _
    calc (2 : ℝ) ^ (-(Λ * K)) ≤ (2 : ℝ) ^ (-D) * (2 : ℝ) ^ (-(ca * K + ν * K)) := hθ2
      _ ≤ (2 : ℝ) ^ (-D) * (Z / hm π l g) := mul_le_mul_of_nonneg_left hse h0
      _ = (2 : ℝ) ^ (-D) * Z / hm π l g := by ring
      _ ≤ (∑ x ∈ other π l g j, π.μ x) / hm π l g := div_le_div_of_nonneg_right hbig.le hhm.le
  have hc2' : (2 : ℝ) ^ (-(Λ * K)) ≤ MutualInfo.mass (sig π l g) (Xn π l g (j + 1))
      (if Xn π l g (j + 1) g = 2 * n then 2 * n + 1 else 2 * n) := by
    refine hc2.trans ?_
    have hsub : ∀ x ∈ other π l g j, Xn π l g (j + 1) x =
        (if Xn π l g (j + 1) g = 2 * n then 2 * n + 1 else 2 * n) := by
      intro x hx
      have hx' := hx
      unfold other at hx'
      rw [mem_filter] at hx'
      obtain ⟨hxA, hxQ, hxne⟩ := hx'
      have e1 : Xn π l g j x = n := Eq37.Xn_eq_of_Qc hH hxA hgA (congrArg Prod.fst hxQ)
      have e2 : Xn π l g (j + 1) x ≠ Xn π l g (j + 1) g := Eq37.Xn_ne_of_Qc hH hxA hgA hxne
      have p1 := hpar x
      have p2 := hpar g
      rw [e1] at p1
      rw [← hn] at p2
      split_ifs with hh <;> omega
    refine le_trans (le_of_eq ?_) (Eq37.mass_ge_of_sub _ (sig_nonneg π l g) _ _ _ hsub)
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx =>
      (Eq37.sig_of_hist (Eq37.hist_of_mem (Finset.mem_filter.1 hx).1)).symm
  have p2 := hpar g
  rw [← hn] at p2
  by_cases hh : Xn π l g (j + 1) g = 2 * n
  · rw [ite_eq_left hh] at hc2'
    rw [hh] at hc1
    exact ⟨hc1, hc2'⟩
  · rw [ite_eq_right hh] at hc2'
    have hh' : Xn π l g (j + 1) g = 2 * n + 1 := by omega
    rw [hh'] at hc1
    exact ⟨hc2', hc1⟩

open Classical in
theorem Qc_le' {π : Proc N Φ C} {l : ℕ} {g : Φ} {j k : ℕ} (hjk : j ≤ k) {g' : Φ}
    (h : Qc π l g k g' = Qc π l g k g) : Qc π l g j g' = Qc π l g j g := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (Rectangles.dyadicCell_nest _ _ _ _ _ k _ _ h)

open Classical in
/--
The filtered set `(π.locOf l g).filter fun p => π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l
g) j p = Qc π l g j g` used by `Prop3_7`.
-/
def ptsQ (π : Proc N Φ C) (l : ℕ) (g : Φ) (j : ℕ) : Finset (Fin N) :=
  (π.locOf l g).filter fun p =>
    π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j p = Qc π l g j g

open Classical in
theorem card_node_eq {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (g : Φ) (j : ℕ) :
    ((Proc.treeOf hH l g).node j (Proc.ptOf hH l g)).card = (ptsQ π l g j).card := by
  unfold Rectangles.Tree.node ptsQ
  refine Finset.card_bij (fun q _ => q.val) ?_ ?_ ?_
  · intro q hq
    rw [mem_filter] at hq ⊢
    exact ⟨q.property, hq.2⟩
  · intro q1 _ q2 _ h
    exact Subtype.ext h
  · intro p hp
    rw [mem_filter] at hp
    exact ⟨⟨p, hp.1⟩, by rw [mem_filter]; exact ⟨mem_univ _, hp.2⟩, rfl⟩

open Classical in
theorem leafDepth_other {π : Proc N Φ C} (hH : π.Hyp) {l j : ℕ} {g g' : Φ}
    (hs : π.selected l g) (hj : j < Proc.leafDepth hH l g) (hg' : g' ∈ other π l g j)
    (hsmall : ∑ x ∈ other π l g j, π.μ x ≤
      (2 : ℝ) ^ (-π.Dsc l g) * ∑ x ∈ π.atom l g, π.μ x) :
    Proc.leafDepth hH l g' = j + 1 := by
  have hg'' := hg'
  unfold other at hg''
  rw [mem_filter] at hg''
  obtain ⟨hgA', hQj, hne⟩ := hg''
  have hs' : π.selected l g' := Eq37.sel_of_mem hgA'
  have hAe : π.atom l g' = π.atom l g := Eq37.atom_eq_of_mem hgA'
  have hQe : Qc π l g' = Qc π l g := Eq37.Qc_eq_of_mem hgA'
  have hDe : π.Dsc l g' = π.Dsc l g := by unfold Proc.Dsc; rw [Eq37.hist_of_mem hgA']
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Eq37.mem_atom'.1 hgA'
  have hloc : π.locOf l g' = π.locOf l g := by unfold Proc.locOf; rw [h1, h2, h3]
  have hZ := Eq37.atom_mass_pos hs
  have hQat : ∀ m ≤ j, Eq37.Qat π l g' m = Eq37.Qat π l g m := by
    intro m hm
    have hQm : Qc π l g m g' = Qc π l g m g := Qc_le' hm hQj
    unfold Eq37.Qat; rw [hAe, hQe, hQm]
  have hpts : ∀ m ≤ j, ptsQ π l g' m = ptsQ π l g m := by
    intro m hm
    have hQm : Qc π l g m g' = Qc π l g m g := Qc_le' hm hQj
    unfold ptsQ
    rw [hloc, h1, h2, h3, hQe, hQm]
  have hsub : Eq37.Qat π l g' (j + 1) ⊆ other π l g j := by
    intro x hx
    unfold Eq37.Qat at hx
    rw [mem_filter, hAe, hQe] at hx
    obtain ⟨hxA, hxQ⟩ := hx
    unfold other
    rw [mem_filter]
    refine ⟨hxA, ?_, ?_⟩
    · exact (show Qc π l g j x = Qc π l g j g' from
        Rectangles.dyadicCell_nest _ _ _ _ _ j _ _ hxQ).trans hQj
    · rw [congrArg Prod.fst hxQ]; exact hne
  change (Proc.treeOf hH l g').leafLevel (π.Dsc l g') (Proc.ptOf hH l g') = j + 1
  unfold Rectangles.Tree.leafLevel
  rw [Nat.find_eq_iff]
  refine ⟨?_, ?_⟩
  · left
    rw [Eq37.mass_eq hH hs' (j + 1), hAe, hDe, div_le_iff₀ hZ]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => (π.μ_pos x).le)).trans hsmall
  · intro m hm
    have hm' : m ≤ j := by omega
    have hng := Rectangles.Tree.not_stops_of_lt (T := Proc.treeOf hH l g) (lt_of_le_of_lt hm' hj)
    unfold Rectangles.Tree.Stops at hng ⊢
    push Not at hng ⊢
    refine ⟨?_, ?_⟩
    · rw [Eq37.mass_eq hH hs' m, hAe, hQat m hm', hDe, ← Eq37.mass_eq hH hs m]; exact hng.1
    · rw [card_node_eq hH l g' m, hpts m hm', ← card_node_eq hH l g m]; exact hng.2

open Classical in
/-- The uniform condition on prop71 at used in the prop3 7 argument. -/
def Prop71At (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (ν Λ κx K : ℝ)
    (Eset : Proc N Φ C → ℕ → Φ → Prop) (Xset : Proc N Φ C → ℕ → Φ → Finset ℕ) : Prop :=
  ∀ l g g' j, π.selected l g → ¬ Eset π l g → j ∉ Xset π l g → j ∉ Xset π l g' →
    (2 : ℝ) ^ (-(Λ * K)) ≤ MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (2 * Xn π l g j g) →
    (2 : ℝ) ^ (-(Λ * K)) ≤ MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) (2 * Xn π l g j g + 1) →
    g' ∈ Rset π l g j → κx / 2 ^ j ≤ |xN π l g g - xN π l g g'| →
    aSeg π T dep l g + 4 * ν * K ≤ -Real.logb 2 ((∑ x ∈ Rset π l g j, π.μ x) / hm π l g)

open Classical in
theorem case2 {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {dep : C → ℕ}
    {ν Λ κx K ca δK : ℝ} {Eset : Proc N Φ C → ℕ → Φ → Prop}
    {Xset : Proc N Φ C → ℕ → Φ → Finset ℕ} (hP : Prop71At π T dep ν Λ κx K Eset Xset)
    {l j : ℕ} {g g' : Φ} (hreg : Proc.Regular hH l g) (hj : j < Proc.leafDepth hH l g)
    (hnm : ¬ NearMid π κx l g j) (hbe : ¬ BeBig π T dep ν K l g) (hE : ¬ Eset π l g)
    (hX : j ∉ Xset π l g) (hg' : g' ∈ other π l g j)
    (hbig : (2 : ℝ) ^ (-π.Dsc l g) * ∑ x ∈ π.atom l g, π.μ x < ∑ x ∈ other π l g j, π.μ x)
    (ha : aSeg π T dep l g ≤ ca * K) (hνK : 0 < ν * K) (hC : 0 ≤ π.Cc)
    (hD0 : 0 ≤ π.Dsc l g) (hD : π.Dsc l g ≤ δK) (hδν : δK ≤ ν * K)
    (hΛ : ca * K + ν * K + (π.Cc + 1) * δK ≤ Λ * K) :
    j ∈ Xset π l g' := by
  by_contra hX'
  obtain ⟨hc1, hc2⟩ := heavy_pair2 hH hreg hj hbe ha hC hD0 hD hΛ hbig
  have hR : g' ∈ Rset π l g j := Qat_sub_Rset hH l g j (Eq37.other_sub l g j hg')
  have key := hP l g g' j hreg.1 hE hX hX' hc1 hc2 hR (xsep hnm hg')
  have hs := hreg.1
  have hZ := Eq37.atom_mass_pos hs
  have hhm := hm_pos π l g
  have hse : (2 : ℝ) ^ (-(aSeg π T dep l g + ν * K)) ≤
      (∑ x ∈ π.atom l g, π.μ x) / hm π l g :=
    (not_lt.1 hbe).trans (Eq37.sigEl_le hs)
  have hQ : (2 : ℝ) ^ (-π.Dsc l g) * ∑ x ∈ π.atom l g, π.μ x <
      ∑ x ∈ Eq37.Qat π l g j, π.μ x := by
    have := Eq37.mass_gt hH hs hj
    rwa [lt_div_iff₀ hZ] at this
  have hRQ : ∑ x ∈ Eq37.Qat π l g j, π.μ x ≤ ∑ x ∈ Rset π l g j, π.μ x :=
    sum_le_sum_of_subset_of_nonneg (Qat_sub_Rset hH l g j) (fun x _ _ => (π.μ_pos x).le)
  have h2D : (0 : ℝ) < (2 : ℝ) ^ (-π.Dsc l g) := Real.rpow_pos_of_pos two_pos _
  have hlow : (2 : ℝ) ^ (-(π.Dsc l g + (aSeg π T dep l g + ν * K))) <
      (∑ x ∈ Rset π l g j, π.μ x) / hm π l g := by
    rw [neg_add, Real.rpow_add two_pos, lt_div_iff₀ hhm]
    calc (2 : ℝ) ^ (-π.Dsc l g) * (2 : ℝ) ^ (-(aSeg π T dep l g + ν * K)) * hm π l g
        ≤ (2 : ℝ) ^ (-π.Dsc l g) * ((∑ x ∈ π.atom l g, π.μ x) / hm π l g) * hm π l g := by
          apply mul_le_mul_of_nonneg_right _ hhm.le
          exact mul_le_mul_of_nonneg_left hse h2D.le
      _ = (2 : ℝ) ^ (-π.Dsc l g) * ∑ x ∈ π.atom l g, π.μ x := by field_simp
      _ < ∑ x ∈ Eq37.Qat π l g j, π.μ x := hQ
      _ ≤ ∑ x ∈ Rset π l g j, π.μ x := hRQ
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos two_pos _) hlow
  rw [Real.logb_rpow two_pos (by norm_num)] at hlog
  linarith

open Classical in
/--
The rest given by `¬ NearMid π κx l g j ∧ ¬ BeBig π T dep ν K l g ∧ ¬ Eset π l g ∧ j ∉ Xset π
l g`.
-/
def Rest (π : Proc N Φ C) (T : Segments.FlagTree Φ) (dep : C → ℕ) (ν κx K : ℝ)
    (Eset : Proc N Φ C → ℕ → Φ → Prop) (Xset : Proc N Φ C → ℕ → Φ → Finset ℕ) (l : ℕ) (g : Φ)
    (j : ℕ) : Prop :=
  ¬ NearMid π κx l g j ∧ ¬ BeBig π T dep ν K l g ∧ ¬ Eset π l g ∧ j ∉ Xset π l g

open Classical in
theorem self_mem_sameV' {π : Proc N Φ C} {l : ℕ} {g : Φ} (hs : π.selected l g) (j : ℕ) :
    g ∈ sameV π l g j :=
  mem_filter.2 ⟨π.self_mem_atom l g hs, rfl, rfl⟩

open Classical in
theorem rest_le {π : Proc N Φ C} (hH : π.Hyp) {T : Segments.FlagTree Φ} {dep : C → ℕ}
    {ν Λ κx K ca : ℝ} {Eset : Proc N Φ C → ℕ → Φ → Prop}
    {Xset : Proc N Φ C → ℕ → Φ → Finset ℕ} (hP : Prop71At π T dep ν Λ κx K Eset Xset)
    (l Jmax : ℕ) (ha : ∀ g, π.selected l g → aSeg π T dep l g ≤ ca * K) (hνK : 0 < ν * K)
    (hC : 0 ≤ π.Cc) (hδ : 0 < π.δK) (hδν : π.δK ≤ ν * K)
    (hΛ : ca * K + ν * K + (π.Cc + 1) * π.δK ≤ Λ * K) :
    ∑ g, π.μ g * ∑ j ∈ range Jmax,
        (if Rest π T dep ν κx K Eset Xset l g j then hw hH l g j else 0) ≤
      1 / Real.log 2 * ∑ g', π.μ g' *
        ((if π.selected l g' then (1 : ℝ) else 0) + ((Xset π l g').card : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set R : ℕ → Finset Φ := fun j => univ.filter fun g =>
    Rest π T dep ν κx K Eset Xset l g j ∧ Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g
    with hRdef
  have hterm : ∀ j g, π.μ g * (if Rest π T dep ν κx K Eset Xset l g j then hw hH l g j else 0) =
      if g ∈ R j then π.μ g * Real.logb 2 ((∑ x ∈ sameV π l g j, π.μ x +
        ∑ x ∈ other π l g j, π.μ x) / ∑ x ∈ sameV π l g j, π.μ x) else 0 := by
    intro j g
    by_cases hg : g ∈ R j
    · rw [ite_eq_left hg]
      rw [hRdef, mem_filter] at hg
      obtain ⟨-, hr, hreg, hj⟩ := hg
      rw [ite_eq_left hr]
      unfold hw
      rw [ite_eq_left ⟨hreg, hj⟩, Eq37.uInfo_eq, Eq37.px_eq hH hreg.1, Eq37.Qat_split,
          ← Real.logb_inv,
        inv_div]
    · rw [ite_eq_right hg]
      by_cases hr : Rest π T dep ν κx K Eset Xset l g j
      · rw [ite_eq_left hr]
        unfold hw
        have : ¬ (Proc.Regular hH l g ∧ j < Proc.leafDepth hH l g) := fun h =>
          hg (by rw [hRdef, mem_filter]; exact ⟨mem_univ _, hr, h⟩)
        rw [ite_eq_right this, mul_zero]
      · rw [ite_eq_right hr, mul_zero]
  have hind : ∀ j g', (if ∃ g ∈ R j, g' ∈ other π l g j then (1 : ℝ) else 0) ≤
      (if π.selected l g' ∧ Proc.leafDepth hH l g' = j + 1 then (1 : ℝ) else 0) +
        (if j ∈ Xset π l g' then (1 : ℝ) else 0) := by
    intro j g'
    have h0a : (0 : ℝ) ≤ if π.selected l g' ∧ Proc.leafDepth hH l g' = j + 1 then 1 else 0 := by
      split_ifs <;> norm_num
    have h0b : (0 : ℝ) ≤ if j ∈ Xset π l g' then 1 else 0 := by split_ifs <;> norm_num
    by_cases hex : ∃ g ∈ R j, g' ∈ other π l g j
    · rw [ite_eq_left hex]
      obtain ⟨g, hg, hg'⟩ := hex
      rw [hRdef, mem_filter] at hg
      obtain ⟨-, ⟨hnm, hbe, hE, hX⟩, hreg, hj⟩ := hg
      have hD0 := π.Dsc_nonneg hδ.le l g
      have hD := π.Dsc_le hδ l g
      by_cases hsm : ∑ x ∈ other π l g j, π.μ x ≤
          (2 : ℝ) ^ (-π.Dsc l g) * ∑ x ∈ π.atom l g, π.μ x
      · have hdep := leafDepth_other hH hreg.1 hj hg' hsm
        have hs' : π.selected l g' := Eq37.sel_of_mem (mem_filter.1 hg').1
        rw [ite_eq_left ⟨hs', hdep⟩]; linarith
      · have hXg := case2 hH hP hreg hj hnm hbe hE hX hg' (not_le.1 hsm) (ha g hreg.1) hνK hC
          hD0 hD hδν hΛ
        rw [ite_eq_left hXg]; linarith
    · rw [ite_eq_right hex]; linarith
  have hj1 : ∀ j, ∑ g, π.μ g *
      (if Rest π T dep ν κx K Eset Xset l g j then hw hH l g j else 0) ≤
      1 / Real.log 2 * ∑ g', π.μ g' *
        ((if π.selected l g' ∧ Proc.leafDepth hH l g' = j + 1 then (1 : ℝ) else 0) +
          (if j ∈ Xset π l g' then (1 : ℝ) else 0)) := by
    intro j
    rw [sum_congr rfl fun g _ => hterm j g, ← sum_filter, filter_mem_eq_inter, univ_inter]
    refine (transport π.μ π.μ_pos (R j) (fun g => sameV π l g j) (fun g => other π l g j)
      ?_ ?_).trans ?_
    · intro g hg
      rw [hRdef, mem_filter] at hg
      exact self_mem_sameV' hg.2.2.1.1 j
    · intro g hg g' hg'
      rw [hRdef, mem_filter] at hg
      exact Eq37.sameV_eq_other hg.2.2.1.1 hg'
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun g' _ => ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (hind j g') (π.μ_pos g').le
  have hsel : ∀ g', ∑ j ∈ range Jmax,
      (if π.selected l g' ∧ Proc.leafDepth hH l g' = j + 1 then (1 : ℝ) else 0) ≤
        if π.selected l g' then 1 else 0 := by
    intro g'
    by_cases hs : π.selected l g'
    · simp only [hs, true_and, ite_true]
      rw [sum_boole]
      have : ((range Jmax).filter (fun j => Proc.leafDepth hH l g' = j + 1)).card ≤ 1 := by
        apply card_le_one.2
        intro a ha b hb
        rw [mem_filter] at ha hb
        omega
      exact_mod_cast this
    · simp [hs]
  have hXc : ∀ g', ∑ j ∈ range Jmax, (if j ∈ Xset π l g' then (1 : ℝ) else 0) ≤
      ((Xset π l g').card : ℝ) := by
    intro g'
    rw [sum_boole]
    exact_mod_cast card_le_card (fun j hj => (mem_filter.1 hj).2)
  calc ∑ g, π.μ g * ∑ j ∈ range Jmax,
        (if Rest π T dep ν κx K Eset Xset l g j then hw hH l g j else 0)
      = ∑ j ∈ range Jmax, ∑ g, π.μ g *
          (if Rest π T dep ν κx K Eset Xset l g j then hw hH l g j else 0) := by
        simp only [mul_sum]; rw [sum_comm]
    _ ≤ ∑ j ∈ range Jmax, 1 / Real.log 2 * ∑ g', π.μ g' *
          ((if π.selected l g' ∧ Proc.leafDepth hH l g' = j + 1 then (1 : ℝ) else 0) +
            (if j ∈ Xset π l g' then (1 : ℝ) else 0)) := sum_le_sum fun j _ => hj1 j
    _ = 1 / Real.log 2 * ∑ g', π.μ g' *
          (∑ j ∈ range Jmax,
            (if π.selected l g' ∧ Proc.leafDepth hH l g' = j + 1 then (1 : ℝ) else 0) +
          ∑ j ∈ range Jmax, (if j ∈ Xset π l g' then (1 : ℝ) else 0)) := by
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun g' _ => ?_
        rw [← mul_sum, ← sum_add_distrib]
    _ ≤ 1 / Real.log 2 * ∑ g', π.μ g' *
          ((if π.selected l g' then (1 : ℝ) else 0) + ((Xset π l g').card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun g' _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add (hsel g') (hXc g')) (π.μ_pos g').le

end Prop37
end Halving
