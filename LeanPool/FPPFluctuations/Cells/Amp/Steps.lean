/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.IsOs
import LeanPool.FPPFluctuations.Cells.Amp.Geometry
import LeanPool.FPPFluctuations.Cells.Amp.Locality
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Bounds
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.Chain
import Mathlib.Tactic.Positivity

/-! # Step costs for the amplified moment -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set
open FPPFluctuations.Strip
open scoped ENNReal

namespace FPPFluctuations.Cells

private theorem amp_vseg_nonempty (t y w : ℝ) (hw : 0 ≤ w) :
    (vseg t y w).Nonempty := by
  refine ⟨pt t y, rfl, ?_⟩
  simp [pt, trv, Pt.tr, Pt.mk, show 0 ≤ w / 2 by positivity]

private theorem amp_cell_profile_eq {m M B R a t w Q : ℝ} (X : Setting 1) (hm : 0 < m)
    (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hB : 0 ≤ B)
    (hR : R = (M * (B + 2) + 1) / m + 3) (ha : 1 ≤ a)
    (hw : 0 ≤ w) (hwa : w ≤ a) (hwQ : w ^ 2 = a * Q)
    (ω : X.Ω) {f : Pt 1 × Pt 1 → ℝ} (hf : Continuous f)
    (hfslab : ∀ x ∈ (ampSlab R a t).set, ∀ y ∈ (ampSlab R a t).set,
      f (x, y) = X.slabTime M (ampSlab R a t) ω x y)
    (j k : ℤ) (hshort : |((k - j : ℤ) : ℝ)| * w ≤ B * a) :
    let I := vseg t (j * w) w
    let J := vseg (t + a) (k * w) w
    ampProfile I J f = cellDev X I J ω ∧
      ∀ x ∈ I, ∀ y ∈ J, |X.passTime ω x y - dist x y| ≤ ampProfile I J f := by
  dsimp only
  let I := vseg t (j * w) w
  let J := vseg (t + a) (k * w) w
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hM : 0 < M := hm.trans_le ((hρ ω 0).1.trans (hρ ω 0).2)
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRa : 0 ≤ R * a := mul_nonneg hR0 ha0.le
  have he (x : I) (y : J) : f (x, y) = X.passTime ω x y := by
    have hx : Pt.lon x.val = t := x.property.1
    have hy : Pt.lon y.val = t + a := y.property.1
    rw [hfslab x (by rw [amp_slab_set]; exact ⟨by linarith, by linarith⟩)
      y (by rw [amp_slab_set]; exact ⟨by linarith, by linarith⟩)]
    exact amp_slabTime_eq X hm hρ hB hR ha ω hx hy
      (amp_cell_dist_short ha0 hw hwa hB hwQ x.property y.property hshort).1
  have hb : ∀ (x : I) (y : J),
      |f (x, y) - dist x.val y.val| ≤ (M + 1) * ((B + 2) * a) := by
    intro x y
    have ht := Infra.TimeConstant.passage_bounds hm.le (hρ ω) x.val y.val
    change m * dist x.val y.val ≤ X.passTime ω x y ∧
      X.passTime ω x y ≤ M * dist x.val y.val at ht
    have h1 : 0 ≤ X.passTime ω x y := (mul_nonneg hm.le dist_nonneg).trans ht.1
    rw [he, abs_sub_le_iff]
    have hd := (amp_cell_dist_short ha0 hw hwa hB hwQ x.property y.property hshort).1
    rw [dist_comm] at hd
    have h2 := mul_le_mul_of_nonneg_left hd hM.le
    have h3 : 0 ≤ (B + 2) * a := by positivity
    constructor <;> nlinarith only [h1, ht.2, dist_nonneg (x := x.val) (y := y.val), hd, h2, h3]
  have : Nonempty I := (amp_vseg_nonempty _ _ _ hw).to_subtype
  have : Nonempty J := (amp_vseg_nonempty _ _ _ hw).to_subtype
  rw [amp_profile_eq I J hf ⟨_, by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hb x y⟩]
  simp_rw [he]
  refine ⟨rfl, ?_⟩
  intro x hx y hy
  have hb' (x : I) (y : J) : |X.passTime ω x y - dist x.val y.val| ≤ (M + 1) * ((B + 2) * a) := by
    simpa only [he] using hb x y
  have hby (x : I) : BddAbove (range fun y : J => |X.passTime ω x y - dist x.val y.val|) :=
    ⟨_, by rintro _ ⟨y, rfl⟩; exact hb' x y⟩
  have hbx : BddAbove (range fun x : I => ⨆ y : J, |X.passTime ω x y - dist x.val y.val|) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact ciSup_le (hb' x)⟩
  exact (le_ciSup (hby ⟨x, hx⟩) (⟨y, hy⟩ : J)).trans (le_ciSup hbx (⟨x, hx⟩ : I))

private theorem amp_step_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C Q η : ℝ} {b : ℕ} (hC : 0 < C) (hQ : 0 < Q) (hη : 0 ≤ η)
    (hηC : (b : ℝ) * η * C ≤ 1) {Z : Ω → ℝ} (hZ : Cited.IsOs P 1 (C * Q) Z) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((b : ℝ) * (η * Z ω / Q))) ∂P ≤ 2 := by
  refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hZ.2
  rw [Real.rpow_one]
  rw [le_div_iff₀ (mul_pos hC hQ)]
  have he : (b : ℝ) * (η * Z ω / Q) * (C * Q) = ((b : ℝ) * η * C) * Z ω := by
    field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hηC (le_max_right (Z ω) 0))

/-- The short-step profiles are measurable functions of the slab versions. Steep steps
have zero random error. The same row of functions handles both signs of the point error. -/
theorem amp_exists_step_errors {m M R a w Q C η : ℝ} (X : Setting 1) (hm : 0 < m)
    (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hR : R = (M * (4 + 4 / m + 2) + 1) / m + 3)
    {n b : ℕ} (hb : 0 < b) (hbR : 2 * R + 1 < (b : ℝ))
    (ha : 1 ≤ a) (hQ : 0 < Q) (hw : 0 < w) (hQa : Q ≤ w) (hwa : w ≤ a)
    (hwQ : w ^ 2 = a * Q) (hC : 0 < C) (hη : 0 < η) (hηC : (b : ℝ) * η * C ≤ 1)
    (hcell : ∀ (t : ℝ) (j k : ℤ), |((k - j : ℤ) : ℝ)| * w ≤ (4 + 4 / m) * a →
      Cited.IsOs X.P 1 (C * Q) (cellDev X (vseg t (j * w) w) (vseg (t + a) (k * w) w))) :
    let B := 4 + 4 / m
    let p := min (m / 4) (1 / (B + 3))
    ∃ (color : Fin n → Fin b) (Z : Fin n → ℤ → ℤ → X.Ω → ℝ),
      (∀ i j k, Measurable (Z i j k)) ∧
      (∀ (j k : Fin n → ℤ) (r : Fin b),
        iIndepFun (fun i : {i // color i = r} => Z i.val (j i.val) (k i.val)) X.P) ∧
      (∀ i j k, ∫⁻ ω, ENNReal.ofReal (Real.exp ((b : ℝ) * (η * Z i j k ω / Q))) ∂X.P ≤ 2) ∧
      ∀ᵐ ω ∂X.P, (∀ (i : Fin n) (j k : ℤ) (x y : Pt 1),
          x ∈ vseg ((i : ℝ) * a) (j * w) w → y ∈ vseg ((i : ℝ) * a + a) (k * w) w →
          a + p * Q * |((k - j : ℤ) : ℝ)| - 2 / (B + 3) * Q - Z i j k ω ≤ X.passTime ω x y) ∧
        ∀ i : Fin n, X.passTime ω (((i : ℝ) * a) • e₁) ((((i : ℝ) * a) + a) • e₁) ≤
          a + Z i 0 0 ω := by
  dsimp only
  let B : ℝ := 4 + 4 / m
  let p : ℝ := min (m / 4) (1 / (B + 3))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨color, V, hVm, hVc, hVi, hVae⟩ :=
    amp_exists_slab_versions X (fun ω x => (hρ ω x).2) (n := n) hb ha0 hbR
  let F (i : Fin n) (j k : ℤ) (f : Pt 1 × Pt 1 → ℝ) :=
    if |((k - j : ℤ) : ℝ)| * w ≤ B * a then
      ampProfile (vseg ((i : ℝ) * a) (j * w) w) (vseg ((i : ℝ) * a + a) (k * w) w) f
    else 0
  have hFm (i : Fin n) (j k : ℤ) : Measurable (F i j k) := by
    unfold F
    split_ifs
    · exact amp_measurable_profile _ _
    · exact measurable_const
  let Z (i : Fin n) (j k : ℤ) (ω : X.Ω) := F i j k (V i ω)
  have hshort (ω : X.Ω) (hω : ∀ i : Fin n, ∀ x ∈ (ampSlab R a ((i : ℝ) * a)).set,
      ∀ y ∈ (ampSlab R a ((i : ℝ) * a)).set,
        V i ω (x, y) = X.slabTime M (ampSlab R a ((i : ℝ) * a)) ω x y)
      (i : Fin n) (j k : ℤ) (hs : |((k - j : ℤ) : ℝ)| * w ≤ B * a) :
      let I := vseg ((i : ℝ) * a) (j * w) w
      let J := vseg ((i : ℝ) * a + a) (k * w) w
      Z i j k ω = cellDev X I J ω ∧
        ∀ x ∈ I, ∀ y ∈ J, |X.passTime ω x y - dist x y| ≤ Z i j k ω := by
    simpa only [Z, F, hs, ↓reduceIte] using
      amp_cell_profile_eq X hm hρ hB hR ha hw.le hwa hwQ ω (hVc i ω) (hω i) j k hs
  refine ⟨color, Z, fun i j k => (hFm i j k).comp (hVm i), ?_, ?_, ?_⟩
  · intro j k r
    exact (hVi r).comp (fun i => F i.val (j i.val) (k i.val)) (fun i => hFm i.val _ _)
  · intro i j k
    by_cases hs : |((k - j : ℤ) : ℝ)| * w ≤ B * a
    · refine (lintegral_congr_ae (hVae.mono fun ω hω => ?_)).trans_le
        (amp_step_moment hC hQ hη.le hηC (hcell ((i : ℝ) * a) j k hs))
      rw [(hshort ω hω i j k hs).1]
    · simp only [Z, F, hs, ↓reduceIte, mul_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one,
        lintegral_const, measure_univ, mul_one]
      norm_num
  · filter_upwards [hVae] with ω hω
    constructor
    · intro i j k x y hx hy
      change a + p * Q * |((k - j : ℤ) : ℝ)| - 2 / (B + 3) * Q - Z i j k ω ≤ _
      by_cases hs : |((k - j : ℤ) : ℝ)| * w ≤ B * a
      · have hd := (amp_cell_dist_short ha0 hw.le hwa hB hwQ hx hy hs).2
        rw [dist_comm] at hd
        have hZ := (hshort ω hω i j k hs).2 x hx y hy
        have hp := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right (m / 4) (1 / (B + 3))) hQ.le)
          (abs_nonneg (((k - j : ℤ) : ℝ)))
        change p * Q * _ ≤ _ at hp
        have herr : -Z i j k ω ≤ X.passTime ω x y - dist x y :=
          (neg_le_neg hZ).trans (neg_abs_le _)
        have he : Q / (B + 3) * (|((k - j : ℤ) : ℝ)| - 2) =
            1 / (B + 3) * Q * |((k - j : ℤ) : ℝ)| - 2 / (B + 3) * Q := by ring
        rw [he] at hd
        linarith only [hd, hp, herr]
      · have hsteep := amp_passTime_ge_of_steep X hm hρ ω ha0 hwa hQa hx hy (lt_of_not_ge hs)
        have hp := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left (m / 4) (1 / (B + 3))) hQ.le)
          (abs_nonneg (((k - j : ℤ) : ℝ)))
        change p * Q * _ ≤ _ at hp
        simp only [Z, F, hs, ↓reduceIte, sub_zero]
        nlinarith only [hsteep, hp, show 0 ≤ 2 / (B + 3) * Q by positivity]
    · intro i
      have hs : |(((0 : ℤ) - 0 : ℤ) : ℝ)| * w ≤ B * a := by
        simpa only [sub_zero, Int.cast_zero, abs_zero, zero_mul] using mul_nonneg hB ha0.le
      have hx := amp_axis_mem ((i : ℝ) * a) w hw.le
      have hy := amp_axis_mem ((i : ℝ) * a + a) w hw.le
      have h := (hshort ω hω i 0 0 hs).2 _ (by simpa only [Int.cast_zero, zero_mul] using hx)
        _ (by simpa only [Int.cast_zero, zero_mul] using hy)
      rw [amp_axis_step_dist _ _ ha0.le] at h
      linarith only [(le_abs_self _).trans h]

end FPPFluctuations.Cells
