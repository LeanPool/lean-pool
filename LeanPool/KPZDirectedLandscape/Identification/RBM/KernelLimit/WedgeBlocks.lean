/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.WedgeEq
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.BlockData
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# NQR's approximate narrow wedges are block data converging to the sites

With `δ = √ε`: the data `X₀^{(ε)}` satisfy `KlBlocks` for the sites from right to left
(`klBlocks_wedge`), and the rows `n_i` have the scaling used by the kernel limits
(`tendsto_klWedgeRows`, `tendsto_klWedgeRows_origin`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel
open KPZFixedPoint (positiveAtZero)

/-- `δ = √ε`. -/
@[expose] noncomputable def klDelta (ε : TASEP.Positive) : ℝ := Real.sqrt ε.val

theorem klDelta_pos (ε : TASEP.Positive) : 0 < klDelta ε := Real.sqrt_pos.mpr ε.property

theorem klDelta_sq (ε : TASEP.Positive) : klDelta ε ^ 2 = ε.val :=
  Real.sq_sqrt (le_of_lt ε.property)

theorem tendsto_klDelta : Tendsto klDelta positiveAtZero (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall klDelta_pos⟩
  have h : Tendsto (fun ε : TASEP.Positive => ε.val) positiveAtZero (𝓝 0) := by
    unfold KPZFixedPoint.positiveAtZero
    exact tendsto_comap.mono_right nhdsWithin_le_nhds
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  rwa [Real.sqrt_zero] at h2

instance : positiveAtZero.IsCountablyGenerated := by
  unfold KPZFixedPoint.positiveAtZero
  infer_instance

theorem kl_inv_eq (ε : TASEP.Positive) : ε.val⁻¹ = (klDelta ε ^ 2)⁻¹ := by rw [klDelta_sq]

theorem kl_rpow_half (ε : TASEP.Positive) : ε.val ^ (-(1 / 2) : ℝ) = (klDelta ε)⁻¹ := by
  rw [Real.rpow_neg (le_of_lt ε.property), klDelta, Real.sqrt_eq_rpow]

theorem kl_rpow_three_half (ε : TASEP.Positive) (t : ℝ) :
    ε.val ^ (-(3 / 2) : ℝ) * t = t / klDelta ε ^ 3 := by
  rw [Real.rpow_neg (le_of_lt ε.property), klDelta, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (le_of_lt ε.property)]
  norm_num
  exact (div_eq_inv_mul _ _).symm

section Rounding

variable {α : Type*} {l : Filter α} {δ f g : α → ℝ}

private theorem kl_small (hδ : Tendsto δ l (𝓝 0)) {C : ℝ} (h : ∀ᶠ e in l, |f e| ≤ C) :
    Tendsto (fun e => δ e * f e) l (𝓝 0) := by
  have h0 : Tendsto (fun e => |δ e| * C) l (𝓝 0) := by simpa using hδ.abs.mul_const C
  refine squeeze_zero_norm' (h.mono fun e he => ?_) h0
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

private theorem kl_small_sq (hδ : Tendsto δ l (𝓝 0)) {C : ℝ} (h : ∀ᶠ e in l, |f e| ≤ C) :
    Tendsto (fun e => δ e ^ 2 * f e) l (𝓝 0) := by
  have := hδ.mul (kl_small hδ h)
  rw [zero_mul] at this
  exact this.congr fun e => by ring

private theorem kl_toNat_ceil {y : ℝ} (hy : 0 ≤ y) :
    y ≤ (⌈y⌉.toNat : ℝ) ∧ (⌈y⌉.toNat : ℝ) < y + 1 := by
  have h : (⌈y⌉.toNat : ℝ) = (⌈y⌉ : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Int.ceil_nonneg hy))
  rw [h]
  exact ⟨Int.le_ceil y, Int.ceil_lt_add_one y⟩

end Rounding

theorem klWedgeRow_antitone (ε : TASEP.Positive) {s s' : ℝ} (h : s' ≤ s) :
    nqrWedgeRow ε s ≤ nqrWedgeRow ε s' := by
  rw [klWedgeRow_eq, klWedgeRow_eq]
  refine Int.toNat_le_toNat (Int.ceil_mono ?_)
  have hε : 0 ≤ ε.val⁻¹ := (inv_pos.mpr ε.property).le
  have := mul_le_mul_of_nonneg_left h hε
  linarith

private theorem klWedgeRow_bounds (ε : TASEP.Positive) {s : ℝ} (hs : s ≤ 0) :
    -2 * ε.val⁻¹ * s ≤ nqrWedgeRow ε s ∧ (nqrWedgeRow ε s : ℝ) < -2 * ε.val⁻¹ * s + 1 := by
  rw [klWedgeRow_eq]
  refine kl_toNat_ceil ?_
  have := mul_nonneg (inv_pos.mpr ε.property).le (neg_nonneg.mpr hs)
  linarith

private theorem klActiveSite_eq_of {h : FiniteWedge} {ε : TASEP.Positive} {i : ℕ} {s : ℝ}
    (hs : s ∈ h.sites) (hi : nqrWedgeRow ε s ≤ i)
    (hlt : ∀ s' ∈ h.sites, s' < s → i < nqrWedgeRow ε s') : nqrWedgeActiveSite h ε i = s := by
  rw [klWedgeActiveSite_eq]
  refine IsLeast.csInf_eq ⟨⟨hs, hi⟩, fun s' hs' => ?_⟩
  by_contra hcon
  exact absurd hs'.2 (not_le.mpr (hlt s' hs'.1 (not_le.mp hcon)))

/-- The data as a function of NQR's row. -/
private noncomputable def klRowData (h : FiniteWedge) (ε : TASEP.Positive) (i : ℕ) : ℝ :=
  2 * ε.val⁻¹ * nqrWedgeActiveSite h ε i -
    ε.val ^ (-(1 / 2) : ℝ) * nqrWedgeHeight h (nqrWedgeActiveSite h ε i)

private theorem kl_height_limit (h : FiniteWedge) {s : ℝ} {O : TASEP.Positive → ℝ}
    (hO : Tendsto (fun ε => klDelta ε * (2 * ε.val⁻¹ * s - O ε)) positiveAtZero (𝓝 0)) :
    Tendsto (fun ε => klDelta ε * (2 * ε.val⁻¹ * s - ε.val ^ (-(1 / 2) : ℝ) *
      nqrWedgeHeight h s - O ε)) positiveAtZero (𝓝 (-(klSite h s).2)) := by
  have h1 := hO.add_const (-nqrWedgeHeight h s)
  rw [zero_add] at h1
  refine h1.congr fun ε => ?_
  rw [kl_rpow_half]
  linear_combination nqrWedgeHeight h s * mul_inv_cancel₀ (klDelta_pos ε).ne'

private theorem klBlocks_aux (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) (S : List ℝ) :
    ∀ (s : ℝ) (X : TASEP.Positive → ℕ → ℝ) (N : TASEP.Positive → ℕ) (O : TASEP.Positive → ℝ),
      (s :: S).Pairwise (· > ·) → (∀ s' ∈ s :: S, s' ∈ h.sites) →
      (∀ s' ∈ h.sites, s' < s → s' ∈ S) →
      (∀ ε r, 1 ≤ r → X ε r = klRowData h ε (r - 1 + nqrWedgeRow ε s)) →
      Tendsto (fun ε => klDelta ε ^ 2 * N ε) positiveAtZero atTop →
      Tendsto (fun ε => klDelta ε * (2 * ε.val⁻¹ * s - O ε)) positiveAtZero (𝓝 0) →
      KlBlocks positiveAtZero klDelta ((s :: S).map (klSite h)) X N O := by
  have hδ0 := (tendsto_nhdsWithin_iff.mp tendsto_klDelta).1
  induction S with
  | nil =>
    intro s X N O _ hmem hall hX hN hO
    refine ⟨fun ε => 2 * ε.val⁻¹ * s - ε.val ^ (-(1 / 2) : ℝ) * nqrWedgeHeight h s,
      kl_height_limit h hO, ?_⟩
    filter_upwards [hN.eventually_gt_atTop 0] with ε hε
    refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, fun r h1 _ => ?_⟩
    · rw [h0, Nat.cast_zero, mul_zero] at hε
      exact lt_irrefl _ hε
    · rw [hX ε r h1, klRowData, klActiveSite_eq_of (hmem s List.mem_cons_self)
        (Nat.le_add_left _ _) fun s' hs' hlt => absurd (hall s' hs' hlt) List.not_mem_nil]
  | cons s' S ih =>
    intro s X N O hpair hmem hall hX hN hO
    obtain ⟨hs, hpair'⟩ := List.pairwise_cons.mp hpair
    have hss : s' < s := hs s' List.mem_cons_self
    have hsm := hmem s List.mem_cons_self
    have hsm' := hmem s' (List.mem_cons_of_mem _ List.mem_cons_self)
    have hs0 : s ≤ 0 := hh ⟨s, hsm⟩
    have hs0' : s' ≤ 0 := hh ⟨s', hsm'⟩
    set m : TASEP.Positive → ℕ := fun ε => nqrWedgeRow ε s' - nqrWedgeRow ε s with hm
    have hanti (ε : TASEP.Positive) : nqrWedgeRow ε s ≤ nqrWedgeRow ε s' :=
      klWedgeRow_antitone ε hss.le
    have hmb (ε : TASEP.Positive) : |(m ε : ℝ) - 2 * ε.val⁻¹ * (s - s')| ≤ 1 := by
      have h1 := klWedgeRow_bounds ε hs0
      have h2 := klWedgeRow_bounds ε hs0'
      rw [hm, Nat.cast_sub (hanti ε), abs_le]
      constructor <;> linarith
    have hmlim : Tendsto (fun ε => klDelta ε ^ 2 * (m ε : ℝ)) positiveAtZero
        (𝓝 (2 * ((klSite h s').1 - (klSite h s).1))) := by
      have h1 := (kl_small_sq hδ0 (Eventually.of_forall hmb)).add_const (2 * (s - s'))
      rw [zero_add] at h1
      have e : 2 * ((klSite h s').1 - (klSite h s).1) = 2 * (s - s') := by
        simp only [klSite]
        ring
      rw [e]
      refine h1.congr fun ε => ?_
      rw [kl_inv_eq]
      have := (klDelta_pos ε).ne'
      field_simp
      ring
    have hmpos : 0 < 2 * ((klSite h s').1 - (klSite h s).1) := by
      simp only [klSite]
      linarith
    have hmN : ∀ᶠ ε in positiveAtZero, 1 ≤ m ε ∧ m ε ≤ N ε := by
      filter_upwards [hmlim.eventually_const_lt hmpos,
        hmlim.eventually_lt_const (lt_add_one _), hN.eventually_gt_atTop _] with ε h1 h2 h3
      have hδ2 : 0 < klDelta ε ^ 2 := pow_pos (klDelta_pos ε) 2
      constructor
      · refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
        rw [h0, Nat.cast_zero, mul_zero] at h1
        exact lt_irrefl _ h1
      · exact_mod_cast (lt_of_mul_lt_mul_left (h2.trans h3) hδ2.le).le
    refine ⟨fun ε => 2 * ε.val⁻¹ * s - ε.val ^ (-(1 / 2) : ℝ) * nqrWedgeHeight h s, m,
      kl_height_limit h hO, hmlim, ?_, ?_⟩
    · filter_upwards [hmN] with ε hε
      refine ⟨hε.1, hε.2, fun r h1 h2 => ?_⟩
      rw [hX ε r h1, klRowData, klActiveSite_eq_of hsm (Nat.le_add_left _ _) fun y hy hlt => ?_]
      have hy' : y ≤ s' := by
        rcases List.mem_cons.mp (hall y hy hlt) with rfl | hy'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpair').1 y hy').le
      have h3 := klWedgeRow_antitone ε hy'
      have h4 := hanti ε
      have h5 := hε.1
      simp only [hm] at h2 h5
      omega
    · refine ih s' _ _ _ hpair' (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        (fun y hy hlt => ?_) (fun ε r h1 => ?_) ?_ ?_
      · rcases List.mem_cons.mp (hall y hy (hlt.trans hss)) with rfl | hy'
        · exact absurd hlt (lt_irrefl _)
        · exact hy'
      · rw [hX ε _ (by omega)]
        have := hanti ε
        congr 1
        simp only [hm]
        omega
      · refine (hN.atTop_add hmlim.neg).congr' ?_
        filter_upwards [hmN] with ε hε
        rw [Nat.cast_sub hε.2]
        ring
      · have h1 := hO.add (kl_small hδ0 (Eventually.of_forall hmb))
        rw [add_zero] at h1
        exact h1.congr fun ε => by ring

/-- `Θ(x) = ε^{−3/2} t − 2ε^{−1}(x − s₀)`, the unrounded relabelled row. -/
private theorem klWedgeRows_close {k : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin k → ℝ) (i : Fin k) :
    ∀ᶠ ε in positiveAtZero, |(nqrWedgeRows h t x ε i : ℝ) -
      (t.val / klDelta ε ^ 3 - 2 * ε.val⁻¹ * (x i - nqrRightmostSite h))| ≤ 2 := by
  have hδ0 := (tendsto_nhdsWithin_iff.mp tendsto_klDelta).1
  have hs0 : nqrRightmostSite h ≤ 0 := hh ⟨_, h.sites.max'_mem h.nonempty⟩
  have hlim : Tendsto (fun ε => t.val - 2 * (x i - nqrRightmostSite h) * klDelta ε)
      positiveAtZero (𝓝 t.val) := by
    have := (hδ0.const_mul (2 * (x i - nqrRightmostSite h))).const_sub t.val
    rwa [mul_zero, sub_zero] at this
  filter_upwards [hlim.eventually_const_lt t.property] with ε hε
  have hδ := klDelta_pos ε
  have hpos : 0 < t.val / klDelta ε ^ 3 - 2 * ε.val⁻¹ * (x i - nqrRightmostSite h) := by
    have e : t.val / klDelta ε ^ 3 - 2 * ε.val⁻¹ * (x i - nqrRightmostSite h) =
        (t.val - 2 * (x i - nqrRightmostSite h) * klDelta ε) / klDelta ε ^ 3 := by
      rw [kl_inv_eq]
      field_simp
    rw [e]
    exact div_pos hε (pow_pos hδ 3)
  have hr := klWedgeRow_bounds ε hs0
  have hy : -2 * ε.val⁻¹ * nqrRightmostSite h ≤
      t.val / klDelta ε ^ 3 - 2 * ε.val⁻¹ * x i := by linarith
  have hr0 : 0 ≤ -2 * ε.val⁻¹ * nqrRightmostSite h := by
    have := mul_nonneg (inv_pos.mpr ε.property).le (neg_nonneg.mpr hs0)
    linarith
  have hc := kl_toNat_ceil (hr0.trans hy)
  have hle : nqrWedgeRow ε (nqrRightmostSite h) ≤
      (⌈t.val / klDelta ε ^ 3 - 2 * ε.val⁻¹ * x i⌉).toNat := by
    rw [klWedgeRow_eq]
    exact Int.toNat_le_toNat (Int.ceil_mono hy)
  rw [klWedgeRows_eq, kl_rpow_three_half, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
    abs_le]
  constructor <;> linarith

theorem tendsto_klWedgeRows {k : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin k → ℝ) (i : Fin k) :
    Tendsto (fun ε => klDelta ε ^ 2 * (nqrWedgeRows h t x ε i - t.val / klDelta ε ^ 3))
      positiveAtZero (𝓝 (-2 * (x i - nqrRightmostSite h))) := by
  have h1 := (kl_small_sq (tendsto_nhdsWithin_iff.mp tendsto_klDelta).1
    (klWedgeRows_close h hh t x i)).add_const (-2 * (x i - nqrRightmostSite h))
  rw [zero_add] at h1
  refine h1.congr fun ε => ?_
  have h2 := klDelta_sq ε
  have h3 : ε.val * ε.val⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ε.property)
  rw [h2]
  linear_combination (2 * (x i - nqrRightmostSite h)) * h3

theorem tendsto_klWedgeRows_origin {k : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin k → ℝ) (i : Fin k) :
    Tendsto (fun ε => klDelta ε * (2 * ε.val⁻¹ * nqrRightmostSite h -
      (-2 * (t.val / klDelta ε ^ 3) + 2 * ε.val⁻¹ * x i) - t.val / klDelta ε ^ 3 -
        nqrWedgeRows h t x ε i)) positiveAtZero (𝓝 0) := by
  have h1 := (kl_small (tendsto_nhdsWithin_iff.mp tendsto_klDelta).1
    (klWedgeRows_close h hh t x i)).neg
  rw [neg_zero] at h1
  exact h1.congr fun ε => by ring

/-- NQR's data are block data converging to the sites, for every observation row. -/
theorem klBlocks_wedge {k : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin k → ℝ) (i : Fin k) :
    KlBlocks positiveAtZero klDelta ((klSiteList h).map (klSite h)) (nqrWedgeData h)
      (fun ε => nqrWedgeRows h t x ε i) (fun ε => 2 * ε.val⁻¹ * nqrRightmostSite h) := by
  obtain ⟨S, hS⟩ := exists_klSiteList_eq h
  have hp := pairwise_klSiteList h
  rw [hS] at hp ⊢
  refine klBlocks_aux h hh S _ _ _ _ hp (fun s hs => mem_klSiteList.mp (hS ▸ hs))
    (fun s hs hlt => ?_) (fun ε r _ => klWedgeData_eq h ε r) ?_ ?_
  · have := mem_klSiteList.mpr hs
    rw [hS] at this
    rcases List.mem_cons.mp this with rfl | hs'
    · exact absurd hlt (lt_irrefl _)
    · exact hs'
  · have h1 : Tendsto (fun ε => t.val * (klDelta ε)⁻¹) positiveAtZero atTop :=
      (tendsto_inv_nhdsGT_zero.comp tendsto_klDelta).const_mul_atTop t.property
    refine (h1.atTop_add (tendsto_klWedgeRows h hh t x i)).congr fun ε => ?_
    have := (klDelta_pos ε).ne'
    field_simp
    ring
  · simp only [sub_self, mul_zero]
    exact tendsto_const_nhds

/-- The row differences: `δ²(n_j − n_i) → 2(x_i − x_j)` if `x_j < x_i`. -/
theorem tendsto_klWedgeRows_sub {k : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x : Fin k → ℝ) {i j : Fin k} (hij : x j < x i) :
    (∀ᶠ ε in positiveAtZero, nqrWedgeRows h t x ε i < nqrWedgeRows h t x ε j) ∧
      Tendsto (fun ε => klDelta ε ^ 2 *
        ((nqrWedgeRows h t x ε j - nqrWedgeRows h t x ε i : ℕ) : ℝ)) positiveAtZero
        (𝓝 (2 * (x i - x j))) := by
  have h1 := (tendsto_klWedgeRows h hh t x j).sub (tendsto_klWedgeRows h hh t x i)
  have e : -2 * (x j - nqrRightmostSite h) - -2 * (x i - nqrRightmostSite h) =
      2 * (x i - x j) := by ring
  rw [e] at h1
  have hlt : ∀ᶠ ε in positiveAtZero, nqrWedgeRows h t x ε i < nqrWedgeRows h t x ε j := by
    filter_upwards [h1.eventually_const_lt (show 0 < 2 * (x i - x j) by linarith)] with ε hε
    have hδ2 : 0 < klDelta ε ^ 2 := pow_pos (klDelta_pos ε) 2
    have h2 : 0 < klDelta ε ^ 2 *
        ((nqrWedgeRows h t x ε j : ℝ) - nqrWedgeRows h t x ε i) := hε.trans_eq (by ring)
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_right h2 hδ2.le)
  refine ⟨hlt, h1.congr' (hlt.mono fun ε hε => ?_)⟩
  beta_reduce
  rw [Nat.cast_sub hε.le]
  ring

theorem klWedgeRows_antitone {k : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin k → ℝ)
    (ε : TASEP.Positive) {i j : Fin k} (hij : x i ≤ x j) :
    nqrWedgeRows h t x ε j ≤ nqrWedgeRows h t x ε i := by
  rw [klWedgeRows_eq, klWedgeRows_eq]
  refine Nat.sub_le_sub_right (Nat.add_le_add_right (Int.toNat_le_toNat (Int.ceil_mono ?_)) 1) _
  have := mul_le_mul_of_nonneg_left hij (inv_pos.mpr ε.property).le
  linarith

end KPZIdentification.RBM.KernelLimit

end
