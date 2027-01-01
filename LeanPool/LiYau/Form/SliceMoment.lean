/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Propagate

/-! # Finite later heat moments of local solution slices -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

open scoped ENNReal

theorem harnack_row (hδ : 0 < δ) (L : h.HasLY d p A Λ δ)
    (hs : 0 < s) (st : s < t) (x y z : X) :
    p s x z ≤ p t y z * (t/s) ^ (A/δ) *
      Real.exp (Λ * (t-s)/δ + δ * dist x y ^ 2 / (4*(t-s))) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  have E := (K.intrinsicHeat h d m).kernel_harnack_of_LY hδ
    ((K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L) hs st x y z
  rwa [K.intrinsicHeat_pos_eq h d m hs,K.intrinsicHeat_pos_eq h d m (hs.trans st)] at E

theorem slice_moment (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (q : D.PatchWindow v S)
    (ha : a ∈ S) (hc : c ∈ S) (at' : a < t) (tc : t < c) (x : X) :
    Integrable (fun y => p (t-a) x y * v a y) μ ∧
    propagate μ p (t-a) (fun y => ENNReal.ofReal (v a y)) x =
      ENNReal.ofReal (∫ y, p (t-a) x y * v a y ∂μ) := by
  let : Nonempty X := ⟨x⟩
  have V := K.propagate_le h d m hA hΛ hδ L x q ha hc (at'.trans tc)
  obtain ⟨z,hz⟩ := V.exists
  let B := ((c-a)/(t-a)) ^ (A/δ) *
    Real.exp (Λ * ((c-a)-(t-a))/δ + δ * dist x z ^ 2 / (4*((c-a)-(t-a))))
  have ht := sub_pos.mpr at'
  have j := sub_lt_sub_right tc a
  have F : propagate μ p (t-a) (fun y => ENNReal.ofReal (v a y)) x < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (lt_of_le_of_lt hz ENNReal.ofReal_lt_top)
      (ENNReal.ofReal_lt_top (r := B)))
    have C : Continuous (p (c-a) z) :=
      (K.spatial _ (ht.trans j)).comp (continuous_const.prodMk continuous_id)
    unfold propagate
    rw [← lintegral_mul_const _ (show Measurable (fun y => ENNReal.ofReal (p (c-a) z y) *
      ENNReal.ofReal (v a y)) from C.measurable.ennreal_ofReal.mul (q.1 a ha).1.ennreal_ofReal)]
    apply lintegral_mono
    intro y
    have H := K.harnack_row h d m hδ L ht j x z y
    rw [mul_assoc] at H
    dsimp only
    rw [mul_right_comm]
    apply mul_le_mul_left
    rw [← ENNReal.ofReal_mul (K.pos _ (ht.trans j) z y).le]
    exact ENNReal.ofReal_le_ofReal H
  have N : ∀ᵐ y ∂μ, 0 ≤ p (t-a) x y * v a y :=
    (q.1 a ha).2.mono fun y hy => mul_nonneg (K.pos _ ht x y).le hy.le
  have P : propagate μ p (t-a) (fun y => ENNReal.ofReal (v a y)) x =
      ∫⁻ y, ENNReal.ofReal (p (t-a) x y * v a y) ∂μ := by
    apply lintegral_congr
    intro y
    dsimp only
    rw [ENNReal.ofReal_mul (K.pos _ ht x y).le]
  have I : Integrable (fun y => p (t-a) x y * v a y) μ :=
    ⟨(K.mem ht x).aestronglyMeasurable.mul (q.1 a ha).1.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal N).mpr (P ▸ F)⟩
  exact ⟨I,P.trans (ofReal_integral_eq_lintegral_ofReal I N).symm⟩

/-- A single reverse inequality tested at one point at a later time suffices. -/
theorem propagate_eq_of_moment (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (q : D.PatchWindow v S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bt : b < t) (tc : t < c)
    (x : X) (j : (∫ y, p (t - b) x y * v b y ∂μ) ≤ ∫ y, p (t - a) x y * v a y ∂μ) :
    propagate μ p (b-a) (fun y => ENNReal.ofReal (v a y)) =ᵐ[μ]
      fun y => ENNReal.ofReal (v b y) := by
  have E := (K.slice_moment h d m hA hΛ hδ L q ha hc (ab.trans bt) tc x).2
  rw [show t-a = t-b+(b-a) by ring,K.propagate_add h (sub_pos.mpr bt)
    (sub_pos.mpr ab) (q.1 a ha).1.ennreal_ofReal x,show t-b+(b-a) = t-a by ring] at E
  refine K.propagate_rigid h (sub_pos.mpr bt) (q.1 b hb).1.ennreal_ofReal
    (K.propagate_le h d m hA hΛ hδ L x q ha hb ab) x
    (E.trans_ne ENNReal.ofReal_ne_top) ?_
  rw [E,(K.slice_moment h d m hA hΛ hδ L q hb hc bt tc x).2]
  exact ENNReal.ofReal_le_ofReal j
end Kernel
end
end LiYau.FormData.IsDirichlet
