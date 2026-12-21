/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutError
public import LeanPool.LiYau.Form.CutWindow

/-! # The truncated moment inequality at three good times -/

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

open Real
variable {M κ N J r : ℝ} {χ g : X → ℝ} {z : X}

theorem cut_moment (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (q : D.PatchWindow v S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bt : b < t) (tc : t < c)
    (k : 0 < κ) (n : 0 < N) (j : 0 < J)
    (lo : ∀ s ∈ Icc a b, ∀ x : X,
      J * exp (-κ * dist x z ^ 2) ≤ ∫ y in ball z 1, p (c-s) y x ∂μ)
    (up : ∀ s ∈ Icc a b, ∀ᵐ y ∂μ, p (t-s) z y + 2 * √(h.localGamma d (p (t-s) z) y) ≤
      N * exp (-(κ+1)*dist y z ^ 2))
    (hr : 0 < r) (hm : 0 < M) (Q : h.SpatialCut d z r M χ g) :
    (∫ y, χ y * p (t-b) z y * v b y ∂μ) - (∫ y, χ y * p (t-a) z y * v a y ∂μ) ≤
      M*N*2/J * exp (-(r^2)) * (∫ y in ball z 1, v c y ∂μ) * (b-a) := by
  obtain ⟨B,e⟩ := Q.multiplier h d
  let P := fun s => B (K.row (t-s) z)
  have ep (s : ℝ) (hs : s < t) : ⇑(P s) =ᵐ[μ] fun y => χ y * p (t-s) z y := by
    filter_upwards [e (K.row (t-s) z),K.row_ae (sub_pos.mpr hs) z] with y hy hy'
    exact hy.trans (congrArg (χ y * ·) hy')
  have ei (s : ℝ) (hs : s < t) : (∫ y, χ y * p (t-s) z y * v s y ∂μ) =
      ∫ y, P s y * v s y ∂μ := by
    exact integral_congr_ae ((ep s hs).symm.mul (EventuallyEq.refl _ _))
  have i : MeasurableSet (ball z 1) := measurableSet_ball
  have b₀ := h.intrinsic_ball_finite d m z 1
  let u := indicatorConstLp 2 i b₀.ne (1:ℝ)
  have eu : ⇑u =ᵐ[μ] (ball z 1).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have ec : (∫ y in ball z 1, v c y ∂μ) = ∫ y, u y * v c y ∂μ := by
    rw [← integral_indicator i]
    apply integral_congr_ae
    filter_upwards [eu] with y hy
    by_cases h : y ∈ ball z 1 <;> simp [hy,h]
  obtain ⟨R,hR⟩ := Q.compact.isBounded.subset_ball z
  let ε := J/2 * exp (-κ * R^2)
  have pε : 0 < ε := by unfold ε; positivity
  obtain ⟨H,hH,w,W⟩ := K.tight_indicator h d m hA hΛ hδ L
    (sub_pos.mpr (ab.trans (bt.trans tc))) z isBounded_ball i b₀ ε pε
  rw [ei b bt,ei a (ab.trans bt),ec]
  refine q.backward (h := h) ha hb hc ab (bt.trans tc) (hH.union Q.compact)
    (P := P) ?_ ?_ ?_ pε.le ?_ (by positivity) ?_
  · intro s hs
    filter_upwards [ep s (hs.2.trans_lt bt)] with x hx hx'
    rw [hx,image_eq_zero_of_notMem_tsupport (mt (Or.inr) hx'),zero_mul]
  · filter_upwards [eu] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  · filter_upwards [eu] with x hx hx'
    rw [hx,indicator_of_notMem (fun hy => hx' (Or.inl (w hy)))]
  · intro s hs
    exact (W s hs).mono fun _ hx hx' => hx (fun hy => hx' (Or.inl hy))
  intro U o m' f F s hs
  obtain ⟨w,ew,dw⟩ := K.cut_derivative h d Q (K.rowBound_LY h d m hδ L)
    e F (subset_union_right.trans m') (Icc_subset_Icc_right (bt.trans tc).le hs)
    (hs.2.trans_lt bt) z
  refine ⟨w,Q.error h d hr hm k n j hR pε.le le_rfl
    (fun x => (K.pos _ (sub_pos.mpr (hs.2.trans_lt bt)) z x).le) ?_ (up s hs) ew,dw⟩
  filter_upwards [K.heat_indicator h i b₀ (sub_pos.mpr (hs.2.trans_lt (bt.trans tc)))] with x hx
  exact (lo s hs x).trans_eq hx.symm
end Kernel
end
end LiYau.FormData.IsDirichlet
