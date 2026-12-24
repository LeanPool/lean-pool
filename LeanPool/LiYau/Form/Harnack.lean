/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Dirichlet
public import LeanPool.LiYau.Weak.Regularity

/-! # The weak parabolic Harnack inequality for the integrated equation -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (D : FormData μ F)

/-- The earlier cylinder sampled by the weak parabolic Harnack inequality. -/
def early (s : ℝ) (z : X) (r : ℝ) := Ioo (s-3*r^2) (s-2*r^2) ×ˢ ball z r
/-- The later cylinder sampled by the weak parabolic Harnack inequality. -/
def late (s : ℝ) (z : X) (r : ℝ) := Ioo (s-r^2) s ×ˢ ball z r

/-- Definition hub(a) on solutions of the integrated equation in a neighborhood
of the closed cylinder. The time endpoints of the comparison windows are null. -/
def WeakPHI (r₀ C : ℝ) : Prop :=
  ∀ (s : ℝ) (z : X) (r : ℝ), 0 < r → r ≤ r₀ →
    ∀ {I : Set ℝ} {U : Set X} {v : ℝ → X → ℝ}, IsOpen I → IsOpen U →
    cyl s z (2*r) ⊆ I ×ˢ U → D.Weak I U v →
    (∀ᵐ q ∂(volume : Measure ℝ).prod μ, q ∈ cyl s z (2*r) → 0 ≤ v q.1 q.2) →
    ∀ᵐ q ∂((volume : Measure ℝ).prod μ).restrict (early s z r),
      ∀ᵐ p ∂((volume : Measure ℝ).prod μ).restrict (late s z r),
        v q.1 q.2 ≤ C * v p.1 p.2

variable {D} {r₀ C : ℝ} {V : Set (ℝ × X)} {x : ℝ × X}

omit [MeasurableSpace X] in
lemma windows (ho : IsOpen V) (hx : x ∈ V) (hr₀ : 0 < r₀) (k : ℝ)
    (hk : k ∈ Icc (1 / 2 : ℝ) (5 / 2)) :
    ∃ r, 0 < r ∧ r ≤ r₀ ∧ cyl (x.1+k*r^2) x.2 (2*r) ⊆ V := by
  obtain ⟨R,hR,hm,hs,_⟩ := SolClass.exists_cyl ho hr₀ hx
  refine ⟨R/8,by positivity,by linarith,?_⟩
  rintro y ⟨⟨h,h'⟩,hy⟩
  apply hs
  refine ⟨⟨?_,?_⟩,closedBall_subset_closedBall (by linarith : 2*(R/8) ≤ R) hy⟩
  · nlinarith [mul_le_mul_of_nonneg_right hk.1 (sq_nonneg R)]
  · nlinarith [mul_le_mul_of_nonneg_right hk.2 (sq_nonneg R)]

omit [MeasurableSpace X] in
omit [MeasurableSpace X] in
lemma windows_sub (s : ℝ) (z : X) {r : ℝ} (hr : 0 < r) :
    early s z r ⊆ cyl s z (2*r) ∧ late s z r ⊆ cyl s z (2*r) := by
  constructor <;> rintro y ⟨⟨h,h'⟩,hy⟩ <;>
    exact ⟨⟨by nlinarith,by nlinarith⟩,ball_subset_closedBall
      (ball_subset_ball (by linarith : r ≤ 2*r) hy)⟩

private lemma uniform_bound {Y : Type*} [MeasurableSpace Y] {m n : Measure Y}
    [NeZero n] {f g : Y → ℝ} (h : ∀ᵐ y ∂m, ∀ᵐ z ∂n, f y ≤ g z) :
    ∃ b : ℝ, ∀ᵐ y ∂m, f y ≤ b := by
  by_contra hn
  have large (k : ℕ) : ∀ᵐ z ∂n, (k : ℝ) ≤ g z := by
    by_contra hk
    apply hn
    refine ⟨k,h.mono fun y hy => le_of_not_gt fun h' => hk ?_⟩
    exact hy.mono fun z hz => h'.le.trans hz
  obtain ⟨z,hz⟩ := (ae_all_iff.mpr large).exists
  obtain ⟨k,hk⟩ := exists_nat_gt (g z)
  exact hk.not_ge (hz k)

variable [BorelSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure] {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}


lemma Weak.local_bound (hphi : D.WeakPHI r₀ C) (hr₀ : 0 < r₀) (hi : IsOpen I) (hu : IsOpen U)
    (hw : D.Weak I U u) (hp : ∀ᵐ y ∂(volume : Measure ℝ).prod μ,
    y ∈ I ×ˢ U → 0 ≤ u y.1 y.2) (hx : x ∈ I ×ˢ U) :
    ∃ V : Set (ℝ × X), IsOpen V ∧ x ∈ V ∧ V ⊆ I ×ˢ U ∧
      ∃ b : ℝ, ∀ᵐ y ∂(volume : Measure ℝ).prod μ, y ∈ V → u y.1 y.2 ∈ Icc 0 b := by
  obtain ⟨r,hr,hm,hs⟩ := windows (hi.prod hu) hx hr₀ (5/2) (by constructor <;> norm_num)
  let s := x.1+5/2*r^2
  let m := (volume : Measure ℝ).prod μ
  have hl : IsOpen (late s x.2 r) := isOpen_Ioo.prod isOpen_ball
  have he : IsOpen (early s x.2 r) := isOpen_Ioo.prod isOpen_ball
  have hn : (late s x.2 r).Nonempty :=
    ⟨(s-r^2/2,x.2),⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,mem_ball_self hr⟩
  have : NeZero (m.restrict (late s x.2 r)) :=
    ⟨mt Measure.restrict_eq_zero.mp (hl.measure_pos m hn).ne'⟩
  obtain ⟨b,hb⟩ := uniform_bound (f := fun y : ℝ × X => u y.1 y.2)
    (g := fun y => C*u y.1 y.2) (hphi s x.2 r hr hm hi hu hs hw
      (hp.mono fun y hy h => hy (hs h)))
  have sub := (windows_sub s x.2 hr).1.trans hs
  refine ⟨_,he,⟨⟨by unfold s; nlinarith,by unfold s; nlinarith⟩,mem_ball_self hr⟩,sub,b,?_⟩
  filter_upwards [hp,(ae_restrict_iff' he.measurableSet).mp hb] with y hy hy' h
  exact ⟨hy (sub h),hy' h⟩

end LiYau.FormData
