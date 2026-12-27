/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Normed.Affine.Convex
public import LeanPool.MandelbrotLocalConnectivity.PtD
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import LeanPool.MandelbrotLocalConnectivity.RdC
public import LeanPool.MandelbrotLocalConnectivity.RdI

/-! # Uniform constants (package B11), III: the lift of the map between two pieces

* `thick`: the curves `|w| = 1` have a definite distance from the ends; `near_core`, `near_end`;
* `lift_step`: the lift `T` moves points at distance `≤ c₀` to points at distance `≤ log 3`, with
  `c₀` the same for all pairs; in the ends `T` is holomorphic, elsewhere it is a section of the
  covering after a Lipschitz map;
* `lift_bound`: `dd 0 u ≤ C` gives `dd 0 (T u) ≤ C'`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.PBw MLC.Cusp MLC.ArmLoop

variable {k : ℕ} {r R : ℝ} {O O' : Set ℂ} {φ ψ : Fin (k + 1) → ℂ → ℂ} {ρ δ δ' : ℝ}

/-- a definite neighbourhood of the curves is in the collars -/
def Tk (ρ δ : ℝ) (φ : Fin (k + 1) → ℂ → ℂ) : Prop :=
  ∀ i w, ‖w‖ = 1 → ball (φ i w) δ ⊆ φ i '' {w | 1 / ρ < ‖w‖ ∧ ‖w‖ < ρ}

lemma thick {ρ₂ c : ℝ} (h : Pie r R O φ) (hρ : 1 < ρ) (hρr : ρ < r) (h2 : 1 < ρ₂)
    (hl : ∀ i w, 1 / ρ₂ ≤ ‖w‖ → ‖w‖ ≤ ρ₂ → c ≤ ‖deriv (φ i) w‖) :
    Tk ρ ((1 - 1 / ρ) * c / 4) φ := by
  intro i w hw
  have f := rad_facts hρ hρr
  have hs : ball w (1 - 1 / ρ) ⊆ {w | 1 / ρ < ‖w‖ ∧ ‖w‖ < ρ} := fun x hx =>
    by
    rw [mem_ball, dist_eq_norm] at hx
    have h1 := norm_sub_norm_le w x
    have h3 := norm_sub_norm_le x w
    rw [norm_sub_rev] at h1
    have h4 : 2 - 1 / ρ ≤ ρ := by
      have h5 : 0 < ρ := by linarith
      have : ρ - (2 - 1 / ρ) = (ρ - 1) ^ 2 / ρ := by field_simp; ring
      have : 0 ≤ (ρ - 1) ^ 2 / ρ := by positivity
      linarith
    exact ⟨by linarith, by linarith⟩
  have hs' : ball w (1 - 1 / ρ) ⊆ Cr r := fun x hx =>
    ⟨f.2.2.1.trans (hs hx).1, (hs hx).2.trans hρr⟩
  refine
    (ball_subset_ball ?_).trans
      ((koebe.quarter (sub_pos.2 f.2.2.2.1) ((h.holo i).mono hs')
            ((h.inj i).mono hs')).trans
        (image_mono hs))
  have :=
    hl i w (by rw [hw, div_le_one (by linarith)]; exact h2.le) (by rw [hw]; exact h2.le)
  have := sub_pos.2 f.2.2.2.1
  gcongr

lemma near_core (h : Pie r R O φ) (hρ : 1 < ρ) (hρr : ρ < r) (hT : Tk ρ δ φ) {z : ℂ}
    (hz : z ∈ O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1}) : ball z δ ⊆ Wt r O φ (1 / ρ) :=
  by
  have f := rad_facts hρ hρr
  have hr := f.2.2.2.2
  have col : ∀ i w, ‖w‖ = 1 → ball (φ i w) δ ⊆ Wt r O φ (1 / ρ) := fun i w hw x hx =>
    by
    obtain ⟨w', hw', rfl⟩ := hT i w hw hx
    exact (mem_Wt h (by linarith) ⟨f.2.2.1.trans hw'.1, hw'.2.trans hρr⟩).2 hw'.1
  intro x hx
  by_cases h1 : ∃ y ∈ segment ℝ z x, y ∈ ⋃ i, φ i '' sphere 0 1
  · obtain ⟨y, hy, h2⟩ := h1
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h2
    refine col i w (mem_sphere_zero_iff_norm.1 hw) ?_
    have h3 := dist_add_dist_of_mem_segment hy
    rw [mem_ball] at hx ⊢
    rw [dist_comm x z] at hx
    rw [dist_comm]
    linarith [dist_nonneg (x := z) (y := φ i w)]
  · push Not at h1
    have hz1 : z ∈ Wt r O φ 1 :=
      ⟨hz.1, fun h2 => by
        obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h2
        refine h1 _ (left_mem_segment ℝ _ _) (mem_iUnion.2 ⟨i, w, ?_, rfl⟩)
        rw [mem_sphere_zero_iff_norm]
        by_contra h3
        exact hz.2 (mem_iUnion.2 ⟨i, w, ⟨hw.1, lt_of_le_of_ne hw.2 h3⟩, rfl⟩)⟩
    have h2 :=
      (convex_segment (𝕜 := ℝ) z x).isPreconnected.subset_of_closure_inter_subset
        (Wt_open h hr) ⟨z, left_mem_segment ℝ _ _, hz1⟩ fun y hy =>
        (Wt_closure h hr (by linarith) le_rfl hy.1).resolve_right (h1 y hy.2)
    have h3 := h2 (right_mem_segment ℝ z x)
    refine ⟨h3.1, fun h4 => h3.2 ?_⟩
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h4
    exact mem_iUnion.2 ⟨i, w, ⟨hw.1, hw.2.trans f.2.2.2.1.le⟩, e⟩

lemma near_end (h : Pie r R O φ) (hρ : 1 < ρ) (hρr : ρ < r) (hT : Tk ρ δ φ) {S : Set ℂ}
    (hS : IsPreconnected S) (hSO : S ⊆ O) {z : ℂ} (hz : z ∈ S) (hSb : S ⊆ ball z (δ / 2))
    {i : Fin (k + 1)} (hi : z ∈ φ i '' En r 1) : S ⊆ φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < ρ} :=
  by
  have f := rad_facts hρ hρr
  have hr := f.2.2.2.2
  by_cases h1 : ∃ y ∈ S, y ∈ φ i '' sphere 0 1
  · obtain ⟨_, hy, w, hw, rfl⟩ := h1
    intro x hx
    have h2 := hSb hx; have h3 := hSb hy
    rw [mem_ball] at h2 h3
    obtain ⟨w', hw', e⟩ := hT i w (mem_sphere_zero_iff_norm.1 hw) (show x ∈ ball (φ i w) δ by
          rw [mem_ball]
          linarith [dist_triangle_right x (φ i w) z])
    exact ⟨w', ⟨f.2.2.1.trans hw'.1, hw'.2⟩, e⟩
  · push Not at h1
    have hs : ∀ x ∈ S, x ∈ φ i '' En r 1 → x ∈ φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1} :=
      by
      rintro _ hx ⟨w, hw, rfl⟩
      exact
        ⟨w,
          ⟨hw.1,
            lt_of_le_of_ne hw.2 fun h3 => h1 _ hx ⟨w, mem_sphere_zero_iff_norm.2 h3, rfl⟩⟩,
          rfl⟩
    have ho : IsOpen (φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1}) :=
      h.img_open i
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
        fun w hw => ⟨hw.1, hw.2.trans hr⟩
    refine
      (hS.subset_of_closure_inter_subset ho ⟨z, hz, hs z hz hi⟩ fun x hx =>
            hs x hx.2
              (h.relcl i hr (hSO hx.2)
                (closure_mono
                  (image_mono
                    (show {w : ℂ | 1 / r < ‖w‖ ∧ ‖w‖ < 1} ⊆ En r 1 from fun w hw =>
                      ⟨hw.1, hw.2.le⟩))
                  hx.1))).trans
        (image_mono fun w hw => ⟨hw.1, hw.2.trans hρ⟩)

/-- the step -/
theorem lift_step {p p' T : ℂ → ℂ} {D : ℂ ≃ₜ ℂ} (h : Pie r R O φ) (h' : Pie r R O' ψ)
    (hρ : 1 < ρ) (hρr : ρ < r) (hD : Hm ρ φ ψ D) (hT : Tk ρ δ φ) (hT' : Tk ρ δ' ψ)
    (hδ : 0 < δ) (hδ' : 0 < δ') (hp : Univ O p) (hp' : Univ O' p')
    (hL : Lft (ball 0 1) (ball 0 1) p p' (gl r φ ψ D) T) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hκ2 : 8 * R * κ ≤ min δ δ') {y η : ℂ} (hy : ‖y‖ < 1) (hη : ‖η‖ ≤ κ / 2) :
    dd (T y) (T (mob y η)) ≤ Real.log 3 :=
  by
  have f := rad_facts hρ hρr
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hbb : ball (0 : ℂ) κ ⊆ ball 0 1 := ball_subset_ball hκ1
  have hη1 : η ∈ ball (0 : ℂ) κ := by rw [mem_ball_zero_iff]; linarith
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  have md := differentiableOn_mob hy
  have mm := mapsTo_mob hy
  have osc : ∀ ζ ∈ ball (0 : ℂ) κ, ‖p (mob y ζ) - p y‖ ≤ 2 * R * ‖ζ‖ := fun ζ hζ =>
    by
    have :=
      Near.osc (g := fun ζ => p (mob y ζ)) (a := 0) (ρ := 1) (C := R) (hp.diff.comp md mm)
        (fun w hw => (mem_ball_zero_iff.1 (h.opn.2.2 (hp.maps (mm hw)))).le) (hbb hζ)
    simpa [mob_zero] using this
  have hR : 0 < R :=
    (norm_nonneg _).trans_lt
      (mem_ball_zero_iff.1 (h.opn.2.2 (hp.maps (mem_ball_zero_iff.2 hy))))
  have osc2 : ∀ ζ ∈ ball (0 : ℂ) κ, ‖p (mob y ζ) - p y‖ < min δ δ' / 4 := fun ζ hζ =>
    by
    have h1 := mem_ball_zero_iff.1 hζ
    have h2 : 2 * R * ‖ζ‖ < 2 * R * κ := by gcongr
    linarith [osc ζ hζ]
  have d1 := min_le_left δ δ'
  have d2 := min_le_right δ δ'
  have hc : ContinuousOn (fun ζ => p (mob y ζ)) (ball 0 κ) :=
    (hp.diff.comp md mm).continuousOn.mono hbb
  have hTc : ContinuousOn (fun ζ => T (mob y ζ)) (ball 0 κ) :=
    (hL.cont.comp md.continuousOn mm).mono hbb
  have hdd :
    ∀ {F : ℂ → ℂ},
      DifferentiableOn ℂ F (ball 0 1) →
        MapsTo F (ball 0 1) (ball 0 1) →
          ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 2 → dd (F 0) (F ζ) ≤ Real.log 3 :=
    fun h1 h2 ζ hζ => (dd_map h1 h2 (by simp) (by linarith)).trans (Pt.dd_zero_le hζ)
  have hO : ∀ ζ ∈ ball (0 : ℂ) κ, p (mob y ζ) ∈ O := fun ζ hζ => hp.maps (mm (hbb hζ))
  by_cases hA : ∃ i, p y ∈ φ i '' En r 1
  · obtain ⟨i, hi⟩ := hA
    have hS :=
      near_end h hρ hρr hT ((convex_ball (0 : ℂ) κ).isPreconnected.image _ hc)
        (by rintro _ ⟨ζ, hζ, rfl⟩; exact hO ζ hζ) (z := p y)
        ⟨0, h01, by simp only [mob_zero]⟩
        (by rintro _ ⟨ζ, hζ, rfl⟩; rw [mem_ball, dist_eq_norm]; linarith [osc2 ζ hζ]) hi
    have ho : IsOpen (φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < ρ}) :=
      h.img_open i
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
        fun w hw => ⟨hw.1, hw.2.trans hρr⟩
    have hdT : DifferentiableOn ℂ (fun ζ => T (mob y ζ)) (ball 0 κ) := fun ζ hζ =>
      by
      have hn := isOpen_ball.mem_nhds hζ
      have hm := hL.maps (mm (hbb hζ))
      refine
        (Str.lift_diff (P := p') (τ := fun ζ => T (mob y ζ)) ?_ (hp'.deriv_ne _ hm)
            (hTc.continuousAt hn) ?_).differentiableWithinAt
      · filter_upwards [isOpen_ball.mem_nhds hm] with v hv using
          hp'.diff.differentiableAt (isOpen_ball.mem_nhds hv)
      · have h1 : DifferentiableAt ℂ (fun ζ => gl r φ ψ D (p (mob y ζ))) ζ :=
          DifferentiableAt.comp (g := gl r φ ψ D) (f := fun ζ => p (mob y ζ)) ζ
            ((gl_hol h h' hρ hρr hD i).differentiableAt
              (ho.mem_nhds (hS (mem_image_of_mem _ hζ))))
            (((hp.diff.comp md mm).mono hbb).differentiableAt hn)
        exact
          h1.congr_of_eventuallyEq
            (by filter_upwards [hn] with v hv using hL.eq _ (mm (hbb hv)))
    have hsc : ∀ ζ ∈ ball (0 : ℂ) 1, (κ : ℂ) * ζ ∈ ball (0 : ℂ) κ := fun ζ hζ =>
      by
      rw [mem_ball_zero_iff] at hζ ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg hκ.le]; nlinarith
    have :=
      hdd (F := fun ζ => T (mob y (κ * ζ))) (hdT.comp (by fun_prop) hsc)
        (fun ζ hζ => hL.maps (mm (hbb (hsc ζ hζ)))) (η / κ)
        (by rw [norm_div, norm_real, Real.norm_of_nonneg hκ.le, div_le_iff₀ hκ]; linarith)
    simpa only [mul_zero, mob_zero, mul_div_cancel₀ _ hκc] using this
  · have hz : p y ∈ O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1} :=
      ⟨hp.maps (mem_ball_zero_iff.2 hy), fun h1 =>
        by
        obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h1
        exact hA ⟨i, w, ⟨hw.1, hw.2.le⟩, e⟩⟩
    have hW := near_core h hρ hρr hT hz
    have hzW := hW (mem_ball_self hδ)
    have hz' : D (p y) ∈ O' \ ⋃ i, ψ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1} :=
      by
      have h1 := trunc h h' hρ hρr hD (mem_image_of_mem _ hzW)
      refine ⟨h1.1, fun h2 => ?_⟩
      obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h2
      have h3 :=
        (mem_Wt h' (by linarith) ⟨hw.1, hw.2.trans f.2.2.2.2⟩).1 (by rw [e]; exact h1)
      rw [← hD.eq i w h3.le (by linarith [hw.2])] at e
      exact hz.2 (mem_iUnion.2 ⟨i, w, hw, D.injective e⟩)
    have hb' : ball (D (p y)) δ' ⊆ O' :=
      (near_core h' hρ hρr hT' hz').trans fun x hx => hx.1
    have hTy : T y ∈ ball (0 : ℂ) 1 := hL.maps (mem_ball_zero_iff.2 hy)
    have e0 : p' (T y) = D (p y) := by
      rw [hL.eq y (mem_ball_zero_iff.2 hy), gl_Wt h hρ hρr hD hzW]
    obtain ⟨s, s1, s2, s3, s4⟩ :=
      hp'.disk_section hδ' hb' (mem_ball_zero_iff.1 hTy)
        (by rw [e0]; exact mem_ball_self hδ')
    rw [e0] at s4
    have hDb : ∀ ζ ∈ ball (0 : ℂ) κ, dist (D (p (mob y ζ))) (D (p y)) ≤ δ' / 2 :=
      fun ζ hζ => by
      have h1 := hD.up (p (mob y ζ)) (p y)
      rw [dist_eq_norm (p (mob y ζ))] at h1
      linarith [osc2 ζ hζ]
    have hDb' : ∀ ζ ∈ ball (0 : ℂ) κ, D (p (mob y ζ)) ∈ ball (D (p y)) δ' := fun ζ hζ => by
      rw [mem_ball]; linarith [hDb ζ hζ]
    have heq :=
      (cv_univ hp').uniq (convex_ball (0 : ℂ) κ).isPreconnected hTc (g := fun ζ =>
        s (D (p (mob y ζ)))) (s1.continuousOn.comp (D.continuous.comp_continuousOn hc) hDb')
        (fun ζ hζ => hL.maps (mm (hbb hζ)))
        (fun ζ hζ =>
          by
          rw [hL.eq _ (mm (hbb hζ)), s3 _ (hDb' ζ hζ), gl_Wt h hρ hρr hD (hW ?_)]
          rw [mem_ball, dist_eq_norm]; linarith [osc2 ζ hζ])
        h01 (by simp only [mob_zero]; exact s4.symm) η hη1
    have hsc : ∀ ζ ∈ ball (0 : ℂ) 1, D (p y) + δ' * ζ ∈ ball (D (p y)) δ' := fun ζ hζ =>
      by
      rw [mem_ball_zero_iff] at hζ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg hδ'.le];
      nlinarith
    have hδc : (δ' : ℂ) ≠ 0 := by exact_mod_cast hδ'.ne'
    have :=
      hdd (F := fun ζ => s (D (p y) + δ' * ζ)) (s1.comp (by fun_prop) hsc)
        (fun ζ hζ => s2 (hsc ζ hζ)) ((D (p (mob y η)) - D (p y)) / δ')
        (by
          rw [norm_div, norm_real, Real.norm_of_nonneg hδ'.le, div_le_iff₀ hδ', ←
            dist_eq_norm];
          linarith [hDb η hη1])
    simp only [mul_zero, add_zero, mul_div_cancel₀ _ hδc, add_sub_cancel, s4] at this
    rw [heq]; exact this

/--
**the lift moves the points of a hyperbolic ball by a bounded amount**, the same for all pairs
with these constants
-/
theorem lift_bound (r : ℝ) {R ρ δ δ' : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (hR : 0 < R)
    (hδ : 0 < δ) (hδ' : 0 < δ') (C : ℝ) :
    ∃ C' : ℝ,
      ∀ (O O' : Set ℂ) (φ ψ : Fin (k + 1) → ℂ → ℂ) (p p' T : ℂ → ℂ) (D : ℂ ≃ₜ ℂ),
        Pie r R O φ →
          Pie r R O' ψ →
            Hm ρ φ ψ D →
              Tk ρ δ φ →
                Tk ρ δ' ψ →
                  Univ O p →
                    Univ O' p' →
                      Lft (ball 0 1) (ball 0 1) p p' (gl r φ ψ D) T →
                        T 0 = 0 → ∀ u, ‖u‖ < 1 → dd 0 u ≤ C → dd 0 (T u) ≤ C' :=
  by
  set κ : ℝ := min 1 (min δ δ' / (8 * R)) with hκ
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have κ0 : 0 < κ := lt_min one_pos (by positivity)
  have κ1 : κ ≤ 1 := min_le_left _ _
  have κ2 : 8 * R * κ ≤ min δ δ' := by
    calc
      _ ≤ 8 * R * (min δ δ' / (8 * R)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hk2 : ‖((κ / 2 : ℝ) : ℂ)‖ = κ / 2 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have hk3 : ‖((κ / 2 : ℝ) : ℂ)‖ < 1 := by rw [hk2]; linarith
  have n0 : ‖(0 : ℂ)‖ < 1 := by simp
  set c₀ : ℝ := dd 0 ((κ / 2 : ℝ) : ℂ) with hc
  have c0 : 0 < c₀ := by
    by_contra h1
    have := dd_eq_zero n0 hk3 (not_lt.1 h1)
    rw [← this, norm_zero] at hk2; linarith
  refine
    ⟨⌈C / c₀⌉₊ * Real.log 3, fun O O' φ ψ p p' T D h h' hD hT hT' hp hp' hL hT0 u hu hC =>
      ?_⟩
  have stp : ∀ y y', ‖y‖ < 1 → ‖y'‖ < 1 → dd y y' ≤ c₀ → dd (T y) (T y') ≤ Real.log 3 :=
    fun y y' hy hy' h1 => by
    rw [dd_mob] at h1
    have h2 := pd_le_of_dd n0 (mob_neg_lt hy hy') n0 hk3 h1
    rw [pd_zero, pd_zero, hk2] at h2
    have := lift_step h h' hρ hρr hD hT hT' hδ hδ' hp hp' hL κ0 κ1 κ2 hy h2
    rwa [mob_neg_mob hy hy'] at this
  have key : ∀ n : ℕ, ∀ v : ℂ, ‖v‖ < 1 → dd 0 v ≤ n * c₀ → dd 0 (T v) ≤ n * Real.log 3 :=
    fun n => by
    induction n with
    | zero => intro v hv h1; rw [← dd_eq_zero n0 hv (by simpa using h1), hT0, dd_self]; simp
    | succ n ih =>
      intro v hv h1
      by_cases h2 : dd 0 v ≤ n * c₀
      · refine (ih v hv h2).trans ?_
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        push_cast; linarith
      · have hc : ContinuousOn (fun t : ℝ => dd 0 (t * v)) (Icc 0 1) :=
          dd_continuousOn.comp (f := fun t : ℝ => ((0 : ℂ), (t : ℂ) * v)) (by fun_prop)
            fun t ht => ⟨mem_ball_self one_pos, mem_ball_zero_iff.2 (Pt.smul_lt ht hv)⟩
        obtain ⟨t, ht, h3⟩ :=
          intermediate_value_Icc zero_le_one hc
            (show (n * c₀ : ℝ) ∈ Icc _ _ from
              ⟨by simp only [ofReal_zero, zero_mul, dd_self]; positivity, by
                simp only [ofReal_one, one_mul]; exact (not_le.1 h2).le⟩)
        have h3 : dd 0 (t * v) = n * c₀ := h3
        have ht' := Pt.smul_lt ht hv
        have h4 := Pt.dd_ray ht hv
        have h5 := ih _ ht' h3.le
        have h6 := stp _ v ht' hv (by push_cast at h1; linarith)
        have h7 :=
          dd_tri n0 (mem_ball_zero_iff.1 (hL.maps (mem_ball_zero_iff.2 ht')))
            (mem_ball_zero_iff.1 (hL.maps (mem_ball_zero_iff.2 hv)))
        push_cast; linarith
  exact
    key _ u hu (hC.trans (by have := Nat.le_ceil (C / c₀); rwa [div_le_iff₀ c0] at this))

end MLC.Rd
