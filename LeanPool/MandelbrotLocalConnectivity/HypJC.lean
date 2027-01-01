/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HypJB
public import LeanPool.MandelbrotLocalConnectivity.CaraC

/-!
# The immediate basins are Jordan domains

`hypJordan : Ident.RiemannMapping → Annul.Schoenflies → CoverFacts.HypJordan`. The continuous
extension `g` of the Riemann map (`basin_ext`) is injective on the circle: if `g u = g v`, the
images of the radii to
`u`, `v` bound a disk `D`. By the maximum principle for the Green function `D` is in the filled
Julia set, and it meets the basin `U`, so `D ⊆ U`. Then `g` is constant on an arc
(`Cara.arc_const`), which is
impossible (`Cara.rot_zero`).
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.HypJ
open MLC.FinOrb MLC.Delay MLC.Centers MLC.CoverFacts

variable {c w : ℂ} {φ g : ℂ → ℂ}

/-- a disk with boundary in the closure of a component `U` that meets `U` is in `U` -/
lemma disk_sub {τ : ℂ ≃ₜ ℂ} (h1 : τ '' sphere 0 1 ⊆ closure (cp c w))
    (h2 : (τ '' sphere 0 1 ∩ cp c w).Nonempty) : τ '' ball 0 1 ⊆ cp c w :=
  by
  have hDo : IsOpen (τ '' ball 0 1) := τ.isOpenMap _ isOpen_ball
  have hcl : closure (τ '' ball 0 1) = τ '' closedBall 0 1 := by
    rw [← τ.image_closure, closure_ball _ one_ne_zero]
  have hfr : frontier (τ '' ball 0 1) = τ '' sphere 0 1 := by
    rw [← τ.image_frontier, frontier_ball _ one_ne_zero]
  have hK : closure (cp c w) ⊆ {z | Gr c z = 0} :=
    closure_minimal (cp_sub.trans interior_subset)
      (isClosed_eq (Gr_continuous c) continuous_const)
  have hb : Bornology.IsBounded (τ '' ball 0 1) :=
    (((isCompact_closedBall (0 : ℂ) 1).image τ.continuous).isBounded).subset
      (image_mono ball_subset_closedBall)
  have hDK : τ '' ball 0 1 ⊆ intK c :=
    interior_maximal
      (fun z hz =>
        le_antisymm
          (Gr_max hb (fun y hy => (hK (h1 (hfr ▸ hy))).le) (subset_closure hz) le_rfl)
          (Gr_nonneg c z))
      hDo
  obtain ⟨x, hx, hxU⟩ := h2
  have hx' : x ∈ closure (τ '' ball 0 1) := by
    rw [hcl]
    exact image_mono sphere_subset_closedBall hx
  obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.1 hx' _ cp_open hxU
  exact
    cp_max ((convex_ball _ _).isPreconnected.image _ τ.continuous.continuousOn) hyD hyU hDK

theorem circle_inj (hS : Annul.Schoenflies) (H : RiemannMap φ (cp c w) w)
    (hg : ContinuousOn g (closedBall 0 1)) (he : EqOn g φ (ball 0 1)) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : g u = g v) : u = v :=
  by
  by_contra hne
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  set γ := Unif.vee u v with hγ
  have hγn : ∀ t, ‖γ t‖ = |1 - 2 * t| := fun t => by rw [hγ, Unif.vee_norm hu hv, mul_one]
  have hγi : Injective γ := Unif.vee_inj one_pos hu hv hne
  have hγc : Continuous γ := Unif.vee_cont u v
  have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) 1 := fun t ht => by
    rw [mem_closedBall_zero_iff, hγn];
    exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1 := fun t ht => by
    rw [hγn]
    exact abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have g0 : γ 0 = u := by rw [hγ, Unif.vee_l u v (by norm_num)]; simp
  have g1 : γ 1 = v := by rw [hγ, Unif.vee_r u v (by norm_num)]; norm_num
  have huU := (Cara.bd_front H hg he hu).2
  obtain ⟨τ, hτ⟩ :=
    hS (fun t => g (γ t)) (hg.comp hγc.continuousOn hγm) (by rw [g0, g1, huv])
      (by
        have key : ∀ t ∈ Ioo (0 : ℝ) 1, g (γ 0) ≠ g (γ t) := fun t ht h1 =>
          huU (by rw [← g0, h1]; exact Cara.g_mem H he (hγb t ht))
        intro s hs t ht h1
        rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
        · rfl
        · exact absurd h1 (key t ⟨ht0, ht.2⟩)
        · exact absurd h1.symm (key s ⟨hs0, hs.2⟩)
        · have e1 := mem_ball_zero_iff.2 (hγb s ⟨hs0, hs.2⟩)
          have e2 := mem_ball_zero_iff.2 (hγb t ⟨ht0, ht.2⟩)
          beta_reduce  at h1
          rw [he e1, he e2] at h1
          exact hγi (H.inj e1 e2 h1))
  have hτ' : τ '' sphere 0 1 = g '' Cara.Rd u v := by rw [hτ, ← Cara.vee_image, image_image]
  have hD : τ '' ball 0 1 ⊆ cp c w :=
    by
    refine
      disk_sub ?_ ⟨g (γ (1 / 2)), ?_, Cara.g_mem H he (hγb _ (by constructor <;> norm_num))⟩
    · rw [hτ]; rintro _ ⟨t, ht, rfl⟩
      rcases (mem_closedBall_zero_iff.1 (hγm t ht)).lt_or_eq with h | h
      · exact subset_closure (Cara.g_mem H he h)
      · exact (Cara.bd_front H hg he h).1
    · rw [hτ];
      exact
        ⟨1 / 2, by constructor <;> norm_num, rfl⟩
          -- the angle
  obtain ⟨β, hβ, hβv⟩ := Cara.exists_arg (ζ := v / u) (by rw [norm_div, hu, hv, div_one])
  have hvβ : v = exp (β * I) * u := by rw [hβv, div_mul_cancel₀ _ hu0]
  have hβ0 : 0 < β := lt_of_le_of_ne hβ.1 fun h => hne (by rw [hvβ, ← h]; simp)
  have huβ : u = exp ((2 * π - β : ℝ) * I) * v :=
    by
    rw [hvβ, ← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
    push_cast; rw [exp_two_pi_mul_I, one_mul]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := H.diff.congr he
  have hend : ∀ x, g 0 = x → x ∉ cp c w → False := fun x h1 h2 =>
    h2
      (h1 ▸ Cara.g_mem H he (by simp))
        -- a point of the disk
  have h1 : τ 0 ∈ cp c w := hD ⟨0, by simp, rfl⟩
  have h2 := Cara.φ_iv H h1
  have h3 := Cara.iv_mem H h1
  have h4 : g (Cara.iv φ (τ 0)) = τ 0 := by rw [he h3, h2]
  have h5 : ‖τ.symm (g (Cara.iv φ (τ 0)))‖ < 1 := by rw [h4, τ.symm_apply_apply]; simp
  rcases Cara.ball_cover hu hvβ h3 with h | h | h
  · have h6 : g (Cara.iv φ (τ 0)) ∈ τ '' sphere 0 1 := by rw [hτ']; exact ⟨_, h, rfl⟩
    obtain ⟨y, hy, h7⟩ := h6
    rw [← h7, τ.symm_apply_apply, mem_sphere_zero_iff_norm.1 hy] at h5; exact lt_irrefl _ h5
  · exact
      hend _
        (Cara.rot_zero hg hgd hu hβ0
          (Cara.arc_const H hg he hu hv huv.symm hτ' hD hβ.2 hvβ ⟨_, h, h5⟩))
        huU
  · exact
      hend _
        (Cara.rot_zero hg hgd hv (by linarith [hβ.2])
          (Cara.arc_const H hg he hv hu huv (by rw [hτ', Cara.Rd_symm]) hD (by linarith) huβ
            ⟨_, h, h5⟩))
        (Cara.bd_front H hg he hv).2

/--
a component of the interior of `K_c` with a continuous extension of its Riemann map is a Jordan
domain
-/
theorem jordan_of_ext (hS : Annul.Schoenflies) (H : RiemannMap φ (cp c w) w)
    (hg : ContinuousOn g (closedBall 0 1)) (he : EqOn g φ (ball 0 1)) :
    JordanBdry (cp c w) :=
  by
  have hn : ∀ z : sphere (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 := fun z => mem_sphere_zero_iff_norm.1 z.property
  refine
    ⟨fun z => g z,
      hg.comp_continuous continuous_subtypeVal fun z => sphere_subset_closedBall z.property,
      fun a b h => Subtype.ext (circle_inj hS H hg he (hn a) (hn b) h), ?_⟩
  ext x
  rw [cp_open.frontier_eq]
  constructor
  · rintro ⟨z, rfl⟩; exact Cara.bd_front H hg he (hn z)
  · rintro ⟨h1, h2⟩
    have h3 : closure (cp c w) ⊆ g '' closedBall 0 1 :=
      by
      refine
        closure_minimal (fun y hy => ?_)
          ((isCompact_closedBall _ _).image_of_continuousOn hg).isClosed
      rw [← H.image] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨b, ball_subset_closedBall hb, he hb⟩
    obtain ⟨b, hb, rfl⟩ := h3 h1
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h | h
    · exact absurd (Cara.g_mem H he h) h2
    · exact ⟨⟨b, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

/--
**Douady-Hubbard**: the immediate basin of an attracting periodic point of `z² + c` is a Jordan
domain.
-/
theorem hypJordan (hRM : Ident.RiemannMapping) (hS : Annul.Schoenflies) : HypJordan :=
  fun _ _ _ hn hw hd =>
  by
  obtain ⟨φ, H⟩ := exists_cp hRM (mem_cp (attr_intK hn hw hd))
  obtain ⟨g, hg, he⟩ := basin_ext hRM hn hw hd H
  exact jordan_of_ext hS H hg he

end MLC.HypJ
