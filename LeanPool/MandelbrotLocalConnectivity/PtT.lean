/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtH
public import LeanPool.MandelbrotLocalConnectivity.PtP
public import LeanPool.MandelbrotLocalConnectivity.PtR

/-! # Bushes in the normal form: the pair of degree 2 for polynomials

Package B6 of `notes-review/PartB-blueprint.md`: `F = f^m` takes a bush `X₁` to a bush `X₂`, with
one critical point. In the filled covers, in the unit disk, it is `gg v`, over the lift `ι` of the
inclusion.

* `Pl`: the data in the plane;
* `pair_double`: the maps `ι`, `e`;
* `Dbl`: what they satisfy; `Dbl.step`: images of subsets; `Dbl.sym`: symmetric subsets (the petal
  of the critical point). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Fl

noncomputable section
namespace MLC.Pt

/--
the data in the plane: `f^m` takes the bush `X₁` to `X₂`; the critical point is in
`f^(m-i₀-1)(X₁)`, and `f^i₀(c)` is the only critical value of `f^m` in `X₂`
-/
structure Pl (c : ℂ) (V 𝒦 X₁ X₂ : Set ℂ) (m i₀ : ℕ) : Prop where
  bdd : Bornology.IsBounded V
  pull : ∀ z, (f c)^[m] z ∈ V → z ∈ V
  inv : ∀ z ∈ 𝒦, (f c)^[m] z ∈ 𝒦
  pre : ∀ z ∈ 𝒦, (f c)^[m] z ∈ X₂ → z ∈ X₁
  maps : ∀ z ∈ X₁, (f c)^[m] z ∈ X₂
  orb : ∀ i < m, (f c)^[i] c ∈ 𝒦
  lt : i₀ < m
  crit : (f c)^[i₀] c ∈ X₂
  only : ∀ i < m, (f c)^[i] c ∈ X₂ → i = i₀
  mem : c ∈ (f c)^[m - i₀] '' X₁

/-- the pair of degree 2 between two filled covers -/
structure Dbl (F : ℂ → ℂ) (X₁ X₂ K₁ K₂ : Set ℂ) (ρ₁ ρ₂ : ℂ → ℂ) (v a : ℂ) (ι : ℂ → ℂ) : Prop where
  v_mem : v ∈ K₂
  v_lt : ‖v‖ < 1
  self : Self ι
  a_lt : ‖a‖ < 1
  a_sq : a ^ 2 = -v
  a_zero : ι a = 0
  comm : ∀ x, ‖x‖ < 1 → F (ρ₁ (ι x)) = ρ₂ (gg v x)
  maps : ∀ x, ‖x‖ < 1 → ι x ∈ K₁ → gg v x ∈ K₂
  onto : ∀ y ∈ K₁, ∃ x, ‖x‖ < 1 ∧ gg v x ∈ K₂ ∧ ι x = y
  inj : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → gg v x ∈ K₂ → gg v y ∈ K₂ → ι x = ι y → x = y
  img₁ : ρ₁ '' K₁ = X₁
  img₂ : ρ₂ '' K₂ = X₂
  inj₂ : InjOn ρ₂ K₂

private lemma b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

lemma sq_lim {φ : ℂ → ℂ} {v : ℂ} (hv : ‖v‖ < 1) (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (h0 : deriv φ v ≠ 0) :
    ∃ l ≠ 0, Tendsto (fun x => (φ (gg v x) - φ (gg v 0)) / x ^ 2) (𝓝[≠] 0) (𝓝 l) :=
  by
  have h1 : HasDerivAt (fun y => φ (mob v y)) (deriv φ v * deriv (mob v) 0) 0 :=
    by
    have k1 :=
      ((differentiableOn_mob hv).differentiableAt (isOpen_ball.mem_nhds b0)).hasDerivAt
    have k2 : HasDerivAt φ (deriv φ v) (mob v 0) := by rw [mob_zero]; exact (hφ.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball1.2 hv))).hasDerivAt
    exact k2.comp (0 : ℂ) k1
  refine
    ⟨_, mul_ne_zero h0 (deriv_mob_ne hv (z := 0) (by rw [norm_zero]; exact one_pos)), ?_⟩
  have h2 := hasDerivAt_iff_tendsto_slope.1 h1
  have h3 : Tendsto (fun x : ℂ => x ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun x : ℂ => x ^ 2) 0 := by fun_prop
      have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx using pow_ne_zero 2 hx
  refine (h2.comp h3).congr fun x => ?_
  simp [slope_def_field, gg]

/-- **the pair of degree 2** -/
theorem pair_double {c : ℂ} {V 𝒦 X₁ X₂ : Set ℂ} {m i₀ : ℕ} (H : Pl c V 𝒦 X₁ X₂ m i₀)
    {h₁ h₂ : ℝ} {P₁ P₂ : ℂ → ℂ} {K₁ K₂ : Set ℂ} {ρ₁ E₁ ρ₂ E₂ : ℂ → ℂ}
    (F₁ : Filled V 𝒦 X₁ h₁ P₁ (ball 0 1) K₁ ρ₁ E₁)
    (F₂ : Filled V 𝒦 X₂ h₂ P₂ (ball 0 1) K₂ ρ₂ E₂) (h0 : (0 : ℂ) ∈ K₁)
    (hα : (f c)^[m] (ρ₁ 0) = ρ₂ 0) (hne : ρ₂ 0 ≠ (f c)^[i₀] c) :
    ∃ (v a : ℂ) (ι e : ℂ → ℂ),
      ρ₂ v = (f c)^[i₀] c ∧
        Dbl (f c)^[m] X₁ X₂ K₁ K₂ ρ₁ ρ₂ v a ι ∧
          Collar (Xt v K₂) e (h₂ / 4) ∧
            DifferentiableOn ℂ e (S (h₂ / 4)) ∧
              MapsTo e (S (h₂ / 4)) (ball 0 1) ∧ InjOn ι (Xt v K₂ ∪ e '' S (h₂ / 4)) :=
  by
  obtain ⟨v, hv, hρv⟩ : (f c)^[i₀] c ∈ ρ₂ '' K₂ := F₂.img.symm ▸ H.crit
  have hv1 : ‖v‖ < 1 := mem_ball1.1 (F₂.sub hv)
  have hi2 := rho_inj F₂
  have k2 : ∀ y ∈ ball (0 : ℂ) 1, ρ₂ y ∈ 𝒦 → y ∈ K₂ := fun y hy h => F₂.pre ▸ ⟨hy, h⟩
  have k2' : ∀ y ∈ K₂, ρ₂ y ∈ X₂ := fun y hy => F₂.img ▸ mem_image_of_mem ρ₂ hy
  have k1' : ∀ y ∈ K₁, ρ₁ y ∈ X₁ := fun y hy => F₁.img ▸ mem_image_of_mem ρ₁ hy
  obtain ⟨a, ha, hga⟩ := gg_onto hv1 (y := 0) (by simp)
  have hs := ggs hv1
  set W₀ : ℂ → ℂ := fun x => ρ₂ (gg v x) with hW₀
  have W₀d : DifferentiableOn ℂ W₀ (ball 0 1) := F₂.holo.comp hs.1 hs.2
  have W₀0 : W₀ 0 = (f c)^[i₀] c := by simp only [hW₀, gg0, hρv]
  have W₀a : W₀ a = ρ₂ 0 := by simp only [hW₀, hga]
  have onlyv : ∀ x, ‖x‖ < 1 → ρ₂ (gg v x) = (f c)^[i₀] c → x = 0 := fun x hx e =>
    by
    have h1 := k2 _ (hs.2 (mem_ball1.2 hx)) (e ▸ F₂.k_sub H.crit)
    have h2 := hi2 (.inl h1) (.inl hv) (e.trans hρv.symm)
    rw [ggr hv1 hx hv1, mob_self] at h2
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  obtain ⟨l, l0, hl⟩ := sq_lim hv1 F₂.holo (F₂.imm v (F₂.sub hv))
  have cK₂ := fcont F₂
  have cX := Xt_cont hv1 F₂.sub cK₂ hv
  have e1 : {x : ℂ | ‖x‖ < 1 ∧ W₀ x ∈ X₂} = Xt v K₂ :=
    by
    ext x; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, k2 _ (hs.2 (mem_ball1.2 h1)) (F₂.k_sub h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, k2' _ h2⟩
  have hit := Pseudo.f_iter_diff c
  obtain ⟨W, w1, w2, w3, w4⟩ :=
    lift_crit (c := c) (W₀ := W₀) (b := ρ₁ 0) W₀d (mem_ball1.2 ha) H.lt (by rw [hα, W₀a])
      (fun x _ => by simp only [hW₀, ggn])
      (fun i hi x hx e => by
        have hx1 := mem_ball1.1 hx
        have h1 : W₀ x ∈ 𝒦 := e ▸ H.orb i hi
        have h2 : (f c)^[i] c ∈ X₂ := e ▸ k2' _ (k2 _ (hs.2 hx) h1)
        obtain rfl := H.only i hi h2
        exact ⟨rfl, onlyv x hx1 e⟩)
      (by rw [W₀a, W₀0]; exact hne) hl l0 (X := X₂) (Z := (f c)^[m - i₀] '' X₁)
      (by rw [e1]; exact cX.cpt)
      (F₁.k_conn.isPreconnected.image _ (hit _).continuous.continuousOn)
      (by
        rintro _ ⟨x, hx, rfl⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' H.lt.le]; exact H.maps x hx)
      H.mem
      (mem_image_of_mem _ (k1' 0 h0))
        -- the disk where `W` is injective
  have hh := F₂.ac.h_pos
  have cE := colE F₂
  have hS2 : S (h₂ / 2) ⊆ S h₂ := S_mono (by linarith)
  set M := D K₂ E₂ (h₂ / 2) with hM
  have Mb : M ⊆ ball 0 1 :=
    union_subset F₂.sub (by rintro _ ⟨z, hz, rfl⟩; exact (F₂.e_maps (hS2 hz)).1)
  obtain ⟨n1, n2, n3⟩ :=
    Xt_disk hv1 Mb (cE.nhd _ (by linarith) (by linarith))
      (cE.isConnected_D (by linarith) (by linarith)).isPreconnected
      (hull_D cE (by linarith) (by linarith)) (.inl hv)
  have hWi : InjOn W (Xt v M) := fun x hx y hy e =>
    by
    have h1 := hi2 hx.2 hy.2 (by
          have := w2 x (mem_ball1.2 hx.1)
          rw [e, w2 y (mem_ball1.2 hy.1)] at this
          exact this.symm)
    rcases gge hv1 hx.1 hy.1 h1 with rfl | rfl
    · rfl
    · rw [w4 x (mem_ball1.2 hx.1) e.symm]; simp
  have hTN : Xt v K₂ ⊆ Xt v M := fun x hx => ⟨hx.1, .inl hx.2⟩
  obtain ⟨ι, i1, i2, i3, i4, i5, i6⟩ :=
    lift_pair F₁ F₂ h0 hs cX n1 n2 n3 hTN (fun x hx => mem_ball1.2 hx.1) w1 hWi w2 H.pull
      H.bdd H.inv H.pre H.maps ha w3
  have ιN : InjOn ι (Xt v M) := fun x hx y hy e =>
    hWi hx hy (by rw [← i2 x (mem_ball1.2 hx.1), e, i2 y (mem_ball1.2 hy.1)])
  obtain ⟨e, e1', e2', e3', e4'⟩ := exists_double hv1 (acE F₂) cE cK₂ F₂.sub hv
  have hS4 : S (h₂ / 4) ⊆ S (h₂ / 2) := S_mono (by linarith)
  refine
    ⟨v, a, ι, e, hρv,
      ⟨hv, hv1, i1, ha, by rw [(ggr hv1 ha (by simp)).1 hga, mob_zero], i3, fun x hx => by
        rw [i2 x (mem_ball1.2 hx)]; exact w2 x (mem_ball1.2 hx), i5, i6,
        fun x y hx hy h1 h2 h3 => ιN ⟨hx, .inl h1⟩ ⟨hy, .inl h2⟩ h3, F₁.img, F₂.img,
        fun x hx y hy e => hi2 (.inl hx) (.inl hy) e⟩,
      collar_mono e4' (by linarith), e1'.mono hS4, fun z hz => e2' (hS4 hz),
      ιN.mono (union_subset hTN ?_)⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' := hS4 hz
  exact
    ⟨mem_ball1.1 (e2' hz'),
      .inr
        ⟨2 * z, (dbl_S (t := h₂ / 2)).1 (by rwa [show h₂ / 2 / 2 = h₂ / 4 by ring]),
          (e3' z hz').symm⟩⟩

namespace Dbl
variable {F : ℂ → ℂ} {X₁ X₂ K₁ K₂ : Set ℂ} {ρ₁ ρ₂ : ℂ → ℂ} {v a : ℂ} {ι : ℂ → ℂ}
  (H : Dbl F X₁ X₂ K₁ K₂ ρ₁ ρ₂ v a ι)
include H

/--
**images of subsets**: `A ⊆ X₁` goes to `B` under `F`, so the copy of `A` goes to the copy of `B`
under `gg v`
-/
theorem step {A B : Set ℂ} (hA : A ⊆ X₁) (h : F '' A = B) :
    gg v '' Yt ι (K₁ ∩ ρ₁ ⁻¹' A) = K₂ ∩ ρ₂ ⁻¹' B :=
  by
  ext y; constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    refine ⟨H.maps x hx h1, ?_⟩
    change ρ₂ (gg v x) ∈ B
    rw [← H.comm x hx, ← h]; exact mem_image_of_mem F h2
  · rintro ⟨hy, hy'⟩
    have hy' : ρ₂ y ∈ B := hy'
    rw [← h] at hy'
    obtain ⟨w, hw, e⟩ := hy'
    obtain ⟨u, hu, rfl⟩ : w ∈ ρ₁ '' K₁ := H.img₁.symm ▸ hA hw
    obtain ⟨x, hx, hxK, rfl⟩ := H.onto u hu
    exact ⟨x, ⟨hx, hu, hw⟩, H.inj₂ hxK hy (by rw [← H.comm x hx, e])⟩

/-- the critical point -/
theorem crit {u : ℂ} (hu : u ∈ X₁) (h : F u = ρ₂ v) : ι 0 ∈ K₁ ∧ ρ₁ (ι 0) = u := by
  obtain ⟨u, hu', rfl⟩ : u ∈ ρ₁ '' K₁ := H.img₁.symm ▸ hu
  obtain ⟨x, hx, hxK, rfl⟩ := H.onto u hu'
  have h1 : gg v x = v := H.inj₂ hxK H.v_mem (by rw [← H.comm x hx, h])
  rw [ggr H.v_lt hx H.v_lt, mob_self] at h1
  obtain rfl := pow_eq_zero_iff two_ne_zero |>.1 h1
  exact ⟨hu', rfl⟩

/-- **a symmetric subset is a full preimage** -/
theorem sym {A B : Set ℂ} (hA : A ⊆ X₁) (h : F '' A = B)
    (hs : ∀ u ∈ A, ∃ u' ∈ A, F u' = F u ∧ (u' = u → F u = ρ₂ v)) {x : ℂ} (hx : ‖x‖ < 1)
    (hxB : gg v x ∈ K₂ ∩ ρ₂ ⁻¹' B) : ι x ∈ K₁ ∩ ρ₁ ⁻¹' A :=
  by
  obtain ⟨x', ⟨hx', h1, h2⟩, e⟩ : gg v x ∈ gg v '' Yt ι (K₁ ∩ ρ₁ ⁻¹' A) := by
    rw [H.step hA h]; exact hxB
  rcases gge H.v_lt hx' hx e with rfl | rfl
  · exact ⟨h1, h2⟩
  obtain ⟨u', hu', e1, e2⟩ := hs _ h2
  obtain ⟨u, hu, rfl⟩ : u' ∈ ρ₁ '' K₁ := H.img₁.symm ▸ hA hu'
  obtain ⟨y, hy, hyK, rfl⟩ := H.onto u hu
  have h3 : gg v x' = gg v y :=
    H.inj₂ (H.maps _ hx' h1) hyK (by rw [← H.comm _ hx', ← H.comm _ hy, e1])
  rcases gge H.v_lt hx' hy h3 with rfl | rfl
  · have h4 := e2 rfl
    rw [H.comm _ hy] at h4
    have h5 : gg v y = v := H.inj₂ hyK H.v_mem h4
    rw [ggr H.v_lt hy H.v_lt, mob_self] at h5
    obtain rfl := pow_eq_zero_iff two_ne_zero |>.1 h5
    rw [neg_zero]; exact ⟨h1, h2⟩
  · exact ⟨hu, hu'⟩
end Dbl

end MLC.Pt
