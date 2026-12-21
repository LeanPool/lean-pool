/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Geom.WedgeVolume
public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.Coplanar
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Lune Volume

Kepler. Geom.LuneVolume — Hol Light Flyspeck "lune" volume result
(`Multivariate/flyspeck.ml`:`dihV`(:2995)!`AZIM_DIHV_SAME`(:3107)!
`WEDGE_LUNE_GT`(:3805)!`HAS_MEASURE_LUNE`(:5529)!
`HAS_MEASURE_LUNE_SIMPLE`(:5614)).

This document only relies on `Kepler.Geom.*` (`WedgeVolume`, `Aff`, `Coplanar`).
Do not include `Kepler.Text.*`. `dihV` is a partially defined `arcV` (and
`Kepler.Text.TopologyFan.arcVFan` Symphony, HOL `arcV`) is active.
-/

@[expose] public section

open Classical
open Complex
open MeasureTheory
open Module

noncomputable section

namespace Kepler.Geom

/-! ## `arcV` and `dihV` (HOL `sphere.hl:375`, `flyspeck.ml:2995`) -/

/-- HOL `arcV u v w = acs ((v-u)·(w-u) / (‖v-u‖ ‖w-u‖))`. -/
noncomputable def arcV (u v w : V3) : ℝ :=
  Real.arccos (((v - u) ⬝ᵥ (w - u)) / (dist v u * dist w u))

/--
Hol `dihV w0 w1 w2 w3` (`flyspeck.ml:2995`, `sphere.hl:377` ):
Take the `w2-w0`, `w3-w0` projection to the axle of `w1-w0` and then pick up the clip.
-/
noncomputable def dihV (w0 w1 w2 w3 : V3) : ℝ :=
  let va := w2 - w0
  let vb := w3 - w0
  let vc := w1 - w0
  let vap := (vc ⬝ᵥ vc) • va - (va ⬝ᵥ vc) • vc
  let vbp := (vc ⬝ᵥ vc) • vb - (vb ⬝ᵥ vc) • vc
  arcV 0 vap vbp

/-! ## Projected Frame Angle (Analytic Core of `AZIM_DIHV_SAME`)

Same proof as the private `azim_eq_arcVFan_proj` in `Kepler/Text/PlanarityAuto16.lean:328`, using
the local `arcV`. -/

private theorem dot_of_zOf_polar {e1 e2 x : V3} {r φ : ℝ}
    (hz : zOf e1 e2 x = ((r : ℝ) : ℂ) * Complex.exp (((φ : ℝ) : ℂ) * I)) :
    x ⬝ᵥ e1 = r * Real.cos φ ∧ x ⬝ᵥ e2 = r * Real.sin φ := by
  constructor
  · have h := congrArg Complex.re hz
    rw [zOf, Complex.exp_mul_I] at h
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h
  · have h := congrArg Complex.im hz
    rw [zOf, Complex.exp_mul_I] at h
    simpa [Complex.cos_ofReal_im, Complex.sin_ofReal_re] using h

private theorem cexp_cos_re (r : ℝ) : (Complex.exp ((r : ℂ) * I)).re = Real.cos r := by
  rw [Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private theorem cexp_sin_im (r : ℝ) : (Complex.exp ((r : ℂ) * I)).im = Real.sin r := by
  rw [Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/--
Flyspeck references: `dihV a b c d = arccos (cos (azim a b c d))`.
Flyspeck references: `c-a`, `d-a`, `b-a`.
-/
private theorem dihV_eq_arccos_cos_azim {a b c d : V3}
    (h1 : ¬ Collinear3 a b c) (h2 : ¬ Collinear3 a b d) :
    dihV a b c d = Real.arccos (Real.cos (azim a b c d)) := by
  have hab : b ≠ a := fun he => h1 (collinear3_of_eq he)
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (b - a) (sub_ne_zero.mpr hab)
  have hax : (b - a : V3) = dist b a • e3 := by rwa [dist_eq_norm]
  obtain ⟨psi, r1, r2, hr1, hr2, hz1, hz2⟩ :=
    azim_frame_spec (v := a) (w := b) (w1 := c) (w2 := d) h1 h2 hon hax hab
  have hon0 := hon
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := hon
  have h21 : (e2 : Fin 3 → ℝ) ⬝ᵥ e1 = 0 := by rwa [dotProduct_comm]
  obtain ⟨hva1, hva2⟩ := dot_of_zOf_polar hz1
  obtain ⟨hvb1, hvb2⟩ := dot_of_zOf_polar hz2
  set s : ℝ := dist b a ^ 2
  have hs_pos : 0 < s := pow_pos (dist_pos.mpr hab) 2
  set u1 : V3 := ((c - a) ⬝ᵥ e1) • e1 + ((c - a) ⬝ᵥ e2) • e2
  set u2 : V3 := ((d - a) ⬝ᵥ e1) • e1 + ((d - a) ⬝ᵥ e2) • e2
  have hu1_exp : u1 = (r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2 := by
    rw [← hva1, ← hva2]
  have hu2_exp : u2 = (r2 * Real.cos (psi + azim a b c d)) • e1 +
      (r2 * Real.sin (psi + azim a b c d)) • e2 := by
    rw [← hvb1, ← hvb2]
  have hvcvc : (b - a) ⬝ᵥ (b - a) = s := by
    calc ((b - a : V3) : Fin 3 → ℝ) ⬝ᵥ ((b - a : V3) : Fin 3 → ℝ) = ‖b - a‖ ^ 2 :=
          (norm_sq_eq_dot _).symm
      _ = s := by rw [← dist_eq_norm]
  have hproj_eq : ∀ x : V3,
      ((b - a) ⬝ᵥ (b - a)) • x - (x ⬝ᵥ (b - a)) • (b - a) =
        s • ((x ⬝ᵥ e1) • e1 + (x ⬝ᵥ e2) • e2) := by
    intro x
    have hx_vc : x ⬝ᵥ (b - a) = dist b a * (x ⬝ᵥ e3) := by
      have h := real_inner_smul_right x e3 (dist b a)
      rw [← hax, inner_eq_dot, inner_eq_dot] at h
      exact h
    have hdot3 : ((((x ⬝ᵥ e1) • e1 + (x ⬝ᵥ e2) • e2 + (x ⬝ᵥ e3) • e3) : V3) ⬝ᵥ e3) =
        x ⬝ᵥ e3 := by
      simp [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, h13, h23, h33]
    rw [hvcvc, hx_vc, hax]
    conv_lhs => rw [on3_expand hon0 x]
    rw [hdot3, smul_smul]
    dsimp only [s]
    module
  have hnorm_polar : ∀ (u : V3) (r φ : ℝ), 0 < r →
      u = (r * Real.cos φ) • e1 + (r * Real.sin φ) • e2 → ‖u‖ = r := by
    intro u r φ hr hu
    have hsq : ‖u‖ ^ 2 = r ^ 2 := by
      rw [norm_sq_eq_dot, hu]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, h11, h22, h12, h21]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
    exact (sq_eq_sq₀ (norm_nonneg u) hr.le).mp hsq
  have hu1norm : ‖u1‖ = r1 := hnorm_polar u1 r1 psi hr1 hu1_exp
  have hu2norm : ‖u2‖ = r2 := hnorm_polar u2 r2 (psi + azim a b c d) hr2 hu2_exp
  have hu1u2 : u1 ⬝ᵥ u2 = r1 * r2 * Real.cos (azim a b c d) := by
    rw [hu1_exp, hu2_exp]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, h11, h22, h12, h21]
    have htrig : Real.cos psi * Real.cos (psi + azim a b c d) +
        Real.sin psi * Real.sin (psi + azim a b c d) = Real.cos (azim a b c d) := by
      rw [← Real.cos_sub, show psi - (psi + azim a b c d) = -(azim a b c d) by ring, Real.cos_neg]
    linear_combination (r1 * r2) * htrig
  have harg : (WithLp.ofLp (s • u1) ⬝ᵥ WithLp.ofLp (s • u2)) /
      (dist (s • u1) 0 * dist (s • u2) 0) = Real.cos (azim a b c d) := by
    rw [WithLp.ofLp_smul, WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hu1u2, dist_zero_right, dist_zero_right, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs_pos, hu1norm, hu2norm]
    field_simp [hs_pos.ne', hr1.ne', hr2.ne']
  unfold dihV
  dsimp only
  change arcV 0 (((b - a) ⬝ᵥ (b - a)) • (c - a) - ((c - a) ⬝ᵥ (b - a)) • (b - a))
    (((b - a) ⬝ᵥ (b - a)) • (d - a) - ((d - a) ⬝ᵥ (b - a)) • (b - a)) =
    Real.arccos (Real.cos (azim a b c d))
  rw [hproj_eq (c - a), hproj_eq (d - a), arcV]
  simp only [WithLp.ofLp_zero, sub_zero]
  rw [harg]

/-- HOL `AZIM_DIHV_SAME`(`flyspeck.ml:3107`). -/
theorem azim_dihv_same {v w v1 v2 : V3} (h1 : ¬ Collinear3 v w v1)
    (h2 : ¬ Collinear3 v w v2) (hπ : azim v w v1 v2 < Real.pi) :
    azim v w v1 v2 = dihV v w v1 v2 := by
  rw [dihV_eq_arccos_cos_azim h1 h2, Real.arccos_cos (azim_nonneg v w v1 v2) hπ.le]

/--
Flyspeck references: `AZIM_DIHV_COMPL`, `flyspeck.ml:3115`, `π ≤ azim`.
`azim v w v1 v2 = 2π - dihV v w v1 v2`.
-/
theorem azim_dihv_compl {v w v1 v2 : V3} (h1 : ¬ Collinear3 v w v1)
    (h2 : ¬ Collinear3 v w v2) (hge : Real.pi ≤ azim v w v1 v2) :
    azim v w v1 v2 = 2 * Real.pi - dihV v w v1 v2 := by
  have hθ2π : azim v w v1 v2 < 2 * Real.pi := azim_lt_two_pi v w v1 v2
  have hdihv : dihV v w v1 v2 = 2 * Real.pi - azim v w v1 v2 := by
    rw [dihV_eq_arccos_cos_azim h1 h2, ← Real.cos_two_pi_sub,
      Real.arccos_cos (by linarith) (by linarith)]
  linarith

/-! ## `wedge = affGt` (HOL `WEDGE_LUNE_GT`, `flyspeck.ml:3805`)

Proof route (replacing HOL's 2D dimension reduction + `AFF_GT_LEMMA`):
- `zOf` (projection onto the orthogonal complement of the axis, viewed in `ℂ`) reduces both
  the wedge and `affGt` to "`zOf (z - v)` is a positive real linear combination of `zOf (w1 - v)`
  and `zOf (w2 - v)`".
- On the `affGt` side, expand `Affsign` (`mem_affGt_two_pairs_iff`) together with the axis
  characterization (`zOf_eq_zero_iff_axis`).
- On the `azim` side, use the polar representation `azim_frame_spec` together with 2D cone
  decomposition (`exp_pos_combo`) or the analytic computation in `azim_cone_of_combo`. -/

/--
Flyspeck references: `zOf`.
-/
private theorem zOf_sub (e1 e2 p q : V3) :
    zOf e1 e2 (p - q) = zOf e1 e2 p - zOf e1 e2 q := by
  rw [sub_eq_add_neg, show -(q : V3) = (-1 : ℝ) • q by simp, zOf_add, zOf_smul]
  push_cast
  ring

/--
`zOf e1 e2 z = 0` when and only when `z` parallels the axis `w-v`.
-/
private theorem zOf_eq_zero_iff_axis {v w e1 e2 e3 : V3}
    (he : Orthonormal3 e1 e2 e3) (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v)
    (z : V3) : zOf e1 e2 z = 0 ↔ ∃ c : ℝ, z = c • (w - v) := by
  constructor
  · intro hz
    have hcol : Collinear3 v w (v + z) := by
      by_contra hnc
      exact (zOf_ne_zero_iff he hax hw (v + z)).mpr hnc (by simpa using hz)
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hw).mp hcol
    exact ⟨c, by simpa using hc⟩
  · rintro ⟨c, rfl⟩
    rw [zOf_smul, zOf_axis hax he, mul_zero]

private theorem sum_union_two_pairs_eq {v w x y : V3} {M : Type*} [AddCommMonoid M]
    (hfin : ({v, w} ∪ {x, y} : Set V3).Finite)
    (hvw : v ≠ w) (hvx : v ≠ x) (hvy : v ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) (g : V3 → M) :
    ∑ p ∈ hfin.toFinset, g p = g v + g w + g x + g y := by
  have hfs : hfin.toFinset = ({v, w, x, y} : Finset V3) := by
    ext p; simp; tauto
  rw [hfs, Finset.sum_insert (by simp [hvw, hvx, hvy]),
    Finset.sum_insert (by simp [hwx, hwy]), Finset.sum_insert (by simp [hxy]),
    Finset.sum_singleton, add_assoc, add_assoc, ← add_assoc (g v), ← add_assoc]

/--
Flyspeck references: `affGt {v,w} {x,y}`.
`z - v = β•(x-v) + γ•(y-v) + δ•(w-v)`,`β,γ > 0`.
-/
private theorem mem_affGt_two_pairs_iff {v w x y z : V3}
    (hvw : v ≠ w) (hvx : v ≠ x) (hvy : v ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) :
    z ∈ affGt ({v, w} : Set V3) {x, y} ↔
      ∃ β γ δ : ℝ, 0 < β ∧ 0 < γ ∧
        z - v = β • (x - v) + γ • (y - v) + δ • (w - v) := by
  have hfin : ({v, w} ∪ {x, y} : Set V3).Finite :=
    ((Set.finite_singleton w).insert v).union ((Set.finite_singleton y).insert x)
  constructor
  · rintro ⟨f, hfin', hsum, hpos, hone⟩
    rw [sum_union_two_pairs_eq hfin' hvw hvx hvy hwx hwy hxy (fun p => f p • p)] at hsum
    rw [sum_union_two_pairs_eq hfin' hvw hvx hvy hwx hwy hxy f] at hone
    have hfv : f v = 1 - f w - f x - f y := by linarith
    refine ⟨f x, f y, f w, hpos x (by simp), hpos y (by simp), ?_⟩
    rw [hsum, hfv]
    module
  · rintro ⟨β, γ, δ, hβ, hγ, hz⟩
    let f : V3 → ℝ := fun p => if p = x then β else if p = y then γ
      else if p = w then δ else 1 - β - γ - δ
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [sum_union_two_pairs_eq hfin hvw hvx hvy hwx hwy hxy (fun p => f p • p)]
      simp only [f, ↓reduceIte, hvx, hvy, hvw, hwx, hwy, hxy.symm]
      rw [show z = (z - v) + v by abel, hz]
      module
    · rintro p (rfl | rfl)
      · simpa [f] using hβ
      · simpa [f, hxy.symm] using hγ
    · rw [sum_union_two_pairs_eq hfin hvw hvx hvy hwx hwy hxy f]
      simp [f, hvx, hvy, hvw, hwx, hwy, hxy.symm]
      ring

/--
Flyspeck references: `0 < φ < θ < π`.
`e^{iφ} = β + γ e^{iθ}`,`β,γ > 0`.
-/
private theorem exp_one_pos_combo {θ φ : ℝ} (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hθπ : θ < Real.pi) :
    ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧
      Complex.exp (((φ : ℝ) : ℂ) * I) = (β : ℂ) + (γ : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * I) := by
  have hθ0 : 0 < θ := lt_trans hφ0 hφθ
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ0, hθπ⟩
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo ⟨hφ0, by linarith⟩
  have hsinθφ : 0 < Real.sin (θ - φ) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨Real.sin (θ - φ) / Real.sin θ, Real.sin φ / Real.sin θ,
    div_pos hsinθφ hsinθ, div_pos hsinφ hsinθ, ?_⟩
  apply Complex.ext
  · simp only [cexp_cos_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      cexp_sin_im, Real.sin_sub]
    field_simp
    ring
  · simp only [cexp_sin_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, cexp_cos_re]
    field_simp
    ring

/--
Flyspeck references: `ψ`, `0 < φ < θ < π`.
`e^{i(ψ+φ)} = β e^{iψ} + γ e^{i(ψ+θ)}`,`β,γ > 0`.
-/
private theorem exp_pos_combo {θ φ ψ : ℝ} (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hθπ : θ < Real.pi) :
    ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧
      Complex.exp (((ψ + φ : ℝ) : ℂ) * I) =
        (β : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * I)
          + (γ : ℂ) * Complex.exp ((((ψ + θ : ℝ) : ℂ)) * I) := by
  obtain ⟨β, γ, hβ, hγ, h⟩ := exp_one_pos_combo hφ0 hφθ hθπ
  refine ⟨β, γ, hβ, hγ, ?_⟩
  have hL : Complex.exp (((ψ + φ : ℝ) : ℂ) * I)
      = Complex.exp (((ψ : ℝ) : ℂ) * I) * Complex.exp (((φ : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have hR : Complex.exp (((ψ + θ : ℝ) : ℂ) * I)
      = Complex.exp (((ψ : ℝ) : ℂ) * I) * Complex.exp (((θ : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hL, h, hR]
  ring

/-! ### Analytic Cone Lemma (Core of HOL `WEDGE_LUNE_GT`)

Same proof as the private `azim_cone_of_combo` in `Kepler/Text/PlanarityNotCut.lean:2069`. -/

/--
Flyspeck references: `0 < azim x u w v < π`, `y - x`, `v - x`, `w - x`.
In combination with `u - x` (any coefficient), `y` is not on the axis `xu` and
`0 < azim x u w y < azim x u w v`.
-/
private theorem azim_cone_of_combo {x u w v y : V3}
    (hncw : ¬ Collinear3 x u w) (hncv : ¬ Collinear3 x u v)
    (hθ0 : 0 < azim x u w v) (hθπ : azim x u w v < Real.pi)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hy : y - x = a • (v - x) + b • (w - x) + c • (u - x)) :
    ¬ Collinear3 x u y ∧ 0 < azim x u w y ∧ azim x u w y < azim x u w v := by
  have hux : u ≠ x := fun he => hncw (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u - x) (sub_ne_zero.mpr hux)
  have hax : (u - x : V3) = dist u x • f3 := by rwa [dist_eq_norm]
  set θv := azim x u w v
  obtain ⟨ψ, rb, ra, hrb, hra, hzw, hzv⟩ := azim_frame_spec hncw hncv hon hax hux
  have hzline : zOf f1 f2 (y - x)
      = ((a * ra : ℝ) : ℂ) * Complex.exp (((ψ + θv : ℝ) : ℂ) * I)
        + ((b * rb : ℝ) : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * I) := by
    have h1 : y - x = a • (v - x) + (b • (w - x) + c • (u - x)) := by rw [hy]; abel
    rw [h1, zOf_add, zOf_smul, zOf_add, zOf_smul, zOf_smul, zOf_axis hax hon, hzv, hzw]
    push_cast
    ring
  have k1 : (y - x : V3) ⬝ᵥ f1 = a * ra * Real.cos (ψ + θv) + b * rb * Real.cos ψ := by
    have h := congrArg Complex.re hzline
    simp only [zOf, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_one] at h
    rw [cexp_cos_re, cexp_cos_re] at h
    linarith
  have k2 : (y - x : V3) ⬝ᵥ f2 = a * ra * Real.sin (ψ + θv) + b * rb * Real.sin ψ := by
    have h := congrArg Complex.im hzline
    simp only [zOf, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, zero_mul, add_zero, zero_add, mul_one] at h
    rw [cexp_sin_im, cexp_sin_im] at h
    exact h
  have hsinpos : 0 < Real.sin θv := Real.sin_pos_of_mem_Ioo ⟨hθ0, hθπ⟩
  have trig1 : ∀ A B α β γ : ℝ, (A * Real.sin α + B * Real.sin β) * Real.cos γ
      - (A * Real.cos α + B * Real.cos β) * Real.sin γ
      = A * Real.sin (α - γ) + B * Real.sin (β - γ) := fun A B α β γ => by
    rw [Real.sin_sub, Real.sin_sub]; ring
  by_cases hcy : Collinear3 x u y
  · exfalso
    have hz0 : zOf f1 f2 (y - x) = 0 := by
      by_contra hne
      exact (zOf_ne_zero_iff hon hax hux y).mp hne hcy
    have hz1 : (y - x : V3) ⬝ᵥ f1 = 0 := by simpa [zOf] using congrArg Complex.re hz0
    have hz2 : (y - x : V3) ⬝ᵥ f2 = 0 := by simpa [zOf] using congrArg Complex.im hz0
    have hkey := trig1 (a * ra) (b * rb) (ψ + θv) ψ ψ
    rw [← k2, ← k1, hz1, hz2] at hkey
    simp only [add_sub_cancel_left, sub_self, Real.sin_zero, mul_zero, add_zero, zero_mul] at hkey
    have hposA : 0 < a * ra * Real.sin θv := mul_pos (mul_pos ha hra) hsinpos
    linarith
  · obtain ⟨ψ', r1', ry, hr1', hry, hzw2, hzy⟩ := azim_frame_spec hncw hcy hon hax hux
    have heq : Complex.exp (((ψ : ℝ) : ℂ) * I) = Complex.exp (((ψ' : ℝ) : ℂ) * I) :=
      exp_pos_mul_eq hrb hr1' (hzw.symm.trans hzw2)
    have hcos : Real.cos ψ = Real.cos ψ' := by
      simpa [cexp_cos_re] using congrArg Complex.re heq
    have hsin : Real.sin ψ = Real.sin ψ' := by
      simpa [cexp_sin_im] using congrArg Complex.im heq
    have cospv : Real.cos (ψ' + θv) = Real.cos (ψ + θv) := by
      rw [Real.cos_add, Real.cos_add, hcos, hsin]
    have sinpv : Real.sin (ψ' + θv) = Real.sin (ψ + θv) := by
      rw [Real.sin_add, Real.sin_add, hcos, hsin]
    set φ := azim x u w y
    obtain ⟨hy1', hy2'⟩ := dot_of_zOf_polar hzy
    have e1 : ry * Real.cos (ψ' + φ) = a * ra * Real.cos (ψ' + θv) + b * rb * Real.cos ψ' := by
      rw [← hy1', cospv, ← hcos, k1]
    have e2 : ry * Real.sin (ψ' + φ) = a * ra * Real.sin (ψ' + θv) + b * rb * Real.sin ψ' := by
      rw [← hy2', sinpv, ← hsin, k2]
    have hE1 : ry * Real.sin φ = a * ra * Real.sin θv := by
      have h := trig1 (a * ra) (b * rb) (ψ' + θv) ψ' ψ'
      rw [← e2, ← e1, add_sub_cancel_left, sub_self, Real.sin_zero, mul_zero, add_zero] at h
      calc ry * Real.sin φ = ry * Real.sin ((ψ' + φ) - ψ') := by ring_nf
        _ = (ry * Real.sin (ψ' + φ)) * Real.cos ψ' - (ry * Real.cos (ψ' + φ)) * Real.sin ψ' := by
            rw [Real.sin_sub]; ring
        _ = a * ra * Real.sin θv := h
    have hposry : 0 < ry * Real.sin φ := by
      rw [hE1]; exact mul_pos (mul_pos ha hra) hsinpos
    have hφ0 : 0 ≤ φ := azim_nonneg x u w y
    have hφpos : 0 < φ := lt_of_le_of_ne hφ0 fun h => by
      rw [← h, Real.sin_zero, mul_zero] at hposry; exact lt_irrefl 0 hposry
    have hφ2 : φ < 2 * Real.pi := azim_lt_two_pi x u w y
    have hφltπ : φ < Real.pi := by
      by_contra hc
      push Not at hc
      have hcon := mul_nonneg hry.le
        (Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - Real.pi) (by linarith) (by linarith))
      have hE : ry * Real.sin φ = -(ry * Real.sin (φ - Real.pi)) := by
        rw [Real.sin_sub_pi]
        ring
      rw [hE1] at hE
      have hpos1 : 0 < a * ra * Real.sin θv := mul_pos (mul_pos ha hra) hsinpos
      linarith
    refine ⟨hcy, hφpos, ?_⟩
    by_contra hc
    push Not at hc
    have hcon := mul_nonneg hry.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - θv) (by linarith) (by linarith))
    have hE2 : ry * Real.sin (φ - θv) = -(b * rb * Real.sin θv) := by
      have h := trig1 (a * ra) (b * rb) (ψ' + θv) ψ' (ψ' + θv)
      rw [← e2, ← e1, sub_self, Real.sin_zero, mul_zero, zero_add,
        show ψ' - (ψ' + θv) = -θv by ring, Real.sin_neg, mul_neg] at h
      calc ry * Real.sin (φ - θv) = ry * Real.sin ((ψ' + φ) - (ψ' + θv)) := by ring_nf
        _ = (ry * Real.sin (ψ' + φ)) * Real.cos (ψ' + θv) -
              (ry * Real.cos (ψ' + φ)) * Real.sin (ψ' + θv) := by rw [Real.sin_sub]; ring
        _ = -(b * rb * Real.sin θv) := h
    have hposB : 0 < b * rb * Real.sin θv := mul_pos (mul_pos hb hrb) hsinpos
    linarith

/--
`WEDGE_LUNE_GT`'s general form of private ownership.
-/
private theorem wedge_eq_affGt_aux {v w x y : V3}
    (h1 : ¬ Collinear3 v w x) (h2 : ¬ Collinear3 v w y)
    (h0 : 0 < azim v w x y) (hπ : azim v w x y < Real.pi) :
    wedge v w x y = affGt ({v, w} : Set V3) {x, y} := by
  have hwv : w ≠ v := fun he => h1 (collinear3_of_eq he)
  have hvx : v ≠ x := fun he => h1 (collinear3_pair_left he.symm)
  have hvy : v ≠ y := fun he => h2 (collinear3_pair_left he.symm)
  have hwx : w ≠ x := fun he => h1 (collinear3_pair_right he.symm)
  have hwy : w ≠ y := fun he => h2 (collinear3_pair_right he.symm)
  have hxy : x ≠ y := fun he => by
    have : azim v w x y = 0 := by rw [he, azim_self]
    linarith
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hwv)
  have hax : (w - v : V3) = dist w v • e3 := by rwa [dist_eq_norm]
  ext z
  rw [mem_affGt_two_pairs_iff hwv.symm hvx hvy hwx hwy hxy]
  constructor
  · rintro ⟨hznc, hφ0, hφθ⟩
    obtain ⟨ψ, rx, ry, hrx, hry, hzx, hzy⟩ := azim_frame_spec h1 h2 hon hax hwv
    obtain ⟨ψ', rx', rz, hrx', hrz, hzx', hzz⟩ := azim_frame_spec h1 hznc hon hax hwv
    have heq : Complex.exp (((ψ : ℝ) : ℂ) * I) = Complex.exp (((ψ' : ℝ) : ℂ) * I) :=
      exp_pos_mul_eq hrx hrx' (hzx.symm.trans hzx')
    have hshift : Complex.exp (((ψ' + azim v w x z : ℝ) : ℂ) * I)
        = Complex.exp (((ψ + azim v w x z : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add,
        Complex.exp_add, heq]
    have hzz' : zOf e1 e2 (z - v)
        = ((rz : ℝ) : ℂ) * Complex.exp (((ψ + azim v w x z : ℝ) : ℂ) * I) := by
      rw [hzz, hshift]
    obtain ⟨β, γ, hβ, hγ, hcomb⟩ :=
      exp_pos_combo (ψ := ψ) (θ := azim v w x y) (φ := azim v w x z) hφ0 hφθ hπ
    have hz1inv : Complex.exp (((ψ : ℝ) : ℂ) * I) = (((rx : ℝ) : ℂ))⁻¹ * zOf e1 e2 (x - v) := by
      rw [hzx]; field_simp [show ((rx : ℝ) : ℂ) ≠ 0 by exact_mod_cast hrx.ne']
    have hz2inv : Complex.exp (((ψ + azim v w x y : ℝ) : ℂ) * I)
        = (((ry : ℝ) : ℂ))⁻¹ * zOf e1 e2 (y - v) := by
      rw [hzy]; field_simp [show ((ry : ℝ) : ℂ) ≠ 0 by exact_mod_cast hry.ne']
    have hzof : zOf e1 e2 (z - v)
        = ((rz * β / rx : ℝ) : ℂ) * zOf e1 e2 (x - v)
          + ((rz * γ / ry : ℝ) : ℂ) * zOf e1 e2 (y - v) := by
      rw [hzz', hcomb, hz1inv, hz2inv]
      push_cast
      ring
    have hzero : zOf e1 e2
        ((z - v) - ((rz * β / rx) • (x - v)) - ((rz * γ / ry) • (y - v))) = 0 := by
      rw [zOf_sub, zOf_sub, zOf_smul, zOf_smul, hzof]
      ring
    obtain ⟨δ, hδ⟩ := (zOf_eq_zero_iff_axis hon hax hwv _).mp hzero
    refine ⟨rz * β / rx, rz * γ / ry, δ, div_pos (mul_pos hrz hβ) hrx,
      div_pos (mul_pos hrz hγ) hry, ?_⟩
    rw [← hδ]
    abel
  · rintro ⟨β, γ, δ, hβ, hγ, hz⟩
    exact azim_cone_of_combo (x := v) (u := w) (w := x) (v := y) (y := z)
      h1 h2 h0 hπ γ β δ hγ hβ (by rw [hz]; abel)

/-- HOL `WEDGE_LUNE_GT`(`flyspeck.ml:3805`). -/
theorem wedge_eq_affGt {v0 v1 w1 w2 : V3} (h1 : ¬ Collinear3 v0 v1 w1)
    (h2 : ¬ Collinear3 v0 v1 w2) (h0 : 0 < azim v0 v1 w1 w2)
    (hπ : azim v0 v1 w1 w2 < Real.pi) :
    wedge v0 v1 w1 w2 = affGt ({v0, v1} : Set V3) {w1, w2} :=
  wedge_eq_affGt_aux h1 h2 h0 hπ

/-! ## Volume of `ball ∩ affGt` (HOL `HAS_MEASURE_LUNE`, `flyspeck.ml:5529`) -/

/--
Two vector-sized subspace dimensions <unk>2.
-/
private theorem finrank_span_pair_le_two (a b : V3) :
    finrank ℝ (Submodule.span ℝ ({a, b} : Set V3)) ≤ 2 := by
  have h1 := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset V3)
  have hset : (({a, b} : Finset V3) : Set V3) = {a, b} := by simp
  have h2 : ({a, b} : Finset V3).card ≤ 2 := (Finset.card_insert_le a {b}).trans (by simp)
  rw [Set.finrank, hset] at h1
  exact h1.trans h2

/--
The three-point imitation package is real in `V3` (three-dimensional) (direction is made up of two
differential vectors).
-/
private theorem affineSpan_three_ne_top (z w w1 : V3) :
    (affineSpan ℝ ({z, w, w1} : Set V3)) ≠ ⊤ := by
  intro h
  have hdir : (affineSpan ℝ ({z, w, w1} : Set V3)).direction = ⊤ := by
    rw [h]; exact AffineSubspace.direction_top ℝ V3 V3
  have hvs : vectorSpan ℝ ({z, w, w1} : Set V3)
      = Submodule.span ℝ ({w - z, w1 - z} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show z ∈ ({z, w, w1} : Set V3) by simp)]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro p ⟨q, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (by left; rfl)
      · exact Submodule.subset_span (by right; rfl)
    · rintro p (rfl | rfl)
      · exact Submodule.subset_span ⟨w, by simp, rfl⟩
      · exact Submodule.subset_span ⟨w1, by simp, rfl⟩
  have hle : finrank ℝ (affineSpan ℝ ({z, w, w1} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan, hvs]
    exact finrank_span_pair_le_two (w - z) (w1 - z)
  rw [hdir, finrank_top, show finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at hle
  omega

/-- A visible three-dollar imitation combination of three-point imitation packages. -/
private theorem mem_affineSpan_triple_of_eq {x p q y : V3} {c h : ℝ}
    (hy : y = x + c • (q - x) + h • (p - x)) :
    y ∈ (affineSpan ℝ ({x, p, q} : Set V3) : Set V3) := by
  have hxS : x ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hpS : p ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hqS : q ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hd3 : c • (q - x) ∈ (affineSpan ℝ ({x, p, q} : Set V3)).direction :=
    Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction hqS hxS)
  have hd4 : h • (p - x) ∈ (affineSpan ℝ ({x, p, q} : Set V3)).direction :=
    Submodule.smul_mem _ h (AffineSubspace.vsub_mem_direction hpS hxS)
  rw [show y = h • (p - x) +ᵥ (c • (q - x) +ᵥ x) by rw [hy, vadd_eq_add, vadd_eq_add]; abel]
  exact AffineSubspace.vadd_mem_of_mem_direction hd4
    (AffineSubspace.vadd_mem_of_mem_direction hd3 hxS)

/--
`affGt {z,w} {w1}` is contained on the plane `affineSpan {z,w,w1}`.
-/
private theorem affGt_pair_subset_affineSpan {z w w1 : V3}
    (h1 : ¬ Collinear3 z w w1) :
    affGt ({z, w} : Set V3) {w1} ⊆ affineSpan ℝ ({z, w, w1} : Set V3) := by
  have hzw : z ≠ w := fun he => h1 (collinear3_of_eq he.symm)
  have hw1z : w1 ≠ z := fun he => h1 (collinear3_pair_left he)
  have hw1w : w1 ≠ w := fun he => h1 (collinear3_pair_right he)
  intro p hp
  obtain ⟨c, _, h, hpeq⟩ :=
    (affGt_pair_iff (v0 := z) (v1 := w) (x := w1) (y := p) hzw hw1z hw1w).mp hp
  refine mem_affineSpan_triple_of_eq (x := z) (p := w) (q := w1) (c := c) (h := h) ?_
  rw [show p = (p - z) + z by abel, hpeq]
  abel

/--
`azim z w w1 w2 = 0` at `affGt {z,w}{w1,w2} ⊆ affineSpan {z,w,w1}`.
-/
private theorem affGt_subset_span_of_azim_zero {z w w1 w2 : V3}
    (h1 : ¬ Collinear3 z w w1) (h2 : ¬ Collinear3 z w w2)
    (h0 : azim z w w1 w2 = 0) :
    affGt ({z, w} : Set V3) {w1, w2} ⊆ affineSpan ℝ ({z, w, w1} : Set V3) := by
  by_cases h12 : w1 = w2
  · rw [h12, show ({w2, w2} : Set V3) = {w2} by ext q; simp]
    exact affGt_pair_subset_affineSpan h2
  · have hzw : z ≠ w := fun he => h1 (collinear3_of_eq he.symm)
    have hw1z : w1 ≠ z := fun he => h1 (collinear3_pair_left he)
    have hw1w : w1 ≠ w := fun he => h1 (collinear3_pair_right he)
    have hw2mem : w2 ∈ affGt ({z, w} : Set V3) {w1} :=
      (azim_eq_zero_iff_alt h1 h2).mp h0
    obtain ⟨c, _, δ₀, hw2eq⟩ :=
      (affGt_pair_iff (v0 := z) (v1 := w) (x := w1) (y := w2) hzw hw1z hw1w).mp hw2mem
    have hz_w2 : z ≠ w2 := fun he => h2 (collinear3_pair_left he.symm)
    have hw_w2 : w ≠ w2 := fun he => h2 (collinear3_pair_right he.symm)
    intro p hp
    obtain ⟨β, γ, δ, _, _, hpeq⟩ :=
      (mem_affGt_two_pairs_iff hzw hw1z.symm hz_w2 hw1w.symm hw_w2 h12).mp hp
    have hpeq' : p - z = (β + γ * c) • (w1 - z) + (δ + γ * δ₀) • (w - z) := by
      rw [hpeq, hw2eq]; module
    refine mem_affineSpan_triple_of_eq (x := z) (p := w) (q := w1)
      (c := β + γ * c) (h := δ + γ * δ₀) ?_
    rw [show p = (p - z) + z by abel, hpeq']
    abel

/-- HOL `HAS_MEASURE_LUNE`(`flyspeck.ml:5529`). -/
theorem volume_ball_affGt {z w w1 w2 : V3} {r : ℝ} (hr : 0 ≤ r)
    (h1 : ¬ Collinear3 z w w1) (h2 : ¬ Collinear3 z w w2) (hne : w ≠ z)
    (hdi : dihV z w w1 w2 ≠ Real.pi) :
    volume (Metric.ball z r ∩ affGt ({z, w} : Set V3) {w1, w2}) =
      ENNReal.ofReal (dihV z w w1 w2 * 2 * r ^ 3 / 3) := by
  let _ := hne
  rcases lt_or_ge (azim z w w1 w2) Real.pi with hθlt | hθge
  · rcases eq_or_lt_of_le (azim_nonneg z w w1 w2) with hθzero | hθpos
    · have hazim : azim z w w1 w2 = 0 := hθzero.symm
      have hdihv : dihV z w w1 w2 = 0 := by
        have hsame := azim_dihv_same h1 h2 (by rw [hazim]; exact Real.pi_pos)
        rw [← hsame, hazim]
      have hP0 : volume ((affineSpan ℝ ({z, w, w1} : Set V3)) : Set V3) = 0 :=
        MeasureTheory.Measure.addHaar_affineSubspace volume _ (affineSpan_three_ne_top z w w1)
      have hnull : volume (Metric.ball z r ∩ affGt ({z, w} : Set V3) {w1, w2}) = 0 :=
        measure_mono_null
          ((Set.inter_subset_inter_right (Metric.ball z r)
            (affGt_subset_span_of_azim_zero h1 h2 hazim)).trans Set.inter_subset_right)
          hP0
      simp [hnull, hdihv]
    · have hwedge := wedge_eq_affGt h1 h2 hθpos hθlt
      have hdihv : dihV z w w1 w2 = azim z w w1 w2 := (azim_dihv_same h1 h2 hθlt).symm
      rw [← hwedge, hdihv]
      exact volume_ball_wedge hr
  · have hθne0 : azim z w w1 w2 ≠ 0 := by linarith [Real.pi_pos]
    have hcompl := azim_dihv_compl h1 h2 hθge
    have hθneπ : azim z w w1 w2 ≠ Real.pi := fun h => hdi (by rw [h] at hcompl; linarith)
    have hθgtπ : Real.pi < azim z w w1 w2 := lt_of_le_of_ne hθge hθneπ.symm
    have hazim21 : azim z w w2 w1 = 2 * Real.pi - azim z w w1 w2 := by
      simp [azim_compl h1 h2, hθne0]
    have hazim21_pos : 0 < azim z w w2 w1 := by
      rw [hazim21]; linarith [azim_lt_two_pi z w w1 w2]
    have hazim21_ltπ : azim z w w2 w1 < Real.pi := by rw [hazim21]; linarith
    have hwedge := wedge_eq_affGt h2 h1 hazim21_pos hazim21_ltπ
    have hdihv : dihV z w w1 w2 = azim z w w2 w1 := by rw [hazim21]; linarith
    rw [show ({w1, w2} : Set V3) = {w2, w1} from Set.pair_comm w1 w2, ← hwedge, hdihv]
    exact volume_ball_wedge hr

/-! ## Non-Coplanar Case (HOL `HAS_MEASURE_LUNE_SIMPLE`, `flyspeck.ml:5614`) -/

/--
Two dots of collinear <unk> imitation package members (when two dots are different).
-/
private theorem collinear3_iff_mem_affineSpan {v0 v1 y : V3} (hv0v1 : v0 ≠ v1) :
    Collinear3 v0 v1 y ↔
      y ∈ (affineSpan ℝ ({v0, v1} : Set V3) : Set V3) := by
  constructor
  · intro hc
    obtain ⟨c, hsmul⟩ := (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mp hc
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨c, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (sub_eq_iff_eq_add.mp hsmul).symm
  · intro hy
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    have hsmul : y - v0 = r • (v1 - v0) := by
      rw [← hr]
      simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mpr ⟨r, hsmul⟩

/--
Three-point conjunction <unk> after adding a little bit (`{z,w,w1,w2}`).
-/
private theorem coplanar_of_collinear3 {z w w1 w2 : V3}
    (hc : Collinear3 z w w1) : Coplanar ({z, w, w1, w2} : Set V3) := by
  by_cases hzw : z = w
  · subst hzw
    refine ⟨z, w1, w2, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl | rfl <;> exact mem_affineSpan ℝ (by simp)
  · have hw1 : w1 ∈ (affineSpan ℝ ({z, w} : Set V3) : Set V3) :=
      (collinear3_iff_mem_affineSpan hzw).mp hc
    refine ⟨z, w, w2, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · refine affineSpan_mono ℝ (fun q hq => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto) hw1
    · exact mem_affineSpan ℝ (by simp)

/-- `e^{i(ψ+π)} = -e^{iψ}`. -/
private theorem exp_add_pi (ψ : ℝ) :
    Complex.exp (((ψ + Real.pi : ℝ) : ℂ) * I)
      = -Complex.exp (((ψ : ℝ) : ℂ) * I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/--
`azim z w w1 w2 = π` 04:00.
-/
private theorem coplanar_of_azim_pi {z w w1 w2 : V3}
    (h1 : ¬ Collinear3 z w w1) (h2 : ¬ Collinear3 z w w2)
    (hpi : azim z w w1 w2 = Real.pi) :
    Coplanar ({z, w, w1, w2} : Set V3) := by
  have hwv : w ≠ z := fun he => h1 (collinear3_of_eq he)
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (w - z) (sub_ne_zero.mpr hwv)
  have hax : (w - z : V3) = dist w z • e3 := by rwa [dist_eq_norm]
  obtain ⟨ψ, r1, r2, hr1, hr2, hz1, hz2⟩ := azim_frame_spec h1 h2 hon hax hwv
  have hz2' : zOf e1 e2 (w2 - z) = -(((r2 / r1 : ℝ) : ℂ) * zOf e1 e2 (w1 - z)) := by
    rw [hz1, hz2, hpi, exp_add_pi]
    push_cast
    field_simp [show ((r1 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hr1.ne']
  have hzero : zOf e1 e2 (w2 - z + ((r2 / r1 : ℝ) • (w1 - z))) = 0 := by
    rw [zOf_add, zOf_smul, hz2']; ring
  obtain ⟨c, hc⟩ := (zOf_eq_zero_iff_axis hon hax hwv _).mp hzero
  have hw2span : w2 ∈ affineSpan ℝ ({z, w, w1} : Set V3) := by
    refine mem_affineSpan_triple_of_eq (x := z) (p := w) (q := w1) (c := -(r2 / r1)) (h := c) ?_
    have hc' : w2 - z = (-(r2 / r1)) • (w1 - z) + c • (w - z) := by rw [← hc]; module
    rw [show w2 = (w2 - z) + z by abel, hc']
    abel
  refine ⟨z, w, w1, fun p hp => ?_⟩
  rcases hp with rfl | rfl | rfl | rfl
  · exact mem_affineSpan ℝ (by simp)
  · exact mem_affineSpan ℝ (by simp)
  · exact mem_affineSpan ℝ (by simp)
  · exact hw2span

private theorem not_coplanar_not_collinear_left {z w w1 w2 : V3}
    (hcop : ¬ Coplanar ({z, w, w1, w2} : Set V3)) : ¬ Collinear3 z w w1 :=
  fun hc => hcop (coplanar_of_collinear3 hc)

private theorem not_coplanar_not_collinear_right {z w w1 w2 : V3}
    (hcop : ¬ Coplanar ({z, w, w1, w2} : Set V3)) : ¬ Collinear3 z w w2 := by
  intro hc
  apply hcop
  have h := coplanar_of_collinear3 (z := z) (w := w) (w1 := w2) (w2 := w1) hc
  rwa [show ({z, w, w2, w1} : Set V3) = {z, w, w1, w2} by ext p; simp; tauto] at h

private theorem not_coplanar_w_ne_z {z w w1 w2 : V3}
    (hcop : ¬ Coplanar ({z, w, w1, w2} : Set V3)) : w ≠ z := by
  intro hwz
  apply hcop
  rw [hwz, show ({z, z, w1, w2} : Set V3) = {z, w1, w2} by ext p; simp]
  exact coplanar_triple z w1 w2

private theorem not_coplanar_dihv_ne_pi {z w w1 w2 : V3}
    (hcop : ¬ Coplanar ({z, w, w1, w2} : Set V3)) :
    dihV z w w1 w2 ≠ Real.pi := by
  have h1 := not_coplanar_not_collinear_left hcop
  have h2 := not_coplanar_not_collinear_right hcop
  intro hdi
  have hazim : azim z w w1 w2 = Real.pi := by
    rcases lt_or_ge (azim z w w1 w2) Real.pi with hlt | hge
    · exact (azim_dihv_same h1 h2 hlt).trans hdi
    · rw [azim_dihv_compl h1 h2 hge]; linarith
  exact hcop (coplanar_of_azim_pi h1 h2 hazim)

/-- HOL `HAS_MEASURE_LUNE_SIMPLE`(`flyspeck.ml:5614`). -/
theorem volume_ball_affGt_simple {z w w1 w2 : V3} {r : ℝ} (hr : 0 ≤ r)
    (hcop : ¬ Coplanar ({z, w, w1, w2} : Set V3)) :
    volume (Metric.ball z r ∩ affGt ({z, w} : Set V3) {w1, w2}) =
      ENNReal.ofReal (dihV z w w1 w2 * 2 * r ^ 3 / 3) :=
  volume_ball_affGt hr (not_coplanar_not_collinear_left hcop)
    (not_coplanar_not_collinear_right hcop) (not_coplanar_w_ne_z hcop)
    (not_coplanar_dihv_ne_pi hcop)

end Kepler.Geom
