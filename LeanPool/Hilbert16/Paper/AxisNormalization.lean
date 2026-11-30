/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.Hilbert16.Proof.Analysis.LogPrimitiveCoordinate
public import LeanPool.Hilbert16.Proof.Analysis.MixedAxisFactor
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Axis normalization of the corrected forward saddle equation

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of Lemma 2.3,
lines 265–267. This is the statement interface of `G09B_AxisNormalization`.

The equation `d log u / d log v = -A(p,u,v)` is normalized by two separate smooth
coordinates tangent to the identity. The error below is an explicit rational expression
in the given coefficient and the inverse coordinates. Its two axis cancellations yield
the mixed bound needed for the forward Dulac passage. Smoothness is on open signed
rectangles; logarithmic derivative identities are restricted to positive coordinates.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16.AxisNormalization

/-- A parameter-dependent oriented scalar coordinate with a common inverse interval.
Source: G09B proof step 2 and `G09B_LogPrimitiveCoordinate`. The forward map has domain
`(-r,r)` and the inverse is asserted on `(-d,d)`, which lies in its image. All scalar
derivatives here are ordinary derivatives on these open intervals. -/
structure AxisChart {m : ℕ} (W : Set (Fin m → ℝ)) (r d : ℝ) where
  /-- Forward scalar coordinate map, indexed by the parameter. -/
  forward : (Fin m → ℝ) → ℝ → ℝ
  /-- Inverse scalar coordinate map on the common output interval. -/
  inverse : (Fin m → ℝ) → ℝ → ℝ
  forward_smooth : ContDiffOn ℝ ∞ (fun q ↦ forward q.1 q.2) (W ×ˢ Ioo (-r) r)
  inverse_smooth : ContDiffOn ℝ ∞ (fun q ↦ inverse q.1 q.2) (W ×ˢ Ioo (-d) d)
  forward_zero : ∀ p ∈ W, forward p 0 = 0
  inverse_zero : ∀ p ∈ W, inverse p 0 = 0
  forward_deriv_zero : ∀ p ∈ W, deriv (forward p) 0 = 1
  inverse_deriv_zero : ∀ p ∈ W, deriv (inverse p) 0 = 1
  forward_deriv_pos : ∀ p ∈ W, ∀ x ∈ Ioo (-r) r, 0 < deriv (forward p) x
  inverse_deriv_pos : ∀ p ∈ W, ∀ y ∈ Ioo (-d) d, 0 < deriv (inverse p) y
  forward_strictMono : ∀ p ∈ W, StrictMonoOn (forward p) (Ioo (-r) r)
  inverse_strictMono : ∀ p ∈ W, StrictMonoOn (inverse p) (Ioo (-d) d)
  inverse_mem : ∀ p ∈ W, ∀ y ∈ Ioo (-d) d, inverse p y ∈ Ioo (-r) r
  forward_inverse : ∀ p ∈ W, ∀ y ∈ Ioo (-d) d, forward p (inverse p y) = y
  inverse_forward : ∀ p ∈ W, ∀ x ∈ Ioo (-r) r,
    forward p x ∈ Ioo (-d) d → inverse p (forward p x) = x

/-- The normalized error, defined from the original coefficient and inverse axis maps.
Source: G09B proof steps 3–4. Here `A p (0,0)` is the original saddle ratio `ν(p)`.
The normalization theorem establishes nonzero denominators throughout its output domain;
this total expression itself asserts no regularity outside that domain. -/
def normalizedError {m : ℕ} (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (phi psi : (Fin m → ℝ) → ℝ → ℝ) (p : Fin m → ℝ) (z : ℝ × ℝ) : ℝ :=
  A p (0, 0) - (A p (0, 0)) ^ 2 * A p (phi p z.1, psi p z.2) /
    (A p (phi p z.1, 0) * A p (0, psi p z.2))

/-- The full conclusion of axis normalization, including uniform domains and estimates.
Source: G09B's precise statement and proof steps 1–6, with the explicit construction in
`coord/PROOF_ROUTE.md`, Section 2, item 4. Coordinate maps and all estimates are output
data, rather than assumptions about the original coefficient. `orbit_transport` expresses
the transformed logarithmic derivative along any differentiable positive curve satisfying
the original equation at the specified point; it does not assert existence of an orbit. -/
structure Data {m : ℕ} (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (P : Set (Fin m → ℝ)) (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (nuMin : ℝ) where
  /-- Parameter set on which the construction and its identities hold. -/
  parameters : Set (Fin m → ℝ)
  parameters_open : IsOpen parameters
  parameters_contains : P ⊆ parameters
  /-- Radius of the signed domain of the forward coordinate. -/
  inputRadius : ℝ
  /-- Common radius of the signed inverse-coordinate domain. -/
  outputRadius : ℝ
  inputRadius_pos : 0 < inputRadius
  outputRadius_pos : 0 < outputRadius
  domain_contains : ∀ p ∈ parameters,
    ∀ z ∈ Ioo (-inputRadius) inputRadius ×ˢ Ioo (-inputRadius) inputRadius, (p, z) ∈ Ω
  coefficient_pos : ∀ p ∈ parameters,
    ∀ z ∈ Ioo (-inputRadius) inputRadius ×ˢ Ioo (-inputRadius) inputRadius, 0 < A p z
  /-- Coordinate chart for the first saddle axis. -/
  uChart : AxisChart parameters inputRadius outputRadius
  /-- Coordinate chart for the second saddle axis. -/
  vChart : AxisChart parameters inputRadius outputRadius
  u_log_derivative : ∀ p ∈ parameters, ∀ u ∈ Ioo 0 inputRadius,
    u * deriv (uChart.forward p) u / uChart.forward p u = A p (0, 0) / A p (u, 0)
  v_log_derivative : ∀ p ∈ parameters, ∀ v ∈ Ioo 0 inputRadius,
    v * deriv (vChart.forward p) v / vChart.forward p v = A p (0, v) / A p (0, 0)
  error_smooth : ContDiffOn ℝ ∞
    (fun q ↦ normalizedError A uChart.inverse vChart.inverse q.1 q.2)
    (parameters ×ˢ (Ioo (-outputRadius) outputRadius ×ˢ Ioo (-outputRadius) outputRadius))
  error_axes : ∀ p ∈ parameters, ∀ x ∈ Ioo (-outputRadius) outputRadius,
    normalizedError A uChart.inverse vChart.inverse p (x, 0) = 0 ∧
      normalizedError A uChart.inverse vChart.inverse p (0, x) = 0
  /-- Radius on which the mixed error estimate is asserted. -/
  boundRadius : ℝ
  boundRadius_pos : 0 < boundRadius
  boundRadius_lt : boundRadius < outputRadius
  /-- Coefficient in the mixed error estimate. -/
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  mixed_bound : ∀ p ∈ P, ∀ z ∈ Icc 0 boundRadius ×ˢ Icc 0 boundRadius,
    |normalizedError A uChart.inverse vChart.inverse p z| +
      |z.1 * deriv (fun U ↦ normalizedError A uChart.inverse vChart.inverse p (U, z.2)) z.1|
        ≤ bound * z.1 * z.2
  /-- Common radius of the Taylor estimates. -/
  taylorRadius : ℝ
  taylorRadius_pos : 0 < taylorRadius
  taylorRadius_lt_input : taylorRadius < inputRadius
  taylorRadius_lt_output : taylorRadius < outputRadius
  /-- Common coefficient in the value and first derivative Taylor estimates. -/
  taylorConstant : ℝ
  taylorConstant_nonneg : 0 ≤ taylorConstant
  taylor : ∀ f : (Fin m → ℝ) → ℝ → ℝ,
    (f = uChart.forward ∨ f = vChart.forward ∨ f = uChart.inverse ∨ f = vChart.inverse) →
    ∀ p ∈ P, ∀ x ∈ Icc (-taylorRadius) taylorRadius,
      |f p x - x| ≤ taylorConstant * x ^ 2 ∧
        |deriv (f p) x - 1| ≤ taylorConstant * |x|
  orbit_transport : ∀ p ∈ parameters, ∀ (u v : ℝ → ℝ) (t du dv : ℝ),
    HasDerivAt u du t → HasDerivAt v dv t →
    u t ∈ Ioo 0 inputRadius → v t ∈ Ioo 0 inputRadius →
    uChart.forward p (u t) ∈ Ioo 0 outputRadius →
    vChart.forward p (v t) ∈ Ioo 0 outputRadius → dv ≠ 0 →
    (du / u t) / (dv / v t) = -A p (u t, v t) →
    (deriv (fun s ↦ uChart.forward p (u s)) t / uChart.forward p (u t)) /
      (deriv (fun s ↦ vChart.forward p (v s)) t / vChart.forward p (v t)) =
        -A p (0, 0) + normalizedError A uChart.inverse vChart.inverse p
          (uChart.forward p (u t), vChart.forward p (v t))
  positive_decay : ∀ c : ℝ, 0 < c → c < nuMin →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ boundRadius ∧
      ∀ p ∈ P, ∀ z ∈ Icc 0 δ ×ˢ Icc 0 δ,
        c ≤ A p (0, 0) - normalizedError A uChart.inverse vChart.inverse p z

private theorem common_inverse_rectangle {m : ℕ}
    (P Wu Wv : Set (Fin m → ℝ)) (hP : IsCompact P)
    (hWu : IsOpen Wu) (hWv : IsOpen Wv) (hPWu : P ⊆ Wu) (hPWv : P ⊆ Wv)
    (r du dv : ℝ) (hr : 0 < r) (hdu0 : 0 < du) (hdv0 : 0 < dv)
    (Gu Gv : (Fin m → ℝ) → ℝ → ℝ)
    (hGu : ContDiffOn ℝ ∞ (fun q ↦ Gu q.1 q.2) (Wu ×ˢ Ioo (-du) du))
    (hGv : ContDiffOn ℝ ∞ (fun q ↦ Gv q.1 q.2) (Wv ×ˢ Ioo (-dv) dv))
    (hjGu : ∀ p ∈ Wu, Gu p 0 = 0) (hjGv : ∀ p ∈ Wv, Gv p 0 = 0) :
    ∃ (W' : Set (Fin m → ℝ)) (d : ℝ), IsOpen W' ∧ P ⊆ W' ∧ 0 < d ∧
      ∀ p ∈ W', ∀ x ∈ Ioo (-d) d,
        ((p, x) ∈ (Wu ∩ Wv) ×ˢ Ioo (-min du dv) (min du dv) ∧
          Gu p x ∈ Ioo (-r) r) ∧ Gv p x ∈ Ioo (-r) r := by
  let S := (Wu ∩ Wv) ×ˢ Ioo (-min du dv) (min du dv)
  have hS : IsOpen S := (hWu.inter hWv).prod isOpen_Ioo
  have hGuS : ContDiffOn ℝ ∞ (fun q ↦ Gu q.1 q.2) S := hGu.mono (by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    exact ⟨hp.1, ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hx.1,
      lt_of_lt_of_le hx.2 (min_le_left _ _)⟩⟩)
  have hGvS : ContDiffOn ℝ ∞ (fun q ↦ Gv q.1 q.2) S := hGv.mono (by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    exact ⟨hp.2, ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hx.1,
      lt_of_lt_of_le hx.2 (min_le_right _ _)⟩⟩)
  let T := S ∩ (fun q ↦ Gu q.1 q.2) ⁻¹' Ioo (-r) r ∩
    (fun q ↦ Gv q.1 q.2) ⁻¹' Ioo (-r) r
  have hT : IsOpen T := by
    have ht := (hGuS.continuousOn.isOpen_inter_preimage hS (isOpen_Ioo (a := -r) (b := r))).inter
      (hGvS.continuousOn.isOpen_inter_preimage hS (isOpen_Ioo (a := -r) (b := r)))
    convert ht using 1
    ext q
    simp only [T, mem_inter_iff, mem_preimage]
    tauto
  have hPT : P ×ˢ {(0 : ℝ)} ⊆ T := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    rcases Set.mem_singleton_iff.mp hx with rfl
    have hGu0 := hjGu p (hPWu hp)
    have hGv0 := hjGv p (hPWv hp)
    exact ⟨⟨⟨⟨hPWu hp, hPWv hp⟩, ⟨by linarith [lt_min hdu0 hdv0], lt_min hdu0 hdv0⟩⟩,
      by simpa [hGu0] using (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr⟩)⟩,
      by simpa [hGv0] using (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr⟩)⟩
  obtain ⟨W', V', hW', hV', hPW', h0V', hW'V'⟩ :=
    generalized_tube_lemma hP isCompact_singleton hT hPT
  obtain ⟨d, hd, hdV'⟩ := Metric.mem_nhds_iff.mp
    (hV'.mem_nhds (h0V' (Set.mem_singleton 0)))
  have hcommon : ∀ p ∈ W', ∀ x ∈ Ioo (-d) d, (p, x) ∈ T := by
    intro p hp x hx
    exact hW'V' ⟨hp, hdV' (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hx)⟩
  exact ⟨W', d, hW', hPW', hd, hcommon⟩

private theorem normalized_error_smooth_and_axes {m : ℕ}
    (W : Set (Fin m → ℝ)) (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) {r d : ℝ} (hr : 0 < r)
    (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ) (U Vc : AxisChart W r d)
    (hA : ContDiffOn ℝ ∞ (fun q ↦ A q.1 q.2) Ω)
    (hdom : ∀ p ∈ W, ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, (p, z) ∈ Ω)
    (hpos : ∀ p ∈ W, ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, 0 < A p z) :
    ContDiffOn ℝ ∞ (fun q ↦ normalizedError A U.inverse Vc.inverse q.1 q.2)
      (W ×ˢ (Ioo (-d) d ×ˢ Ioo (-d) d)) ∧
    ∀ p ∈ W, ∀ x ∈ Ioo (-d) d,
      normalizedError A U.inverse Vc.inverse p (x, 0) = 0 ∧
      normalizedError A U.inverse Vc.inverse p (0, x) = 0 := by
  have hz0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  let D := W ×ˢ (Ioo (-d) d ×ˢ Ioo (-d) d)
  have hUs : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ U.inverse q.1 q.2.1) D :=
    U.inverse_smooth.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst)
      (fun q hq ↦ ⟨hq.1, hq.2.1⟩)
  have hVs : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ Vc.inverse q.1 q.2.2) D :=
    Vc.inverse_smooth.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd)
      (fun q hq ↦ ⟨hq.1, hq.2.2⟩)
  have hAs : ContDiffOn ℝ ∞
      (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ A q.1 (U.inverse q.1 q.2.1, Vc.inverse q.1 q.2.2)) D :=
    hA.comp (contDiffOn_fst.prodMk (hUs.prodMk hVs)) (fun q hq ↦
      hdom q.1 hq.1 _ ⟨U.inverse_mem _ hq.1 _ hq.2.1, Vc.inverse_mem _ hq.1 _ hq.2.2⟩)
  have hAu : ContDiffOn ℝ ∞
      (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ A q.1 (U.inverse q.1 q.2.1, 0)) D :=
    hA.comp (contDiffOn_fst.prodMk (hUs.prodMk contDiffOn_const)) (fun q hq ↦
      hdom q.1 hq.1 _ ⟨U.inverse_mem _ hq.1 _ hq.2.1, hz0⟩)
  have hAv : ContDiffOn ℝ ∞
      (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ A q.1 (0, Vc.inverse q.1 q.2.2)) D :=
    hA.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk hVs)) (fun q hq ↦
      hdom q.1 hq.1 _ ⟨hz0, Vc.inverse_mem _ hq.1 _ hq.2.2⟩)
  have hAn : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ A q.1 (0, 0)) D :=
    hA.comp (contDiffOn_fst.prodMk contDiffOn_const)
      (fun q hq ↦ hdom q.1 hq.1 _ ⟨hz0, hz0⟩)
  have hEs : ContDiffOn ℝ ∞ (fun q ↦ normalizedError A U.inverse Vc.inverse q.1 q.2) D :=
    hAn.sub (((hAn.pow 2).mul hAs).div (hAu.mul hAv) (fun q hq ↦
      mul_ne_zero (ne_of_gt (hpos q.1 hq.1 _ ⟨U.inverse_mem _ hq.1 _ hq.2.1, hz0⟩))
        (ne_of_gt (hpos q.1 hq.1 _ ⟨hz0, Vc.inverse_mem _ hq.1 _ hq.2.2⟩))))
  have haxes : ∀ p ∈ W, ∀ x ∈ Ioo (-d) d,
      normalizedError A U.inverse Vc.inverse p (x, 0) = 0 ∧
      normalizedError A U.inverse Vc.inverse p (0, x) = 0 := by
    intro p hp x hx
    have hn := ne_of_gt (hpos p hp (0, 0) ⟨hz0, hz0⟩)
    have ha := ne_of_gt (hpos p hp (U.inverse p x, 0) ⟨U.inverse_mem p hp x hx, hz0⟩)
    have hb := ne_of_gt (hpos p hp (0, Vc.inverse p x) ⟨hz0, Vc.inverse_mem p hp x hx⟩)
    simp only [normalizedError, U.inverse_zero p hp, Vc.inverse_zero p hp]
    constructor <;> field_simp <;> ring
  exact ⟨hEs, haxes⟩

private theorem normalize_orbit_derivative {m : ℕ}
    (W : Set (Fin m → ℝ)) (hW : IsOpen W) {r d : ℝ} (hr : 0 < r)
    (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ) (U Vc : AxisChart W r d)
    (hpos : ∀ p ∈ W, ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, 0 < A p z)
    (hlogu : ∀ p ∈ W, ∀ x ∈ Ioo 0 r,
      x * deriv (U.forward p) x / U.forward p x = A p (0, 0) / A p (x, 0))
    (hlogv : ∀ p ∈ W, ∀ x ∈ Ioo 0 r,
      x * deriv (Vc.forward p) x / Vc.forward p x = A p (0, x) / A p (0, 0))
    (p : Fin m → ℝ) (hp : p ∈ W) (u v : ℝ → ℝ) (t a b : ℝ)
    (hut : HasDerivAt u a t) (hvt : HasDerivAt v b t)
    (hu0 : u t ∈ Ioo 0 r) (hv0 : v t ∈ Ioo 0 r)
    (hU0 : U.forward p (u t) ∈ Ioo 0 d) (hV0 : Vc.forward p (v t) ∈ Ioo 0 d)
    (hb : b ≠ 0) (hab : (a / u t) / (b / v t) = -A p (u t, v t)) :
    (deriv (fun s ↦ U.forward p (u s)) t / U.forward p (u t)) /
      (deriv (fun s ↦ Vc.forward p (v s)) t / Vc.forward p (v t)) =
        -A p (0, 0) + normalizedError A U.inverse Vc.inverse p
          (U.forward p (u t), Vc.forward p (v t)) := by
  have hz0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hui : u t ∈ Ioo (-r) r := ⟨by linarith [hu0.1], hu0.2⟩
  have hvi : v t ∈ Ioo (-r) r := ⟨by linarith [hv0.1], hv0.2⟩
  have hUi : U.forward p (u t) ∈ Ioo (-d) d := ⟨(neg_lt_zero.mpr (hU0.1.trans hU0.2)).trans
    hU0.1, hU0.2⟩
  have hVi : Vc.forward p (v t) ∈ Ioo (-d) d := ⟨(neg_lt_zero.mpr (hV0.1.trans hV0.2)).trans
    hV0.1, hV0.2⟩
  have huD : HasDerivAt (U.forward p) (deriv (U.forward p) (u t)) (u t) :=
    ((U.forward_smooth.contDiffAt ((hW.prod isOpen_Ioo).mem_nhds ⟨hp, hui⟩)).comp
      (u t) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp) |>.hasDerivAt
  have hvD : HasDerivAt (Vc.forward p) (deriv (Vc.forward p) (v t)) (v t) :=
    ((Vc.forward_smooth.contDiffAt ((hW.prod isOpen_Ioo).mem_nhds ⟨hp, hvi⟩)).comp
      (v t) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp) |>.hasDerivAt
  have hn := ne_of_gt (hpos p hp (0, 0) ⟨hz0, hz0⟩)
  have ha0 := ne_of_gt (hpos p hp (u t, 0) ⟨hui, hz0⟩)
  have hb0 := ne_of_gt (hpos p hp (0, v t) ⟨hz0, hvi⟩)
  have hG' := ne_of_gt (Vc.forward_deriv_pos p hp (v t) hvi)
  have hchainu : deriv (fun s ↦ U.forward p (u s)) t =
      deriv (U.forward p) (u t) * a := (huD.comp t hut).deriv
  have hchainv : deriv (fun s ↦ Vc.forward p (v s)) t =
      deriv (Vc.forward p) (v t) * b := (hvD.comp t hvt).deriv
  rw [hchainu, hchainv]
  calc
    (deriv (U.forward p) (u t) * a / U.forward p (u t)) /
        (deriv (Vc.forward p) (v t) * b / Vc.forward p (v t)) =
        ((u t * deriv (U.forward p) (u t) / U.forward p (u t)) /
        (v t * deriv (Vc.forward p) (v t) / Vc.forward p (v t))) *
        ((a / u t) / (b / v t)) := by
          field_simp [ne_of_gt hu0.1, ne_of_gt hv0.1, ne_of_gt hU0.1,
            ne_of_gt hV0.1, hG', hb]
    _ = (A p (0, 0) / A p (u t, 0)) / (A p (0, v t) / A p (0, 0)) *
        (-A p (u t, v t)) := by rw [hlogu p hp _ hu0, hlogv p hp _ hv0, hab]
    _ = -A p (0, 0) + normalizedError A U.inverse Vc.inverse p
        (U.forward p (u t), Vc.forward p (v t)) := by
      simp only [normalizedError, U.inverse_forward p hp (u t) hui hUi,
        Vc.inverse_forward p hp (v t) hvi hVi]
      field_simp
      ring

private theorem positive_ratio_gap {m : ℕ} (P : Set (Fin m → ℝ))
    (ratio : (Fin m → ℝ) → ℝ) (error : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (radius M nuMin : ℝ) (hradius : 0 < radius) (hM : 0 ≤ M)
    (hmix : ∀ p ∈ P, ∀ z ∈ Icc 0 radius ×ˢ Icc 0 radius,
      |error p z| + |z.1 * deriv (fun x ↦ error p (x, z.2)) z.1| ≤ M * z.1 * z.2)
    (hbound : ∀ p ∈ P, nuMin ≤ ratio p) (c : ℝ) (_hc : 0 < c) (hcν : c < nuMin) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ radius ∧
      ∀ p ∈ P, ∀ z ∈ Icc 0 δ ×ˢ Icc 0 δ, c ≤ ratio p - error p z := by
  -- This choice also covers M = 0 without dividing by M.
  let δ := min radius (min 1 ((nuMin - c) / (M + 1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδd : δ ≤ radius := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδgap : δ ≤ (nuMin - c) / (M + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : (M + 1) * δ ≤ nuMin - c := by
    have hh := (le_div_iff₀ (by linarith : 0 < M + 1)).mp hδgap
    nlinarith only [hh]
  refine ⟨δ, hδ, hδd, ?_⟩
  intro p hp z hz
  have hm := hmix p hp z
    ⟨⟨hz.1.1, hz.1.2.trans hδd⟩, ⟨hz.2.1, hz.2.2.trans hδd⟩⟩
  have hxy : z.1 * z.2 ≤ δ := calc
    z.1 * z.2 ≤ δ * 1 := mul_le_mul hz.1.2 (hz.2.2.trans hδ1) hz.2.1 hδ.le
    _ = δ := mul_one _
  have hscale := mul_le_mul_of_nonneg_left hxy hM
  have herr : error p z ≤ M * δ := by
    have habs := le_abs_self (error p z)
    have hder := abs_nonneg
      (z.1 * deriv (fun U' ↦ error p (U', z.2)) z.1)
    nlinarith only [hm, habs, hder, hscale]
  have hνp := hbound p hp
  linarith

/-- Parameter-uniform axis normalization for the corrected forward saddle equation.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; an expansion of the orbit-equation
argument in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
Lemma 2.3, lines 265–267. DAG node: `G09B_AxisNormalization`. The proof dependencies
are `G09B_LogPrimitiveCoordinate` and `G09B_MixedAxisFactor`.

Proof: Positivity of `ν(p)=A(p,0,0)` on the compact parameter set follows from the
positive lower bound. Continuity and a finite cover provide an open parameter neighborhood
and one signed state rectangle inside Ω on which A is positive. If P is empty, take
the empty parameter neighborhood and arbitrary positive radii. In the nonempty case all
subsequent restrictions retain P. The two functions
`hᵤ(p,u)=ν(p)/A(p,u,0)` and `hᵥ(p,v)=A(p,0,v)/ν(p)` are smooth, positive, and equal
to one at zero. Apply G09B_LogPrimitiveCoordinate to each. For a generic such h, the
smooth quotient is `q(p,x)=∫₀¹ ∂ₓh(p,s*x) ds`, so `x*q=h-1`, including at zero.
The coordinate is `F(p,x)=x*exp(∫₀ˣ q(p,s) ds)`. Differentiating gives
`∂ₓF=h*exp(∫₀ˣ q)>0` and the zero jet `(0,1)`. Compactness gives uniform derivative
bounds near zero, and the intermediate value theorem supplies a common inverse interval.
The implicit function theorem and uniqueness of the increasing inverse give joint
smoothness of the inverse, whose zero jet is again `(0,1)`. Intersect parameter domains,
choose a common smaller input interval, and shrink the output interval to lie in both
restricted images. These restrictions retain all inverse identities and smoothness.

Use these coordinates as Φ and Ψ. Their logarithmic derivatives are hᵤ and hᵥ on
positive inputs. Along a curve as in `orbit_transport`, the chain rule gives transformed
logarithmic derivative `(hᵤ/hᵥ)*(-A)`, equal to
`-ν²*A(p,u,v)/(A(p,u,0)*A(p,0,v))`. The derivative of the transformed v coordinate
is nonzero because `dv≠0` and Ψ has positive derivative. The inverse identities identify
this rational expression with `-ν+normalizedError A Φ⁻¹ Ψ⁻¹` at the transformed point.
This also explains why no division by a zero coordinate or by `ν-1` is needed.

The defining rational expression is smooth on the full signed output rectangle, since
its inverse arguments lie in the original positive-coefficient rectangle. It vanishes
on V=0 and U=0 by substituting the zero inverse values and `A(p,0,0)=ν(p)`.
G09B_MixedAxisFactor therefore supplies `E=U*V*H` with H jointly smooth. On a smaller
closed output rectangle and P, compactness bounds `|H|≤B₀` and `|∂ᵤH|≤B₁`.
The identity `U*∂ᵤE=U*V*(H+U*∂ᵤH)` gives the mixed bound with
`M=2*B₀+boundRadius*B₁`, also on either axis. The coordinate lemma gives the quadratic
value and first-order derivative Taylor bounds for Φ, Ψ and both inverses. Minimize the
four radii, further shrink strictly inside the coordinate domains, and maximize constants
to obtain the common `taylorRadius` and `taylorConstant`.

Finally, for `0<c<nuMin`, choose a positive δ no larger than boundRadius and small enough
that `M*δ²≤nuMin-c`; if M=0, any such positive δ works. The mixed bound then implies
`ν-E≥c` on P and `[0,δ]²`. This proves every clause of Data without assuming an orbit
existence theorem or imposing a nonresonance condition. In particular ν=1 and 0<ν<1
are permitted, and the coordinates are smooth across zero even though the eventual
Dulac passage need not have a finite derivative at zero.
-/
theorem axis_normalization {m : ℕ} (P : Set (Fin m → ℝ)) (hP : IsCompact P)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (hA : ContDiffOn ℝ ∞ (fun q ↦ A q.1 q.2) Ω)
    (hzero : ∀ p ∈ P, (p, (0, 0)) ∈ Ω)
    (nuMin : ℝ) (hnuMin : 0 < nuMin) (hbound : ∀ p ∈ P, nuMin ≤ A p (0, 0)) :
    Nonempty (Data A P Ω nuMin) := by
  classical
  -- A compact tube gives one positive-coefficient rectangle for all parameters.
  let O := Ω ∩ (fun q ↦ A q.1 q.2) ⁻¹' Ioi 0
  have hO : IsOpen O := hA.continuousOn.isOpen_inter_preimage hΩ isOpen_Ioi
  have hPO : P ×ˢ {(0, 0)} ⊆ O := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact ⟨hzero p hp, lt_of_lt_of_le hnuMin (hbound p hp)⟩
  obtain ⟨W, V, hW, hV, hPW, h0V, hWV⟩ :=
    generalized_tube_lemma hP isCompact_singleton hO hPO
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (h0V (Set.mem_singleton (0, 0))))
  have hrect : ∀ p ∈ W, ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      (p, z) ∈ Ω ∧ 0 < A p z := by
    intro p hp z hz
    apply hWV
    refine ⟨hp, hRV ?_⟩
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt] using hz
  have h00 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hν : ∀ p ∈ W, 0 < A p (0, 0) := fun p hp ↦ (hrect p hp _ ⟨h00, h00⟩).2
  let hu := fun p x ↦ A p (0, 0) / A p (x, 0)
  let hv := fun p x ↦ A p (0, x) / A p (0, 0)
  have hs0 : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × ℝ ↦ A q.1 (0, 0))
      (W ×ˢ Ioo (-R) R) :=
    hA.comp (contDiffOn_fst.prodMk contDiffOn_const)
      (fun q hq ↦ (hrect q.1 hq.1 _ ⟨h00, h00⟩).1)
  have hsu : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × ℝ ↦ A q.1 (q.2, 0))
      (W ×ˢ Ioo (-R) R) :=
    hA.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      (fun q hq ↦ (hrect q.1 hq.1 _ ⟨hq.2, h00⟩).1)
  have hsv : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × ℝ ↦ A q.1 (0, q.2))
      (W ×ˢ Ioo (-R) R) :=
    hA.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
      (fun q hq ↦ (hrect q.1 hq.1 _ ⟨h00, hq.2⟩).1)
  obtain ⟨_, _, hFu, hju, hdu, hlu, Wu, ru, du, Gu, Cu, eu,
    hWu, hPWu, hWuW, hru, hruR, hdu0, hbud, hmu, _, _, hGu, hiu, hiu',
    hjGu, hdGu, hmGu, hCu, heu, heuru, heudu, htu⟩ :=
    LogPrimitiveCoordinate.log_primitive_coordinate P W hP hW hPW R hR hu
      (hs0.div hsu (fun q hq ↦ ne_of_gt (hrect q.1 hq.1 _ ⟨hq.2, h00⟩).2))
      (fun p hp x hx ↦ div_pos (hν p hp) (hrect p hp _ ⟨hx, h00⟩).2)
      (fun p hp ↦ div_self (ne_of_gt (hν p hp)))
  obtain ⟨_, _, hFv, hjv, hdv, hlv, Wv, rv, dv, Gv, Cv, ev,
    hWv, hPWv, hWvW, hrv, hrvR, hdv0, hbvd, hmv, _, _, hGv, hiv, hiv',
    hjGv, hdGv, hmGv, hCv, hev, hevrv, hevdv, htv⟩ :=
    LogPrimitiveCoordinate.log_primitive_coordinate P W hP hW hPW R hR hv
      (hsv.div hs0 (fun q hq ↦ ne_of_gt (hν q.1 hq.1)))
      (fun p hp x hx ↦ div_pos (hrect p hp _ ⟨h00, hx⟩).2 (hν p hp))
      (fun p hp ↦ div_self (ne_of_gt (hν p hp)))
  let r := min ru rv
  have hr : 0 < r := lt_min hru hrv
  have hrR : r < R := lt_of_le_of_lt (min_le_left _ _) hruR
  obtain ⟨W', d, hW', hPW', hd, hcommon⟩ :=
    common_inverse_rectangle P Wu Wv hP hWu hWv hPWu hPWv r du dv hr hdu0 hdv0
      Gu Gv hGu hGv (fun p hp ↦ (hjGu p hp).1) (fun p hp ↦ (hjGv p hp).1)
  have hd0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd⟩
  have hWW : W' ⊆ W := fun p hp ↦ hWuW (hcommon p hp 0 hd0).1.1.1.1
  have hWWu : W' ⊆ Wu := fun p hp ↦ (hcommon p hp 0 hd0).1.1.1.1
  have hWWv : W' ⊆ Wv := fun p hp ↦ (hcommon p hp 0 hd0).1.1.1.2
  have hruSub : Ioo (-r) r ⊆ Ioo (-ru) ru :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hrvSub : Ioo (-r) r ⊆ Ioo (-rv) rv :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hrSub : Ioo (-r) r ⊆ Ioo (-R) R :=
    Ioo_subset_Ioo (by linarith) hrR.le
  have hdSubu : ∀ p ∈ W', ∀ x ∈ Ioo (-d) d, x ∈ Ioo (-du) du := by
    intro p hp x hx
    have hh := (hcommon p hp x hx).1.1.2
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hh.1,
      lt_of_lt_of_le hh.2 (min_le_left _ _)⟩
  have hdSubv : ∀ p ∈ W', ∀ x ∈ Ioo (-d) d, x ∈ Ioo (-dv) dv := by
    intro p hp x hx
    have hh := (hcommon p hp x hx).1.1.2
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hh.1,
      lt_of_lt_of_le hh.2 (min_le_right _ _)⟩
  -- Restrict the total coordinate functions, preserving both inverse identities.
  let U : AxisChart W' r d := {
    forward := LogPrimitiveCoordinate.coordinate hu
    inverse := Gu
    forward_smooth := hFu.mono (fun q hq ↦ ⟨hWW hq.1, hrSub hq.2⟩)
    inverse_smooth := hGu.mono (fun q hq ↦ ⟨hWWu hq.1, hdSubu _ hq.1 _ hq.2⟩)
    forward_zero := fun p hp ↦ (hju p (hWW hp)).2.2.1
    inverse_zero := fun p hp ↦ (hjGu p (hWWu hp)).1
    forward_deriv_zero := fun p hp ↦ (hju p (hWW hp)).2.2.2
    inverse_deriv_zero := fun p hp ↦ (hjGu p (hWWu hp)).2
    forward_deriv_pos := fun p hp x hx ↦ (hdu p (hWW hp) x (hrSub hx)).2.2.2
    inverse_deriv_pos := fun p hp x hx ↦ (hdGu p (hWWu hp) x (hdSubu _ hp _ hx)).2
    forward_strictMono := fun p hp ↦ (hmu p (hWWu hp)).mono hruSub
    inverse_strictMono := fun p hp x hx y hy hxy ↦
      hmGu p (hWWu hp) (hdSubu _ hp _ hx) (hdSubu _ hp _ hy) hxy
    inverse_mem := fun p hp x hx ↦ (hcommon p hp x hx).1.2
    forward_inverse := fun p hp x hx ↦ (hiu p (hWWu hp) x (hdSubu _ hp _ hx)).2
    inverse_forward := fun p hp x hx hy ↦ hiu' p (hWWu hp) x (hruSub hx)
      (hdSubu _ hp _ hy) }
  let Vc : AxisChart W' r d := {
    forward := LogPrimitiveCoordinate.coordinate hv
    inverse := Gv
    forward_smooth := hFv.mono (fun q hq ↦ ⟨hWW hq.1, hrSub hq.2⟩)
    inverse_smooth := hGv.mono (fun q hq ↦ ⟨hWWv hq.1, hdSubv _ hq.1 _ hq.2⟩)
    forward_zero := fun p hp ↦ (hjv p (hWW hp)).2.2.1
    inverse_zero := fun p hp ↦ (hjGv p (hWWv hp)).1
    forward_deriv_zero := fun p hp ↦ (hjv p (hWW hp)).2.2.2
    inverse_deriv_zero := fun p hp ↦ (hjGv p (hWWv hp)).2
    forward_deriv_pos := fun p hp x hx ↦ (hdv p (hWW hp) x (hrSub hx)).2.2.2
    inverse_deriv_pos := fun p hp x hx ↦ (hdGv p (hWWv hp) x (hdSubv _ hp _ hx)).2
    forward_strictMono := fun p hp ↦ (hmv p (hWWv hp)).mono hrvSub
    inverse_strictMono := fun p hp x hx y hy hxy ↦
      hmGv p (hWWv hp) (hdSubv _ hp _ hx) (hdSubv _ hp _ hy) hxy
    inverse_mem := fun p hp x hx ↦ (hcommon p hp x hx).2
    forward_inverse := fun p hp x hx ↦ (hiv p (hWWv hp) x (hdSubv _ hp _ hx)).2
    inverse_forward := fun p hp x hx hy ↦ hiv' p (hWWv hp) x (hrvSub hx)
      (hdSubv _ hp _ hy) }
  have hdom : ∀ p ∈ W', ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, (p, z) ∈ Ω :=
    fun p hp z hz ↦ (hrect p (hWW hp) z ⟨hrSub hz.1, hrSub hz.2⟩).1
  have hpos : ∀ p ∈ W', ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r, 0 < A p z :=
    fun p hp z hz ↦ (hrect p (hWW hp) z ⟨hrSub hz.1, hrSub hz.2⟩).2
  have hlogu : ∀ p ∈ W', ∀ x ∈ Ioo 0 r,
      x * deriv (U.forward p) x / U.forward p x = A p (0, 0) / A p (x, 0) :=
    fun p hp x hx ↦ hlu p (hWW hp) x ⟨hx.1, lt_trans hx.2 hrR⟩
  have hlogv : ∀ p ∈ W', ∀ x ∈ Ioo 0 r,
      x * deriv (Vc.forward p) x / Vc.forward p x = A p (0, x) / A p (0, 0) :=
    fun p hp x hx ↦ hlv p (hWW hp) x ⟨hx.1, lt_trans hx.2 hrR⟩
  obtain ⟨hEs, haxes⟩ :=
    normalized_error_smooth_and_axes W' Ω hr A U Vc hA hdom hpos
  -- The mixed-factor theorem supplies the bound for the actual normalized error.
  obtain ⟨_, _, _, hmixed⟩ := MixedAxisFactor.mixed_axis_factor P W' hP hW' hPW' d hd
    (normalizedError A U.inverse Vc.inverse) hEs haxes
  obtain ⟨B0, B1, hB0, hB1, hB, _, _, hmix⟩ := hmixed (d / 2) (by linarith) (by linarith)
  let M := 2 * B0 + (d / 2) * B1
  let e := min (min eu ev) (min r d) / 2
  have he : 0 < e := by dsimp [e]; positivity
  have heeu : e ≤ eu := by
    dsimp [e]
    linarith [min_le_left eu ev,
      min_le_left (min eu ev) (min r d), lt_min heu hev]
  have heev : e ≤ ev := by
    dsimp [e]
    linarith [min_le_right eu ev,
      min_le_left (min eu ev) (min r d), lt_min heu hev]
  have her : e < r := by
    dsimp [e]
    linarith [min_le_left r d,
      min_le_right (min eu ev) (min r d), lt_min hr hd]
  have hed : e < d := by
    dsimp [e]
    linarith [min_le_right r d,
      min_le_right (min eu ev) (min r d), lt_min hr hd]
  have htaylor : ∀ f : (Fin m → ℝ) → ℝ → ℝ,
      (f = U.forward ∨ f = Vc.forward ∨ f = U.inverse ∨ f = Vc.inverse) →
      ∀ p ∈ P, ∀ x ∈ Icc (-e) e,
        |f p x - x| ≤ max Cu Cv * x ^ 2 ∧ |deriv (f p) x - 1| ≤ max Cu Cv * |x| := by
    intro f hf p hp x hx
    have hxu : x ∈ Icc (-eu) eu := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxv : x ∈ Icc (-ev) ev := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have tU := fun g hg ↦ htu g hg p hp x hxu
    have tV := fun g hg ↦ htv g hg p hp x hxv
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨(tU _ (Or.inl rfl)).1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)),
          (tU _ (Or.inl rfl)).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))⟩
      | exact ⟨(tV _ (Or.inl rfl)).1.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)),
          (tV _ (Or.inl rfl)).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg x))⟩
      | exact ⟨(tU _ (Or.inr rfl)).1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)),
          (tU _ (Or.inr rfl)).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))⟩
      | exact ⟨(tV _ (Or.inr rfl)).1.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)),
          (tV _ (Or.inr rfl)).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg x))⟩
  refine ⟨{
    parameters := W', parameters_open := hW', parameters_contains := hPW'
    inputRadius := r, outputRadius := d, inputRadius_pos := hr, outputRadius_pos := hd
    domain_contains := hdom, coefficient_pos := hpos, uChart := U, vChart := Vc
    u_log_derivative := hlogu, v_log_derivative := hlogv
    error_smooth := hEs, error_axes := haxes
    boundRadius := d / 2, boundRadius_pos := by linarith, boundRadius_lt := by linarith
    bound := M, bound_nonneg := hB, mixed_bound := hmix
    taylorRadius := e, taylorRadius_pos := he
    taylorRadius_lt_input := her, taylorRadius_lt_output := hed
    taylorConstant := max Cu Cv, taylorConstant_nonneg := hCu.trans (le_max_left _ _)
    taylor := htaylor
    orbit_transport := ?_, positive_decay := ?_ }⟩
  · exact normalize_orbit_derivative W' hW' hr A U Vc hpos hlogu hlogv
  · exact positive_ratio_gap P (fun p ↦ A p (0, 0)) (normalizedError A U.inverse Vc.inverse)
      (d / 2) M nuMin (by positivity) hB hmix hbound

end Hilbert16.AxisNormalization
