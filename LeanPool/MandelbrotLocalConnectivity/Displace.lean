/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import LeanPool.MandelbrotLocalConnectivity.MovingC
public import LeanPool.MandelbrotLocalConnectivity.Cusps

/-!
# [Jas26b, Lemma 7.1(b)]: the displacement of an equivariant quasi-isometry

This file proves `MLC.Moving.Displacement` (`MLC/MovingC.lean`), which was an ACCEPTED input:
`MLC.Displace.displacement`. No hypothesis is used.

A `C`-quasi-isometry `r` of the disk that commutes with the covering group of the plane without a
finite set moves every point by at most
`CC C`; the bound does not depend on the set, on the base point or on the covering.

**Difference from the paper.** The paper extends `r` to the circle, shows that the extension fixes
the parabolic fixed points, that these are
dense, and uses compactness of the normalized `9`-quasiconformal maps. Here `r` is only a
continuous quasi-isometry into the disk, and neither
the boundary extension nor cusps nor compactness is used:

1. `stab`: stability of quasi-geodesic segments of the half-plane, with an explicit bound that
does not depend on how far the ends are
   moved, for points far from the ends (the projection to a geodesic contracts exponentially away
   from it, `sinh_lg`).
2. `dense`: the orbit of `0` under the covering group accumulates at every point of the circle.
Otherwise a rational function that vanishes on
   the finite set and at infinity would give, on a cap of the disk, a holomorphic function that
   tends to `0` on the arc (`cap_zero`).
3. `core`: orbit points are all moved by the same distance as `0`. For orbit points `x`, `y` near
`ζ` and `-ζ` the point `r 0` has a
   bounded excess over `[x, y]`; the limits for `ζ = 1` and `ζ = i` bound the distance from `r 0`
   to `0`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MLC.Displace
open UpperHalfPlane

/-! ## 1. Distances from the imaginary axis of the half-plane -/

/-- the point `i e^t` of the imaginary axis -/
noncomputable def P (t : ℝ) : ℍ := UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t)

lemma dist_P (s t : ℝ) : dist (P s) (P t) = |s - t| := by
  rw [← Real.dist_eq]; exact (isometry_vertical_line 0).dist_eq s t

lemma P_cont : Continuous P := (isometry_vertical_line 0).continuous

lemma nz (z : ℍ) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero

/-- the position on the axis of the projection of `z` -/
noncomputable def lg (z : ℍ) : ℝ := Real.log ‖(z : ℂ)‖

/-- the reciprocal of the hyperbolic cosine of the distance from the axis -/
noncomputable def ang (z : ℍ) : ℝ := z.im / ‖(z : ℂ)‖

lemma ang_pos (z : ℍ) : 0 < ang z := div_pos z.im_pos (nz z)
lemma ang_le (z : ℍ) : ang z ≤ 1 := by
  rw [ang, div_le_one (nz z)]; exact (le_abs_self _).trans (Complex.abs_im_le_norm (z : ℂ))

lemma lg_P (t : ℝ) : lg (P t) = t :=
  by
  have : ((P t : ℍ) : ℂ) = ((Real.exp t : ℝ) : ℂ) * Complex.I :=
    by
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, Complex.I_re, mul_zero]; rfl
    · simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]; rfl
  rw [lg, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos t).le, Real.log_exp]

lemma ang_cont : Continuous ang := by
  unfold ang
  exact continuous_im.div (continuous_coe.norm) fun z => (nz z).ne'

/-- the distance from a point of the axis -/
lemma cosh_P (z : ℍ) (s : ℝ) : Real.cosh (dist z (P s)) = Real.cosh (lg z - s) / ang z :=
  by
  have ha := nz z
  have hy := z.im_pos
  have he := Real.exp_pos s
  have h1 :
    dist (z : ℂ) (P s) ^ 2 = ‖(z : ℂ)‖ ^ 2 - 2 * z.im * Real.exp s + Real.exp s ^ 2 :=
    by
    rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    have e1 : ((P s : ℍ) : ℂ).re = 0 := rfl
    have e2 : ((P s : ℍ) : ℂ).im = Real.exp s := rfl
    rw [Complex.sub_re, Complex.sub_im, e1, e2, ← coe_im]; ring
  have h2 : (P s).im = Real.exp s := rfl
  rw [cosh_dist, h1, h2, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, lg,
    Real.exp_log ha, ang]
  field_simp; ring

lemma ang_ge {z : ℍ} (s : ℝ) : 1 / ang z ≤ Real.cosh (dist z (P s)) := by
  rw [cosh_P]; have := ang_pos z; have := Real.one_le_cosh (lg z - s); gcongr

lemma le_exp_cosh {d x : ℝ} (h : Real.cosh d ≤ x) : d ≤ Real.log (2 * x) := by
  have h1 : Real.exp d ≤ 2 * x := by rw [Real.cosh_eq] at h; linarith [Real.exp_pos (-d)]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).2 h1

/-- the projection is the nearest point -/
lemma proj_le (z : ℍ) (s : ℝ) : dist z (P (lg z)) ≤ dist z (P s) := by
  have h : Real.cosh (dist z (P (lg z))) ≤ Real.cosh (dist z (P s)) := by
    rw [cosh_P, sub_self, Real.cosh_zero]; exact ang_ge s
  simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 h

lemma proj_log {z : ℍ} {ε : ℝ} (hε : 0 < ε) (h : ε ≤ ang z) :
    dist z (P (lg z)) ≤ Real.log (2 / ε) :=
  by
  have h1 : Real.cosh (dist z (P (lg z))) ≤ 1 / ε := by
    rw [cosh_P, sub_self, Real.cosh_zero]; gcongr
  have := le_exp_cosh h1
  rwa [mul_one_div] at this

/-- **The projection to the axis contracts**, by the factor `ang` far from the axis -/
lemma sinh_lg (z w : ℍ) :
    Real.sinh (|lg z - lg w| / 2) ≤ Real.sinh (dist z w / 2) * √(ang z * ang w) :=
  by
  have key :
    ∀ z w : ℍ,
      lg w ≤ lg z →
        Real.sinh ((lg z - lg w) / 2) ≤ Real.sinh (dist z w / 2) * √(ang z * ang w) :=
    fun z w h => by
    have ha := nz z
    have hb := nz w
    have hy := z.im_pos
    have hy' := w.im_pos
    set p := Real.exp (lg z / 2) with hp
    set q := Real.exp (lg w / 2) with hq
    have hp0 : 0 < p := Real.exp_pos _
    have hq0 : 0 < q := Real.exp_pos _
    have e1 : ‖(z : ℂ)‖ = p ^ 2 := by
      rw [hp, ← Real.exp_natCast_mul]; push_cast
      rw [mul_div_cancel₀ _ two_ne_zero, lg, Real.exp_log ha]
    have e2 : ‖(w : ℂ)‖ = q ^ 2 := by rw [hq,
        ← Real.exp_natCast_mul]; push_cast; rw [mul_div_cancel₀ _
        two_ne_zero, lg, Real.exp_log hb]
    have e3 : Real.sinh ((lg z - lg w) / 2) = (p ^ 2 - q ^ 2) / (2 * (p * q)) :=
      by
      rw [Real.sinh_eq, show -((lg z - lg w) / 2) = lg w / 2 - lg z / 2 by ring,
        show (lg z - lg w) / 2 = lg z / 2 - lg w / 2 by ring, Real.exp_sub, Real.exp_sub, ←
        hp, ← hq]
      field_simp
    have e4 : √(ang z * ang w) = √(z.im * w.im) / (p * q) := by
      rw [ang, ang, e1, e2, div_mul_div_comm, Real.sqrt_div (by positivity), ← mul_pow,
        Real.sqrt_sq (by positivity)]
    have h5 : p ^ 2 - q ^ 2 ≤ dist (z : ℂ) w := by
      rw [← e1, ← e2, dist_eq_norm]
      exact norm_sub_norm_le _ _
    have h6 : 0 < √(z.im * w.im) := Real.sqrt_pos.2 (by positivity)
    rw [e3, e4, sinh_half_dist]
    calc
      (p ^ 2 - q ^ 2) / (2 * (p * q)) ≤ dist (z : ℂ) w / (2 * (p * q)) := by gcongr
      _ = _ := by field_simp
  rcases le_total (lg w) (lg z) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key z w h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), dist_comm, mul_comm (ang z)];
    exact key w z h

lemma lg_le (z w : ℍ) : |lg z - lg w| ≤ dist z w :=
  by
  have h1 : √(ang z * ang w) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [ang_le z, ang_le w, ang_pos z, ang_pos w])
  have h2 : 0 ≤ Real.sinh (dist z w / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  have h3 : Real.sinh (|lg z - lg w| / 2) ≤ Real.sinh (dist z w / 2) :=
    (sinh_lg z w).trans (mul_le_of_le_one_right h2 h1)
  linarith [Real.sinh_le_sinh.1 h3]

lemma lg_far {z w : ℍ} {ε ρ : ℝ} (hz : ang z ≤ ε) (hw : ang w ≤ ε) (h : dist z w ≤ 2 * ρ) :
    |lg z - lg w| ≤ 2 * Real.sinh ρ * ε :=
  by
  have h0 : 0 ≤ ε := (ang_pos z).le.trans hz
  have h1 : √(ang z * ang w) ≤ ε := by
    rw [Real.sqrt_le_left h0, sq]; exact mul_le_mul hz hw (ang_pos w).le h0
  have h2 : Real.sinh (dist z w / 2) ≤ Real.sinh ρ := Real.sinh_le_sinh.2 (by linarith)
  have h3 : 0 ≤ Real.sinh (dist z w / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  have h4 : |lg z - lg w| / 2 ≤ Real.sinh (|lg z - lg w| / 2) :=
    Real.self_le_sinh_iff.2 (by positivity)
  have h5 := (sinh_lg z w).trans (mul_le_mul h2 h1 (Real.sqrt_nonneg _) (h3.trans h2))
  linarith

/-! ## 2. Stability of quasi-geodesic segments -/

/-- a chain far from the axis has a short projection -/
lemma chain {b : ℝ → ℍ} {ε ρ : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) :
    ∀ (n : ℕ) (s t : ℝ),
      s ≤ t →
        t - s ≤ n →
          (∀ p ∈ Icc s t, ang (b p) ≤ ε) →
            (∀ p ∈ Icc s t, ∀ q ∈ Icc s t, |p - q| ≤ 1 → dist (b p) (b q) ≤ 2 * ρ) →
              |lg (b s) - lg (b t)| ≤ n * (2 * Real.sinh ρ * ε)
  | 0, s, t, h, hn, _, _ =>
    by
    have : s = t := by push_cast at hn; linarith
    simp [this]
  | n + 1, s, t, h, hn, ha, hd => by
    push_cast at hn
    have h1 : s ≤ max s (t - 1) := le_max_left _ _
    have h2 : max s (t - 1) ≤ t := max_le h (by linarith)
    have h3 :=
      chain hρ hε n s (max s (t - 1)) h1
        (by
          rcases le_total s (t - 1) with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h', sub_self]; positivity)
        (fun p hp => ha p ⟨hp.1, hp.2.trans h2⟩) fun p hp q hq =>
        hd p ⟨hp.1, hp.2.trans h2⟩ q ⟨hq.1, hq.2.trans h2⟩
    have h4 := lg_far (ha _ ⟨h1, h2⟩) (ha t ⟨h, le_rfl⟩) (hd _ ⟨h1, h2⟩ t ⟨h, le_rfl⟩ (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)];
            linarith [le_max_right s (t - 1)]))
    push_cast
    have := abs_sub_le (lg (b s)) (lg (b (max s (t - 1)))) (lg (b t))
    linarith

/-- the last time before `p₀` at which `F ≥ ε` -/
lemma exit {F : ℝ → ℝ} {ε a p₀ : ℝ} (hF : ContinuousOn F (Icc a p₀)) (ha : a ≤ p₀)
    (h : F p₀ < ε) : ∃ s ∈ Icc a p₀, (s = a ∨ ε ≤ F s) ∧ ∀ q ∈ Icc s p₀, F q ≤ ε :=
  by
  by_cases hne : (Icc a p₀ ∩ F ⁻¹' Ici ε).Nonempty
  · have hc : IsCompact (Icc a p₀ ∩ F ⁻¹' Ici ε) :=
      isCompact_Icc.of_isClosed_subset
        (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hc.exists_isGreatest hne
    have h4 : ∀ q ∈ Ioc s p₀, F q ≤ ε := fun q hq => by
      by_contra! h5
      exact absurd (h3 ⟨⟨h1.1.trans hq.1.le, hq.2⟩, h5.le⟩) (not_le.2 hq.1)
    have h5 : s < p₀ :=
      lt_of_le_of_ne h1.2 fun e => by rw [e] at h2; exact absurd h (not_lt.2 h2)
    refine ⟨s, h1, Or.inr h2, fun q hq => ?_⟩
    rcases eq_or_lt_of_le hq.1 with e | e
    · subst e
      have h6 : Tendsto F (𝓝[Ioc s p₀] s) (𝓝 (F s)) :=
        (hF s h1).mono_left (nhdsWithin_mono _ fun x hx => ⟨h1.1.trans hx.1.le, hx.2⟩)
      have : (𝓝[Ioc s p₀] s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h5.ne]; exact ⟨le_rfl, h5.le⟩
      exact le_of_tendsto h6 (eventually_mem_nhdsWithin.mono h4)
    · exact h4 q ⟨e, hq.2⟩
  · refine ⟨a, ⟨le_rfl, ha⟩, Or.inl rfl, fun q hq => ?_⟩
    by_contra! h5; exact hne ⟨q, hq, h5.le⟩

/-- The positive smallness threshold for the displacement estimates. -/
noncomputable def eps (C : ℝ) : ℝ := 1 / (4 * C * Real.sinh C)
/-- The logarithmic threshold derived from the displacement smallness bound. -/
noncomputable def TT (C : ℝ) : ℝ := Real.log (2 / eps C)
/-- the radius of stability -/
noncomputable def RR (C : ℝ) : ℝ := TT C + C * (1 + (2 * C * (1 + 2 * TT C) + 1))

lemma eps_pos {C : ℝ} (hC : 1 ≤ C) : 0 < eps C := by
  have : 0 < Real.sinh C := Real.sinh_pos_iff.2 (by linarith)
  unfold eps; positivity

lemma TT_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ TT C := by
  have h1 : 1 ≤ Real.sinh C := hC.trans (Real.self_le_sinh_iff.2 (by linarith))
  refine Real.log_nonneg ((one_le_div (eps_pos hC)).2 ?_)
  rw [eps, div_le_iff₀ (by positivity)]; nlinarith

/-- **Stability of quasi-geodesics.** `b` is a quasi-geodesic whose ends are at distance at most
`M` from the ends of the segment `[P 0, P ℓ]`. A point whose
parameter is far (in terms of `M`) from both ends lies at distance at most `RR C` from the axis;
this bound does not depend on `M`. -/
theorem stab {C M ℓ : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M) {b : ℝ → ℍ} (hb : ContinuousOn b (Icc 0 ℓ))
    (h1 : ∀ p ∈ Icc 0 ℓ, ∀ q ∈ Icc 0 ℓ, dist (b p) (b q) ≤ C * (1 + |p - q|))
        (h2 : ∀ p ∈ Icc 0 ℓ, ∀ q ∈ Icc 0 ℓ, |p - q| ≤ C * (1 + dist (b p) (b q)))
    (e0 : dist (b 0) (P 0) ≤ M) (e1 : dist (b ℓ) (P ℓ) ≤ M) {p₀ : ℝ} (g0 : 2 * C * (1 + 2
        * (TT C + M)) + 1 < p₀)
    (g1 : 2 * C * (1 + 2 * (TT C + M)) + 1 < ℓ - p₀) : dist (b p₀) (P (lg (b p₀))) ≤ RR C := by
  have hT := TT_nonneg hC
  have hε := eps_pos hC
  have hsC : 0 < Real.sinh C := Real.sinh_pos_iff.2 (by linarith)
  have hK : 0 ≤ 2 * C * (1 + 2 * (TT C + M)) + 1 := by positivity
  rcases le_or_gt (eps C) (ang (b p₀)) with h | h
  · refine (proj_log hε h).trans ?_
    change TT C ≤ RR C
    unfold RR; have : 0 ≤ C * (1 + (2 * C * (1 + 2 * TT C) + 1)) := by positivity
    linarith
  have hF : ContinuousOn (fun p => ang (b p)) (Icc 0 ℓ) := ang_cont.comp_continuousOn hb
  obtain ⟨s, hs, hs1, hs2⟩ := exit (F := fun p => ang (b p)) (hF.mono (Icc_subset_Icc
      le_rfl (by linarith))) (by linarith : 0 ≤ p₀) h
  obtain ⟨t', ht, ht1, ht2⟩ := exit (F := fun p => ang (b (-p))) (a := -ℓ) (p₀ := -p₀)
    (hF.comp (f := fun p : ℝ => -p) (by fun_prop) fun x hx => ⟨by linarith [hx.2],
        by linarith [hx.1]⟩) (by linarith) (by simpa using h)
  obtain ⟨t, rfl⟩ : ∃ t, t' = -t := ⟨-t', by simp⟩
  simp only [neg_neg] at ht1 ht2
  have ht' : t ∈ Icc p₀ ℓ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht2' : ∀ q ∈ Icc p₀ t, ang (b q) ≤ eps C := fun q hq => by
    have := ht2 (-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩; simpa using this
  have hst : s ≤ t := hs.2.trans ht'.1
  have hsI : s ∈ Icc 0 ℓ := ⟨hs.1, hst.trans ht'.2⟩
  have htI : t ∈ Icc 0 ℓ := ⟨hs.1.trans hst, ht'.2⟩
  have hsub : ∀ p ∈ Icc s t, p ∈ Icc 0 ℓ := fun p hp => ⟨hs.1.trans hp.1, hp.2.trans ht'.2⟩
  have hall : ∀ p ∈ Icc s t, ang (b p) ≤ eps C := fun p hp => by
    rcases le_total p p₀ with h' | h'
    · exact hs2 p ⟨hp.1, h'⟩
    · exact ht2' p ⟨h', hp.2⟩
  -- the length of the excursion
  have hlen : |lg (b s) - lg (b t)| ≤ (t - s + 1) / (2 * C) := by
    have hn := Nat.le_ceil (t - s)
    have hn' := (Nat.ceil_lt_add_one (sub_nonneg.2 hst)).le
    refine (chain (ρ := C) (by linarith) hε.le ⌈t - s⌉₊ s t hst hn hall fun p hp q hq hpq
        => (h1 p (hsub p hp) q (hsub q hq)).trans (by nlinarith)).trans ?_
    have e : 2 * Real.sinh C * eps C = 1 / (2 * C) := by unfold eps; field_simp; ring
    rw [e, mul_one_div]; gcongr
  have hexc : ∀ {A : ℝ}, dist (b s) (P (lg (b s))) ≤ A → dist (b t) (P (lg (b t)))
      ≤ A → t - s ≤ 2 * C * (1 + 2 * A) + 1 := fun {A} h3 h4 => by
    have h5 := h2 t htI s hsI
    rw [abs_of_nonneg (sub_nonneg.2 hst)] at h5
    have h6 : dist (b t) (b s) ≤ A + (t - s + 1) / (2 * C) + A := by
      have a1 := dist_triangle4 (b t) (P (lg (b t))) (P (lg (b s))) (b s)
      rw [dist_P, dist_comm (P (lg (b s))), abs_sub_comm] at a1; linarith
    have h7 : t - s ≤ C * (1 + (A + (t - s + 1) / (2 * C) + A)) := h5.trans (by gcongr)
    have h8 : C * (1 + (A + (t - s + 1) / (2 * C) + A)) = C * (1 + 2 * A) + (t - s + 1)
        / 2 := by field_simp; ring
    rw [h8] at h7; linarith
  have hsT : s = 0 ∨ dist (b s) (P (lg (b s))) ≤ TT C := hs1.imp id fun h => proj_log hε h
  have htT : t = ℓ ∨ dist (b t) (P (lg (b t))) ≤ TT C := ht1.imp (fun h => by linarith)
      fun h => proj_log hε h
  have hsM : dist (b s) (P (lg (b s))) ≤ TT C + M := by
    rcases hsT with e | e
    · rw [e]; exact ((proj_le _ 0).trans e0).trans (by linarith)
    · linarith
  have htM : dist (b t) (P (lg (b t))) ≤ TT C + M := by
    rcases htT with e | e
    · rw [e]; exact ((proj_le _ ℓ).trans e1).trans (by linarith)
    · linarith
  have h3 := hexc hsM htM
  have hs3 := hsT.resolve_left fun e => by rw [e] at h3; linarith [ht'.1]
  have ht3 := htT.resolve_left fun e => by rw [e] at h3; linarith [hs.2]
  have h4 := hexc hs3 ht3
  have h5 := h1 p₀ (hsub p₀ ⟨hs.2, ht'.1⟩) s hsI
  rw [abs_of_nonneg (sub_nonneg.2 hs.2)] at h5
  have h6 : dist (b p₀) (b s) ≤ C * (1 + (2 * C * (1 + 2 * TT C) + 1)) :=
      h5.trans (by gcongr; linarith [ht'.1])
  calc _ ≤ dist (b p₀) (P (lg (b s))) := proj_le _ _
    _ ≤ _ := dist_triangle _ (b s) _
    _ ≤ RR C := by unfold RR; linarith

/-- a point with a small excess over `[P 0, P ℓ]` is close to the axis -/
lemma near_axis {o : ℍ} {ℓ κ : ℝ} (hκ : dist o (P 0) + dist o (P ℓ) ≤ ℓ + κ) :
    dist o (P (lg o)) ≤ 2 * Real.log 2 + κ / 2 :=
  by
  have ha := ang_pos o
  have h0 : ∀ x : ℝ, Real.exp x / 2 ≤ Real.cosh x := fun x => by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have h1 : ∀ s : ℝ, Real.cosh (lg o - s) / ang o ≤ Real.exp (dist o (P s)) := fun s =>
    by
    have :=
      Real.exp_le_exp.2
        (show -dist o (P s) ≤ dist o (P s) by linarith [dist_nonneg (x := o) (y := P s)])
    rw [← cosh_P, Real.cosh_eq]; linarith
  have h2 :
    (Real.exp (lg o) / 2 / ang o) * (Real.exp (ℓ - lg o) / 2 / ang o) ≤ Real.exp (ℓ + κ) :=
    by
    refine le_trans ?_ (Real.exp_le_exp.2 hκ)
    rw [Real.exp_add]
    have a1 := h1 0; have a2 := h1 ℓ
    rw [sub_zero] at a1
    rw [← Real.cosh_neg, neg_sub] at a2
    gcongr
    · exact le_trans (by gcongr; exact h0 _) a1
    · exact le_trans (by gcongr; exact h0 _) a2
  have h3 : (1 / ang o) ^ 2 ≤ (2 * Real.exp (κ / 2)) ^ 2 :=
    by
    have e1 :
      (Real.exp (lg o) / 2 / ang o) * (Real.exp (ℓ - lg o) / 2 / ang o) =
        Real.exp ℓ * (1 / ang o) ^ 2 / 4 :=
      by rw [Real.exp_sub]; field_simp; ring
    have e2 : (2 * Real.exp (κ / 2)) ^ 2 = 4 * Real.exp κ := by
      rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero]; ring
    rw [e1, Real.exp_add] at h2
    rw [e2]
    have := Real.exp_pos ℓ
    by_contra! h; nlinarith
  have h4 : 1 / ang o ≤ 2 * Real.exp (κ / 2) := le_of_sq_le_sq h3 (by positivity)
  have h5 :=
    le_exp_cosh (d := dist o (P (lg o))) (x := 2 * Real.exp (κ / 2))
      (by rw [cosh_P, sub_self, Real.cosh_zero]; exact h4)
  refine h5.trans (le_of_eq ?_)
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp];
  ring

/-- The final displacement bound in terms of the geometric constant and distortion. -/
noncomputable def GG (C κ : ℝ) : ℝ := RR C + C * (1 + (2 * Real.log 2 + κ / 2))

/--
**The image of a point near the middle of a long segment has bounded excess over the segment.**
The bound does not depend on `M`.
-/
theorem excess {C κ M : ℝ} (hC : 1 ≤ C) (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    ∃ L : ℝ,
      ∀ (ρ : ℍ → ℍ) (ℓ : ℝ) (o : ℍ),
        0 ≤ ℓ →
          Continuous (fun t => ρ (P t)) →
            (∀ z w, dist (ρ z) (ρ w) ≤ C * (1 + dist z w)) →
              (∀ z w, dist z w ≤ C * (1 + dist (ρ z) (ρ w))) →
                dist (ρ (P 0)) (P 0) ≤ M →
                  dist (ρ (P ℓ)) (P ℓ) ≤ M →
                    dist (ρ o) o ≤ M →
                      dist o (P 0) + dist o (P ℓ) ≤ ℓ + κ →
                        L < dist o (P 0) →
                          L < dist o (P ℓ) →
                            dist (ρ o) (P 0) + dist (ρ o) (P ℓ) ≤ ℓ + 2 * GG C κ :=
  by
  set δ := 2 * Real.log 2 + κ / 2 with hδ
  have hδ0 : 0 ≤ δ := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  have hT := TT_nonneg hC
  have hG : 0 ≤ GG C κ := by unfold GG RR; positivity
  set K := 2 * C * (1 + 2 * (TT C + M)) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + δ + κ + GG C κ + M + δ, fun ρ ℓ o hℓ hc h1 h2 e0 e1 e2 he l0 l1 => ?_⟩
  have hn := near_axis he
  rw [← hδ] at hn
  set X := lg o with hX
  have a0 : dist o (P 0) ≤ δ + |X| := by
    have := dist_triangle o (P X) (P 0)
    rw [dist_P, sub_zero] at this
    linarith
  have a1 : dist o (P ℓ) ≤ δ + |X - ℓ| := by
    have := dist_triangle o (P X) (P ℓ)
    rw [dist_P] at this; linarith
  have b0 : |X| ≤ dist o (P 0) := by have := lg_le o (P 0); rwa [lg_P, sub_zero] at this
  have b1 : |X - ℓ| ≤ dist o (P ℓ) := by have := lg_le o (P ℓ); rwa [lg_P] at this
  have hX0 : 0 ≤ X := by
    by_contra! h
    rw [abs_of_neg h] at a0 b0
    rw [abs_of_neg (by linarith : X - ℓ < 0)] at b1
    linarith
  have hX1 : X ≤ ℓ := by
    by_contra! h
    rw [abs_of_nonneg hX0] at b0
    rw [abs_of_pos (by linarith : 0 < X - ℓ)] at a1 b1
    linarith
  rw [abs_of_nonneg hX0] at a0
  rw [abs_of_nonpos (by linarith : X - ℓ ≤ 0)] at a1
  have hs :=
    stab hC hM (b := fun t => ρ (P t)) hc.continuousOn
      (fun p _ q _ => by have := h1 (P p) (P q); rwa [dist_P] at this)
      (fun p _ q _ => by have := h2 (P p) (P q); rwa [dist_P] at this) e0 e1 (p₀ := X)
      (by linarith) (by linarith)
  set Z := lg (ρ (P X)) with hZ
  have hg : dist (ρ o) (P Z) ≤ GG C κ :=
    by
    have c1 := dist_triangle (ρ o) (ρ (P X)) (P Z)
    have c2 : dist (ρ o) (ρ (P X)) ≤ C * (1 + δ) := (h1 _ _).trans (by gcongr)
    unfold GG; rw [← hδ]; linarith
  have hZX : |Z - X| ≤ GG C κ + M + δ :=
    by
    rw [← dist_P]
    have := dist_triangle4 (P Z) (ρ o) o (P X)
    rw [dist_comm (P Z) (ρ o)] at this; linarith
  have hZ' := abs_le.1 hZX
  have d0 := dist_triangle (ρ o) (P Z) (P 0)
  have d1 := dist_triangle (ρ o) (P Z) (P ℓ)
  rw [dist_P, sub_zero, abs_of_nonneg (by linarith)] at d0
  rw [dist_P, abs_of_nonpos (by linarith)] at d1
  linarith

end MLC.Displace

namespace MLC.Displace
open MLC.Moving MLC.Pick Complex
open scoped ComplexConjugate

/-! ## 3. The orbits of the covering group accumulate at every point of the circle -/

lemma univ_of {Y : Set ℂ} {α : ℂ} {π : ℂ → ℂ} (B : Based Y α π) : Cusp.Univ Y π
    where
  diff := B.diff
  maps := B.maps
  deriv_ne z hz := B.deriv_ne hz
  lift f hf hm a ha b hb
    hab :=
    by
    obtain ⟨F, h1, h2, h3, h4⟩ :=
      B.lift isOpen_ball (convex_ball (0 : ℂ) 1) hf.continuousOn hm ha hb hab
    exact
      ⟨F,
        hol_of_comp isOpen_ball h1 hf
          (fun x hx => ⟨_, B.deriv_ne (h2 x hx), B.hasDerivAt (h2 x hx)⟩) h3,
        h2, h3, h4⟩

/-- a compact set of the domain is covered by a compact part of the disk -/
lemma compact_cover {Y : Set ℂ} {π : ℂ → ℂ} (H : Cusp.Univ Y π) (hY : IsOpen Y)
    (hc : IsPreconnected Y) {K : Set ℂ} (hK : IsCompact K) (hKY : K ⊆ Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ K ⊆ π '' ball 0 ρ :=
  by
  let R : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hR0 : ∀ n, 0 < R n := fun n =>
    by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [R]; linarith
  have hR1 : ∀ n, R n < 1 := fun n =>
    by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [R]; linarith
  have hRm : Monotone R := fun m n h =>
    by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    simp only [R]; gcongr
  obtain ⟨n, hn⟩ :=
    hK.elim_directed_cover (fun n => π '' ball 0 (R n))
      (fun n => by
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨z, hz, rfl⟩
        have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (hR1 n).le hz
        have h := (H.diff.analyticAt (isOpen_ball.mem_nhds hz1)).hasStrictDerivAt
        rw [← h.map_nhds_eq (H.deriv_ne z hz1)]
        exact image_mem_map (isOpen_ball.mem_nhds hz))
      (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := H.surj hY hc x (hKY hx)
        have h1 : 0 < 1 - ‖z‖ := by have := mem_ball_zero_iff.1 hz; linarith
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z‖))
        refine mem_iUnion.2 ⟨n, z, ?_, rfl⟩
        rw [mem_ball_zero_iff]
        have h2 : 1 / ((n : ℝ) + 2) < 1 - ‖z‖ :=
          by
          rw [div_lt_iff₀ h1] at hn
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        simp only [R]; linarith)
      (Monotone.directed_le fun m n h => image_mono (ball_subset_ball (hRm h)))
  exact ⟨R n, hR0 n, hR1 n, hn⟩

/-- a rational function that vanishes at the points of `W` and at `∞` -/
noncomputable def sf (W : Finset ℂ) (α z : ℂ) : ℂ := (z - α)⁻¹ * ∏ w ∈ W, ((z - w) / (z - α))

lemma ne_cob (α : ℂ) : ∀ᶠ z in Bornology.cobounded ℂ, z ≠ α :=
  Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := α))

lemma sf_norm (W : Finset ℂ) (α z : ℂ) :
    ‖sf W α z‖ = ‖∏ w ∈ W, (z - w)‖ / ‖z - α‖ ^ (W.card + 1) :=
  by
  rw [sf, Finset.prod_div_distrib, Finset.prod_const, norm_mul, norm_div, norm_pow,
    norm_inv, pow_succ]
  rcases eq_or_ne ‖z - α‖ 0 with h | h
  · simp [h]
  · field_simp

lemma sf_tendsto (W : Finset ℂ) (α : ℂ) : Tendsto (sf W α) (Bornology.cobounded ℂ) (𝓝 0) :=
  by
  have h1 : Tendsto (fun z : ℂ => (z - α)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (by simp [sub_eq_add_neg])
  have h2 :
    ∀ w ∈ W, Tendsto (fun z : ℂ => (z - w) / (z - α)) (Bornology.cobounded ℂ) (𝓝 1) :=
    fun w _ => by
    have h3 := (h1.const_mul (α - w)).const_add 1
    rw [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [ne_cob α] with z hz
    have : z - α ≠ 0 := sub_ne_zero.2 hz
    field_simp; ring
  have h3 := h1.mul (tendsto_finsetProd W h2)
  rw [zero_mul] at h3
  exact h3

/-- where the function is not small is a compact part of the plane without `W` -/
lemma sf_compact (W : Finset ℂ) {α : ℂ} (hα : α ∉ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ (W : Set ℂ)ᶜ ∧ ∀ z ∉ K, ‖sf W α z‖ < ε :=
  by
  refine
    ⟨{z | ε * ‖z - α‖ ^ (W.card + 1) ≤ ‖∏ w ∈ W, (z - w)‖},
      Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) (by fun_prop)) ?_,
      ?_, ?_⟩
  · rw [Bornology.isBounded_def]
    have h1 :=
      (sf_tendsto W α).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε by simpa using hε))
    filter_upwards [h1, ne_cob α] with z hz hz'
    have : 0 < ‖z - α‖ := norm_pos_iff.2 (sub_ne_zero.2 hz')
    rw [sf_norm, div_lt_iff₀ (by positivity)] at hz
    exact not_le.2 hz
  · intro z hz hzW
    have h1 : ∏ w ∈ W, (z - w) = 0 := Finset.prod_eq_zero hzW (sub_self z)
    have h2 : 0 < ‖z - α‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hα (h ▸ hzW))
    rw [mem_ofPred_eq, h1, norm_zero] at hz
    have : 0 < ε * ‖z - α‖ ^ (W.card + 1) := by positivity
    linarith
  · intro z hz
    rw [mem_ofPred_eq, not_le] at hz
    have h2 : 0 < ‖z - α‖ :=
      by
      refine (norm_nonneg _).lt_of_ne fun h => ?_
      rw [← h, zero_pow (by omega), mul_zero] at hz
      exact absurd hz (not_lt.2 (norm_nonneg _))
    rw [sf_norm, div_lt_iff₀ (by positivity)]; exact hz

/--
**A bounded holomorphic function on a cap of the disk that tends to `0` on the arc vanishes.**
-/
lemma cap_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G {u | ‖u‖ < 1 ∧ c < (conj ζ * u).re})
    (hcont : ContinuousOn G {u | ‖u‖ ≤ 1 ∧ c ≤ (conj ζ * u).re})
    (h0 : ∀ u : ℂ, ‖u‖ = 1 → c ≤ (conj ζ * u).re → G u = 0) :
    G (((1 + c) / 2 : ℝ) * ζ) = 0 :=
  by
  set U := {u : ℂ | ‖u‖ < 1 ∧ c < (conj ζ * u).re} with hU
  set Kc := {u : ℂ | ‖u‖ ≤ 1 ∧ c ≤ (conj ζ * u).re} with hKc
  have hre : Continuous fun u : ℂ => (conj ζ * u).re :=
    continuous_re.comp (continuous_const.mul continuous_id)
  have hUo : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hre)
  have hKcl : IsClosed Kc :=
    (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const hre)
  have hUK : U ⊆ Kc := fun u hu => ⟨hu.1.le, hu.2.le⟩
  have hcl : closure U ⊆ Kc := closure_minimal hUK hKcl
  have hKb : Bornology.IsBounded Kc :=
    isBounded_closedBall.subset fun u hu => mem_closedBall_zero_iff.2 hu.1
  obtain ⟨M, hM⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hKcl hKb).exists_bound_of_continuousOn hcont
  set u₀ : ℂ := ((1 + c) / 2 : ℝ) * ζ with hu₀
  have e1 : (conj ζ * u₀).re = (1 + c) / 2 :=
    by
    have : conj ζ * u₀ = ((1 + c) / 2 : ℝ) := by
      rw [hu₀, mul_left_comm, mul_comm (conj ζ), mul_conj, normSq_eq_norm_sq, hζ];
      push_cast; ring
    rw [this, ofReal_re]
  have hu : u₀ ∈ U :=
    ⟨by rw [hu₀, norm_mul, hζ, norm_real, Real.norm_of_nonneg (by positivity)]; linarith, by
      rw [e1]; linarith⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u₀ (hUK hu))
  have key : ∀ l : ℝ, 0 ≤ l → ‖G u₀‖ ≤ M * Real.exp (-(l * ((1 - c) / 2))) := fun l hl =>
    by
    have hn :
      ∀ u : ℂ,
        ‖G u * exp (l * (conj ζ * u - c))‖ = ‖G u‖ * Real.exp (l * ((conj ζ * u).re - c)) :=
      fun u => by rw [norm_mul, norm_exp, re_ofReal_mul, sub_re, ofReal_re]
    have hD : DiffContOnCl ℂ (fun u => G u * exp (l * (conj ζ * u - c))) U :=
      ⟨hd.mul (by fun_prop), (hcont.mono hcl).mul (by fun_prop)⟩
    have h1 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le (hKb.subset hUK) hD (C := M)
        (fun u hu' => by
          have hK := hcl hu'.1
          have hnU : u ∉ U := by have := hu'.2; rwa [hUo.interior_eq] at this
          rw [hn]
          by_cases h2 : ‖u‖ = 1
          · rw [h0 u h2 hK.2, norm_zero, zero_mul]; exact hM0
          · have h3 : (conj ζ * u).re = c :=
              le_antisymm (not_lt.1 fun h => hnU ⟨lt_of_le_of_ne hK.1 h2, h⟩) hK.2
            rw [h3, sub_self, mul_zero, Real.exp_zero, mul_one]; exact hM u hK)
        (subset_closure hu)
    rw [hn, e1, show (1 + c) / 2 - c = (1 - c) / 2 by ring] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h1
  have hlim : Tendsto (fun l : ℝ => M * Real.exp (-(l * ((1 - c) / 2)))) atTop (𝓝 0) :=
    by
    have :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.atTop_mul_const (show 0 < (1 - c) / 2 by linarith))).const_mul
        M
    simpa using this
  have := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono key)
  exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))

/-- covering transformations are isometries of `dD` -/
lemma deck {Y : Set ℂ} {π : ℂ → ℂ} (H : Cusp.Univ Y π) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hb : b ∈ ball (0 : ℂ) 1) (hab : π b = π a) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 1) ∧
        MapsTo g (ball 0 1) (ball 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, π (g z) = π z) ∧
            g a = b ∧ ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (g u) (g v) = dD u v :=
  by
  obtain ⟨g, h1, h2, h3, h4⟩ := H.lift π H.diff H.maps a ha b hb hab
  obtain ⟨s, k1, k2, k3, k4⟩ := H.lift π H.diff H.maps b hb a ha hab.symm
  have hid : EqOn (fun z => s (g z)) (fun z => z) (ball 0 1) :=
    H.lift_unique (F := fun z => s (g z)) (G := fun z => z) (k1.comp h1 h2)
      differentiableOn_id (fun z hz => k2 (h2 hz))
      (fun z hz => by rw [k3 _ (h2 hz), h3 z hz]) ha (by simp only [h4, k4])
  refine
    ⟨g, h1, h2, h3, h4, fun u hu v hv =>
      le_antisymm
        (dD_pick h1 (fun z hz => mem_D.1 (h2 (mem_D.2 hz))) (mem_D.1 hu) (mem_D.1 hv)) ?_⟩
  have h :=
    dD_pick k1 (fun z hz => mem_D.1 (k2 (mem_D.2 hz))) (mem_D.1 (h2 hu)) (mem_D.1 (h2 hv))
  have a1 : s (g u) = u := hid hu
  have a2 : s (g v) = v := hid hv
  rwa [a1, a2] at h

/-- **The limit set is the whole circle.** The orbit of `0` under the covering transformations
accumulates at every point of the circle. -/
theorem dense {W : Finset ℂ} {π : ℂ → ℂ} (H : Cusp.Univ (W : Set ℂ)ᶜ π) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ)
        1 ∧ π (g u) = π u) ∧
      (∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (g u) (g v) = dD u v) ∧ ‖g 0 - ζ‖ < η := by
  by_contra! hcon
  set α := π 0 with hα0
  have hYo : IsOpen (W : Set ℂ)ᶜ := W.finite_toSet.isClosed.isOpen_compl
  have hYc : IsPreconnected (W : Set ℂ)ᶜ :=
    (W.countable_toSet.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hα : α ∉ W := H.maps zero_D
  set F : ℂ → ℂ := fun u => sf W α (π u) with hF
  -- `F` is small near the arc
  have small : ∀ ζ' : ℂ, ‖ζ'‖ = 1 → ‖ζ' - ζ‖ < η → ∀ ε > 0, ∃ τ > 0, ∀ u : ℂ, ‖u‖ < 1 → ‖u - ζ'‖ <
      τ → ‖F u‖ < ε := by
    intro ζ' h1 h2 ε hε
    obtain ⟨K, k1, k2, k3⟩ := sf_compact W hα hε
    obtain ⟨ρ, r0, r1, r2⟩ := compact_cover H hYo hYc k1 k2
    set D := Real.log (2 / (1 - ρ)) with hD
    set A := 4 + 8 * Real.exp D with hA
    have hA0 : 0 < A := by positivity
    refine ⟨(η - ‖ζ' - ζ‖) / (A + 1), div_pos (by linarith) (by linarith), fun u hu hu' => k3 _
        fun hK => ?_⟩
    obtain ⟨v, hv, hvu⟩ := r2 hK
    have hv0 := mem_ball_zero_iff.1 hv
    have hv1 : ‖v‖ < 1 := hv0.trans r1
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := deck H (mem_D.2 hv1) (mem_D.2 hu) hvu.symm
    refine absurd (hcon g g1 (fun u hu => ⟨g2 hu, g3 u hu⟩) g5) (not_le.2 ?_)
    have h3 : dD (g 0) u ≤ D := by
      rw [← g4]
      refine (dD_pick g1 (fun z hz => mem_D.1 (g2 (mem_D.2 hz))) (by simp) hv1).trans ?_
      rw [dD_comm]
      refine (dD_zero_bounds hv1).2.trans (Real.log_le_log (by have : 0 < 1 - ‖v‖ := by linarith
                                                               positivity) ?_)
      have : 0 < 1 - ρ := by linarith
      gcongr
    have h4 := dD_norm (mem_D.1 (g2 zero_D)) hu h3
    have h5 : 1 - ‖u‖ ≤ ‖u - ζ'‖ := by
      have := norm_sub_norm_le ζ' u
      rwa [h1, norm_sub_rev] at this
    have h6 : ‖g 0 - ζ‖ ≤ ‖g 0 - u‖ + ‖u - ζ'‖ + ‖ζ' - ζ‖ := by
      have : g 0 - ζ = (g 0 - u) + (u - ζ') + (ζ' - ζ) := by ring
      rw [this]; exact norm_add₃_le
    rw [lt_div_iff₀ (by linarith)] at hu'
    have h7 : A * (1 - ‖u‖) ≤ A * ‖u - ζ'‖ := by gcongr
    linarith
  -- the cap
  obtain ⟨c, c0, c1, c2⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 2 - 2 * c < η ^ 2 := by
    refine ⟨max (1 / 2) (1 - η ^ 2 / 4), by positivity, max_lt (by norm_num)
        (by linarith [sq_pos_of_pos hη]), ?_⟩
    linarith [le_max_right (1 / 2) (1 - η ^ 2 / 4), sq_pos_of_pos hη]
  have hcap : ∀ u : ℂ, ‖u‖ ≤ 1 → c ≤ (conj ζ * u).re → ‖u - ζ‖ < η := fun u h1 h2 => by
    have e : ‖u - ζ‖ ^ 2 = ‖u‖ ^ 2 + ‖ζ‖ ^ 2 - 2 * (conj ζ * u).re := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]; ring
    rw [hζ] at e
    refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
    nlinarith [norm_nonneg u]
  have hne : ∀ u : ℂ, ‖u‖ < 1 → c ≤ (conj ζ * u).re → π u - α ≠ 0 := fun u h1 h2 h3 => by
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := deck H zero_D (mem_D.2 h1) (by exact sub_eq_zero.1 h3)
    have := hcon g g1 (fun u hu => ⟨g2 hu, g3 u hu⟩) g5
    rw [g4] at this
    exact absurd (hcap u h1.le h2) (not_lt.2 this)
  have hFd : ∀ u : ℂ, ‖u‖ < 1 → c ≤ (conj ζ * u).re → DifferentiableAt ℂ F u := fun u h1 h2 => by
    have h3 := H.diff.differentiableAt (isOpen_ball.mem_nhds (mem_D.2 h1))
    have h4 := hne u h1 h2
    simp only [hF, sf]
    refine ((h3.sub_const α).inv h4).mul ?_
    exact DifferentiableAt.fun_finsetProd fun w _ => (h3.sub_const w).div (h3.sub_const α) h4
  let G : ℂ → ℂ := fun u => if ‖u‖ < 1 then F u else 0
  have hGF : ∀ u : ℂ, ‖u‖ < 1 → G =ᶠ[𝓝 u] F := fun u hu => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv using
        ite_eq_left hv
  have hz := cap_zero hζ c0 c1 (G := G) (fun u hu => ((hGF u hu.1).differentiableAt_iff.2 (hFd u
      hu.1 hu.2.le)).differentiableWithinAt)
    (fun u hu => by
      rcases lt_or_eq_of_le hu.1 with h | h
      · exact ((hGF u h).differentiableAt_iff.2 (hFd u h hu.2)).continuousAt.continuousWithinAt
      · have e : G u = 0 := ite_eq_right (by rw [h]; exact lt_irrefl _)
        refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
        obtain ⟨τ, t1, t2⟩ := small u h (hcap u hu.1 hu.2) ε hε
        refine ⟨τ, t1, fun {v} hv => ?_⟩
        rw [e, dist_zero_right]
        by_cases h' : ‖v‖ < 1
        · rw [show G v = F v from ite_eq_left h']; exact t2 v h' (by rwa [← dist_eq_norm])
        · rw [show G v = 0 from ite_eq_right h', norm_zero]; exact hε)
    fun u hu _ => ite_eq_right (by rw [hu]; exact lt_irrefl _)
  set u₀ : ℂ := ((1 + c) / 2 : ℝ) * ζ with hu₀
  have hu1 : ‖u₀‖ < 1 := by rw [hu₀, norm_mul, hζ, norm_real,
      Real.norm_of_nonneg (by positivity)]; linarith
  have hu2 : c ≤ (conj ζ * u₀).re := by
    have : conj ζ * u₀ = ((1 + c) / 2 : ℝ) := by
      rw [hu₀, mul_left_comm, mul_comm (conj ζ), mul_conj, normSq_eq_norm_sq, hζ]; push_cast; ring
    rw [this, ofReal_re]; linarith
  rw [show G u₀ = F u₀ from ite_eq_left hu1] at hz
  have h3 := hne u₀ hu1 hu2
  have h4 := H.maps (mem_D.2 hu1)
  refine mul_ne_zero (inv_ne_zero h3) (Finset.prod_ne_zero_iff.2 fun w hw => div_ne_zero
      (sub_ne_zero.2 fun h => h4 ?_) h3) hz
  rw [h]; exact hw

/-- change of the base point -/
lemma univ_move {Y : Set ℂ} {π : ℂ → ℂ} (H : Cusp.Univ Y π) {a : ℂ} (ha : ‖a‖ < 1) :
    Cusp.Univ Y fun z => π (φ (-a) z) :=
  by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hm : MapsTo (φ (-a)) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_D.2 (φ_lt ha' (mem_D.1 hz))
  have hm' : MapsTo (φ a) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_D.2 (φ_lt ha (mem_D.1 hz))
  have hi : ∀ z ∈ ball (0 : ℂ) 1, φ a (φ (-a) z) = z := fun z hz => by
    have := φ_neg ha' (mem_D.1 hz); rwa [neg_neg] at this
  refine
    ⟨H.diff.comp (φ_diff ha') hm, fun z hz => H.maps (hm hz), fun z hz => ?_,
      fun f hf hfm b hb c hc hbc => ?_⟩
  · have hn := isOpen_ball.mem_nhds hz
    have h1 := ((φ_diff ha').differentiableAt hn).hasDerivAt
    have h2 := (H.diff.differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt
    have h3 := ((φ_diff ha).differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt
    have h4 : HasDerivAt (fun w => φ a (φ (-a) w)) _ z := h3.comp z h1
    have h5 : HasDerivAt (fun w => φ a (φ (-a) w)) 1 z :=
      (hasDerivAt_id z).congr_of_eventuallyEq
        (by filter_upwards [hn] with w hw using hi w hw)
    have h6 := h4.unique h5
    have h7 : HasDerivAt (fun w => π (φ (-a) w)) _ z := h2.comp z h1
    rw [h7.deriv]
    exact
      mul_ne_zero (H.deriv_ne _ (hm hz)) fun h => by
        rw [h, mul_zero] at h6
        exact zero_ne_one h6
  · obtain ⟨F, h1, h2, h3, h4⟩ := H.lift f hf hfm b hb _ (hm hc) hbc
    exact
      ⟨fun z => φ a (F z), (φ_diff ha).comp h1 h2, fun z hz => hm' (h2 hz), fun z hz => by
        rw [φ_neg ha (mem_D.1 (h2 hz))]; exact h3 z hz, by simp only [h4]; exact hi c hc⟩

end MLC.Displace

/-! ## 4. The disk and the half-plane -/

namespace MLC.Displace
open MLC.Moving MLC.Pick Complex
open UpperHalfPlane hiding I I_re I_im
open scoped ComplexConjugate

lemma cay_im_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < (I * (1 + u) / (1 - u)).im :=
  by
  have h1 : (1 : ℂ) - u ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hu; simp at hu
  have h2 := normSq_pos.2 h1
  have h3 : (I * (1 + u) / (1 - u)).im = (1 - ‖u‖ ^ 2) / normSq (1 - u) :=
    by
    rw [div_im, Complex.sq_norm]
    simp only [mul_im, mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
      normSq_apply]
    ring
  rw [h3]; exact div_pos (pos hu) h2

/-- the Cayley map (`i` outside of the disk) -/
noncomputable def ca (u : ℂ) : ℍ :=
  if h : ‖u‖ < 1 then UpperHalfPlane.mk (I * (1 + u) / (1 - u)) (cay_im_pos h)
  else UpperHalfPlane.I

/-- the inverse of the Cayley map -/
noncomputable def ac (z : ℍ) : ℂ := ((z : ℂ) - I) / (z + I)

lemma ca_coe {u : ℂ} (hu : ‖u‖ < 1) : (ca u : ℂ) = I * (1 + u) / (1 - u) := by
  rw [ca, dite_eq_left hu]

lemma ac_den (z : ℍ) : (z : ℂ) + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [add_im, I_im, Complex.zero_im, coe_im] at this
  linarith [z.im_pos]

lemma ac_lt (z : ℍ) : ‖ac z‖ < 1 := by
  rw [ac, norm_div, div_lt_one (norm_pos_iff.2 (ac_den z))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, I_re, I_im, coe_im, coe_re]
  nlinarith [z.im_pos]

lemma one_sub_ne {u : ℂ} (hu : ‖u‖ < 1) : (1 : ℂ) - u ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h] at hu; simp at hu

lemma ca_ac (z : ℍ) : ca (ac z) = z := by
  apply UpperHalfPlane.ext
  rw [ca_coe (ac_lt z)]
  have h := ac_den z
  have h1 : (1 : ℂ) - ac z = 2 * I / (z + I) := by rw [ac]; field_simp; ring
  have h2 : (1 : ℂ) + ac z = 2 * z / (z + I) := by rw [ac]; field_simp; ring
  rw [h1, h2]; field_simp [I_ne_zero]

lemma ac_ca {u : ℂ} (hu : ‖u‖ < 1) : ac (ca u) = u := by
  have h := one_sub_ne hu
  have h1 : (ca u : ℂ) + I = 2 * I / (1 - u) := by rw [ca_coe hu]; field_simp; ring
  have h2 : (ca u : ℂ) - I = 2 * I * u / (1 - u) := by rw [ca_coe hu]; field_simp; ring
  rw [ac, h1, h2]; field_simp [I_ne_zero]

/-- the hyperbolic distances agree -/
lemma dist_ca {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : dist (ca u) (ca v) = dD u v :=
  by
  have hu1 := one_sub_ne hu
  have hv1 := one_sub_ne hv
  have hv2 : (1 : ℂ) - conj v ≠ 0 := by
    have := one_sub_ne (u := conj v) (by rwa [norm_conj]); exact this
  have hd := den_ne hv hu
  have h1 : Real.tanh (dist (ca u) (ca v) / 2) = ‖φ v u‖ :=
    by
    rw [tanh_half_dist, dist_eq_norm, dist_eq_norm, ← norm_div, ca_coe hu, ca_coe hv]
    have e1 :
      I * (1 + u) / (1 - u) - I * (1 + v) / (1 - v) =
        2 * I * (u - v) / ((1 - u) * (1 - v)) :=
      by field_simp; ring
    have e2 :
      I * (1 + u) / (1 - u) - conj (I * (1 + v) / (1 - v)) =
        2 * I * (1 - conj v * u) / ((1 - u) * (1 - conj v)) :=
      by rw [map_div₀, map_mul, conj_I, map_add, map_sub, map_one]; field_simp; ring
    have e3 : ‖(1 : ℂ) - conj v‖ = ‖1 - v‖ := by rw [← norm_conj (1 - v), map_sub, map_one]
    rw [e1, e2, φ, norm_div, norm_div, norm_div, norm_mul, norm_mul (2 * I),
      norm_mul (1 - u), norm_mul (1 - u), e3, norm_div]
    have := norm_pos_iff.2 hu1; have := norm_pos_iff.2 hv1; have := norm_pos_iff.2 hd
    have : 0 < ‖2 * I‖ := by simp
    rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (by positivity)]
  have h2 : dist (ca u) (ca v) / 2 = Real.artanh ‖φ v u‖ := by rw [← h1, Real.artanh_tanh]
  have h3 : dist (ca u) (ca v) = 2 * Real.artanh ‖φ v u‖ := by linarith
  have h4 := φ_lt hv hu
  have h5 := norm_nonneg (φ v u)
  rw [h3, Real.artanh_eq_half_log ⟨by linarith, h4.le⟩, dD]; ring

lemma dist_eq_ac (z w : ℍ) : dist z w = dD (ac z) (ac w) := by
  rw [← dist_ca (ac_lt z) (ac_lt w), ca_ac, ca_ac]

lemma ca_cont : ContinuousOn ca (ball 0 1) := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuousOn_iff]
  have n1 : Continuous fun u : ℂ => I * (1 + u) := by fun_prop
  have n2 : Continuous fun u : ℂ => 1 - u := by fun_prop
  have : ContinuousOn (fun u : ℂ => I * (1 + u) / (1 - u)) (ball 0 1) := fun u hu =>
    (n1.continuousAt.div n2.continuousAt (one_sub_ne (mem_D.1 hu))).continuousWithinAt
  exact this.congr fun u hu => ca_coe (mem_D.1 hu)

lemma ac_cont : Continuous ac := by
  unfold ac; exact
    (continuous_coe.sub continuous_const).div (continuous_coe.add continuous_const) ac_den

/--
**Two points can be moved to the axis** by an isometry `ca ∘ τ` of the disk to the half-plane.
-/
lemma place {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ τ σ : ℂ → ℂ,
      (∀ u : ℂ, ‖u‖ < 1 → ‖τ u‖ < 1) ∧
        (∀ u : ℂ, ‖u‖ < 1 → ‖σ u‖ < 1) ∧
          (∀ u : ℂ, ‖u‖ < 1 → σ (τ u) = u) ∧
            (∀ u : ℂ, ‖u‖ < 1 → τ (σ u) = u) ∧
              ContinuousOn τ (ball 0 1) ∧
                ContinuousOn σ (ball 0 1) ∧
                  (∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dD (τ u) (τ v) = dD u v) ∧
                    ca (τ x) = P 0 ∧ ca (τ y) = P (dD x y) :=
  by
  obtain ⟨ω, hω, hωy⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω * φ x y = (‖φ x y‖ : ℂ) :=
    by
    rcases eq_or_ne (φ x y) 0 with h | h
    · exact ⟨1, norm_one, by simp [h]⟩
    · have h' : (‖φ x y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h).ne'
      refine
        ⟨(‖φ x y‖ : ℂ) / φ x y, by
          rw [norm_div, norm_real, norm_norm, div_self (norm_pos_iff.2 h).ne'],
          div_mul_cancel₀ _ h⟩
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; exact one_pos)
  have hω' : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  have hφ' : ∀ u : ℂ, ‖u‖ < 1 → φ x (φ (-x) u) = u := fun u hu => by have := φ_neg hx' hu; rwa
      [neg_neg] at this
  have hrot : ∀ u v : ℂ, φ (ω * v) (ω * u) = ω * φ v u := fun u v =>
    by
    have : conj ω * ω = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hω]; simp
    rw [φ, φ, map_mul, show conj ω * conj v * (ω * u) = (conj ω * ω) * (conj v * u) by ring,
      this, one_mul];
    ring
  have hm : ∀ u : ℂ, ‖u‖ < 1 → ‖ω * φ x u‖ < 1 := fun u hu => by
    rw [norm_mul, hω, one_mul]
    exact φ_lt hx hu
  have hm' : ∀ u : ℂ, ‖u‖ < 1 → ‖ω⁻¹ * u‖ < 1 := fun u hu => by rwa [norm_mul, hω', one_mul]
  refine
    ⟨fun u => ω * φ x u, fun u => φ (-x) (ω⁻¹ * u), hm, fun u hu => φ_lt hx' (hm' u hu),
      fun u hu => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inv_mul_cancel_left₀ hω0]; exact φ_neg hx hu
  · simp only [hφ' _ (hm' u hu)]; exact mul_inv_cancel_left₀ hω0 u
  · exact continuousOn_const.mul (φ_diff hx).continuousOn
  · exact
      (φ_diff hx').continuousOn.comp (by fun_prop) fun u hu => mem_D.2 (hm' u (mem_D.1 hu))
  · intro u v hu hv
    simp only [dD, hrot, norm_mul, hω, one_mul, φ_inv hx hu hv]
  · apply UpperHalfPlane.ext
    rw [ca_coe (hm x hx)]
    have : φ x x = 0 := by simp [φ]
    rw [this]; simp only [mul_zero, add_zero, sub_zero, mul_one, div_one]
    apply Complex.ext
    · rfl
    · change (1 : ℝ) = Real.exp 0; rw [Real.exp_zero]
  · apply UpperHalfPlane.ext
    have h1 := φ_lt hx hy
    have h0 := norm_nonneg (φ x y)
    rw [ca_coe (hm y hy), hωy]
    have e : Real.exp (dD x y) = (1 + ‖φ x y‖) / (1 - ‖φ x y‖) := by
      rw [dD_comm x y, dD, Real.exp_log (div_pos (by linarith) (by linarith))]
    have e2 : ((P (dD x y) : ℍ) : ℂ) = ((Real.exp (dD x y) : ℝ) : ℂ) * I :=
      by
      apply Complex.ext
      · simp only [Complex.re_ofReal_mul, I_re, mul_zero]; rfl
      · simp only [Complex.im_ofReal_mul, I_im, mul_one]; rfl
    rw [e2, e]; push_cast; ring

/-! ## 5. Exponential form of the distances in the disk -/

lemma exp_dD {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖1 - conj v * u‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤ Real.exp (dD u v) ∧
      Real.exp (dD u v) ≤ 4 * (‖1 - conj v * u‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))) := by
  have h1 := φ_lt hv hu
  have h0 := norm_nonneg (φ v u)
  have h2 := φ_sq hv hu
  have h3 := norm_pos_iff.2 (den_ne hv hu)
  have e : ‖1 - conj v * u‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) = 1 / (1 - ‖φ v u‖ ^ 2) := by
    rw [h2, one_div_div]
  have hp : 0 < 1 - ‖φ v u‖ := by linarith
  have hq : 0 < 1 - ‖φ v u‖ ^ 2 := pos h1
  rw [e, dD, Real.exp_log (div_pos (by linarith) hp)]
  constructor
  · rw [div_le_div_iff₀ hq hp]; nlinarith
  · rw [mul_one_div, div_le_div_iff₀ hp hq]; nlinarith [mul_nonneg h0 hp.le]

lemma exp_dD0 {u : ℂ} (hu : ‖u‖ < 1) :
    1 / (1 - ‖u‖ ^ 2) ≤ Real.exp (dD u 0) ∧ Real.exp (dD u 0) ≤ 4 * (1 / (1 - ‖u‖ ^ 2)) :=
  by
  have := exp_dD hu (v := 0) (by simp)
  simpa using this

/-- points in opposite directions: `0` has a small excess over the segment -/
lemma opp {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : 1 ≤ ‖1 - conj y * x‖) :
    dD 0 x + dD 0 y ≤ dD x y + Real.log 16 :=
  by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 := (exp_dD hx hy).1
  have h2 := (exp_dD0 hx).2
  have h3 := (exp_dD0 hy).2
  have p1 := pos hx
  have p2 := pos hy
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
    dD_comm 0 x, dD_comm 0 y]
  calc
    Real.exp (dD x 0) * Real.exp (dD y 0) ≤
        (4 * (1 / (1 - ‖x‖ ^ 2))) * (4 * (1 / (1 - ‖y‖ ^ 2))) :=
      by gcongr
    _ = 1 ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) * 16 := by field_simp; norm_num
    _ ≤ ‖1 - conj y * x‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) * 16 := by gcongr
    _ ≤ _ := by gcongr

/-- a bound for the excess of `q` compared with that of `0` -/
lemma compare {x y q : ℂ} {E' : ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1)
    (h : dD q x + dD q y ≤ dD 0 x + dD 0 y + E') :
    ‖1 - conj x * q‖ ^ 2 * ‖1 - conj y * q‖ ^ 2 ≤ 16 * Real.exp E' * (1 - ‖q‖ ^ 2) ^ 2 :=
  by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 := (exp_dD hq hx).1
  have h1' := (exp_dD hq hy).1
  have h2 := (exp_dD0 hx).2
  have h3 := (exp_dD0 hy).2
  have p1 := pos hx
  have p2 := pos hy
  have p3 := pos hq
  have h4 := Real.exp_le_exp.2 h
  rw [Real.exp_add, Real.exp_add, Real.exp_add, dD_comm 0 x, dD_comm 0 y] at h4
  have h5 :
    ‖1 - conj x * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖x‖ ^ 2)) *
        (‖1 - conj y * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖y‖ ^ 2))) ≤
      (4 * (1 / (1 - ‖x‖ ^ 2))) * (4 * (1 / (1 - ‖y‖ ^ 2))) * Real.exp E' :=
    ((mul_le_mul h1 h1' (by positivity) (Real.exp_pos _).le).trans h4).trans (by gcongr)
  have h6 :
    ‖1 - conj x * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖x‖ ^ 2)) *
        (‖1 - conj y * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖y‖ ^ 2))) =
      (‖1 - conj x * q‖ ^ 2 * ‖1 - conj y * q‖ ^ 2) /
        ((1 - ‖q‖ ^ 2) ^ 2 * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) :=
    by field_simp
  have h7 :
    (4 * (1 / (1 - ‖x‖ ^ 2))) * (4 * (1 / (1 - ‖y‖ ^ 2))) * Real.exp E' =
      16 * Real.exp E' / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) :=
    by field_simp; norm_num
  rw [h6, h7, div_le_div_iff₀ (by positivity) (by positivity)] at h5
  have p4 : 0 < (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by positivity
  refine le_of_mul_le_mul_right ?_ p4
  linarith

end MLC.Displace

/-! ## 6. The displacement of the base point -/

namespace MLC.Displace
open MLC.Moving MLC.Pick Complex
open UpperHalfPlane hiding I I_re I_im
open scoped ComplexConjugate

lemma log16_nonneg : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)

/-- The bound for the displacement -/
noncomputable def CC (C : ℝ) : ℝ := Real.log 16 + GG C (Real.log 16)

lemma CC_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ CC C := by
  have h1 := log16_nonneg
  have h2 := TT_nonneg hC
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold CC GG RR; positivity

/-- the excess of `r 0` over the segment between two points that are moved as much as `0` -/
lemma core_excess {C M : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M) :
    ∃ L : ℝ,
      ∀ (r : ℂ → ℂ) (x y : ℂ),
        ContinuousOn r (ball 0 1) →
          (∀ u : ℂ, ‖u‖ < 1 → ‖r u‖ < 1) →
            (∀ u : ℂ,
                ‖u‖ < 1 →
                  ∀ v : ℂ,
                    ‖v‖ < 1 →
                      dD (r u) (r v) ≤ C * (1 + dD u v) ∧
                        dD u v ≤ C * (1 + dD (r u) (r v))) →
              ‖x‖ < 1 →
                ‖y‖ < 1 →
                  dD (r x) x ≤ M →
                    dD (r y) y ≤ M →
                      dD (r 0) 0 ≤ M →
                        1 ≤ ‖1 - conj y * x‖ →
                          L < dD 0 x →
                            L < dD 0 y →
                              dD (r 0) x + dD (r 0) y ≤
                                dD 0 x + dD 0 y + 2 * GG C (Real.log 16) :=
  by
  obtain ⟨L, hL⟩ := excess hC log16_nonneg hM
  refine ⟨L, fun r x y hr hm hq hx hy mx my m0 hxy lx ly => ?_⟩
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨τ, σ, t1, s1, st, ts, tc, sc, ti, tx, ty⟩ := place hx hy
  have si : ∀ z w : ℍ, dD (σ (ac z)) (σ (ac w)) = dist z w := fun z w => by
    rw [dist_eq_ac, ← ti _ _ (s1 _ (ac_lt z)) (s1 _ (ac_lt w)), ts _ (ac_lt z),
      ts _ (ac_lt w)]
  have hρ : ∀ u : ℂ, ‖u‖ < 1 → σ (ac (ca (τ u))) = u := fun u hu => by
    rw [ac_ca (t1 u hu), st u hu]
  let ρ : ℍ → ℍ := fun z => ca (τ (r (σ (ac z))))
  have ρi : ∀ z w : ℍ, dist (ρ z) (ρ w) = dD (r (σ (ac z))) (r (σ (ac w))) := fun z w =>
    by
    have a1 := hm _ (s1 _ (ac_lt z))
    have a2 := hm _ (s1 _ (ac_lt w))
    rw [dist_ca (t1 _ a1) (t1 _ a2), ti _ _ a1 a2]
  have ρu : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dist (ρ (ca (τ u))) (ca (τ v)) = dD (r u) v :=
    fun u v hu hv => by
    simp only [ρ, hρ u hu]
    rw [dist_ca (t1 _ (hm u hu)) (t1 _ hv), ti _ _ (hm u hu) hv]
  have τu : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dist (ca (τ u)) (ca (τ v)) = dD u v :=
    fun u v hu hv => by rw [dist_ca (t1 _ hu) (t1 _ hv), ti _ _ hu hv]
  have ρc : Continuous ρ :=
    by
    have c1 : Continuous fun z => σ (ac z) :=
      sc.comp_continuous ac_cont fun z => mem_D.2 (ac_lt z)
    have c2 : Continuous fun z => r (σ (ac z)) :=
      hr.comp_continuous c1 fun z => mem_D.2 (s1 _ (ac_lt z))
    have c3 : Continuous fun z => τ (r (σ (ac z))) :=
      tc.comp_continuous c2 fun z => mem_D.2 (hm _ (s1 _ (ac_lt z)))
    exact ca_cont.comp_continuous c3 fun z => mem_D.2 (t1 _ (hm _ (s1 _ (ac_lt z))))
  have h :=
    hL ρ (dD x y) (ca (τ 0)) (dD_nonneg hx hy) (ρc.comp P_cont)
      (fun z w => by rw [ρi, ← si z w]; exact (hq _ (s1 _ (ac_lt z)) _ (s1 _ (ac_lt w))).1)
      (fun z w => by rw [ρi, ← si z w]; exact (hq _ (s1 _ (ac_lt z)) _ (s1 _ (ac_lt w))).2)
      (by rw [← tx, ρu x x hx hx]; exact mx) (by rw [← ty, ρu y y hy hy]; exact my)
      (by rw [ρu 0 0 h0 h0]; exact m0)
      (by rw [← tx, ← ty, τu 0 x h0 hx, τu 0 y h0 hy]; exact opp hx hy hxy)
      (by rw [← tx, τu 0 x h0 hx]; exact lx) (by rw [← ty, τu 0 y h0 hy]; exact ly)
  rw [← tx, ← ty, ρu 0 x h0 hx, ρu 0 y h0 hy] at h
  have h2 := dD_tri hx h0 hy
  rw [dD_comm x 0] at h2
  linarith

/-- **The bound for the displacement of `0`**, if the points moved as much as `0` accumulate at
every point of the circle. -/
theorem core {C : ℝ} (hC : 1 ≤ C) {r : ℂ → ℂ} (hr : ContinuousOn r (ball 0 1)) (hm : ∀ u : ℂ,
    ‖u‖ < 1 → ‖r u‖ < 1)
    (hq : ∀ u : ℂ, ‖u‖ < 1 → ∀ v : ℂ, ‖v‖ < 1 → dD (r u) (r v) ≤ C * (1 + dD u v)
        ∧ dD u v ≤ C * (1 + dD (r u) (r v)))
    (ho : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ η > 0, ∃ x : ℂ, ‖x‖ < 1 ∧ dD (r x) x = dD (r 0) 0 ∧ ‖x - ζ‖ < η)
        : dD (r 0) 0 ≤ CC C := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hq0 := hm 0 h0
  obtain ⟨L, hL⟩ := core_excess hC (dD_nonneg hq0 h0)
  set q := r 0 with hqd
  set G := GG C (Real.log 16) with hG
  -- the limit inequality
  have lim : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖1 - conj ζ * q‖ ^ 2 * ‖1 - conj (-ζ) * q‖ ^ 2 ≤ 16 * Real.exp (2
      * G) * (1 - ‖q‖ ^ 2) ^ 2 := by
    intro ζ hζ
    have hcl : IsClosed {p : ℂ × ℂ | ‖1 - conj p.1 * q‖ ^ 2 * ‖1 - conj p.2 * q‖ ^ 2 ≤ 16 *
        Real.exp (2 * G) * (1 - ‖q‖ ^ 2) ^ 2} :=
      isClosed_le (by fun_prop) continuous_const
    have hmem : (ζ, -ζ) ∈ closure {p : ℂ × ℂ | ‖1 - conj p.1 * q‖ ^ 2 * ‖1 - conj p.2 * q‖ ^ 2 ≤
        16 * Real.exp (2 * G) * (1 - ‖q‖ ^ 2) ^ 2} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set η := min ε (min (1 / 2) (Real.exp (-L))) with hη
      have e0 : 0 < η := lt_min hε (lt_min (by norm_num) (Real.exp_pos _))
      have e1 : η ≤ ε := min_le_left _ _
      have e2 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have e3 : η ≤ Real.exp (-L) := (min_le_right _ _).trans (min_le_right _ _)
      have deep : ∀ ζ' x : ℂ, ‖ζ'‖ = 1 → ‖x‖ < 1 → ‖x - ζ'‖ < η → L < dD 0 x := fun ζ' x h1 h2 h3
          => by
        have h4 : 1 - ‖x‖ < Real.exp (-L) := by
          have := norm_sub_norm_le ζ' x
          rw [h1, norm_sub_rev] at this; linarith
        rw [dD_comm]
        refine lt_of_lt_of_le ?_ (dD_zero_bounds h2).1
        have h5 : 0 < 1 - ‖x‖ := by linarith
        rw [one_div, Real.log_inv, lt_neg]
        exact (Real.log_lt_iff_lt_exp h5).2 h4
      have hζ' : ‖-ζ‖ = 1 := by rwa [norm_neg]
      obtain ⟨x, x1, x2, x3⟩ := ho ζ hζ η e0
      obtain ⟨y, y1, y2, y3⟩ := ho (-ζ) hζ' η e0
      refine ⟨(x, y), ?_, ?_⟩
      · refine compare x1 y1 hq0 (hL r x y hr hm hq x1 y1 x2.le y2.le le_rfl ?_ (deep ζ x hζ x1
          x3) (deep (-ζ) y hζ' y1 y3))
        have e : 1 - conj y * x = 2 - (conj y * (x - ζ) + conj (y - -ζ) * ζ) := by
          have : conj ζ * ζ = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hζ]; simp
          rw [sub_neg_eq_add, map_add]; linear_combination this
        have h1 : ‖conj y * (x - ζ) + conj (y - -ζ) * ζ‖ ≤ 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_conj, norm_conj, hζ, mul_one]
          have : ‖y‖ * ‖x - ζ‖ ≤ 1 * ‖x - ζ‖ := by gcongr
          linarith
        have h2 := norm_sub_norm_le (2 : ℂ) (conj y * (x - ζ) + conj (y - -ζ) * ζ)
        rw [e]; rw [Complex.norm_ofNat] at h2; linarith
      · rw [Prod.dist_eq, max_lt_iff, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
        exact ⟨by linarith, by linarith⟩
    rw [hcl.closure_eq] at hmem
    exact hmem
  have l1 := lim 1 (by simp)
  have l2 := lim I (by simp)
  have f1 : ‖1 - conj (1 : ℂ) * q‖ ^ 2 * ‖1 - conj (-(1 : ℂ)) * q‖ ^ 2 = ‖1 - q ^ 2‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]; congr 2; rw [map_neg, map_one]; ring
  have f2 : ‖1 - conj I * q‖ ^ 2 * ‖1 - conj (-I) * q‖ ^ 2 = ‖1 + q ^ 2‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]; congr 2; rw [map_neg, conj_I]; linear_combination (-q ^ 2) * I_sq
  have f3 : ‖1 - q ^ 2‖ ^ 2 + ‖1 + q ^ 2‖ ^ 2 = 2 + 2 * (‖q‖ ^ 2) ^ 2 := by
    rw [← norm_pow q 2, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_apply,
        normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]; ring
  rw [f1] at l1
  rw [f2] at l2
  have p := pos hq0
  have hG2 : Real.exp (2 * G) = Real.exp G ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 : 1 ≤ 4 * Real.exp G * (1 - ‖q‖ ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hG2] at l1 l2
    nlinarith [sq_nonneg (‖q‖ ^ 2)]
  have h2 := (exp_dD0 hq0).2
  rw [← Real.exp_le_exp, CC, Real.exp_add, Real.exp_log (by norm_num)]
  refine h2.trans ?_
  rw [mul_one_div, div_le_iff₀ p]
  linarith

/-- The displacement of one point, for the complement of any finite set. -/
theorem displacement_at {C : ℝ} (hC : 1 ≤ C) {W : Finset ℂ} {π r : ℂ → ℂ}
    (H : Cusp.Univ (W : Set ℂ)ᶜ π) (hr : ContinuousOn r (ball 0 1))
    (hm : MapsTo r (ball 0 1) (ball 0 1))
    (hq :
      ∀ u ∈ ball (0 : ℂ) 1,
        ∀ v ∈ ball (0 : ℂ) 1,
          dD (r u) (r v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (r u) (r v)))
    (hg :
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 1) →
          (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1 ∧ π (g u) = π u) →
            ∀ u ∈ ball (0 : ℂ) 1, r (g u) = g (r u))
    {a : ℂ} (ha : ‖a‖ < 1) : dD (r a) a ≤ CC C :=
  by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have k1 : ∀ z : ℂ, ‖z‖ < 1 → φ a (φ (-a) z) = z := fun z hz => by
    have := φ_neg ha' hz; rwa [neg_neg] at this
  have k2 : ∀ z : ℂ, ‖z‖ < 1 → φ (-a) (φ a z) = z := fun z hz => φ_neg ha hz
  have m1 : ∀ z : ℂ, ‖z‖ < 1 → ‖φ (-a) z‖ < 1 := fun z hz => φ_lt ha' hz
  have m2 : ∀ z : ℂ, ‖z‖ < 1 → ‖φ a z‖ < 1 := fun z hz => φ_lt ha hz
  have hm' : ∀ z : ℂ, ‖z‖ < 1 → ‖r z‖ < 1 := fun z hz => mem_D.1 (hm (mem_D.2 hz))
  have i1 : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dD (φ a u) (φ a v) = dD u v :=
    fun u v hu hv => by simp only [dD, φ_inv ha hu hv]
  have i2 : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dD (φ (-a) u) (φ (-a) v) = dD u v :=
    fun u v hu hv => by simp only [dD, φ_inv ha' hu hv]
  have a0 : φ (-a) 0 = a := by simp [φ]
  have aa : φ a a = 0 := by simp [φ]
  have key :=
    core hC (r := fun z => φ a (r (φ (-a) z)))
      ((φ_diff ha).continuousOn.comp
        (hr.comp (φ_diff ha').continuousOn fun z hz => mem_D.2 (m1 z (mem_D.1 hz)))
        fun z hz => hm (mem_D.2 (m1 z (mem_D.1 hz))))
      (fun z hz => m2 _ (hm' _ (m1 z hz)))
      (fun u hu v hv =>
        by
        rw [i1 _ _ (hm' _ (m1 u hu)) (hm' _ (m1 v hv)), ← i2 u v hu hv]
        exact hq _ (mem_D.2 (m1 u hu)) _ (mem_D.2 (m1 v hv)))
      (fun ζ hζ η hη =>
        by
        obtain ⟨g, g1, g2, g3, g4⟩ := dense (univ_move H ha) hζ hη
        have gm : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ < 1 := fun z hz =>
          mem_D.1 (g2 z (mem_D.2 hz)).1
        refine ⟨g 0, gm 0 h0, ?_, g4⟩
        have hc :=
          hg (fun z => φ (-a) (g (φ a z)))
            ((φ_diff ha').comp
              (g1.comp (φ_diff ha) fun z hz => mem_D.2 (m2 z (mem_D.1 hz)))
              fun z hz => mem_D.2 (gm _ (m2 z (mem_D.1 hz))))
            (fun z hz =>
              ⟨mem_D.2 (m1 _ (gm _ (m2 z (mem_D.1 hz)))),
                by
                have := (g2 (φ a z) (mem_D.2 (m2 z (mem_D.1 hz)))).2
                simp only [k2 z (mem_D.1 hz)] at this; exact this⟩)
            a (mem_D.2 ha)
        simp only [aa] at hc
        simp only [a0, hc]
        rw [k1 _ (gm _ (m2 _ (hm' a ha)))]
        exact g3 _ (mem_D.2 (m2 _ (hm' a ha))) 0 zero_D)
  simp only [a0] at key
  rwa [← aa, i1 _ _ (hm' a ha) ha] at key

/--
**[Jas26b, Lemma 7.1(b)], the main step.** Proved; no hypothesis. The constant is `CC (max C 1)`;
surjectivity and injectivity of `r` and
`2 ≤ W.card` are not used. -/
theorem displacement : Displacement := fun C =>
  by
  have hC : 1 ≤ max C 1 := le_max_right _ _
  refine
    ⟨CC (max C 1), CC_nonneg hC, fun W α π r _ B hr hb hq hg u hu =>
      displacement_at hC (univ_of B) hr hb.mapsTo (fun v hv w hw => ?_) hg (mem_D.1 hu)⟩
  have h := hq v hv w hw
  have h1 := dD_nonneg (mem_D.1 hv) (mem_D.1 hw)
  have h2 := dD_nonneg (mem_D.1 (hb.mapsTo hv)) (mem_D.1 (hb.mapsTo hw))
  exact
    ⟨h.1.trans (by gcongr; exact le_max_left _ _),
      h.2.trans (by gcongr; exact le_max_left _ _)⟩

end MLC.Displace
