/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import LeanPool.MandelbrotLocalConnectivity.Chart
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.Linearize
public import Aesop

/-! # The finite orbit bound: [Jas26b, Appendix A.5, Proposition A.8, Section 4]

A critical orbit of `z² + c` that repeats or escapes early makes every cycle with nonzero
multiplier repel by a
definite amount. Main results, all in the namespace `MLC.FinOrb`:

* `lemma_A_6`: Lemma A.6(a),(b),(c); the conclusion is the structure `A6 εA CA`;
* `corollary_A_7`: Corollary A.7, `log |m| ≥ a / k²`; `proposition_A_8`: Proposition A.8;
* `Comp.continues`: Lemma 4.1(c), except that `W` returns to itself as a set around `μ = 1`
  (Proposition A.9);
  `Comp.root`: the cycle at `μ = 1`, with a root of unity as multiplier;
* `lemma_4_1_ab`: Lemma 4.1(a),(b) and `|c| ≤ 3`; `corollary_4_2_a`, `corollary_4_2_b`: Corollary
  4.2 with the constant
  `c_* = min(ε_A/2, 1/(4C_A), ε_F/8)` of the paper; `section_4`: all of these with absolute
  constants;
* `free_labelled`: Corollary 4.2(b) in the form of the field `Near.Cyc.free` of `MLC/NearRoot.lean`.

Hypotheses, both ACCEPTED (textbook): `CuspUniformization` (uniformization of a plane domain, with
the normal form of
the covering at a puncture) and `GaussBonnet` (the plane with `N ≥ 2` punctures has area
`2π(N-1)`). In Section 4 also
`Comp`: the chart `ψ_H` (Theorem 2.1, NEW) and the attracting cycle for `|μ| < 1` (ACCEPTED).

The proof of A.6(a),(b) differs from the paper. The plane is punctured at the points of the cycle
as well, so that every
point of the cycle is a cusp and only the parabolic form `z ↦ z + (i/2π) V(e(z))` of the inverse
lift is needed. The
at most `l` additional punctures are absorbed because `Δ(m)` is small. Lemma A.5 is used only in
the forms `compare`,
`sep_vert`, `same_end`. The constants do not depend on `c`, on the period or on the component;
they depend on the
constant `ρ` of `dist_circles` (a form of Schottky's theorem, by compactness from
`CuspUniformization`). -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped UpperHalfPlane Real ComplexConjugate ENNReal

namespace MLC.FinOrb

section

/-! ## Holomorphic functions on the upper half-plane -/

/-- Holomorphic functions on `ℍ`. -/
def Hol (f : ℍ → ℂ) : Prop := ∀ z : ℍ, DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex) z

/-- The complex derivative of a function on `ℍ`. -/
noncomputable def dh (f : ℍ → ℂ) (z : ℍ) : ℂ := deriv (f ∘ UpperHalfPlane.ofComplex) z

/-- A map `ℍ → ℍ` as a function with values in `ℂ`. -/
def up (F : ℍ → ℍ) : ℍ → ℂ := fun z => (F z : ℂ)

@[simp] lemma up_apply (F : ℍ → ℍ) (z : ℍ) : up F z = (F z : ℂ) := rfl

lemma Hol.hd {f : ℍ → ℂ} (h : Hol f) (z : ℍ) :
    HasDerivAt (f ∘ UpperHalfPlane.ofComplex) (dh f z) z := (h z).hasDerivAt

lemma Hol.continuous {f : ℍ → ℂ} (h : Hol f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  have h1 : ContinuousAt (f ∘ UpperHalfPlane.ofComplex) z := (h z).continuousAt
  have h2 := ContinuousAt.comp (f := fun z : ℍ => (z : ℂ)) (x := z) h1
    UpperHalfPlane.continuous_coe.continuousAt
  exact h2.congr (Eventually.of_forall fun x => by simp)

lemma eventually_coe {z : ℍ} {p : ℂ → Prop} (h : ∀ᶠ w : ℍ in 𝓝 z, p (w : ℂ)) : ∀ᶠ w in 𝓝 (z : ℂ),
    p w := by
  have := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z
  rw [← this]; exact Filter.eventually_map.2 h

lemma hol_of {g : ℂ → ℂ} {f : ℍ → ℂ} (hg : ∀ z : ℍ, DifferentiableAt ℂ g z) (h : ∀ z : ℍ, f z =
    g z) :
    Hol f := fun z => (hg z).congr_of_eventuallyEq <| eventually_coe <| Eventually.of_forall fun w
        => by
      simp [h]

lemma hd_of {g : ℂ → ℂ} {f : ℍ → ℂ} {d : ℂ} {z : ℍ} (hg : HasDerivAt g d z) (h : ∀ z : ℍ, f z =
    g z) :
    HasDerivAt (f ∘ UpperHalfPlane.ofComplex) d z :=
  hg.congr_of_eventuallyEq <| eventually_coe <| Eventually.of_forall fun w => by simp [h]

lemma hd_comp {f : ℍ → ℂ} {F : ℍ → ℍ} (hf : Hol f) (hF : Hol (up F)) (z : ℍ) :
    HasDerivAt ((f ∘ F) ∘ UpperHalfPlane.ofComplex) (dh f (F z) * dh (up F) z) z := by
  have h1 := hf.hd (F z)
  have h2 := hF.hd z
  have h3 : (up F ∘ UpperHalfPlane.ofComplex) (z : ℂ) = (F z : ℂ) := by simp
  rw [← h3] at h1
  refine (h1.comp (z : ℂ) h2).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp

lemma Hol.comp {f : ℍ → ℂ} {F : ℍ → ℍ} (hf : Hol f) (hF : Hol (up F)) : Hol (f ∘ F) :=
  fun z => (hd_comp hf hF z).differentiableAt

lemma Hol.up_comp {G F : ℍ → ℍ} (hG : Hol (up G)) (hF : Hol (up F)) : Hol (up (G ∘ F)) :=
  Hol.comp (f := up G) hG hF

lemma dh_comp {f : ℍ → ℂ} {F : ℍ → ℍ} (hf : Hol f) (hF : Hol (up F)) (z : ℍ) :
    dh (f ∘ F) z = dh f (F z) * dh (up F) z := (hd_comp hf hF z).deriv

lemma Hol.post {f : ℍ → ℂ} (hf : Hol f) {g : ℂ → ℂ} (hg : ∀ z, DifferentiableAt ℂ g (f z)) :
    Hol (g ∘ f) := fun z => by
  have : DifferentiableAt ℂ g ((f ∘ UpperHalfPlane.ofComplex) (z : ℂ)) := by simpa using hg z
  exact this.comp (z : ℂ) (hf z)

lemma dh_post {f : ℍ → ℂ} (hf : Hol f) {g : ℂ → ℂ} {z : ℍ} (hg : DifferentiableAt ℂ g (f z)) :
    dh (g ∘ f) z = deriv g (f z) * dh f z := by
  have h : DifferentiableAt ℂ g ((f ∘ UpperHalfPlane.ofComplex) (z : ℂ)) := by simpa using hg
  have := h.hasDerivAt.comp (z : ℂ) (hf.hd z)
  have e : (g ∘ f) ∘ UpperHalfPlane.ofComplex = g ∘ (f ∘ UpperHalfPlane.ofComplex) := rfl
  rw [dh, e, this.deriv]; simp

lemma hol_coe : Hol (up id) := hol_of (g := id) (fun _ => differentiableAt_id) fun _ => rfl

lemma dh_id (z : ℍ) : dh (up id) z = 1 := (hd_of (g := id) (hasDerivAt_id _) fun _ => rfl).deriv

lemma Hol.upc {F : ℍ → ℍ} (h : Hol (up F)) : Continuous F :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.2 h.continuous

/-- The identity theorem on `ℍ`. -/
lemma Hol.eq_of_eventuallyEq {f g : ℍ → ℂ} (hf : Hol f) (hg : Hol g) {z₀ : ℍ} (h : ∀ᶠ z in 𝓝 z₀,
    f z = g z) :
    f = g := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have a : ∀ {f : ℍ → ℂ}, Hol f → AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 <
      z.im} := by
    intro f hf
    exact (DifferentiableOn.analyticOnNhd (fun z hz => (hf ⟨z, hz⟩).differentiableWithinAt) hU)
  have := (a hf).eqOn_of_preconnected_of_eventuallyEq (a hg)
    (convex_halfSpace_im_gt 0).isPreconnected z₀.im_pos
    (eventually_coe (h.mono fun w hw => by simpa using hw))
  funext z
  simpa using this z.im_pos

/-! ## Schwarz-Pick -/

/-- The disk chart centred at `a`, on the disk. -/
noncomputable def cay (a : ℍ) (u : ℂ) : ℂ := (a - conj (a : ℂ) * u) / (1 - u)

lemma one_sub_ne {u : ℂ} (hu : ‖u‖ < 1) : (1 - u) ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h] at hu; simp at hu

lemma cay_im (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : 0 < (cay a u).im := by
  have h1 := one_sub_ne hu
  have h2 : (cay a u).im = a.im * (1 - ‖u‖ ^ 2) / normSq (1 - u) := by
    rw [cay, Complex.div_im, Complex.sq_norm, normSq_apply, normSq_apply]
    have : (1 - u).re * (1 - u).re + (1 - u).im * (1 - u).im ≠ 0 := by
      rw [← normSq_apply]; exact (normSq_pos.2 h1).ne'
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg, mul_im, conj_re,
      conj_im, mul_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this ⊢
    field_simp
    ring
  rw [h2]
  have : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  exact div_pos (mul_pos a.im_pos (by linarith)) (normSq_pos.2 h1)

lemma conj_sub_ne (z a : ℍ) : (z : ℂ) - conj (a : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith [z.im_pos, a.im_pos]

/-- The inverse chart. -/
noncomputable def ycay (a z : ℍ) : ℂ := (z - a) / (z - conj (a : ℂ))

lemma norm_ycay (a z : ℍ) : ‖ycay a z‖ = Real.tanh (dist z a / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, ycay, norm_div, dist_eq_norm, dist_eq_norm]

lemma norm_ycay_lt (a z : ℍ) : ‖ycay a z‖ < 1 := by
  rw [norm_ycay]; exact Real.tanh_lt_one _

lemma cay_ycay (a z : ℍ) : cay a (ycay a z) = z := by
  have h1 := conj_sub_ne z a
  have h2 := one_sub_ne (norm_ycay_lt a z)
  rw [cay, div_eq_iff h2, ycay]
  field_simp
  ring

lemma ycay_self (a : ℍ) : ycay a a = 0 := by simp [ycay]

/-- `F` in the disk charts at `a` and `F a`. -/
noncomputable def dF (F : ℍ → ℍ) (a : ℍ) (u : ℂ) : ℂ := ycay (F a) (F (UpperHalfPlane.ofComplex
    (cay a u)))

lemma hd_cay (a : ℍ) : HasDerivAt (cay a) (2 * I * a.im) 0 :=
  by
  have h1 : HasDerivAt (fun u : ℂ => (a : ℂ) - conj (a : ℂ) * u) (-(conj (a : ℂ))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (conj (a : ℂ))).const_sub (a : ℂ)
  have h2 : HasDerivAt (fun u : ℂ => 1 - u) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have h3 := h1.div h2 (by simp)
  convert h3 using 1
  · rfl
  · apply Complex.ext <;> simp
    ring

lemma diff_cay (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ (cay a) u := by
  have := one_sub_ne hu
  unfold cay; fun_prop (disch := assumption)

lemma cay_zero (a : ℍ) : cay a 0 = a := by simp [cay]

lemma hd_ycay (b : ℍ) (z : ℍ) : HasDerivAt (fun w : ℂ => (w - b) / (w - conj (b : ℂ)))
    (2 * I * b.im / (z - conj (b : ℂ)) ^ 2) z := by
  have h1 := conj_sub_ne z b
  have h := ((hasDerivAt_id (z : ℂ)).sub_const (b : ℂ)).div ((hasDerivAt_id (z : ℂ)).sub_const
      (conj (b : ℂ))) h1
  have e : 1 * (id (z : ℂ) - conj (b : ℂ)) - (id (z : ℂ) - b) * 1 = 2 * I * b.im := by
    simp only [id]
    apply Complex.ext <;> simp; ring
  convert h using 1
  · rfl
  · rw [e]; rfl

lemma hd_dF {F : ℍ → ℍ} (hF : Hol (up F)) (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ (dF
    F a) u := by
  have h1 := cay_im a hu
  have h2 := hF ⟨cay a u, h1⟩
  have h3 := h2.comp u (diff_cay a hu)
  have h4 := (hd_ycay (F a) (F ⟨cay a u, h1⟩)).differentiableAt
  have h5 : ((up F ∘ UpperHalfPlane.ofComplex) ∘ cay a) u = (F ⟨cay a u, h1⟩ : ℂ) := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos h1]
  rw [← h5] at h4
  exact h4.comp u h3

lemma dF_zero (F : ℍ → ℍ) (a : ℍ) : dF F a 0 = 0 := by simp [dF, cay_zero, ycay_self]

lemma dF_maps (F : ℍ → ℍ) (a : ℍ) : MapsTo (dF F a) (ball 0 1) (closedBall 0 1) := fun u _ => by
  rw [mem_closedBall_zero_iff]; exact (norm_ycay_lt _ _).le

lemma tanh_lt {x y : ℝ} (h : x < y) : Real.tanh x < Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have := Real.sinh_pos_iff.2 (sub_pos.2 h)
  rw [Real.sinh_sub] at this
  linarith

lemma le_of_tanh_le {x y : ℝ} (h : Real.tanh x ≤ Real.tanh y) : x ≤ y := by
  by_contra hc
  exact absurd (tanh_lt (not_le.1 hc)) (not_lt.2 h)

theorem schwarz_pick {F : ℍ → ℍ} (hF : Hol (up F)) (z a : ℍ) : dist (F z) (F a) ≤ dist z a := by
  have h := norm_le_norm_of_mapsTo_ball (f := dF F a) (z := ycay a z)
    (fun u hu => (hd_dF hF a (by simpa using hu)).differentiableWithinAt) (dF_maps F a)
        (dF_zero F a)
    (norm_ycay_lt a z)
  rw [dF, cay_ycay, UpperHalfPlane.ofComplex_apply, norm_ycay, norm_ycay] at h
  linarith [le_of_tanh_le h]

theorem sp_deriv {F : ℍ → ℍ} (hF : Hol (up F)) (a : ℍ) : ‖dh (up F) a‖ * a.im ≤ (F a).im := by
  have h := norm_deriv_le_one_of_mapsTo_ball (f := dF F a) (c := 0) (R := 1)
    (fun u hu => (hd_dF hF a (by simpa using hu)).differentiableWithinAt)
    (by rw [dF_zero]; exact dF_maps F a) one_pos
  have h2 : HasDerivAt (dF F a) (2 * I * (F a).im / ((F a : ℂ) - conj (F a : ℂ)) ^ 2 *
      (dh (up F) a * (2 * I * a.im))) 0 := by
    have e1 := hF.hd a
    rw [← cay_zero a] at e1
    have e2 := e1.comp (0 : ℂ) (hd_cay a)
    have e3 := hd_ycay (F a) (F a)
    have e4 : ((up F ∘ UpperHalfPlane.ofComplex) ∘ cay a) 0 = (F a : ℂ) := by simp [cay_zero]
    rw [← e4] at e3
    convert e3.comp (0 : ℂ) e2 using 1
    · funext u; simp only [Function.comp_apply, dF, ycay, up_apply, cay_zero,
        UpperHalfPlane.ofComplex_apply]
    · rw [e4]
  rw [h2.deriv] at h
  have e : (F a : ℂ) - conj (F a : ℂ) = 2 * I * (F a).im := by
    apply Complex.ext <;> simp; ring
  have hb : (0 : ℝ) < (F a).im := (F a).im_pos
  have hb' : ((F a).im : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have e2 : 2 * I * (F a).im / ((F a : ℂ) - conj (F a : ℂ)) ^ 2 * (dh (up F) a * (2 * I * a.im))
      = dh (up F) a * a.im / (F a).im := by
    rw [e]; field_simp
  rw [e2, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb.le,
    Real.norm_of_nonneg a.im_pos.le, div_le_one hb] at h
  exact h

/-- Growth of functions with positive real part (Schwarz-Pick into the right half-plane). -/
theorem growth_re {V : ℍ → ℂ} (hV : Hol V) (h0 : ∀ z, 0 ≤ (V z).re) (z w : ℍ) :
    ‖V z‖ ≤ Real.exp (dist z w) * ‖V w‖ := by
  have key : ∀ ε : ℝ, 0 < ε → ‖V z + ε‖ ≤ Real.exp (dist z w) * ‖V w + ε‖ := by
    intro ε hε
    have hp : ∀ z, 0 < (I * (V z + ε)).im := fun z => by
      simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add, add_re, ofReal_re]; linarith [h0
          z]
    set F : ℍ → ℍ := fun z => ⟨I * (V z + ε), hp z⟩
    have hF : Hol (up F) := hV.post (g := fun v => I * (v + ε)) fun z => by fun_prop
    -- `|p| ≤ e^d |q|`: invert if necessary
    have hd := schwarz_pick hF z w
    have hn : ∀ z, ‖(F z : ℂ)‖ = ‖V z + ε‖ := fun z => by simp [F]
    rw [← hn, ← hn]
    set p := F z; set q := F w
    -- compare with `-1/·`, which is an isometry, through `cosh`
    have h1 := UpperHalfPlane.dist_coe_le p q
    have h2 : ‖(p : ℂ)‖ ≤ dist (p : ℂ) q + ‖(q : ℂ)‖ := by
      rw [dist_eq_norm]; simpa using norm_add_le ((p : ℂ) - q) q
    have h3 : q.im ≤ ‖(q : ℂ)‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h4 : 1 ≤ Real.exp (dist p q) := Real.one_le_exp dist_nonneg
    calc ‖(p : ℂ)‖ ≤ q.im * (Real.exp (dist p q) - 1) + ‖(q : ℂ)‖ := by linarith
      _ ≤ ‖(q : ℂ)‖ * (Real.exp (dist p q) - 1) + ‖(q : ℂ)‖ := by gcongr
      _ = Real.exp (dist p q) * ‖(q : ℂ)‖ := by ring
      _ ≤ _ := by gcongr
  have l1 : Tendsto (fun ε : ℝ => ‖V z + ε‖) (𝓝[>] 0) (𝓝 ‖V z‖) := by
    have : Continuous fun ε : ℝ => ‖V z + ε‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun ε : ℝ => Real.exp (dist z w) * ‖V w + ε‖) (𝓝[>] 0) (𝓝 (Real.exp (dist z
      w) * ‖V w‖)) := by
    have : Continuous fun ε : ℝ => Real.exp (dist z w) * ‖V w + ε‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto l1 l2 (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end

section

/-! ## Coverings of plane domains by `ℍ` -/

/-- `p : ℍ → Y` is a holomorphic covering, that is, a universal covering of `Y`. -/
structure Cov (Y : Set ℂ) (p : ℍ → ℂ) : Prop where
  hol : Hol p
  cov : IsCoveringMapOn p Y
  maps : ∀ z, p z ∈ Y
  surj : ∀ y ∈ Y, ∃ z, p z = y

lemma dh_ne_of_injOn {q : ℍ → ℂ} (hq : Hol q) {z : ℍ} {U : Set ℍ} (hU : U ∈ 𝓝 z) (hi : InjOn q U) :
    dh q z ≠ 0 := by
  obtain ⟨O, hOU, hO, hz⟩ := _root_.mem_nhds_iff.1 hU
  have h1 : IsOpen ((↑) '' O : Set ℂ) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap O hO
  refine MLC.Koebe.deriv_ne_zero_of_injOn h1 (f := q ∘ UpperHalfPlane.ofComplex) ?_ ?_ ⟨z, hz, rfl⟩
  · rintro _ ⟨w, _, rfl⟩; exact (hq w).differentiableWithinAt
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] at h
    rw [hi (hOU hw) (hOU hw') h]

lemma Cov.dh_ne {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) (z : ℍ) : dh p z ≠ 0 := by
  obtain ⟨e, he, heq⟩ := h.cov.isLocalHomeomorphOn z (h.maps z)
  exact dh_ne_of_injOn h.hol (e.open_source.mem_nhds he) (heq ▸ e.injOn)

lemma hol_of_lift {F : ℍ → ℍ} (hF : Continuous F) {q g : ℍ → ℂ} (hq : Hol q) (hq' : ∀ z, dh q z ≠ 0)
    (hg : Hol g) (h : ∀ z, q (F z) = g z) : Hol (up F) := fun z => by
  have h1 := hq.hd (F z)
  have h3 : (up F ∘ UpperHalfPlane.ofComplex) (z : ℂ) = (F z : ℂ) := by simp
  rw [← h3] at h1
  refine (HasDerivAt.of_comp_left ?_ h1 (hg.hd z) (hq' _) ?_).differentiableAt
  · have h2 : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
      (UpperHalfPlane.mdifferentiableAt_ofComplex z.im_pos).continuousAt
    exact ((UpperHalfPlane.continuous_coe.comp hF).continuousAt).comp h2
  · exact Eventually.of_forall fun w => by simp [h]

lemma hol_of_lift' {F : ℍ → ℂ} (hF : Continuous F) {q : ℂ → ℂ} {g : ℍ → ℂ} (hq : Differentiable ℂ q)
    (hq' : ∀ z, deriv q (F z) ≠ 0) (hg : Hol g) (h : ∀ z, q (F z) = g z) : Hol F := fun z => by
  have h1 := (hq (F z)).hasDerivAt
  have h3 : (F ∘ UpperHalfPlane.ofComplex) (z : ℂ) = F z := by simp
  have h4 := hq' z
  rw [← h3] at h1 h4
  refine (HasDerivAt.of_comp_left ?_ h1 (hg.hd z) h4 ?_).differentiableAt
  · have h2 : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
      (UpperHalfPlane.mdifferentiableAt_ofComplex z.im_pos).continuousAt
    exact hF.continuousAt.comp h2
  · exact Eventually.of_forall fun w => by simp [h]

/-- Lifting through a covering. -/
lemma Cov.lift {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) {g : ℍ → ℂ} (hg : Hol g) (hgY : ∀ z, g z ∈ Y)
    {a b : ℍ} (hab : p b = g a) : ∃ F : ℍ → ℍ, Hol (up F) ∧ (∀ z, p (F z) = g z) ∧ F a = b := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := h.cov.existsUnique_continuousMap_lifts (⟨g, hg.continuous⟩ : C(ℍ, ℂ))
    (a₀ := a) (e₀ := b) hab hgY
  have h3 : ∀ z, p (F z) = g z := fun z => congrFun h2 z
  exact ⟨F, hol_of_lift F.continuous h.hol h.dh_ne hg h3, h3, h1⟩

lemma injOn_nhds_of_dh_ne {q : ℍ → ℂ} (hq : Hol q) {b : ℍ} (h : dh q b ≠ 0) :
    ∃ U ∈ 𝓝 b, InjOn q U := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : AnalyticAt ℂ (q ∘ UpperHalfPlane.ofComplex) b :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (hq ⟨z, hz⟩).differentiableWithinAt) hU) _ b.im_pos
  have h2 : HasStrictDerivAt (q ∘ UpperHalfPlane.ofComplex) (dh q b) b := h1.hasStrictDerivAt
  have h3 := h2.hasStrictFDerivAt_equiv h
  set e := h3.toOpenPartialHomeomorph _
  refine ⟨(↑) ⁻¹' e.source, UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds h3.mem_toOpenPartialHomeomorph_source), fun x hx y hy hxy => ?_⟩
  have : (x : ℂ) = y := e.injOn hx hy (by
    change (q ∘ UpperHalfPlane.ofComplex) x = (q ∘ UpperHalfPlane.ofComplex) y; simpa using hxy)
  exact UpperHalfPlane.ext this

/-- Two solutions of `Q ∘ I = p` that agree at a point agree near it. -/
lemma lift_unique_near {Q p : ℍ → ℂ} (hQ : Hol Q) {z₀ : ℍ} (hp' : dh p z₀ ≠ 0)
    {I J : ℍ → ℍ} (hI : Hol (up I)) (hJ : ContinuousAt J z₀) (h1 : ∀ z, Q (I z) = p z)
    (h2 : ∀ᶠ z in 𝓝 z₀, Q (J z) = p z) (h0 : I z₀ = J z₀) : ∀ᶠ z in 𝓝 z₀, I z = J z := by
  have e : Q ∘ I = p := funext h1
  have h3 : dh Q (I z₀) ≠ 0 := fun h => hp' (by rw [← e, dh_comp hQ hI, h, zero_mul])
  obtain ⟨U, hU, hUi⟩ := injOn_nhds_of_dh_ne hQ h3
  filter_upwards [h2, hI.upc.continuousAt.preimage_mem_nhds hU, hJ.preimage_mem_nhds (h0 ▸ hU)]
      with z e1 e2 e3
  exact hUi e2 e3 ((h1 z).trans e1.symm)

lemma lift_unique {Q p : ℍ → ℂ} (hQ : Hol Q) {z₀ : ℍ} (hp' : dh p z₀ ≠ 0) {I J : ℍ → ℍ}
    (hI : Hol (up I))
    (hJ : Hol (up J)) (h1 : ∀ z, Q (I z) = p z) (h2 : ∀ z, Q (J z) = p z) (h0 : I z₀ = J z₀) : I =
        J := by
  have := Hol.eq_of_eventuallyEq hI hJ ((lift_unique_near hQ hp' hI hJ.upc.continuousAt h1
    (Eventually.of_forall h2) h0).mono fun z hz => congrArg _ hz)
  funext z; exact UpperHalfPlane.ext (congrFun this z)

/-- The deck-type map between two coverings of the same domain, with its inverse; both are
isometries. -/
lemma Cov.exists_iso {Y : Set ℂ} {p p' : ℍ → ℂ} (h : Cov Y p) (h' : Cov Y p') {a b : ℍ}
    (hab : p' b = p a) :
    ∃ g k : ℍ → ℍ, Hol (up g) ∧ Hol (up k) ∧ (∀ z, p' (g z) = p z) ∧ (∀ z, p (k z) = p' z) ∧ g a =
        b ∧
      (∀ z, k (g z) = z) ∧ (∀ z, g (k z) = z) ∧ (∀ z w, dist (g z) (g w) = dist z w) ∧
      ∀ z w, dist (k z) (k w) = dist z w := by
  obtain ⟨g, hg, hg1, hg2⟩ := h'.lift h.hol h.maps hab
  obtain ⟨k, hk, hk1, hk2⟩ := h.lift h'.hol h'.maps hab.symm
  have h1 : ∀ z, k (g z) = z := congrFun (lift_unique h.hol (h.dh_ne a) (hk.up_comp hg) hol_coe
    (fun z => by simp [hk1, hg1]) (fun z => rfl) (by simp [hg2, hk2]))
  have h2 : ∀ z, g (k z) = z := congrFun (lift_unique h'.hol (h'.dh_ne b) (hg.up_comp hk) hol_coe
    (fun z => by simp [hk1, hg1]) (fun z => rfl) (by simp [hg2, hk2]))
  refine ⟨g, k, hg, hk, hg1, hk1, hg2, h1, h2, fun z w => le_antisymm (schwarz_pick hg z w) ?_,
    fun z w => le_antisymm (schwarz_pick hk z w) ?_⟩
  · have := schwarz_pick hk (g z) (g w); rwa [h1, h1] at this
  · have := schwarz_pick hg (k z) (k w); rwa [h2, h2] at this

lemma differentiable_f (c : ℂ) : Differentiable ℂ (f c) := by unfold f; fun_prop

lemma hasDerivAt_f (c z : ℂ) : HasDerivAt (f c) (2 * z) z :=
  by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const c
  exact h

lemma isCoveringMapOn_f (c : ℂ) : IsCoveringMapOn (f c) {c}ᶜ := by
  have h1 := (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).homeomorph_comp (Homeomorph.addRight c)
  have h2 : (Homeomorph.addRight c) ∘ (fun x : ℂ => x ^ 2) = f c := rfl
  rw [h2] at h1
  refine h1.mono fun x hx => ?_
  change x + -c ≠ 0
  exact fun h => hx (by rw [mem_singleton_iff]; linear_combination h)

/-- Inverse lifts of order `1`. -/
lemma Cov.invLift_one {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) {c : ℂ} (hc : c ∉ Y) (hY : ∀ z,
    f c z ∈ Y → z ∈ Y)
    {x y : ℍ} (hxy : f c (p y) = p x) : ∃ I : ℍ → ℍ, Hol (up I) ∧ (∀ z, f c (p (I z)) = p z)
        ∧ I x = y := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := (isCoveringMapOn_f c).existsUnique_continuousMap_lifts
    (⟨p, h.hol.continuous⟩ : C(ℍ, ℂ)) (a₀ := x) (e₀ := p y) hxy
    fun z hz => hc (by have := h.maps z; rwa [show p z = c from hz] at this)
  have h3 : ∀ z, f c (F z) = p z := fun z => congrFun h2 z
  have h4 : Hol F := hol_of_lift' F.continuous (differentiable_f c) (fun z hz => by
    rw [(hasDerivAt_f c (F z)).deriv] at hz
    have h0 : F z = 0 := by simpa using hz
    have := h3 z
    rw [h0] at this
    exact hc (by have h5 := h.maps z; rw [← this] at h5; simpa [f] using h5)) h.hol h3
  obtain ⟨I, hI, hI1, hI2⟩ := h.lift h4 (fun z => hY _ (by rw [h3]; exact h.maps z)) (a := x)
      (b := y) h1.symm
  exact ⟨I, hI, fun z => by rw [hI1, h3], hI2⟩

/-- Inverse lifts of order `j` (paper, A.4). -/
lemma Cov.invLift {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) {c : ℂ} (hc : c ∉ Y) (hY : ∀ z,
    f c z ∈ Y → z ∈ Y)
    (j : ℕ) {x y : ℍ} (hxy : (f c)^[j] (p y) = p x) :
    ∃ I : ℍ → ℍ, Hol (up I) ∧ (∀ z, (f c)^[j] (p (I z)) = p z) ∧ I x = y := by
  induction j generalizing y with
  | zero =>
    obtain ⟨g, -, hg, -, hg1, -, hg2, -⟩ := h.exists_iso h (a := x) (b := y) (by simpa using hxy)
    exact ⟨g, hg, fun z => by simpa using hg1 z, hg2⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply] at hxy
    have hmem : ∀ i w, (f c)^[i] w ∈ Y → w ∈ Y := by
      intro i; induction i with
      | zero => exact fun w hw => hw
      | succ i hi => exact fun w hw => hY _ (hi _ (by rwa [Function.iterate_succ_apply] at hw))
    obtain ⟨y', hy'⟩ := h.surj (f c (p y)) (hmem j _ (hxy ▸ h.maps x))
    obtain ⟨I, hI, hI1, hI2⟩ := ih (y := y') (by rw [hy', hxy])
    obtain ⟨J, hJ, hJ1, hJ2⟩ := h.invLift_one hc hY hy'.symm
    exact ⟨J ∘ I, hJ.up_comp hI, fun z => by
      rw [Function.iterate_succ_apply, Function.comp_apply, hJ1, hI1], by simp [hI2, hJ2]⟩

end

section

/-! ## Cusps, and inverse lifts that fix a cusp -/

/-- `e(z) = exp(2πiz)`. -/
noncomputable def ee (z : ℂ) : ℂ := exp (2 * π * I * z)

lemma ee_eq (z : ℂ) : Function.Periodic.qParam 1 z = ee z := by simp [Function.Periodic.qParam, ee]

lemma norm_ee (z : ℂ) : ‖ee z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [← ee_eq, Function.Periodic.norm_qParam]; congr 1; ring

lemma ee_ne (z : ℂ) : ee z ≠ 0 := exp_ne_zero _

lemma ee_mem (z : ℍ) : ee z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ee, Real.exp_lt_one_iff]
  have := z.im_pos
  simp only [UpperHalfPlane.coe_im]
  have := Real.pi_pos
  nlinarith [mul_pos this z.im_pos]

lemma exists_ee {t : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ < 1) : ∃ z : ℍ, ee z = t := by
  have h2 : 0 < (Function.Periodic.invQParam 1 t).im := by
    rw [Function.Periodic.im_invQParam]
    have := Real.log_neg (norm_pos_iff.2 h0) h1
    have := Real.pi_pos
    have : -1 / (2 * π) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    nlinarith [mul_pos_of_neg_of_neg this ‹Real.log ‖t‖ < 0›]
  exact ⟨⟨_, h2⟩, by rw [← ee_eq]; exact Function.Periodic.qParam_right_inv one_ne_zero h0⟩

lemma differentiable_ee : Differentiable ℂ ee := by unfold ee; fun_prop

lemma ee_add_int (z : ℂ) (n : ℤ) : ee (z + n) = ee z := by
  rw [ee, ee, exp_eq_exp_iff_exists_int]; exact ⟨n, by ring⟩

lemma ee_eq_iff {z w : ℂ} : ee z = ee w ↔ ∃ n : ℤ, z = w + n := by
  rw [ee, ee, exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have h : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [show 2 * π * I * w + n * (2 * π * I) = 2 * π * I * (w + n) by ring, mul_right_inj' h]

/-- Integer translations. -/
def tr (n : ℤ) (z : ℍ) : ℍ := (n : ℝ) +ᵥ z

@[simp] lemma coe_tr (n : ℤ) (z : ℍ) : (tr n z : ℂ) = z + n := by
  rw [tr, UpperHalfPlane.coe_vadd]; push_cast; ring

@[simp] lemma tr_im (n : ℤ) (z : ℍ) : (tr n z).im = z.im := UpperHalfPlane.vadd_im _ _

lemma hol_tr (n : ℤ) : Hol (up (tr n)) :=
  hol_of (g := fun z => z + n) (fun _ => by fun_prop) fun z => by simp

/-- `p` is a universal covering of `Y` normalized at the puncture `w`: it is `φ ∘ e` with the cusp
chart `φ`
of `Y` at `w` (paper, Section 2.6 and Appendix A.1), extended by `φ(0) = w`. -/
structure Cusp (Y : Set ℂ) (w : ℂ) (p : ℍ → ℂ) : Prop extends Cov Y p where
  chart : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = w ∧ deriv φ 0 ≠ 0 ∧ ∀ z : ℍ, p z =
      φ (ee z)

lemma Cusp.tr_eq {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) (n : ℤ) (z : ℍ) : p (tr n z) =
    p z := by
  obtain ⟨φ, -, -, -, h4⟩ := h.chart
  rw [h4, h4, coe_tr, ee_add_int]

/-- Points high in the cusp. -/
lemma small_ee {ρ : ℝ} (hρ : 0 < ρ) : ∃ H : ℝ, 0 < H ∧ ∀ z : ℂ, H < z.im → ‖ee z‖ < ρ := by
  refine ⟨max 1 (-Real.log ρ), by positivity, fun z hz => ?_⟩
  rw [norm_ee, ← Real.lt_log_iff_exp_lt hρ]
  have h1 := (le_max_left _ _).trans_lt hz
  have h2 := (le_max_right _ _).trans_lt hz
  nlinarith [Real.pi_gt_three]

/-- High in the cusp the covering is injective modulo translations. -/
lemma Cusp.high_inj {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) :
    ∃ H : ℝ, 0 < H ∧ ∀ z z' : ℍ, H < z.im → H < z'.im → p z = p z' → ∃ n : ℤ, z' = tr n z := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have ha : AnalyticAt ℂ φ 0 := h1.analyticAt (ball_mem_nhds _ one_pos)
  obtain ⟨g, -, -, -, hg, -⟩ := Lin.exists_local_inverse ha rfl ha.differentiableAt.hasDerivAt h3
  obtain ⟨ρ, hρ, hg⟩ := Metric.eventually_nhds_iff.1 hg
  obtain ⟨H, hH, h5⟩ := small_ee hρ
  refine ⟨H, hH, fun z z' hz hz' hzz => ?_⟩
  have e1 := hg (y := ee z) (by simpa using h5 z hz)
  have e2 := hg (y := ee z') (by simpa using h5 z' hz')
  rw [← h4] at e1 e2
  rw [← hzz, e1] at e2
  obtain ⟨n, hn⟩ := ee_eq_iff.1 e2.symm
  exact ⟨n, UpperHalfPlane.ext (by simpa using hn)⟩

/-- Near the cusp `p` is close to `w`. -/
lemma Cusp.tendsto {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ z : ℍ, H < z.im → ‖p z - w‖ < ε := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have ha : ContinuousAt φ 0 := (h1.analyticAt (ball_mem_nhds _ one_pos)).continuousAt
  obtain ⟨ρ, hρ, hg⟩ := Metric.continuousAt_iff.1 ha ε hε
  obtain ⟨H, hH, h5⟩ := small_ee hρ
  refine ⟨H, hH, fun z hz => ?_⟩
  have := hg (x := ee z) (by simpa using h5 z hz)
  rwa [h2, ← h4, dist_eq_norm] at this

/-- An inverse lift of `P` that fixes the cusp at `∞`: `I(z) = z + (i/2π) V(e(z))`, `Re V ≥ 0`. -/
structure InvL (P : ℂ → ℂ) (p : ℍ → ℂ) (J : ℍ → ℍ) (V : ℂ → ℂ) : Prop where
  hol : Hol (up J)
  lift : ∀ z, P (p (J z)) = p z
  diff : DifferentiableOn ℂ V (ball 0 1)
  form : ∀ z : ℍ, (J z : ℂ) = z + I / (2 * π) * V (ee z)
  re : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (V t).re

/-- Construction of the inverse lift at a cusp (paper, proof of Lemma A.6(a), second case). -/
theorem Cusp.exists_invL {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) {c : ℂ} (hc : c ∉ Y)
    (hY : ∀ z, f c z ∈ Y → z ∈ Y) {j : ℕ} (hw : (f c)^[j] w = w) {M : ℂ} (hM : HasDerivAt (f
        c)^[j] M w)
    (hM0 : M ≠ 0) : ∃ J V, InvL (f c)^[j] p J V ∧ V 0 = -log M⁻¹ := by
  set P := (f c)^[j] with hP
  have hPd : Differentiable ℂ P := (differentiable_f c).iterate j
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have ha : AnalyticAt ℂ φ 0 := h1.analyticAt (ball_mem_nhds _ one_pos)
  have hφ := ha.differentiableAt.hasDerivAt
  -- the local inverse branch in the cusp chart
  have hQ : AnalyticAt ℂ (P ∘ φ) 0 := (hPd.analyticAt _).comp ha
  have hQ' : HasDerivAt (P ∘ φ) (M * deriv φ 0) 0 := by
    have : HasDerivAt P M (φ 0) := by rw [h2]; exact hM
    exact this.comp 0 hφ
  obtain ⟨L, hL, hL0, hL', -, hL2⟩ := Lin.exists_local_inverse hQ (b := w) (by simp [h2, hw]) hQ'
    (mul_ne_zero hM0 h3)
  set B := L ∘ φ
  have hB : AnalyticAt ℂ B 0 := AnalyticAt.comp (by rw [h2]; exact hL) ha
  have hB0 : B 0 = 0 := by simp [B, h2, hL0]
  have hB' : HasDerivAt B M⁻¹ 0 := by
    have : HasDerivAt L (M * deriv φ 0)⁻¹ (φ 0) := by rw [h2]; exact hL'
    convert this.comp 0 hφ using 1
    field_simp
  have hB2 : ∀ᶠ t in 𝓝 0, P (φ (B t)) = φ t := by
    have : Tendsto φ (𝓝 0) (𝓝 w) := by have := hφ.continuousAt.tendsto; rwa [h2] at this
    exact this.eventually hL2
  -- its logarithm
  set q := dslope B 0
  have hq : AnalyticAt ℂ q 0 := by
    obtain ⟨s, hs, hsd⟩ := (hB.eventually_analyticAt.mono fun x hx =>
        hx.differentiableAt).exists_mem
    refine DifferentiableOn.analyticAt (s := s) ((differentiableOn_dslope hs).2 fun x hx =>
      (hsd x hx).differentiableWithinAt) hs
  have hq0 : q 0 = M⁻¹ := by rw [show q 0 = deriv B 0 from dslope_same _ _, hB'.deriv]
  have hMi : M⁻¹ ≠ 0 := inv_ne_zero hM0
  set U : ℂ → ℂ := fun t => -log M⁻¹ - log (q t / M⁻¹)
  have hU0 : U 0 = -log M⁻¹ := by
    change -log M⁻¹ - log (q 0 / M⁻¹) = _
    rw [hq0, div_self hMi, log_one, sub_zero]
  have hU : AnalyticAt ℂ U 0 := by
    refine analyticAt_const.sub ((hq.div analyticAt_const hMi).clog ?_)
    simp [hq0, hMi]
  have hBU : ∀ᶠ t in 𝓝 0, B t = t * exp (-U t) := by
    have : ∀ᶠ t in 𝓝 0, q t ≠ 0 := hq.continuousAt.eventually_ne (by rw [hq0]; exact hMi)
    filter_upwards [this] with t ht
    have e1 : exp (-U t) = q t := by
      simp only [U]
      rw [neg_sub, sub_neg_eq_add, exp_add, exp_log (div_ne_zero ht hMi), exp_log hMi]
      field_simp
    have := sub_smul_dslope B 0 t
    rw [e1]
    simpa [hB0] using this.symm
  have hUK : ∀ᶠ t in 𝓝 0, ‖U t‖ < ‖U 0‖ + 1 := hU.continuousAt.norm.eventually_lt_const (by
      linarith)
  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff.1
    ((hU.eventually_analyticAt.and hUK).and (hB2.and hBU))
  obtain ⟨H₀, hH₀, hsm⟩ := small_ee hρ
  set H := max H₀ (‖U 0‖ + 1)
  have hall' : ∀ z : ℂ, H < z.im → AnalyticAt ℂ U (ee z) ∧ ‖U (ee z)‖ < ‖U 0‖ + 1 ∧
      P (φ (B (ee z))) = φ (ee z) ∧ B (ee z) = ee z * exp (-U (ee z)) := fun z hz => by
    obtain ⟨⟨a, b⟩, c, d⟩ := hall (y := ee z) (by simpa using hsm z ((le_max_left _ _).trans_lt hz))
    exact ⟨a, b, c, d⟩
  -- the local lift
  have hpi := Real.pi_gt_three
  have him : ∀ v : ℂ, (I / (2 * π) * v).im = v.re / (2 * π) := fun v => by
    rw [show I / (2 * π) * v = (I * v) / ((2 * π : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]; simp
  set G : ℂ → ℂ := fun z => z + I / (2 * π) * U (ee z)
  have hGim : ∀ z : ℂ, H < z.im → 0 < (G z).im := fun z hz => by
    have e1 := (hall' z hz).2.1
    have e2 : -‖U (ee z)‖ ≤ (U (ee z)).re := (abs_le.1 (Complex.abs_re_le_norm _)).1
    have e3 := (le_max_right _ _).trans_lt hz
    have e4 : -‖U (ee z)‖ ≤ (U (ee z)).re / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg (U (ee z))]
    simp only [G, add_im, him]
    linarith
  set J₀ : ℍ → ℍ := fun z => UpperHalfPlane.ofComplex (G z)
  have hJ₀ : ∀ z : ℍ, H < z.im → (J₀ z : ℂ) = G z := fun z hz => by
    simp only [J₀, UpperHalfPlane.ofComplex_apply_of_im_pos (hGim z hz)]
  have hee : ∀ z v : ℂ, ee (z + I / (2 * π) * v) = ee z * exp (-v) := fun z v => by
    rw [ee, ee, ← exp_add]; congr 1
    have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
    linear_combination v * I_sq
  have hJ₀2 : ∀ z : ℍ, H < z.im → P (p (J₀ z)) = p z := fun z hz => by
    obtain ⟨-, -, e1, e2⟩ := hall' z hz
    rw [h4, hJ₀ z hz, h4, ← e1, e2, ← hee]
  -- the global lift
  set z₀ : ℍ := ⟨⟨0, H + 1⟩, by simp only [H]; positivity⟩
  have hz₀ : H < z₀.im := by change H < H + 1; linarith
  obtain ⟨J, hJ, hJ1, hJ2⟩ := h.toCov.invLift hc hY j (x := z₀) (y := J₀ z₀) (hJ₀2 z₀ hz₀)
  have hPp : Hol (P ∘ p) := h.hol.post fun z => hPd _
  have hhigh : ∀ z : ℍ, H < z.im → ∀ᶠ z' : ℍ in 𝓝 z, H < z'.im := fun z hz =>
    UpperHalfPlane.continuous_im.continuousAt.eventually_const_lt hz
  have hGd : ∀ z : ℂ, H < z.im → DifferentiableAt ℂ G z := fun z hz => by
    have := (hall' z hz).1.differentiableAt
    have := this.comp z (differentiable_ee z)
    exact differentiableAt_id.add (this.const_mul _)
  have hJ₀c : ContinuousAt J₀ z₀ := by
    rw [UpperHalfPlane.isEmbedding_coe.continuousAt_iff]
    have e1 : ContinuousAt (fun z : ℍ => G z) z₀ :=
      ContinuousAt.comp (g := G) (hGd z₀ hz₀).continuousAt
          UpperHalfPlane.continuous_coe.continuousAt
    exact e1.congr ((hhigh z₀ hz₀).mono fun z hz => (hJ₀ z hz).symm)
  have hnear : ∀ᶠ z in 𝓝 z₀, J z = J₀ z := lift_unique_near hPp (h.dh_ne z₀) hJ hJ₀c hJ1
    ((hhigh z₀ hz₀).mono fun z hz => hJ₀2 z hz) hJ2
  -- `V`
  set v : ℍ → ℂ := fun z => -(2 * π * I) * ((J z : ℂ) - z)
  have hv : Hol v := fun z => ((hJ z).sub (hol_coe z)).const_mul _
  have hvU : ∀ z : ℍ, H < z.im → v z = U (ee z) := by
    have hO : IsOpen {z : ℂ | H < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hHp : ∀ z : ℂ, H < z.im → 0 < z.im := fun z hz => lt_trans (by positivity) hz
    have a1 : AnalyticOnNhd ℂ (v ∘ UpperHalfPlane.ofComplex) {z : ℂ | H < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (hv ⟨z, hHp z hz⟩).differentiableWithinAt) hO
    have a2 : AnalyticOnNhd ℂ (U ∘ ee) {z : ℂ | H < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => ((hall' z hz).1.differentiableAt.comp z
        (differentiable_ee z)).differentiableWithinAt) hO
    have a3 := a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_halfSpace_im_gt H).isPreconnected
      (show (z₀ : ℂ) ∈ {z : ℂ | H < z.im} from hz₀) (eventually_coe (by
        filter_upwards [hnear, hhigh z₀ hz₀] with z e1 e2
        have hpc : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, v, e1, hJ₀ z e2, G]
        field_simp
        linear_combination -(U (ee z)) * I_sq))
    intro z hz
    simpa using a3 hz
  have hvp : ∀ z : ℍ, v (((1 : ℝ)) +ᵥ z) = v z := by
    have hT := hol_tr 1
    have e0 : ∀ z : ℍ, tr 1 z = (1 : ℝ) +ᵥ z := fun z => by simp [tr]
    have := Hol.eq_of_eventuallyEq (hv.comp hT) hv (z₀ := z₀) ((hhigh z₀ hz₀).mono fun z hz => by
      rw [Function.comp_apply, hvU _ (by simpa using hz), hvU z hz, coe_tr, ee_add_int])
    intro z
    rw [← e0]; exact congrFun this z
  have hper := UpperHalfPlane.periodic_comp_ofComplex (h := 1) hvp
  set V := Function.Periodic.cuspFunction 1 (v ∘ UpperHalfPlane.ofComplex)
  have hVv : ∀ z : ℍ, V (ee z) = v z := fun z => by
    rw [← ee_eq]
    exact (Function.Periodic.eq_cuspFunction one_ne_zero hper z).trans (by simp)
  have hIinf : ∀ᶠ z in comap Complex.im atTop, H < z.im := tendsto_comap.eventually_gt_atTop H
  have hIv : ∀ᶠ z in comap Complex.im atTop, (v ∘ UpperHalfPlane.ofComplex) z = U (ee z) :=
    hIinf.mono fun z hz => by
      have hz0 : 0 < z.im := lt_trans (by positivity) hz
      rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz0]
      exact hvU ⟨z, hz0⟩ hz
  have hId : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (v ∘ UpperHalfPlane.ofComplex) z :=
    hIinf.mono fun z hz => hv ⟨z, lt_trans (by positivity) hz⟩
  have hIU : Tendsto (v ∘ UpperHalfPlane.ofComplex) (comap Complex.im atTop) (𝓝 (U 0)) := by
    have e1 : Tendsto (fun z => U (Function.Periodic.qParam 1 z)) (comap Complex.im atTop)
        (𝓝 (U 0)) :=
      hU.continuousAt.tendsto.comp ((Function.Periodic.qParam_tendsto one_pos).mono_right
          nhdsWithin_le_nhds)
    exact e1.congr' (hIv.mono fun z hz => by rw [hz, ee_eq])
  have hbd : BoundedAtFilter (comap Complex.im atTop) (v ∘ UpperHalfPlane.ofComplex) :=
      hIU.isBigO_one ℝ
  have hV0 : DifferentiableAt ℂ V 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero one_pos hper hId hbd
  have hne : NeBot (comap Complex.im atTop) := by
    rw [comap_neBot_iff_frequently]
    exact Eventually.frequently (Eventually.of_forall fun y => ⟨⟨0, y⟩, rfl⟩)
  have hV0' : V 0 = U 0 := tendsto_nhds_unique
    (Function.Periodic.tendsto_at_I_inf one_pos hper hId hbd) hIU
  have hVd : DifferentiableOn ℂ V (ball 0 1) := fun t ht => by
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases eq_or_ne t 0 with rfl | h0
    · exact hV0
    · obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
      rw [← ee_eq]
      exact Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper (hv z)
  have hform : ∀ z : ℍ, (J z : ℂ) = z + I / (2 * π) * V (ee z) := fun z => by
    have hpc : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [hVv]
    simp only [v]
    field_simp
    linear_combination ((J z : ℂ) - z) * I_sq
  have hre0 : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → 0 ≤ (V t).re := by
    set W : ℂ → ℂ := fun t => t * exp (-V t)
    have hWm : MapsTo W (ball 0 1) (closedBall 0 1) := fun t ht => by
      rcases eq_or_ne t 0 with rfl | h0
      · simp [W]
      · obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
        have : W (ee z) = ee (J z) := by rw [hform, hee]
        rw [this]; exact ball_subset_closedBall (ee_mem _)
    intro t ht h0
    have e1 := norm_le_norm_of_mapsTo_ball (f := W) (z := t)
      (differentiableOn_id.mul hVd.neg.cexp) hWm (by simp [W]) (by simpa using ht)
    rw [norm_mul, Complex.norm_exp] at e1
    have e2 : Real.exp (-V t).re ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [norm_pos_iff.2 h0]
    rw [Real.exp_le_one_iff] at e2
    simpa using e2
  refine ⟨J, V, ⟨hJ, hJ1, hVd, hform, fun t ht => ?_⟩, hV0'.trans hU0⟩
  rcases eq_or_ne t 0 with rfl | h0
  · have e1 : Tendsto (fun t => (V t).re) (𝓝[≠] 0) (𝓝 (V 0).re) :=
      (Complex.continuous_re.continuousAt.comp hV0.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
    refine ge_of_tendsto e1 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
        with t h1 h2
    exact hre0 t h2 h1
  · exact hre0 t ht h0

end

section

/-! ## Inverse lifts close to the identity (Lemma A.5 and the proof of Lemma A.6(a)) -/

section invl
variable {P : ℂ → ℂ} {p : ℍ → ℂ} {J : ℍ → ℍ} {V : ℂ → ℂ}

lemma InvL.hv (h : InvL P p J V) : Hol fun z : ℍ => V (ee z) := fun z => by
  have h1 : DifferentiableAt ℂ V (ee z) := h.diff.differentiableAt (isOpen_ball.mem_nhds (ee_mem z))
  exact hol_of (g := V ∘ ee) (fun z => (h.diff.differentiableAt (isOpen_ball.mem_nhds (ee_mem
      z))).comp _
    (differentiable_ee z)) (fun z => rfl) z

lemma InvL.growth (h : InvL P p J V) (z w : ℍ) : ‖V (ee z)‖ ≤ Real.exp (dist z w) * ‖V (ee w)‖ :=
  growth_re h.hv (fun z => h.re _ (ee_mem z)) z w

lemma im_aux (v : ℂ) : (I / (2 * π) * v).im = v.re / (2 * π) := by
  rw [show I / (2 * π) * v = (I * v) / ((2 * π : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]; simp

lemma InvL.im_le (h : InvL P p J V) (z : ℍ) : z.im ≤ (J z).im := by
  have h1 := congrArg Complex.im (h.form z)
  rw [add_im, im_aux] at h1
  have h2 : 0 ≤ (V (ee z)).re / (2 * π) := div_nonneg (h.re _ (ee_mem z)) (by positivity)
  simp only [UpperHalfPlane.coe_im] at h1
  linarith

lemma InvL.dist_coe (h : InvL P p J V) (z : ℍ) : dist (z : ℂ) (J z) = ‖V (ee z)‖ / (2 * π) := by
  rw [h.form, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_div, norm_I, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp
  ring

/-- Displacement of a point by a map that raises it by a bounded Euclidean amount. -/
lemma dist_le_of_im_le {z w : ℍ} (h : z.im ≤ w.im) : dist z w ≤ dist (z : ℂ) w / z.im := by
  refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt z w).trans ?_
  have h1 : z.im ≤ √(z.im * w.im) := Real.le_sqrt_of_sq_le (by nlinarith [z.im_pos])
  gcongr

lemma InvL.tr_comm (h : InvL P p J V) (n : ℤ) (z : ℍ) : J (tr n z) = tr n (J z) := by
  apply UpperHalfPlane.ext
  rw [h.form, coe_tr, coe_tr, h.form, ee_add_int]; ring

/-- In a horostrip a nontrivial inverse lift moves points by a definite amount. -/
lemma InvL.lower (h : InvL P p J V) (hne : ∃ z, J z ≠ z) (H : ℝ) (hH : 0 < H) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y : ℍ, y.im ≤ H → κ ≤ dist y (J y) :=
  by
  have h0 : ∀ z : ℍ, V (ee z) ≠ 0 := by
    intro z hz
    obtain ⟨w, hw⟩ := hne
    have := h.growth w z
    rw [hz, norm_zero, mul_zero] at this
    apply hw
    apply UpperHalfPlane.ext
    rw [h.form, norm_le_zero_iff.1 this]; ring
  let σ : ℝ → ℍ := fun x => ⟨⟨x, H⟩, hH⟩
  have hσ : Continuous σ :=
    by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact
      Complex.continuous_ofReal.comp continuous_id |>.add continuous_const |>.congr fun x =>
        by
        change ((x : ℂ) + (H : ℂ) * I) = (⟨x, H⟩ : ℂ)
        apply Complex.ext <;> simp
  obtain ⟨x₀, -, hx₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by simp⟩
      ((h.hv.continuous.comp hσ).norm.continuousOn)
  set m := ‖V (ee (σ x₀))‖
  have hm : 0 < m := norm_pos_iff.2 (h0 _)
  have hπ := Real.pi_pos
  refine
    ⟨Real.log (1 + m / (2 * π * H)),
      Real.log_pos (by linarith [show 0 < m / (2 * π * H) by positivity]), fun y hy => ?_⟩
      -- compare with the point above `y` at height `H`
  have h1 : m ≤ ‖V (ee (σ y.re))‖ :=
    by
    have e : ee (σ y.re) = ee (σ (Int.fract y.re)) :=
      by
      rw [ee_eq_iff]
      exact ⟨⌊y.re⌋, by apply Complex.ext <;> simp [σ]⟩
    rw [e]
    exact hx₀ (mem_Icc.2 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have h2 := h.growth (σ y.re) y
  have h3 : Real.exp (dist (σ y.re) y) = H / y.im :=
    by
    rw [UpperHalfPlane.dist_of_re_eq (show (σ y.re).re = y.re from rfl), Real.dist_eq]
    have e : (σ y.re).im = H := rfl
    rw [e, ← Real.log_div hH.ne' y.im_pos.ne',
      abs_of_nonneg (Real.log_nonneg ((one_le_div y.im_pos).2 hy)),
      Real.exp_log (div_pos hH y.im_pos)]
  rw [h3] at h2
  have h4 := UpperHalfPlane.dist_coe_le (J y) y
  rw [dist_comm, h.dist_coe, dist_comm] at h4
  have h5 : m / (2 * π * H) ≤ Real.exp (dist y (J y)) - 1 :=
    by
    have hy0 := y.im_pos
    have e1 : m * y.im ≤ H * ‖V (ee y)‖ :=
      by
      have := h1.trans h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hy0] at this
      exact this
    rw [div_le_iff₀ (by positivity)] at h4 ⊢
    have : m * y.im ≤ ((Real.exp (dist y (J y)) - 1) * (2 * π * H)) * y.im := by nlinarith
    exact le_of_mul_le_mul_right this hy0
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith

/-- High in the cusp an inverse lift followed by a translation moves points little. -/
lemma InvL.high (h : InvL P p J V) (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ z : ℍ, H < z.im → dist z (tr n (J z)) ≤ ε := by
  have hc : ContinuousAt V 0 := (h.diff.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 (hc.norm.eventually_lt_const (lt_add_one ‖V
      0‖))
  obtain ⟨H, hH, h2⟩ := small_ee hρ
  set K := |(n : ℝ)| + (‖V 0‖ + 1)
  have hK : 0 < K := by positivity
  refine ⟨max H (K / ε), by positivity, fun z hz => ?_⟩
  have h3 := h1 (y := ee z) (by simpa using h2 z ((le_max_left _ _).trans_lt hz))
  have h4 := (le_max_right _ _).trans_lt hz
  refine (dist_le_of_im_le (by simpa using h.im_le z)).trans ?_
  rw [div_le_iff₀ z.im_pos]
  rw [div_lt_iff₀ hε] at h4
  have h5 : dist (z : ℂ) (tr n (J z)) ≤ K := by
    rw [coe_tr]
    calc dist (z : ℂ) ((J z : ℂ) + n) ≤ dist (z : ℂ) (J z) + dist (J z : ℂ) ((J z : ℂ) + n) :=
        dist_triangle _ _ _
      _ = ‖V (ee z)‖ / (2 * π) + |(n : ℝ)| := by
        rw [h.dist_coe, dist_eq_norm (J z : ℂ), sub_add_cancel_left, norm_neg, Complex.norm_intCast]
      _ ≤ (‖V 0‖ + 1) + |(n : ℝ)| := by
        gcongr
        exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans h3.le
      _ = K := add_comm _ _
  linarith

/-- The set `S_w` of the paper, with `a = 2000` and `31` in place of `32`. -/
def Sset (V : ℂ → ℂ) (δ : ℝ) : Set ℍ := {z | 2000 * δ ≤ z.im ∧ z.im ≤ 4000 * δ ∧ ‖V (ee z)‖ ≤ 31 *
    δ}

/-- The point at Euclidean height `|s|` above `z`. -/
def vert (z : ℍ) (s : ℝ) : ℍ := ⟨⟨z.re, z.im + |s|⟩, add_pos_of_pos_of_nonneg z.im_pos (abs_nonneg
    s)⟩

@[simp] lemma vert_im (z : ℍ) (s : ℝ) : (vert z s).im = z.im + |s| := rfl
@[simp] lemma vert_re (z : ℍ) (s : ℝ) : (vert z s).re = z.re := rfl
lemma vert_zero (z : ℍ) : vert z 0 = z := UpperHalfPlane.ext (by apply Complex.ext <;> simp [vert])

lemma continuous_vert (z : ℍ) : Continuous (vert z) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have : Continuous fun s : ℝ => (z : ℂ) + (|s| : ℝ) * I := by fun_prop
  exact this.congr fun s => by apply Complex.ext <;> simp [vert]

/-- (A.29): `J` moves the points at distance at most `3/2` from the vertical line above a point of
`S_w`
by at most `1/20`. -/
lemma InvL.move (h : InvL P p J V) {δ : ℝ} (hδ : 0 < δ) {z : ℍ} (hz : z ∈ Sset V δ) (s : ℝ) {z' : ℍ}
    (hz' : dist z' (vert z s) ≤ 3 / 2) : dist z' (J z') ≤ 1 / 20 := by
  refine (dist_le_of_im_le (h.im_le z')).trans ?_
  rw [h.dist_coe]
  obtain ⟨h1, -, h3⟩ := hz
  have hz0 := z.im_pos
  have h4 : Real.exp (dist (vert z s) z) = (z.im + |s|) / z.im := by
    rw [UpperHalfPlane.dist_of_re_eq (vert_re z s), Real.dist_eq, vert_im, ← Real.log_div (by
        positivity) hz0.ne',
      abs_of_nonneg (Real.log_nonneg ((one_le_div hz0).2 (by linarith [abs_nonneg s]))),
      Real.exp_log (by positivity)]
  have h5 := h.growth z' z
  have h6 : Real.exp (dist z' z) ≤ Real.exp (3 / 2) * ((z.im + |s|) / z.im) := by
    rw [← h4, ← Real.exp_add]
    exact Real.exp_le_exp.2 ((dist_triangle _ (vert z s) _).trans (by linarith))
  have h7 : z.im + |s| ≤ z'.im * Real.exp (3 / 2) := by
    have := UpperHalfPlane.im_le_im_mul_exp_dist (vert z s) z'
    rw [dist_comm] at this
    exact this.trans (by gcongr)
  have h8 : Real.exp (3 / 2) * Real.exp (3 / 2) ≤ 20.09 := by
    rw [← Real.exp_add, show (3 / 2 + 3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_natCast_mul]
    have := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
      _ ≤ 20.09 := by norm_num
  have h9 : 31 * δ / z.im ≤ 31 / 2000 := by
    rw [div_le_div_iff₀ hz0 (by norm_num)]; linarith
  have h10 : ‖V (ee z')‖ ≤ 0.3114 * z'.im := by
    calc ‖V (ee z')‖ ≤ Real.exp (3 / 2) * ((z.im + |s|) / z.im) * (31 * δ) :=
          h5.trans (mul_le_mul h6 h3 (norm_nonneg _) (by positivity))
      _ = Real.exp (3 / 2) * (z.im + |s|) * (31 * δ / z.im) := by ring
      _ ≤ Real.exp (3 / 2) * (z'.im * Real.exp (3 / 2)) * (31 / 2000) := by gcongr
      _ = Real.exp (3 / 2) * Real.exp (3 / 2) * z'.im * (31 / 2000) := by ring
      _ ≤ 20.09 * z'.im * (31 / 2000) := by gcongr
      _ ≤ _ := by nlinarith [z'.im_pos]
  have hπ := Real.pi_gt_d2
  rw [div_div, div_le_iff₀ (by have := z'.im_pos; positivity)]
  nlinarith [z'.im_pos]

/-- A holomorphic self-map of `ℍ` that is close to the identity near `x` takes the value `x` near
`x`. -/
lemma exists_preimage {F : ℍ → ℍ} (hF : Hol (up F)) {x : ℍ} (hm : ∀ z, dist z x ≤ 1 → dist z (F z)
    ≤ 1 / 20) :
    ∃ q, dist q x ≤ 1 / 20 ∧ F q = x := by
  have hx := x.im_pos
  have hexp : Real.exp (1 / 20) - 1 ≤ 0.0527 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 20) (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) / (1 - 1 / 20) ≤ 1.0527 by norm_num]
  have hpos : ∀ z ∈ closedBall (x : ℂ) (x.im / 2), x.im / 2 ≤ z.im ∧ z.im ≤ 3 / 2 * x.im :=
      fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - x)).trans hz)
    simp only [sub_im, UpperHalfPlane.coe_im] at this
    constructor <;> linarith [this.1, this.2]
  have hnear : ∀ z : ℍ, (z : ℂ) ∈ closedBall (x : ℂ) (x.im / 2) → dist z x ≤ 1 := fun z hz => by
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt z x).trans ?_
    have h1 := (hpos _ hz).1
    rw [UpperHalfPlane.coe_im] at h1
    have h2 : x.im / 2 ≤ √(z.im * x.im) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [div_le_one (by positivity)]
    exact (mem_closedBall.1 hz).trans h2
  have hd : ∀ z : ℍ, (z : ℂ) ∈ closedBall (x : ℂ) (x.im / 2) → dist (F z : ℂ) z ≤ 0.08 * x.im :=
      fun z hz => by
    have h1 := UpperHalfPlane.dist_coe_le (F z) z
    have h2 : Real.exp (dist (F z) z) - 1 ≤ 0.0527 := by
      rw [dist_comm]; linarith [Real.exp_le_exp.2 (hm z (hnear z hz))]
    have h3 := (hpos _ hz).2
    rw [UpperHalfPlane.coe_im] at h3
    calc dist (F z : ℂ) z ≤ z.im * 0.0527 := h1.trans (by gcongr)
      _ ≤ _ := by linarith
  set G := up F ∘ UpperHalfPlane.ofComplex
  have hG : ∀ z : ℍ, G z = F z := fun z => by simp [G]
  have hc : (x : ℂ) ∈ closedBall (x : ℂ) (x.im / 2) := mem_closedBall_self (by positivity)
  have hlow : ∀ z ∈ sphere (x : ℂ) (x.im / 2), 0.34 * x.im ≤ ‖G z - G x‖ := fun z hz => by
    have hz' := sphere_subset_closedBall hz
    obtain ⟨z, rfl⟩ : ∃ z' : ℍ, (z' : ℂ) = z := ⟨⟨z, by linarith [(hpos z hz').1]⟩, rfl⟩
    rw [hG, hG]
    have h1 := hd z hz'
    have h2 := hd x hc
    rw [mem_sphere_iff_norm] at hz
    rw [dist_eq_norm] at h1 h2
    have h3 : ‖(z : ℂ) - x‖ ≤ ‖(F z : ℂ) - F x‖ + ‖(F z : ℂ) - z‖ + ‖(F x : ℂ) - x‖ := by
      calc ‖(z : ℂ) - x‖ = ‖((F z : ℂ) - F x) - ((F z : ℂ) - z) + ((F x : ℂ) - x)‖ :=
          by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    linarith
  have hdiff : DiffContOnCl ℂ G (ball (x : ℂ) (x.im / 2)) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    have hz' := closure_ball_subset_closedBall hz
    exact (hF ⟨z, by linarith [(hpos z hz').1]⟩).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝 (x : ℂ), G z ≠ G x := by
    intro hcon
    have h1 : up F = fun _ => (F x : ℂ) := Hol.eq_of_eventuallyEq hF
      (hol_of (g := fun _ => (F x : ℂ)) (fun _ => by fun_prop) fun _ => rfl) (z₀ := x)
      ((UpperHalfPlane.continuous_coe.continuousAt.eventually hcon).mono fun z hz => by
        simpa [G] using hz)
    obtain ⟨z, hz⟩ : ∃ z, z ∈ sphere (x : ℂ) (x.im / 2) :=
      ⟨x + (x.im / 2 : ℝ), by rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]⟩
    have h2 := hlow z hz
    obtain ⟨z, rfl⟩ : ∃ z' : ℍ, (z' : ℂ) = z :=
      ⟨⟨z, by linarith [(hpos z (sphere_subset_closedBall hz)).1]⟩, rfl⟩
    have h3 := congrFun h1 z
    rw [hG, hG] at h2
    simp only [up_apply] at h3
    rw [h3, sub_self, norm_zero] at h2
    nlinarith
  have hsub := hdiff.ball_subset_image_closedBall (by positivity) hlow hfreq
  obtain ⟨q, hq, hqx⟩ := hsub (show (x : ℂ) ∈ ball (G x) (0.34 * x.im / 2) by
    rw [hG, mem_ball, dist_comm]; linarith [hd x hc])
  obtain ⟨q, rfl⟩ : ∃ z' : ℍ, (z' : ℂ) = q := ⟨⟨q, by linarith [(hpos q hq).1]⟩, rfl⟩
  rw [hG] at hqx
  have hqx' := UpperHalfPlane.ext hqx
  exact ⟨q, by simpa [hqx'] using hm q (hnear q hq), hqx'⟩

end invl

/-- The comparison (paper, Lemma A.5(a) and the end of the proof of Lemma A.6(a)): if two inverse
lifts of the
same order, at cusps `(p, J)` and `(p', J')`, are both close to the identity near a common point,
then the
identification `g` of the two coverings takes high points to high points. -/
theorem compare {Y : Set ℂ} {w : ℂ} {p p' : ℍ → ℂ} (h : Cusp Y w p) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) {J J' : ℍ → ℍ} {V V' : ℂ → ℂ} (hJ : InvL P p J V) (hJ' : InvL P p'
        J' V')
    (hne : ∃ z, J' z ≠ z) {g k : ℍ → ℍ} (hg : Hol (up g)) (hk : Hol (up k)) (hg1 : ∀ z, p' (g z) =
        p z)
    (hk1 : ∀ z, p (k z) = p' z) (hkg : ∀ z, k (g z) = z) (hkd : ∀ z w, dist (k z) (k w) = dist z w)
    (hgd : ∀ z w, dist (g z) (g w) = dist z w) {x : ℍ}
    (hm : ∀ z, dist z x ≤ 1 → dist z (J z) ≤ 1 / 20) (hm' : ∀ z, dist z (g x) ≤ 1 → dist z (J' z)
        ≤ 1 / 20)
    (hsep : ∀ y, p y = p x → (∀ n : ℤ, y ≠ tr n x) → 2 / 5 ≤ dist x y) (H : ℝ) :
    ∃ H', 0 < H' ∧ ∀ z : ℍ, H' < z.im → H < (g z).im := by
  have hQ : Hol (P ∘ p) := h.hol.post fun z => hP _
  set K : ℍ → ℍ := k ∘ J' ∘ g
  have hK : Hol (up K) := hk.up_comp (hJ'.hol.up_comp hg)
  have hKd : ∀ z, dist z (K z) = dist (g z) (J' (g z)) := fun z => by
    calc dist z (K z) = dist (k (g z)) (k (J' (g z))) := by rw [hkg]; rfl
      _ = _ := hkd _ _
  have hKl : ∀ z, P (p (K z)) = p z := fun z => by
    simp only [K, Function.comp_apply, hk1, hJ'.lift, hg1]
  obtain ⟨q, hq, hqx⟩ := exists_preimage hJ.hol hm
  obtain ⟨q', hq', hqx'⟩ := exists_preimage hK (x := x) fun z hz => by
    rw [hKd]; exact hm' _ (by rwa [hgd])
  have hpq : p q' = p q := by rw [← hKl q', hqx', ← hJ.lift q, hqx]
  obtain ⟨γ, -, hγ, -, hγ1, -, hγ2, -, -, hγd, -⟩ := h.toCov.exists_iso h.toCov hpq
  have hγx : dist x (γ x) ≤ 1 / 5 := by
    have e1 := dist_triangle4 x q q' (γ x)
    have e2 : dist q' (γ x) = dist q x := by rw [← hγ2, hγd]
    have e3 := dist_triangle_right q q' x
    rw [dist_comm x q] at e1
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, γ x = tr n x := by
    by_contra hcon
    push Not at hcon
    linarith [hsep _ (hγ1 x) hcon]
  have hγt : γ = tr n := lift_unique h.hol (h.toCov.dh_ne x) hγ (hol_tr n) hγ1 (h.tr_eq n) hn
  have hq'n : q' = tr n q := by rw [← hγ2, hγt]
  have hJ3 : K = tr (-n) ∘ J := by
    refine lift_unique hQ (h.toCov.dh_ne (tr n q)) hK ((hol_tr _).up_comp hJ.hol)
        hKl (fun z => ?_) ?_
    · simp only [Function.comp_apply, h.tr_eq, hJ.lift]
    · rw [← hq'n, hqx', hq'n, Function.comp_apply, hJ.tr_comm, hqx]
      apply UpperHalfPlane.ext; simp
  obtain ⟨κ, hκ, h1⟩ := hJ'.lower hne (max H 1) (by positivity)
  obtain ⟨H', hH', h2⟩ := hJ.high (-n) (half_pos hκ)
  refine ⟨H', hH', fun z hz => ?_⟩
  by_contra hcon
  have h3 := h1 (g z) ((not_lt.1 hcon).trans (le_max_left _ _))
  have h4 := h2 z hz
  rw [← hKd, hJ3] at h3
  simp only [Function.comp_apply] at h3
  linarith

/-- Going down from the cusp (paper, proof of Lemma A.6(a)): above a point of `S_w` two points
over the same
point of `Y` that do not differ by a translation have distance at least `1/2`. -/
theorem sep_vert {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) {J : ℍ → ℍ} {V : ℂ → ℂ} (hJ : InvL P p J V) (hne : ∃ z, J z ≠ z)
        {δ : ℝ} (hδ : 0 < δ)
    {z : ℍ} (hz : z ∈ Sset V δ) {s : ℝ} (hs : 0 ≤ s) {y : ℍ} (hy : p y = p (vert z s))
    (hyn : ∀ n : ℤ, y ≠ tr n (vert z s)) : 1 / 2 ≤ dist (vert z s) y := by
  by_contra hcon
  push Not at hcon
  set Bad : Set ℝ := {s | 0 ≤ s ∧ ∃ y, p y = p (vert z s) ∧ (∀ n : ℤ, y ≠ tr n (vert z s))
      ∧ dist (vert z s) y < 1 / 2}
  have hB : Bad.Nonempty := ⟨s, hs, y, hy, hyn, hcon⟩
  obtain ⟨H, hH, hinj⟩ := h.high_inj
  have hbdd : BddAbove Bad := by
    refine ⟨3 * H, fun s ⟨hs, y, hy, hyn, hd⟩ => ?_⟩
    by_contra hc
    push Not at hc
    have e1 : 3 * H < (vert z s).im := by rw [vert_im, abs_of_nonneg hs]; linarith [z.im_pos]
    have e2 := UpperHalfPlane.im_le_im_mul_exp_dist (vert z s) y
    have e3 : Real.exp (dist (vert z s) y) ≤ 3 := by
      calc _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have e4 : H < y.im := by nlinarith [y.im_pos]
    obtain ⟨n, hn⟩ := hinj (vert z s) y (by linarith) e4 hy.symm
    exact hyn n hn
  set t := sSup Bad
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 ((continuous_vert z).continuousAt (x := t))
    (1 / 100 : ℝ) (by norm_num)
  obtain ⟨s₁, hs₁, hlt⟩ := exists_lt_of_lt_csSup hB (show t - η < t by linarith)
  have hle : s₁ ≤ t := le_csSup hbdd hs₁
  obtain ⟨hs₁0, y₁, hy₁, hyn₁, hd₁⟩ := hs₁
  set s₂ := t + η / 2
  have hs₂ : s₂ ∉ Bad := fun hc => by have := le_csSup hbdd hc; simp only [s₂] at this; linarith
  have e1 := hcont (x := s₁) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have e2 := hcont (x := s₂) (by rw [Real.dist_eq, abs_lt]; constructor <;> simp only [s₂]
      <;> linarith)
  have e3 : dist (vert z s₁) (vert z s₂) ≤ 1 / 50 := by
    linarith [dist_triangle_right (vert z s₁) (vert z s₂) (vert z t)]
  set x := vert z s₁
  have hsep : ∀ y, p y = p x → (∀ n : ℤ, y ≠ tr n x) → 2 / 5 ≤ dist x y := by
    intro y hy hyn
    by_contra hc
    push Not at hc
    obtain ⟨γ, -, hγ, -, hγ1, -, hγ2, -, -, hγd, -⟩ := h.toCov.exists_iso h.toCov hy
    refine hs₂ ⟨by simp only [s₂]; linarith, γ (vert z s₂), hγ1 _, fun n hn => ?_, ?_⟩
    · have := lift_unique h.hol (h.toCov.dh_ne _) hγ (hol_tr n) hγ1 (h.tr_eq n) hn
      exact hyn n (by rw [← hγ2, this])
    · have e4 := dist_triangle4 (vert z s₂) x y (γ (vert z s₂))
      have e5 : dist y (γ (vert z s₂)) = dist x (vert z s₂) := by rw [← hγ2, hγd]
      rw [dist_comm (vert z s₂) x] at e4
      linarith
  obtain ⟨g, k, hg, hk, hg1, hk1, hg2, hkg, -, hgd, hkd⟩ := h.toCov.exists_iso h.toCov hy₁
  obtain ⟨H', hH', hup⟩ := compare h hP hJ hJ hne hg hk hg1 hk1 hkg hkd hgd (x := x)
    (fun z' hz' => hJ.move hδ hz s₁ (by linarith))
    (fun z' hz' => hJ.move hδ hz s₁ (by
      rw [hg2] at hz'
      have := dist_triangle z' y₁ x
      rw [dist_comm y₁ x] at this
      linarith)) hsep H
  -- a high point
  set z₁ := vert z (max H H')
  have hz₁ : max H H' < z₁.im := by
    rw [vert_im, abs_of_nonneg (by positivity)]; linarith [z.im_pos]
  obtain ⟨n, hn⟩ := hinj z₁ (g z₁) ((le_max_left _ _).trans_lt hz₁) (hup z₁ ((le_max_right _
      _).trans_lt hz₁))
    (hg1 z₁).symm
  have := lift_unique h.hol (h.toCov.dh_ne _) hg (hol_tr n) hg1 (h.tr_eq n) hn
  exact hyn₁ n (by rw [← hg2, this])

/-- The sets `S_w` for the points of a cycle project injectively modulo translations and to
disjoint sets. -/
theorem same_end {Y : Set ℂ} {w w' : ℂ} {p p' : ℍ → ℂ} (h : Cusp Y w p) (h' : Cusp Y w' p')
    {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) {J J' : ℍ → ℍ} {V V' : ℂ → ℂ} (hJ : InvL P p J V) (hJ' : InvL P p'
        J' V')
    (hne : ∃ z, J z ≠ z) (hne' : ∃ z, J' z ≠ z) {δ : ℝ} (hδ : 0 < δ) {z z' : ℍ} (hz : z ∈ Sset V δ)
    (hz' : z' ∈ Sset V' δ) (hzz : p' z' = p z) : w = w' ∧ (p = p' → ∃ n : ℤ, z' = tr n z) := by
  obtain ⟨g, k, hg, hk, hg1, hk1, hg2, hkg, -, hgd, hkd⟩ := h.toCov.exists_iso h'.toCov hzz
  have hup := compare h hP hJ hJ' hne' hg hk hg1 hk1 hkg hkd hgd (x := z)
    (fun x hx => hJ.move hδ hz 0 (by rw [vert_zero]; linarith))
    (fun x hx => hJ'.move hδ hz' 0 (by rw [vert_zero, ← hg2]; linarith))
    (fun y hy hyn => by
      have := sep_vert h hP hJ hne hδ hz le_rfl (y := y) (by rwa [vert_zero]) (by rwa [vert_zero])
      rw [vert_zero] at this; linarith)
  constructor
  · by_contra hcon
    have hε : 0 < ‖w - w'‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hcon); positivity
    obtain ⟨H₁, hH₁, h1⟩ := h.tendsto hε
    obtain ⟨H₂, hH₂, h2⟩ := h'.tendsto hε
    obtain ⟨H', hH', h3⟩ := hup H₂
    set z₁ := vert z (max H₁ H')
    have hz₁ : max H₁ H' < z₁.im := by
      rw [vert_im, abs_of_nonneg (by positivity)]; linarith [z.im_pos]
    have e1 := h1 z₁ ((le_max_left _ _).trans_lt hz₁)
    have e2 := h2 (g z₁) (h3 z₁ ((le_max_right _ _).trans_lt hz₁))
    rw [hg1] at e2
    have := norm_sub_le (p z₁ - w') (p z₁ - w)
    rw [show p z₁ - w' - (p z₁ - w) = w - w' by ring] at this
    linarith
  · rintro rfl
    obtain ⟨H, hH, hinj⟩ := h.high_inj
    obtain ⟨H', hH', h3⟩ := hup H
    set z₁ := vert z (max H H')
    have hz₁ : max H H' < z₁.im := by
      rw [vert_im, abs_of_nonneg (by positivity)]; linarith [z.im_pos]
    obtain ⟨n, hn⟩ := hinj z₁ (g z₁) ((le_max_left _ _).trans_lt hz₁) (h3 z₁ ((le_max_right _
        _).trans_lt hz₁))
      (hg1 z₁).symm
    exact ⟨n, by rw [← hg2, lift_unique h.hol (h.toCov.dh_ne _) hg (hol_tr n) hg1 (h.tr_eq n) hn]⟩

end

section

/-! ## Areas -/

lemma ee_circle (x y : ℝ) : ee (x + y * I) = circleMap 0 (Real.exp (-(2 * π * y))) (2 * π * x) := by
  rw [circleMap_zero, Complex.ofReal_exp, ee, ← exp_add]
  congr 1; push_cast; linear_combination 2 * π * y * I_sq

/-- `S_w` contains a definite proportion of every horizontal segment of length `1` in its strip. -/
lemma slice {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V (ball 0 1)) (hre : ∀ t ∈ ball (0 : ℂ) 1,
    0 ≤ (V t).re)
    {δ : ℝ} (hδ : 0 < δ) (h0 : ‖V 0‖ ≤ 2 * δ) {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal (7 / 90) ≤ volume {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ ‖V (ee (x + y * I))‖ ≤ 31 * δ}
        := by
  set r := Real.exp (-(2 * π * y))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos Real.pi_pos hy; linarith)
  have hmem : ∀ x : ℝ, ee (x + y * I) ∈ ball (0 : ℂ) 1 := fun x =>
    ee_mem ⟨x + y * I, by simpa using hy⟩
  set G : ℂ → ℂ := fun t => (V t + δ)⁻¹
  have hge : ∀ t ∈ ball (0 : ℂ) 1, δ ≤ (V t + δ).re := fun t ht => by simpa using hre t ht
  have hne : ∀ t ∈ ball (0 : ℂ) 1, V t + δ ≠ 0 := fun t ht h => by
    have := hge t ht; rw [h, zero_re] at this; linarith
  have hG : DifferentiableOn ℂ G (ball 0 1) := (hV.add_const _).inv hne
  have hGc : ContinuousOn G (ball 0 1) := hG.continuousOn
  have hline : Continuous fun x : ℝ => ee (x + y * I) := differentiable_ee.continuous.comp (by
      fun_prop)
  have hcont : Continuous fun x : ℝ => G (ee (x + y * I)) :=
    hGc.comp_continuous hline hmem
  have hVcont : Continuous fun x : ℝ => ‖V (ee (x + y * I))‖ :=
    (hV.continuousOn.comp_continuous hline hmem).norm
  have hmean : ∫ x in (0 : ℝ)..1, G (ee (x + y * I)) = G 0 := by
    have h1 : DiffContOnCl ℂ G (ball 0 |r|) := by
      refine DifferentiableOn.diffContOnCl (hG.mono ?_)
      rw [abs_of_pos hr0]
      exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hr1)
    have h2 := h1.circleAverage
    rw [Real.circleAverage_def] at h2
    have h3 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun θ => G (circleMap 0 r θ)) (c := 2 * π) (by positivity)
    simp only [mul_zero, mul_one] at h3
    rw [← h2, ← h3]
    exact intervalIntegral.integral_congr fun x _ => by simp only [ee_circle]; rfl
  set A := {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ ‖V (ee (x + y * I))‖ ≤ 31 * δ}
  have hA : MeasurableSet A := measurableSet_Ioc.inter (isClosed_le hVcont
      continuous_const).measurableSet
  have hAf : volume A ≠ ⊤ := ((measure_mono (show A ⊆ Ioc (0 : ℝ) 1 from fun x hx => hx.1)).trans_lt
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
  have hG0 : 1 / (9 * δ) ≤ (G 0).re := by
    have e1 := hge 0 (mem_ball_self one_pos)
    have e2 : ‖V 0 + δ‖ ≤ 3 * δ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]; linarith
    have e3 : 0 < ‖V 0 + δ‖ := norm_pos_iff.2 (hne 0 (mem_ball_self one_pos))
    simp only [G, inv_re, normSq_eq_norm_sq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul e2 e2 e3.le (by positivity : 0 ≤ 3 * δ)]
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, (G (ee (x + y * I))).re ≤ 1 / (30 * δ) + A.indicator (fun _ => 1
      / δ) x := by
    intro x hx
    have e1 := hge _ (hmem x)
    have e2 : (G (ee (x + y * I))).re ≤ ‖V (ee (x + y * I)) + δ‖⁻¹ := by
      rw [← norm_inv]; exact Complex.re_le_norm _
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      have : ‖V (ee (x + y * I)) + δ‖⁻¹ ≤ 1 / δ := by
        rw [one_div]; exact inv_anti₀ hδ (e1.trans (Complex.re_le_norm _))
      have : 0 ≤ 1 / (30 * δ) := by positivity
      linarith
    · rw [indicator_of_notMem hxA]
      have e3 : 31 * δ < ‖V (ee (x + y * I))‖ := by
        by_contra hc; exact hxA ⟨hx, not_lt.1 hc⟩
      have e4 : 30 * δ ≤ ‖V (ee (x + y * I)) + δ‖ := by
        have := norm_sub_norm_le (V (ee (x + y * I))) (-(δ : ℂ))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ.le] at this
        linarith
      have : ‖V (ee (x + y * I)) + δ‖⁻¹ ≤ 1 / (30 * δ) := by
        rw [one_div]; exact inv_anti₀ (by positivity) e4
      linarith
  have hint : (G 0).re ≤ 1 / (30 * δ) + (volume A).toReal * (1 / δ) := by
    have h1 : (G 0).re = ∫ x in Ioc (0 : ℝ) 1, (G (ee (x + y * I))).re := by
      rw [← hmean, intervalIntegral.integral_of_le zero_le_one]
      exact (integral_re (𝕜 := ℂ) ((hcont.continuousOn.integrableOn_Icc (a := 0) (b :=
          1)).mono_set Ioc_subset_Icc_self)).symm
    have hi : IntegrableOn (A.indicator fun _ => 1 / δ) (Ioc (0 : ℝ) 1) :=
      (integrableOn_const (by simp)).indicator hA
    have h2 : ∫ x in Ioc (0 : ℝ) 1, (1 / (30 * δ) + A.indicator (fun _ => 1 / δ) x)
        = 1 / (30 * δ) + (volume A).toReal * (1 / δ) := by
      rw [integral_add (integrableOn_const (by simp)) hi, setIntegral_indicator hA,
        inter_eq_self_of_subset_right (show A ⊆ Ioc (0 : ℝ) 1 from fun x hx => hx.1)]
      simp [Measure.real]
    rw [h1, ← h2]
    exact setIntegral_mono_on
      (((Complex.continuous_re.comp hcont).continuousOn.integrableOn_Icc (a := 0) (b :=
          1)).mono_set Ioc_subset_Icc_self)
      ((integrableOn_const (by simp)).add hi) measurableSet_Ioc hpt
  rw [← ENNReal.ofReal_toReal hAf]
  apply ENNReal.ofReal_le_ofReal
  have e := hG0.trans hint
  have e1 : 1 / (9 * δ) = 1 / 9 * (1 / δ) := by field_simp
  have e2 : 1 / (30 * δ) = 1 / 30 * (1 / δ) := by field_simp
  rw [e1, e2, ← add_mul] at e
  have := le_of_mul_le_mul_right e (by positivity)
  linarith

/-- A fundamental part of `S_w` for the translations. -/
def Efun (V : ℂ → ℂ) (δ : ℝ) : Set ℍ := {z | z ∈ Sset V δ ∧ z.re ∈ Ioc (0 : ℝ) 1}

lemma InvL.measurable_E {P : ℂ → ℂ} {p : ℍ → ℂ} {J : ℍ → ℍ} {V : ℂ → ℂ} (h : InvL P p J V) (δ : ℝ) :
    MeasurableSet (Efun V δ) := by
  have h1 : Continuous fun z : ℍ => ‖V (ee z)‖ := h.hv.continuous.norm
  exact ((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
    ((isClosed_le UpperHalfPlane.continuous_im continuous_const).inter
    (isClosed_le h1 continuous_const))).measurableSet.inter
    (UpperHalfPlane.continuous_re.measurable measurableSet_Ioc)

/-- Area of `S_w` modulo translations. -/
lemma InvL.area {P : ℂ → ℂ} {p : ℍ → ℂ} {J : ℍ → ℍ} {V : ℂ → ℂ} (h : InvL P p J V) {δ : ℝ}
    (hδ : 0 < δ)
    (h0 : ‖V 0‖ ≤ 2 * δ) : ENNReal.ofReal (1 / (104000 * δ)) ≤ volume (Efun V δ) := by
  set M : Set ℂ := (↑) '' Efun V δ
  have hM : MeasurableSet M := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2
      (h.measurable_E δ)
  have hMi : ∀ z ∈ M, 0 < z.im ∧ z.im ≤ 4000 * δ := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z.im_pos, hz.1.2.1⟩
  -- Lebesgue area
  have hleb : ENNReal.ofReal (7 / 90) * ENNReal.ofReal (2000 * δ) ≤ volume M := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hmp.measure_preimage hM.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm (hmp.measurable hM)]
    calc ENNReal.ofReal (7 / 90) * ENNReal.ofReal (2000 * δ)
        = ∫⁻ _ in Icc (2000 * δ) (4000 * δ), ENNReal.ofReal (7 / 90) := by
          rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
      _ ≤ ∫⁻ y in Icc (2000 * δ) (4000 * δ),
          volume ((fun x : ℝ => (x, y)) ⁻¹' (Complex.measurableEquivRealProd.symm ⁻¹' M)) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
          refine (slice h.diff h.re hδ h0 hy0).trans (measure_mono fun x hx => ?_)
          have e : Complex.measurableEquivRealProd.symm (x, y) = x + y * I := by
            apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
          rw [mem_preimage, mem_preimage, e]
          exact ⟨⟨x + y * I, by simpa using hy0⟩, ⟨⟨by change _ ≤ (x + y * I : ℂ).im; simpa using
              hy.1,
            by change (x + y * I : ℂ).im ≤ _; simpa using hy.2, hx.2⟩, by
            change (x + y * I : ℂ).re ∈ _; simpa using hx.1⟩, rfl⟩
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [UpperHalfPlane.volume_eq_lintegral]
  calc ENNReal.ofReal (1 / (104000 * δ))
      ≤ ENNReal.ofReal ((1 / (4000 * δ)) ^ 2) * (ENNReal.ofReal (7 / 90) * ENNReal.ofReal (2000 *
          δ)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : (1 / (4000 * δ)) ^ 2 * (7 / 90 * (2000 * δ)) = 7 / 720000 * (1 / δ) :=
            by field_simp; norm_num
        rw [this, show 1 / (104000 * δ) = 1 / 104000 * (1 / δ) by field_simp]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ ENNReal.ofReal ((1 / (4000 * δ)) ^ 2) * volume M := by gcongr
    _ = ∫⁻ _ in M, ENNReal.ofReal ((1 / (4000 * δ)) ^ 2) := by rw [setLIntegral_const]
    _ ≤ _ := by
        refine setLIntegral_mono' hM fun z hz => ?_
        obtain ⟨h1, h2⟩ := hMi z hz
        rw [ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by
            positivity)]
        push_cast
        rw [Real.norm_of_nonneg h1.le]
        gcongr

/-- Change of variables for holomorphic maps of `ℍ` whose hyperbolic derivative is at least `κ`. -/
lemma volume_image_ge {F : ℍ → ℍ} (hF : Hol (up F)) {E : Set ℍ} (hE : MeasurableSet E)
    (hi : InjOn F E)
    {κ : ℝ} (hκ : 0 ≤ κ) (hd : ∀ z ∈ E, κ * (F z).im ≤ ‖dh (up F) z‖ * z.im) :
    ENNReal.ofReal (κ ^ 2) * volume E ≤ volume (F '' E) := by
  set G := up F ∘ UpperHalfPlane.ofComplex
  have hG : ∀ z : ℍ, G z = F z := fun z => by simp [G]
  set M : Set ℂ := (↑) '' E
  have hM : MeasurableSet M := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 hE
  have hGM : ((↑) '' (F '' E) : Set ℂ) = G '' M := by
    rw [image_image, image_image]; exact image_congr fun z _ => (hG z).symm
  have hinj : InjOn G M := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hG, hG] at h
    rw [hi hz hw (UpperHalfPlane.ext h)]
  rw [UpperHalfPlane.volume_eq_lintegral, UpperHalfPlane.volume_eq_lintegral, hGM,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hM
      (f' := fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv G s)).restrictScalars ℝ)
          ?_ hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_mono' hM ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [MLC.Cyl.abs_det_smulRight, hG]
    have h1 := hd z hz
    change κ * (F z).im ≤ ‖deriv G z‖ * z.im at h1
    have h2 := (F z).im_pos
    have h3 := z.im_pos
    rw [ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
        UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_im, Real.norm_of_nonneg h2.le, Real.norm_of_nonneg h3.le, ← mul_pow,
          ← mul_pow]
    have : κ * (1 / z.im) ≤ ‖deriv G z‖ * (1 / (F z).im) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ h3 h2]; exact h1
    gcongr
  · rintro _ ⟨z, hz, rfl⟩
    exact ((hF.hd z).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- **The embedded area.** `Z` is a finite set of punctures of `Y`; at each of them there is an
inverse lift
of the same map `P` with `|V(0)| ≤ 2δ`. Then `ℍ` contains a set on which the covering is
injective, whose area
is at least `|Z| / (104000 δ)`, and which lies over the sets `S_w`. -/
theorem embedded_area {Y : Set ℂ} {p₀ : ℍ → ℂ} (h₀ : Cov Y p₀) {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    {Z : Finset ℂ} {p : ℂ → ℍ → ℂ} {J : ℂ → ℍ → ℍ} {V : ℂ → ℂ → ℂ} (hp : ∀ w ∈ Z, Cusp Y w (p w))
    (hJ : ∀ w ∈ Z, InvL P (p w) (J w) (V w)) (hne : ∀ w ∈ Z, ∃ z, J w z ≠ z) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ w ∈ Z, ‖V w 0‖ ≤ 2 * δ) :
    ∃ E : Set ℍ, MeasurableSet E ∧ InjOn p₀ E ∧ ENNReal.ofReal (Z.card / (104000 * δ)) ≤ volume E ∧
      ∀ z ∈ E, ∃ w ∈ Z, ∃ z' ∈ Sset (V w) δ, p₀ z = p w z' := by
  have key : ∀ w ∈ Z, ∃ g k : ℍ → ℍ, Hol (up g) ∧ Hol (up k) ∧ (∀ z, p₀ (g z) = p w z) ∧
      (∀ z, k (g z) = z) ∧ (∀ z, g (k z) = z) := fun w hw => by
    obtain ⟨b, hb⟩ := h₀.surj _ ((hp w hw).maps UpperHalfPlane.I)
    obtain ⟨g, k, h1, h2, h3, -, -, h4, h5, -⟩ := (hp w hw).toCov.exists_iso h₀ hb
    exact ⟨g, k, h1, h2, h3, h4, h5⟩
  choose! g k hg hk hg1 hkg hgk using key
  have hinj : ∀ w ∈ Z, ∀ w' ∈ Z, ∀ z ∈ Efun (V w) δ, ∀ z' ∈ Efun (V w') δ,
      p w' z' = p w z → w = w' ∧ z = z' := by
    intro w hw w' hw' z hz z' hz' hzz
    obtain ⟨h1, h2⟩ := same_end (hp w hw) (hp w' hw') hP (hJ w hw) (hJ w' hw') (hne w hw)
        (hne w' hw') hδ
      hz.1 hz'.1 hzz
    subst h1
    refine ⟨rfl, ?_⟩
    obtain ⟨n, hn⟩ := h2 rfl
    have e1 := hz.2; have e2 := hz'.2
    have e3 : z'.re = n + z.re := by rw [hn]; exact UpperHalfPlane.vadd_re _ _
    rw [e3] at e2
    have e4 : (n : ℝ) < 1 := by linarith [e1.1, e2.2]
    have e5 : (-1 : ℝ) < n := by linarith [e1.2, e2.1]
    have e6 : n < 1 := by exact_mod_cast e4
    have e7 : -1 < n := by exact_mod_cast e5
    have e8 : n = 0 := by lia
    rw [hn, e8]; exact UpperHalfPlane.ext (by simp)
  have himg : ∀ w ∈ Z, g w '' Efun (V w) δ = k w ⁻¹' Efun (V w) δ := fun w hw => by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rwa [mem_preimage, hkg w hw]
    · intro hz; exact ⟨k w z, hz, hgk w hw z⟩
  have hmeas : ∀ w ∈ Z, MeasurableSet (g w '' Efun (V w) δ) := fun w hw => by
    rw [himg w hw]; exact (hk w hw).upc.measurable ((hJ w hw).measurable_E δ)
  refine ⟨⋃ w ∈ Z, g w '' Efun (V w) δ, Finset.measurableSet_biUnion _ hmeas, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_iUnion] at ha hb
    obtain ⟨w, hw, z, hz, rfl⟩ := ha
    obtain ⟨w', hw', z', hz', rfl⟩ := hb
    rw [hg1 w hw, hg1 w' hw'] at hab
    obtain ⟨rfl, rfl⟩ := hinj w hw w' hw' z hz z' hz' hab.symm
    rfl
  · rw [measure_biUnion_finset _ hmeas]
    · have h1 : ∀ w ∈ Z, ENNReal.ofReal (1 / (104000 * δ)) ≤ volume (g w '' Efun (V w) δ) :=
        fun w hw => by
        refine ((hJ w hw).area hδ (h0 w hw)).trans ?_
        have hd : ∀ z ∈ Efun (V w) δ, 1 * (g w z).im ≤ ‖dh (up (g w)) z‖ * z.im := fun z _ => by
          have e1 := sp_deriv (hk w hw) (g w z)
          have e2 := dh_comp (f := up (k w)) (hk w hw) (hg w hw) z
          have e3 : up (k w) ∘ g w = up id := by funext z; simp [hkg w hw]
          rw [e3, dh_id] at e2
          have e4 : 1 = ‖dh (up (k w)) (g w z)‖ * ‖dh (up (g w)) z‖ := by rw [← norm_mul, ← e2,
              norm_one]
          rw [hkg w hw] at e1
          calc 1 * (g w z).im = ‖dh (up (g w)) z‖ * (‖dh (up (k w)) (g w z)‖ * (g w z).im) := by
                rw [← mul_assoc, mul_comm ‖dh (up (g w)) z‖, ← e4]
            _ ≤ _ := by gcongr
        simpa using volume_image_ge (hg w hw) ((hJ w hw).measurable_E δ)
          (fun a _ b _ hab => by rw [← hkg w hw a, hab, hkg w hw]) zero_le_one hd
      calc ENNReal.ofReal (Z.card / (104000 * δ)) = ∑ _ ∈ Z, ENNReal.ofReal (1 / (104000 * δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
                positivity)]
            congr 1; ring
        _ ≤ _ := Finset.sum_le_sum h1
    · intro w hw w' hw' hww
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      refine hww (hinj w hw w' hw' z hz z' hz' ?_).1
      rw [← hg1 w hw, ← hg1 w' hw', he]
  · intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨w, hw, z', hz', rfl⟩ := hz
    exact ⟨w, hw, z', hz'.1, hg1 w hw z'⟩

end

section

/-! ## The two textbook inputs -/

/-- PROVED (`PlaneRest.cuspUniformization`; uniformization theorem, with the cusp chart at an
isolated puncture). A plane domain `Y` that omits
two points has a holomorphic universal covering by `ℍ`, which at an isolated point `w` of the
complement can be
normalized as `φ ∘ e`, with `φ` holomorphic on the disk, `φ(0) = w`, `φ'(0) ≠ 0`. -/
def CuspUniformization : Prop := ∀ (Y : Set ℂ) (w : ℂ), IsOpen Y → IsConnected Y → w ∉ Y →
  (∀ᶠ z in 𝓝[≠] w, z ∈ Y) → (∃ b, b ≠ w ∧ b ∉ Y) → ∃ p, Cusp Y w p

/-- PROVED (`Gauss.gaussBonnet`; Gauss-Bonnet). The plane with `N ≥ 2` punctures has hyperbolic
area `2π(N-1)`; so a measurable set
on which the universal covering is injective has at most this area. -/
def GaussBonnet : Prop := ∀ S : Finset ℂ, 2 ≤ S.card → ∀ p, Cov ((S : Set ℂ)ᶜ) p → ∀ E : Set ℍ,
  MeasurableSet E → InjOn p E → volume E ≤ ENNReal.ofReal (2 * π * (S.card - 1))

/-! ## Cycles of `f_c` -/

/-- `z` lies on a cycle of `f_c` of exact period `l` with multiplier `m`. -/
structure IsCycle (c : ℂ) (l : ℕ) (z m : ℂ) : Prop where
  pos : 0 < l
  per : Function.minimalPeriod (f c) z = l
  mult : deriv (f c)^[l] z = m

variable {c z m : ℂ} {l : ℕ}

/-- The points of the cycle. -/
noncomputable def cyc (c : ℂ) (l : ℕ) (z : ℂ) : Finset ℂ := (Finset.range l).image fun i => (f
    c)^[i] z

lemma IsCycle.fix (h : IsCycle c l z m) : (f c)^[l] z = z := by
  have := Function.iterate_minimalPeriod (f := f c) (x := z)
  rwa [h.per] at this

lemma IsCycle.card (h : IsCycle c l z m) : (cyc c l z).card = l := by
  rw [cyc, Finset.card_image_of_injOn, Finset.card_range]
  have := Function.iterate_injOn_Iio_minimalPeriod (f := f c) (x := z)
  rw [h.per] at this
  exact this.mono fun i hi => by simpa using hi

lemma IsCycle.mem (h : IsCycle c l z m) (i : ℕ) : (f c)^[i] z ∈ cyc c l z := by
  refine Finset.mem_image.2 ⟨i % l, Finset.mem_range.2 (Nat.mod_lt _ h.pos), ?_⟩
  have := Function.iterate_mod_minimalPeriod_eq (f := f c) (x := z) (n := i)
  rwa [h.per] at this

lemma IsCycle.exists_of_mem {w : ℂ} (h : w ∈ cyc c l z) : ∃ i, (f c)^[i] z = w := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact ⟨i, hi⟩

lemma IsCycle.maps (h : IsCycle c l z m) {w : ℂ} (hw : w ∈ cyc c l z) : f c w ∈ cyc c l z := by
  obtain ⟨i, rfl⟩ := IsCycle.exists_of_mem hw
  rw [← Function.iterate_succ_apply' (f c)]; exact h.mem _

lemma IsCycle.fix_of_mem (h : IsCycle c l z m) {w : ℂ} (hw : w ∈ cyc c l z) : (f c)^[l] w = w := by
  obtain ⟨i, rfl⟩ := IsCycle.exists_of_mem hw
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h.fix]

/-- The multiplier is the same at all points of the cycle. -/
lemma IsCycle.hasDerivAt (h : IsCycle c l z m) (hm : m ≠ 0) {w : ℂ} (hw : w ∈ cyc c l z) :
    HasDerivAt (f c)^[l] m w := by
  obtain ⟨i, rfl⟩ := IsCycle.exists_of_mem hw
  have hd : Differentiable ℂ (f c)^[l] := (differentiable_f c).iterate l
  -- no point of the cycle is critical
  have h0 : ∀ i, (f c)^[i] z ≠ 0 := by
    intro i hi
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 (h.mem i)
    rw [Finset.mem_range] at hj
    simp only [hi] at hj'
    have e1 : (f c)^[l] = (f c)^[l - j - 1] ∘ f c ∘ (f c)^[j] := by
      rw [← Function.iterate_succ', ← Function.iterate_add]; congr 1; lia
    have e2 : HasDerivAt (f c) 0 ((f c)^[j] z) := by
      have := hasDerivAt_f c ((f c)^[j] z); rw [hj', mul_zero] at this; rw [hj']; exact this
    have e3 := (((differentiable_f c).iterate (l - j - 1)) (f c ((f c)^[j] z))).hasDerivAt.comp z
      (e2.comp z (((differentiable_f c).iterate j) z).hasDerivAt)
    rw [← e1] at e3
    apply hm; rw [← h.mult, e3.deriv]; ring
  induction i with
  | zero => rw [← h.mult]; exact (hd z).hasDerivAt
  | succ i ih =>
    have hi := ih (h.mem i)
    set w := (f c)^[i] z
    have e1 : (f c)^[l] ∘ f c = f c ∘ (f c)^[l] := by
      rw [← Function.iterate_succ, ← Function.iterate_succ']
    have hw := h.fix_of_mem (h.mem i)
    have e2 : HasDerivAt ((f c)^[l] ∘ f c) (deriv (f c)^[l] (f c w) * (2 * w)) w :=
      (hd _).hasDerivAt.comp w (hasDerivAt_f c w)
    have e3 : HasDerivAt (f c ∘ (f c)^[l]) (2 * w * m) w := by
      have := hasDerivAt_f c ((f c)^[l] w)
      have := this.comp w hi
      rwa [hw] at this
    rw [e1] at e2
    have e4 := e2.unique e3
    have e5 : deriv (f c)^[l] (f c w) = m := mul_right_cancel₀ (mul_ne_zero two_ne_zero (h0 i))
        (by linear_combination e4)
    rw [Function.iterate_succ_apply', ← e5]
    exact (hd _).hasDerivAt

lemma IsCycle.hasDerivAt_mul (h : IsCycle c l z m) (hm : m ≠ 0) {w : ℂ} (hw : w ∈ cyc c l z)
    (k : ℕ) :
    (f c)^[k * l] w = w ∧ HasDerivAt (f c)^[k * l] (m ^ k) w := by
  have hw' := h.fix_of_mem hw
  have e : (f c)^[k * l] = ((f c)^[l])^[k] := by rw [mul_comm, Function.iterate_mul]
  rw [e]
  exact ⟨Function.iterate_fixed hw' k, (h.hasDerivAt hm hw).iterate _ hw' k⟩

lemma iterate_ne_id (c : ℂ) {n : ℕ} (hn : 0 < n) {Y : Set ℂ} (hY : IsOpen Y)
    (hne : Y.Nonempty) (h : ∀ y ∈ Y, (f c)^[n] y = y) : False :=
  by
  obtain ⟨y, hy⟩ := hne
  have hd : Differentiable ℂ (f c)^[n] := (differentiable_f c).iterate n
  have :=
    AnalyticOnNhd.eq_of_eventuallyEq (z₀ := y) (fun z _ => hd.analyticAt z) (g := id)
      (fun z _ => differentiable_id.analyticAt z)
      (by filter_upwards [hY.mem_nhds hy] with z hz using h z hz)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have h1 := congrFun this 1
  have h2 := congrFun this (-1)
  rw [Function.iterate_succ_apply] at h1 h2
  have e : f c 1 = f c (-1) := by simp [f]
  rw [e, h2] at h1
  norm_num at h1

/-! ## The estimate in a general domain -/

/-- Schwarz lemma for `ℍ → D(0,R)`. -/
lemma half_disk {q : ℍ → ℂ} (hq : Hol q) {R : ℝ} (hR : 0 < R) (hm : ∀ z, ‖q z‖ < R) {a z : ℍ}
    (ha : ‖q a‖ ≤ R / 4)
    (hz : dist z a ≤ 1 / 20) : ‖q z‖ < R / 2 := by
  have hu : ‖ycay a z‖ < 1 / 5 := by
    rw [norm_ycay, Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos _)]
    have h1 : Real.sinh (dist z a / 2) ≤ Real.sinh (1 / 40) := Real.sinh_le_sinh.2 (by linarith)
    have h2 := Real.one_le_cosh (dist z a / 2)
    have h3 : Real.sinh (1 / 40) < 1 / 5 := by
      rw [Real.sinh_eq]
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 40) (by norm_num) (by norm_num)
      have e : (1 : ℝ) / (1 - 1 / 40) ≤ 1.03 := by norm_num
      have := Real.add_one_le_exp (-(1 / 40) : ℝ)
      linarith
    nlinarith
  set H : ℂ → ℂ := fun u => q (UpperHalfPlane.ofComplex (cay a u))
  have hH : DifferentiableOn ℂ H (ball 0 1) := fun u hu => by
    have h1 : ‖u‖ < 1 := by simpa using hu
    have := (hq ⟨cay a u, cay_im a h1⟩).comp u (diff_cay a h1)
    exact this.differentiableWithinAt
  have h0 : H 0 = q a := by simp [H, cay_zero]
  have h1 : MapsTo H (ball 0 1) (closedBall (H 0) (5 / 4 * R)) := fun u _ => by
    rw [mem_closedBall_iff_norm, h0]
    calc _ ≤ ‖H u‖ + ‖q a‖ := norm_sub_le _ _
      _ ≤ R + R / 4 := add_le_add (hm _).le ha
      _ = _ := by ring
  have h2 := dist_le_div_mul_dist_of_mapsTo_ball (z := ycay a z) hH h1
    (by rw [mem_ball_zero_iff]; linarith)
  have h3 : H (ycay a z) = q z := by simp only [H, cay_ycay, UpperHalfPlane.ofComplex_apply]
  rw [h3, h0, dist_eq_norm, dist_zero_right] at h2
  have h4 : ‖q z‖ ≤ ‖q z - q a‖ + ‖q a‖ := by simpa using norm_add_le (q z - q a) (q a)
  have h5 : 5 / 4 * R / 1 * ‖ycay a z‖ < 5 / 4 * R / 1 * (1 / 5) := by gcongr
  linarith

/-- The multiplier of a cycle in the complement of `Y` is at least `1` in modulus. -/
lemma one_le_norm {Y : Set ℂ} {p : ℍ → ℂ} (hc : c ∉ Y) (hY : ∀ z, f c z ∈ Y → z ∈ Y)
    (h : IsCycle c l z m)
    (hm : m ≠ 0) (hp : Cusp Y z p) : 1 ≤ ‖m‖ := by
  have hz : z ∈ cyc c l z := h.mem 0
  obtain ⟨J, V, hJ, hV⟩ := hp.exists_invL hc hY (h.fix_of_mem hz) (h.hasDerivAt hm hz) hm
  have := hJ.re 0 (mem_ball_self one_pos)
  rw [hV, neg_re, log_re, norm_inv, Real.log_inv, neg_neg] at this
  by_contra hcon
  exact absurd (Real.log_neg (norm_pos_iff.2 hm) (not_le.1 hcon)) (not_lt.2 this)

/-- The area argument for a cycle in the complement of `Y`: the core of Lemma A.6(a),(b). -/
theorem core (hU : CuspUniformization) {Y : Set ℂ} (hYo : IsOpen Y) (hYc : IsConnected Y)
    (hc : c ∉ Y)
    (hY : ∀ z, f c z ∈ Y → z ∈ Y) (h : IsCycle c l z m) (hm : m ≠ 0) (hZ : ∀ w ∈ cyc c l z, w ∉ Y)
    (hZi : ∀ w ∈ cyc c l z, ∀ᶠ y in 𝓝[≠] w, y ∈ Y) (hb : ∀ w ∈ cyc c l z, ∃ b, b ≠ w ∧ b ∉ Y)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hmk : ‖1 - (m ^ k)⁻¹‖ ≤ δ)
    {p₀ : ℍ → ℂ} (h₀ : Cov Y p₀) :
    ∃ E : Set ℍ, MeasurableSet E ∧ InjOn p₀ E ∧ ENNReal.ofReal (l / (104000 * δ)) ≤ volume E ∧
      ∀ R : ℝ, 0 < R → (∀ y ∈ Y, ‖y‖ < R) → (∀ y, f c y ∈ Y → ‖y‖ ≤ R / 4) → ∀ x ∈ E,
          ‖p₀ x‖ < R / 2 := by
  have hmk0 : m ^ k ≠ 0 := pow_ne_zero _ hm
  have key : ∀ w ∈ cyc c l z, ∃ (p : ℍ → ℂ) (J : ℍ → ℍ) (V : ℂ → ℂ), Cusp Y w p ∧ InvL (f c)^[k *
      l] p J V ∧
      V 0 = -log (m ^ k)⁻¹ := fun w hw => by
    obtain ⟨p, hp⟩ := hU Y w hYo hYc (hZ w hw) (hZi w hw) (hb w hw)
    obtain ⟨e1, e2⟩ := h.hasDerivAt_mul hm hw k
    obtain ⟨J, V, hJ, hV⟩ := hp.exists_invL hc hY e1 e2 hmk0
    exact ⟨p, J, V, hp, hJ, hV⟩
  choose! p J V hp hJ hV using key
  have hn : 0 < k * l := Nat.mul_pos hk h.pos
  have hne : ∀ w ∈ cyc c l z, ∃ z, J w z ≠ z := fun w hw => by
    by_contra hcon
    push Not at hcon
    refine iterate_ne_id c hn hYo hYc.nonempty fun y hy => ?_
    obtain ⟨x, rfl⟩ := (hp w hw).surj y hy
    have := (hJ w hw).lift x
    rwa [hcon] at this
  have hV0 : ∀ w ∈ cyc c l z, ‖V w 0‖ ≤ 2 * δ := fun w hw => by
    rw [hV w hw, norm_neg]
    have e1 : ‖(m ^ k)⁻¹ - 1‖ ≤ δ := by rwa [norm_sub_rev]
    have := Complex.norm_log_one_add_half_le_self (z := (m ^ k)⁻¹ - 1) (e1.trans hδ2)
    rw [add_sub_cancel] at this
    linarith
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := embedded_area h₀ ((differentiable_f c).iterate (k * l))
      hp hJ hne hδ hV0
  rw [h.card] at hE3
  refine ⟨E, hE1, hE2, hE3, fun R hR hYR hYR' x hx => ?_⟩
  obtain ⟨w, hw, z', hz', e⟩ := hE4 x hx
  rw [e]
  refine half_disk (hp w hw).hol hR (fun z => hYR _ ((hp w hw).maps z)) (a := J w z') ?_
    ((hJ w hw).move hδ hz' 0 (by rw [vert_zero, dist_self]; norm_num))
  have e2 := (hJ w hw).lift z'
  obtain ⟨n, hn'⟩ : ∃ n, k * l = n + 1 := ⟨k * l - 1, by lia⟩
  rw [hn'] at e2
  have hmem : ∀ i w, (f c)^[i] w ∈ Y → w ∈ Y := by
    intro i; induction i with
    | zero => exact fun w hw => hw
    | succ i hi => exact fun w hw => hY _ (hi _ (by rwa [Function.iterate_succ_apply] at hw))
  rw [Function.iterate_succ_apply] at e2
  exact hYR' _ (hmem n _ (by rw [e2]; exact (hp w hw).maps z'))

/-! ## Finite sets of punctures -/

lemma isConnected_compl_finset (S : Finset ℂ) : IsConnected ((S : Set ℂ)ᶜ) :=
  S.countable_toSet.isConnected_compl_of_one_lt_rank (by rw [rank_real_complex]; norm_num)

lemma isConnected_ball_diff (S : Finset ℂ) {R : ℝ} (hR : 0 < R) : IsConnected (ball (0 : ℂ) R \ S)
    := by
  set U := OpenPartialHomeomorph.univBall (0 : ℂ) R
  have hs : U.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : U.target = ball 0 R := OpenPartialHomeomorph.univBall_target _ hR
  have hi : InjOn U univ := hs ▸ U.injOn
  have hf : (U ⁻¹' (S : Set ℂ)).Finite := S.finite_toSet.preimage (hi.mono (subset_univ _))
  have h1 : IsConnected (U ⁻¹' (S : Set ℂ))ᶜ :=
    hf.countable.isConnected_compl_of_one_lt_rank (by rw [rank_real_complex]; norm_num)
  have h2 := h1.image U (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn
  convert h2 using 1
  ext x; constructor
  · rintro ⟨h3, h4⟩
    rw [← ht] at h3
    exact ⟨U.symm x, by simpa [U.right_inv h3] using h4, U.right_inv h3⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ht ▸ U.map_source (hs ▸ mem_univ y), hy⟩

lemma eventually_compl_finset (S : Finset ℂ) (w : ℂ) : ∀ᶠ y in 𝓝[≠] w, y ∈ ((S : Set ℂ)ᶜ) := by
  have h1 : IsClosed ((S : Set ℂ) \ {w}) := (S.finite_toSet.subset sdiff_subset).isClosed
  have h2 : ((S : Set ℂ) \ {w})ᶜ ∈ 𝓝 w := h1.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y hy hyw hyS
  exact hy ⟨hyS, hyw⟩

/-- Estimate for a finite forward invariant set that contains the critical value and the cycle. -/
theorem est_finite (hU : CuspUniformization) (hGB : GaussBonnet) {S : Finset ℂ} (hcS : c ∈ S)
    (hS : ∀ z ∈ S, f c z ∈ S) (h : IsCycle c l z m) (hm : m ≠ 0) (hZ : cyc c l z ⊆ S)
        (hS2 : 2 ≤ S.card)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hmk : ‖1 - (m ^ k)⁻¹‖ ≤ δ) :
    l / (104000 * δ) ≤ 2 * π * (S.card - 1) := by
  have hYo : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hb : ∀ w, ∃ b, b ≠ w ∧ b ∉ ((S : Set ℂ)ᶜ) := fun w => by
    obtain ⟨b, hb, hbw⟩ := Finset.exists_mem_ne (by lia : 1 < S.card) w
    exact ⟨b, hbw, by simpa using hb⟩
  have hz : z ∈ cyc c l z := h.mem 0
  obtain ⟨p₀, h₀⟩ := hU _ z hYo (isConnected_compl_finset S) (by simpa using hZ hz)
    (eventually_compl_finset S z) (hb z)
  obtain ⟨E, h1, h2, h3, -⟩ := core hU hYo (isConnected_compl_finset S) (by simpa using hcS)
    (fun z hz hzS => hz (hS z hzS)) h hm (fun w hw => by simpa using hZ hw)
    (fun w _ => eventually_compl_finset S w) (fun w _ => hb w) hk hδ hδ2 hmk h₀.toCov
  have h4 := h3.trans (hGB S hS2 p₀ h₀.toCov E h1 h2)
  have h5 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
  exact (ENNReal.ofReal_le_ofReal_iff (by have := Real.pi_pos; nlinarith [mul_pos this (by
      linarith : (0 : ℝ) < S.card - 1)])).1 h4

end

section

/-! ## Comparison of `D(0,R)` minus finitely many points with the punctured plane (Lemma A.6(b)) -/

/-- Schottky's theorem in the form needed, deduced from the covering of the plane minus two
points. -/
lemma schottky (hU : CuspUniformization) (A : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ g : ℍ → ℂ, Hol g →
    (∀ z, g z ≠ 0 ∧ g z ≠ 1) → ∀ x y, 2 ≤ ‖g x‖ → ‖g x‖ ≤ A → dist x y < ρ → ‖g y‖ < ‖g x‖ + 1 := by
  classical
  set S : Finset ℂ := {0, 1}
  have hmemS : ∀ z : ℂ, z ∈ ((S : Set ℂ)ᶜ) ↔ z ≠ 0 ∧ z ≠ 1 := fun z => by simp [S]
  obtain ⟨p, hp⟩ := hU ((S : Set ℂ)ᶜ) 0 S.finite_toSet.isClosed.isOpen_compl
      (isConnected_compl_finset S)
    (by simp [S]) (eventually_compl_finset S 0) ⟨1, one_ne_zero, by simp [S]⟩
  -- a compact set over the annulus
  set K : Set ℂ := {z | 2 ≤ ‖z‖ ∧ ‖z‖ ≤ A}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) A).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
          continuous_const))
      fun z hz => by simpa using hz.2
  have hKS : ∀ z ∈ K, z ∈ ((S : Set ℂ)ᶜ) := fun z hz => by
    rw [hmemS]
    constructor <;> rintro rfl
    · have := hz.1; rw [norm_zero] at this; linarith
    · have := hz.1; rw [norm_one] at this; linarith
  have hopen : ∀ x : ℍ, p '' (ball x 1) ∈ 𝓝 (p x) := fun x => by
    have := (hp.cov.isLocalHomeomorphOn.map_nhds_eq (hp.maps x))
    rw [← this]; exact image_mem_map (ball_mem_nhds x one_pos)
  choose! s hs using hp.surj
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun z => p '' (ball (s z) 1)) fun z hz => by
    have := hopen (s z); rwa [hs z (hKS z hz)] at this
  set C : Set ℍ := ⋃ z ∈ t, closedBall (s z) 1
  have hC : IsCompact C := t.isCompact_biUnion fun z _ => isCompact_closedBall _ _
  have hunif := hC.uniformContinuousAt_of_continuousAt p (fun x _ => hp.hol.continuous.continuousAt)
    (Metric.dist_mem_uniformity one_pos)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_uniformity_dist.1 hunif
  refine ⟨ρ, hρ, fun g hg hgo x y h1 h2 hxy => ?_⟩
  obtain ⟨z, hz, b, hb, hbx⟩ : ∃ z ∈ t, ∃ b ∈ ball (s z) 1, p b = g x := by
    have := ht (show g x ∈ K from ⟨h1, h2⟩)
    simp only [mem_iUnion] at this
    obtain ⟨z, hz, b, hb, hbx⟩ := this
    exact ⟨z, hz, b, hb, hbx⟩
  obtain ⟨F, hF, hF1, hF2⟩ := hp.toCov.lift hg (fun z => (hmemS _).2 (hgo z)) hbx
  have hbC : b ∈ C := mem_biUnion hz (ball_subset_closedBall hb)
  have h3 : dist b (F y) < ρ := by
    rw [← hF2]; exact (schwarz_pick hF x y).trans_lt hxy
  have h4 : dist (p b) (p (F y)) < 1 := hρ' h3 hbC
  rw [hbx, hF1, dist_eq_norm] at h4
  have := norm_sub_norm_le (g y) (g x)
  rw [norm_sub_rev] at this
  linarith

/-- The constant `c₁₁` of the paper: in the plane without `a`, `b`, the circles of radii `R/2` and
`R` have
distance at least `ρ`. -/
lemma dist_circles (hU : CuspUniformization) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (R : ℝ) (a b : ℂ),
    5000 ≤ R → R ≤ 10 ^ 8 →
    2 * R - 3 ≤ ‖a‖ ^ 2 → ‖a‖ ≤ R / 40 → ‖b‖ ^ 2 ≤ ‖a‖ + 3 → ∀ q : ℍ → ℂ, Hol q → (∀ z,
        q z ≠ a ∧ q z ≠ b) →
    ∀ x y, ‖q x‖ < R / 2 → dist x y < ρ → ‖q y‖ < R := by
  obtain ⟨ρ, hρ, h⟩ := schottky hU (10 ^ 8)
  refine ⟨ρ / 2, by positivity, fun R a b hR1 hR2 ha1 ha2 hb q hq hqo x y hx hxy => ?_⟩
  by_contra hcon
  push Not at hcon
  have ha99 : 99 ≤ ‖a‖ := by by_contra hc; push Not at hc; nlinarith [norm_nonneg a]
  have hb1 : ‖b‖ ≤ ‖a‖ / 5 := by
    by_contra hc; push Not at hc; nlinarith [norm_nonneg b]
  have hab1 : ‖a - b‖ ≤ 6 / 5 * ‖a‖ := (norm_sub_le _ _).trans (by linarith)
  have hab2 : 4 / 5 * ‖a‖ ≤ ‖a - b‖ := by linarith [norm_sub_norm_le a b]
  have hab0 : 0 < ‖a - b‖ := by linarith
  have hab : a - b ≠ 0 := norm_pos_iff.1 hab0
  -- a point near `y` on the circle of radius `R/2`
  obtain ⟨x', hx', hx'2⟩ : ∃ x' ∈ ball x (ρ / 2), ‖q x'‖ = R / 2 := by
    have hconn : IsPreconnected (ball x (ρ / 2)) := by
      rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
          UpperHalfPlane.image_coe_ball]
      exact (convex_ball _ _).isPreconnected
    have := hconn.intermediate_value (mem_ball_self (by positivity)) (show y ∈ ball x (ρ / 2)
        by rwa [mem_ball, dist_comm])
      hq.continuous.norm.continuousOn
    obtain ⟨x', h1, h2⟩ := this ⟨hx.le, by linarith⟩
    exact ⟨x', h1, h2⟩
  have hx'y : dist x' y < ρ := by
    rw [mem_ball] at hx'; linarith [dist_triangle x' x y]
  set g : ℍ → ℂ := fun z => (q z - b) / (a - b)
  have hg : Hol g := hq.post (g := fun v => (v - b) / (a - b)) fun z => by fun_prop
  have hn : ∀ z, ‖g z‖ = ‖q z - b‖ / ‖a - b‖ := fun z => norm_div _ _
  have hgo : ∀ z, g z ≠ 0 ∧ g z ≠ 1 := fun z => by
    refine ⟨div_ne_zero (sub_ne_zero.2 (hqo z).2) hab, fun hc => (hqo z).1 ?_⟩
    rw [div_eq_one_iff_eq hab] at hc; linear_combination hc
  have e1 : ‖q x' - b‖ ≤ R / 2 + ‖b‖ := by rw [← hx'2]; exact norm_sub_le _ _
  have e2 : R / 2 - ‖b‖ ≤ ‖q x' - b‖ := by rw [← hx'2]; exact norm_sub_norm_le _ _
  have e3 : R - ‖b‖ ≤ ‖q y - b‖ := by linarith [norm_sub_norm_le (q y) b]
  have h5 := h g hg hgo x' y (by rw [hn, le_div_iff₀ hab0]; nlinarith)
    (by rw [hn, div_le_iff₀ hab0]; nlinarith) hx'y
  rw [hn, hn, div_add_one hab0.ne', div_lt_div_iff_of_pos_right hab0] at h5
  linarith
/-- `ϱ_Y ≤ C ϱ_{Y'}` in the form: the lift `ι` of the inclusion has hyperbolic derivative at least
`r`. -/
lemma lift_deriv_ge {Y Y' : Set ℂ} {p₀ q : ℍ → ℂ} (h₀ : Cov Y p₀) (hq : Cov Y' q) {ι : ℍ → ℍ}
    (hι : Hol (up ι))
    (hι1 : ∀ z, q (ι z) = p₀ z) {ρ : ℝ} (hρ : 0 < ρ) {z : ℍ} (hz : ∀ y, dist (ι z)
        y < ρ → q y ∈ Y) :
    Real.tanh (ρ / 2) * (ι z).im ≤ ‖dh (up ι) z‖ * z.im := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.tanh (ρ / 2) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by have := tanh_lt (half_pos hρ); rwa [Real.tanh_zero, ← hr] at this
  have hr1 : r < 1 := hr ▸ Real.tanh_lt_one _
  obtain ⟨b, hb⟩ : ∃ b, b = ι z := ⟨_, rfl⟩
  rw [← hb] at hz ⊢
  obtain ⟨i₀, hi₀⟩ : ∃ i : ℍ, i = UpperHalfPlane.I := ⟨_, rfl⟩
  have hu : ∀ y : ℍ, ‖(r : ℂ) * ycay i₀ y‖ < r := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_ycay_lt i₀ y]
  have hu1 : ∀ y : ℍ, ‖(r : ℂ) * ycay i₀ y‖ < 1 := fun y => (hu y).trans hr1
  set θ : ℍ → ℍ := fun y => ⟨cay b (r * ycay i₀ y), cay_im b (hu1 y)⟩
  have hθ0 : θ i₀ = b := UpperHalfPlane.ext (by change cay b _ = _; rw [ycay_self, mul_zero,
      cay_zero])
  have hθd : ∀ y : ℍ, HasDerivAt (fun w : ℂ => cay b (r * ((w - i₀) / (w - conj (i₀ : ℂ)))))
      (deriv (cay b) (r * ycay i₀ y) * (r * (2 * I * i₀.im / (y - conj (i₀ : ℂ)) ^ 2))) y :=
          fun y => by
    have e1 := (hd_ycay i₀ y).const_mul (r : ℂ)
    have e2 : HasDerivAt (cay b) (deriv (cay b) (r * ycay i₀ y))
        ((fun w : ℂ => (r : ℂ) * ((w - i₀) / (w - conj (i₀ : ℂ)))) y) := (diff_cay b (hu1
            y)).hasDerivAt
    exact e2.comp (y : ℂ) e1
  have hθ : Hol (up θ) := hol_of (fun y => (hθd y).differentiableAt) fun y => rfl
  have hθ' : dh (up θ) i₀ = r * b.im := by
    have := (hd_of (f := up θ) (hθd i₀) fun y => rfl).deriv
    rw [dh, this, ycay_self, mul_zero, (hd_cay b).deriv]
    have e : ((i₀ : ℍ) : ℂ) = I := by rw [hi₀]; rfl
    have e' : (i₀.im : ℂ) = 1 := by simp [hi₀]
    rw [e, e', conj_I, show (I - -I) ^ 2 = -4 by linear_combination 4 * I_sq]
    linear_combination -(r * b.im : ℂ) * I_sq
  have hθρ : ∀ y, dist b (θ y) < ρ := fun y => by
    have e1 : ycay b (θ y) = r * ycay i₀ y := by
      have e2 : ((θ y : ℍ) : ℂ) = cay b (r * ycay i₀ y) := rfl
      have e3 := one_sub_ne (hu1 y)
      have e4 : (b : ℂ) - conj (b : ℂ) ≠ 0 := conj_sub_ne b b
      rw [ycay, e2, cay, div_eq_iff]
      · field_simp; ring
      · rw [← sub_ne_zero] at e4 ⊢
        have : (b - conj (b : ℂ) * (r * ycay i₀ y)) / (1 - r * ycay i₀ y) - conj (b : ℂ) - 0
            = (b - conj (b : ℂ)) / (1 - r * ycay i₀ y) := by field_simp; ring
        rw [this]; exact div_ne_zero (by simpa using e4) e3
    have e2 := hu y
    rw [← e1, norm_ycay, hr] at e2
    by_contra hc
    push Not at hc
    rw [dist_comm] at hc
    rcases hc.eq_or_lt with h | h
    · rw [← h] at e2; exact lt_irrefl _ e2
    · exact lt_asymm e2 (tanh_lt (by linarith))
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := h₀.lift (hq.hol.comp hθ) (fun y => hz _ (hθρ y)) (a := i₀) (b := z)
    (by rw [Function.comp_apply, hθ0, hb, hι1])
  have hcomp : ι ∘ σ = θ := lift_unique hq.hol (z₀ := i₀) (p := q ∘ θ)
    (by
      rw [dh_comp hq.hol hθ, hθ']
      refine mul_ne_zero (hq.dh_ne _) (mul_ne_zero (by exact_mod_cast hr0.ne') ?_)
      exact_mod_cast b.im_pos.ne')
    (hι.up_comp hσ) hθ (fun y => by rw [Function.comp_apply, hι1, hσ1]) (fun y => rfl)
    (by rw [Function.comp_apply, hσ2, hθ0, hb])
  have e1 := dh_comp (f := up ι) hι hσ i₀
  have e2 : up ι ∘ σ = up θ := by rw [← hcomp]; rfl
  rw [e2, hθ', hσ2] at e1
  have e3 := sp_deriv hσ i₀
  rw [hσ2, hi₀, UpperHalfPlane.I_im, mul_one, ← hi₀] at e3
  have e4 : r * b.im = ‖dh (up ι) z‖ * ‖dh (up σ) i₀‖ := by
    rw [← norm_mul, ← e1, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
        hr0.le,
      Real.norm_of_nonneg b.im_pos.le]
  rw [e4]; gcongr

/-- Orbits of points outside `DBar(0,3)` grow; so cycles lie in `DBar(0,3)`. -/
lemma norm_le_three {c : ℂ} (hc : ‖c‖ ≤ 3) {l : ℕ} {z m : ℂ} (h : IsCycle c l z m) {w : ℂ}
    (hw : w ∈ cyc c l z) :
    ‖w‖ ≤ 3 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n, 3 < ‖(f c)^[n] w‖ ∧ (1 ≤ n → ‖w‖ < ‖(f c)^[n] w‖) := by
    intro n; induction n with
    | zero => exact ⟨hcon, fun h => absurd h (by norm_num)⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set v := (f c)^[n] w
      have e1 : ‖v‖ ^ 2 - ‖c‖ ≤ ‖f c v‖ := by
        have := norm_sub_norm_le (v ^ 2) (-c); rwa [norm_neg, sub_neg_eq_add, norm_pow] at this
      have e2 : ‖w‖ ≤ ‖v‖ := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · simp [v, h0]
        · exact (ih.2 h0).le
      constructor
      · nlinarith [ih.1]
      · intro _; nlinarith [ih.1]
  have := (h1 l).2 h.pos
  rw [h.fix_of_mem hw] at this
  exact lt_irrefl _ this

/-- Estimate in the escaping case. -/
theorem est_escape (hU : CuspUniformization) (hGB : GaussBonnet) : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (c : ℂ) (N : ℕ), ‖c‖ ≤ 3 → 10 ^ 4 ≤ ‖(f c)^[N] 0‖ → (∀ i < N, ‖(f c)^[i] 0‖ < 10 ^ 4) →
    ∀ (l : ℕ) (z m : ℂ), IsCycle c l z m → m ≠ 0 → 1 ≤ ‖m‖ ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ‖1 - (m ^ k)⁻¹‖ ≤ δ →
      κ ^ 2 * (l / (104000 * δ)) ≤ 2 * π * (N + l) := by
  classical
  obtain ⟨ρ, hρ, hcirc⟩ := dist_circles hU
  have hr0 : 0 < Real.tanh (ρ / 2) := by have := tanh_lt (half_pos hρ); rwa [Real.tanh_zero] at this
  refine ⟨Real.tanh (ρ / 2), hr0, Real.tanh_lt_one _, fun c N hc hN hN' l z m h hm => ?_⟩
  have hf1 : ∀ v, ‖f c v‖ ≤ ‖v‖ ^ 2 + 3 := fun v => by
    unfold f; exact (norm_add_le _ _).trans (by rw [norm_pow]; linarith)
  have hf2 : ∀ v, ‖v‖ ^ 2 - 3 ≤ ‖f c v‖ := fun v => by
    have := norm_sub_norm_le (v ^ 2) (-c); rw [norm_neg, sub_neg_eq_add, norm_pow] at this
    unfold f; linarith
  -- `N ≥ 3`
  have h1 : ‖(f c)^[1] 0‖ ≤ 3 := by simpa [f] using hc
  have h2 : ‖(f c)^[2] 0‖ ≤ 12 := by
    rw [Function.iterate_succ_apply']; refine (hf1 _).trans ?_
    nlinarith [norm_nonneg ((f c)^[1] 0)]
  have hN3 : 3 ≤ N := by
    by_contra hcon
    have : N = 0 ∨ N = 1 ∨ N = 2 := by lia
    rcases this with rfl | rfl | rfl
    · simp at hN; norm_num at hN
    · linarith
    · linarith
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by lia⟩
  set a := (f c)^[n + 1] 0
  set b := (f c)^[n] 0
  have hab : f c b = a := (Function.iterate_succ_apply' _ _ _).symm
  have haN : f c a = (f c)^[n + 2] 0 := (Function.iterate_succ_apply' _ _ _).symm
  set R := ‖(f c)^[n + 2] 0‖ / 2
  have hRN : ‖(f c)^[n + 2] 0‖ = 2 * R := by simp only [R]; ring
  have hR1 : 5000 ≤ R := by simp only [R]; linarith
  have ha4 : ‖a‖ < 10 ^ 4 := hN' _ (by lia)
  have hfa1 := hf1 a; have hfa2 := hf2 a; have hfb := hf2 b
  rw [haN, hRN] at hfa1 hfa2
  rw [hab] at hfb
  have hR2 : R ≤ 10 ^ 8 := by nlinarith [norm_nonneg a]
  have hsmall : ∀ v : ℂ, ‖v‖ ^ 2 - 3 ≤ R → ‖v‖ ≤ R / 4 := fun v hv => by
    by_contra hcon; push Not at hcon; nlinarith [norm_nonneg v]
  have haR : ‖a‖ ≤ R / 40 := by
    by_contra hcon; push Not at hcon; nlinarith [norm_nonneg a]
  -- the domains
  set S : Finset ℂ := (Finset.Icc 1 (n + 1)).image (fun i => (f c)^[i] 0) ∪ cyc c l z
  have hmemS : ∀ i, 1 ≤ i → i ≤ n + 1 → (f c)^[i] 0 ∈ S := fun i h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨h1, h2⟩))
  have hZS : ∀ w ∈ cyc c l z, w ∈ S := fun w hw => Finset.mem_union_right _ hw
  have hScard : S.card ≤ n + 1 + l := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [h.card]
    have := Finset.card_image_le (s := Finset.Icc 1 (n + 1)) (f := fun i => (f c)^[i] 0)
    rw [Nat.card_Icc] at this
    lia
  have haS : a ∈ S := hmemS _ (by lia) le_rfl
  have hbS : b ∈ S := hmemS _ (by lia) (by lia)
  have hane : b ≠ a := by
    rintro he
    have : ‖b‖ ^ 2 - 3 ≤ ‖b‖ := by rw [he] at hfb ⊢; exact hfb
    rw [he] at this
    nlinarith [norm_nonneg a]
  have hS2 : 2 ≤ S.card := by
    have : ({b, a} : Finset ℂ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({b, a} : Finset ℂ).card := (Finset.card_pair hane).symm
      _ ≤ _ := Finset.card_le_card this
  set Y : Set ℂ := ball 0 R \ S
  have hYo : IsOpen Y := isOpen_ball.sdiff S.finite_toSet.isClosed
  have hYc : IsConnected Y := isConnected_ball_diff S (by linarith)
  have hcY : c ∉ Y := fun hcY => hcY.2 (by have := hmemS 1 le_rfl (by lia); simpa [f] using this)
  have hYsm : ∀ v, f c v ∈ Y → ‖v‖ ≤ R / 4 := fun v hv => hsmall v (by
    have := hv.1; rw [mem_ball_zero_iff] at this; linarith [hf2 v])
  have hYb : ∀ v, f c v ∈ Y → v ∈ Y := fun v hv => by
    refine ⟨by rw [mem_ball_zero_iff]; linarith [hYsm v hv], fun hvS => ?_⟩
    rcases Finset.mem_union.1 hvS with h3 | h3
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h3
      rw [Finset.mem_Icc] at hi
      rw [← Function.iterate_succ_apply' (f c)] at hv
      rcases hi.2.eq_or_lt with h4 | h4
      · subst h4
        have := hv.1; rw [mem_ball_zero_iff] at this
        have e : ‖(f c)^[(n + 1).succ] 0‖ = 2 * R := hRN
        linarith
      · exact hv.2 (hmemS _ (by lia) (by lia))
    · exact hv.2 (hZS _ (h.maps h3))
  have hZi : ∀ w ∈ cyc c l z, ∀ᶠ y in 𝓝[≠] w, y ∈ Y := fun w hw => by
    have h3 := norm_le_three hc h hw
    filter_upwards [eventually_compl_finset S w, nhdsWithin_le_nhds
      (isOpen_ball.mem_nhds (show w ∈ ball (0 : ℂ) R by rw [mem_ball_zero_iff]; linarith))]
          with y h1 h2
    exact ⟨h2, h1⟩
  have hbb : ∀ w, ∃ b, b ≠ w ∧ b ∈ S := fun w => by
    obtain ⟨b, hb, hbw⟩ := Finset.exists_mem_ne (by lia : 1 < S.card) w
    exact ⟨b, hbw, hb⟩
  have hz : z ∈ cyc c l z := h.mem 0
  obtain ⟨p₀, h₀⟩ := hU Y z hYo hYc (fun hzY => hzY.2 (hZS z hz)) (hZi z hz)
    (by obtain ⟨b, h1, h2⟩ := hbb z; exact ⟨b, h1, fun h => h.2 h2⟩)
  refine ⟨one_le_norm hcY hYb h hm h₀, fun k hk δ hδ hδ2 hmk => ?_⟩
  obtain ⟨q, hq⟩ := hU ((S : Set ℂ)ᶜ) z S.finite_toSet.isClosed.isOpen_compl
      (isConnected_compl_finset S)
    (by simpa using hZS z hz) (eventually_compl_finset S z)
    (by obtain ⟨b, h1, h2⟩ := hbb z; exact ⟨b, h1, by simpa using h2⟩)
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := core hU hYo hYc hcY hYb h hm (fun w hw hwY => hwY.2 (hZS w
      hw)) hZi
    (fun w _ => by obtain ⟨b, h1, h2⟩ := hbb w; exact ⟨b, h1, fun h => h.2 h2⟩) hk hδ hδ2 hmk
        h₀.toCov
  have hE5 := hE4 R (by linarith) (fun y hy => by simpa using hy.1) hYsm
  -- the inclusion
  obtain ⟨x₁, hx₁⟩ := hq.surj (p₀ UpperHalfPlane.I) (h₀.maps _).2
  obtain ⟨ι, hι, hι1, -⟩ := hq.toCov.lift h₀.hol (fun z => (h₀.maps z).2) hx₁
  have hιi : InjOn ι E := fun x hx y hy hxy => hE2 hx hy (by rw [← hι1, hxy, hι1])
  have hd : ∀ x ∈ E, Real.tanh (ρ / 2) * (ι x).im ≤ ‖dh (up ι) x‖ * x.im := fun x hx =>
    lift_deriv_ge h₀.toCov hq.toCov hι hι1 hρ fun y hy => by
      have h3 := hq.maps y
      refine ⟨?_, h3⟩
      rw [mem_ball_zero_iff]
      refine hcirc R a b hR1 hR2 (by linarith) haR (by linarith) q hq.hol (fun w => ?_) (ι x) y
        (by rw [hι1]; exact hE5 x hx) hy
      exact ⟨fun he => hq.maps w (by rw [he]; exact haS), fun he => hq.maps w (by rw [he]; exact
          hbS)⟩
  have hvol := volume_image_ge hι hE1 hιi hr0.le hd
  have hmeas : MeasurableSet (ι '' E) := by
    have h3 : MeasurableSet ((↑) '' E : Set ℂ) :=
        UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 hE1
    have hG : ∀ z : ℍ, (up ι ∘ UpperHalfPlane.ofComplex) z = ι z := fun z => by simp
    have h4 : MeasurableSet ((up ι ∘ UpperHalfPlane.ofComplex) '' ((↑) '' E : Set ℂ)) := by
      refine h3.image_of_continuousOn_injOn ?_ ?_
      · rintro _ ⟨y, _, rfl⟩; exact (hι y).continuousAt.continuousWithinAt
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        rw [hG, hG] at hxy; rw [hιi hx hy (UpperHalfPlane.ext hxy)]
    have h5 : ι '' E = (↑) ⁻¹' ((up ι ∘ UpperHalfPlane.ofComplex) '' ((↑) '' E : Set ℂ)) := by
      rw [image_image, image_congr fun z _ => hG z]
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, UpperHalfPlane.ext hxy⟩
    rw [h5]; exact UpperHalfPlane.measurable_coe h4
  have hinj : InjOn q (ι '' E) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hι1, hι1] at hxy; rw [hE2 hx hy hxy]
  have hfin := hvol.trans (hGB S hS2 q hq.toCov _ hmeas hinj)
  have hfin2 : ENNReal.ofReal (Real.tanh (ρ / 2) ^ 2 * (l / (104000 * δ))) ≤ ENNReal.ofReal (2 * π
      * (S.card - 1)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (by gcongr : _ ≤ _).trans hfin
  have h5 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
  have h6 : (S.card : ℝ) ≤ n + 1 + l := by exact_mod_cast hScard
  have hπ := Real.pi_pos
  have h7 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (by linarith))).1 hfin2
  refine h7.trans ?_
  push_cast
  gcongr
  linarith

end

section

/-! ## Lemma A.6(c) -/

lemma cay_im_eq (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : (cay a u).im = a.im * (1 - ‖u‖ ^ 2)
    / ‖1 - u‖ ^ 2 := by
  have h1 := one_sub_ne hu
  rw [cay, Complex.div_im, Complex.sq_norm, Complex.sq_norm, normSq_apply u, normSq_apply]
  have : (1 - u).re * (1 - u).re + (1 - u).im * (1 - u).im ≠ 0 := by
    rw [← normSq_apply]; exact (normSq_pos.2 h1).ne'
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg, mul_im, conj_re,
    conj_im, mul_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this ⊢
  field_simp
  ring

/-- Hyperbolic distance in the disk chart. -/
lemma sinh_dist_chart (a z w : ℍ) : Real.sinh (dist z w / 2) ≤ ‖ycay a z - ycay a w‖ /
    √((1 - ‖ycay a z‖ ^ 2) * (1 - ‖ycay a w‖ ^ 2)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = ycay a z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ycay a w := ⟨_, rfl⟩
  have ht1 : ‖t‖ < 1 := ht ▸ norm_ycay_lt a z
  have hs1 : ‖s‖ < 1 := hs ▸ norm_ycay_lt a w
  have hz : (z : ℂ) = cay a t := by rw [ht, cay_ycay]
  have hw : (w : ℂ) = cay a s := by rw [hs, cay_ycay]
  have e1 := one_sub_ne ht1; have e2 := one_sub_ne hs1
  have n1 : 0 < ‖1 - t‖ := norm_pos_iff.2 e1
  have n2 : 0 < ‖1 - s‖ := norm_pos_iff.2 e2
  have a0 := a.im_pos
  have hzi : z.im = a.im * (1 - ‖t‖ ^ 2) / ‖1 - t‖ ^ 2 := by rw [← cay_im_eq a ht1, ← hz]; rfl
  have hwi : w.im = a.im * (1 - ‖s‖ ^ 2) / ‖1 - s‖ ^ 2 := by rw [← cay_im_eq a hs1, ← hw]; rfl
  have p1 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  have p2 : 0 < 1 - ‖s‖ ^ 2 := by nlinarith [norm_nonneg s]
  have hd : dist (z : ℂ) w = 2 * a.im * ‖t - s‖ / (‖1 - t‖ * ‖1 - s‖) := by
    have : (z : ℂ) - w = (2 * a.im : ℝ) * I * (t - s) / ((1 - t) * (1 - s)) := by
      rw [hz, hw, cay, cay, div_sub_div _ _ e1 e2]
      congr 1
      have : conj (a : ℂ) = a - (2 * a.im : ℝ) * I := by apply Complex.ext <;> simp; ring
      rw [this]; ring
    rw [dist_eq_norm, this, norm_div, norm_mul, norm_mul, norm_mul, norm_I, mul_one,
        Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hq : √(z.im * w.im) = a.im * √((1 - ‖t‖ ^ 2) * (1 - ‖s‖ ^ 2)) / (‖1 - t‖ * ‖1 - s‖) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by rw [hzi, hwi]; positivity) (by positivity), hzi, hwi]
    have h1 := Real.mul_self_sqrt (mul_pos p1 p2).le
    generalize √((1 - ‖t‖ ^ 2) * (1 - ‖s‖ ^ 2)) = q at h1 ⊢
    generalize 1 - ‖t‖ ^ 2 = P at h1 ⊢
    generalize 1 - ‖s‖ ^ 2 = Q at h1 ⊢
    field_simp
    linear_combination -h1
  rw [UpperHalfPlane.sinh_half_dist, ← ht, ← hs, hd, hq]
  have : 0 < √((1 - ‖t‖ ^ 2) * (1 - ‖s‖ ^ 2)) := Real.sqrt_pos.2 (mul_pos p1 p2)
  apply le_of_eq
  field_simp

/--
A holomorphic self-map of `ℍ` with a fixed point `x` and derivative `ε`-close to `1` there:
displacement
near `x`, and rigidity. -/
lemma fixed_disp {F : ℍ → ℍ} (hF : Hol (up F)) {x : ℍ} (hx : F x = x) {ε : ℝ}
    (hε : ‖1 - dh (up F) x‖ ≤ ε) :
    (∀ u, dist u x ≤ 2 → dist u (F u) ≤ 20 * ε * dist u x) ∧
      ((∃ y, y ≠ x ∧ F y = y) → ∀ u, F u = u) :=
  by
  set D := dF F x
  have hD : DifferentiableOn ℂ D (ball 0 1) := fun u hu =>
    (hd_dF hF x (by simpa using hu)).differentiableWithinAt
  have hD0 : D 0 = 0 := dF_zero F x
  have hDy : ∀ u, D (ycay x u) = ycay x (F u) := fun u => by
    simp only [D, dF, cay_ycay, UpperHalfPlane.ofComplex_apply, hx]
  have hD' : deriv D 0 = dh (up F) x :=
    by
    have h2 :
      HasDerivAt D
        (2 * I * (F x).im / ((F x : ℂ) - conj (F x : ℂ)) ^ 2 *
          (dh (up F) x * (2 * I * x.im)))
        0 :=
      by
      have e1 := hF.hd x
      rw [← cay_zero x] at e1
      have e2 := e1.comp (0 : ℂ) (hd_cay x)
      have e3 := hd_ycay (F x) (F x)
      have e4 : ((up F ∘ UpperHalfPlane.ofComplex) ∘ cay x) 0 = (F x : ℂ) := by
        simp [cay_zero]
      rw [← e4] at e3
      convert e3.comp (0 : ℂ) e2 using 1
      · funext u;
        simp only [D, Function.comp_apply, dF, ycay, up_apply, cay_zero,
          UpperHalfPlane.ofComplex_apply]
      · rw [e4]
    have e : (F x : ℂ) - conj (F x : ℂ) = 2 * I * (F x).im := by
      apply Complex.ext <;> simp; ring
    have hb' : ((x.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast x.im_pos.ne'
    rw [h2.deriv, e, hx]; field_simp
  set W : ℂ → ℂ := fun t => 1 - dslope D 0 t
  have hWd : DifferentiableOn ℂ W (ball 0 1) :=
    (differentiableOn_const 1).sub
      ((differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hD)
  have hWre : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (W t).re := fun t ht =>
    by
    have :=
      norm_dslope_le_div_of_mapsTo_ball hD (by rw [hD0]; exact dF_maps F x) ht
    rw [div_one] at this
    simp only [W, sub_re, one_re]
    linarith [Complex.re_le_norm (dslope D 0 t)]
  have hW0 : W 0 = 1 - dh (up F) x := by simp only [W, dslope_same, hD']
  have hWt : ∀ t, t * W t = t - D t := fun t =>
    by
    have := sub_smul_dslope D 0 t
    rw [sub_zero, hD0, sub_zero, smul_eq_mul] at this
    simp only [W, mul_sub, mul_one, this]
  set V : ℍ → ℂ := fun u => W (ycay x u)
  have hmem : ∀ u, ycay x u ∈ ball (0 : ℂ) 1 := fun u => by
    rw [mem_ball_zero_iff]; exact norm_ycay_lt x u
  have hV : Hol V :=
    hol_of (g := fun w : ℂ => W ((w - x) / (w - conj (x : ℂ))))
      (fun u =>
        by
        have h1 :
          DifferentiableAt ℂ W
            ((fun w : ℂ => (w - x) / (w - conj (x : ℂ))) u) :=
          hWd.differentiableAt (isOpen_ball.mem_nhds (hmem u))
        exact
          DifferentiableAt.comp (g := W) (u : ℂ) h1
            (hd_ycay x u).differentiableAt)
      fun u => rfl
  have hgr := growth_re hV fun u => hWre _ (hmem u)
  constructor
  · intro u hu
    set t := ycay x u
    have ht : ‖t‖ ≤ dist u x / 2 :=
      by
      rw [norm_ycay, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
        -- `sinh y ≤ y cosh y`
      have hmono : ∀ y : ℝ, 0 ≤ y → Real.sinh y ≤ y * Real.cosh y :=
        by
        intro y hy
        have hc :
          MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Ici 0) :=
          by
          refine
            monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
              (by fun_prop) fun y hy => ?_
          rw [interior_Ici] at hy
          have h1 :
            HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
              (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
            ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub
              (Real.hasDerivAt_sinh y)
          rw [h1.deriv]
          have :=
            mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.2 (le_of_lt hy))
          linarith
        have := hc (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
        simp at this; linarith
      exact hmono _ (by positivity)
    have ht2 : ‖t‖ ≤ 0.77 := by
      rw [norm_ycay]
      have h1 : Real.tanh (dist u x / 2) ≤ Real.tanh 1 :=
        by
        rcases eq_or_lt_of_le (show dist u x / 2 ≤ 1 by linarith) with h | h
        · rw [h]
        · exact (tanh_lt h).le
      refine h1.trans ?_
      rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _),
        Real.sinh_eq, Real.cosh_eq]
      have e1 := Real.exp_one_lt_d9
      have e2 : 0.36 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)];
        linarith [show (2.7182818286 : ℝ) ≤ 0.36⁻¹ by norm_num]
      linarith
    have hDt : ‖D t‖ ≤ ‖t‖ :=
      norm_le_norm_of_mapsTo_ball hD (dF_maps F x) hD0 (norm_ycay_lt x u)
    have h3 : ‖W t‖ ≤ 7.4 * ε :=
      by
      have h4 := hgr u x
      have h5 : V x = 1 - dh (up F) x := by simp only [V, ycay_self, hW0]
      have h6 : Real.exp (dist u x) ≤ 7.4 := by
        calc
          Real.exp (dist u x) ≤ Real.exp 2 := Real.exp_le_exp.2 hu
          _ = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
          _ ≤ 2.7182818286 ^ 2 := by gcongr; exact Real.exp_one_lt_d9.le
          _ ≤ 7.4 := by norm_num
      rw [h5] at h4
      exact h4.trans (mul_le_mul h6 hε (norm_nonneg _) (by norm_num))
    have h7 : ‖t - ycay x (F u)‖ ≤ 7.4 * ε * ‖t‖ := by
      rw [← hDy, ← hWt, norm_mul, mul_comm]; gcongr
    have h8 := sinh_dist_chart x u (F u)
    rw [← hDy] at h8 h7
    have h9 : 0.4 ≤ √((1 - ‖t‖ ^ 2) * (1 - ‖D t‖ ^ 2)) :=
      by
      apply Real.le_sqrt_of_sq_le
      have e1 : 0.4 ≤ 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
      have e2 : 0.4 ≤ 1 - ‖D t‖ ^ 2 := by nlinarith [norm_nonneg (D t)]
      nlinarith
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
    have h10 : dist u (F u) / 2 ≤ 7.4 * ε * ‖t‖ / 0.4 :=
      (Real.self_le_sinh_iff.2 (by positivity)).trans
        (h8.trans (div_le_div₀ (by positivity) h7 (by norm_num) h9))
    have h11 : 7.4 * ε * ‖t‖ / 0.4 ≤ 7.4 * ε * (dist u x / 2) / 0.4 := by gcongr
    have h12 := h10.trans h11
    have h13 : 0 ≤ ε * dist u x := mul_nonneg hε0 dist_nonneg
    have h14 : 7.4 * ε * (dist u x / 2) / 0.4 = 9.25 * (ε * dist u x) := by ring
    rw [h14] at h12
    rw [mul_assoc]; linarith
  · rintro ⟨y, hy, hyF⟩ u
    have h1 : V y = 0 := by
      have h2 := hWt (ycay x y)
      rw [hDy, hyF, sub_self] at h2
      refine (mul_eq_zero.1 h2).resolve_left fun h => hy ?_
      have h3 := norm_ycay x y
      rw [h, norm_zero] at h3
      by_contra hne
      have := tanh_lt (half_pos (dist_pos.2 hne))
      rw [Real.tanh_zero] at this; linarith
    have h2 := hgr u y
    rw [h1, norm_zero, mul_zero, norm_le_zero_iff] at h2
    have h3 := hWt (ycay x u)
    rw [show W (ycay x u) = 0 from h2, mul_zero, hDy] at h3
    have h4 := cay_ycay x (F u)
    rw [← sub_eq_zero.1 h3.symm, cay_ycay] at h4
    exact (UpperHalfPlane.ext h4).symm

/-- **Lemma A.6(c)** in a general domain: points over the cycle have distance more than `1/2`. -/
theorem sep_cycle {Y : Set ℂ} (hYo : IsOpen Y) {c z m : ℂ} {l : ℕ} (hc : c ∉ Y) (hY : ∀ z,
    f c z ∈ Y → z ∈ Y)
    (h : IsCycle c l z m) (hm : m ≠ 0) (hZ : ∀ w ∈ cyc c l z, w ∈ Y) {k : ℕ} (hk : 1 ≤ k)
    (hmk : ‖1 - (m ^ k)⁻¹‖ ≤ 1 / 1000) {p : ℍ → ℂ} (hp : Cov Y p) {x y : ℍ} (hx : p x ∈ cyc c l z)
    (hy : p y ∈ cyc c l z) (hxy : y ≠ x) : 1 / 2 < dist x y := by
  classical
  by_contra hcon
  push Not at hcon
  have hn : 0 < k * l := Nat.mul_pos hk h.pos
  -- finitely many points over the cycle in a ball
  have hfin : ∀ x : ℍ, {y | y ∈ closedBall x (1 / 2) ∧ p y ∈ cyc c l z}.Finite := fun x => by
    have h1 : ∀ v : ℍ, ∃ U ∈ 𝓝 v, InjOn p U := fun v => injOn_nhds_of_dh_ne hp.hol (hp.dh_ne v)
    choose U hU hUi using h1
    obtain ⟨t, -, ht⟩ := (isCompact_closedBall x (1 / 2)).elim_nhds_subcover U fun v _ => hU v
    refine Set.Finite.subset (t.finite_toSet.biUnion (t := fun v => {y | y ∈ U v ∧ p y ∈ cyc c l
        z}) fun v _ => ?_) ?_
    · refine Set.Finite.of_finite_image ((cyc c l z).finite_toSet.subset ?_) ((hUi v).mono fun y
        hy => hy.1)
      rintro _ ⟨y, hy, rfl⟩; exact hy.2
    · rintro y ⟨hy1, hy2⟩
      have := ht hy1
      simp only [mem_iUnion] at this ⊢
      obtain ⟨v, hv, hyv⟩ := this
      exact ⟨v, hv, hyv, hy2⟩
  -- one point over each point of the cycle
  have hs : ∀ w ∈ cyc c l z, ∃ x, p x = w := fun w hw => hp.surj w (hZ w hw)
  choose! s hs using hs
  set A : Set (ℂ × ℍ) := {q | q.1 ∈ cyc c l z ∧ q.2 ≠ s q.1 ∧ q.2 ∈ closedBall (s q.1) (1 / 2)
      ∧ p q.2 ∈ cyc c l z}
  have hAf : A.Finite := by
    refine Set.Finite.subset ((cyc c l z).finite_toSet.biUnion (t := fun w => Prod.mk w ''
      {y | y ∈ closedBall (s w) (1 / 2) ∧ p y ∈ cyc c l z}) fun w _ => (hfin _).image _) ?_
    rintro ⟨w, y⟩ ⟨h1, h2, h3, h4⟩
    simp only [mem_iUnion]
    exact ⟨w, h1, y, ⟨h3, h4⟩, rfl⟩
  -- move a pair to the chosen points
  have hmove : ∀ x y : ℍ, p x ∈ cyc c l z → p y ∈ cyc c l z → y ≠ x → dist x y ≤ 1 / 2 →
      ∃ y', (p x, y') ∈ A ∧ dist (s (p x)) y' = dist x y := by
    intro x y hx hy hxy hd
    obtain ⟨g, k', -, -, hg1, -, hg2, hkg, -, hgd, -⟩ := hp.exists_iso hp (a := x) (b := s (p x))
        (hs _ hx)
    refine ⟨g y, ⟨hx, fun he => hxy ?_, ?_, by rw [hg1]; exact hy⟩, by rw [← hg2, hgd]⟩
    · have he' : g y = s (p x) := he
      rw [← hkg y, he']
      rw [← hg2, hkg]
    · rw [mem_closedBall, dist_comm]; change dist (s (p x)) (g y) ≤ _
      rw [← hg2, hgd]; exact hd
  obtain ⟨y₀, hy₀, -⟩ := hmove x y hx hy hxy hcon
  obtain ⟨⟨w, y₁⟩, ⟨hw, hne, hb, hy₁⟩, hmin⟩ := hAf.exists_minimalFor (fun q => dist (s q.1) q.2)
      A ⟨_, hy₀⟩
  set x₁ := s w
  have hx₁ : p x₁ = w := hs w hw
  have hmin' : ∀ q ∈ A, dist x₁ y₁ ≤ dist (s q.1) q.2 := fun q hq => by
    rcases le_total (dist x₁ y₁) (dist (s q.1) q.2) with h | h
    · exact h
    · exact hmin hq h
  set d := dist x₁ y₁
  have hd0 : 0 < d := dist_pos.2 (Ne.symm hne)
  have hd1 : d ≤ 1 / 2 := by rw [mem_closedBall, dist_comm] at hb; exact hb
  -- the inverse lift that fixes `y₁`
  obtain ⟨e1, e2⟩ := h.hasDerivAt_mul hm hy₁ k
  obtain ⟨J, hJ, hJ1, hJ2⟩ := hp.invLift hc hY (k * l) (x := y₁) (y := y₁) e1
  have hPd : Differentiable ℂ (f c)^[k * l] := (differentiable_f c).iterate _
  have hJ' : dh (up J) y₁ = (m ^ k)⁻¹ := by
    have h1 : ((f c)^[k * l] ∘ p) ∘ J = p := funext hJ1
    have h2 := dh_comp (hp.hol.post fun z => hPd _) hJ y₁
    rw [h1, hJ2, dh_post hp.hol (hPd _), e2.deriv] at h2
    have h3 := hp.dh_ne y₁
    have h4 : m ^ k ≠ 0 := pow_ne_zero _ hm
    apply eq_inv_of_mul_eq_one_left
    apply mul_right_cancel₀ h3
    linear_combination -h2
  obtain ⟨hdisp, hrig⟩ := fixed_disp hJ hJ2 (ε := 1 / 1000) (by rw [hJ']; exact hmk)
  obtain ⟨q, hq, hqx⟩ := exists_preimage hJ (x := x₁) fun v hv => by
    have h1 : dist v y₁ ≤ 3 / 2 := (dist_triangle v x₁ y₁).trans (by linarith)
    refine (hdisp v (by linarith)).trans ?_
    linarith
  have h1 : dist q y₁ ≤ dist q x₁ + d := dist_triangle _ _ _
  have h2 := hdisp q (by linarith)
  rw [hqx] at h2
  have h3 : dist q x₁ < d := by nlinarith [dist_nonneg (x := q) (y := x₁)]
  have hpq : p q = p x₁ := by
    rw [← hJ1 q, hqx, hx₁]; exact (h.hasDerivAt_mul hm hw k).1
  have hqx₁ : q = x₁ := by
    by_contra hqne
    have := hmin' (w, q) ⟨hw, hqne, by rw [mem_closedBall]; change dist q x₁ ≤ _; linarith,
        by rw [hpq, hx₁]; exact hw⟩
    change d ≤ dist x₁ q at this
    rw [dist_comm] at this; linarith
  have hid := hrig ⟨x₁, Ne.symm hne, by rw [← hqx₁]; rw [hqx, hqx₁]⟩
  refine iterate_ne_id c hn hYo ⟨z, hZ z (h.mem 0)⟩ fun v hv => ?_
  obtain ⟨u, rfl⟩ := hp.surj v hv
  have := hJ1 u
  rwa [hid] at this

end

section

/-! ## Lemma A.6 -/

/-- The critical orbit `O = {z_j : j ≥ 0}`. -/
def orb (c : ℂ) : Set ℂ := range fun j : ℕ => (f c)^[j] 0

/-- `Δ(m) = inf_{h ≥ 1} |1 - m^{-h}|`. -/
noncomputable def Del (m : ℂ) : ℝ := ⨅ h : ℕ, ‖1 - (m ^ (h + 1))⁻¹‖

lemma Del_le (m : ℂ) {h : ℕ} (hh : 1 ≤ h) : Del m ≤ ‖1 - (m ^ h)⁻¹‖ := by
  have := ciInf_le (f := fun h : ℕ => ‖1 - (m ^ (h + 1))⁻¹‖) ⟨0, by rintro _ ⟨h, rfl⟩; positivity⟩
      (h - 1)
  rwa [Nat.sub_add_cancel hh] at this

lemma exists_of_Del_lt {m : ℂ} {ε : ℝ} (h : Del m < ε) : ∃ h : ℕ, 1 ≤ h ∧ ‖1 - (m ^ h)⁻¹‖ < ε := by
  obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt h
  exact ⟨h + 1, by lia, hh⟩

lemma iter_deriv (c z : ℂ) (l : ℕ) : HasDerivAt (f c)^[l] (∏ j ∈ Finset.range l, 2 * (f c)^[j] z)
    z := by
  induction l with
  | zero => simpa using hasDerivAt_id z
  | succ l ih =>
    rw [Finset.prod_range_succ, Function.iterate_succ', mul_comm]
    exact (hasDerivAt_f c _).comp z ih

variable {c z m : ℂ} {l : ℕ}

/-- A cycle has multiplier `0` iff it contains the critical point. -/
lemma IsCycle.mult_eq_zero (h : IsCycle c l z m) : m = 0 ↔ (0 : ℂ) ∈ cyc c l z := by
  rw [← h.mult, (iter_deriv c z l).deriv, Finset.prod_eq_zero_iff, cyc, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, h0⟩; exact ⟨j, hj, by simpa using h0⟩
  · rintro ⟨j, hj, h0⟩; exact ⟨j, hj, by rw [h0, mul_zero]⟩

lemma orb_subset (h : IsCycle c l z m) (hm : m = 0) : orb c ⊆ cyc c l z := by
  rintro _ ⟨j, rfl⟩
  induction j with
  | zero => exact h.mult_eq_zero.1 hm
  | succ j ih => simp only [Function.iterate_succ_apply']; exact h.maps ih

/-- Dirichlet on the circle. -/
lemma dirich {u : ℂ} (hu : ‖u‖ = 1) {J : ℕ} (hJ : 0 < J) : ∃ h : ℕ, 1 ≤ h ∧ h ≤ J ∧ ‖u ^ h - 1‖ ≤
    2 * π / J := by
  obtain ⟨k, hk, hkJ, hr⟩ := Real.exists_nat_abs_mul_sub_round_le (arg u / (2 * π)) hJ
  refine ⟨k, hk, hkJ, ?_⟩
  set r := (k : ℝ) * (arg u / (2 * π)) - round ((k : ℝ) * (arg u / (2 * π)))
  have h1 : u ^ k = exp (I * ((2 * π * r : ℝ) : ℂ)) := by
    have h2 : u = exp (arg u * I) := by
      have := norm_mul_exp_arg_mul_I u; rwa [hu, ofReal_one, one_mul, eq_comm] at this
    conv_lhs => rw [h2]
    rw [← exp_natCast_mul, exp_eq_exp_iff_exists_int]
    refine ⟨round ((k : ℝ) * (arg u / (2 * π))), ?_⟩
    simp only [r]; push_cast
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring
  rw [h1]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  have h3 : (1 : ℝ) / (J + 1) ≤ 1 / J := one_div_le_one_div_of_le (by exact_mod_cast hJ)
      (by linarith)
  calc 2 * π * |r| ≤ 2 * π * (1 / J) := by gcongr; exact hr.trans h3
    _ = _ := by ring

/-- The conclusion of Lemma A.6, for given constants. The bounds `0 < Δ(m)` are part of the
conclusion, since
`x / 0 = 0` in Lean. In (c) more is shown than in the paper: any two different points over `Z`
have distance more
than `1/2`, for every covering `p` of `ℂ \ O` by the half plane. -/
structure A6 (εA CA : ℝ) : Prop where
  pos : 0 < εA
  lt : εA < 1 / 2
  Cpos : 0 < CA
  a : ∀ c : ℂ, (orb c).Finite → ∀ (l : ℕ) (z m : ℂ), IsCycle c l z m → m ≠ 0 →
    1 < ‖m‖ ∧ (Del m < εA → 0 < Del m ∧ l / Del m ≤ CA * (orb c).ncard)
  b : ∀ c : ℂ, ‖c‖ ≤ 3 → ¬ Bornology.IsBounded (orb c) → ∀ N : ℕ, 10 ^ 4 ≤ ‖(f c)^[N] 0‖ →
    (∀ i < N, ‖(f c)^[i] 0‖ < 10 ^ 4) → ∀ (l : ℕ) (z m : ℂ), IsCycle c l z m →
    1 < ‖m‖ ∧ (Del m < εA → 0 < Del m ∧ l / Del m ≤ CA * N)
  c : ∀ c : ℂ, (orb c).Finite → ∀ (l : ℕ) (z m : ℂ), IsCycle c l z m → Disjoint (cyc c l z : Set
      ℂ) (orb c) →
    (∃ h : ℕ, 1 ≤ h ∧ ‖1 - (m ^ h)⁻¹‖ < εA) → ∀ p : ℍ → ℂ, Cov (orb c)ᶜ p →
    ∀ x y : ℍ, p x ∈ cyc c l z → p y ∈ cyc c l z → x ≠ y → 1 / 2 < dist x y

/-- From the area estimate to the conclusion of Lemma A.6(a),(b). -/
lemma of_area {A : ℝ} (hA : 0 < A) {l N : ℕ} (hl : 0 < l) {m : ℂ} (h1 : 1 ≤ ‖m‖)
    (h : ∀ (k : ℕ), 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ‖1 - (m ^ k)⁻¹‖ ≤ δ → A * (l / δ)
        ≤ N + l) {εA : ℝ}
    (hε : εA ≤ A / 2) (hε2 : εA < 1 / 2) (hε0 : 0 < εA) :
    1 < ‖m‖ ∧ (Del m < εA → 0 < Del m ∧ l / Del m ≤ 2 / A * N) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  -- `l ≤ C N δ`
  have key : ∀ (k : ℕ), 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ εA → ‖1 - (m ^ k)⁻¹‖ ≤ δ → (l : ℝ)
      ≤ 2 / A * N * δ := by
    intro k hk δ hδ hδ1 hm
    have e1 := h k hk δ hδ (by linarith) hm
    have e2 : (l : ℝ) ≤ A * (l / δ) / 2 := by
      rw [le_div_iff₀ two_pos, mul_div_assoc', le_div_iff₀ hδ]; nlinarith
    have e3 : A * (l / δ) ≤ 2 * N := by linarith
    rw [mul_div_assoc', div_le_iff₀ hδ] at e3
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hA]; linarith
  constructor
  · refine lt_of_le_of_ne h1 fun he => ?_
    -- modulus one: arbitrarily good returns
    set D : ℝ := 2 / A * N * (2 * π)
    obtain ⟨J, hJ⟩ := exists_nat_gt (max (2 * π / εA) D)
    have hJ1 := (le_max_left _ _).trans_lt hJ
    have hJ2 := (le_max_right _ _).trans_lt hJ
    have hJ0 : (0 : ℝ) < J := lt_trans (by positivity) hJ1
    obtain ⟨k, hk, -, hk2⟩ := dirich he.symm (J := J) (by exact_mod_cast hJ0)
    have hm : m ≠ 0 := by rintro rfl; simp at he
    have hmk : m ^ k ≠ 0 := pow_ne_zero _ hm
    have e1 : ‖1 - (m ^ k)⁻¹‖ ≤ 2 * π / J := by
      have : 1 - (m ^ k)⁻¹ = (m ^ k - 1) * (m ^ k)⁻¹ := by field_simp
      rw [this, norm_mul, norm_inv, norm_pow, ← he, one_pow, inv_one, mul_one]; exact hk2
    have e2 := key k hk _ (by positivity) (by
      rw [div_lt_iff₀ hε0] at hJ1; rw [div_le_iff₀ hJ0]; linarith) e1
    have e3 : 2 / A * N * (2 * π / J) = D / J := by simp only [D]; ring
    rw [e3, le_div_iff₀ hJ0] at e2
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  · intro hΔ
    have e1 : (l : ℝ) ≤ 2 / A * N * Del m := by
      have : ∀ᶠ δ in 𝓝[>] (Del m), (l : ℝ) ≤ 2 / A * N * δ := by
        filter_upwards [Ioo_mem_nhdsGT hΔ] with δ hδ
        obtain ⟨k, hk, hk2⟩ := exists_of_Del_lt hδ.1
        have : 0 ≤ Del m := Real.iInf_nonneg fun _ => norm_nonneg _
        exact key k hk δ (this.trans_lt hδ.1) hδ.2.le hk2.le
      exact ge_of_tendsto (((continuous_const.mul continuous_id).tendsto (Del m)).mono_left
          nhdsWithin_le_nhds) this
    have e0 : 0 < Del m := by
      have h0 : 0 ≤ Del m := Real.iInf_nonneg fun _ => norm_nonneg _
      refine lt_of_le_of_ne h0 fun he => ?_
      rw [← he, mul_zero] at e1; linarith
    exact ⟨e0, by rw [div_le_iff₀ e0]; exact e1⟩

/-- **Lemma A.6.** -/
theorem lemma_A_6 (hU : CuspUniformization) (hGB : GaussBonnet) : ∃ εA CA : ℝ, A6 εA CA := by
  classical
  obtain ⟨κ, hκ0, hκ1, hesc⟩ := est_escape hU hGB
  have hπ := Real.pi_pos
  set A : ℝ := κ ^ 2 / (104000 * (2 * π))
  have hA : 0 < A := by positivity
  have hA2 : A ≤ 1 / 104000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Real.pi_gt_three
    nlinarith
  have conv : ∀ x y δ : ℝ, 0 < δ → κ ^ 2 * (x / (104000 * δ)) ≤ 2 * π * y → A * (x / δ) ≤ y := by
    intro x y δ hδ h
    have : A * (x / δ) = κ ^ 2 * (x / (104000 * δ)) / (2 * π) := by simp only [A]; field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  refine ⟨A / 2, 2 / A, by positivity, by linarith, by positivity, ?_, ?_, ?_⟩
  · intro c hfin l z m h hm
    set S : Finset ℂ := hfin.toFinset ∪ cyc c l z
    have hOS : ∀ j, (f c)^[j] 0 ∈ S := fun j => Finset.mem_union_left _ (hfin.mem_toFinset.2 ⟨j,
        rfl⟩)
    have hcS : c ∈ S := by have := hOS 1; simpa [f] using this
    have hZ : cyc c l z ⊆ S := Finset.subset_union_right
    have hS : ∀ z ∈ S, f c z ∈ S := by
      intro w hw
      rcases Finset.mem_union.1 hw with hw | hw
      · obtain ⟨j, rfl⟩ := hfin.mem_toFinset.1 hw
        have := hOS (j + 1); rwa [Function.iterate_succ_apply'] at this
      · exact hZ (h.maps hw)
    have h0 : (0 : ℂ) ∉ cyc c l z := fun h0 => hm (h.mult_eq_zero.2 h0)
    have hzz : z ∈ cyc c l z := h.mem 0
    have hS2 : 2 ≤ S.card := by
      have h1 : ({0, z} : Finset ℂ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [hOS 0, hZ hzz]
      have h2 : (0 : ℂ) ≠ z := by rintro rfl; exact h0 hzz
      calc 2 = ({0, z} : Finset ℂ).card := (Finset.card_pair h2).symm
        _ ≤ _ := Finset.card_le_card h1
    have hScard : (S.card : ℝ) ≤ (orb c).ncard + l := by
      have := Finset.card_union_le hfin.toFinset (cyc c l z)
      rw [h.card, ← Set.ncard_eq_toFinset_card _ hfin] at this
      exact_mod_cast this
    have h1 : 1 ≤ ‖m‖ := by
      obtain ⟨b, hb, hbw⟩ := Finset.exists_mem_ne (by lia : 1 < S.card) z
      obtain ⟨p, hp⟩ := hU ((S : Set ℂ)ᶜ) z S.finite_toSet.isClosed.isOpen_compl
          (isConnected_compl_finset S)
        (by simpa using hZ hzz) (eventually_compl_finset S z) ⟨b, hbw, by simpa using hb⟩
      exact one_le_norm (by simpa using hcS) (fun w (hw : f c w ∉ S) hzS => hw (hS w hzS)) h hm hp
    refine of_area hA h.pos h1 (fun k hk δ hδ hδ2 hmk => conv _ _ _ hδ ?_) le_rfl (by linarith)
        (by positivity)
    have e1 := est_finite hU hGB hcS hS h hm hZ hS2 hk hδ hδ2 hmk
    have e2 : κ ^ 2 * (l / (104000 * δ)) ≤ 1 * (l / (104000 * δ)) := by
      gcongr; nlinarith
    calc _ ≤ _ := e2
      _ ≤ 2 * π * (S.card - 1) := by rw [one_mul]; exact e1
      _ ≤ _ := by gcongr; linarith
  · intro c hc hub N hN hN' l z m h
    have hm : m ≠ 0 := fun hm => hub ((cyc c l z).finite_toSet.isBounded.subset (orb_subset h hm))
    obtain ⟨h1, h2⟩ := hesc c N hc hN hN' l z m h hm
    exact of_area hA h.pos h1 (fun k hk δ hδ hδ2 hmk => conv _ _ _ hδ (h2 k hk δ hδ hδ2 hmk)) le_rfl
      (by linarith) (by positivity)
  · rintro c hfin l z m h hd ⟨k, hk, hk2⟩ p hp x y hx hy hxy
    have hsub : ∀ w ∈ cyc c l z, w ∈ (orb c)ᶜ := fun w hw => hd.subset_compl_right hw
    have hm : m ≠ 0 := fun hm => hsub 0 (h.mult_eq_zero.1 hm) ⟨0, rfl⟩
    refine sep_cycle hfin.isClosed.isOpen_compl (fun hc => hc ⟨1, by simp [f]⟩) (fun w hw hwO =>
        hw ?_) h hm hsub hk
      (by linarith) hp hx hy hxy.symm
    obtain ⟨j, rfl⟩ := hwO
    exact ⟨j + 1, Function.iterate_succ_apply' _ _ _⟩

/-! ## The escape potential -/

/-- `log max(1,|z|)` -/
noncomputable def Lp (z : ℂ) : ℝ := Real.log (max 1 ‖z‖)

lemma Lp_nonneg (z : ℂ) : 0 ≤ Lp z := Real.log_nonneg (le_max_left _ _)

lemma Lp_step (c z : ℂ) : |Lp (f c z) - 2 * Lp z| ≤ Real.log (1 + ‖c‖) := by
  have a0 : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have b0 : 0 < max 1 ‖f c z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have k0 : 0 < 1 + ‖c‖ := by positivity
  have h2 : 2 * Lp z = Real.log (max 1 ‖z‖ ^ 2) := by rw [Lp, Real.log_pow]; norm_num
  have a1 := le_max_left 1 ‖z‖; have a2 := le_max_right 1 ‖z‖
  have b1 := le_max_left 1 ‖f c z‖; have b2 := le_max_right 1 ‖f c z‖
  have c0 := norm_nonneg c
  rw [h2, abs_le]
  constructor
  · have : max 1 ‖z‖ ^ 2 ≤ (1 + ‖c‖) * max 1 ‖f c z‖ := by
      have e1 : ‖z‖ ^ 2 ≤ ‖f c z‖ + ‖c‖ := by
        have := norm_sub_le (f c z) c; rwa [f, add_sub_cancel_right, norm_pow] at this
      rcases max_cases 1 ‖z‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    have := Real.log_le_log (by positivity) this
    rw [Real.log_mul k0.ne' b0.ne'] at this
    rw [Lp]; linarith
  · have : max 1 ‖f c z‖ ≤ (1 + ‖c‖) * max 1 ‖z‖ ^ 2 := by
      have e1 : ‖f c z‖ ≤ ‖z‖ ^ 2 + ‖c‖ := by
        rw [f]; exact (norm_add_le _ _).trans (by rw [norm_pow])
      have e2 : 1 ≤ max 1 ‖z‖ ^ 2 := one_le_pow₀ a1
      have e3 : ‖z‖ ^ 2 ≤ max 1 ‖z‖ ^ 2 := by gcongr
      refine max_le ?_ ?_ <;> nlinarith
    have := Real.log_le_log b0 this
    rw [Real.log_mul k0.ne' (by positivity)] at this
    rw [Lp]; linarith

/-- `G_c(z) = lim 2^{-j} log max(1, |f_c^j(z)|)`, the escape potential. -/
noncomputable def Gr (c z : ℂ) : ℝ := limUnder atTop fun j : ℕ => Lp ((f c)^[j] z) / 2 ^ j

lemma Gr_dist (c z : ℂ) (j : ℕ) : dist (Lp ((f c)^[j] z) / 2 ^ j) (Lp ((f c)^[j + 1] z)
    / 2 ^ (j + 1)) ≤
    Real.log (1 + ‖c‖) / 2 / 2 ^ j := by
  rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply']
  have : Lp (f c ((f c)^[j] z)) / 2 ^ (j + 1) - Lp ((f c)^[j] z) / 2 ^ j =
      (Lp (f c ((f c)^[j] z)) - 2 * Lp ((f c)^[j] z)) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp
  have e : Real.log (1 + ‖c‖) / 2 / 2 ^ j = Real.log (1 + ‖c‖) / 2 ^ (j + 1) :=
      by rw [pow_succ]; field_simp
  rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (j + 1)), e]
  have h1 := Lp_step c ((f c)^[j] z)
  gcongr

/-- The limit in the definition of `G_c` exists. -/
lemma Gr_tendsto (c z : ℂ) : Tendsto (fun j : ℕ => Lp ((f c)^[j] z) / 2 ^ j) atTop (𝓝 (Gr c z)) :=
  (cauchySeq_of_le_geometric_two (Gr_dist c z)).tendsto_limUnder

/-- The value used in `MLC/Crossing.lean`. -/
lemma isGreen_iff (c : ℂ) (g : ℝ) : Tendsto (fun m : ℕ => Real.log (max 1 ‖(f c)^[m] 0‖) / 2 ^ m)
    atTop (𝓝 g) ↔
    g = Gr c 0 :=
  ⟨fun h => tendsto_nhds_unique h (Gr_tendsto c 0), fun h => h ▸ Gr_tendsto c 0⟩

lemma Gr_le (c z : ℂ) : Gr c z ≤ Lp z + Real.log (1 + ‖c‖) := by
  have := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
  simp only [Function.iterate_zero, id, pow_zero, div_one, Real.dist_eq] at this
  linarith [neg_abs_le (Lp z - Gr c z)]

lemma Gr_nonneg (c z : ℂ) : 0 ≤ Gr c z :=
  ge_of_tendsto' (Gr_tendsto c z) fun j => div_nonneg (Lp_nonneg _) (by positivity)

lemma Gr_f (c z : ℂ) : Gr c (f c z) = 2 * Gr c z := by
  refine tendsto_nhds_unique (Gr_tendsto c (f c z)) ?_
  have := ((tendsto_add_atTop_iff_nat 1).2 (Gr_tendsto c z)).const_mul 2
  refine this.congr fun j => ?_
  rw [Function.iterate_succ_apply, pow_succ]; field_simp

lemma Gr_iter (c z : ℂ) (j : ℕ) : Gr c ((f c)^[j] z) = 2 ^ j * Gr c z := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', Gr_f, ih, pow_succ]; ring

lemma Gr_eq_zero (h : Bornology.IsBounded (orb c)) : Gr c 0 = 0 := by
  obtain ⟨B, hB⟩ := h.exists_norm_le
  refine tendsto_nhds_unique (Gr_tendsto c 0) ?_
  refine squeeze_zero (fun j => div_nonneg (Lp_nonneg _) (by positivity))
    (g := fun j : ℕ => Real.log (max 1 B) / 2 ^ j) (fun j => ?_) ?_
  · gcongr
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (hB _ ⟨j,
        rfl⟩))
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- The first index with `|z_N| ≥ 10^4`. -/
lemma exists_first (h : ¬ Bornology.IsBounded (orb c)) : ∃ N, 0 < N ∧ 10 ^ 4 ≤ ‖(f c)^[N] 0‖ ∧
    ∀ i < N, ‖(f c)^[i] 0‖ < 10 ^ 4 := by
  classical
  have : ∃ N, 10 ^ 4 ≤ ‖(f c)^[N] 0‖ := by
    by_contra hcon; push Not at hcon
    refine h (isBounded_iff_forall_norm_le.2 ⟨10 ^ 4, ?_⟩)
    rintro _ ⟨j, rfl⟩; exact (hcon j).le
  refine ⟨Nat.find this, Nat.pos_of_ne_zero fun h0 => ?_, Nat.find_spec this, fun i hi => not_le.1
      (Nat.find_min this hi)⟩
  have := Nat.find_spec this
  rw [h0] at this; norm_num at this

/-- The escape estimate: `G_c(z_{N-1}) < 16`. -/
lemma Gr_lt_16 (hc : ‖c‖ ≤ 3) {z : ℂ} (hz : ‖z‖ < 10 ^ 4) : Gr c z < 16 := by
  refine (Gr_le c z).trans_lt ?_
  have h1 : Lp z ≤ Real.log (10 ^ 4) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by norm_num) hz.le)
  have h2 : Real.log (1 + ‖c‖) ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log (10 ^ 4) + Real.log 4 < 16 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_lt_iff_lt_exp (by norm_num)]
    calc (10 ^ 4 * 4 : ℝ) < 2.7 ^ 16 := by norm_num
      _ < Real.exp 1 ^ 16 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  linarith

/-! ## Corollary A.7 -/

/-- The constant of Corollary A.7. -/
noncomputable def aA (εA CA : ℝ) : ℝ := min εA (1 / (6 * CA)) / (2 * (4 * π / min εA (1 / (6 *
    CA)) + 1))

lemma A6.d_pos {εA CA : ℝ} (h : A6 εA CA) : 0 < min εA (1 / (6 * CA)) :=
  lt_min h.pos (by have := h.Cpos; positivity)

lemma A6.a_pos {εA CA : ℝ} (h : A6 εA CA) : 0 < aA εA CA := by
  have := h.d_pos; have := Real.pi_pos; unfold aA; positivity

/-- From `Δ(m) ≥ d/k` to `log |m| ≥ a/k²`. -/
lemma log_ge {d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) {m : ℂ} (hm : 1 < ‖m‖) (h : d / k ≤ Del m) :
    d / (2 * (4 * π / d + 1)) / k ^ 2 ≤ Real.log ‖m‖ := by
  have hπ := Real.pi_pos
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ε := Real.log ‖m‖
  have hε : 0 < ε := Real.log_pos hm
  have hm0 : 0 < ‖m‖ := by linarith
  have hmC : (‖m‖ : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set u : ℂ := m / ‖m‖
  have hu : ‖u‖ = 1 := by
    simp only [u]; rw [norm_div, Complex.norm_real, norm_norm, div_self hm0.ne']
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  set J := ⌈4 * π * k / d⌉₊
  have hJ1 : 4 * π * k / d ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < 4 * π * k / d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ1
  obtain ⟨n, hn, hnJ, hn2⟩ := dirich hu (J := J) (by exact_mod_cast hJ0)
  have hun : u ^ n ≠ 0 := pow_ne_zero _ hu0
  have e1 : ‖1 - (u ^ n)⁻¹‖ ≤ 2 * π / J := by
    have : 1 - (u ^ n)⁻¹ = (u ^ n - 1) * (u ^ n)⁻¹ := by field_simp
    rw [this, norm_mul, norm_inv, norm_pow, hu, one_pow, inv_one, mul_one]; exact hn2
  have e2 : ‖1 - (m ^ n)⁻¹‖ ≤ ‖1 - (u ^ n)⁻¹‖ + n * ε := by
    have h1 : (m ^ n)⁻¹ = (u ^ n)⁻¹ * ((Real.exp (-(n * ε)) : ℝ) : ℂ) := by
      have : Real.exp (-(n * ε)) = (‖m‖ ^ n)⁻¹ := by rw [Real.exp_neg, Real.exp_natCast_mul,
          Real.exp_log hm0]
      rw [this]; simp only [u, div_pow]; push_cast
      have hm' : m ≠ 0 := norm_pos_iff.1 hm0
      field_simp
    have h2 : 1 - (m ^ n)⁻¹ = (1 - (u ^ n)⁻¹) + (u ^ n)⁻¹ * ((1 - Real.exp (-(n * ε)) : ℝ) : ℂ) :=
        by
      rw [h1]; push_cast; ring
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_inv, norm_pow, hu, one_pow, inv_one, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg]
    · linarith [Real.add_one_le_exp (-(n * ε))]
    · have : Real.exp (-(n * ε)) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ n * ε := by positivity
                                                                  linarith)
      linarith
  have e3 : 2 * π / J ≤ d / (2 * k) := by
    rw [div_le_iff₀ hd] at hJ1
    rw [div_le_div_iff₀ hJ0 (by positivity)]; linarith
  have e4 : (n : ℝ) * ε ≤ J * ε := by gcongr
  have e5 : (J : ℝ) ≤ k * (4 * π / d + 1) := by
    have : k * (4 * π / d + 1) = 4 * π * k / d + k := by ring
    rw [this]; linarith
  have e6 : d / (2 * k) ≤ k * (4 * π / d + 1) * ε := by
    have h1 := h.trans (Del_le m hn)
    have h2 : d / k = d / (2 * k) + d / (2 * k) := by field_simp; ring
    have h3 : (J : ℝ) * ε ≤ k * (4 * π / d + 1) * ε := by gcongr
    linarith
  have hB : 0 < 4 * π / d + 1 := by positivity
  rw [div_div, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at e6
  linarith

/-- **Corollary A.7**, with the constant in terms of those of Lemma A.6. "`0` has at most `kl`
positive images" is
the bound for the cardinality of `{f^j(0) : j ≥ 1}`. -/
theorem corollary_A_7' {εA CA : ℝ} (hA : A6 εA CA) {c : ℂ} (hc : ‖c‖ ≤ 3) {k l : ℕ} (hk : 1 ≤ k)
    {z m : ℂ}
    (hm : m ≠ 0) (h : IsCycle c l z m)
    (hyp : ((2 : ℝ) ^ (k * l))⁻¹ ≤ Gr c c ∨ (range fun j : ℕ => (f c)^[j + 1] 0).encard ≤ (k * l :
        ℕ)) :
    aA εA CA / k ^ 2 ≤ Real.log ‖m‖ := by
  have hd := hA.d_pos
  have hC := hA.Cpos
  have hkl : 0 < k * l := Nat.mul_pos hk h.pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast h.pos
  -- both cases give `N ≤ 6kl`
  have key : 1 < ‖m‖ ∧ (Del m < εA → 0 < Del m ∧ l / Del m ≤ CA * (6 * (k * l))) := by
    rcases hyp with hG | hfin
    · have hG0 : Gr c c = 2 * Gr c 0 := by rw [← Gr_f]; congr 1; simp [f]
      have hub : ¬ Bornology.IsBounded (orb c) := fun hb => by
        rw [hG0, Gr_eq_zero hb, mul_zero] at hG
        exact absurd hG (not_le.2 (by positivity))
      obtain ⟨N, hN0, hN, hN'⟩ := exists_first hub
      obtain ⟨h1, h2⟩ := hA.b c hc hub N hN hN' l z m h
      refine ⟨h1, fun hΔ => ⟨(h2 hΔ).1, (h2 hΔ).2.trans ?_⟩⟩
      have hNle : N ≤ 6 * (k * l) := by
        have e1 := Gr_lt_16 hc (hN' (N - 1) (by lia))
        rw [Gr_iter] at e1
        have e2 : (2 : ℝ) ^ (N - 1) < 2 ^ (k * l + 5) := by
          rw [hG0] at hG
          rw [inv_le_iff_one_le_mul₀ (by positivity)] at hG
          have p1 : (0 : ℝ) < 2 ^ (N - 1) := by positivity
          have p2 : (0 : ℝ) < 2 ^ (k * l) := by positivity
          calc (2 : ℝ) ^ (N - 1) ≤ 2 ^ (N - 1) * (2 * Gr c 0 * 2 ^ (k * l)) :=
              le_mul_of_one_le_right p1.le hG
            _ = (2 ^ (N - 1) * Gr c 0) * (2 * 2 ^ (k * l)) := by ring
            _ < 16 * (2 * 2 ^ (k * l)) := by gcongr
            _ = _ := by rw [pow_add]; ring
        have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 e2
        lia
      gcongr; exact_mod_cast hNle
    · have hf' : (range fun j : ℕ => (f c)^[j + 1] 0).Finite := Set.finite_of_encard_le_coe hfin
      have ho : orb c = insert 0 (range fun j : ℕ => (f c)^[j + 1] 0) := by
        ext w; constructor
        · rintro ⟨j, rfl⟩
          cases j with
          | zero => exact .inl rfl
          | succ j => exact .inr ⟨j, rfl⟩
        · rintro (rfl | ⟨j, rfl⟩)
          exacts [⟨0, rfl⟩, ⟨j + 1, rfl⟩]
      have hof : (orb c).Finite := ho ▸ hf'.insert 0
      obtain ⟨h1, h2⟩ := hA.a c hof l z m h hm
      refine ⟨h1, fun hΔ => ⟨(h2 hΔ).1, (h2 hΔ).2.trans ?_⟩⟩
      have : (orb c).ncard ≤ 6 * (k * l) := by
        have e1 := Set.ncard_insert_le (0 : ℂ) (range fun j : ℕ => (f c)^[j + 1] 0)
        rw [← ho] at e1
        have e2 : (range fun j : ℕ => (f c)^[j + 1] 0).ncard ≤ k * l := by
          rw [← hf'.cast_ncard_eq] at hfin; exact_mod_cast hfin
        lia
      gcongr; exact_mod_cast this
  obtain ⟨h1, h2⟩ := key
  refine log_ge hd hk h1 ?_
  rcases lt_or_ge (Del m) εA with hΔ | hΔ
  · obtain ⟨p, h3⟩ := h2 hΔ
    rw [div_le_iff₀ p] at h3
    have h4 : 1 / (6 * CA) / k ≤ Del m := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have : (l : ℝ) * 1 ≤ l * (Del m * (6 * CA * k)) := by linarith
      exact le_of_mul_le_mul_left this hl0
    exact le_trans (by gcongr; exact min_le_right _ _) h4
  · refine le_trans ?_ hΔ
    rw [div_le_iff₀ hk0]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [min_le_left εA (1 / (6 * CA)), hA.pos]

/-- **Corollary A.7.** -/
theorem corollary_A_7 (hU : CuspUniformization) (hGB : GaussBonnet) : ∃ a : ℝ, 0 < a ∧
    ∀ (c : ℂ) (k l : ℕ) (z m : ℂ), ‖c‖ ≤ 3 → 1 ≤ k → m ≠ 0 → IsCycle c l z m →
      (((2 : ℝ) ^ (k * l))⁻¹ ≤ Gr c c ∨ (range fun j : ℕ => (f c)^[j + 1] 0).encard ≤ (k * l : ℕ)) →
      a / k ^ 2 ≤ Real.log ‖m‖ := by
  obtain ⟨εA, CA, hA⟩ := lemma_A_6 hU hGB
  exact ⟨aA εA CA, hA.a_pos, fun c k l z m hc hk hm h hyp => corollary_A_7' hA hc hk hm h hyp⟩

/-- If `0` is periodic, then it has at most as many positive images as its period. -/
lemma encard_le_of_eq {c : ℂ} {s t : ℕ} (hst : s < t) (h : (f c)^[s] 0 = (f c)^[t] 0) :
    (range fun j : ℕ => (f c)^[j + 1] 0).encard ≤ (t : ℕ) := by
  classical
  have hsub : (range fun j : ℕ => (f c)^[j + 1] 0) ⊆ ((Finset.Icc 1 t).image fun i => (f c)^[i]
      0 : Finset ℂ) := by
    rintro _ ⟨j, rfl⟩
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.lt_or_ge j t with hj | hj
      · simp only [Finset.coe_image, mem_image, Finset.coe_Icc]
        exact ⟨j + 1, ⟨by lia, by lia⟩, rfl⟩
      · have e : (f c)^[j + 1] 0 = (f c)^[(j - (t - s)) + 1] 0 := by
          have e1 : j + 1 = (j + 1 - t) + t := by lia
          have e2 : j - (t - s) + 1 = (j + 1 - t) + s := by lia
          rw [e1, Function.iterate_add_apply, ← h, ← Function.iterate_add_apply, e2]
        simp only [e]; exact ih _ (by lia)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (by simp)

/-- **Proposition A.8**, for every `c` for which `0` has period `p` (the center of any component).
-/
theorem proposition_A_8 (hU : CuspUniformization) (hGB : GaussBonnet) : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ (c : ℂ) (p : ℕ), 0 < p → Function.minimalPeriod (f c) 0 = p → ∀ z m : ℂ, IsCycle c p z m →
      (0 : ℂ) ∉ cyc c p z → ε₁ ≤ Real.log ‖m‖ := by
  obtain ⟨a, ha, h⟩ := corollary_A_7 hU hGB
  refine ⟨a, ha, fun c p hp hper z m hz h0 => ?_⟩
  have hfix : (f c)^[p] 0 = 0 := hper ▸ Function.iterate_minimalPeriod
  have hen : (range fun j : ℕ => (f c)^[j + 1] 0).encard ≤ (p : ℕ) := encard_le_of_eq hp (by
      rw [hfix]; rfl)
  have hcM : c ∈ M := by
    have h1 : (range fun j : ℕ => (f c)^[j + 1] 0).Finite := Set.finite_of_encard_le_coe hen
    refine (h1.insert 0).isBounded.subset ?_
    rintro _ ⟨j, rfl⟩
    cases j with
    | zero => exact .inl rfl
    | succ j => exact .inr ⟨j, rfl⟩
  have hc : ‖c‖ ≤ 2 := by simpa using M_subset hcM
  have := h c 1 p z m (by linarith) le_rfl (fun hm => h0 (hz.mult_eq_zero.1 hm))
      hz (.inr (by rwa [one_mul]))
  simpa using this

end

section

/-! ## Continuation of cycles -/

lemma contDiff_iter (n : ℕ) : ContDiff ℂ ⊤ fun u : ℂ × ℂ => (f u.1)^[n] u.2 := by
  induction n with
  | zero => simpa using contDiff_snd
  | succ n ih => simp_rw [Function.iterate_succ_apply', f]; exact (ih.pow 2).add contDiff_fst

/-- A root of `f^n(z) = z` with derivative `≠ 1` continues, and it is the only root nearby. -/
lemma exists_cont {c₀ z₀ d : ℂ} {n : ℕ} (hz : (f c₀)^[n] z₀ = z₀) (hd : HasDerivAt (f c₀)^[n]
    d z₀) (h1 : d ≠ 1) :
    ∃ γ : ℂ → ℂ, AnalyticAt ℂ γ c₀ ∧ γ c₀ = z₀ ∧ (∀ᶠ c in 𝓝 c₀, (f c)^[n] (γ c) = γ c) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (c₀, z₀), (f v.1)^[n] v.2 = v.2 → v.2 = γ v.1 := by
  set H : ℂ × ℂ → ℂ := fun u => (f u.1)^[n] u.2 - u.2
  have hH : ContDiff ℂ ⊤ H := (contDiff_iter n).sub contDiff_snd
  have hH' : ContDiffAt ℂ ⊤ H (c₀, z₀) := hH.contDiffAt
  have hd1 : HasDerivAt (fun z => H (c₀, z)) (d - 1) z₀ := hd.sub (hasDerivAt_id' _)
  have hd2 : HasFDerivAt (fun z => H (c₀, z)) (fderiv ℂ H (c₀, z₀) ∘L .inr ℂ ℂ ℂ) z₀ :=
    (hH.differentiable (by simp) _).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right c₀ z₀)
  have hinv : (fderiv ℂ H (c₀, z₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [hd2.unique hd1.hasFDerivAt]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (d - 1) (sub_ne_zero.2 h1)), ?_⟩
    ext; simp
  have e : H (c₀, z₀) = 0 := sub_eq_zero.2 hz
  refine ⟨hH'.implicitFunction (by simp) hinv, (hH'.contDiffAt_implicitFunction (by simp)
      hinv).analyticAt,
    hH'.implicitFunction_apply_self (by simp) hinv, ?_, ?_⟩
  · filter_upwards [hH'.eventually_apply_implicitFunction (by simp) hinv] with c' h
    rw [e] at h
    exact sub_eq_zero.1 h
  · filter_upwards [hH'.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with v h hv
    exact (h.1 (by rw [e]; exact sub_eq_zero.2 hv)).symm

variable {c z m : ℂ} {l : ℕ}

/-- The largest modulus on a cycle. -/
lemma IsCycle.exists_max (h : IsCycle c l z m) : ∃ R : ℝ, 0 ≤ R ∧ R ^ 2 ≤ R + ‖c‖ ∧ ∀ w ∈ cyc c l
    z, ‖w‖ ≤ R := by
  obtain ⟨w, hw, hmax⟩ := (cyc c l z).exists_max_image (fun w => ‖w‖) ⟨z, h.mem 0⟩
  refine ⟨‖w‖, norm_nonneg _, ?_, hmax⟩
  have h1 := hmax _ (h.maps hw)
  have h2 := norm_sub_le (f c w) c
  rw [f, add_sub_cancel_right, norm_pow] at h2
  rw [f] at h1; linarith

lemma IsCycle.norm_le (h : IsCycle c l z m) : ‖z‖ ≤ 1 + ‖c‖ := by
  obtain ⟨R, h0, h1, h2⟩ := h.exists_max
  refine (h2 z (h.mem 0)).trans ?_
  by_contra hcon; push Not at hcon
  nlinarith [norm_nonneg c]

/-- A cycle with multiplier `< 1` in modulus exists only for `c ∈ M` (Fatou; here from Lemma
A.6(b)). -/
lemma IsCycle.mem_M {εA CA : ℝ} (hA : A6 εA CA) (h : IsCycle c l z m) (hm : ‖m‖ < 1) : c ∈ M := by
  by_contra hcM
  rcases le_or_gt ‖c‖ 3 with hc | hc
  · obtain ⟨N, -, hN, hN'⟩ := exists_first (c := c) hcM
    exact absurd (hA.b c hc hcM N hN hN' l z m h).1 (not_lt.2 hm.le)
  · obtain ⟨R, h0, h1, h2⟩ := h.exists_max
    refine absurd hm (not_lt.2 ?_)
    rw [← h.mult, (iter_deriv c z l).deriv, norm_prod]
    have hj : ∀ j ∈ Finset.range l, (1 : ℝ) ≤ ‖2 * (f c)^[j] z‖ := fun j _ => by
      set w := (f c)^[j] z
      have e1 := h2 _ (h.maps (h.mem j))
      have e2 : ‖c‖ ≤ ‖f c w‖ + ‖w‖ ^ 2 := by
        have := norm_sub_le (f c w) (w ^ 2); rwa [f, add_sub_cancel_left, norm_pow] at this
      rw [norm_mul, Complex.norm_ofNat]
      by_contra hcon; push Not at hcon
      have e3 : ‖w‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg w]
      have e4 : ‖f c w‖ ≤ R := e1
      nlinarith
    exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb =>
        one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl hj

/-- Limits of cycles of period `n` with multiplier `μ`. -/
lemma limit_cycle {ψ : ℂ → ℂ} {μ₀ : ℂ} {n : ℕ} (hψ : ContinuousAt ψ μ₀)
    (h : ∃ᶠ μ in 𝓝[≠] μ₀, ∃ z, IsCycle (ψ μ) n z μ) : ∃ (ν ζ : ℕ → ℂ) (z : ℂ), Tendsto ν atTop
        (𝓝[≠] μ₀) ∧
      Tendsto ζ atTop (𝓝 z) ∧ (∀ k, IsCycle (ψ (ν k)) n (ζ k) (ν k)) ∧ (f (ψ μ₀))^[n] z = z ∧
      HasDerivAt (f (ψ μ₀))^[n] μ₀ z := by
  obtain ⟨ν, hν, hc⟩ := exists_seq_forall_of_frequently h
  choose ζ hζ using hc
  have hν' : Tendsto ν atTop (𝓝 μ₀) := hν.mono_right nhdsWithin_le_nhds
  have hψν : Tendsto (fun k => ψ (ν k)) atTop (𝓝 (ψ μ₀)) := hψ.tendsto.comp hν'
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ hψν).exists_norm_le
  obtain ⟨z, -, φ, hφ, hz⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ)) (r :=
      1 + B))
    (x := ζ) (fun k => by
      rw [mem_closedBall_zero_iff]
      have := (hζ k).norm_le; have := hB _ ⟨k, rfl⟩
      linarith)
  have hp : Tendsto (fun k => (ψ (ν (φ k)), ζ (φ k))) atTop (𝓝 (ψ μ₀, z)) :=
    (hψν.comp hφ.tendsto_atTop).prodMk_nhds hz
  have hit : ∀ j, Tendsto (fun k => (f (ψ (ν (φ k))))^[j] (ζ (φ k))) atTop (𝓝 ((f (ψ μ₀))^[j] z))
      := fun j =>
    ((contDiff_iter j).continuous.tendsto (ψ μ₀, z)).comp hp
  have hder : HasDerivAt (f (ψ μ₀))^[n] μ₀ z := by
    have h1 : Tendsto (fun k => ∏ j ∈ Finset.range n, 2 * (f (ψ (ν (φ k))))^[j] (ζ (φ k))) atTop
        (𝓝 (∏ j ∈ Finset.range n, 2 * (f (ψ μ₀))^[j] z)) :=
      tendsto_finsetProd _ fun j _ => (hit j).const_mul 2
    have h2 : Tendsto (fun k => ν (φ k)) atTop (𝓝 μ₀) := hν'.comp hφ.tendsto_atTop
    have h4 : ∀ k, ∏ j ∈ Finset.range n, 2 * (f (ψ (ν (φ k))))^[j] (ζ (φ k)) = ν (φ k) :=
        fun k => by
      have e1 := (iter_deriv (ψ (ν (φ k))) (ζ (φ k)) n).deriv
      have e2 := (hζ (φ k)).mult
      exact e1.symm.trans e2
    simp only [h4] at h1
    have h3 := tendsto_nhds_unique h1 h2
    have h5 := iter_deriv (ψ μ₀) z n
    rw [h3] at h5; exact h5
  refine ⟨ν ∘ φ, ζ ∘ φ, z, hν.comp hφ.tendsto_atTop, hz, fun k => hζ _, ?_, hder⟩
  refine tendsto_nhds_unique (hit n) (hz.congr fun k => ?_)
  exact ((hζ (φ k)).fix).symm

/-- Near `μ₀` there is a holomorphic point `w(μ)` on a cycle of exact period `n` with multiplier
`μ`. -/
def Good (ψ : ℂ → ℂ) (n : ℕ) (μ₀ : ℂ) : Prop :=
  ∃ w : ℂ → ℂ, AnalyticAt ℂ w μ₀ ∧ ∀ᶠ μ in 𝓝 μ₀, IsCycle (ψ μ) n (w μ) μ

lemma good_of_frequently {ψ : ℂ → ℂ} {μ₀ : ℂ} {n : ℕ} (hψ : AnalyticAt ℂ ψ μ₀) (h1 : μ₀ ≠ 1)
    (h : ∃ᶠ μ in 𝓝[≠] μ₀, ∃ z, IsCycle (ψ μ) n z μ) : Good ψ n μ₀ := by
  obtain ⟨ν, ζ, z, hν, hζ, hc, hz, hd⟩ := limit_cycle hψ.continuousAt h
  have hn : 0 < n := (hc 0).pos
  have hν' : Tendsto ν atTop (𝓝 μ₀) := hν.mono_right nhdsWithin_le_nhds
  have hψν : Tendsto (fun k => ψ (ν k)) atTop (𝓝 (ψ μ₀)) := hψ.continuousAt.tendsto.comp hν'
  obtain ⟨γ, hγ, hγ0, hγf, hγu⟩ := exists_cont hz hd h1
  have hw : AnalyticAt ℂ (fun μ => γ (ψ μ)) μ₀ := AnalyticAt.comp (g := γ) (f := ψ) hγ hψ
  have hp : Tendsto (fun k => (ψ (ν k), ζ k)) atTop (𝓝 (ψ μ₀, z)) := hψν.prodMk_nhds hζ
  have e1 : ∀ᶠ k in atTop, ζ k = γ (ψ (ν k)) := by
    filter_upwards [hp.eventually hγu] with k hk; exact hk (hc k).fix
  -- the period does not drop
  have hper : ∀ i, 0 < i → i < n → (f (ψ μ₀))^[i] z ≠ z := by
    intro i hi hin he
    have h2 : Tendsto (fun k => (ψ (ν k), (f (ψ (ν k)))^[i] (ζ k))) atTop (𝓝 (ψ μ₀, z)) := by
      refine hψν.prodMk_nhds ?_
      have := ((contDiff_iter i).continuous.tendsto (ψ μ₀, z)).comp hp
      simp only [he] at this; exact this
    obtain ⟨k, hk1, hk2⟩ := (e1.and (h2.eventually hγu)).exists
    have h3 := hk2 (by
      simp only [← Function.iterate_add_apply]; rw [add_comm, Function.iterate_add_apply,
          (hc k).fix])
    simp only [← hk1] at h3
    have h4 := (show Function.IsPeriodicPt (f (ψ (ν k))) i (ζ k) from h3).minimalPeriod_le hi
    rw [(hc k).per] at h4; lia
  have hit : ∀ j, AnalyticAt ℂ (fun μ => (f (ψ μ))^[j] (γ (ψ μ))) μ₀ := fun j => by
    have h2 : ContDiffAt ℂ ⊤ (fun μ => (f (ψ μ))^[j] (γ (ψ μ))) μ₀ :=
      ContDiffAt.comp (g := fun u : ℂ × ℂ => (f u.1)^[j] u.2) (f := fun μ => (ψ μ, γ (ψ μ))) μ₀
        (contDiff_iter j).contDiffAt (hψ.contDiffAt.prodMk hw.contDiffAt)
    exact h2.analyticAt
  have hg : AnalyticAt ℂ (fun μ => ∏ j ∈ Finset.range n, 2 * (f (ψ μ))^[j] (γ (ψ μ))) μ₀ :=
    Finset.analyticAt_fun_prod _ fun j _ => analyticAt_const.mul (hit j)
  have hg2 : ∀ᶠ μ in 𝓝 μ₀, ∏ j ∈ Finset.range n, 2 * (f (ψ μ))^[j] (γ (ψ μ)) = μ := by
    refine (hg.frequently_eq_iff_eventually_eq analyticAt_id).1 ?_
    refine hν.frequently (Eventually.frequently ?_)
    filter_upwards [e1] with k hk
    rw [← hk, ← (iter_deriv _ _ n).deriv]; exact (hc k).mult
  have hne : ∀ᶠ μ in 𝓝 μ₀, ∀ i ∈ Finset.Ioo 0 n, (f (ψ μ))^[i] (γ (ψ μ)) ≠ γ (ψ μ) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Finset.mem_Ioo] at hi
    have h2 := ((hit i).continuousAt.sub hw.continuousAt).eventually_ne (y := 0)
      (by simp only [Pi.sub_apply, hγ0]; exact sub_ne_zero.2 (hper i hi.1 hi.2))
    exact h2.mono fun _ => sub_ne_zero.1
  refine ⟨fun μ => γ (ψ μ), hw, ?_⟩
  filter_upwards [hg2, hne, hψ.continuousAt.eventually hγf] with μ h2 h3 h4
  refine ⟨hn, ?_, by rw [(iter_deriv _ _ n).deriv]; exact h2⟩
  have h5 : Function.IsPeriodicPt (f (ψ μ)) n (γ (ψ μ)) := h4
  have h6 := h5.minimalPeriod_pos hn
  have h7 := h5.minimalPeriod_le hn
  by_contra hcon
  exact h3 _ (Finset.mem_Ioo.2 ⟨h6, lt_of_le_of_ne h7 hcon⟩) Function.iterate_minimalPeriod

/-! ## Section 4 -/

/-- `ψ` is the multiplier chart of a satellite component or of the main cardioid, of period `n`.

* `chart`: [Jas26b, Theorem 2.1], NEW: `ψ_H` extends to `D(0, 1+κ)`; its injectivity on `𝔻` is
  ACCEPTED
  (Douady-Hubbard).
* `att`: ACCEPTED (Douady-Hubbard, the definition of the multiplier map): for `|μ| < 1` the
  polynomial with
  parameter `ψ μ` has a cycle of exact period `n` with multiplier `μ`.

The continuation of the cycle to `D(0, 1+κ) \ {1}`, Lemma 4.1(c), is proved below.
PROVED where used (`FinOrb.comp_cardioid`, `Delay.Chain.comp`); the labels give the origin. -/
structure Comp (κ : ℝ) (ψ : ℂ → ℂ) (n : ℕ) : Prop where
  chart : Chart.IsChart' κ ψ
  att : ∀ μ : ℂ, ‖μ‖ < 1 → ∃ z, IsCycle (ψ μ) n z μ

variable {κ : ℝ} {ψ : ℂ → ℂ} {n : ℕ}

lemma Comp.n_pos (h : Comp κ ψ n) : 0 < n := by
  obtain ⟨z, hz⟩ := h.att 0 (by simp); exact hz.pos

lemma Comp.analytic (h : Comp κ ψ n) {μ : ℂ} (hμ : ‖μ‖ < 1 + κ) : AnalyticAt ℂ ψ μ :=
  h.chart.diff.analyticAt (isOpen_ball.mem_nhds (by simpa using hμ))

/-- **Lemma 4.1(c)**: for every `μ ∈ D(0, 1+κ) \ {1}` there is a cycle of exact period `n` with
multiplier `μ`,
and it depends holomorphically on `μ` locally. (That `W` returns to itself as a set around `μ = 1`
is
Proposition A.9 and is not proved here.) -/
theorem Comp.continues (h : Comp κ ψ n) (hκ : 0 < κ) {μ : ℂ} (hμ : ‖μ‖ < 1 + κ) (h1 : μ ≠ 1)
    : Good ψ n μ := by
  have hopen : IsOpen {μ | Good ψ n μ} := by
    rw [isOpen_iff_mem_nhds]
    rintro μ ⟨w, hw, hc⟩
    filter_upwards [hw.eventually_analyticAt, hc.eventually_nhds] with ν h2 h3
    exact ⟨w, h2, h3⟩
  have hconn : IsPreconnected (ball (0 : ℂ) (1 + κ) \ (({1} : Finset ℂ) : Set ℂ)) :=
    (isConnected_ball_diff {1} (by linarith)).isPreconnected
  have h0 : Good ψ n 0 := by
    refine good_of_frequently (h.analytic (by simp; linarith)) (by simp) (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with μ hμ
    exact h.att μ (by simpa using hμ)
  refine hconn.subset_of_closure_inter_subset hopen ⟨0, ⟨by simp; linarith, by simp⟩, h0⟩ ?_
    (show μ ∈ _ from ⟨by simpa using hμ, by simpa using h1⟩)
  rintro μ ⟨hcl, hμ, hμ1⟩
  by_contra hng
  refine hng (good_of_frequently (h.analytic (by simpa using hμ)) (by simpa using hμ1) ?_)
  have h2 : ∃ᶠ ν in 𝓝 μ, Good ψ n ν := mem_closure_iff_frequently.1 hcl
  rw [frequently_nhdsWithin_iff]
  refine h2.mono fun ν hν => ⟨?_, fun he => hng (he ▸ hν)⟩
  obtain ⟨w, -, hw⟩ := hν
  exact ⟨w ν, hw.self_of_nhds⟩

/-- At `μ = 1` there is a cycle whose period `l` divides `n` and whose multiplier `m` satisfies
`m^{n/l} = 1`. -/
theorem Comp.root (h : Comp κ ψ n) (hκ : 0 < κ) : ∃ (l r : ℕ) (z m : ℂ), n = l * r ∧ m ^ r =
    1 ∧ ‖m‖ = 1 ∧
    IsCycle (ψ 1) l z m := by
  have hf : ∃ᶠ μ in 𝓝[≠] (1 : ℂ), ∃ z, IsCycle (ψ μ) n z μ := by
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hκ)] with μ h1 h2
    have h3 : ‖μ‖ < 1 + κ := by
      rw [mem_ball_iff_norm] at h2
      have := norm_add_le (μ - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
    obtain ⟨w, -, hw⟩ := h.continues hκ h3 h1
    exact ⟨w μ, hw.self_of_nhds⟩
  obtain ⟨-, -, z, -, -, -, hz, hd⟩ := limit_cycle (h.analytic (by simp; linarith)).continuousAt hf
  have hP : Function.IsPeriodicPt (f (ψ 1)) n z := hz
  obtain ⟨r, hr⟩ := hP.minimalPeriod_dvd
  have hl := hP.minimalPeriod_pos h.n_pos
  set l := Function.minimalPeriod (f (ψ 1)) z
  have hr0 : r ≠ 0 := by rintro rfl; have := h.n_pos; simp at hr; lia
  have hc : IsCycle (ψ 1) l z (deriv (f (ψ 1))^[l] z) := ⟨hl, rfl, rfl⟩
  have h2 : HasDerivAt ((f (ψ 1))^[l])^[r] (deriv (f (ψ 1))^[l] z ^ r) z :=
    (((differentiable_f (ψ 1)).iterate l) z).hasDerivAt.iterate _ hc.fix r
  rw [← Function.iterate_mul, ← hr] at h2
  have h3 := h2.unique hd
  exact ⟨l, r, z, _, hr, h3, norm_eq_one_of_pow_eq_one h3 hr0, hc⟩

/-- `|c| ≤ 3`. -/
lemma param_bound {εA CA : ℝ} (hA : A6 εA CA) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ e : ℝ,
    0 < e ∧ e ≤ κ / 2 ∧
    ∀ (ψ : ℂ → ℂ) (n : ℕ), Comp κ ψ n → ∀ μ : ℂ, ‖μ‖ < 1 + e → ‖ψ μ‖ ≤ 3 := by
  have hK : Chart.Koebe := fun _ hf hi _ hz => ⟨Koebe.growth hf hi hz, Koebe.distortion hf hi hz⟩
  obtain ⟨A, hA1, hAd⟩ := Chart.chart_deriv hK hκ
  obtain ⟨h0, h1⟩ := hκ
  have hA0 : 0 < A := by linarith
  refine ⟨min (κ / 2) (1 / (4 * A)), by positivity, min_le_left _ _, fun ψ n h μ hμ => ?_⟩
  have e0 : 0 < min (κ / 2) (1 / (4 * A)) := by positivity
  have e1 := min_le_left (κ / 2) (1 / (4 * A)); have e2 := min_le_right (κ / 2) (1 / (4 * A))
  set e := min (κ / 2) (1 / (4 * A))
  rcases h.chart with hc | rfl
  · have hM : ∀ μ : ℂ, ‖μ‖ < 1 → ‖ψ μ‖ ≤ 2 := fun μ hμ => by
      obtain ⟨z, hz⟩ := h.att μ hμ
      simpa using M_subset (hz.mem_M hA hμ)
    have hs : ‖deriv ψ 0‖ ≤ 4 := by
      have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (f := ψ) (C := 2)
          (half_pos one_pos)
        (DifferentiableOn.diffContOnCl_ball (U := ball 0 (1 + κ)) hc.diff
          (closedBall_subset_ball (by linarith)))
        fun w hw => hM w (by rw [mem_sphere_zero_iff_norm] at hw; rw [hw]; norm_num)
      norm_num at this ⊢; exact this
    have hx1 : ‖((1 + e : ℝ) : ℂ)⁻¹ * μ‖ < 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          inv_mul_lt_iff₀ (by linarith),
        mul_one]; exact hμ
    set x := ((1 + e : ℝ) : ℂ)⁻¹ * μ
    have hxμ : ‖μ - x‖ ≤ e := by
      have h3 : ((1 + e : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + e) ≠ 0)
      have : μ - x = e * x := by simp only [x]; field_simp; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg e0.le]
      exact mul_le_of_le_one_right e0.le hx1.le
    have h2 := Chart.incr_le h0 hc.diff (A := A * 4) (fun ν hν => ((hAd ψ hc ν hν).1).trans (by
        gcongr))
      (x := x) (y := μ) (by linarith) (by linarith)
    have h3 : A * 4 * ‖μ - x‖ ≤ 1 := by
      calc A * 4 * ‖μ - x‖ ≤ A * 4 * (1 / (4 * A)) := by gcongr; exact hxμ.trans e2
        _ = 1 := by field_simp
    have h4 := norm_add_le (ψ μ - ψ x) (ψ x)
    rw [sub_add_cancel] at h4
    linarith [hM x hx1]
  · have h2 : ‖μ‖ ≤ 2 := by linarith
    have h3 := norm_sub_le (μ / 2) (μ ^ 2 / 4)
    rw [norm_div, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat] at h3
    rw [Chart.cardioid]
    nlinarith [norm_nonneg μ]

/-- The constant `ε_F` of Lemma 4.1 with its properties. -/
structure F41 (κ εA CA εF : ℝ) : Prop where
  pos : 0 < εF
  le_a : εF ≤ aA εA CA
  le_κ : εF ≤ κ / 2
  bound : ∀ (ψ : ℂ → ℂ) (n : ℕ), Comp κ ψ n → ∀ μ : ℂ, ‖μ‖ < 1 + εF / 4 → ‖ψ μ‖ ≤ 3

lemma exists_F41 {εA CA : ℝ} (hA : A6 εA CA) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ εF,
    F41 κ εA CA εF := by
  obtain ⟨e, he, heκ, hb⟩ := param_bound hA hκ
  have ha := hA.a_pos
  refine ⟨min e (aA εA CA), by positivity, min_le_right _ _, (min_le_left _ _).trans heκ,
      fun ψ n h μ hμ => ?_⟩
  refine hb ψ n h μ (hμ.trans_le ?_)
  have := min_le_left e (aA εA CA); have : 0 < min e (aA εA CA) := by positivity
  linarith

/-- If `z_0, …, z_t` are not distinct then `0` has at most `t` positive images. -/
lemma encard_le_of_not_inj {t : ℕ} (h : ¬ InjOn (fun i : ℕ => (f c)^[i] 0) (Iic t)) :
    (range fun j : ℕ => (f c)^[j + 1] 0).encard ≤ (t : ℕ) := by
  simp only [InjOn, not_forall] at h
  obtain ⟨i, hi, j, hj, he, hij⟩ := h
  rw [mem_Iic] at hi hj
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact (encard_le_of_eq h1 he).trans (by exact_mod_cast hj)
  · exact (encard_le_of_eq h1 he.symm).trans (by exact_mod_cast hi)

/-- **Lemma 4.1(a),(b)** and the bound `|c| ≤ 3`, with explicit constants. -/
theorem lemma_4_1_ab {εA CA εF : ℝ} (hA : A6 εA CA) (hF : F41 κ εA CA εF) (hκ : 0 < κ)
    (h : Comp κ ψ n) {j : ℕ}
    (hj : 2 ≤ j) {μ : ℂ} (hμ : ‖μ‖ < 1 + εF / j ^ 2) : Gr (ψ μ) 0 < ((2 : ℝ) ^ (j * n))⁻¹ ∧
      (μ ≠ 0 → InjOn (fun i : ℕ => (f (ψ μ))^[i] 0) (Iic (j * n))) ∧ ‖ψ μ‖ ≤ 3 := by
  have hj2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hε := hF.pos
  have h4 : εF / j ^ 2 ≤ εF / 4 := by gcongr
  have hc : ‖ψ μ‖ ≤ 3 := hF.bound ψ n h μ (by linarith)
  -- both failures contradict Corollary A.7
  have key : μ ≠ 0 → ¬ (((2 : ℝ) ^ (j * n))⁻¹ ≤ Gr (ψ μ) 0 ∨ ¬ InjOn (fun i : ℕ => (f (ψ μ))^[i]
      0) (Iic (j * n))) := by
    intro h0 hfail
    have hyp : ((2 : ℝ) ^ (j * n))⁻¹ ≤ Gr (ψ μ) (ψ μ) ∨
        (range fun i : ℕ => (f (ψ μ))^[i + 1] 0).encard ≤ (j * n : ℕ) := by
      refine hfail.imp (fun h1 => ?_) encard_le_of_not_inj
      have : Gr (ψ μ) (ψ μ) = 2 * Gr (ψ μ) 0 := by rw [← Gr_f]; congr 1; simp [f]
      rw [this]; linarith [Gr_nonneg (ψ μ) 0]
    by_cases h1 : μ = 1
    · subst h1
      obtain ⟨l, r, z, m, hn, -, hm, hz⟩ := h.root hκ
      have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; have := h.n_pos; simp at hn; lia)
      have hk : j * n = (j * r) * l := by rw [hn]; ring
      have hk1 : 1 ≤ j * r := Nat.mul_pos (by lia) hr
      rw [hk] at hyp
      have h2 := corollary_A_7' hA hc hk1 (norm_pos_iff.1 (by rw [hm]; exact one_pos)) hz hyp
      rw [hm, Real.log_one] at h2
      have h3 : (0 : ℝ) < ((j * r : ℕ) : ℝ) := by exact_mod_cast hk1
      have := hA.a_pos
      exact absurd h2 (not_le.2 (by positivity))
    · obtain ⟨w, -, hw⟩ := h.continues hκ (μ := μ) (by linarith [hF.le_κ]) h1
      have h2 := corollary_A_7' hA hc (by lia) h0 hw.self_of_nhds hyp
      have h3 := Real.log_le_sub_one_of_pos (norm_pos_iff.2 h0)
      have h4 : εF / j ^ 2 ≤ aA εA CA / j ^ 2 := by gcongr; exact hF.le_a
      linarith
  refine ⟨?_, fun h0 => ?_, hc⟩
  · by_cases h0 : μ = 0
    · subst h0
      obtain ⟨z, hz⟩ := h.att 0 (by simp)
      rw [Gr_eq_zero ((cyc _ n z).finite_toSet.isBounded.subset (orb_subset hz rfl))]; positivity
    · exact not_le.1 fun h1 => key h0 (.inl h1)
  · by_contra h1; exact key h0 (.inr h1)

/-- `c_*` of Corollary 4.2. -/
noncomputable def cStar (εA CA εF : ℝ) : ℝ := min (min (εA / 2) (1 / (4 * CA))) (εF / 8)

/-- **Corollary 4.2(a)**, with the constant of the paper. `2 ≤ n` holds for satellite components. -/
theorem corollary_4_2_a {εA CA εF : ℝ} (hA : A6 εA CA) (hF : F41 κ εA CA εF) (hκ : 0 < κ)
    (h : Comp κ ψ n)
    (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N) {μ : ℂ} (hμ : (‖μ‖ < 1 ∧ μ ≠ 0) ∨ ‖μ - 1‖ ≤ cStar εA CA εF /
        N) :
    InjOn (fun i : ℕ => (f (ψ μ))^[i] 0) (Iic (N * n)) ∧ Gr (ψ μ) 0 < ((2 : ℝ) ^ (N * n))⁻¹ := by
  have hε := hF.pos
  have hC := hA.Cpos
  have hεA := hA.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have cs1 : cStar εA CA εF ≤ εA / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have cs2 : cStar εA CA εF ≤ 1 / (4 * CA) := (min_le_left _ _).trans (min_le_right _ _)
  have cs3 : cStar εA CA εF ≤ εF / 8 := min_le_right _ _
  have cs0 : 0 < cStar εA CA εF := by unfold cStar; positivity
  set cs := cStar εA CA εF
  have hcsN : cs / N ≤ cs := div_le_self cs0.le hN1
  rcases le_or_gt ‖μ‖ 1 with hμ1 | hμ1
  · -- Lemma 4.1 with `j = max 2 N`
    have h0 : μ ≠ 0 := by
      rcases hμ with hμ | hμ
      · exact hμ.2
      · rintro rfl
        rw [zero_sub, norm_neg, norm_one] at hμ
        linarith [hA.lt]
    have hj0 : (0 : ℝ) < ((max 2 N : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < max 2 N)
    obtain ⟨h1, h2, -⟩ := lemma_4_1_ab hA hF hκ h (j := max 2 N) (le_max_left _ _) (μ := μ)
      (by have : 0 < εF / ((max 2 N : ℕ) : ℝ) ^ 2 := by positivity
          linarith)
    have h3 : N * n ≤ max 2 N * n := Nat.mul_le_mul_right _ (le_max_right _ _)
    refine ⟨(h2 h0).mono (Iic_subset_Iic.2 h3), h1.trans_le ?_⟩
    gcongr; norm_num
  · have hμ' : ‖μ - 1‖ ≤ cs / N := hμ.resolve_left fun h1 => absurd h1.1 (not_lt.2 hμ1.le)
    have hμn : ‖μ‖ ≤ 1 + cs := by
      have := norm_add_le (μ - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
    have hμ2 : μ ≠ 1 := by rintro rfl; simp at hμ1
    have hc := hF.bound ψ n h μ (by linarith)
    obtain ⟨w, -, hw⟩ := h.continues hκ (μ := μ) (by linarith [hF.le_κ]) hμ2
    have hz := hw.self_of_nhds
    have h0 : μ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hΔ : Del μ < cs / N := by
      refine (Del_le μ le_rfl).trans_lt ?_
      have : 1 - (μ ^ 1)⁻¹ = (μ - 1) / μ := by rw [pow_one]; field_simp
      rw [this, norm_div, div_lt_iff₀ (by linarith)]
      have : 0 < cs / N := by positivity
      nlinarith
    have hΔ2 : Del μ < εA := by linarith
    -- `N' > 4 N n`
    have big : ∀ N' : ℕ, 0 < Del μ ∧ n / Del μ ≤ CA * N' → 4 * (N * n) < N' := by
      rintro N' ⟨p, hq⟩
      rw [div_le_iff₀ p] at hq
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h.n_pos
      have hN'0 : (0 : ℝ) < N' := by
        by_contra hcon
        have : (N' : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
        rw [this] at hq; linarith
      have e1 : CA * N' * Del μ < CA * N' * (1 / (4 * CA) / N) := by
        gcongr; exact hΔ.trans_le (by gcongr)
      have e2 : CA * N' * (1 / (4 * CA) / N) = N' / (4 * N) := by field_simp
      rw [e2] at e1
      have e3 := hq.trans_lt e1
      rw [lt_div_iff₀ (by positivity)] at e3
      have : ((4 * (N * n) : ℕ) : ℝ) < N' := by push_cast; linarith
      exact_mod_cast this
    have hNn : 2 ≤ N * n := by nlinarith
    constructor
    · by_contra hni
      have hen := encard_le_of_not_inj hni
      have hf' := Set.finite_of_encard_le_coe hen
      have ho : orb (ψ μ) ⊆ insert 0 (range fun j : ℕ => (f (ψ μ))^[j + 1] 0) := by
        rintro _ ⟨j, rfl⟩
        cases j with
        | zero => exact .inl rfl
        | succ j => exact .inr ⟨j, rfl⟩
      have hof : (orb (ψ μ)).Finite := (hf'.insert 0).subset ho
      have h1 := big _ ((hA.a _ hof n _ μ hz h0).2 hΔ2)
      have h2 := (Set.ncard_le_ncard ho (hf'.insert 0)).trans (Set.ncard_insert_le _ _)
      have h3 : (range fun j : ℕ => (f (ψ μ))^[j + 1] 0).ncard ≤ N * n := by
        rw [← hf'.cast_ncard_eq] at hen; exact_mod_cast hen
      lia
    · by_cases hb : Bornology.IsBounded (orb (ψ μ))
      · rw [Gr_eq_zero hb]; positivity
      · obtain ⟨N', h1, h2, h3⟩ := exists_first hb
        have h4 := big _ ((hA.b _ hc hb N' h2 h3 n _ μ hz).2 hΔ2)
        have h5 := Gr_lt_16 hc (h3 (N' - 1) (by lia))
        rw [Gr_iter] at h5
        have h6 : (2 : ℝ) ^ (N * n) * 16 ≤ 2 ^ (N' - 1) := by
          have : (2 : ℝ) ^ (N * n) * 16 = 2 ^ (N * n + 4) := by rw [pow_add]; norm_num
          rw [this]; exact pow_le_pow_right₀ (by norm_num) (by lia)
        have h7 := mul_le_mul_of_nonneg_right h6 (Gr_nonneg (ψ μ) 0)
        rw [← one_div, lt_div_iff₀ (by positivity)]
        linarith

/-- **Corollary 4.2(b)**, with the constant of the paper: for every cycle of exact period `n` with
multiplier `μ`. -/
theorem corollary_4_2_b {εA CA εF : ℝ} (hA : A6 εA CA) (hF : F41 κ εA CA εF) (hκ : 0 < κ)
    (h : Comp κ ψ n)
    (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N) {μ : ℂ} (hμ : (‖μ‖ < 1 ∧ μ ≠ 0) ∨ ‖μ - 1‖ ≤ cStar εA CA εF /
        N) {z : ℂ}
    (hz : IsCycle (ψ μ) n z μ) {l : ℕ} (hl : l ≤ (N - 1) * n) : (f (ψ μ))^[l] 0 ∉ cyc (ψ μ) n z :=
        by
  intro hmem
  obtain ⟨h1, -⟩ := corollary_4_2_a hA hF hκ h hn hN hμ
  have h2 := hz.fix_of_mem hmem
  rw [← Function.iterate_add_apply] at h2
  obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by lia⟩
  have h3 : n + l ≤ (N + 1) * n := by rw [Nat.add_sub_cancel] at hl; linarith
  have := h1 (mem_Iic.2 h3) (mem_Iic.2 (by lia)) h2
  lia

/-- **Section 4.** For the absolute constant `κ` of [Jas26b, Theorem 2.1] there are constants
`ε_F` and `c_*` such
that for every chart `ψ` as in `Comp`:

* `Lemma 4.1`: for `j ≥ 2` and `|μ| < 1 + ε_F/j²`: (a) `G_c(0) < 2^{-jn}`; (b) `z_0, …, z_{jn}`
  are distinct if
  `μ ≠ 0`; and `|c| ≤ 3`;
* `Lemma 4.1(c)`: for `μ ∈ D(0,1+κ) \ {1}` there is a cycle of exact period `n` and multiplier
  `μ`, locally
  holomorphic in `μ`; at `μ = 1` there is one of period `l ∣ n` with multiplier an `n/l`-th root
  of unity;
* `Corollary 4.2(a),(b)`, for satellite components (`2 ≤ n`);
* the form of Corollary 4.2(b) that is used in [Jas26b, Section 15]. -/
theorem section_4 (hU : CuspUniformization) (hGB : GaussBonnet) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ)
    (1 / 2)) :
    ∃ εF cs : ℝ, 0 < εF ∧ εF ≤ κ / 2 ∧ 0 < cs ∧ cs ≤ εF / 8 ∧ ∀ (ψ : ℂ → ℂ) (n : ℕ), Comp κ ψ n →
      (∀ (j : ℕ) (μ : ℂ), 2 ≤ j → ‖μ‖ < 1 + εF / j ^ 2 → Gr (ψ μ) 0 < ((2 : ℝ) ^ (j * n))⁻¹ ∧
        (μ ≠ 0 → InjOn (fun i : ℕ => (f (ψ μ))^[i] 0) (Iic (j * n))) ∧ ‖ψ μ‖ ≤ 3) ∧
      (∀ μ : ℂ, ‖μ‖ < 1 + κ → μ ≠ 1 → Good ψ n μ) ∧
      (∃ (l r : ℕ) (z m : ℂ), n = l * r ∧ m ^ r = 1 ∧ ‖m‖ = 1 ∧ IsCycle (ψ 1) l z m) ∧
      (2 ≤ n → ∀ (N : ℕ) (μ : ℂ), 1 ≤ N → ((‖μ‖ < 1 ∧ μ ≠ 0) ∨ ‖μ - 1‖ ≤ cs / N) →
        InjOn (fun i : ℕ => (f (ψ μ))^[i] 0) (Iic (N * n)) ∧ Gr (ψ μ) 0 < ((2 : ℝ) ^ (N * n))⁻¹ ∧
        ∀ z, IsCycle (ψ μ) n z μ → ∀ l ≤ (N - 1) * n, (f (ψ μ))^[l] 0 ∉ cyc (ψ μ) n z) ∧
      (2 ≤ n → ∀ cW : ℝ, 0 < cW → 2 * cW ≤ cs → ∀ (M : ℕ) (μ : ℂ), 0 < ‖μ - 1‖ → ‖μ - 1‖ < 2 * cW
          / (M + 3) →
        ∀ z, IsCycle (ψ μ) n z μ → ∀ l ≤ (M + 1) * n, ∀ i, (f (ψ μ))^[l] 0 ≠ (f (ψ μ))^[i] z) := by
  obtain ⟨εA, CA, hA⟩ := lemma_A_6 hU hGB
  obtain ⟨εF, hF⟩ := exists_F41 hA hκ
  have h0 := hκ.1
  refine ⟨εF, cStar εA CA εF, hF.pos, hF.le_κ, ?_, min_le_right _ _, fun ψ n h => ⟨?_, ?_, ?_, ?_,
      ?_⟩⟩
  · have := hA.pos; have := hA.Cpos; have := hF.pos; unfold cStar; positivity
  · exact fun j μ hj hμ => lemma_4_1_ab hA hF h0 h hj hμ
  · exact fun μ hμ h1 => h.continues h0 hμ h1
  · exact h.root h0
  · intro hn N μ hN hμ
    obtain ⟨h1, h2⟩ := corollary_4_2_a hA hF h0 h hn hN hμ
    exact ⟨h1, h2, fun z hz l hl => corollary_4_2_b hA hF h0 h hn hN hμ hz hl⟩
  · intro hn cW hcW hcs M μ _ hμ z hz l hl i he
    refine corollary_4_2_b hA hF h0 h hn (N := M + 2) (by lia) (.inr ?_) hz (l := l)
        (by simpa using hl) ?_
    · refine hμ.le.trans ?_
      push_cast
      have := hA.pos; have := hA.Cpos; have := hF.pos
      have : 0 ≤ cStar εA CA εF := by unfold cStar; positivity
      gcongr; norm_num
    · rw [he]; exact hz.mem i

/-! ## Instances -/

/-- The main cardioid satisfies `Comp`. -/
lemma comp_cardioid (κ : ℝ) : Comp κ Chart.cardioid 1 := by
  refine ⟨.inr rfl, fun μ _ => ⟨μ / 2, one_pos, ?_, ?_⟩⟩
  · rw [Function.minimalPeriod_eq_one_iff_isFixedPt]
    simp only [Function.IsFixedPt, f, Chart.cardioid]; ring
  · rw [Function.iterate_one, (hasDerivAt_f _ _).deriv]; ring

end

section

/-- **Corollary 4.2(b)** in the notation of `Near.Cyc.free` of `MLC/NearRoot.lean`: `c = ψ(1 +
e^s)`,
`Λ = log(2 cW)`, and the points `w i` of the cycle `W` are labelled by `ℤ`. -/
theorem free_labelled (hU : CuspUniformization) (hGB : GaussBonnet) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ)
    (1 / 2)) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ (ψ : ℂ → ℂ) (n : ℕ), Comp κ ψ n → 2 ≤ n → ∀ cW : ℝ, 0 < cW → 2 * cW ≤ cs →
      ∀ (w : ℤ → ℂ → ℂ) (s : ℂ), (∀ i, w (i + n) s = w i s) → (∀ i, f (ψ (1 + exp s)) (w i s) =
          w (i + 1) s) →
      (∀ i, HasDerivAt ((f (ψ (1 + exp s)))^[n]) (1 + exp s) (w i s)) →
      (∀ i j : ℤ, ¬ (n : ℤ) ∣ j - i → w j s ≠ w i s) →
      ∀ M : ℕ, s.re < Real.log (2 * cW) - Real.log (M + 3) →
      ∀ l ≤ (M + 1) * n, ∀ i, (f (ψ (1 + exp s)))^[l] 0 ≠ w i s := by
  obtain ⟨_, cs, -, -, hcs, -, h⟩ := section_4 hU hGB hκ
  refine ⟨cs, hcs, fun ψ n hψ hn cW hcW hcW2 w s hper hdyn hmult hne M hs l hl i he => ?_⟩
  set c := ψ (1 + exp s)
  have hit : ∀ j : ℕ, (f c)^[j] (w i s) = w (i + j) s := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, hdyn]; push_cast; rw [add_assoc]
  have hz : IsCycle c n (w i s) (1 + exp s) := by
    refine ⟨by lia, ?_, (hmult i).deriv⟩
    have h1 : Function.IsPeriodicPt (f c) n (w i s) := by
      change (f c)^[n] (w i s) = w i s; rw [hit, hper]
    have h2 := h1.minimalPeriod_pos (by lia)
    have h3 := h1.minimalPeriod_le (by lia)
    by_contra hcon
    have h4 := Function.iterate_minimalPeriod (f := f c) (x := w i s)
    rw [hit] at h4
    refine hne i _ (fun hd => ?_) h4
    rw [add_sub_cancel_left] at hd
    have := Nat.le_of_dvd h2 (Int.natCast_dvd_natCast.1 hd)
    lia
  have hexp : ‖(1 + exp s) - 1‖ = Real.exp s.re := by rw [add_sub_cancel_left, norm_exp]
  refine (h ψ n hψ).2.2.2.2 hn cW hcW hcW2 M (1 + exp s) (by rw [hexp]; positivity)
      ?_ _ hz l hl 0 (by simpa using he)
  rw [hexp]
  have h0 : (0 : ℝ) < M + 3 := by positivity
  rw [← Real.log_div (by positivity) h0.ne'] at hs
  exact (Real.lt_log_iff_exp_lt (by positivity)).1 hs

end

end MLC.FinOrb
