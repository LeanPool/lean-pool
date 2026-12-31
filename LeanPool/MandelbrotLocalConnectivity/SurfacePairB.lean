/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfacePairA
public import LeanPool.MandelbrotLocalConnectivity.SurfaceSameC

/-! # The circles of height `t` in the annular covers at time `m` ([Jas26a, Sections 3.2, 4])

`Q Y : S (h i) → U_N \ A` is the annular cover at the disk `Y` for the full set `A`, `G : S h' →
U_N \ A_m` the one at time `m` (`TCov`, for the structure pulled back by `F^[n]`). The inclusion
lifts to `X : S (h i) → S h'`
(`Low`), which is holomorphic, and `Im X / h' ≤ Im z / h i` (`LowMap.bound`): the circle `Im z =
t` has height at most `h' t / h i` in the cover at time `m`. -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open AlignM (OHomV OTriv OPath OHtp Beg)
open AlignActual (Hole Ct fin zend run runs nruns)

/-! ## 34. Holomorphic lifts of strips -/

/--
A continuous `X` with `q ∘ X = P`, `q` holomorphic and `P` a local isomorphism, is holomorphic.
-/
lemma holo_of_comp {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') {X q P : ℂ → ℂ}
    (hX : ContinuousOn X Ω) (hm : MapsTo X Ω Ω') (hq : DifferentiableOn ℂ q Ω')
    (hP : DifferentiableOn ℂ P Ω) (hP' : ∀ z ∈ Ω, deriv P z ≠ 0)
    (he : ∀ z ∈ Ω, q (X z) = P z) : DifferentiableOn ℂ X Ω :=
  by
  intro z₀ hz₀
  have hXc : ContinuousAt X z₀ :=
    hX.continuousAt
      (hΩ.mem_nhds hz₀)
        -- `P` is injective near `z₀`
  have hs :=
    (hP.analyticAt (hΩ.mem_nhds hz₀)).hasStrictDerivAt.hasStrictFDerivAt_equiv (hP' z₀ hz₀)
  have hinj : ∀ᶠ z in 𝓝 z₀, P z = P z₀ → z = z₀ :=
    by
    have h1 :=
      (hs.toOpenPartialHomeomorph P).open_source.mem_nhds
        hs.mem_toOpenPartialHomeomorph_source
    filter_upwards [h1] with z hz h2 using
      (hs.toOpenPartialHomeomorph P).injOn hz hs.mem_toOpenPartialHomeomorph_source h2
  have hw : X z₀ ∈ Ω' := hm hz₀
  have ha : AnalyticAt ℂ (deriv q) (X z₀) := (hq.analyticAt (hΩ'.mem_nhds hw)).deriv
  have hne : ∀ᶠ w in 𝓝[≠] X z₀, deriv q w ≠ 0 :=
    by
    refine ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 => ?_
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (hΩ'.mem_nhds hw))
    have h2 : ∀ᶠ z in 𝓝 z₀, z = z₀ :=
      by
      filter_upwards [hinj, hXc.eventually_mem (ball_mem_nhds _ hr), hΩ.mem_nhds hz₀] with z
        k1 k2 k3
      refine k1 ?_
      rw [← he z k3, ← he z₀ hz₀]
      exact
        isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
          (hq.mono fun w hw => (h1 w hw).2) (fun w hw => (h1 w hw).1) k2 (mem_ball_self hr)
    obtain ⟨z, k1, k2⟩ :=
      ((h2.filter_mono (nhdsWithin_le_nhds (s := { z₀ }ᶜ))).and self_mem_nhdsWithin).exists
    exact k2 k1
  refine
    (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        hXc).differentiableAt.differentiableWithinAt
  rw [eventually_nhdsWithin_iff] at hne ⊢
  filter_upwards [hinj, hXc.eventually hne, hΩ.mem_nhds hz₀] with z k1 k2 k3 k4
  have h3 : deriv q (X z) ≠ 0 :=
    k2 fun h => k4 (k1 (by rw [← he z k3, ← he z₀ hz₀, show X z = X z₀ from h]))
  have h4 : ∀ᶠ x in 𝓝 z, deriv q (X x) ≠ 0 ∧ x ∈ Ω :=
    ((((hq.analyticAt (hΩ'.mem_nhds (hm k3))).deriv.continuousAt).comp
              (hX.continuousAt (hΩ.mem_nhds k3))).eventually_ne
          h3).and
      (hΩ.mem_nhds k3)
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have h6 : DifferentiableOn ℂ X (ball z r) :=
    Harnack.differentiableOn_of_lift isOpen_ball (hP.mono fun x hx => (h5 x hx).2)
      (hX.mono fun x hx => (h5 x hx).2) (fun x hx => he x (h5 x hx).2) fun x hx =>
      ⟨_, (h5 x hx).1, (hq.analyticAt (hΩ'.mem_nhds (hm (h5 x hx).2))).hasStrictDerivAt⟩
  exact h6.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))

/-- **The maximum principle for maps of strips** that are low at the lower end. -/
theorem strip_bound {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {X : ℂ → ℂ}
    (hX : DifferentiableOn ℂ X (S h)) (hm : MapsTo X (S h) (S h'))
    (hl : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (X z).im < ε) {z : ℂ} (hz : z ∈ S h) :
    (X z).im / h' ≤ z.im / h :=
  by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨δ, hδ, h1⟩ := hl (e * h') (by positivity)
  set a := min z.im (δ / 2) with ha
  set b := max ((z.im + h) / 2) (h - h * e) with hb
  have a0 : 0 < a := lt_min hz.1 (by linarith)
  have az : a ≤ z.im := min_le_left _ _
  have aδ : a < δ := (min_le_right _ _).trans_lt (by linarith)
  have zb : z.im < b := lt_of_lt_of_le (by linarith [hz.2]) (le_max_left _ _)
  have bh : b < h := max_lt (by linarith [hz.2]) (by nlinarith)
  have be : 1 - b / h ≤ e :=
    by
    have : (h - h * e) / h ≤ b / h := by gcongr; exact le_max_right _ _
    rw [sub_div, div_self hh.ne', mul_div_cancel_left₀ _ hh.ne'] at this; linarith
  let f : ℂ → ℂ := fun z => cexp (-I * (X z / h' - z / h))
  have hn : ∀ z, ‖f z‖ = rexp ((X z).im / h' - z.im / h) := fun z =>
    by
    have h2 : (-I * (X z / h' - z / h)).re = (X z).im / h' - z.im / h := by
      rw [neg_mul, neg_re, I_mul_re, neg_neg, sub_im, div_ofReal_im, div_ofReal_im]
    simp only [f]; rw [norm_exp, h2]
  have hsub : closure (im ⁻¹' Ioo a b) ⊆ S h :=
    by
    rw [closure_preimage_im, closure_Ioo (by linarith : a ≠ b)]
    exact fun w hw => ⟨a0.trans_le hw.1, hw.2.trans_lt bh⟩
  have hf : DiffContOnCl ℂ f (im ⁻¹' Ioo a b) :=
    by
    refine DifferentiableOn.diffContOnCl (DifferentiableOn.mono ?_ hsub)
    exact (((hX.div_const _).sub (differentiableOn_id.div_const _)).const_mul _).cexp
  have h3 :=
    PhragmenLindelof.horizontal_strip (C := rexp e) (z := z) hf
      ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩ (fun w hw => ?_) (fun w hw => ?_) az
      zb.le
  · rw [hn, Real.exp_le_exp] at h3; linarith
  · refine Asymptotics.IsBigO.of_bound (rexp 1) (Eventually.filter_mono inf_le_right ?_)
    filter_upwards [mem_principal_self _] with w hw
    have hw' := hsub (subset_closure hw)
    rw [hn, zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp]
    have h4 : (X w).im / h' ≤ 1 := (div_le_one hh').2 (hm hw').2.le
    have h5 : 0 ≤ w.im / h := div_nonneg hw'.1.le hh.le
    linarith
  · have hw' : w ∈ S h := ⟨by rw [hw]; exact a0, by rw [hw]; linarith⟩
    rw [hn, Real.exp_le_exp]
    have h4 : (X w).im / h' ≤ e := (div_le_iff₀ hh').2 (h1 w hw' (by rw [hw]; exact aδ)).le
    have h5 : 0 ≤ w.im / h := div_nonneg hw'.1.le hh.le
    linarith
  · have hw' : w ∈ S h := ⟨by rw [hw]; linarith, by rw [hw]; exact bh⟩
    rw [hn, Real.exp_le_exp, hw]
    have h4 : (X w).im / h' ≤ 1 := (div_le_one hh').2 (hm hw').2.le
    linarith

/-! ## 35. The covers at time `m` -/

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/--
**The annular cover of `U_N \ A_m` at the hole in the disk `Y`**, for the structure pulled back by
`F^[n]`.
-/
structure TCov (R : Frame F x₀ K n) (U : Set ℂ) (m : ℕ) (Y : R.Disk) (G : ℂ → ℂ) (h' : ℝ) :
    Prop extends ACov (F^[n] ⁻¹' U) (Tn F K m) (Y.val.2 ∩ Tn F K m) G h' where
  hol : DifferentiableOn ℂ (fun z => F^[n] (G z)) (S h')

/--
the lift `X` of the inclusion `U_N \ A ⊂ U_N \ A_m` to the annular covers at `Y`, low at the lower
end
-/
structure LowMap (Q : ℂ → ℂ) (r : ℝ) (G : ℂ → ℂ) (h' : ℝ) (X : ℂ → ℂ) : Prop extends
    Chg Q r G h' X where
  low : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S r, z.im < δ → (X z).im < ε

variable {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (T : Strips R U h P)
  (H : Fine R hn U h P t₀ η t) (Cv : Covers R h P t₀)

omit [NeZero p] in
lemma hole_sub {m : ℕ} (hm : m ≤ n) {Y : R.Disk} (hY : Y ∈ Ct R m) :
    Y.val.2 ∩ Tn F K n ⊆ Y.val.2 ∩ Tn F K m := fun z hz =>
  ⟨hz.1, by rw [← Hole_Ct R hm]; exact ⟨hz.2, mem_iUnion₂.2 ⟨Y, hY, hz.1⟩⟩⟩

include T H

omit [NeZero p] H in
lemma Q_maps {m : ℕ} (hm : m ≤ n) (Y : R.Disk) :
    MapsTo (Cv.Q Y) (S (h Y.val.1)) (F^[n] ⁻¹' U \ Tn F K m) := fun z hz =>
  by
  obtain ⟨h1, -⟩ := (T.cov Y.val.1).cover
  have h2 := h1 hz
  rw [← Cv.g_Q Y z hz] at h2
  exact ⟨h2.1, fun h3 => h2.2 (Tn_mono R hm h3)⟩

variable {m : ℕ} (hm : m ≤ n) {Y : R.Disk} (hY : Y ∈ Ct R m) {G : ℂ → ℂ} {h' : ℝ}
  (C : TCov R U m Y G h')
include hm hY C

omit [NeZero p] in
/-- **The inclusion lifts to the annular covers at `Y`.** -/
theorem exists_lowMap : ∃ X, LowMap (Cv.Q Y) (h Y.val.1) G h' X := by
  classical
  have hp := C.pos
  obtain ⟨t1, t2, t3⟩ := two_t H
  have QL : ∀ O, IsOpen O → Y.val.2 ∩ Tn F K m ⊆ O → ∃ ε > 0, ε ≤ 2 * t ∧ ∀ z ∈ S ε, Cv.Q Y z ∈ O :=
      fun O hO hB => by
    obtain ⟨ε, h1, h2⟩ := Q_low T H Cv hO ((hole_sub hm hY).trans hB)
    exact ⟨min ε (2 * t), lt_min h1 t1, min_le_right _ _, fun z hz => h2 z ⟨hz.1,
        hz.2.trans_le (min_le_right _ _)⟩ (hz.2.trans_le (min_le_left _ _))⟩
  have hs : ∀ {ε : ℝ}, ε ≤ 2 * t → S ε ⊆ S (h Y.val.1) := fun h => S_mono (h.trans (t3 _).le)
  obtain ⟨O, o1, o2, o3⟩ := C.gap (r₀ := h' / 2) (r := h' / 2) (by linarith) (by linarith)
  obtain ⟨O', o1', o2', o3'⟩ := C.onto (h' / 2) (by linarith)
  obtain ⟨ε, e1, e2, e3⟩ := QL (O ∩ O') (o1.inter o1') (subset_inter (inter_subset_right.trans o2)
      o2')
  have hz₀ : ((ε / 2 : ℝ) : ℂ) * I ∈ S ε := by constructor <;> simp <;> linarith
  obtain ⟨w, w1, w2, w3⟩ := o3' _ (e3 _ hz₀).2 (Q_maps T Cv hm Y (hs e2 hz₀))
  have : ContractibleSpace (S (h Y.val.1)) := (Strips.convex_S _).contractibleSpace ⟨_, hs e2 hz₀⟩
  have : LocallyPathConnectedSpace (S (h Y.val.1)) := (isOpen_S _).locallyPathConnectedSpace
  obtain ⟨g, g1, g2, g3, g4⟩ := C.lift_sc (f := fun u : S (h Y.val.1) => Cv.Q Y u) (Cv.cont
      Y).domRestrict (fun u => Q_maps T Cv hm Y u.property) ⟨_, hs e2 hz₀⟩ w1 w3
  have e : ∀ u (hu : u ∈ S (h Y.val.1)), (if hu : u ∈ S (h Y.val.1) then g ⟨u, hu⟩ else 0) = g ⟨u,
      hu⟩
      := fun u hu => dite_eq_left hu
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun u => if hu : u ∈ S (h Y.val.1) then g ⟨u, hu⟩ else 0 := ⟨_,
      rfl⟩
  have x1 : Chg (Cv.Q Y) (h Y.val.1) G h' X := by
    rw [hX]
    refine ⟨?_, fun u hu => ?_, fun u hu => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]; exact g1.congr fun u => (e u u.property).symm
    · rw [e u hu]; exact g2 _
    · rw [e u hu]; exact g3 _
  have x2 : X (((ε / 2 : ℝ) : ℂ) * I) = w := by rw [hX]; exact (e _ (hs e2 hz₀)).trans g4
  -- `X` is low on `S ε`
  have x3 : ∀ z ∈ S ε, (X z).im < h' / 2 := by
    refine (low_or_high (Strips.convex_S ε).isPreconnected (x1.cont.mono (hs e2))
        le_rfl fun z hz => o3 _ (x1.maps (hs e2 hz)) (by rw [x1.eq z (hs e2 hz)]; exact (e3 z
        hz).1)).resolve_right fun h1 => ?_
    have := h1 _ hz₀; rw [x2] at this; linarith
  refine ⟨X, x1, fun ε' hε' => ?_⟩
  obtain ⟨O₂, q1, q2, q3⟩ := C.gap (r₀ := min ε' (h' / 2)) (r := h' / 2) (lt_min hε' (by
      linarith)) (by linarith)
  obtain ⟨ε₂, k1, k2, k3⟩ := QL O₂ q1 (inter_subset_right.trans q2)
  have hs' : S (min ε ε₂) ⊆ S (h Y.val.1) := hs ((min_le_left _ _).trans e2)
  have hz₁ : ((min ε ε₂ / 2 : ℝ) : ℂ) * I ∈ S (min ε ε₂) := by have := lt_min e1 k1; constructor
      <;> simp [-lt_min_iff, -min_lt_iff] <;> linarith
  refine ⟨min ε ε₂, lt_min e1 k1, fun z hz hd => ?_⟩
  rcases low_or_high (Strips.convex_S (min ε ε₂)).isPreconnected (x1.cont.mono
      hs') (min_le_right _ _) (fun z hz => q3 _ (x1.maps (hs' hz))
      (by rw [x1.eq z (hs' hz)]; exact k3 z (S_mono (min_le_right _ _) hz))) with h1 | h1
  · exact (h1 z ⟨hz.1, hd⟩).trans_le (min_le_left _ _)
  · exact absurd (h1 _ hz₁) (not_lt.2 (x3 _ (S_mono (min_le_left _ _) hz₁)).le)

omit [NeZero p] H hm hY in
/-- `X` is holomorphic -/
theorem LowMap.holo {X : ℂ → ℂ} (L : LowMap (Cv.Q Y) (h Y.val.1) G h' X) :
    DifferentiableOn ℂ X (S (h Y.val.1)) :=
  holo_of_comp (isOpen_S _) (isOpen_S _) L.cont L.maps C.hol (T.cov Y.val.1).holo
    (fun _ hz => T.P_deriv _ hz) fun z hz => by rw [L.eq z hz, Cv.g_Q Y z hz]

omit [NeZero p] H hm hY in
/-- **The circles of height `t`, seen in the cover at time `m`**: `Im X / h' ≤ Im z / h i`.
-/
theorem LowMap.bound {X : ℂ → ℂ} (L : LowMap (Cv.Q Y) (h Y.val.1) G h' X) {z : ℂ}
    (hz : z ∈ S (h Y.val.1)) : (X z).im / h' ≤ z.im / h Y.val.1 :=
  strip_bound (T.cov _).pos C.pos (L.holo T Cv C) L.maps L.low hz

end MLC.Surf
