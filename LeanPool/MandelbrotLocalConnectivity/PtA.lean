/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArmLoop
public import LeanPool.MandelbrotLocalConnectivity.Chart
public import LeanPool.MandelbrotLocalConnectivity.CoverB

/-! # One bush: the disk

Package B1 of `notes-review/PartB-blueprint.md`: the hyperbolic distance `ArmLoop.dd` of the unit
disk, segments, contraction on convex sets, the
strip `S h` as a model of the disk. Nothing here knows about dynamics.

* `lipConv`: a self-map that contracts by `θ` at each point of a convex set is `θ`-Lipschitz there;
* `halfConv`: the upper half of the strip is convex;
* `omit_pt`: a self-map that omits a point at distance `≤ C` contracts by `θ(C) < 1`;
* `mid`: a point of the strip that `z ↦ z + 1` moves by `≤ C` is within `C'` of the middle line
  (`mid_sin`: the bound for its height);
* `step`: points of the middle line at horizontal distance `x` have hyperbolic distance `π x / h`;
* `cycL`: the lines of a cycle are at bounded distance from `0`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts

noncomputable section
namespace MLC.Pt

/-! ## 1. Definitions -/

/-- the hyperbolic segment from `a` to `b` -/
def seg (a b : ℂ) : Set ℂ := {u | ‖u‖ < 1 ∧ dd a u + dd u b = dd a b}
/-- hyperbolically convex -/
def HConv (C : Set ℂ) : Prop := C ⊆ ball 0 1 ∧ ∀ a ∈ C, ∀ b ∈ C, seg a b ⊆ C
/-- the hyperbolic derivative of `G` at `u` is `≤ θ` -/
def Ctr (G : ℂ → ℂ) (θ : ℝ) (u : ℂ) : Prop := (1 - ‖u‖ ^ 2) * ‖deriv G u‖ ≤ θ * (1 - ‖G u‖ ^ 2)
/-- a holomorphic self-map of the disk -/
def Self (G : ℂ → ℂ) : Prop := DifferentiableOn ℂ G (ball 0 1) ∧ MapsTo G (ball 0 1) (ball 0 1)
/-- a uniformization of the strip by the disk -/
def Sb (h : ℝ) (q : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ q (S h) ∧ InjOn q (S h) ∧ q '' S h = ball 0 1

lemma Self.lt {G : ℂ → ℂ} (hG : Self G) {u : ℂ} (hu : ‖u‖ < 1) : ‖G u‖ < 1 :=
  mem_ball1.1 (hG.2 (mem_ball1.2 hu))
lemma Self.comp {G F : ℂ → ℂ} (hG : Self G) (hF : Self F) : Self fun u => G (F u) :=
  ⟨hG.1.comp hF.1 hF.2, hG.2.comp hF.2⟩
lemma Self.at {G : ℂ → ℂ} (hG : Self G) {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ G u :=
  hG.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hu))
lemma self_mob {a : ℂ} (ha : ‖a‖ < 1) : Self (mob a) := ⟨differentiableOn_mob ha, mapsTo_mob ha⟩
lemma Self.dd {G : ℂ → ℂ} (hG : Self G) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ArmLoop.dd (G u) (G v) ≤ ArmLoop.dd u v :=
  dd_map hG.1 hG.2 hu hv

/-- Schwarz-Pick for the derivative -/
lemma Self.pick {G : ℂ → ℂ} (hG : Self G) {u : ℂ} (hu : ‖u‖ < 1) :
    (1 - ‖u‖ ^ 2) * ‖deriv G u‖ ≤ 1 - ‖G u‖ ^ 2 :=
  by
  have h := norm_deriv_pick hG.1 hG.2 hu
  rw [div_le_div_iff₀ (Pick.pos (hG.lt hu)) (Pick.pos hu)] at h; linarith

/-- contraction is kept by a self-map in front -/
lemma Ctr.pre {G A : ℂ → ℂ} {θ : ℝ} {x : ℂ} (hG : Self G) (hA : Self A) (hx : ‖x‖ < 1)
    (h : Ctr G θ (A x)) : Ctr (fun u => G (A u)) θ x :=
  by
  have e : deriv (fun u => G (A u)) x = deriv G (A x) * deriv A x :=
    ((hG.at (hA.lt hx)).hasDerivAt.comp x (hA.at hx).hasDerivAt).deriv
  unfold Ctr at *; rw [e, norm_mul]
  calc
    _ = ((1 - ‖x‖ ^ 2) * ‖deriv A x‖) * ‖deriv G (A x)‖ := by ring
    _ ≤ (1 - ‖A x‖ ^ 2) * ‖deriv G (A x)‖ := by gcongr; exact hA.pick hx
    _ ≤ _ := h

/-- contraction is kept by a self-map behind -/
lemma Ctr.post {G B : ℂ → ℂ} {θ : ℝ} {x : ℂ} (h0 : 0 ≤ θ) (hG : Self G) (hB : Self B)
    (hx : ‖x‖ < 1) (h : Ctr G θ x) : Ctr (fun u => B (G u)) θ x :=
  by
  have e : deriv (fun u => B (G u)) x = deriv B (G x) * deriv G x :=
    ((hB.at (hG.lt hx)).hasDerivAt.comp x (hG.at hx).hasDerivAt).deriv
  unfold Ctr at *; rw [e, norm_mul]
  calc
    _ = ((1 - ‖x‖ ^ 2) * ‖deriv G x‖) * ‖deriv B (G x)‖ := by ring
    _ ≤ (θ * (1 - ‖G x‖ ^ 2)) * ‖deriv B (G x)‖ := by gcongr
    _ = θ * ((1 - ‖G x‖ ^ 2) * ‖deriv B (G x)‖) := by ring
    _ ≤ _ := by gcongr; exact hB.pick (hG.lt hx)

/-! ## 2. Segments -/

lemma norm_neg_lt {a : ℂ} (ha : ‖a‖ < 1) : ‖-a‖ < 1 := by rwa [norm_neg]

lemma smul_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℂ} (hv : ‖v‖ < 1) : ‖(t : ℂ) * v‖ < 1 := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg v]

lemma dd_ray {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℂ} (hv : ‖v‖ < 1) :
    dd 0 (t * v) + dd (t * v) v = dd 0 v :=
  by
  have e1 : pd 0 (t * v) = pd 0 ((t * ‖v‖ : ℝ) : ℂ) := by simp [pd_zero]
  have e2 : pd (t * v) v = pd ((t * ‖v‖ : ℝ) : ℂ) (‖v‖ : ℝ) :=
    by
    have h1 : conj ((t : ℂ) * v) * v = conj (((t * ‖v‖ : ℝ)) : ℂ) * (‖v‖ : ℝ) := by
      rw [map_mul, conj_ofReal, conj_ofReal, mul_assoc, conj_mul']; push_cast; ring
    have h2 : ‖(t : ℂ) * v - v‖ = ‖((t * ‖v‖ : ℝ) : ℂ) - (‖v‖ : ℝ)‖ := by
      rw [show (t : ℂ) * v - v = (t - 1) * v by ring,
        show ((t * ‖v‖ : ℝ) : ℂ) - (‖v‖ : ℝ) = (t - 1) * (‖v‖ : ℝ) by push_cast; ring,
        norm_mul, norm_mul];
      simp
    rw [pd, pd, h1, h2]
  have e3 : pd 0 v = pd 0 ((‖v‖ : ℝ) : ℂ) := by simp [pd_zero]
  rw [dd, dd, dd, e1, e2, e3, ← dd, ← dd, ← dd]
  exact
    (dd_real (mul_nonneg ht.1 (norm_nonneg v)) (mul_le_of_le_one_left (norm_nonneg v) ht.2)
        hv).symm

/-- the points of the segment -/
lemma ray_mem {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mob a (t * mob (-a) b) ∈ seg a b :=
  by
  have hv := norm_mob_lt (norm_neg_lt ha) hb
  have h1 := dd_mob_mob ha (x := 0) (y := t * mob (-a) b) (by simp) (smul_lt ht hv)
  have h2 := dd_mob_mob ha (smul_lt ht hv) hv
  have h3 := dd_mob_mob ha (x := 0) (y := mob (-a) b) (by simp) hv
  rw [mob_zero] at h1 h3; rw [mob_neg_mob ha hb] at h2 h3
  exact ⟨norm_mob_lt ha (smul_lt ht hv), by rw [h1, h2, h3]; exact dd_ray ht hv⟩

/-- the segment from `0` is the Euclidean one -/
lemma ray_eq {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : dd 0 u + dd u v = dd 0 v) :
    ∃ t ∈ Icc (0 : ℝ) 1, u = t * v :=
  by
  set r := ‖v‖ with hr
  set s := ‖u‖ with hs
  have hr0 : 0 ≤ r := norm_nonneg v
  have hs0 : 0 ≤ s := norm_nonneg u
  set p := pd u v with hp
  have hp1 : p < 1 := pd_lt_one hu hv
  have hp0 : 0 ≤ p := pd_nonneg _ _
  have e1 : (1 + s) / (1 - s) * ((1 + p) / (1 - p)) = (1 + r) / (1 - r) :=
    by
    have := congrArg Real.exp h
    rwa [Real.exp_add, exp_dd (by simp) hu, exp_dd hu hv, exp_dd (by simp) hv, pd_zero,
      pd_zero] at this
  have e2 : p * (1 - r * s) = r - s := by
    rw [div_mul_div_comm, div_eq_div_iff (by nlinarith) (by linarith)] at e1; nlinarith
  have hrs : r * s < 1 := by nlinarith
  have hsr : s ≤ r := by nlinarith
  set x := (conj u * v).re with hx
  have n1 : ‖u - v‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * x := by
    rw [hr, hs, hx]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]; ring
  have n2 : ‖1 - conj u * v‖ ^ 2 = 1 + r ^ 2 * s ^ 2 - 2 * x := by
    rw [hr, hs, hx]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
      conj_im, one_re, one_im];
    ring
  have n3 : 0 < ‖1 - conj u * v‖ := norm_pos_iff.2 (Pick.den_ne hu hv)
  have n4 : p * ‖1 - conj u * v‖ = ‖u - v‖ := by rw [hp, pd, div_mul_cancel₀ _ n3.ne']
  have n5 : p ^ 2 * (1 + r ^ 2 * s ^ 2 - 2 * x) = r ^ 2 + s ^ 2 - 2 * x := by
    rw [← n1, ← n2, ← n4]; ring
  have n6 :
    (r - s) ^ 2 * (1 + r ^ 2 * s ^ 2 - 2 * x) = (1 - r * s) ^ 2 * (r ^ 2 + s ^ 2 - 2 * x) :=
    by rw [← n5, ← e2]; ring
  have n7 : 2 * (r * s - x) * ((1 - r ^ 2) * (1 - s ^ 2)) = 0 := by linear_combination -n6
  have n8 : 0 < (1 - r ^ 2) * (1 - s ^ 2) := mul_pos (Pick.pos hv) (Pick.pos hu)
  have n9 : x = r * s := by have := (mul_eq_zero.1 n7).resolve_right n8.ne'; linarith
  have n10 : ‖(r : ℂ) * u - s * v‖ ^ 2 = 0 :=
    by
    have : ‖(r : ℂ) * u - s * v‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 + s ^ 2 * ‖v‖ ^ 2 -
        2 * r * s * x := by
      rw [hx]
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
        conj_im, ofReal_re, ofReal_im]
      ring
    rw [this, ← hr, ← hs, n9]; ring
  have n11 : (r : ℂ) * u = s * v :=
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 n10))
  rcases hr0.eq_or_lt with h0 | h0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have : ‖u‖ = 0 := le_antisymm (by rw [← hs]; linarith) (norm_nonneg u)
    simpa using this
  · refine ⟨s / r, ⟨by positivity, (div_le_one h0).2 hsr⟩, ?_⟩
    have : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    push_cast; field_simp; rw [← n11]; ring

lemma mem_seg {a b u : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : u ∈ seg a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, u = mob a (t * mob (-a) b) :=
  by
  have ha' := norm_neg_lt ha
  have h1 := dd_mob_mob ha' ha h.1
  have h2 := dd_mob_mob ha' h.1 hb
  have h3 := dd_mob_mob ha' ha hb
  have h0 : mob (-a) a = 0 := by simp [mob]
  rw [h0] at h1 h3
  obtain ⟨t, ht, e⟩ :=
    ray_eq (norm_mob_lt ha' h.1) (norm_mob_lt ha' hb) (by rw [h1, h2, h3]; exact h.2)
  exact ⟨t, ht, by rw [← e, mob_neg_mob ha h.1]⟩

/-! ## 3. Contraction on convex sets -/

/-- **[Blueprint, `LipConv`]** -/
theorem lipConv {G : ℂ → ℂ} {C : Set ℂ} {θ : ℝ} (hG : Self G) (hC : HConv C) (h0 : 0 ≤ θ)
    (h : ∀ u ∈ C, Ctr G θ u) {a b : ℂ} (haC : a ∈ C) (hbC : b ∈ C) :
    dd (G a) (G b) ≤ θ * dd a b := by
  have ha := mem_ball1.1 (hC.1 haC)
  have hb := mem_ball1.1 (hC.1 hbC)
  have hGa := norm_neg_lt (hG.lt ha)
  set v := mob (-a) b with hv
  have hv1 : ‖v‖ < 1 := norm_mob_lt (norm_neg_lt ha) hb
  set F : ℂ → ℂ := fun x => mob (-G a) (G (mob a x)) with hF
  have hFs : Self F := (self_mob hGa).comp (hG.comp (self_mob ha))
  have hF0 : F 0 = 0 := by simp only [hF, mob_zero]; simp [mob]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, Ctr F θ (t * v) := fun t ht =>
    Ctr.post h0 (hG.comp (self_mob ha)) (self_mob hGa) (smul_lt ht hv1) (Ctr.pre hG (self_mob ha)
        (smul_lt ht hv1) (h _ (hC.2 a haC b hbC (ray_mem ha hb ht))))
  have e1 : dd (G a) (G b) = dd 0 (F v) := by rw [dd_mob]; simp only [hF, hv, mob_neg_mob ha hb]
  have e2 : dd a b = dd 0 v := dd_mob
  rw [e1, e2]
  set r := ‖v‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg v
  rcases hr0.eq_or_lt with hz | hrp
  · have : v = 0 := norm_eq_zero.1 hz.symm
    rw [this, hF0, dd_self]; simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hdv : 0 < dd 0 v := by
    refine (dd_nonneg (by simp) hv1).lt_of_ne fun h => ?_
    have := dd_eq_zero (a := 0) (by simp) hv1 h.symm.le
    rw [← this] at hr; simp at hr; linarith
  obtain ⟨θ', h1, h2⟩ : ∃ θ' > θ, θ' * dd 0 v ≤ θ * dd 0 v + ε := ⟨θ + ε / dd 0 v,
      by have := div_pos hε hdv; linarith, by rw [add_mul, div_mul_cancel₀ _ hdv.ne']⟩
  refine le_trans ?_ h2
  -- the comparison function
  let X : ℝ → ℝ := fun t => θ' * (Real.log (1 + r * t) - Real.log (1 - r * t))
  let B : ℝ → ℝ := fun t => (Real.exp (X t) - 1) / (Real.exp (X t) + 1)
  have pos1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + r * t ∧ 0 < 1 - r * t := fun t ht => ⟨by nlinarith
      [ht.1], by nlinarith [ht.1, ht.2]⟩
  have dX : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt X (θ' * (2 * r / (1 - r ^ 2 * t ^ 2))) t :=
      fun t ht => by
    obtain ⟨p1, p2⟩ := pos1 t ht
    have d1 : HasDerivAt (fun t => 1 + r * t) r t :=
      by simpa using ((hasDerivAt_id' t).const_mul r).const_add 1
    have d2 : HasDerivAt (fun t => 1 - r * t) (-r) t :=
      by simpa using ((hasDerivAt_id' t).const_mul r).const_sub 1
    have := ((d1.log p1.ne').sub (d2.log p2.ne')).const_mul θ'
    refine this.congr_deriv ?_
    have p3 : 1 - r ^ 2 * t ^ 2 ≠ 0 := by have := mul_pos p1 p2; nlinarith
    have := p1.ne'; have := p2.ne'
    field_simp; ring
  have dB : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt B (θ' * r / (1 - r ^ 2 * t ^ 2) * (1 - B t ^ 2)) t :=
      fun t ht => by
    have hE := Real.exp_pos (X t)
    have := ((dX t ht).exp.sub_const 1).div ((dX t ht).exp.add_const 1) (by positivity)
    refine this.congr_deriv ?_
    obtain ⟨p1, p2⟩ := pos1 t ht
    have p3 : 1 - r ^ 2 * t ^ 2 ≠ 0 := by have := mul_pos p1 p2; nlinarith
    have p4 : Real.exp (X t) + 1 ≠ 0 := by positivity
    simp only [B]; field_simp; ring
  have B1 : ∀ t, |B t| < 1 := fun t => by
    have hE := Real.exp_pos (X t)
    simp only [B]; rw [abs_lt, lt_div_iff₀ (by positivity), div_lt_one (by positivity)];
        constructor <;> linarith
  have dF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (t * v)) (deriv F (t * v) * v) t :=
      fun t ht => by
    have d1 : HasDerivAt (fun x : ℂ => x * v) v t :=
      by simpa using (hasDerivAt_id' (t : ℂ)).mul_const v
    exact ((hFs.at (smul_lt ht hv1)).hasDerivAt.comp (t : ℂ) d1).comp_ofReal
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun t : ℝ => F (t * v))
      (a := 0) (b := 1) (B := B)
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt) (fun t ht => (dF t
        (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [hF0, B, X]) (fun t ht => (dB t ht).continuousAt.continuousWithinAt)
        (fun t ht => (dB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht' heq => by
      have ht := Ico_subset_Icc_self ht'
      have k1 := hc t ht
      unfold Ctr at k1
      have hn : ‖(t : ℂ) * v‖ ^ 2 = r ^ 2 * t ^ 2 := by rw [norm_mul,
          norm_real, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      obtain ⟨p1, p2⟩ := pos1 t ht
      have p3 : 0 < 1 - r ^ 2 * t ^ 2 := by have := mul_pos p1 p2; nlinarith
      have k2 : 0 < 1 - B t ^ 2 := by have := B1 t; have :=
          (sq_lt_one_iff_abs_lt_one (B t)).2 this; linarith
      rw [hn, heq] at k1
      rw [norm_mul, div_mul_eq_mul_div, lt_div_iff₀ p3]
      calc _ = ((1 - r ^ 2 * t ^ 2) * ‖deriv F (t * v)‖) * r := by ring
        _ ≤ (θ * (1 - B t ^ 2)) * r := by gcongr
        _ < (θ' * (1 - B t ^ 2)) * r := by gcongr
        _ = _ := by ring) (right_mem_Icc.2 zero_le_one)
  simp only [ofReal_one, one_mul] at key
  have hFv := hFs.lt hv1
  have hB := B1 1
  have g1 : Real.exp (dd 0 (F v)) ≤ Real.exp (X 1) := by
    rw [exp_dd (by simp) hFv, pd_zero, div_le_iff₀ (by linarith)]
    have hE := Real.exp_pos (X 1)
    have : ‖F v‖ * (Real.exp (X 1) + 1) ≤ Real.exp (X 1) - 1 := by
      have := mul_le_mul_of_nonneg_right key (by positivity : 0 ≤ Real.exp (X 1) + 1)
      simp only [B] at this; rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have g2 : X 1 = θ' * dd 0 v := by
    obtain ⟨p1, p2⟩ := pos1 1 (right_mem_Icc.2 zero_le_one)
    simp only [X, dd, pd_zero, ← hr]; rw [Real.log_div (by linarith) (by linarith)]; simp
  rw [← g2]; exact Real.exp_le_exp.1 g1

/-! ## 4. The strip as a model of the disk -/

/-- the pseudo-distance in the half-plane, `Z = exp (π z / h)` -/
lemma pd_cs {h : ℝ} (hh : 0 < h) {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h) :
    pd (cs h z) (cs h w) =
      ‖exp (π * z / h) - exp (π * w / h)‖ / ‖conj (exp (π * z / h)) - exp (π * w / h)‖ :=
  by
  have hZ := (exp_im hh hz).1
  have hW := (exp_im hh hw).1
  unfold pd cs
  generalize exp (π * z / h) = Z at *
  generalize exp (π * w / h) = W at *
  have a1 : Z + I ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith
  have a2 : W + I ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith
  have a3 : conj Z - I ≠ 0 := fun h => a1 (by have := congrArg conj h; simpa using this)
  have a4 : conj Z - W ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith
  have e1 :
    I * (Z - I) / (Z + I) - I * (W - I) / (W + I) = -2 * (Z - W) / ((Z + I) * (W + I)) := by
    field_simp; linear_combination (2 * Z - 2 * W) * I_sq
  have e2 :
    1 - conj (I * (Z - I) / (Z + I)) * (I * (W - I) / (W + I)) =
      2 * I * (conj Z - W) / ((conj Z - I) * (W + I)) :=
    by
    have : conj (I * (Z - I) / (Z + I)) = -I * (conj Z + I) / (conj Z - I) := by
      simp [sub_eq_add_neg]
    rw [this]; field_simp; linear_combination ((conj Z + I) * (W - I)) * I_sq
  have e3 : ‖conj Z - I‖ = ‖Z + I‖ := by rw [← norm_conj]; simp
  rw [e1, e2]
  simp only [norm_div, norm_mul, norm_neg, norm_I, e3, Complex.norm_ofNat]
  have b1 := norm_pos_iff.2 a1; have b2 := norm_pos_iff.2 a2; have b4 := norm_pos_iff.2 a4
  field_simp

/-- all uniformizations of the strip give the same distance -/
lemma dd_sb {h : ℝ} (hh : 0 < h) {q : ℂ → ℂ} (hq : Sb h q) {z w : ℂ} (hz : z ∈ S h)
    (hw : w ∈ S h) : dd (q z) (q w) = dd (cs h z) (cs h w) :=
  by
  obtain ⟨h1, h2, h3⟩ := hq
  have hm : MapsTo q (S h) (ball 0 1) := fun z hz => h3 ▸ mem_image_of_mem q hz
  have hq' : DifferentiableOn ℂ (Function.invFunOn q (S h)) (ball 0 1) := fun u hu =>
    by
    obtain ⟨z, hz, rfl⟩ := h3.symm ▸ hu
    exact
      (Chart.hasDerivAt_invFunOn (isOpen_S h) h1 h2 hz
          (Koebe.deriv_ne_zero_of_injOn (isOpen_S h) h1 h2
            hz)).differentiableAt.differentiableWithinAt
  have hi : ∀ z ∈ S h, Function.invFunOn q (S h) (q z) = z := fun z hz =>
    h2.leftInvOn_invFunOn hz
  have hm' : MapsTo (Function.invFunOn q (S h)) (ball 0 1) (S h) := fun u hu =>
    by
    obtain ⟨z, hz, rfl⟩ := h3.symm ▸ hu
    rwa [hi z hz]
  have A : Self fun u => q (ds h u) :=
    ⟨h1.comp (ds_diff h) fun u hu => ds_mem hh hu, fun u hu => hm (ds_mem hh hu)⟩
  have B : Self fun u => cs h (Function.invFunOn q (S h) u) :=
    ⟨(cs_diff hh).comp hq' hm', fun u hu => cs_mem hh (hm' hu)⟩
  refine le_antisymm ?_ ?_
  · have := A.dd (mem_ball1.1 (cs_mem hh hz)) (mem_ball1.1 (cs_mem hh hw));
    simpa only [ds_cs hh hz, ds_cs hh hw] using this
  · have := B.dd (mem_ball1.1 (hm hz)) (mem_ball1.1 (hm hw));
    simpa only [hi z hz, hi w hw] using this

lemma Sb.lt {h : ℝ} {q : ℂ → ℂ} (hq : Sb h q) {z : ℂ} (hz : z ∈ S h) : ‖q z‖ < 1 :=
  mem_ball1.1 (hq.2.2 ▸ mem_image_of_mem q hz)

lemma cs_re_eq (h : ℝ) (z : ℂ) :
    (cs h z).re = 2 * (exp (π * z / h)).re / normSq (exp (π * z / h) + I) := by
  rw [cs, div_re, ← add_div]; congr 1; simp; ring

lemma exp_strip {h : ℝ} (z : ℂ) :
    (exp (π * z / h)).re = Real.exp (π * z.re / h) * Real.cos (π * z.im / h) ∧
      (exp (π * z / h)).im = Real.exp (π * z.re / h) * Real.sin (π * z.im / h) :=
  by
  have e1 : (π * z / h : ℂ).re = π * z.re / h := by rw [div_ofReal_re, re_ofReal_mul]
  have e2 : (π * z / h : ℂ).im = π * z.im / h := by rw [div_ofReal_im, im_ofReal_mul]
  exact ⟨by rw [Complex.exp_re, e1, e2], by rw [Complex.exp_im, e1, e2]⟩

/-- the upper half of the strip is the left half of the disk -/
lemma cs_re_nonpos {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) :
    (cs h z).re ≤ 0 ↔ h / 2 ≤ z.im := by
  constructor
  · intro h1; by_contra! h2; linarith [cs_re hh (show z ∈ S (h / 2) from ⟨hz.1, h2⟩)]
  · intro h1
    rw [cs_re_eq, exp_strip z |>.1]
    have hp := Real.pi_pos
    have h2 : Real.cos (π * z.im / h) ≤ 0 :=
      by
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
      · rw [le_div_iff₀ hh]; nlinarith
      · have : π * z.im / h ≤ π := by rw [div_le_iff₀ hh]; have := hz.2; gcongr
        linarith
    exact
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h2))
        (normSq_nonneg _)

/-- a half disk is convex -/
lemma hconv_left : HConv {u | ‖u‖ < 1 ∧ u.re ≤ 0} :=
  by
  refine ⟨fun u hu => mem_ball1.2 hu.1, fun a ha b hb u hu => ⟨hu.1, ?_⟩⟩
  obtain ⟨t, ht, rfl⟩ := mem_seg ha.1 hb.1 hu
  have hv := norm_mob_lt (norm_neg_lt ha.1) hb.1
  have e := mob_neg_mob ha.1 hb.1
  set v := mob (-a) b
  have key :
    ∀ s : ℝ,
      (mob a (s * v)).re =
        (a.re * (1 + s ^ 2 * ‖v‖ ^ 2) + s * (v.re + (a ^ 2 * conj v).re)) /
          normSq (1 + conj a * (s * v)) :=
    fun s => by
    rw [mob, div_re, ← add_div]; congr 1
    rw [Complex.sq_norm, normSq_apply]
    simp only [sq, add_re, add_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
      one_re, one_im];
    ring
  have h1 := key 1
  simp only [ofReal_one, one_mul, one_pow, e] at h1
  have n1 : 0 < normSq (1 + conj a * v) := normSq_pos.2 (mob_den ha.1 hv)
  have h2 : a.re * (1 + ‖v‖ ^ 2) + (v.re + (a ^ 2 * conj v).re) ≤ 0 := by
    have := hb.2; rw [h1, div_le_iff₀ n1] at this; linarith
  rw [key t]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
  have h3 :
    a.re * (1 + t ^ 2 * ‖v‖ ^ 2) + t * (v.re + (a ^ 2 * conj v).re) =
      t * (a.re * (1 + ‖v‖ ^ 2) + (v.re + (a ^ 2 * conj v).re)) +
        a.re * ((1 - t) * (1 - t * ‖v‖ ^ 2)) :=
    by ring
  have h4 : 0 ≤ (1 - t) * (1 - t * ‖v‖ ^ 2) :=
    mul_nonneg (by linarith [ht.2]) (by nlinarith [ht.1, ht.2, Pick.pos hv, sq_nonneg ‖v‖])
  rw [h3];
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 h2, mul_nonpos_of_nonpos_of_nonneg ha.2 h4]

/-- **[Blueprint, `HalfConv`]** -/
theorem halfConv {h : ℝ} (hh : 0 < h) {q : ℂ → ℂ} (hq : Sb h q) :
    HConv (q '' {z | h / 2 ≤ z.im ∧ z.im < h}) :=
  by
  have hS : ∀ {z : ℂ}, h / 2 ≤ z.im ∧ z.im < h → z ∈ S h := fun hz =>
    ⟨by linarith [hz.1], hz.2⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact mem_ball1.2 (hq.lt (hS hz))
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ u ⟨hu, he⟩
  obtain ⟨x, hx, rfl⟩ := hq.2.2.symm ▸ mem_ball1.2 hu
  rw [dd_sb hh hq (hS hz) hx, dd_sb hh hq hx (hS hw), dd_sb hh hq (hS hz) (hS hw)] at he
  have lt := fun {z} (hz : z ∈ S h) => mem_ball1.1 (cs_mem hh hz)
  exact
    ⟨x,
      ⟨(cs_re_nonpos hh hx).1
          (hconv_left.2 _ ⟨lt (hS hz), (cs_re_nonpos hh (hS hz)).2 hz.1⟩ _
              ⟨lt (hS hw), (cs_re_nonpos hh (hS hw)).2 hw.1⟩ ⟨lt hx, he⟩).2,
        hx.2⟩,
      rfl⟩

/-- **[Blueprint, `Step`]**: along the middle line, exactly -/
theorem step {h : ℝ} (hh : 0 < h) {q : ℂ → ℂ} (hq : Sb h q) (x y : ℝ) :
    dd (q (x + h / 2 * I)) (q (y + h / 2 * I)) = π / h * |x - y| :=
  by
  have hm : ∀ x : ℝ, (x + h / 2 * I : ℂ) ∈ S h := fun x => by
    constructor <;> simp <;> linarith
  have hE : ∀ x : ℝ, exp (π * (x + h / 2 * I) / h) = (Real.exp (π * x / h) : ℝ) * I :=
    fun x => by
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [show (π * (x + h / 2 * I) / h : ℂ) = ((π * x / h : ℝ) : ℂ) + π / 2 * I by
          push_cast
          field_simp,
      exp_add, exp_pi_div_two_mul_I, ofReal_exp]
  wlog hxy : y ≤ x generalizing x y
  · rw [dd_comm, this y x (le_of_not_ge hxy), abs_sub_comm]
  rw [dd_sb hh hq (hm x) (hm y), dd, pd_cs hh (hm x) (hm y), hE, hE]
  set a := Real.exp (π * x / h) with ha
  set b := Real.exp (π * y / h) with hb
  have a0 : 0 < a := Real.exp_pos _
  have b0 : 0 < b := Real.exp_pos _
  have hp := Real.pi_pos
  have hab : b ≤ a := Real.exp_le_exp.2 (by gcongr)
  have e1 : ‖(a : ℂ) * I - b * I‖ = a - b := by
    rw [← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (by linarith)]
  have e2 : ‖conj ((a : ℂ) * I) - b * I‖ = a + b := by
    rw [show conj ((a : ℂ) * I) - b * I = -((a + b : ℝ) : ℂ) * I by simp; ring, norm_mul,
      norm_I, mul_one, norm_neg, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [e1, e2,
    show (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) = a / b
      by
      have h1 : a + b ≠ 0 := by positivity
      have h2 : a + b - (a - b) ≠ 0 := by
        rw [show a + b - (a - b) = 2 * b by ring]
        positivity
      rw [one_add_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1,
        show a + b + (a - b) = 2 * a by ring, show a + b - (a - b) = 2 * b by ring,
        mul_div_mul_left _ _ two_ne_zero],
    Real.log_div a0.ne' b0.ne', ha, hb, Real.log_exp, Real.log_exp,
    abs_of_nonneg (by linarith)]
  ring

/-! ## 5. Omitting a point -/

/-- **[Blueprint, `Omit`]** -/
theorem omit_pt (C : ℝ) :
    ∃ θ < 1,
      0 ≤ θ ∧
        ∀ (J : ℂ → ℂ) (w u : ℂ),
          Self J →
            ‖w‖ < 1 → (∀ v, ‖v‖ < 1 → J v ≠ w) → ‖u‖ < 1 → dd (J u) w ≤ C → Ctr J θ u :=
  by
  -- `T = tanh (C / 2)`
  set T := (Real.exp (max C 0) - 1) / (Real.exp (max C 0) + 1) with hT
  have hE : 1 ≤ Real.exp (max C 0) := Real.one_le_exp (le_max_right _ _)
  have hT0 : 0 ≤ T := div_nonneg (by linarith) (by linarith)
  have hT1 : T < 1 := by rw [hT, div_lt_one (by linarith)]; linarith
  set s := √T with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0
  have hs1 : s < 1 := by nlinarith
  refine ⟨2 * s / (1 + s ^ 2), by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_pos_of_pos (sub_pos.2 hs1)], by positivity, fun J w u hJ hw ho hu hd =>
      ?_⟩
  have h0 : 0 ≤ 2 * s / (1 + s ^ 2) := by positivity
  have hw' := norm_neg_lt hw
  set F : ℂ → ℂ := fun x => mob (-w) (J x) with hF
  have hFs : Self F := (self_mob hw').comp hJ
  have hFn : ∀ z ∈ ball (0 : ℂ) 1, F z ≠ 0 := fun z hz h =>
    by
    have h1 := mob_neg_mob hw (hJ.lt (mem_ball1.1 hz))
    rw [show mob (-w) (J z) = 0 from h, mob_zero] at h1
    exact ho z (mem_ball1.1 hz) h1.symm
  obtain ⟨l, -, hl, hle⟩ := Koebe.exists_log hFs.1 hFn
  have hF0 :=
    hFn 0
      (mem_ball_self one_pos)
        -- the square root
  set σ : ℂ → ℂ := fun z => exp ((l z + log (F 0)) / 2) with hσ
  have hσ2 : ∀ z ∈ ball (0 : ℂ) 1, σ z ^ 2 = F z := fun z hz =>
    by
    rw [hσ, ← exp_natCast_mul]; push_cast
    rw [show (2 : ℂ) * ((l z + log (F 0)) / 2) = l z + log (F 0) by ring, exp_add, hle z hz,
      exp_log hF0, div_mul_cancel₀ _ hF0]
  have hσs : Self σ :=
    by
    refine
      ⟨fun z hz =>
        ((((hl z hz).add_const _).div_const
              2).cexp).differentiableAt.differentiableWithinAt,
        fun z hz => ?_⟩
    have := hFs.lt (mem_ball1.1 hz)
    rw [← hσ2 z hz, norm_pow] at this
    rw [mem_ball1]; nlinarith [norm_nonneg (σ z)]
  have hu' := mem_ball1.2 hu
  have hcF : Ctr F (2 * s / (1 + s ^ 2)) u :=
    by
    have e1 : deriv F u = 2 * σ u * deriv σ u :=
      by
      have h1 : HasDerivAt (fun z => σ z ^ 2) (2 * σ u * deriv σ u) u := by
        have := (hσs.at hu).hasDerivAt.fun_pow 2; simpa using this
      exact
        (h1.congr_of_eventuallyEq
            (by
              filter_upwards [isOpen_ball.mem_nhds hu'] with z hz using
                (hσ2 z hz).symm)).deriv
    set r := ‖σ u‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r < 1 := hσs.lt hu
    have e2 : ‖F u‖ = r ^ 2 := by rw [← hσ2 u hu', norm_pow]
    have hrs : r ≤ s :=
      by
      have h1 : Real.exp (dd 0 (F u)) ≤ Real.exp (max C 0) :=
        Real.exp_le_exp.2 (by rw [hF, ← dd_mob, dd_comm]; exact hd.trans (le_max_left _ _))
      rw [exp_dd (by simp) (hFs.lt hu), pd_zero, e2, div_le_iff₀ (by nlinarith)] at h1
      have h2 : r ^ 2 ≤ T := by rw [hT, le_div_iff₀ (by linarith)]; nlinarith
      rw [← hs2] at h2; exact le_of_sq_le_sq h2 hs0
    unfold Ctr
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_ofNat]
    calc
      _ = 2 * r * ((1 - ‖u‖ ^ 2) * ‖deriv σ u‖) := by ring
      _ ≤ 2 * r * (1 - r ^ 2) := by gcongr; exact hσs.pick hu
      _ = 2 * r / (1 + r ^ 2) * (1 - (r ^ 2) ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr ?_ * _
        · have : r ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg r]
        · rw [div_le_div_iff₀ (by positivity) (by positivity)];
          nlinarith [mul_nonneg hr0 hs0,
            mul_nonneg (sub_nonneg.2 hrs) (show 0 ≤ 1 - r * s by nlinarith)]
  have := hcF.post h0 hFs (self_mob hw) hu
  unfold Ctr at *
  have e3 : (fun x => mob w (F x)) =ᶠ[𝓝 u] J := by
    filter_upwards [isOpen_ball.mem_nhds hu'] with z hz using
      mob_neg_mob hw (hJ.lt (mem_ball1.1 hz))
  have e4 : mob w (F u) = J u := e3.eq_of_nhds
  simp only [e4] at this
  rwa [e3.deriv_eq] at this

/-! ## 6. The middle line -/

/-- the numbers in `near_mid` -/
lemma mid_num {p σ k : ℝ} (p0 : 0 ≤ p) (p1 : p < 1) (hσ1 : σ ≤ 1) (hk0 : 0 < k) (hk : k ≤ σ)
    (e : (1 - p) * (1 + p) * (1 + σ) = 2 * σ) : (1 + p) / (1 - p) ≤ 4 / k :=
  by
  have hσ0 : 0 < σ := hk0.trans_le hk
  have h0 : 0 < 1 - p := by linarith
  have h1 : (1 + p) * (1 + p) ≤ 2 * 2 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h2 : (1 + p) * (1 + p) * (1 + σ) ≤ 2 * 2 * 2 :=
    mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
  have h3 : (1 - p) * ((1 + p) * (1 + p) * (1 + σ)) ≤ (1 - p) * (2 * 2 * 2) :=
    mul_le_mul_of_nonneg_left h2 h0.le
  have h4 : (1 - p) * ((1 + p) * (1 + p) * (1 + σ)) = (1 + p) * (2 * σ) := by rw [← e]; ring
  have h5 : (1 + p) * k ≤ (1 + p) * σ := mul_le_mul_of_nonneg_left hk (by linarith)
  rw [div_le_div_iff₀ h0 hk0]; linarith

/--
a point at angle `≥ k` from the ends of the strip is at distance `≤ log (4 / k)` from the middle
line
-/
lemma near_mid {h k : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) (hk0 : 0 < k)
    (hk : k ≤ Real.sin (π * z.im / h)) :
    dd (cs h z) (cs h (z.re + h / 2 * I)) ≤ Real.log (4 / k) :=
  by
  have hzm : (z.re + h / 2 * I : ℂ) ∈ S h := by constructor <;> simp <;> linarith
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set R := Real.exp (π * z.re / h) with hR
  set c := Real.cos (π * z.im / h) with hc
  set σ := Real.sin (π * z.im / h) with hσ
  have hR0 : 0 < R := Real.exp_pos _
  have hcs : c ^ 2 + σ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hσ0 : 0 < σ := hk0.trans_le hk
  have hσ1 : σ ≤ 1 := Real.sin_le_one _
  have hZ : exp (π * z / h) = (R * c : ℝ) + (R * σ : ℝ) * I := by
    rw [← re_add_im (exp (π * z / h)), (exp_strip z).1, (exp_strip z).2]
  have hW : exp (π * (z.re + h / 2 * I) / h) = R * I := by
    rw [show (π * (z.re + h / 2 * I) / h : ℂ) = ((π * z.re / h : ℝ) : ℂ) + π / 2 * I by
        push_cast; field_simp,
      exp_add, exp_pi_div_two_mul_I, ofReal_exp]
  have e3 :
    ‖exp (π * z / h) - exp (π * (z.re + h / 2 * I) / h)‖ ^ 2 = R ^ 2 * (2 * (1 - σ)) :=
    by
    rw [hW, hZ, Complex.sq_norm, normSq_apply];
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
      I_im]
    linear_combination (R ^ 2) * hcs
  have e4 :
    ‖conj (exp (π * z / h)) - exp (π * (z.re + h / 2 * I) / h)‖ ^ 2 =
      R ^ 2 * (2 * (1 + σ)) :=
    by
    rw [hW, hZ, Complex.sq_norm, normSq_apply];
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
      I_im, conj_re, conj_im]
    linear_combination (R ^ 2) * hcs
  have p3 := pd_lt_one (mem_ball1.1 (cs_mem hh hz)) (mem_ball1.1 (cs_mem hh hzm))
  have p4 := pd_nonneg (cs h z) (cs h (z.re + h / 2 * I))
  have e5 : pd (cs h z) (cs h (z.re + h / 2 * I)) ^ 2 = (1 - σ) / (1 + σ) := by
    rw [pd_cs hh hz hzm, div_pow, e3, e4]; field_simp
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) (mid_num p4 p3 hσ1 hk0 hk ?_)
  have h1 :
    (1 - pd (cs h z) (cs h (z.re + h / 2 * I))) *
        (1 + pd (cs h z) (cs h (z.re + h / 2 * I))) =
      1 - pd (cs h z) (cs h (z.re + h / 2 * I)) ^ 2 :=
    by ring
  rw [h1, e5]; field_simp; ring

/-- a point that is moved little by the translation is not near the boundary of the strip -/
theorem mid_sin (C m : ℝ) :
    ∃ k > 0,
      ∀ h,
        0 < h →
          h ≤ m →
            ∀ q,
              Sb h q → ∀ z ∈ S h, dd (q z) (q (z + 1)) ≤ C → k ≤ Real.sin (π * z.im / h) :=
  by
  by_cases hm : 0 < m
  swap; · exact ⟨1, one_pos, fun h h0 h1 => absurd (h0.trans_le h1) hm⟩
  have hp := Real.pi_pos
  set T := (Real.exp (max C 0) - 1) / (Real.exp (max C 0) + 1) with hT
  have hE : 1 ≤ Real.exp (max C 0) := Real.one_le_exp (le_max_right _ _)
  have hT0 : 0 ≤ T := div_nonneg (by linarith) (by linarith)
  have hT1 : T < 1 := by rw [hT, div_lt_one (by linarith)]; linarith
  set k := (π / m) ^ 2 / 4 * (1 - T ^ 2) with hk
  have hk0 : 0 < k := by
    have : 0 < 1 - T ^ 2 := by nlinarith
    positivity
  refine ⟨k, hk0, fun h hh hhm q hq z hz hd => ?_⟩
  have hz1 : z + 1 ∈ S h := by
    refine ⟨?_, ?_⟩
    · simpa only [add_im, one_im, add_zero] using hz.1
    · simpa only [add_im, one_im, add_zero] using hz.2
  rw [dd_sb hh hq hz hz1] at hd
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set R := Real.exp (π * z.re / h) with hR
  set c := Real.cos (π * z.im / h) with hc
  set σ := Real.sin (π * z.im / h) with hσ
  have hR0 : 0 < R := Real.exp_pos _
  have hcs : c ^ 2 + σ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hσ0 : 0 < σ := by
    have := (exp_im hh hz).1; rw [(exp_strip z).2] at this; exact pos_of_mul_pos_right this hR0.le
  have hσ1 : σ ≤ 1 := Real.sin_le_one _
  have hZ : exp (π * z / h) = (R * c : ℝ) + (R * σ : ℝ) * I := by
    rw [← re_add_im (exp (π * z / h)), (exp_strip z).1, (exp_strip z).2]
      -- the translation
  set l := Real.exp (π / h) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hZ1 : exp (π * (z + 1) / h) = l * exp (π * z / h) := by
    rw [show (π * (z + 1) / h : ℂ) = ((π / h : ℝ) : ℂ) + π * z / h by push_cast; ring,
      exp_add, ofReal_exp]
  have n0 : 0 < 1 - T ^ 2 := by nlinarith
  have a1 := cs_mem hh hz; have a2 := cs_mem hh hz1
  have p1 := pd_lt_one (mem_ball1.1 a1) (mem_ball1.1 a2)
  have hpT : pd (cs h z) (cs h (z + 1)) ≤ T :=
    by
    have h1 : Real.exp (dd (cs h z) (cs h (z + 1))) ≤ Real.exp (max C 0) :=
      Real.exp_le_exp.2 (hd.trans (le_max_left _ _))
    rw [exp_dd (mem_ball1.1 a1) (mem_ball1.1 a2), div_le_iff₀ (by linarith)] at h1
    rw [hT, le_div_iff₀ (by linarith)]; nlinarith
  have e1 : ‖exp (π * z / h) - exp (π * (z + 1) / h)‖ ^ 2 = R ^ 2 * (l - 1) ^ 2 :=
    by
    rw [hZ1, hZ, Complex.sq_norm, normSq_apply];
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
      I_im]
    linear_combination (R ^ 2 * (l - 1) ^ 2) * hcs
  have e2 :
    ‖conj (exp (π * z / h)) - exp (π * (z + 1) / h)‖ ^ 2 =
      R ^ 2 * ((l - 1) ^ 2 + 4 * l * σ ^ 2) :=
    by
    rw [hZ1, hZ, Complex.sq_norm, normSq_apply];
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
      I_im, conj_re, conj_im]
    linear_combination (R ^ 2 * (l - 1) ^ 2) * hcs
  have g1 : (l - 1) ^ 2 * (1 - T ^ 2) ≤ 4 * l * σ ^ 2 :=
    by
    have h1 : pd (cs h z) (cs h (z + 1)) ^ 2 ≤ T ^ 2 := by gcongr; exact pd_nonneg _ _
    have h2 : 0 < R ^ 2 * ((l - 1) ^ 2 + 4 * l * σ ^ 2) := by positivity
    rw [pd_cs hh hz hz1, div_pow, e1, e2, div_le_iff₀ h2] at h1
    have h3 : (l - 1) ^ 2 ≤ T ^ 2 * ((l - 1) ^ 2 + 4 * l * σ ^ 2) :=
      by
      have : R ^ 2 * (l - 1) ^ 2 ≤ R ^ 2 * (T ^ 2 * ((l - 1) ^ 2 + 4 * l * σ ^ 2)) := by
        linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h4 : T ^ 2 * (4 * l * σ ^ 2) ≤ 1 * (4 * l * σ ^ 2) := by gcongr; nlinarith
    linarith
  have g2 : (π / m) ^ 2 * l ≤ (l - 1) ^ 2 :=
    by
    set y := Real.exp (π / h / 2) with hy
    have hy0 : 0 < y := Real.exp_pos _
    have hy2 : l = y * y := by rw [hl, hy, ← Real.exp_add]; ring_nf
    have h1 : π / h / 2 ≤ Real.sinh (π / h / 2) := Real.self_le_sinh_iff.2 (by positivity)
    rw [Real.sinh_eq, Real.exp_neg, ← hy] at h1
    have h2 : π / m ≤ y - y⁻¹ :=
      by
      have : π / m ≤ π / h := by gcongr
      linarith
    have h3 : (π / m) * y ≤ y * y - 1 :=
      by
      have := mul_le_mul_of_nonneg_right h2 hy0.le
      rwa [sub_mul, inv_mul_cancel₀ hy0.ne'] at this
    rw [hy2]
    calc
      _ = (π / m * y) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have g3 : k ≤ σ :=
    by
    have h1 : k * (4 * l) ≤ σ ^ 2 * (4 * l) := by
      calc
        _ = (π / m) ^ 2 * l * (1 - T ^ 2) := by rw [hk]; ring
        _ ≤ (l - 1) ^ 2 * (1 - T ^ 2) := by gcongr
        _ ≤ _ := by linarith
    have h2 := le_of_mul_le_mul_right h1 (by positivity)
    nlinarith
  exact g3

/-- **[Blueprint, `Mid`]** -/
theorem mid (C m : ℝ) :
    ∃ C',
      ∀ h,
        0 < h →
          h ≤ m →
            ∀ q,
              Sb h q →
                ∀ z ∈ S h,
                  dd (q z) (q (z + 1)) ≤ C → dd (q z) (q (z.re + h / 2 * I)) ≤ C' :=
  by
  obtain ⟨k, hk0, hk⟩ := mid_sin C m
  refine ⟨Real.log (4 / k), fun h hh hhm q hq z hz hd => ?_⟩
  rw [dd_sb hh hq hz (by constructor <;> simp <;> linarith)]
  exact near_mid hh hz hk0 (hk h hh hhm q hq z hz hd)

/-! ## 7. The cycle -/

/-- **[Blueprint, `CycL`]**: the lines `L i` of one cycle are at bounded distance from `0` -/
theorem cycL {n : ℕ} {G : ℂ → ℂ} {C θ : ℝ} {H : Set ℂ} {o : ℂ} {L : ℕ → Set ℂ} (hn : 0 < n)
    (hG : Self G) (hG0 : G 0 = 0) (h0 : 0 ≤ θ) (h1 : θ < 1) (ho : o ∈ H) (hoC : dd 0 o ≤ C)
    (hH : H ⊆ ball 0 1) (hL : ∀ a ∈ H, ∀ b ∈ H, dd (G a) (G b) ≤ θ * dd a b) (hLH : ∀ i,
        L i ⊆ H ∧ (L i).Nonempty) (hper : ∀ i, L (i + n) = L i)
    (hstep : ∀ i, ∀ e ∈ L (i + 1), ∃ e' ∈ L i, dd (G e) e' ≤ C) : ∀ i, ∃ e ∈ L i,
        dd 0 e ≤ 3 * C / (1 - θ) + 1 := by
  have hoB : ‖o‖ < 1 := mem_ball1.1 (hH ho)
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have hC : 0 ≤ C := (dd_nonneg h00 hoB).trans hoC
  -- one step
  have one : ∀ i, ∀ e ∈ L (i + 1), ∃ e' ∈ L i, dd 0 e' ≤ 3 * C + θ * dd 0 e := fun i e he => by
    obtain ⟨e', he', h⟩ := hstep i e he
    refine ⟨e', he', ?_⟩
    have eB : ‖e‖ < 1 := mem_ball1.1 (hH ((hLH _).1 he))
    have eB' : ‖e'‖ < 1 := mem_ball1.1 (hH ((hLH _).1 he'))
    have gB : ∀ {x : ℂ}, ‖x‖ < 1 → ‖G x‖ < 1 := fun hx => mem_ball1.1 (hG.2 (mem_ball1.2 hx))
    have t1 := dd_tri h00 (gB eB) eB'
    have t2 := dd_tri h00 (gB hoB) (gB eB)
    have t3 : dd 0 (G o) ≤ C := by
      have := dd_map hG.1 hG.2 h00 hoB
      rw [hG0] at this; exact this.trans hoC
    have t4 := hL o ho e ((hLH _).1 he)
    have t5 := dd_tri hoB h00 eB
    rw [dd_comm o 0] at t5
    have t6 : θ * dd o e ≤ θ * (C + dd 0 e) := mul_le_mul_of_nonneg_left (by linarith) h0
    have t7 : θ * C ≤ C := by nlinarith
    linarith
  -- backwards along the cycle
  have back : ∀ k i, ∀ e ∈ L (i + k), ∃ e' ∈ L i, dd 0 e' ≤ 3 * C / (1 - θ) + θ ^ k * dd 0 e := by
    intro k
    induction k with
    | zero =>
      intro i e he
      exact ⟨e, he, by
        have hnonneg : 0 ≤ 3 * C / (1 - θ) := div_nonneg (by linarith) (by linarith)
        simpa using hnonneg⟩
    | succ k ih =>
      intro i e he
      obtain ⟨e1, m1, b1⟩ := ih (i + 1) e (by rwa [show i + 1 + k = i + (k + 1) by ring])
      obtain ⟨e2, m2, b2⟩ := one i e1 m1
      refine ⟨e2, m2, b2.trans ?_⟩
      have hA : 3 * C + θ * (3 * C / (1 - θ)) = 3 * C / (1 - θ) := by
        have : (1 - θ) ≠ 0 := by linarith
        field_simp; ring
      have := mul_le_mul_of_nonneg_left b1 h0
      rw [mul_add] at this
      calc _ ≤ 3 * C + (θ * (3 * C / (1 - θ)) + θ * (θ ^ k * dd 0 e)) := by linarith
        _ = _ := by rw [← add_assoc, hA]; ring
  intro i
  obtain ⟨e, he⟩ := (hLH i).2
  have per : ∀ k, L (i + k * n) = L i := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, show i + (k + 1) * n = i + k * n + n by ring, hper]
  have hlim : Tendsto (fun k : ℕ => θ ^ (k * n) * dd 0 e) atTop (𝓝 0) := by
    have t : Tendsto (fun k : ℕ => k * n) atTop atTop := tendsto_id.atTop_mul_const' hn
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp t).mul_const (dd 0 e)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨e', m', b'⟩ := back (k * n) i e (by rw [per]; exact he)
  exact ⟨e', m', by linarith⟩

end MLC.Pt
