/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonI
public import LeanPool.MandelbrotLocalConnectivity.AlignModel
public import LeanPool.MandelbrotLocalConnectivity.CanonG

/-!
# Canonical weighted arc diagrams, part J

Oriented rectangles, the incidence inequality, and leaves as proper paths.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

/-! ## 1. Oriented quadrilaterals -/

/--
the quadrilateral of an oriented arc: the part of `Rec` that is symmetric under the half turn
-/
structure OR {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} (a : Arc P h) where
  /-- The lower endpoint of the ideal interval for the oriented record. -/
  lo : ℝ
  /-- The upper endpoint of the ideal interval for the oriented record. -/
  hi : ℝ
  /-- The width of the rectangle for the oriented record. -/
  W : ℝ
  /-- The coordinate map from the rectangle into the initial strip. -/
  Φ : ℂ → ℂ
  /-- The coordinate map from the initial strip into the rectangle. -/
  Ψ : ℂ → ℂ
  lt : lo < hi
  J_eq : a.J = Ioo lo hi
  d : DifferentiableOn ℂ Φ (Bx W)
  m : MapsTo Φ (Bx W) (S (h a.e))
  m' : MapsTo Ψ (S (h a.e)) (Bx W)
  l : ∀ w ∈ Bx W, Ψ (Φ w) = w
  r : ∀ z ∈ S (h a.e), Φ (Ψ z) = z
  start :
    ∀ x ∈ Ioo 0 W,
      ∃ u : ℝ, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[>] 0) (𝓝[S (h a.e)] (u : ℂ))
  fin :
    ∀ x ∈ Ioo 0 W,
      ∃ u ∈ Ioo lo hi,
        Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[<] 1) (𝓝[S (h a.e)] ((u : ℂ) + h a.e * I))
  bot : ∀ u : ℝ, Tendsto (fun z => (Ψ z).im) (𝓝[S (h a.e)] (u : ℂ)) (𝓝 0)
  top :
    ∀ u ∈ Ioo lo hi, Tendsto (fun z => (Ψ z).im) (𝓝[S (h a.e)] ((u : ℂ) + h a.e * I)) (𝓝 1)

lemma one_sub_gt : Tendsto (fun y : ℝ => 1 - y) (𝓝[>] 0) (𝓝[<] 1) :=
  by
  refine
    tendsto_nhdsWithin_iff.2
      ⟨?_,
        eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) => by
          simp only [mem_Iio]
          linarith⟩
  have : Continuous fun y : ℝ => 1 - y := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

lemma one_sub_lt : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) :=
  by
  refine
    tendsto_nhdsWithin_iff.2
      ⟨?_,
        eventually_mem_nhdsWithin.mono fun y (hy : y < 1) => by
          simp only [mem_Ioi]
          linarith⟩
  have : Continuous fun y : ℝ => 1 - y := by fun_prop
  simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds

lemma rt_pt (W x y : ℝ) : rt W (x + y * I) = ((W - x : ℝ) : ℂ) + ((1 - y : ℝ) : ℂ) * I := by
  simp only [rt]; push_cast; ring

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/-- The ordered record obtained from the canonical arc record. -/
noncomputable def Rec.or {a : Arc P h} (R : Rec a) : OR a :=
  ⟨R.lo, R.hi, R.W, R.Φ, R.Ψ, R.lt, R.J_eq, R.q.d, R.q.m, R.q.m', R.q.l, R.q.r, fun _ hx =>
    R.q.start' hx, fun _ hx => R.q.fin' hx, R.q.bot, R.q.top⟩

variable (H : Sys Y F P h)

/-- Reverse the orientation of the ordered canonical arc record. -/
noncomputable def OR.rev {a : Arc P h} (R : OR a) : OR (a.rev H.pos)
    where
  lo := (H.Jv_Ioo a.L.symm (a.N.symm a.L (H.pos _))).choose
  hi := (H.Jv_Ioo a.L.symm (a.N.symm a.L (H.pos _))).choose_spec.choose
  W := R.W
  Φ := fun w => a.T (R.Φ (rt R.W w))
  Ψ := fun z => rt R.W (R.Ψ (a.T' z))
  lt := (H.Jv_Ioo a.L.symm (a.N.symm a.L (H.pos _))).choose_spec.choose_spec.1
  J_eq := (H.Jv_Ioo a.L.symm (a.N.symm a.L (H.pos _))).choose_spec.choose_spec.2
  d :=
    a.L.d.comp (R.d.comp (by unfold rt; fun_prop) fun w hw => rt_bx hw) fun w hw =>
      R.m (rt_bx hw)
  m := fun w hw => a.L.m (R.m (rt_bx hw))
  m' := fun z hz => rt_bx (R.m' (a.L.m' hz))
  l := fun w hw => by rw [a.L.l _ (R.m (rt_bx hw)), R.l _ (rt_bx hw), rt_rt]
  r := fun z hz => by rw [rt_rt, R.r _ (a.L.m' hz), a.L.r _ hz]
  start := fun x hx =>
    by
    obtain ⟨u, hu, h1⟩ := R.fin (R.W - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨v, h2⟩ := a.up H (R.J_eq ▸ hu)
    refine ⟨v, (h2.comp (h1.comp one_sub_gt)).congr fun y => ?_⟩
    simp only [Function.comp, rt_pt]
  fin := fun x hx =>
    by
    obtain ⟨u, h1⟩ := R.start (R.W - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨v, hv, h2⟩ := a.low H u
    refine ⟨v, ?_, (h2.comp (h1.comp one_sub_lt)).congr fun y => ?_⟩
    · exact
        ((H.Jv_Ioo a.L.symm (a.N.symm a.L (H.pos _))).choose_spec.choose_spec.2).subset hv
    · simp only [Function.comp, rt_pt]
  bot := fun u => by
    obtain ⟨v, hv, h1⟩ := (a.rev H.pos).low H u
    have h2 := ((R.top v (R.J_eq.subset hv)).comp h1).const_sub 1
    rw [sub_self] at h2
    exact h2.congr fun z => by simp [rt, Arc.rev]
  top := fun u hu =>
    by
    obtain ⟨v, h1⟩ :=
      (a.rev H.pos).up H
        (((H.Jv_Ioo a.L.symm (a.N.symm a.L (H.pos _))).choose_spec.choose_spec.2).superset
          hu)
    have h2 := ((R.bot v).comp h1).const_sub 1
    rw [sub_zero] at h2
    exact h2.congr fun z => by simp [rt, Arc.rev]

include H in
/-- the points of the upper line outside the closure of `J` stay on the upper line -/
lemma Arc.out (a : Arc P h) {lo hi x : ℝ} (hJ : a.J = Ioo lo hi) (hx : x ∉ Icc lo hi) :
    Tendsto (fun z => (a.T z).im) (𝓝[S (h a.e)] ((x : ℂ) + h a.e * I)) (𝓝 (h a.f)) :=
  by
  obtain ⟨α, β, c, d, C⟩ := H.cf a.L a.N
  have hE0 : 0 < Real.exp (π * x / h a.e) := Real.exp_pos _
  have hα := C.α_pos
  have hβ := C.β_lt
  have hh := C.hh
  have hp := Real.pi_pos
  have p1 : 0 < (-(α * d + β * c) - 1) / (-2 * (α * c)) :=
    div_pos (by linarith) (by linarith)
  have p2 : 0 < (-(α * d + β * c) + 1) / (-2 * (α * c)) :=
    div_pos (by linarith) (by linarith)
  have p12 :
    (-(α * d + β * c) - 1) / (-2 * (α * c)) < (-(α * d + β * c) + 1) / (-2 * (α * c)) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  have hJ' := C.Jv_eq a.L.m
  rw [show Jv (h a.e) (h a.f) a.T = Ioo lo hi from hJ] at hJ'
  have hlog :
    h a.e / π * Real.log ((-(α * d + β * c) - 1) / (-2 * (α * c))) <
      h a.e / π * Real.log ((-(α * d + β * c) + 1) / (-2 * (α * c))) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log p1 p12) (by positivity)
  have hlh : lo < hi := by rw [← nonempty_Ioo, hJ']; exact nonempty_Ioo.2 hlog
  have e1 := congrArg sInf hJ'
  have e2 := congrArg sSup hJ'
  rw [csInf_Ioo hlh, csInf_Ioo hlog] at e1
  rw [csSup_Ioo hlh, csSup_Ioo hlog] at e2
  have e : ∀ v > 0, Real.exp (π * (h a.e / π * Real.log v) / h a.e) = v := fun v hv => by
    rw [show π * (h a.e / π * Real.log v) / h a.e = Real.log v by field_simp,
      Real.exp_log hv]
  have hfac := C.fac hE0
  have h1 : (α * -Real.exp (π * x / h a.e) + β) * (c * -Real.exp (π * x / h a.e) + d) < 0 :=
    by
    have k :
      (α * -Real.exp (π * x / h a.e) + β) * (c * -Real.exp (π * x / h a.e) + d) =
        Real.exp (π * x / h a.e) *
          (α * c * Real.exp (π * x / h a.e) - (α * d + β * c) +
            β * d * (Real.exp (π * x / h a.e))⁻¹) :=
      by field_simp; ring
    rw [k, hfac, mul_div_cancel₀ _ hE0.ne', mul_assoc]
    refine mul_neg_of_pos_of_neg (by linarith) ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : Real.exp (π * x / h a.e) < (-(α * d + β * c) - 1) / (-2 * (α * c)) := by
        rw [← e _ p1, ← e1]; exact Real.exp_lt_exp.2 (by gcongr)
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · have : (-(α * d + β * c) + 1) / (-2 * (α * c)) < Real.exp (π * x / h a.e) := by
        rw [← e _ p2, ← e2]; exact Real.exp_lt_exp.2 (by gcongr)
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h2 := left_ne_zero_of_mul h1.ne
  have h3 := right_ne_zero_of_mul h1.ne
  have h4 := C.toMob.lim C.hh' a.L.m (exp_up C.hh x) h3 h2
  set m := (α * -Real.exp (π * x / h a.e) + β) / (c * -Real.exp (π * x / h a.e) + d) with hm
  have h5 : m < 0 := by
    rcases mul_neg_iff.1 h1 with h | h
    · exact div_neg_of_pos_of_neg h.1 h.2
    · exact div_neg_of_neg_of_pos h.1 h.2
  have h6 := (continuous_im.tendsto _).comp h4
  have h7 : ((h a.f : ℂ) / π * log (m : ℂ)).im = h a.f := by
    rw [show (h a.f : ℂ) / π = ((h a.f / π : ℝ) : ℂ) by push_cast; ring, im_ofReal_mul,
      log_im, arg_ofReal_of_neg h5];
    field_simp
  rw [h7] at h6; exact h6

/-! ## 2. A family of inequivalent arcs -/

section fam
variable {m : ℕ} (A : Fin m → Arc P h) (R : ∀ k, Rec (A k))

/-- the quadrilaterals of both orientations -/
noncomputable def orr : ∀ u : Fin m × Bool, OR (ori H.pos A u)
  | (k, true) => (R k).or
  | (k, false) => (R k).or.rev H

lemma orr_W (u : Fin m × Bool) : (orr H A R u).W = (R u.1).W := by obtain ⟨k, _ | _⟩ := u <;> rfl

/-- the point of the rectangle of `A k` that corresponds to `w` -/
noncomputable def tw (W : ℝ) (b : Bool) (w : ℂ) : ℂ := if b then w else rt W w

lemma tw_bx {W : ℝ} {b : Bool} {w : ℂ} (hw : w ∈ Bx W) : tw W b w ∈ Bx W := by
  cases b; exacts [rt_bx hw, hw]
lemma tw_mid {W : ℝ} {b : Bool} {w : ℂ} (hw : w.re ∈ Ioo 1 (W - 1)) :
    (tw W b w).re ∈ Ioo 1 (W - 1) := by
  cases b
  · simp only [tw, rt, Bool.false_eq_true, ite_false, sub_re, add_re, ofReal_re, I_re,
      mem_Ioo] at hw ⊢;
    constructor <;> linarith [hw.1, hw.2]
  · exact hw

lemma orr_pt (u : Fin m × Bool) {w : ℂ} (hw : w ∈ Bx (R u.1).W) :
    P (ori H.pos A u).e ((orr H A R u).Φ w) =
      P (A u.1).e ((R u.1).Φ (tw (R u.1).W u.2 w)) :=
  by
  obtain ⟨k, _ | _⟩ := u
  · exact (A k).L.c _ ((R k).q.m (rt_bx hw))
  · rfl

variable (hA : ∀ i j, i ≠ j → ¬ (A i).Rel H.pos (A j))
include hA

/-- the middle parts of the rectangles are disjoint and embedded -/
lemma mid (u v : Fin m × Bool) {w w' : ℂ} (h1 : w ∈ Bx (R u.1).W) (h2 : w' ∈ Bx (R v.1).W)
    (k1 : w.re ∈ Ioo 1 ((R u.1).W - 1)) (k2 : w'.re ∈ Ioo 1 ((R v.1).W - 1))
    (he :
      P (ori H.pos A u).e ((orr H A R u).Φ w) = P (ori H.pos A v).e ((orr H A R v).Φ w')) :
    u.1 = v.1 ∧ tw (R u.1).W u.2 w = tw (R v.1).W v.2 w' :=
  by
  rw [orr_pt H A R u h1, orr_pt H A R v h2] at he
  have h3 : u.1 = v.1 := by
    by_contra h3
    exact
      hA _ _ h3
        (meet_rel H (R u.1) (R v.1) (tw_bx h1) (tw_bx h2) (tw_mid k1) (tw_mid k2) he)
  refine ⟨h3, ?_⟩
  obtain ⟨i, s⟩ := u
  obtain ⟨j, t⟩ := v
  obtain rfl : i = j := h3
  exact meet_self H (R i) (tw_bx h1) (tw_bx h2) (tw_mid k1) (tw_mid k2) he

open scoped Classical in
/-- **The incidence inequality.** -/
theorem inc (s : Finset (Fin m)) (hs : ∀ k ∈ s, 2 < (R k).W) (i : ι) :
    ∑ k ∈ s,
        ((if (A k).e = i then 1 else 0) + (if (A k).f = i then 1 else 0)) * ((R k).W - 2) ≤
      1 / h i :=
  by
  have hh := H.pos i
  let Q : Fin m × Bool → Prop := fun u => u.1 ∈ s ∧ (ori H.pos A u).e = i
  let M : Fin m → Set ℂ := fun k => Ioo 1 ((R k).W - 1) ×ℂ Ioo 0 1
  have hMB : ∀ k, M k ⊆ Bx (R k).W := fun k z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  let E : Fin m × Bool → Set ℂ := fun u => if Q u then (orr H A R u).Φ '' M u.1 else ∅
  have hB : ∀ u, Bx (orr H A R u).W = Bx (R u.1).W := fun u => by rw [orr_W]
  have hi : ∀ u, InjOn (orr H A R u).Φ (Bx (R u.1).W) := fun u x hx y hy e => by
    rw [← hB] at hx hy; rw [← (orr H A R u).l x hx, e, (orr H A R u).l y hy]
  have hd : ∀ u, DifferentiableOn ℂ (orr H A R u).Φ (Bx (R u.1).W) := fun u => by
    rw [← hB]
    exact (orr H A R u).d
  have hE : ∀ u, MeasurableSet (E u) := fun u =>
    by
    simp only [E]; split_ifs
    · exact
        (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet.image_of_continuousOn_injOn
          ((hd u).continuousOn.mono (hMB _)) ((hi u).mono (hMB _))
    · exact .empty
  have hS : ∀ u, E u ⊆ S (h i) := fun u =>
    by
    simp only [E]; split_ifs with hq
    · rintro _ ⟨w, hw, rfl⟩; rw [← hq.2]; exact (orr H A R u).m (by rw [hB]; exact hMB _ hw)
    · exact empty_subset _
  have hdj : ∀ u v, ∀ z ∈ E u, ∀ n : ℤ, z + n ∈ E v → u = v ∧ n = 0 := fun u v z hz n hz' =>
    by
    have hzS := hS u hz
    simp only [E] at hz hz'
    split_ifs at hz with hq <;> [skip; exact hz.elim]
    split_ifs at hz' with hq' <;> [skip; exact hz'.elim]
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', hw', e⟩ := hz'
    have he :
      P (ori H.pos A u).e ((orr H A R u).Φ w) = P (ori H.pos A v).e ((orr H A R v).Φ w') :=
      by rw [e, hq.2, hq'.2, (H.af i).per hzS]
    obtain ⟨h1, h2⟩ := mid H A R hA u v (hMB _ hw) (hMB _ hw') hw.1 hw'.1 he
    obtain ⟨k, b⟩ := u
    obtain ⟨l, b'⟩ := v
    obtain rfl : k = l := h1
    by_cases hbb : b = b'
    · subst hbb
      have h3 : w = w' := by
        cases b
        · have := congrArg (rt (R k).W) h2; simpa [tw, rt_rt] using this
        · exact h2
      subst h3
      refine ⟨rfl, ?_⟩
      have : (n : ℂ) = 0 := by linear_combination -e
      exact_mod_cast this
    · exfalso
        -- the lift would be a translation
      have key : ∀ (a : Arc P h), a.e = a.f → ∀ z ∈ S (h a.e), ∀ n : ℤ, a.T z ≠ z + n :=
        by
        rintro ⟨e, f, T, T', L, N⟩ hef z hz n h3
        obtain rfl : e = f := hef
        have h4 :=
          (H.af e).uniq (CoverFacts.convex_S (h e)).isPreconnected L.d.continuousOn (g :=
            fun z => z + n) (by fun_prop) L.m
            (fun x hx => by rw [L.c x hx, (H.af e).per hx]) hz h3
        have h5 := H.pos e
        have h6 : ((h e / 4 : ℝ) : ℂ) * I ∈ S (h e / 2) := by
          simp only [S, mem_ofPred_eq, im_ofReal_mul, I_im, mul_one];
          constructor <;> linarith
        refine N _ h6 ?_
        rw [h4 _ (half_sub h5 h6)]; simpa [S] using h6
      cases b <;> cases b'
      · exact hbb rfl
      · have h3 : rt (R k).W w = w' := h2
        have h5 : (A k).T ((R k).Φ w') + n = (R k).Φ w' :=
          by rw [← h3]; have := e.symm; rw [← h3] at this; exact this
        refine key (A k) (hq'.2.trans hq.2.symm) _ ((R k).q.m (hMB _ hw')) (-n) ?_
        push_cast; linear_combination h5
      · have h3 : w = rt (R k).W w' := h2
        have h5 : (A k).T ((R k).Φ w) = (R k).Φ w + n := by
          have := e; rw [h3]
          rw [h3] at this; exact this
        exact key (A k) (hq.2.trans hq'.2.symm) _ ((R k).q.m (hMB _ hw)) n h5
      · exact hbb rfl
  have hv :
    ∀ u, ENNReal.ofReal (if Q u then ((R u.1).W - 2) * h i ^ 2 else 0) ≤ volume (E u) :=
    fun u => by
    simp only [E]; split_ifs with hq
    · have hW := hs _ hq.1
      have :=
        cross_area (hh := hh) (hd u) (hi u) (fun x hx => ?_) (fun x hx => ?_) (a := 1) (b :=
          (R u.1).W - 1) zero_le_one (by linarith) (by linarith)
      · convert this using 3; ring
      · obtain ⟨c, hc⟩ := (orr H A R u).start x (by rw [orr_W]; exact hx)
        have := (continuous_im.tendsto _).comp (hc.mono_right nhdsWithin_le_nhds)
        rw [ofReal_im] at this
        exact (ev_lo this).1
      · obtain ⟨c, _, hc⟩ := (orr H A R u).fin x (by rw [orr_W]; exact hx)
        have := (continuous_im.tendsto _).comp (hc.mono_right nhdsWithin_le_nhds)
        have e : ((c : ℂ) + h (ori H.pos A u).e * I).im = h i := by rw [hq.2]; simp
        rw [e] at this
        exact (ev_hi this).2
    · simp
  have hnn : ∀ u, 0 ≤ if Q u then ((R u.1).W - 2) * h i ^ 2 else 0 := fun u =>
    by
    split_ifs with hq
    · have := hs _ hq.1; have : 0 < (R u.1).W - 2 := by linarith
      positivity
    · exact le_rfl
  have h1 :=
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hv u).trans (period_area hE hS hdj)
  rw [← ENNReal.ofReal_sum_of_nonneg fun u _ => hnn u, ENNReal.ofReal_le_ofReal_iff hh.le,
    Fintype.sum_prod_type] at h1
  have h2 :
    ∑ k, ∑ b : Bool, (if Q (k, b) then ((R k).W - 2) * h i ^ 2 else 0) =
      h i ^ 2 *
        ∑ k ∈ s,
          ((if (A k).e = i then 1 else 0) + (if (A k).f = i then 1 else 0)) *
            ((R k).W - 2) :=
    by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s),
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_eq_zero (s := Finset.univ.filter (¬· ∈ s))
        (fun k hk => by simp [Q, (Finset.mem_filter.1 hk).2]),
      add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have q1 : Q (k, true) ↔ (A k).e = i := ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    have q2 : Q (k, false) ↔ (A k).f = i := ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    rw [Fintype.sum_bool]; simp only [q1, q2]
    split_ifs <;> ring
  rw [h2] at h1
  rw [le_div_iff₀ hh]
  have h3 :
    h i *
        (h i *
          ∑ k ∈ s,
            ((if (A k).e = i then 1 else 0) + (if (A k).f = i then 1 else 0)) *
              ((R k).W - 2)) ≤
      h i * 1 :=
    by linarith
  linarith [le_of_mul_le_mul_left h3 hh]
end fam

/-! ## 3. Paths that join two ends -/

lemma Arc.Joins.congr {a : Arc P h} {γ γ' : ℝ → ℂ} (j : a.Joins γ)
    (e : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = γ' t) : a.Joins γ' :=
  by
  obtain ⟨g, g1, g2, g3, g4⟩ := j
  exact ⟨g, g1, fun t ht => ⟨(g2 t ht).1, (g2 t ht).2.trans (e t ht)⟩, g3, g4⟩

lemma Arc.Joins.rev {a : Arc P h} {γ : ℝ → ℂ} (j : a.Joins γ) :
    (a.rev H.pos).Joins fun t => γ (1 - t) :=
  by
  obtain ⟨g, g1, g2, g3, g4⟩ := j
  have hI : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine
    ⟨fun t => a.T (g (1 - t)),
      a.L.d.continuousOn.comp (g1.comp (by fun_prop) hI) fun t ht => (g2 _ (hI t ht)).1,
      fun t ht =>
      ⟨a.L.m (g2 _ (hI t ht)).1, (a.L.c _ (g2 _ (hI t ht)).1).trans (g2 _ (hI t ht)).2⟩,
      g4.comp one_sub_gt, ?_⟩
  refine (g3.comp one_sub_lt).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  exact congrArg Complex.im (a.L.l _ (g2 _ (hI t ht)).1).symm

include H in
/-- the ends of the path -/
lemma Arc.Joins.ends {a : Arc P h} {γ : ℝ → ℂ} (j : a.Joins γ) :
    (∀ O ∈ F a.e, ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ O) ∧
      ∀ O ∈ F a.f, ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ O :=
  by
  obtain ⟨g, g1, g2, g3, g4⟩ := j
  constructor
  · intro O hO
    obtain ⟨ε, h1, h2⟩ := (H.af a.e).low O hO
    filter_upwards [g3.eventually_lt_const h1, Ioo_mem_nhdsGT one_pos] with t k1 k2
    rw [← (g2 t k2).2]; exact h2 _ (g2 t k2).1 k1
  · intro O hO
    obtain ⟨ε, h1, h2⟩ := (H.af a.f).low O hO
    filter_upwards [g4.eventually_lt_const h1, Ioo_mem_nhdsLT one_pos] with t k1 k2
    rw [← (g2 t k2).2, ← a.L.c _ (g2 t k2).1]; exact h2 _ (a.L.m (g2 t k2).1) k1
end

lemma ev_delta {Q : ℝ → Prop} :
    ((∀ᶠ t in 𝓝[>] (0 : ℝ), Q t) → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → Q t) ∧
      ((∀ᶠ t in 𝓝[<] (1 : ℝ), Q t) → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → Q t) :=
  by
  constructor
  · intro hq
    obtain ⟨u, h1, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hq
    exact ⟨u, h1, fun t ht hd => h2 ⟨ht.1, hd⟩⟩
  · intro hq
    obtain ⟨u, h1, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hq
    exact ⟨1 - u, by simpa using h1, fun t ht hd => h2 ⟨by linarith, ht.2⟩⟩

/-! ## 4. The paths in `U \ 𝒦` -/

section
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {h₀ : ℝ} {P₀ : ℂ → ℂ} (H : Holes U K) (hR : Annul.ExtRiemann)
  (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
  (hO : OuterCover U (⋃ i, K i) h₀ P₀)
include H hR hA hO

omit [NeZero p] H hR hO in
/-- a neighborhood of `𝒦` that lies in the half strips -/
lemma exists_nhd :
    ∃ O,
      IsOpen O ∧
        (⋃ i, K i) ⊆ O ∧
          ∀ x ∈ O, x ∉ ⋃ i, K i → ∃ i, x ∈ allP P P₀ i '' S (allh h h₀ i / 2) :=
  by
  have hh := fun i => (hA i).pos
  refine
    ⟨⋃ i, (K i ∪ P i '' S (h i / 4)),
      isOpen_iUnion fun i => (hA i).collar.nhd _ (by linarith [hh i]) (by linarith [hh i]),
      iUnion_mono fun i => subset_union_left, fun x hx hn => ?_⟩
  obtain ⟨i, hx⟩ := mem_iUnion.1 hx
  rcases hx with hx | ⟨z, hz, e⟩
  · exact (hn (mem_iUnion.2 ⟨i, hx⟩)).elim
  · exact ⟨some i, z, S_mono (by change h i / 4 ≤ h i / 2; linarith [hh i]) hz, e⟩

omit [NeZero p] H hR hO in
lemma hom_near {G : ℝ × ℝ → ℂ} (hG : AlignM.OHtp (⋃ i, K i) G) :
    ∃ δ > 0,
      ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Ioo (0 : ℝ) 1,
          t < δ ∨ 1 - t < δ → ∃ i, G (s, t) ∈ allP P P₀ i '' S (allh h h₀ i / 2) :=
  by
  obtain ⟨O, o1, o2, o3⟩ := exists_nhd (P₀ := P₀) (h₀ := h₀) hA
  obtain ⟨δ, d1, d2⟩ := hG.src O o1 o2
  obtain ⟨δ', d1', d2'⟩ := hG.tgt O o1 o2
  refine ⟨min δ δ', lt_min d1 d1', fun s hs t ht hd => o3 _ ?_ (hG.avoid s hs t ht)⟩
  rcases hd with hd | hd
  · exact d2 s hs t ht (hd.trans_le (min_le_left _ _))
  · exact d2' s hs t ht (hd.trans_le (min_le_right _ _))

/--
**A path that joins two different ideal intervals is not trivial**, also if both lie over the same
`K i`.
-/
theorem joins_not_triv {a : Arc (allP P P₀) (allh h h₀)} {γ : ℝ → ℂ} (j : a.Joins γ) :
    ¬AlignM.OTriv U (⋃ i, K i) γ := fun ht =>
  by
  obtain ⟨O, o1, o2, o3⟩ := exists_nhd (P₀ := P₀) (h₀ := h₀) hA
  obtain ⟨δ, ⟨G, g1, g2, g3, g4⟩, h1⟩ := ht O o1 o2
  obtain ⟨ε, e1, e2⟩ := hom_near (P₀ := P₀) (h₀ := h₀) hA g1
  exact
    not_triv (sys H hR hA hO) (allCov H hA hO) a g1.cont
      (fun q hq => ⟨g2 _ hq.1 _ hq.2, g1.avoid _ hq.1 _ hq.2⟩) e1 e2
      (j.congr fun t ht => (g3 t ht).symm) fun t ht =>
      o3 _ (by rw [g4 t ht]; exact h1 t ht) (g1.avoid 1 ⟨zero_le_one, le_rfl⟩ t ht)

/-- homotopic paths join equivalent pairs -/
theorem joins_eqv {a b : Arc (allP P P₀) (allh h h₀)} {γ γ' : ℝ → ℂ} (j : a.Joins γ)
    (j' : b.Joins γ') (hh : AlignM.OHomV U (⋃ i, K i) γ γ') : a.Eqv b :=
  by
  obtain ⟨G, g1, g2, g3, g4⟩ := hh
  obtain ⟨ε, e1, e2⟩ := hom_near (P₀ := P₀) (h₀ := h₀) hA g1
  exact
    eqv_of_hom (sys H hR hA hO) (allCov H hA hO) a b g1.cont
      (fun q hq => ⟨g2 _ hq.1 _ hq.2, g1.avoid _ hq.1 _ hq.2⟩) e1 e2
      (j.congr fun t ht => (g3 t ht).symm) (j'.congr fun t ht => (g4 t ht).symm)

theorem joins_opath {a : Arc (allP P P₀) (allh h h₀)} {γ : ℝ → ℂ} (j : a.Joins γ)
    (he : a.e ≠ none) (hf : a.f ≠ none) :
    AlignM.OPath (⋃ i, K i) γ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U :=
  by
  have S := sys H hR hA hO
  obtain ⟨k1, k2⟩ := j.ends S
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 he
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.1 hf
  have nb : ∀ i O, IsOpen O → (⋃ i, K i) ⊆ O → O ∈ allF U K (some i) := fun i O o1 o2 =>
    o1.mem_nhdsSet.2 ((subset_iUnion K i).trans o2)
  obtain ⟨g, g1, g2, -, -⟩ := j
  have hY : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U \ ⋃ i, K i := fun t ht => by
    rw [← (g2 t ht).2]
    exact (S.af a.e).maps (g2 t ht).1
  exact
    ⟨⟨((S.af a.e).diff.continuousOn.comp g1 fun t ht => (g2 t ht).1).congr fun t ht =>
          (g2 t ht).2.symm,
        fun t ht => (hY t ht).2, fun O o1 o2 =>
        ev_delta.1 (k1 O (by rw [hi]; exact nb i O o1 o2)), fun O o1 o2 =>
        ev_delta.2 (k2 O (by rw [hi']; exact nb i' O o1 o2))⟩,
      fun t ht => (hY t ht).1⟩
end

end MLC.CanonProof
