/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuC
public import LeanPool.MandelbrotLocalConnectivity.PtO
public import LeanPool.MandelbrotLocalConnectivity.PtK

/-! # Which strip does an arc end in? III: the outer lines of one bush

`R : S hX → 𝔻 \ X` is the outer cover of the bush itself. An *access* to the base point `0 ∈ X` is
given by a curve `κ` that starts at `0` and is outside `X` afterwards.

* `r_inj`: `R` is injective modulo `z ↦ z + 1` on the whole strip;
* `Acs p R hX κ lam`: `lam` is the lift of `R` to the disk whose end contains the lift of `κ` from
  `0`; `exists_acs`, `acs_shift` (it is unique up to `z ↦ z + n`);
* `acs_step`: **the return map takes the lift for one access to the lift for the next one**, with
  `Φ (z + 2) = Φ z + 1`;
* `outer_near`: **these lifts pass within `C(b, K)` of `0`** at the middle height (Lemma L of
  `notes-review/PartB-widths.md`, for the outer arcs `κ`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt

noncomputable section
namespace MLC.Bus

/-- lifts of curves over an interval -/
lemma curve_univ {Ω : Set ℂ} {p : ℂ → ℂ} (hp : Univ Ω p) (hΩ : IsOpen Ω) {D : Set ℝ}
    (hD : Convex ℝ D) {γ : ℝ → ℂ} (hγ : ContinuousOn γ D) (hm : MapsTo γ D Ω) {t₀ : ℝ}
    (ht : t₀ ∈ D) {u : ℂ} (hu : ‖u‖ < 1) (e : p u = γ t₀) :
    ∃ δ : ℝ → ℂ, ContinuousOn δ D ∧ (∀ t ∈ D, ‖δ t‖ < 1 ∧ p (δ t) = γ t) ∧ δ t₀ = u :=
  by
  have hK : Convex ℝ ((fun t : ℝ => (t : ℂ)) '' D) := hD.linear_image ofRealCLM.toLinearMap
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    hp.lift_convex hΩ hK (g := fun z => γ z.re)
      (hγ.comp (by fun_prop) (by rintro _ ⟨t, ht, rfl⟩; simpa using ht))
      (by rintro _ ⟨t, ht, rfl⟩; simpa using hm ht) (mem_image_of_mem _ ht) hu
      (by simpa using e)
  exact
    ⟨fun t => G t, g1.comp (by fun_prop) fun t ht => mem_image_of_mem _ ht, fun t ht =>
      ⟨g2 _ (mem_image_of_mem _ ht), by simpa using g3 _ (mem_image_of_mem _ ht)⟩, g4⟩

lemma curve_af {Y : Set ℂ} {F : Filter ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AF Y F P h)
    (hY : IsOpen Y) {D : Set ℝ} (hD : Convex ℝ D) {γ : ℝ → ℂ} (hγ : ContinuousOn γ D)
    (hm : MapsTo γ D Y) {t₀ : ℝ} (ht : t₀ ∈ D) {a : ℂ} (ha : a ∈ S h) (e : P a = γ t₀) :
    ∃ δ : ℝ → ℂ, ContinuousOn δ D ∧ (∀ t ∈ D, δ t ∈ S h ∧ P (δ t) = γ t) ∧ δ t₀ = a :=
  by
  have hK : Convex ℝ ((fun t : ℝ => (t : ℂ)) '' D) := hD.linear_image ofRealCLM.toLinearMap
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    af_lift A hY hK (g := fun z => γ z.re)
      (hγ.comp (by fun_prop) (by rintro _ ⟨t, ht, rfl⟩; simpa using ht))
      (by rintro _ ⟨t, ht, rfl⟩; simpa using hm ht) (mem_image_of_mem _ ht) ha
      (by simpa using e)
  exact
    ⟨fun t => G t, g1.comp (by fun_prop) fun t ht => mem_image_of_mem _ ht, fun t ht =>
      ⟨g2 (mem_image_of_mem _ ht), by simpa using g3 _ (mem_image_of_mem _ ht)⟩, g4⟩

/-- a curve on `(0, ε)` that tends to `0`, continued by `0` -/
lemma ext_zero {f : ℝ → ℂ} {ε : ℝ} (hf : ContinuousOn f (Ioo 0 ε))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (fun t => if t = 0 then 0 else f t) (Ico 0 ε) := fun t ht =>
  by
  rcases ht.1.eq_or_lt with rfl | h
  · have : Tendsto (fun t : ℝ => if t = 0 then 0 else f t) (𝓝[>] 0) (𝓝 0) :=
      h0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [ite_eq_right ht.ne'])
    have h2 : ContinuousWithinAt (fun t : ℝ => if t = 0 then 0 else f t) (Ioi 0) 0 := by
      unfold ContinuousWithinAt; simpa using this
    exact
      (continuousWithinAt_insert_self.2 h2).mono fun x hx => (hx.1.eq_or_lt).imp Eq.symm id
  · have h1 : ContinuousAt f t := hf.continuousAt (Ioo_mem_nhds h ht.2)
    exact
      (h1.congr
          (by
            filter_upwards [lt_mem_nhds h] with s hs
            rw [ite_eq_right hs.ne'])).continuousWithinAt

/-- **the lift of the outer cover `R` that belongs to the access `κ`** -/
structure Acs (p R : ℂ → ℂ) (hX : ℝ) (κ : ℝ → ℂ) (lam : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ lam (S hX)
  maps : ∀ z ∈ S hX, ‖lam z‖ < 1
  eq : ∀ z ∈ S hX, p (lam z) = R z
  arc :
    ∃ ε > 0,
      ∃ c : ℝ → ℂ,
        ContinuousOn c (Ioo 0 ε) ∧
          (∀ t ∈ Ioo 0 ε, c t ∈ S hX ∧ R (c t) = κ t) ∧
            Tendsto (fun t => lam (c t)) (𝓝[>] 0) (𝓝 0)

/-- a curve that starts at `0` and leaves `X` at once -/
def Out (X : Set ℂ) (κ : ℝ → ℂ) (ε : ℝ) : Prop :=
  ContinuousOn κ (Ico 0 ε) ∧ κ 0 = 0 ∧ ∀ t ∈ Ioo 0 ε, ‖κ t‖ < 1 ∧ κ t ∉ X

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ}
variable (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

lemma out_x : IsOpen (ball (0 : ℂ) 1 \ X) := isOpen_ball.sdiff H.cont.cpt.isClosed
lemma x_om : ball (0 : ℂ) 1 \ X ⊆ ball 0 1 \ ⋃ j, Y j :=
  sdiff_subset_sdiff_right (iUnion_subset H.holes)

/-- **the outer cover of `X` is injective modulo `1`** -/
theorem r_inj : ∀ z ∈ S hX, ∀ w ∈ S hX, R z = R w → ∃ n : ℤ, w = z + n :=
  by
  have hb : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩
  obtain ⟨m, M, -, A⟩ :=
    Pw.exists_annular_family isOpen_ball hb isBounded_ball (K := fun _ : Unit => X)
      (fun _ => H.cont.cpt) (fun _ => H.cont.conn) (fun _ => H.cont.full)
      (fun _ => H.cont.ntr) (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => H.sub)
      ()
  rw [iUnion_const] at A
  have Mi :=
    Fl.ann isOpen_ball hb isBounded_ball
      (hull_of_compl isBounded_ball (Sides.compl_ball 0 one_pos)) H.sub H.cont.cpt
      H.cont.conn H.cont.full H.cont.ntr A
  have Q := H.aX hER
  have hz₀ := Funnel.mid_mem Q.h_pos
  obtain ⟨w₀, hw₀, e₀⟩ := A.surj _ (Q.maps hz₀)
  obtain ⟨T, t1, t2, t3, t4⟩ :=
    A.lift _ (convex_S hX) R Q.diff.continuousOn Q.maps _ hz₀ w₀ hw₀ e₀
  obtain ⟨T', s1, s2, s3, s4⟩ :=
    af_lift Q (out_x H) (convex_S m) A.diff.continuousOn A.maps hw₀ hz₀ e₀.symm
  have TT : EqOn (fun z => T' (T z)) id (S hX) :=
    af_eq Q (convex_S hX).isPreconnected (s1.comp t1 t2) continuousOn_id
      (fun z hz => s2 (t2 hz)) (fun z hz => by simp only [s3 _ (t2 hz), t3 z hz, id]) hz₀
      (by simp only [t4, s4, id])
  obtain ⟨x, hx⟩ := H.cont.conn.nonempty
  obtain ⟨L, l1, l2, l3⟩ :=
    ac_log A H.cont disjoint_sdiff_right
      (by rw [union_sdiff_cancel H.sub]; exact isOpen_ball) hx
  obtain ⟨N, n1, n2, n3⟩ := outer_log Q H.ring.inj H.cont.cpt H.sub hx
  have T1 : ∀ z ∈ S hX, T (z + 1) = T z + (-1 : ℂ) := fun z hz =>
    by
    have hz1 : z + 1 ∈ S hX := by simpa using add_int_S hz 1
    obtain ⟨n, hn⟩ := Mi _ (t2 hz) _ (t2 hz1) (by rw [t3 z hz, t3 _ hz1, Q.period z hz])
    have h1 :=
      log_incr (convex_S hX).isPreconnected (L := fun z => L (T z)) (L' := N)
        (l1.comp t1 t2) n1 (fun z hz => by rw [l2 _ (t2 hz), t3 z hz, n2 z hz]) hz hz1
    have h2 :=
      shift_int (L := L) (c := -(2 * π * I)) (fun z hz => by rw [l3 z hz]; ring) n _ (t2 hz)
    simp only [hn, h2, n3 z hz] at h1
    have h3 : (2 * π * I : ℂ) * (n + 1) = 0 := by linear_combination -h1
    have h4 : (n : ℂ) = -1 := by
      linear_combination (mul_eq_zero.1 h3).resolve_left two_pi_I_ne
    rw [hn, h4]
  intro z hz w hw he
  obtain ⟨n, hn⟩ := Mi _ (t2 hz) _ (t2 hw) (by rw [t3 z hz, t3 w hw, he])
  have h1 := shift_int T1 (-n) z hz
  have h2 : T w = T (z + (-n : ℤ)) := by rw [hn, h1]; push_cast; ring
  have h3 : T' (T w) = T' (T (z + (-n : ℤ))) := congrArg T' h2
  exact ⟨-n, (TT hw).symm.trans (h3.trans (TT (add_int_S hz (-n))))⟩

/-- the part of an access near `0` is in the domain -/
lemma out_om {κ : ℝ → ℂ} {ε : ℝ} (O : Out X κ ε) :
    MapsTo κ (Ico 0 ε) (ball 0 1 \ ⋃ j, Y j) := fun t ht =>
  by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [O.2.1]; exact ⟨mem_ball_self one_pos, H.zero_Y⟩
  · have := O.2.2 t ⟨h0, ht.2⟩; exact x_om H ⟨mem_ball1.2 this.1, this.2⟩

/-- a lift of `R` through a given point -/
lemma exists_rl {z₀ u : ℂ} (hz : z₀ ∈ S hX) (hu : ‖u‖ < 1) (he : p u = R z₀) :
    ∃ lam : ℂ → ℂ,
      DifferentiableOn ℂ lam (S hX) ∧
        (∀ z ∈ S hX, ‖lam z‖ < 1) ∧ (∀ z ∈ S hX, p (lam z) = R z) ∧ lam z₀ = u :=
  by
  obtain ⟨Λ, a1, a2, a3, -⟩ := H.out_lift one_pos
  obtain ⟨l, hl, e⟩ :=
    exists_lf (H.bd.af_out hER) H.bd.univ (a2 hz) hu (by rw [he, a3 _ hz])
  exact
    ⟨fun z => l (Λ z), hl.1.1.comp a1 a2, fun z hz => hl.1.lt (a2 hz), fun z hz => by
      rw [hl.2 _ (a2 hz), a3 z hz], e⟩

lemma rl_eq {l₁ l₂ : ℂ → ℂ} (h1 : ContinuousOn l₁ (S hX)) (h2 : ContinuousOn l₂ (S hX))
    (h3 : ∀ z ∈ S hX, ‖l₁ z‖ < 1) (h4 : ∀ z ∈ S hX, p (l₁ z) = p (l₂ z)) {z₀ : ℂ}
    (hz : z₀ ∈ S hX) (h0 : l₁ z₀ = l₂ z₀) : ∀ z ∈ S hX, l₁ z = l₂ z :=
  lift_eq (convex_S hX).isPreconnected h1 h2 (fun z hz => H.bd.univ.inj_near (h3 z hz)) h4
    hz h0

/-- **every access has a lift** -/
theorem exists_acs {κ : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε) (O : Out X κ ε) :
    ∃ lam, Acs p R hX κ lam :=
  by
  have ht : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
  have Q := H.aX hER
  obtain ⟨γ, g1, g2, g3⟩ :=
    curve_univ H.bd.univ H.bd.holes.isOpen (convex_Ico 0 ε) O.1 (out_om H O) (t₀ := 0)
      ⟨le_rfl, hε⟩ (u := 0) (by simp) (by rw [H.base, O.2.1])
  have Om : MapsTo κ (Ioo 0 ε) (ball 0 1 \ X) := fun t ht =>
    ⟨mem_ball1.2 (O.2.2 t ht).1, (O.2.2 t ht).2⟩
  obtain ⟨z₀, hz₀, e₀⟩ := Q.surj _ (Om ht)
  obtain ⟨c, c1, c2, c3⟩ :=
    curve_af Q (out_x H) (convex_Ioo 0 ε) (O.1.mono Ioo_subset_Ico_self) Om ht hz₀ e₀
  obtain ⟨lam, l1, l2, l3, l4⟩ :=
    exists_rl H hz₀ (g2 _ (Ioo_subset_Ico_self ht)).1
      (by rw [(g2 _ (Ioo_subset_Ico_self ht)).2, e₀])
  have key : ∀ t ∈ Ioo 0 ε, lam (c t) = γ t :=
    lift_eq isPreconnected_Ioo (l1.continuousOn.comp c1 fun t ht => (c2 t ht).1)
      (g1.mono Ioo_subset_Ico_self) (fun t ht => H.bd.univ.inj_near (l2 _ (c2 t ht).1))
      (fun t ht => by
        simp only [l3 _ (c2 t ht).1, (c2 t ht).2, (g2 _ (Ioo_subset_Ico_self ht)).2])
      ht (by simp only [c3, l4])
  refine ⟨lam, l1, l2, l3, ε, hε, c, c1, c2, ?_⟩
  have h1 : Tendsto γ (𝓝[>] 0) (𝓝 0) :=
    by
    have := (g1 0 ⟨le_rfl, hε⟩).mono (Ioo_subset_Ico_self (a := (0 : ℝ)))
    rw [ContinuousWithinAt, g3, nhdsWithin_Ioo_eq_nhdsGT hε] at this; exact this
  exact h1.congr' (by filter_upwards [Ioo_mem_nhdsGT hε] with t ht; exact (key t ht).symm)

/-- **it is unique**, also for a new parameter of the curve -/
theorem acs_shift {κ : ℝ → ℂ} {σ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (s1 : ContinuousOn σ (Ico 0 δ)) (s0 : σ 0 = 0) (s2 : ∀ t ∈ Ioo 0 δ, 0 < σ t)
    {l₁ l₂ : ℂ → ℂ} (h1 : Acs p R hX κ l₁) (h2 : Acs p R hX (fun t => κ (σ t)) l₂) :
    ∃ n : ℤ, ∀ z ∈ S hX, l₂ z = l₁ (z + n) :=
  by
  obtain ⟨ε₁, e1, c₁, a1, a2, a3⟩ := h1.arc
  obtain ⟨ε₂, e2, c₂, b1, b2, b3⟩ := h2.arc
  have st : Tendsto σ (𝓝[>] 0) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, by filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using s2 t ht⟩
    have := (s1 0 ⟨le_rfl, hδ⟩).mono (Ioo_subset_Ico_self (a := (0 : ℝ)))
    rwa [ContinuousWithinAt, s0, nhdsWithin_Ioo_eq_nhdsGT hδ] at this
  obtain ⟨u, u0 : 0 < u, hu⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset).1 (st (Ioo_mem_nhdsGT e1))
  set r := min u (min δ ε₂) with hr
  have r0 : 0 < r := by positivity
  have ru : ∀ t ∈ Ioo 0 r, σ t ∈ Ioo 0 ε₁ ∧ t ∈ Ioo 0 δ ∧ t ∈ Ioo 0 ε₂ := fun t ht =>
    ⟨hu ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
      ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
      ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  have f1 : ContinuousOn (fun t => l₁ (c₁ (σ t))) (Ioo 0 r) :=
    h1.holo.continuousOn.comp
      (a1.comp (s1.mono fun t ht => Ioo_subset_Ico_self (ru t ht).2.1) fun t ht =>
        (ru t ht).1)
      fun t ht => (a2 _ (ru t ht).1).1
  have f2 : ContinuousOn (fun t => l₂ (c₂ t)) (Ioo 0 r) :=
    h2.holo.continuousOn.comp (b1.mono fun t ht => (ru t ht).2.2) fun t ht =>
      (b2 _ (ru t ht).2.2).1
  have F1 := ext_zero f1 (a3.comp st)
  have F2 := ext_zero f2 b3
  have key :=
    lift_eq isPreconnected_Ico F1 F2 (q := p)
      (fun t ht =>
        H.bd.univ.inj_near
          (by
            rcases ht.1.eq_or_lt with rfl | h0
            · simp
            · rw [ite_eq_right h0.ne']; exact h1.maps _ (a2 _ (ru t ⟨h0, ht.2⟩).1).1))
      (fun t ht => by
        rcases ht.1.eq_or_lt with rfl | h0
        · simp
        · have hh := ru t ⟨h0, ht.2⟩
          simp only [ite_eq_right h0.ne'];
          rw [h1.eq _ (a2 _ hh.1).1, h2.eq _ (b2 _ hh.2.2).1, (a2 _ hh.1).2,
            (b2 _ hh.2.2).2])
      (t₀ := 0) ⟨le_rfl, r0⟩ (by simp) (r / 2) ⟨by linarith, by linarith⟩
  have hh := ru (r / 2) ⟨by linarith, by linarith⟩
  have r2 : r / 2 ≠ 0 := by positivity
  simp only [ite_eq_right r2] at key
  obtain ⟨n, hn⟩ :=
    r_inj H _ (b2 _ hh.2.2).1 _ (a2 _ hh.1).1 (by rw [(a2 _ hh.1).2, (b2 _ hh.2.2).2])
  refine
    ⟨n,
      rl_eq H h2.holo.continuousOn
        (h1.holo.continuousOn.comp (by fun_prop) fun z hz => add_int_S hz n) h2.maps
        (fun z hz => ?_) (b2 _ hh.2.2).1 (by simp only [← hn, key])⟩
  rw [h2.eq z hz, h1.eq _ (add_int_S hz n), ap_int (H.aX hER) n hz]

omit [NeZero q] H in
lemma Acs.add {κ : ℝ → ℂ} {lam : ℂ → ℂ} (h : Acs p R hX κ lam)
    (hR : ∀ z ∈ S hX, ∀ n : ℤ, R (z + n) = R z) (n : ℤ) :
    Acs p R hX κ (fun z => lam (z + n)) :=
  by
  obtain ⟨ε, e1, c, a1, a2, a3⟩ := h.arc
  have ad : MapsTo (fun z : ℂ => z + n) (S hX) (S hX) := fun z hz => add_int_S hz n
  have cn : ∀ t, c t - n + n = c t := fun t => by ring
  refine
    ⟨h.holo.comp (by fun_prop) ad, fun z hz => h.maps _ (ad hz), fun z hz => by
      rw [h.eq _ (ad hz), hR z hz], ε, e1, fun t => c t - n, a1.sub continuousOn_const,
      fun t ht => ?_, by simpa only [cn] using a3⟩
  have h1 : c t - n ∈ S hX := by simpa [sub_eq_add_neg] using add_int_S (a2 t ht).1 (-n)
  exact ⟨h1, by rw [← hR _ h1 n, cn, (a2 t ht).2]⟩

omit H in
/--
**the return map takes the access `κ₂` to the access `κ₁`**: the lift `x` of `κ₂` under the double
map, from the point `a` over `0`, is mapped by `ι` into `κ₁`
-/
def AStep (v a : ℂ) (ι : ℂ → ℂ) (κ₂ κ₁ : ℝ → ℂ) : Prop :=
  ∃ δ > 0,
    ∃ (x : ℝ → ℂ) (σ : ℝ → ℝ),
      ContinuousOn x (Ico 0 δ) ∧
        x 0 = a ∧
          ContinuousOn σ (Ico 0 δ) ∧
            σ 0 = 0 ∧
              ∀ t ∈ Ioo 0 δ, 0 < σ t ∧ ‖x t‖ < 1 ∧ gg v (x t) = κ₂ t ∧ ι (x t) = κ₁ (σ t)

lemma gg_near {x : ℂ} (hx : ‖x‖ < 1) (h0 : x ≠ 0) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (gg v) V :=
  by
  obtain ⟨V, v1, v2, v3⟩ := sq_near h0
  refine
    ⟨V ∩ ball 0 1, v1.inter isOpen_ball, ⟨v2, mem_ball1.2 hx⟩, fun y hy z hz e =>
      v3 hy.1 hz.1 ?_⟩
  rcases H.gg_eq (mem_ball1.1 hy.2) (mem_ball1.1 hz.2) e with h | h
  · simp only [h]
  · simp only [h]; ring

/-- **the step from one access to the next** -/
theorem acs_step {G pr : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) (h1 : Self pr) (h2 : pr 0 = a)
    (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) {κ₁ κ₂ : ℝ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (O : Out X κ₁ ε) (A : AStep v a ι κ₂ κ₁)
    {l₂ : ℂ → ℂ} (hl : Acs p R hX κ₂ l₂) : ∃ l₁ Φ : ℂ → ℂ, Acs p R hX κ₁ l₁ ∧ DifferentiableOn ℂ Φ
        (S hX) ∧ MapsTo Φ (S hX) (S hX) ∧ (∀ z ∈ S hX, l₁ (Φ z) = G (l₂ z)) ∧ ∀ z ∈ S hX,
        Φ (z + 2) = Φ z + 1 := by
  have Q := H.aX hER
  have hz₀ := Funnel.mid_mem Q.h_pos
  have lb : MapsTo l₂ (S hX) (ball 0 1) := fun z hz => mem_ball1.2 (hl.maps z hz)
  have pb : ∀ z ∈ S hX, ‖pr (l₂ z)‖ < 1 := fun z hz => h1.lt (hl.maps z hz)
  have pd : DifferentiableOn ℂ (fun z => pr (l₂ z)) (S hX) := h1.1.comp hl.holo lb
  have gR : ∀ z ∈ S hX, gg v (pr (l₂ z)) = R z := fun z hz => by rw [(h3 _ (hl.maps z hz)).1,
      hl.eq z hz]
  have ιm : MapsTo (fun z => ι (pr (l₂ z))) (S hX) (ball 0 1 \ X) := fun z hz => ⟨H.ι_maps
      (mem_ball1.2 (pb z hz)), fun h => (Q.maps hz).2 (gR z hz ▸ H.ι_sub _ (pb z hz) h)⟩
  obtain ⟨w₀, hw₀, e₀⟩ := Q.surj _ (ιm hz₀)
  obtain ⟨Φ, f1, f2, f3, f4⟩ := Q.lift _ (isOpen_S hX) (convex_S hX) (fun z => ι (pr (l₂ z)))
      (H.ι_holo.comp pd fun z hz => mem_ball1.2 (pb z hz)) ιm _ hz₀ w₀ hw₀ e₀
  obtain ⟨l₁, a1, a2, a3, a4⟩ := exists_rl H (f2 hz₀) (g1.lt (hl.maps _ hz₀)) (by rw [(h3 _
      (hl.maps _ hz₀)).2, f3 _ hz₀])
  have key := rl_eq H (l₁ := fun z => l₁ (Φ z)) (l₂ := fun z => G (l₂ z)) (a1.continuousOn.comp
      f1.continuousOn f2) (g1.1.continuousOn.comp hl.holo.continuousOn lb) (fun z hz => a2 _ (f2
      hz)) (fun z hz => by rw [a3 _ (f2 hz), f3 z hz, (h3 _ (hl.maps z hz)).2]) hz₀ a4
  -- the degree
  have deg : ∀ z ∈ S hX, Φ (z + 2) = Φ z + 1 := by
    obtain ⟨L, L1, L2, L3⟩ := outer_log Q H.ring.inj H.cont.cpt H.sub (H.holes _ H.crit)
    obtain ⟨M, M1, M2, M3⟩ := outer_log Q H.ring.inj H.cont.cpt H.sub (H.holes _ H.ι_crit)
    obtain ⟨E, E1, E2⟩ := den_log H
    obtain ⟨D, D1, D2⟩ := ι_log H (x₀ := 0) (by simp) (H.holes k H.ι_crit)
    obtain ⟨N, N1, N2⟩ := disk_log h1.1 fun u hu h0 => (H.p_ne (mem_ball1.1 hu) (k + 1))
        (by rw [← (h3 u (mem_ball1.1 hu)).1, h0, Wd.gg_zero]; exact H.crit)
    have Rm : MapsTo R (S hX) (ball 0 1) := fun z hz => (Q.maps hz).1
    have Nl : ContinuousOn (fun z => N (l₂ z)) (S hX) := N1.comp hl.holo.continuousOn lb
    intro z hz
    have hz2 : z + (2 : ℤ) ∈ S hX := add_int_S hz 2
    have L4 := shift_int (L := L) (fun z hz => by rw [L3 z hz]) 2 z hz
    have R2 : R (z + (2 : ℤ)) = R z := ap_int Q 2 hz
    have k1 := log_incr (convex_S hX).isPreconnected (L := fun z => 2 * N (l₂ z)) (L' :=
        fun z => L z + E (R z)) (continuousOn_const.mul Nl) (L1.add (E1.comp Q.diff.continuousOn
        Rm))
      (fun z hz => by rw [two_mul, exp_add, exp_add, N2 _ (lb hz), L2 z hz, E2 _ (mem_ball1.1 (Rm
          hz)), ← hl.eq z hz, ← pr_sq H h1 (fun u hu => (h3 u hu).1) (hl.maps z hz)]; ring) hz hz2
    simp only [L4, R2] at k1
    have k2 : N (l₂ (z + (2 : ℤ))) = N (l₂ z) + 2 * π * I :=
      by push_cast at k1 ⊢; linear_combination k1 / 2
    have k3 : pr (l₂ (z + (2 : ℤ))) = pr (l₂ z) := by rw [← N2 _ (lb hz), ← N2 _ (lb hz2), k2,
        exp_add, exp_two_pi_mul_I, mul_one]
    obtain ⟨n, hn⟩ := r_inj H _ (f2 hz) _ (f2 hz2) (by rw [f3 z hz, f3 _ hz2]; simp only [k3])
    have M4 := shift_int (L := M) (fun z hz => by rw [M3 z hz]) n _ (f2 hz)
    have k4 := log_incr (convex_S hX).isPreconnected (L := fun z => M (Φ z)) (L' :=
        fun z => N (l₂ z) + D (pr (l₂ z))) (M1.comp f1.continuousOn f2) (Nl.add (D1.comp
        pd.continuousOn fun z hz => mem_ball1.2 (pb z hz)))
      (fun z hz => by rw [exp_add, N2 _ (lb hz), M2 _ (f2 hz), f3 z hz, ← D2 _ (pb z hz),
          sub_zero]) hz hz2
    simp only [hn, M4, k2, k3] at k4
    have k5 : (2 * π * I : ℂ) * (n - 1) = 0 := by linear_combination k4
    have k6 : (n : ℂ) = 1 := by linear_combination (mul_eq_zero.1 k5).resolve_left two_pi_I_ne
    have := hn; rw [k6] at this; exact_mod_cast this
  -- the access
  obtain ⟨δ, δ0, x, σ, x1, x0, s1, s0, s2⟩ := A
  obtain ⟨ε₂, e2, c, b1, b2, b3⟩ := hl.arc
  set r := min δ ε₂ with hr
  have r0 : 0 < r := lt_min δ0 e2
  have rd : ∀ t ∈ Ioo 0 r, t ∈ Ioo 0 δ ∧ t ∈ Ioo 0 ε₂ := fun t ht => ⟨⟨ht.1, ht.2.trans_le
      (min_le_left _ _)⟩, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩
  have F := ext_zero ((hl.holo.continuousOn.comp b1 fun t ht => (b2 t ht).1).mono fun t ht => (rd
      t ht).2) b3
  have Fb : ∀ t ∈ Ico 0 r, ‖(if t = 0 then 0 else l₂ (c t) : ℂ)‖ < 1 := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp
    · rw [ite_eq_right h0.ne']; exact hl.maps _ (b2 _ (rd t ⟨h0, ht.2⟩).2).1
  have xl : ∀ t ∈ Ico 0 r, ‖x t‖ < 1 ∧ gg v (x t) ∉ Y (k + 1) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [x0]; exact ⟨H.a_lt, by rw [H.gg_a]; exact zero_mem H _⟩
    · have hh := rd t ⟨h0, ht.2⟩
      obtain ⟨-, q1, q2, -⟩ := s2 t hh.1
      exact ⟨q1, by rw [q2, ← (b2 t hh.2).2]; exact fun h => (Q.maps (b2 t hh.2).1).2 (H.holes _ h)⟩
  have xe := lift_eq isPreconnected_Ico (f := x) (g := fun t => pr (if t = 0 then 0 else l₂ (c
      t))) (q := gg v) (x1.mono fun t ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
      (h1.1.continuousOn.comp F fun t ht => mem_ball1.2 (Fb t ht))
    (fun t ht => gg_near H (xl t ht).1 fun h0 => (xl t ht).2 (by rw [h0, Wd.gg_zero]; exact
        H.crit)) (fun t ht => by
      rcases ht.1.eq_or_lt with rfl | h0
      · simp [x0, h2]
      · have hh := rd t ⟨h0, ht.2⟩
        rw [ite_eq_right h0.ne', gR _ (b2 t hh.2).1, (b2 t hh.2).2, (s2 t hh.1).2.2.1]) (t₀ := 0)
            ⟨le_rfl, r0⟩ (by simp [x0, h2])
  have A₁ : Acs p R hX (fun t => κ₁ (σ t)) l₁ := by
    refine ⟨a1, a2, a3, r, r0, fun t => Φ (c t), f1.continuousOn.comp (b1.mono fun t ht => (rd t
        ht).2) fun t ht => (b2 t (rd t ht).2).1, fun t ht => ?_, ?_⟩
    · have hh := rd t ht
      have := xe t ⟨ht.1.le, ht.2⟩
      rw [ite_eq_right ht.1.ne'] at this
      exact ⟨f2 (b2 t hh.2).1, by rw [f3 _ (b2 t hh.2).1, ← this]; exact (s2 t hh.1).2.2.2⟩
    · have := (g1.at (u := 0) (by simp)).continuousAt.tendsto.comp b3
      rw [g0] at this
      exact this.congr' (by filter_upwards [Ioo_mem_nhdsGT e2] with t ht; exact (key _ (b2 t
          ht).1).symm)
  obtain ⟨m, hm⟩ := exists_acs H hε O
  obtain ⟨n, hn⟩ := acs_shift H δ0 s1 s0 (fun t ht => (s2 t ht).1) hm A₁
  exact ⟨fun z => m (z + n), Φ, hm.add (fun z hz n => ap_int Q n hz) n, f1, f2, fun z hz => (hn _
      (f2 hz)).symm.trans (key z hz), deg⟩

end

/--
**Lemma L for the outer arcs**: `κ` = a cycle of accesses to `0` from outside `X`. The lift of the
outer cover for each of them passes near `0` at the middle height, with a constant from `b` and
`K`. The number `r` of accesses does not matter.
-/
theorem outer_near (b : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ,
      ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ)
        (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ)
        (k : ZMod q) (ι e : ℂ → ℂ),
        q ≤ b →
          Wd K X Y h P h₀ P₀ p hX R v a k ι e →
            ∀ (r : ℕ) [NeZero r] (κ : ZMod r → ℝ → ℂ),
              (∀ i, ∃ ε > 0, Out X (κ i) ε) →
                (∀ i, AStep v a ι (κ (i + 1)) (κ i)) →
                  ∀ i,
                    ∀ lam,
                      Acs p R hX (κ i) lam → ∃ z : ℂ, z.im = hX / 2 ∧ dd 0 (lam z) ≤ C :=
  by
  obtain ⟨C, θ, C0, t0, t1, hC⟩ := oneBush b K hK
  obtain ⟨B, hB⟩ := mid (2 * (π * K)) C
  refine
    ⟨3 * max C B / (1 - θ) + 1 + π * K + B,
      fun q _ X Y h P h₀ P₀ p hX R v a k ι e hq H r _ κ hO hS i lam hlam => ?_⟩
  obtain ⟨-, c0, ⟨o, ho, hoC⟩, -, G, pr, g1, g0, p1, p0, gp, gc, -⟩ :=
    hC q X Y h P h₀ P₀ p hX R v a k ι e hq H
  have pK : 0 < π * K := by positivity
  have hh := H.bd.outer.pos
  have hx := H.ring.pos
  have F := H.bd.af_out hER
  have Q := H.aX hER
  obtain ⟨Λ, a1, a2, a3, a4, -⟩ := H.out_lift one_pos
  have hz₀ := Funnel.mid_mem Q.h_pos
  have inv : ∀ {x : ℝ}, 0 < x → 1 / K ≤ x → π / x ≤ π * K := fun {x} h0 h1 =>
    by
    rw [div_le_iff₀ hK] at h1
    rw [div_le_iff₀ h0];
    nlinarith [Real.pi_pos]
      -- each lift of `R` comes from a lift of `P₀`
  have rep :
    ∀ {m : ℂ → ℂ} {κ' : ℝ → ℂ},
      Acs p R hX κ' m → ∃ l ∈ Lfs p P₀ h₀, ∀ z ∈ S hX, l (Λ z) = m z :=
    fun {m κ'} hm =>
    by
    obtain ⟨l, hl, e⟩ :=
      exists_lf F H.bd.univ (a2 hz₀) (hm.maps _ hz₀) (by rw [hm.eq _ hz₀, a3 _ hz₀])
    exact
      ⟨l, hl,
        lift_thr H.bd.univ hx a1 a2 hm.holo (fun z hz => by rw [hm.eq z hz, a3 z hz]) hl hz₀
          e⟩
        -- lifts for one access have one line
  have uni :
    ∀ {l l' m m' : ℂ → ℂ} {κ' : ℝ → ℂ},
      l ∈ Lfs p P₀ h₀ →
        l' ∈ Lfs p P₀ h₀ →
          (∀ z ∈ S hX, l (Λ z) = m z) →
            (∀ z ∈ S hX, l' (Λ z) = m' z) →
              Acs p R hX κ' m → Acs p R hX κ' m' → line l' h₀ ⊆ line l h₀ :=
    fun {l l' m m' κ'} hl hl' e e' hm hm' =>
    by
    obtain ⟨n, hn⟩ :=
      acs_shift H (σ := id) (δ := 1) one_pos continuousOn_id rfl (fun t ht => ht.1) hm hm'
    have k1 : ∀ z ∈ S h₀, l' z = l (z + n) :=
      lift_eq (convex_S h₀).isPreconnected hl'.1.1.continuousOn
        (hl.1.1.continuousOn.comp (by fun_prop) fun z hz => add_int_S hz n)
        (fun z hz => H.bd.univ.inj_near (hl'.1.lt hz))
        (fun z hz => by rw [hl'.2 z hz, hl.2 _ (add_int_S hz n), ap_int F n hz]) (a2 hz₀)
        (by rw [e' _ hz₀, hn _ hz₀, ← e _ (add_int_S hz₀ n), equi_int a4 n _ hz₀])
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z + n, by simpa using hz, (k1 z (mid_mem' hh hz)).symm⟩
  choose m hm using fun i =>
    (let ⟨ε, e0, O⟩ := hO i;
      exists_acs H e0 O :
      ∃ m, Acs p R hX (κ i) m)
  choose L hL hLm using fun i => rep (hm i)
  have hc : ∀ i : ℕ, ((i + r : ℕ) : ZMod r) = i := fun i => by simp
  have key :=
    cycL (n := r) (C := max C B) (L := fun i : ℕ => line (L i) h₀) (H := Hull h P h₀ P₀ p)
      (NeZero.pos r) g1 g0 t0 t1 ho (hoC.trans (le_max_left _ _))
      (fun u hu => mem_ball1.2 hu.1) ?_ (fun i => ⟨?_, ?_⟩) (fun i => by simp only [hc])
      fun i => ?_
  · obtain ⟨x, hx1, hx2⟩ := key i.val
    simp only [ZMod.natCast_val, ZMod.cast_id', id] at hx1
    obtain ⟨l, hl, hlm⟩ := rep hlam
    obtain ⟨ζ, z1, rfl⟩ := uni hl (hL i) hlm (hLm i) hlam (hm i) hx1
    have z1 : ζ.im = h₀ / 2 := z1
    set z₀ : ℂ := ((hX / 2 : ℝ) : ℂ) * I
    set n := ⌊ζ.re - (Λ z₀).re⌋ with hn
    have im0 : (z₀ + n).im = hX / 2 := by simp [z₀]
    have w1 : Λ (z₀ + n) = Λ z₀ + n := equi_int a4 n _ hz₀
    have wS := a2 (add_int_S hz₀ n)
    have wS1 : Λ (z₀ + n) + 1 ∈ S h₀ := by simpa using add_int_S wS 1
    have k1 := equi_move hx a1 a2 a4 hl.1 im0 1
    simp only [Int.cast_one, abs_one, mul_one] at k1
    have k2 := hB h₀ hh c0 l hl.1 _ wS (k1.trans (by linarith [inv hx H.ringh]))
    have k3 := step hh hl.1 (Λ (z₀ + n)).re ζ.re
    rw [show (ζ.re + h₀ / 2 * I : ℂ) = ζ from (eq_mid z1).symm] at k3
    have k4 : |(Λ (z₀ + n)).re - ζ.re| ≤ 1 :=
      by
      have f1 := Int.floor_le (ζ.re - (Λ z₀).re);
      have f2 := Int.lt_floor_add_one (ζ.re - (Λ z₀).re)
      rw [w1, abs_le]; simp only [add_re, intCast_re]; rw [← hn] at f1 f2;
      constructor <;> linarith
    have k5 : π / h₀ * |(Λ (z₀ + n)).re - ζ.re| ≤ π * K :=
      (mul_le_mul (inv hh H.h₀_ge) k4 (abs_nonneg _) pK.le).trans (mul_one _).le
    have mS : ((Λ (z₀ + n)).re + h₀ / 2 * I : ℂ) ∈ S h₀ := mid_mem' hh (by simp)
    refine ⟨z₀ + n, im0, ?_⟩
    rw [← hlm _ (add_int_S hz₀ n)]
    have n1 := hl.1.lt wS; have n2 := hl.1.lt mS; have n3 := hl.1.lt (mid_mem' hh z1)
    have d1 := dd_tri (a := 0) (by simp) n3 n1
    have d2 := dd_tri n3 n2 n1
    rw [dd_comm (l ζ) (l ((Λ (z₀ + n)).re + h₀ / 2 * I)), k3,
      dd_comm (l ((Λ (z₀ + n)).re + h₀ / 2 * I)) (l (Λ (z₀ + n)))] at d2
    linarith
  · exact fun x hx y hy =>
      lipConv g1 (hullConv (fun j => (H.bd.inner j).pos) H.bd.outer.pos) t0 gc hx hy
  · exact H.bd.line_hull hER (e := none) (hL i)
  · exact ⟨_, ((h₀ : ℝ) / 2 * I : ℂ), by simp, rfl⟩
  · obtain ⟨ε, e0, O⟩ := hO i
    have e1 : ((i + 1 : ℕ) : ZMod r) = i + 1 := by push_cast; rfl
    simp only [e1]
    obtain ⟨m₁, Φ, hm₁, f1, f2, f3, f4⟩ :=
      acs_step H g1 g0 p1 p0 gp e0 O (hS i) (hm (i + 1))
    obtain ⟨l', hl', hl'm⟩ := rep hm₁
    obtain ⟨l'', hl'', hf⟩ :=
      H.foll_out p1 (fun u hu => (gp u hu).1) g1 (fun u hu => (gp u hu).2) (hL (i + 1))
    have hf' : Foll G (L (i + 1)) l' h₀ h₀ 2 :=
      foll_of_pt H.bd.univ F.period g1 (hL (i + 1)).1 hl'
        (fun z hz => by
          obtain ⟨ζ, y1, y2, y3⟩ := hf z hz
          have y4 : ζ + 1 ∈ S h₀ := by simpa using add_int_S y1 1
          rw [← y2, ← y3, hl''.2 _ y1, hl''.2 _ y4, F.period _ y1])
        ⟨_, a2 hz₀, _, a2 (f2 hz₀), by rw [hl'm _ (f2 hz₀), f3 _ hz₀, hLm _ _ hz₀],
          by
          have two : ∀ z ∈ S hX, l' (Λ (Φ z) + 1) = G (L (i + 1) (Λ z + (2 : ℕ))) :=
            fun z hz =>
            by
            have y4 : z + 2 ∈ S hX := by simpa using add_int_S hz 2
            have y5 := equi_int a4 2 z hz
            push_cast at y5 ⊢
            rw [← a4 _ (f2 hz), ← f4 z hz, hl'm _ (f2 y4), f3 _ y4, ← y5, hLm _ _ y4]
          exact two _ hz₀⟩
    refine fun x hx => ?_
    obtain ⟨x', q1, q2⟩ :=
      foll_near (C := 2 * (π * K)) g1 hh (hL (i + 1)).1 hf'
        (by have := inv hh H.h₀_ge; push_cast; linarith)
        (fun z hz hd => (hB _ hh c0 _ hl'.1 z hz hd).trans (le_max_right C B)) x hx
    exact ⟨x', uni (hL i) hl' (hLm i) hl'm (hm i) hm₁ q1, q2⟩

end MLC.Bus
