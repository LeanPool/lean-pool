/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxH
public import LeanPool.MandelbrotLocalConnectivity.WyL

/-!
# Waves, E6, part B: the strips of plane sets

`E` is a full continuum in the filled Julia set, `Ω = {G_c < 1}`, `Q : S h → Ω ∖ E` the cover
(`Wy.Dsk c Ω id E Q h`).

* `prop_top`, `low_top`: the cover is proper at the top.
* **`exists_la`**: all rays have lifts `Λ θ` to the strip, which go to the top, and **`Λ (θ + 1) =
  Λ θ - 1`**: the marks run against the angles. (The sign comes from `lift_bd`, for the strip read
  from the top to the bottom.)
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Lit
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ} {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ}

/-! ## 1. The disk `Ω` -/

lemma om1 {z : ℂ} : z ∈ Om c 0 ↔ Gr c z < 1 := by rw [mem_Om, neg_zero, Real.rpow_zero]

lemma fill_om : fill c ⊆ Om c 0 := fun z hz => by
  rw [Tn.fill_eq] at hz
  rw [om1, show Gr c z = 0 from hz]
  exact one_pos

lemma rb_om (hc : c ∈ M) (θ : ℝ) {s : ℝ} (hs : 0 < s) : Rb c θ s ∈ Om c 0 ↔ s < 1 := by
  rw [om1, Btt.Rb_gr hc θ hs]

lemma rb_fill (hc : c ∈ M) (θ : ℝ) {s : ℝ} (hs : 0 < s) : Rb c θ s ∉ fill c := (dynM hc).esc θ s hs

/-- the plane strip of a full continuum -/
theorem exists_dsk (hc : c ∈ M) (h1 : IsCompact E) (h2 : IsConnected E)
    (h3 : IsPreconnected Eᶜ) (h4 : E.Nontrivial) (h5 : E ⊆ fill c) :
    ∃ h q, Dsk c (Om c 0) id E q h :=
  by
  have h0 : Gr c 0 = 0 := Btt.Gr_M hc
  have hO : IsConnected (Om c 0) := ⟨⟨0, by rw [om1, h0]; exact one_pos⟩, Om_conn h0 0⟩
  have hH : Unif.Hull (Om c 0) := fun K hK hKc x hx hb =>
    Om_hull c 0 K hK hKc _ hKc.isClosed.isOpen_compl.connectedComponentIn
      ⟨x, mem_connectedComponentIn hx⟩ hb (frontier_comp_subset hKc.isClosed x)
      (subset_closure (mem_connectedComponentIn hx))
  obtain ⟨h, q, A⟩ :=
    exists_ac (isOpen_Om c 0) hO (Om_bdd c 0) (h5.trans fill_om) h1 h2 h3 h4
  exact
    ⟨h, q, isOpen_Om c 0, hO, Om_bdd c 0, hH, differentiableOn_id, fun z _ => by simp,
      ⟨Om c 0, isOpen_Om c 0, h5.trans fill_om, Subset.rfl, injOn_id _⟩, h1, h2, h3, h4, by
      rwa [image_id], A,
      Fl.ann (isOpen_Om c 0) hO (Om_bdd c 0) hH (h5.trans fill_om) h1 h2 h3 h4 A⟩

/-! ## 2. The cover is proper at the top -/

lemma prop_top (C : Dsk c (Om c 0) id E q h) {κ : Set ℂ} (hκ : IsCompact κ)
    (hκO : κ ⊆ Om c 0) : ∃ ε > 0, ∀ z ∈ S h, q z ∈ κ → z.im < h - ε :=
  by
  have A := C.ac
  have loc : ∀ w ∈ κ, ∃ N ∈ 𝓝 w, ∃ ε > 0, ∀ z ∈ S h, q z ∈ N → z.im < h - ε := fun w hw =>
    by
    by_cases hwE : w ∈ E
    · obtain ⟨O, o1, o2, o3⟩ := A.onto (h / 2) (half_pos A.h_pos)
      refine ⟨O, o1.mem_nhds (o2 hwE), h / 2, half_pos A.h_pos, fun z hz hzO => ?_⟩
      obtain ⟨u, u1, u2, u3⟩ := o3 _ hzO (A.maps hz).2
      obtain ⟨i, rfl⟩ := C.fib _ u1 _ hz u3
      have : (u + i : ℂ).im = u.im := by simp
      rw [this]; linarith
    · have hO : IsOpen (Om c 0 \ E) := (isOpen_Om c 0).sdiff C.cpt.isClosed
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hO w ⟨hκO hw, hwE⟩
      obtain ⟨a, ha, e⟩ := A.surj w ⟨hκO hw, hwE⟩
      obtain ⟨G, g1, g2, g3, g4⟩ :=
        A.lift (ball w r) (convex_ball w r) id continuousOn_id hr w (mem_ball_self r0) a ha
          e
      have h1 : ∀ᶠ u in 𝓝 w, (G u).im < (a.im + h) / 2 :=
        by
        have :=
          (continuous_im.continuousAt.comp (g1.continuousAt (ball_mem_nhds w r0))).tendsto
        rw [Function.comp_apply, g4] at this
        exact this.eventually_lt_const (by linarith [ha.2])
      refine
        ⟨_, inter_mem h1 (ball_mem_nhds w r0), (h - a.im) / 2, by linarith [ha.2],
          fun z hz ⟨hz1, hz2⟩ => ?_⟩
      obtain ⟨i, hi⟩ := C.fib _ (g2 hz2) _ hz (g3 _ hz2)
      have : z.im = (G (q z)).im := by simpa using congrArg Complex.im hi
      rw [this]; have h2 : (G (q z)).im < (a.im + h) / 2 := hz1; linarith
  choose! N n1 ε n2 n3 using loc
  obtain ⟨t, t1, t2⟩ := hκ.elim_nhds_subcover N n1
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨1, one_pos, fun z _ hz => by simpa using t2 hz⟩
  · refine
      ⟨t.inf' ht ε, (Finset.lt_inf'_iff _).2 fun w hw => n2 w (t1 w hw), fun z hz hzκ => ?_⟩
    obtain ⟨w, hw, h2⟩ := mem_iUnion₂.1 (t2 hzκ)
    have h3 := n3 w (t1 w hw) z hz h2
    have h4 := Finset.inf'_le ε hw
    linarith

lemma low_top (C : Dsk c (Om c 0) id E q h) {ε : ℝ} (hε : 0 < ε) :
    ∃ m < 1, ∀ z ∈ S h, z.im ≤ h - ε → Gr c (q z) ≤ m :=
  by
  have A := C.ac
  have hGc : Continuous (Gr c) := Gr_continuous c
  obtain ⟨ε₁, e1, e2⟩ :=
    A.low {z | Gr c z < 1 / 2} (isOpen_lt hGc continuous_const) fun z hz =>
      by
      have h1 := C.fill (mem_image_of_mem id hz)
      rw [Tn.fill_eq] at h1; change Gr c z < 1 / 2; rw [show Gr c z = 0 from h1]; norm_num
  set B : Set ℂ := Icc 0 1 ×ℂ Icc (ε₁ / 2) (h - ε) with hB
  have hBS : B ⊆ S h := fun z hz =>
    ⟨by linarith [(mem_reProdIm.1 hz).2.1], by linarith [(mem_reProdIm.1 hz).2.2]⟩
  have hBc : IsCompact B := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨m, m1, m2⟩ : ∃ m < 1, ∀ z ∈ B, Gr c (q z) ≤ m :=
    by
    rcases B.eq_empty_or_nonempty with e | hne
    · exact ⟨0, one_pos, fun z hz => by rw [e] at hz; exact absurd hz (notMem_empty _)⟩
    · obtain ⟨z₀, h1, h2⟩ :=
        hBc.exists_isMaxOn hne (hGc.comp_continuousOn (A.diff.continuousOn.mono hBS))
      exact ⟨_, om1.1 (A.maps (hBS h1)).1, fun z hz => h2 hz⟩
  refine ⟨max m (1 / 2), max_lt m1 (by norm_num), fun z hz hz' => ?_⟩
  by_cases h1 : z.im < ε₁
  · exact le_max_of_le_right (e2 z hz h1).le
  · refine le_max_of_le_left ?_
    have h2 : z + ((-⌊z.re⌋ : ℤ) : ℂ) ∈ B :=
      by
      refine mem_reProdIm.2 ⟨?_, ?_⟩
      · simp only [add_re, intCast_re]; push_cast;
        constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
      · simp only [add_im, intCast_im, add_zero]; exact ⟨by linarith, hz'⟩
    have := m2 _ h2
    rwa [Pw.per_int A.period _ z hz] at this

/-! ## 3. The lifts of the rays -/

/-- the lifts of the rays to the strip -/
structure La (c : ℂ) (E : Set ℂ) (q : ℂ → ℂ) (h : ℝ) (Λ : ℝ → ℝ → ℂ) : Prop where
  hc : c ∈ M
  dsk : Dsk c (Om c 0) id E q h
  cont : ContinuousOn (fun p : ℝ × ℝ => Λ p.1 p.2) (univ ×ˢ Ioo 0 1)
  mem : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, Λ θ s ∈ S h
  eq : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, q (Λ θ s) = Rb c θ s
  per : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, Λ (θ + 1) s = Λ θ s - 1
  top : ∀ θ, Tendsto (fun s => (Λ θ s).im) (𝓝[<] 1) (𝓝 h)

/-- the rays as a map of the strip of height `1 / 2π` -/
lemma rb_strip (θ s : ℝ) :
    Rb c θ s = Btt.Yb (exp (-(2 * π * I) * (-θ + (s / (2 * π) : ℝ) * I))) c :=
  by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Btt.Rb, Crossing.rayG]
  congr 2
  push_cast
  field_simp
  linear_combination (s : ℂ) * I_sq

theorem exists_la (hc : c ∈ M) (C : Dsk c (Om c 0) id E q h) : ∃ Λ, La c E q h Λ := by
  have A := C.ac
  have hπ := Real.pi_pos
  set h₀ : ℝ := 1 / (2 * π) with hh₀
  have h0p : 0 < h₀ := by positivity
  set g : ℂ → ℂ := fun z => Btt.Yb (exp (-(2 * π * I) * z)) c with hg
  have gR : ∀ z ∈ S h₀, g z = Rb c (-z.re) (2 * π * z.im) := fun z _ => by
    rw [rb_strip, hg]; simp only []
    congr 3
    apply Complex.ext
    · simp
    · rw [add_im, im_ofReal_mul]; simp
  have hs : ∀ z ∈ S h₀, 2 * π * z.im ∈ Ioo (0 : ℝ) 1 := fun z hz => ⟨mul_pos (by positivity) hz.1,
      by have := hz.2; rw [hh₀, lt_div_iff₀ (by positivity)] at this; linarith⟩
  have gm : MapsTo g (S h₀) (Om c 0 \ E) := fun z hz => by
    rw [gR z hz]
    exact ⟨(rb_om hc _ (hs z hz).1).2 (hs z hz).2, fun h1 => rb_fill hc _ (hs z hz).1 (by
        simpa using C.fill (mem_image_of_mem id h1))⟩
  have gd : DifferentiableOn ℂ g (S h₀) := (Btt.boett hc).diff.comp (by fun_prop) fun z hz => by
    change 1 < ‖exp _‖
    rw [norm_exp]; refine Real.one_lt_exp_iff.2 ?_
    have : (-(2 * π * I) * z).re = 2 * π * z.im := by simp
    rw [this]; exact (hs z hz).1
  obtain ⟨a, ha, e⟩ := A.surj _ (gm (Funnel.mid_mem h0p))
  obtain ⟨χ, c1, c2, c3, -⟩ := A.lift (S h₀) (convex_S h₀) g gd.continuousOn gm _ (Funnel.mid_mem
      h0p) a ha e
  have cd : DifferentiableOn ℂ χ (S h₀) := A.lift_diff (isOpen_S h₀) gd c1 c2 c3
  have gp : ∀ z ∈ S h₀, g (z + 1) = g z := fun z hz => by
    rw [gR _ (Fl.add_one_mem hz), gR z hz]
    have := Btt.Rb_per c (-z.re - 1) (2 * π * z.im)
    rw [sub_add_cancel] at this
    simp only [add_re, one_re, add_im, one_im, add_zero]; rw [show -(z.re + 1) = -z.re - 1 by
        ring]; exact this.symm
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ z ∈ S h₀, χ (z + 1) = χ z + d :=
    int_diff (convex_S h₀).isPreconnected (f := fun z => χ (z + 1)) (g := χ) (c1.comp (by
        fun_prop) fun z hz => Fl.add_one_mem hz) c1 (fun z hz => by
      obtain ⟨n, hn⟩ := C.fib _ (c2 hz) _ (c2 (Fl.add_one_mem hz)) (by rw [c3 _ hz,
          c3 _ (Fl.add_one_mem hz), gp z hz])
      rw [hn, ex_add]) ⟨_, Funnel.mid_mem h0p⟩
  have ctop : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h₀, h₀ - δ < z.im → h - ε < (χ z).im := fun ε hε => by
    obtain ⟨m, m1, m2⟩ := low_top C hε
    refine ⟨h₀ * (1 - m), mul_pos h0p (by linarith), fun z hz hz' => ?_⟩
    by_contra! hcon
    have h1 := m2 _ (c2 hz) hcon
    rw [c3 z hz, gR z hz, Btt.Rb_gr hc _ (hs z hz).1] at h1
    have h2 : 2 * π * h₀ = 1 := by rw [hh₀]; field_simp
    have h3 : 2 * π * (h₀ - h₀ * (1 - m)) < 2 * π * z.im := mul_lt_mul_of_pos_left hz' (by
        positivity)
    nlinarith
  -- the sign
  have fl : ∀ {h : ℝ} {z : ℂ}, z ∈ S h → (h : ℂ) * I - z ∈ S h := fun {h z} hz => by
    have : ((h : ℂ) * I - z).im = h - z.im := by simp
    exact ⟨by rw [this]; linarith [hz.2], by rw [this]; linarith [hz.1]⟩
  have hdp : 0 < d := by
    refine (lift_bd (χ := fun z => (h : ℂ) * I - χ ((h₀ : ℂ) * I - z)) h0p A.h_pos ?_ (fun z hz =>
        fl (c2 (fl hz))) (d := d) (fun z hz => ?_) fun η hη => ?_).1
    · exact (differentiableOn_const _).sub (cd.comp (by fun_prop) fun z hz => fl hz)
    · have h1 : (h₀ : ℂ) * I - (z + 1) ∈ S h₀ := fl (Fl.add_one_mem hz)
      have h2 := hd _ h1
      rw [show (h₀ : ℂ) * I - (z + 1) + 1 = h₀ * I - z by ring] at h2
      simp only [h2]; ring
    · obtain ⟨δ, d1, d2⟩ := ctop η hη
      refine ⟨δ, d1, fun z hz hz' => ?_⟩
      have h1 : ((h₀ : ℂ) * I - z).im = h₀ - z.im := by simp
      have h2 : ((h : ℂ) * I - χ (h₀ * I - z)).im = h - (χ (h₀ * I - z)).im := by simp
      rw [h2]; linarith [d2 _ (fl hz) (by rw [h1]; linarith)]
  -- `χ` is injective
  have ray_eq : ∀ z ∈ S h₀, ∀ w ∈ S h₀, g z = g w → ∃ n : ℤ, w = z + n := fun z hz w hw h1 => by
    rw [gR z hz, gR w hw] at h1
    obtain ⟨h2, n, hn⟩ := (Btt.Rb_inj hc (hs z hz).1 (hs w hw).1).1 h1
    refine ⟨-n, Complex.ext ?_ ?_⟩
    · simp only [add_re, intCast_re]; push_cast; linarith
    · simp only [add_im, intCast_im, add_zero]; exact (mul_left_cancel₀ (by positivity) h2).symm
  have ci : InjOn χ (S h₀) := fun z hz w hw e => by
    obtain ⟨n, h3⟩ := ray_eq z hz w hw (by rw [← c3 z hz, e, c3 w hw])
    have h4 := Funnel.per_int (f := χ) (c := d) hd hz n
    rw [← h3, ← e] at h4
    have h5 : (n : ℂ) * d = 0 := by linear_combination -h4
    rcases mul_eq_zero.1 h5 with h6 | h6
    · rw [h3, h6, add_zero]
    · exact absurd (Int.cast_eq_zero.1 h6) hdp.ne'
  -- the degree
  have hd1 : d = 1 := by
    by_contra hne
    obtain ⟨ε, e0, he⟩ := prop_top C (Tn.fill_compact hc) fill_om
    have hop : ∀ G ⊆ S h₀, IsOpen G → IsOpen (χ '' G) := by
      rcases (cd.analyticOnNhd (isOpen_S h₀)).is_constant_or_isOpen (convex_S h₀).isPreconnected
          with ⟨w, hw⟩ | h1
      · have h1 := ci (Funnel.mid_mem h0p) (Fl.add_one_mem (Funnel.mid_mem h0p)) (by rw [hw _
          (Funnel.mid_mem h0p), hw _ (Fl.add_one_mem (Funnel.mid_mem h0p))])
        exact absurd (left_eq_add.1 h1) one_ne_zero
      · exact h1
    set P : ℤ → Set ℂ := fun j => (fun z => z + j) '' (χ '' S h₀) with hP
    have Po : ∀ j, IsOpen (P j) := fun j => (Homeomorph.addRight (j : ℂ)).isOpenMap _ (hop _
        Subset.rfl (isOpen_S h₀))
    have Pmem : ∀ j w, w ∈ P j ↔ ∃ z ∈ S h₀, χ z + j = w := fun j w => by
      simp only [hP, image_image]; rfl
    have cov : ∀ w ∈ S h, h - ε ≤ w.im → ∃ j, w ∈ P j := fun w hw hw' => by
      have h1 : q w ∉ fill c := fun h2 => absurd (he w hw h2) (not_lt.2 hw')
      obtain ⟨θ, s, s0, h2⟩ := ray_pt hc h1
      have s1 : s < 1 := (rb_om hc θ s0).1 (h2 ▸ (A.maps hw).1)
      have h3 : (-θ + (s / (2 * π) : ℝ) * I : ℂ) ∈ S h₀ := by
        have : (-θ + (s / (2 * π) : ℝ) * I : ℂ).im = s / (2 * π) :=
            by rw [add_im, im_ofReal_mul]; simp
        exact ⟨by rw [this]; positivity, by rw [this, hh₀]; exact div_lt_div_of_pos_right s1 (by
            positivity)⟩
      obtain ⟨j, hj⟩ := C.fib _ (c2 h3) _ hw (by rw [c3 _ h3, h2, rb_strip])
      exact ⟨j, (Pmem _ _).2 ⟨_, h3, hj.symm⟩⟩
    have same : ∀ j k w, w ∈ P j → w ∈ P k → d ∣ j - k := fun j k w h1 h2 => by
      obtain ⟨z, hz, e1⟩ := (Pmem _ _).1 h1; obtain ⟨z', hz', e2⟩ := (Pmem _ _).1 h2
      obtain ⟨n, h3⟩ := ray_eq z hz z' hz' (by rw [← c3 z hz, ← c3 z' hz', ← Pw.per_int A.period j
          _ (c2 hz), ← Pw.per_int A.period k _ (c2 hz'), e1, e2])
      have h4 := Funnel.per_int (f := χ) (c := d) hd hz n
      rw [← h3] at h4
      have h5 : ((j - k : ℤ) : ℂ) = ((n * d : ℤ) : ℂ) := by push_cast; linear_combination e1 - e2
          + h4
      exact ⟨n, by rw [Int.cast_injective h5]; ring⟩
    set T : Set ℂ := {w | h - min ε h < w.im ∧ w.im < h} with hT
    have T1 : T ⊆ S h := fun w hw => ⟨by linarith [hw.1, min_le_right ε h], hw.2⟩
    have T2 : IsPreconnected T := ((convex_Ioo (h - min ε h) h).linear_preimage imLm).isPreconnected
    obtain ⟨δ, d1, d2⟩ := ctop (min ε h) (lt_min e0 A.h_pos)
    have hz1 : (((max (h₀ - δ / 2) (h₀ / 2) : ℝ) : ℂ) * I) ∈ S h₀ ∧ h₀ - δ < (((max (h₀ - δ / 2)
        (h₀ / 2) : ℝ) : ℂ) * I).im := by
      have : (((max (h₀ - δ / 2) (h₀ / 2) : ℝ) : ℂ) * I).im = max (h₀ - δ / 2) (h₀ / 2) :=
          by rw [im_ofReal_mul]; simp
      exact ⟨⟨by rw [this]; exact lt_max_of_lt_right (by linarith),
          by rw [this]; exact max_lt (by linarith) (by linarith)⟩,
          by rw [this]; exact lt_max_of_lt_left (by linarith)⟩
    set z₁ := (((max (h₀ - δ / 2) (h₀ / 2) : ℝ) : ℂ) * I)
    have w1 : χ z₁ ∈ T := ⟨d2 _ hz1.1 hz1.2, (c2 hz1.1).2⟩
    have w2 : χ z₁ + 1 ∈ T := by
      have : (χ z₁ + 1).im = (χ z₁).im := by simp
      exact ⟨by rw [this]; exact w1.1, by rw [this]; exact w1.2⟩
    have p1 : χ z₁ ∈ P 0 := (Pmem _ _).2 ⟨z₁, hz1.1, by simp⟩
    have p2 : χ z₁ + 1 ∈ P 1 := (Pmem _ _).2 ⟨z₁, hz1.1, by simp⟩
    have n1 : ¬ d ∣ 1 := fun h1 => hne (Int.eq_one_of_dvd_one hdp.le h1)
    obtain ⟨w, hw, h1, h2⟩ := T2 (⋃ j ∈ {j : ℤ | d ∣ j}, P j) (⋃ j ∈ {j : ℤ | ¬ d ∣ j}, P j)
        (isOpen_biUnion fun j _ => Po j) (isOpen_biUnion fun j _ => Po j) (fun w hw => by
      obtain ⟨j, hj⟩ := cov w (T1 hw) (by linarith [hw.1, min_le_left ε h])
      by_cases h1 : d ∣ j
      exacts [.inl (mem_biUnion (show j ∈ {j : ℤ | d ∣ j} from h1) hj), .inr (mem_biUnion (show j
          ∈ {j : ℤ | ¬ d ∣ j} from h1) hj)])
      ⟨_, w1, mem_biUnion (show (0 : ℤ) ∈ {j : ℤ | d ∣ j} from dvd_zero d) p1⟩ ⟨_, w2,
          mem_biUnion (show (1 : ℤ) ∈ {j : ℤ | ¬ d ∣ j} from n1) p2⟩
    obtain ⟨j, j1, j2⟩ := mem_iUnion₂.1 h1; obtain ⟨k, k1, k2⟩ := mem_iUnion₂.1 h2
    have h3 := same j k w j2 k2
    exact k1 ((Int.dvd_iff_dvd_of_dvd_sub h3).1 j1)
  subst hd1
  -- the lifts
  set e : ℝ × ℝ → ℂ := fun p => -p.1 + (p.2 / (2 * π) : ℝ) * I with he
  have em : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, e (θ, s) ∈ S h₀ := fun θ s hs => by
    have : (e (θ, s)).im = s / (2 * π) := by simp only [he]; rw [add_im, im_ofReal_mul]; simp
    exact ⟨by rw [this]; exact div_pos hs.1 (by positivity),
      by rw [this, hh₀]; exact div_lt_div_of_pos_right hs.2 (by positivity)⟩
  refine ⟨fun θ s => χ (e (θ, s)), hc, C, ?_, fun θ s hs => c2 (em θ s hs), fun θ s hs => by rw
      [c3 _ (em θ s hs), rb_strip], fun θ s hs => ?_, fun θ => ?_⟩
  · exact c1.comp (f := e) (by rw [he]; fun_prop) fun p hp => em p.1 p.2 hp.2
  · have h1 := hd _ (em (θ + 1) s hs)
    rw [show e (θ + 1, s) + 1 = e (θ, s) by simp only [he]; push_cast; ring] at h1
    rw [h1]; push_cast; ring
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨δ, d1, d2⟩ := ctop (h - a) (by linarith)
      have h1 : Tendsto (fun s : ℝ => s / (2 * π)) (𝓝[<] 1) (𝓝 h₀) := ((continuous_id.div_const
          _).tendsto' 1 _ rfl).mono_left nhdsWithin_le_nhds
      filter_upwards [Ioo_mem_nhdsLT one_pos, h1.eventually_const_lt (show h₀ - δ < h₀ by
          linarith)] with s h2 h3
      have := d2 _ (em θ s h2) (by simp only [he]; rw [add_im, im_ofReal_mul]; simpa using h3)
      linarith
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with s h2 using (c2 (em θ s h2)).2.trans ha

end MLC.Wz
