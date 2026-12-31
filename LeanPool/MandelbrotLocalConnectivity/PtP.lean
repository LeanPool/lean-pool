/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtO
public import LeanPool.MandelbrotLocalConnectivity.RgI
public import LeanPool.MandelbrotLocalConnectivity.YzB
public import LeanPool.MandelbrotLocalConnectivity.Linearize
public import LeanPool.MandelbrotLocalConnectivity.FlD
public import LeanPool.MandelbrotLocalConnectivity.PtN

/-! # Bushes in the normal form: the double map and the lift of the inclusion

Package B6 of `notes-review/PartB-blueprint.md`.

* `Xt_cont`: the preimage of a full continuum by `gg v` is one; `Xt_disk`: the same for disks;
* `exists_double`: the double cover of a collar;
* `lift_pair`: two filled covers in the unit disk, at `X₁` and at `X₂ = F(X₁)`; `W` is a lift of
  `ρ₂ ∘ g` through `F`. Then `W = ρ₁ ∘ ι` for a self-map `ι` of the disk.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Fl

noncomputable section
namespace MLC.Pt

private lemma b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

/-! ## 1. The double map -/

section gg
variable {v : ℂ}

private lemma f0c : Continuous (MLC.f 0) := (Pseudo.f_iter_diff 0 1).continuous

lemma sq_lt' {x : ℂ} (hx : ‖x‖ < 1) : ‖x ^ 2‖ < 1 :=
  by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
lemma ggl (hv : ‖v‖ < 1) {x : ℂ} (hx : ‖x‖ < 1) : ‖gg v x‖ < 1 := norm_mob_lt hv (sq_lt' hx)
lemma ggs (hv : ‖v‖ < 1) : Self (gg v) :=
  ⟨(differentiableOn_mob hv).comp (f := fun x : ℂ => x ^ 2) (by fun_prop) fun x hx =>
      mem_ball1.2 (sq_lt' (mem_ball1.1 hx)),
    fun x hx => mem_ball1.2 (ggl hv (mem_ball1.1 hx))⟩
lemma gg0 : gg v 0 = v := by simp [gg, mob_zero]
lemma ggn (x : ℂ) : gg v (-x) = gg v x := by simp [gg]
lemma ggr (hv : ‖v‖ < 1) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    gg v x = y ↔ x ^ 2 = mob (-v) y := by
  constructor
  · rintro rfl; rw [gg, mob_mob_neg hv (sq_lt' hx)]
  · intro h; rw [gg, h, mob_neg_mob hv hy]
lemma gge (hv : ‖v‖ < 1) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : gg v x = gg v y) :
    y = x ∨ y = -x :=
  by
  rw [ggr hv hx (ggl hv hy), ← (ggr hv hy (ggl hv hy)).1 rfl] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h.symm
lemma rtl (hv : ‖v‖ < 1) {x y : ℂ} (hy : ‖y‖ < 1) (h : x ^ 2 = mob (-v) y) : ‖x‖ < 1 := by
  have := norm_mob_lt (norm_neg_lt hv) hy
  rw [← h, norm_pow] at this
  by_contra! h1; linarith [one_le_pow₀ (n := 2) h1]
lemma mob_self (v : ℂ) : mob (-v) v = 0 := by simp [mob]
lemma rtn (hv : ‖v‖ < 1) {y : ℂ} (hy : ‖y‖ < 1) (hne : y ≠ v) : mob (-v) y ≠ 0 := fun h => hne (by
  have := congrArg (mob v) h; rwa [mob_neg_mob hv hy, mob_zero] at this)
lemma gg_onto (hv : ‖v‖ < 1) {y : ℂ} (hy : ‖y‖ < 1) : ∃ x, ‖x‖ < 1 ∧ gg v x = y := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (mob (-v) y) two_pos
  exact ⟨x, rtl hv hy hx, (ggr hv (rtl hv hy hx) hy).2 hx⟩

lemma gg_open (hv : ‖v‖ < 1) : ∀ O ⊆ ball (0 : ℂ) 1, IsOpen O → IsOpen (gg v '' O) :=
  open_of_ne (ggs hv).1 (x := 0) (y := 1 / 2) (by simp) (by norm_num) fun h => by
    rcases gge hv (x := 0) (y := 1 / 2) (by simp) (by norm_num) h with h | h <;> norm_num at h

lemma Xt_eq (hv : ‖v‖ < 1) {A : Set ℂ} (hA : A ⊆ ball 0 1) :
    Xt v A = MLC.f 0 ⁻¹' (mob (-v) '' A) :=
  by
  ext x; constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, by rw [← (ggr hv h1 (ggl hv h1)).1 rfl]; simp [MLC.f]⟩
  · rintro ⟨y, hy, e⟩
    have h1 : x ^ 2 = mob (-v) y := by rw [e]; simp [MLC.f]
    have hy1 := mem_ball1.1 (hA hy)
    exact ⟨rtl hv hy1 h1, by rwa [(ggr hv (rtl hv hy1 h1) hy1).2 h1]⟩

lemma Xt_pre (hv : ‖v‖ < 1) {A : Set ℂ} (hA : A ⊆ ball 0 1) (hc : IsPreconnected A)
    (hvA : v ∈ A) : IsPreconnected (Xt v A) :=
  by
  rw [Xt_eq hv hA]
  exact
    _root_.MLC.Rg.pre_conn
      (hc.image _ ((differentiableOn_mob (norm_neg_lt hv)).continuousOn.mono hA))
      ⟨v, hvA, mob_self v⟩

/-- the preimage of a full continuum that contains the critical value -/
lemma Xt_cont (hv : ‖v‖ < 1) {A : Set ℂ} (hA : A ⊆ ball 0 1) (hc : Cont A) (hvA : v ∈ A) :
    Cont (Xt v A) :=
  by
  have hB : Cont (mob (-v) '' A) := cont_image isOpen_ball (differentiableOn_mob (norm_neg_lt hv))
      (fun z hz w hw e => by
    have := congrArg (mob v) e; rwa [mob_neg_mob hv (mem_ball1.1 hz), mob_neg_mob hv (mem_ball1.1
        hw)] at this)
      hc hA
      (Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact mapsTo_mob (norm_neg_lt hv) hz)
        fun z hz => ⟨mob v z, mapsTo_mob hv hz, mob_mob_neg hv (mem_ball1.1 hz)⟩)
  have hcl : IsClosed (Xt v A) := by rw [Xt_eq hv hA]; exact hB.cpt.isClosed.preimage (f0c)
  have hb : Xt v A ⊆ ball 0 1 := fun x hx => mem_ball1.2 hx.1
  have hcc : IsCompact (Xt v A) :=
    Metric.isCompact_of_isClosed_isBounded hcl (isBounded_ball.subset hb)
  have h0 : (0 : ℂ) ∈ Xt v A := ⟨by simp, by rwa [gg0]⟩
  refine
    ⟨hcc, ⟨⟨0, h0⟩, Xt_pre hv hA hc.conn.isPreconnected hvA⟩,
      PlaneArcs.conn_of_unbounded hcc fun x hx hbd => ?_, ?_⟩
  · have e : (Xt v A)ᶜ = MLC.f 0 ⁻¹' (mob (-v) '' A)ᶜ := by rw [Xt_eq hv hA, preimage_compl]
    have hx : x ∈ MLC.f 0 ⁻¹' (mob (-v) '' A)ᶜ := e ▸ hx
    rw [e] at hbd
    have h1 := MLC.Yoc.comp_image hB.cpt.isClosed.isOpen_compl hx hbd
    have h2 : Bornology.IsBounded (connectedComponentIn (mob (-v) '' A)ᶜ (MLC.f 0 x)) :=
      by
      rw [← h1]
      exact
        ((hbd.isCompact_closure.image (f0c)).isBounded).subset (image_mono subset_closure)
    rw [hB.full.connectedComponentIn hx] at h2
    exact
      NormedSpace.unbounded_univ ℂ ℂ
        ((hB.cpt.isBounded.union h2).subset (by rw [union_compl_self]))
  · obtain ⟨y, hy, hne⟩ := hc.ntr.exists_ne v
    obtain ⟨x, h1, h2⟩ := gg_onto hv (mem_ball1.1 (hA hy))
    exact ⟨0, h0, x, ⟨h1, h2 ▸ hy⟩, fun e => hne (by rw [← h2, ← e, gg0])⟩

/-- the preimage of a disk that contains the critical value -/
lemma Xt_disk (hv : ‖v‖ < 1) {A : Set ℂ} (hA : A ⊆ ball 0 1) (ho : IsOpen A)
    (hc : IsPreconnected A) (hH : MLC.Unif.Hull A) (hvA : v ∈ A) :
    IsOpen (Xt v A) ∧ IsConnected (Xt v A) ∧ MLC.Unif.Hull (Xt v A) :=
  by
  refine
    ⟨?_, ⟨⟨0, by simp, by rwa [gg0]⟩, Xt_pre hv hA hc hvA⟩,
      hull_pre (ggs hv).1.continuousOn (gg_open hv) hH⟩
  have := (ggs hv).1.continuousOn.isOpen_inter_preimage isOpen_ball ho
  convert this using 1
  ext x; simp [Xt]

/-- points whose image is near `K'` are near its preimage -/
lemma low_double (hv : ‖v‖ < 1) {K' O : Set ℂ} (hc : IsCompact K') (hK : K' ⊆ ball 0 1)
    (hO : IsOpen O) (hTO : Xt v K' ⊆ O) :
    ∃ O', IsOpen O' ∧ K' ⊆ O' ∧ ∀ x, ‖x‖ < 1 → gg v x ∈ O' → x ∈ O :=
  by
  obtain ⟨r, r0, r1, hr⟩ :=
    exists_rad
      (hc.image_of_continuousOn
        ((differentiableOn_mob (norm_neg_lt hv)).continuousOn.mono hK))
      (by rintro _ ⟨z, hz, rfl⟩; exact mapsTo_mob (norm_neg_lt hv) (hK hz))
  have s1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  set B := closedBall (0 : ℂ) (√r) \ O with hB
  have hBb : B ⊆ ball 0 1 := fun x hx =>
    mem_ball1.2 ((mem_closedBall_zero_iff.1 hx.1).trans_lt s1)
  have hBk : IsCompact B := (isCompact_closedBall (0 : ℂ) (√r)).diff hO
  have hBc : IsCompact (gg v '' B) :=
    hBk.image_of_continuousOn ((ggs hv).1.continuousOn.mono hBb)
  have o1 : IsOpen (ball (0 : ℂ) 1 ∩ mob (-v) ⁻¹' ball 0 r) :=
    (differentiableOn_mob (norm_neg_lt hv)).continuousOn.isOpen_inter_preimage isOpen_ball
      isOpen_ball
  refine
    ⟨(ball (0 : ℂ) 1 ∩ mob (-v) ⁻¹' ball 0 r) ∩ (gg v '' B)ᶜ,
      o1.inter hBc.isClosed.isOpen_compl, fun x hx =>
      ⟨⟨hK hx, mem_ball_zero_iff.2 (hr _ (mem_image_of_mem _ hx))⟩, ?_⟩, fun x hx h1 => ?_⟩
  · rintro ⟨y, hy, rfl⟩; exact hy.2 (hTO ⟨mem_ball1.1 (hBb hy), hx⟩)
  · by_contra h2
    refine h1.2 ⟨x, ⟨?_, h2⟩, rfl⟩
    have h4 : mob (-v) (gg v x) ∈ ball (0 : ℂ) r := h1.1.2
    have h3 : ‖mob (-v) (gg v x)‖ < r := mem_ball_zero_iff.1 h4
    rw [← (ggr hv hx (ggl hv hx)).1 rfl, norm_pow] at h3
    rw [mem_closedBall_zero_iff]; exact Real.le_sqrt_of_sq_le h3.le

lemma dbl_S {z : ℂ} {t : ℝ} : z ∈ S (t / 2) ↔ 2 * z ∈ S t := by
  have e : (2 * z).im = 2 * z.im := by simp
  change (0 < z.im ∧ z.im < t / 2) ↔ (0 < (2 * z).im ∧ (2 * z).im < t)
  rw [e]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma half_S {z : ℂ} {t : ℝ} (hz : z ∈ S t) : z + 1 / 2 ∈ S t := by
  have e : (z + 1 / 2).im = z.im := by simp
  exact ⟨by rw [e]; exact hz.1, by rw [e]; exact hz.2⟩

lemma quarter_S {h : ℝ} (hh : 0 < h) : ((h / 4 : ℝ) : ℂ) * I ∈ S (h / 2) := by
  constructor <;> simp <;> linarith

/-- the root of the strip chart; half a turn changes its sign -/
lemma exists_half (hv : ‖v‖ < 1) {K' : Set ℂ} {E : ℂ → ℂ} {h : ℝ}
    (A : AC K' (ball 0 1 \ K') E h) (hc : Cont K') (hK : K' ⊆ ball 0 1) (hvK : v ∈ K') :
    ∃ e : ℂ → ℂ,
      DifferentiableOn ℂ e (S (h / 2)) ∧
        (∀ z ∈ S (h / 2), ‖e z‖ < 1) ∧
          (∀ z ∈ S (h / 2), gg v (e z) = E (2 * z)) ∧
            (∀ z, e z ≠ 0) ∧ ∀ z ∈ S (h / 2), e (z + 1 / 2) = -e z :=
  by
  have hh := A.h_pos
  have El : ∀ z ∈ S (h / 2), ‖E (2 * z)‖ < 1 := fun z hz =>
    mem_ball1.1 (A.maps (dbl_S.1 hz)).1
  have Ev : ∀ z ∈ S (h / 2), E (2 * z) ≠ v := fun z hz e =>
    (A.maps (dbl_S.1 hz)).2 (e ▸ hvK)
  set F : ℂ → ℂ := fun z => mob (-v) (E (2 * z)) with hF
  have Fd : DifferentiableOn ℂ F (S (h / 2)) :=
    (differentiableOn_mob (norm_neg_lt hv)).comp
      (A.diff.comp (by fun_prop) fun z hz => dbl_S.1 hz) fun z hz => mem_ball1.2 (El z hz)
  have F0 : ∀ z ∈ S (h / 2), F z ≠ 0 := fun z hz => rtn hv (El z hz) (Ev z hz)
  obtain ⟨l, l1, l2⟩ :=
    MLC.Lin.exists_log (isOpen_S (h / 2)) (convex_S _) ⟨_, quarter_S hh⟩ Fd F0
  set e : ℂ → ℂ := fun z => exp (l z / 2) with he
  have ed : DifferentiableOn ℂ e (S (h / 2)) := (l1.div_const 2).cexp
  have e2 : ∀ z ∈ S (h / 2), e z ^ 2 = mob (-v) (E (2 * z)) := fun z hz =>
    by
    have h1 := l2 z hz
    simp only [hF] at h1
    simp only [he]; rw [← exp_natCast_mul, ← h1]; congr 1; push_cast; ring
  have el : ∀ z ∈ S (h / 2), ‖e z‖ < 1 := fun z hz => rtl hv (El z hz) (e2 z hz)
  have e0 : ∀ z, e z ≠ 0 := fun z => exp_ne_zero _
  have eg : ∀ z ∈ S (h / 2), gg v (e z) = E (2 * z) := fun z hz =>
    (ggr hv (el z hz) (El z hz)).2
      (e2 z hz)
        -- half a turn changes the sign
  have key : ∀ z ∈ S (h / 2), e (z + 1 / 2) = -e z :=
    by
    obtain ⟨φ, Θ, X⟩ := hER _ hc.cpt hc.conn hc.full hc.ntr
    obtain ⟨M, m1, m2, m3⟩ :=
      FunnelFacts.AC_turn A X disjoint_sdiff_right
        (by rw [union_sdiff_cancel hK]; exact isOpen_ball) hvK
    have m2 : ∀ z ∈ S h, exp (-(2 * π * I) * M z) = E z - v := m2
    have den : ∀ w ∈ ball (0 : ℂ) 1, 1 + conj (-v) * w ≠ 0 := fun w hw =>
      Cusp.mob_den (norm_neg_lt hv) (mem_ball1.1 hw)
    obtain ⟨u, u1, u2⟩ :=
      MLC.Lin.exists_log (f := fun w : ℂ => 1 + conj (-v) * w) isOpen_ball
        (convex_ball (0 : ℂ) 1) ⟨0, b0⟩ (by fun_prop) den
    set g : ℂ → ℂ := fun z => exp ((-(2 * π * I) * M (2 * z) - u (E (2 * z))) / 2) with hg
    have g2 : ∀ z ∈ S (h / 2), g z ^ 2 = e z ^ 2 := fun z hz =>
      by
      rw [e2 z hz]; simp only [hg]
      rw [← exp_natCast_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, exp_sub,
        m2 _ (dbl_S.1 hz), u2 _ (A.maps (dbl_S.1 hz)).1, mob, sub_eq_add_neg]
    have gc : ContinuousOn g (S (h / 2)) := by
      refine
        ContinuousOn.cexp
          (((continuousOn_const.mul (m1.comp (by fun_prop) fun z hz => dbl_S.1 hz)).sub
                (u1.continuousOn.comp
                  (A.diff.continuousOn.comp (by fun_prop) fun z hz => dbl_S.1 hz)
                  fun z hz => (A.maps (dbl_S.1 hz)).1)).div_const
            2)
    have gh : ∀ z ∈ S (h / 2), g (z + 1 / 2) = -g z := fun z hz =>
      by
      simp only [hg]
      rw [show 2 * (z + 1 / 2) = 2 * z + 1 by ring, m3 _ (dbl_S.1 hz),
        A.period _ (dbl_S.1 hz),
        show
          (-(2 * π * I) * (M (2 * z) + 1) - u (E (2 * z))) / 2 =
            (-(2 * π * I) * M (2 * z) - u (E (2 * z))) / 2 - π * I
          by ring,
        exp_sub, exp_pi_mul_I, div_neg, div_one]
    rcases
      root_eq (convex_S (h / 2)).isPreconnected gc ed.continuousOn
        (fun z _ => exp_ne_zero _) g2 with
      h1 | h1
    · intro z hz; rw [← h1 z hz, ← h1 _ (half_S hz), gh z hz]
    · intro z hz
      have k1 := h1 z hz; have k2 := h1 _ (half_S hz)
      rw [gh z hz] at k2; linear_combination k1 + k2
  exact ⟨e, ed, el, eg, e0, key⟩

/--
**the double cover of a collar**: the collar `E` of `K'` has height `h`, that of the preimage has
height `h/2`
-/
theorem exists_double (hv : ‖v‖ < 1) {K' : Set ℂ} {E : ℂ → ℂ} {h : ℝ}
    (A : AC K' (ball 0 1 \ K') E h) (C : Collar K' E h) (hc : Cont K') (hK : K' ⊆ ball 0 1)
    (hvK : v ∈ K') :
    ∃ e : ℂ → ℂ,
      DifferentiableOn ℂ e (S (h / 2)) ∧
        MapsTo e (S (h / 2)) (ball 0 1) ∧
          (∀ z ∈ S (h / 2), gg v (e z) = E (2 * z)) ∧ Collar (Xt v K') e (h / 2) :=
  by
  have hh := A.h_pos
  obtain ⟨e, ed, el, eg, e0, key⟩ := exists_half hv A hc hK hvK
  have hmid := quarter_S hh
  have per : ∀ z ∈ S (h / 2), e (z + 1) = e z := fun z hz => by
    rw [show z + 1 = z + 1 / 2 + 1 / 2 by ring, key _ (half_S hz), key z hz, neg_neg]
  have pint : ∀ z ∈ S (h / 2), ∀ n : ℤ, e (z + n) = e z := fun z hz n => by
    rw [per_int (f := e) (c := 0) (fun z hz => by rw [per z hz, add_zero]) hz]; ring
  have inj : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), e z = e w → ∃ n : ℤ, w = z + n :=
    fun z hz w hw h1 =>
    by
    obtain ⟨n, hn⟩ := C.inj _ (dbl_S.1 hz) _ (dbl_S.1 hw) (by rw [← eg z hz, h1, eg w hw])
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨m, by push_cast at hn; linear_combination hn / 2⟩
    · exfalso
      have h3 : w = z + m + 1 / 2 := by push_cast at hn; linear_combination hn / 2
      have h4 : z + m ∈ S (h / 2) := by have := CanonProof.add_mem hz m; exact_mod_cast this
      rw [h3, key _ h4, pint z hz] at h1
      exact e0 z (by linear_combination h1 / 2)
  have nh : ∀ t, 0 < t → t < h / 2 → Xt v K' ∪ e '' S t = Xt v (D K' E (2 * t)) :=
    fun t t0 t1 => by
    have hst : S t ⊆ S (h / 2) := S_mono t1.le
    ext x; constructor
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact ⟨hx.1, .inl hx.2⟩
      · exact
          ⟨el z (hst hz),
            .inr
              ⟨2 * z, dbl_S.1 (by rwa [mul_div_cancel_left₀ _ two_ne_zero]),
                (eg z (hst hz)).symm⟩⟩
    · rintro ⟨hx, h1 | ⟨ζ, hζ, h1⟩⟩
      · exact .inl ⟨hx, h1⟩
      · right
        have hz : ζ / 2 ∈ S t := by
          have :=
            (dbl_S (z := ζ / 2) (t := 2 * t)).2 (by rwa [mul_div_cancel₀ _ two_ne_zero]);
          rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
        have h3 : gg v (e (ζ / 2)) = gg v x := by
          rw [eg _ (hst hz), mul_div_cancel₀ _ two_ne_zero, h1]
        rcases gge hv (el _ (hst hz)) hx h3 with h4 | h4
        · exact ⟨_, hz, h4.symm⟩
        · exact ⟨_, half_S hz, by rw [key _ (hst hz), h4]⟩
  have Tc := Xt_cont hv hK hc hvK
  refine
    ⟨e, ed, fun z hz => mem_ball1.2 (el z hz), eg, Tc.cpt, Tc.conn, ed.continuousOn,
      fun O hO ho => ?_, per, inj, fun z hz h1 =>
      (A.maps (dbl_S.1 hz)).2 (by rw [← eg z hz]; exact h1.2), fun t t0 t1 => ?_,
      fun O hO hTO => ?_⟩
  · rcases
      (ed.analyticOnNhd (isOpen_S _)).is_constant_or_isOpen (convex_S _).isPreconnected with
      ⟨w, hw⟩ | h1
    · exfalso
      have := key _ hmid
      rw [hw _ hmid, hw _ (half_S hmid)] at this
      exact e0 (((h / 4 : ℝ) : ℂ) * I) (by rw [hw _ hmid]; linear_combination this / 2)
    · exact h1 O hO ho
  · rw [nh t t0 t1]
    have h1 :=
      (ggs hv).1.continuousOn.isOpen_inter_preimage isOpen_ball
        (C.nhd (2 * t) (by linarith) (by linarith))
    convert h1 using 1
    ext x; simp [Xt, D]
  · obtain ⟨ε, ε0, hε⟩ := low_double hv hc.cpt hK hO hTO
    obtain ⟨δ, δ0, hδ⟩ := A.low ε ε0 hε.1
    exact
      ⟨δ / 2, by linarith, fun z hz hz' =>
        hε.2 _ (el z hz) (by rw [eg z hz]; exact hδ _ (dbl_S.1 hz) (by simp; linarith))⟩
end gg

/-! ## 2. The lift of the inclusion -/

/--
**the pair between two filled covers.** `F` maps `X₁` to `X₂`; `W` is a lift of `ρ₂ ∘ g` through
`F`, injective on a disk `N` around `g⁻¹(K₂)`. Then `W = ρ₁ ∘ ι`
-/
theorem lift_pair {V 𝒦 X₁ X₂ : Set ℂ} {h₁ h₂ : ℝ} {P₁ P₂ : ℂ → ℂ} {K₁ K₂ : Set ℂ}
    {ρ₁ E₁ ρ₂ E₂ F g W : ℂ → ℂ} {N : Set ℂ} {a : ℂ}
    (F₁ : Filled V 𝒦 X₁ h₁ P₁ (ball 0 1) K₁ ρ₁ E₁)
    (F₂ : Filled V 𝒦 X₂ h₂ P₂ (ball 0 1) K₂ ρ₂ E₂) (h0 : (0 : ℂ) ∈ K₁) (hg : Self g)
    (hT : Cont {x | ‖x‖ < 1 ∧ g x ∈ K₂}) (hN : IsOpen N) (hNc : IsConnected N)
    (hNH : MLC.Unif.Hull N) (hTN : {x | ‖x‖ < 1 ∧ g x ∈ K₂} ⊆ N) (hNb : N ⊆ ball 0 1)
    (hW : DifferentiableOn ℂ W (ball 0 1)) (hi : InjOn W N)
    (hFW : ∀ x ∈ ball (0 : ℂ) 1, F (W x) = ρ₂ (g x)) (hFV : ∀ z, F z ∈ V → z ∈ V)
    (hVb : Bornology.IsBounded V) (hF𝒦 : ∀ z ∈ 𝒦, F z ∈ 𝒦)
    (hFX : ∀ z ∈ 𝒦, F z ∈ X₂ → z ∈ X₁) (hFX' : ∀ z ∈ X₁, F z ∈ X₂) (ha : ‖a‖ < 1)
    (hWa : W a = ρ₁ 0) :
    ∃ ι : ℂ → ℂ,
      Self ι ∧
        (∀ x ∈ ball (0 : ℂ) 1, ρ₁ (ι x) = W x) ∧
          ι a = 0 ∧
            (∀ x, ‖x‖ < 1 → (ι x ∈ K₁ ↔ W x ∈ X₁)) ∧
              (∀ x, ‖x‖ < 1 → ι x ∈ K₁ → g x ∈ K₂) ∧
                (∀ y ∈ K₁, ∃ x, ‖x‖ < 1 ∧ g x ∈ K₂ ∧ ι x = y) :=
  by
  set T := {x : ℂ | ‖x‖ < 1 ∧ g x ∈ K₂} with hTd
  have hTb : T ⊆ ball 0 1 := hTN.trans hNb
  have k2 : ∀ y ∈ ball (0 : ℂ) 1, ρ₂ y ∈ 𝒦 → y ∈ K₂ := fun y hy h => F₂.pre ▸ ⟨hy, h⟩
  have k2' : ∀ y ∈ K₂, ρ₂ y ∈ X₂ := fun y hy => F₂.img ▸ mem_image_of_mem ρ₂ hy
  have k1 : ∀ y ∈ ball (0 : ℂ) 1, ρ₁ y ∈ 𝒦 → y ∈ K₁ := fun y hy h => F₁.pre ▸ ⟨hy, h⟩
  have k1' : ∀ y ∈ K₁, ρ₁ y ∈ X₁ := fun y hy => F₁.img ▸ mem_image_of_mem ρ₁ hy
  have k1i : ∀ x ∈ K₁, ∀ y ∈ K₁, ρ₁ x = ρ₁ y → x = y := fun x hx y hy e =>
    rho_inj F₁ (.inl hx) (.inl hy) e
  have WV : MapsTo W (ball 0 1) V := fun x hx =>
    hFV _ (by rw [hFW x hx]; exact F₂.maps (hg.2 hx))
  have W𝒦 : ∀ x ∈ ball (0 : ℂ) 1, W x ∈ 𝒦 → x ∈ T := fun x hx h =>
    ⟨mem_ball1.1 hx, k2 _ (hg.2 hx) (hFW x hx ▸ hF𝒦 _ h)⟩
  have W𝒦' : ∀ x ∈ ball (0 : ℂ) 1, W x ∈ 𝒦 → W x ∈ X₁ := fun x hx h =>
    hFX _ h (by rw [hFW x hx]; exact k2' _ (W𝒦 x hx h).2)
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hT.ntr
  have hop :=
    open_of_ne hW (mem_ball1.1 (hTb hx₁)) (mem_ball1.1 (hTb hx₂)) fun e =>
      hne
        (hi (hTN hx₁) (hTN hx₂) e)
          -- `W` covers `X₁`
  have e1 : {x : ℂ | ‖x‖ < 1 ∧ ρ₂ (g x) ∈ X₂} = T :=
    by
    ext x; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, k2 _ (hg.2 (mem_ball1.2 h1)) (F₂.k_sub h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, k2' _ h2⟩
  have onto : ∀ z ∈ X₁, ∃ x, ‖x‖ < 1 ∧ ρ₂ (g x) ∈ X₂ ∧ W x = z :=
    lift_onto (W₀ := fun x => ρ₂ (g x)) hW.continuousOn hop hFW (by rw [e1]; exact hT.cpt)
      F₁.k_conn.isPreconnected hFX' ha
      (hWa ▸ k1' 0 h0)
        -- the disk `W(N)`
  have hNV : W '' N ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact WV (hNb hx)
  have bN : Bornology.IsBounded (W '' N) := hVb.subset hNV
  obtain ⟨g₁, q1, q2, q3, q4, q5⟩ :=
    lift_disk F₁ (O := W '' N) (hop N hNb hN) (hNc.image W (hW.continuousOn.mono hNb)) bN
      (hull_inj hN hNc (isBounded_ball.subset hNb) hNH (hW.mono hNb) hi bN)
      (fun z hz => by
        obtain ⟨x, h1, h2, rfl⟩ := onto z hz
        exact mem_image_of_mem W (hTN (e1 ▸ ⟨h1, h2⟩)))
      hNV
      (by
        ext z; constructor
        · rintro ⟨⟨x, hx, rfl⟩, h2⟩; exact W𝒦' x (hNb hx) h2
        · intro hz
          obtain ⟨x, h1, h2, rfl⟩ := onto z hz
          exact ⟨mem_image_of_mem W (hTN (e1 ▸ ⟨h1, h2⟩)), F₁.k_sub hz⟩)
  obtain ⟨h', P', Fs⟩ :=
    filled_self (U := ball 0 1) isOpen_ball ⟨⟨0, b0⟩, (convex_ball _ _).isPreconnected⟩
      isBounded_ball (hull_of_compl isBounded_ball (Sides.compl_ball 0 one_pos)) hTb hT.cpt
      hT.conn hT.full hT.ntr
  obtain ⟨ι, i1, i2, i3, -, -⟩ :=
    lift_filled F₁ Fs hW (fun x hx => ⟨WV hx.1, fun h => hx.2 (W𝒦 x hx.1 h)⟩) hN hTN (g₀ :=
      fun x => g₁ (W x)) (q1.comp (hW.mono hNb) fun x hx => mem_image_of_mem W hx)
      (fun x hx => q2 (mem_image_of_mem W hx)) fun x hx => q4 _ (mem_image_of_mem W hx)
  have i4 : ∀ x, ‖x‖ < 1 → (ι x ∈ K₁ ↔ W x ∈ X₁) := fun x hx =>
    by
    have hx := mem_ball1.2 hx
    exact
      ⟨fun h => i3 x hx ▸ k1' _ h, fun h =>
        k1 _ (i2 hx) (by rw [i3 x hx]; exact F₁.k_sub h)⟩
  refine
    ⟨ι, ⟨i1, i2⟩, i3, ?_, i4, fun x hx h =>
      (W𝒦 x (mem_ball1.2 hx) (F₁.k_sub ((i4 x hx).1 h))).2, fun y hy => ?_⟩
  · exact k1i _ ((i4 a ha).2 (hWa ▸ k1' 0 h0)) 0 h0 (by rw [i3 a (mem_ball1.2 ha), hWa])
  · obtain ⟨x, h1, h2, h3⟩ := onto _ (k1' y hy)
    exact
      ⟨x, h1, k2 _ (hg.2 (mem_ball1.2 h1)) (F₂.k_sub h2),
        k1i _ ((i4 x h1).2 (h3 ▸ k1' y hy)) y hy (by rw [i3 x (mem_ball1.2 h1), h3])⟩

end MLC.Pt
