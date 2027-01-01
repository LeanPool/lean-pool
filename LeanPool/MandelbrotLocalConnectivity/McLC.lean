/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLB
public import LeanPool.MandelbrotLocalConnectivity.BoettR
public import LeanPool.MandelbrotLocalConnectivity.Fibers
public import LeanPool.MandelbrotLocalConnectivity.ModelFactsA
public import LeanPool.MandelbrotLocalConnectivity.LitRenD
public import LeanPool.MandelbrotLocalConnectivity.RayLG

/-! # The `β` fixed point does not disconnect the filled Julia set [McM94, Theorem 6.10]

`beta`: the field `beta` of `LitRen.McM94P Btt.Rb`, from Schottky's theorem (density of the
preimages of `β`) and Janiszewski's theorem (two rays split a piece).
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.McL
open MLC.StarRot MLC.FinOrb MLC.ArcOrder MLC.RayL MLC.HypJ MLC.CoverFacts

variable {c : ℂ} {Φ : ℂ → ℂ}

lemma le_cpt (c : ℂ) (t : ℝ) : IsCompact {z | Gr c z ≤ t} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (Delay.Gr_continuous c) continuous_const)
    (isBounded_iff_forall_norm_le.2
      ⟨_, fun z (hz : Gr c z ≤ t) =>
        (norm_le_exp_Lp z).trans
          (Real.exp_le_exp.2 ((Lp_le c z).trans (add_le_add_left hz _)))⟩)

lemma K_cpt (c : ℂ) : IsCompact {z | Gr c z = 0} :=
  (le_cpt c 0).of_isClosed_subset (KJ_closed c) fun _ hz => le_of_eq hz

/-- the filled Julia set is connected, if the critical point does not escape -/
lemma K_conn (h0 : Gr c 0 = 0) : IsPreconnected {z | Gr c z = 0} :=
  by
  refine
    (isPreconnected_iff_subset_of_fully_disjoint_closed (s := {z | Gr c z = 0})
          (KJ_closed c)).2
      ?_
  intro u v hu hv hs hd
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact ((K_cpt c).inter_right hu)
      ((K_cpt c).inter_right hv)
      (hd.mono inter_subset_right inter_subset_right)
        -- a level under which all is in `U ∪ V`
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, Delay.Om c s ⊆ U ∪ V :=
    by
    have hD : IsCompact ({z | Gr c z ≤ 1} ∩ (U ∪ V)ᶜ) :=
      (le_cpt c 1).inter_right (hU.union hV).isClosed_compl
    rcases ({z | Gr c z ≤ 1} ∩ (U ∪ V)ᶜ).eq_empty_or_nonempty with h | h
    · refine ⟨0, fun z hz => ?_⟩
      by_contra h1
      have h2 : Gr c z < (2 : ℝ) ^ (-(0 : ℝ)) := hz
      rw [neg_zero, Real.rpow_zero] at h2
      exact (h ▸ (⟨h2.le, h1⟩ : z ∈ {z | Gr c z ≤ 1} ∩ (U ∪ V)ᶜ) : z ∈ (∅ : Set ℂ))
    · obtain ⟨w, hw, hmin⟩ := hD.exists_isMinOn h (Delay.Gr_continuous c).continuousOn
      have hw0 : 0 < Gr c w :=
        lt_of_le_of_ne (Gr_nonneg _ _) fun h1 =>
          hw.2 ((hs h1.symm).imp (fun h2 => hKU ⟨h1.symm, h2⟩) fun h2 => hKV ⟨h1.symm, h2⟩)
      refine ⟨-Real.logb 2 (Gr c w), fun z hz => ?_⟩
      have h2 : Gr c z < (2 : ℝ) ^ (-(-Real.logb 2 (Gr c w))) := hz
      rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hw0] at h2
      by_contra h1
      exact
        absurd (hmin (⟨h2.le.trans hw.1, h1⟩ : z ∈ {z | Gr c z ≤ 1} ∩ (U ∪ V)ᶜ))
          (not_le.2 h2)
  have hKO : {z | Gr c z = 0} ⊆ Delay.Om c s := fun z (hz : Gr c z = 0) => by
    change Gr c z < (2 : ℝ) ^ (-s); rw [hz]; positivity
  have hOc := Om_conn h0 s
  rcases {z | Gr c z = 0}.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]; exact Or.inl (empty_subset _)
  rcases hs1 (hKO hz) with h1 | h1
  · left
    have h2 := hOc.subset_left_of_subset_union hU hV hUV hs1 ⟨z, hKO hz, h1⟩
    exact fun y hy =>
      (hs hy).resolve_right fun h3 => disjoint_left.1 hUV (h2 (hKO hy)) (hKV ⟨hy, h3⟩)
  · right
    have h2 := hOc.subset_right_of_subset_union hU hV hUV hs1 ⟨z, hKO hz, h1⟩
    exact fun y hy =>
      (hs hy).resolve_left fun h3 => disjoint_left.1 hUV (hKU ⟨hy, h3⟩) (h2 (hKO hy))

/--
**The preimages of a fixed point `b ≠ 0` accumulate at the frontier of the filled Julia set.**
-/
theorem dense_pre (hS : Near.Schottky) {b : ℂ} (hfb : f c b = b) (hb : b ≠ -b) {z : ℂ}
    (hz : Gr c z = 0) (hzi : z ∉ interior {z | Gr c z = 0}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (y : ℂ), ‖y - z‖ < δ ∧ (f c)^[n] y = b :=
  by
  by_contra! hcon
  have hd0 : -b - b ≠ 0 := sub_ne_zero.2 hb.symm
  obtain ⟨R, hR⟩ := (K_cpt c).isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := hS ((R + ‖b‖) / ‖-b - b‖)
  have hin : ∀ w ∈ ball (0 : ℂ) 1, ‖z + δ * w - z‖ < δ := fun w hw =>
    by
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hw)
  have h1 : ∀ n : ℕ, ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖(f c)^[n] (z + δ * w)‖ ≤ S * ‖-b - b‖ + ‖b‖ :=
    fun n w hw =>
    by
    have h2 :=
      hS (fun w => ((f c)^[n] (z + δ * w) - b) / (-b - b))
        (((((iter_diff c n).comp
                    (by fun_prop : Differentiable ℂ fun w : ℂ => z + δ * w)).sub_const
                b).div_const
            _).differentiableOn)
        (fun w hw => ⟨?_, ?_⟩) ?_ w hw
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hd0)] at h2
      have h3 := norm_add_le ((f c)^[n] (z + δ * w) - b) b
      rw [sub_add_cancel] at h3; linarith
    · exact div_ne_zero (sub_ne_zero.2 (hcon n _ (hin w hw))) hd0
    · intro h
      rw [div_eq_one_iff_eq hd0, sub_left_inj] at h
      refine hcon (n + 1) _ (hin w hw) ?_
      rw [Function.iterate_succ_apply', h]
      exact (f_eq_iff.2 (Or.inr rfl)).trans hfb
    · simp only [mul_zero, add_zero]
      rw [norm_div]
      refine
        div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_left (hR _ ?_) _))
          (norm_nonneg _)
      change Gr c ((f c)^[n] z) = 0
      rw [Gr_iter, show Gr c z = 0 from hz, mul_zero]
  refine
    hzi
      (mem_interior.2
        ⟨ball z (δ / 2), fun y hy => ?_, isOpen_ball, mem_ball_self (by positivity)⟩)
  refine Gr_zero_of one_pos (B := S * ‖-b - b‖ + ‖b‖) fun j => ?_
  have h2 :=
    h1 (1 * j) ((y - z) / δ)
      (by
        rw [norm_div, norm_real, Real.norm_of_nonneg hδ.le, div_le_iff₀ hδ]
        have := mem_ball_iff_norm.1 hy; linarith)
  rwa [mul_div_cancel₀ _ (ofReal_ne_zero.2 hδ.ne'), add_sub_cancel] at h2

/-- **The `β` fixed point does not disconnect the filled Julia set.** -/
theorem beta_aux (hS : Near.Schottky) (hJ : Fib.Janiszewski) (hΦ : Boettcher c Φ) (h0 : Gr c 0 =
    0) {b : ℂ} (hb : Ld (Crossing.rayG Φ) 0 b) : IsConnected ({z | Gr c z = 0} \ {b}) := by
  have X := boe_dyn hΦ
  set r := Crossing.rayG Φ
  have hbK : Gr c b = 0 := ld_mem hΦ hb
  have hbi : b ∉ interior {z | Gr c z = 0} := ld_notMem hΦ hb
  have hfb : f c b = b := by have := X.ld_step hb; rw [mul_zero] at this; exact
          tendsto_nhds_unique this hb
  have hb0 : b ≠ -b := fun h => by
    have hb' : b = 0 := by have : (2 : ℂ) * b = 0 := by linear_combination h
                           exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    refine hbi (attr_intK (n := 1) one_pos (by simpa using hfb) ?_)
    rw [Function.iterate_one, hb', (deriv_f c 0).deriv]; simp
  -- the dyadic rays land
  have hland : ∀ p, Dy p → ∃ y, Ld r p y := by
    rintro _ ⟨m, a, rfl⟩
    have h1 : Ld r (2 ^ m * (a / 2 ^ m : ℝ)) b := by
      have := ld_int hΦ hb a; rw [zero_add] at this
      rwa [mul_div_cancel₀ _ (by positivity)]
    obtain ⟨y, -, hy⟩ := ld_pre hΦ h1
    exact ⟨y, hy⟩
  choose! x hx using hland
  have huniq : ∀ {p y}, Dy p → Ld r p y → x p = y := fun hp hy => tendsto_nhds_unique (hx _ hp) hy
  have h00 : Dy 0 := by simpa using Dy.int 0
  have hx0 : x 0 = b := huniq h00 hb
  have hper : ∀ p, Dy p → ∀ m : ℤ, x (p + m) = x p := fun p hp m => huniq (hp.add (Dy.int m))
      (ld_int hΦ (hx p hp) m)
  have hopp : ∀ p, Dy p → x (p + 1 / 2) = -x p := fun p hp => huniq (hp.add Dy.hf)
      (X.ld_neg (hx p hp))
  have hdbl : ∀ p, Dy p → f c (x p) = x (2 * p) := fun p hp => (huniq hp.dbl (X.ld_step (hx p
      hp))).symm
  -- each preimage of `b` is a landing point
  have hpre : ∀ (n : ℕ) (y : ℂ), (f c)^[n] y = b → ∃ p, Dy p ∧ x p = y := by
    intro n
    induction n with
    | zero => intro y hy; exact ⟨0, h00, by rw [hx0]; exact hy.symm⟩
    | succ n ih =>
      intro y hy
      obtain ⟨p, hp, e⟩ := ih (f c y) (by rwa [Function.iterate_succ_apply] at hy)
      have h1 : f c y = f c (x (p / 2)) := by rw [hdbl _ hp.half, ← e]; congr 1; ring
      rcases f_eq_iff.1 h1 with h2 | h2
      · exact ⟨_, hp.half, h2.symm⟩
      · exact ⟨_, hp.half.add Dy.hf, by rw [hopp _ hp.half, h2]⟩
  have C : Cmb {z | Gr c z = 0} b (f c) x := {
    cpt := K_cpt c
    conn := K_conn h0
    bK := hbK
    b0 := hb0
    fb := hfb
    cont := f_cont c
    even := fun _ _ => f_eq_iff
    fK := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact X.PK z hz
      · intro hw
        obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) two_pos
        have e : f c u = w := by simp only [f]; rw [hu]; ring
        refine ⟨u, ?_, e⟩
        have h1 := Gr_f c u
        rw [e, show Gr c w = 0 from hw] at h1
        change Gr c u = 0
        linarith
    nK := X.nK
    mem := fun p hp => ld_mem hΦ (hx p hp)
    per := fun p hp => by have := hper p hp 1; rwa [Int.cast_one] at this
    opp := hopp
    dbl := hdbl
    zero := hx0
    splt := fun D hD q hq hq1 hqD => by
      obtain ⟨D₁, h1, h2, h3⟩ := split X.toEx hJ (boe_sur hΦ) (K_cpt c) (K_conn h0)
          hbK hD hq1.1 (by linarith [hq1.2]) hb (hx q hq) ⟨hbK, hD.nb⟩ ⟨ld_mem hΦ (hx q hq), hqD⟩
      refine ⟨D₁, h1, h2, fun p hp hp1 hpD => ?_⟩
      obtain ⟨h4, h5⟩ := h3 p (x p) (hx p hp) hpD
      refine ⟨fun h6 => ?_, fun h6 => h4 ⟨hp1.1, h6⟩⟩
      by_contra! h7
      rcases h7.eq_or_lt with rfl | h7
      · exact hqD hpD
      · exact h5 ⟨h7, by linarith [hp1.2]⟩ h6
    dens := fun D hD hn ε hε => by
      obtain ⟨z, hzD, hz, hzi⟩ := hD.near (K_conn h0) hbK hbi hn (half_pos hε)
      obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hD.op.isOpen_compl z fun h => h.2 hzD
      obtain ⟨n, y, hy, hyb⟩ := dense_pre hS hfb hb0 (hD.sub hzD) hzi (lt_min hδ (half_pos hε))
      obtain ⟨p, hp, rfl⟩ := hpre n y hyb
      have hfr : Dy (Int.fract p) := by
        have := hp.add (Dy.int (-⌊p⌋)); push_cast at this; rwa [← sub_eq_add_neg] at this
      have e : x (Int.fract p) = x p := by
        have := hper _ hfr ⌊p⌋; rw [Int.fract_add_floor] at this; exact this.symm
      have hpD : x p ∈ D := by
        by_contra h
        exact h1 (mem_ball_iff_norm.2 (hy.trans_le (min_le_left _ _))) ⟨ld_mem hΦ (hx p hp), h⟩
      refine ⟨Int.fract p, hfr, ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_,
          Int.fract_lt_one _⟩, by rw [e]; exact hpD, ?_⟩
      · rw [← h, hx0] at e; exact hD.nb (e ▸ hpD)
      · rw [e]
        have h2 := norm_add_le (x p - z) (z - b)
        rw [sub_add_sub_cancel] at h2
        linarith [hy.trans_le (min_le_right _ _)] }
  refine ⟨⟨-b, C.nK b hbK, fun h => hb0 (show -b = b from h).symm⟩, ?_⟩
  -- a separation gives a piece without `-b`
  by_contra hcon
  rw [isPreconnected_closed_iff] at hcon; push Not at hcon
  obtain ⟨t, t', ht, ht', hs, h1, h2, h3⟩ := hcon
  have hdis : ∀ z ∈ {z | Gr c z = 0} \ {b}, z ∈ t → z ∉ t' := fun z hz h4 h5 => by
    have : z ∈ ({z | Gr c z = 0} \ {b}) ∩ (t ∩ t') := ⟨hz, h4, h5⟩
    rw [h3] at this; exact this
  have mk : ∀ s s' : Set ℂ, IsClosed s → IsClosed s' → {z | Gr c z = 0} \ {b} ⊆ s ∪ s' → (∀ z ∈ {z
      | Gr c z = 0} \ {b}, z ∈ s → z ∉ s') → Pc {z | Gr c z = 0} b (({z | Gr c z = 0} \ {b}) ∩ s)
      := fun s s' hs hs' h4 h5 => {
    sub := fun _ hz => hz.1.1
    nb := fun hz => hz.1.2 rfl
    cl := by
      have : ({z | Gr c z = 0} \ {b}) ∩ s ∪ {b} = {z | Gr c z = 0} ∩ s ∪ {b} := by
        ext z; constructor
        · rintro (hz | hz); exacts [Or.inl ⟨hz.1.1, hz.2⟩, Or.inr hz]
        · rintro (hz | hz)
          · by_cases h6 : z = b
            exacts [Or.inr h6, Or.inl ⟨⟨hz.1, h6⟩, hz.2⟩]
          · exact Or.inr hz
      rw [this]; exact ((KJ_closed c).inter hs).union isClosed_singleton
    op := by
      have : {z | Gr c z = 0} \ (({z | Gr c z = 0} \ {b}) ∩ s) = {z | Gr c z = 0} ∩ s' ∪ {b} := by
        ext z; constructor
        · rintro ⟨h6, h7⟩
          by_cases h8 : z = b
          · exact Or.inr h8
          · exact Or.inl ⟨h6, (h4 ⟨h6, h8⟩).resolve_left fun h9 => h7 ⟨⟨h6, h8⟩, h9⟩⟩
        · rintro (hz | hz)
          · exact ⟨hz.1, fun h6 => h5 z h6.1 h6.2 hz.2⟩
          · rw [show z = b from hz]; exact ⟨hbK, fun h6 => h6.1.2 rfl⟩
      rw [this]; exact ((KJ_closed c).inter hs').union isClosed_singleton }
  have p1 := mk t t' ht ht' hs hdis
  have p2 := mk t' t ht' ht (by rwa [union_comm t' t]) fun z hz h4 h5 => hdis z hz h5 h4
  by_cases h4 : -b ∈ t
  · exact C.no_piece p2 (fun h => hdis _ h.1 h4 h.2) h2
  · exact C.no_piece p1 (fun h => h4 h.2) h1

/-- **[McM94, Theorem 6.10]**, the field `beta` of `LitRen.McM94P` -/
theorem beta (hS : Near.Schottky) :
    ∀ y ∈ M, ∀ b, Pseudo.Lands Btt.Rb y 0 b → IsConnected (Prim.fill y \ { b }) :=
  fun y hy b hb => by
  rw [MLC.MFacts.fill_eq]
  exact beta_aux hS janiszewski (Btt.boett hy) (Btt.Gr_M hy) hb

end MLC.McL
