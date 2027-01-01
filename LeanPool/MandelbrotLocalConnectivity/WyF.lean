/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyE
public import LeanPool.MandelbrotLocalConnectivity.Chains

/-!
# The Wave Lemma, part F: the arcs over a side

`η : S h → S h'` as in part E, with real boundary values in `(x', y')` on `(α, β)`. The curve `g`
of `S h'` starts at `x'`.

* `Et.over_arc`: if `g` ends at `y'`, then a component of `g ∩ η (S h)` is the image of an arc
  from a point `≤ α` to a point `≥ β`;
* `Et.esc_arc`: if `g` goes to the top, then its last component is the image of a vertical arc.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wy
open MLC.Funnel

/-- `k` is a lift of `g` on the interval `(p, q)`, which is a component of the times in the image -/
structure Cmp (η : ℂ → ℂ) (h : ℝ) (g : ℝ → ℂ) (a b p q : ℝ) (k : ℝ → ℂ) : Prop where
  ap : a ≤ p
  pq : p < q
  qb : q ≤ b
  left : p = a ∨ g p ∉ η '' S h
  right : q = b ∨ g q ∉ η '' S h
  cont : ContinuousOn k (Ioo p q)
  lift : ∀ t ∈ Ioo p q, k t ∈ S h ∧ η (k t) = g t

/-- all lifts of parts of `g` converge at both ends -/
def Lnd (η : ℂ → ℂ) (h : ℝ) (g : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ p q,
    ∀ k : ℝ → ℂ,
      a ≤ p →
        p < q →
          q ≤ b →
            ContinuousOn k (Ioo p q) →
              (∀ t ∈ Ioo p q, k t ∈ S h ∧ η (k t) = g t) →
                (∃ z, Tendsto k (𝓝[>] p) (𝓝 z)) ∧ ∃ z, Tendsto k (𝓝[<] q) (𝓝 z)

namespace Et
variable {η : ℂ → ℂ} {h h' : ℝ} {d : ℕ}

/-- the end of a lift is real, if the end of the curve is not in the image and below the top
-/
lemma end_real (E : Et η h h' d) {l : Filter ℝ} [l.NeBot] {k g : ℝ → ℂ} {z w : ℂ}
    (hk : Tendsto k l (𝓝 z)) (hg : Tendsto g l (𝓝 w))
    (hl : ∀ᶠ t in l, k t ∈ S h ∧ η (k t) = g t) (h1 : w.im < h') (h2 : w ∉ η '' S h) :
    z = (z.re : ℂ) :=
  by
  have him : Tendsto (fun t => (k t).im) l (𝓝 z.im) := (continuous_im.tendsto z).comp hk
  have b1 : 0 ≤ z.im := ge_of_tendsto him (hl.mono fun t ht => ht.1.1.le)
  have b2 : z.im ≤ h := le_of_tendsto him (hl.mono fun t ht => ht.1.2.le)
  rcases b1.eq_or_lt with b1 | b1
  · exact Complex.ext (by simp) (by simp [← b1])
  exfalso
  rcases b2.eq_or_lt with b2 | b2
  · obtain ⟨δ, δ0, hδ⟩ := E.top ((h' - w.im) / 2) (by linarith)
    have h3 : (h' + w.im) / 2 ≤ w.im :=
      ge_of_tendsto ((continuous_im.tendsto w).comp hg)
        (by
          filter_upwards [hl, him.eventually_const_lt (show h - δ < z.im by linarith)] with
            t h4 h5
          have := hδ _ h4.1 h5
          rw [h4.2] at this; change _ ≤ (g t).im; linarith)
    linarith
  · have hz : z ∈ S h := ⟨b1, b2⟩
    have h3 : Tendsto (fun t => η (k t)) l (𝓝 (η z)) :=
      ((E.hol.continuousOn.continuousAt ((isOpen_S h).mem_nhds hz)).tendsto).comp hk
    exact h2 ⟨z, hz, tendsto_nhds_unique (h3.congr' (hl.mono fun t ht => ht.2)) hg⟩

/-- the image is open, and the inverse is continuous -/
lemma exists_lift (E : Et η h h' d) {g : ℝ → ℂ} {p q : ℝ} (hg : ContinuousOn g (Ioo p q))
    (hm : ∀ t ∈ Ioo p q, g t ∈ η '' S h) :
    ∃ k : ℝ → ℂ, ContinuousOn k (Ioo p q) ∧ ∀ t ∈ Ioo p q, k t ∈ S h ∧ η (k t) = g t :=
  by
  refine
    ⟨fun t => Function.invFunOn η (S h) (g t), ?_, fun t ht =>
      ⟨Function.invFunOn_mem (hm t ht), Function.invFunOn_eq (hm t ht)⟩⟩
  intro t ht
  obtain ⟨z, hz, e⟩ := hm t ht
  have e1 : Function.invFunOn η (S h) (g t) = z := by rw [← e]; exact E.inj.leftInvOn_invFunOn hz
  refine
    ((?_ : ContinuousAt (Function.invFunOn η (S h)) (g t))).comp_continuousWithinAt
      (hg t ht)
  rw [ContinuousAt, e1]
  intro N hN
  have h1 : IsOpen (η '' (interior N ∩ S h)) :=
    Chains.open_image E.hol E.inj (isOpen_interior.inter (isOpen_S h)) inter_subset_right
  refine
    Filter.mem_map.2
      (mem_of_superset (h1.mem_nhds ⟨z, ⟨mem_interior_iff_mem_nhds.2 hN, hz⟩, e⟩) ?_)
  rintro _ ⟨x, ⟨hx, hxS⟩, rfl⟩
  change Function.invFunOn η (S h) (η x) ∈ N
  rw [E.inj.leftInvOn_invFunOn hxS]; exact interior_subset hx

variable {g : ℝ → ℂ} {a b : ℝ}

lemma real_out (E : Et η h h' d) (x : ℝ) : (x : ℂ) ∉ η '' S h := fun ⟨z, hz, e⟩ => by
  have := (E.maps hz).1; rw [e, ofReal_im] at this; exact lt_irrefl _ this

/-- **The arcs over a side.** -/
theorem over_arc (E : Et η h h' d) {α β x' y' : ℝ} (hαβ : α < β) (hv : ∀ s ∈ Ioo α β,
    ∃ s' ∈ Ioo x' y', Tendsto η (𝓝[S h] (s : ℂ)) (𝓝 (s' : ℂ))) (hab : a < b) (gc : ContinuousOn g
    (Ioo a b)) (gm : ∀ t ∈ Ioo a b, g t ∈ S h')
    (ga : Tendsto g (𝓝[>] a) (𝓝 (x' : ℂ))) (gb : Tendsto g (𝓝[<] b) (𝓝 (y' : ℂ)))
        (hL : Lnd η h g a b) :
    ∃ p q k, Cmp η h g a b p q k ∧ ∃ x y : ℝ, x ≤ α ∧ β ≤ y ∧ Tendsto k (𝓝[>] p) (𝓝 (x : ℂ))
        ∧ Tendsto k (𝓝[<] q) (𝓝 (y : ℂ)) := by
  set m := (α + β) / 2 with hm0
  obtain ⟨m', ⟨m1, m2⟩, hm⟩ := hv m ⟨by linarith, by linarith⟩
  obtain ⟨A, hA, hB, a1, a2, a3, a4⟩ := E.sides hm m1 m2
  have hO : IsOpen (η '' S h) := Chains.open_image E.hol E.inj (isOpen_S h) Subset.rfl
  have hVO : Vl η h m ⊆ η '' S h := by rintro _ ⟨y, hy, rfl⟩; exact mem_image_of_mem _ (vl_mem hy)
  -- the times that are not in the image
  set ZA : Set ℝ := {t | t ∈ Icc a b ∧ (t = a ∨ t < b ∧ g t ∉ η '' S h ∧ g t ∈ A)} with hZA
  set ZB : Set ℝ := {t | t ∈ Icc a b ∧ (t = b ∨ a < t ∧ g t ∉ η '' S h ∧ g t ∉ A)} with hZB
  have gS : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
  have gS' : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b := Ioo_mem_nhdsLT hab
  have ga1 : ∀ᶠ t in 𝓝[>] a, g t ∈ A := (tendsto_nhdsWithin_iff.2 ⟨ga, gS.mono fun t ht => gm t
      ht⟩).eventually a1
  have gb1 : ∀ᶠ t in 𝓝[<] b, g t ∈ (S h' \ Vl η h m) \ A := (tendsto_nhdsWithin_iff.2 ⟨gb,
      gS'.mono fun t ht => gm t ht⟩).eventually a2
  obtain ⟨a', ha', ha2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ga1
  obtain ⟨b', hb', hb2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 gb1
  have gat : ∀ t ∈ Ioo a b, ContinuousAt g t := fun t ht => gc.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hW : ∀ t ∈ Ioo a b, g t ∉ η '' S h → g t ∉ A → g t ∈ (S h' \ Vl η h m) \ A :=
      fun t ht h1 h2 => ⟨⟨gm t ht, fun h3 => h1 (hVO h3)⟩, h2⟩
  have ZB0 : ZB ⊆ Icc a b := fun x hx => hx.1
  have hcB : IsClosed ZB := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have t1 : t ∈ Icc a b := closure_minimal ZB0 isClosed_Icc ht
    refine ⟨t1, or_iff_not_imp_left.2 fun hb0 => ?_⟩
    have tb := t1.2.lt_of_ne hb0
    rw [mem_closure_iff_frequently] at ht
    have ta : a < t := by
      refine t1.1.lt_of_ne ?_
      rintro rfl
      obtain ⟨x, ⟨x1, x2⟩, x3⟩ := (ht.and_eventually (Iio_mem_nhds (lt_min ha' tb))).exists
      rcases x2 with rfl | ⟨x4, -, x5⟩
      · exact absurd (lt_of_lt_of_le x3 (min_le_right _ _)) (lt_irrefl _)
      · exact x5 (ha2 ⟨x4, lt_of_lt_of_le x3 (min_le_left _ _)⟩)
    refine ⟨ta, fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨x, ⟨x1, x2⟩, x3, x4⟩ := (ht.and_eventually (((gat t ⟨ta, tb⟩).eventually
        (hO.mem_nhds h1)).and (Iio_mem_nhds tb))).exists
      exact (x2.resolve_left (ne_of_lt x4)).2.1 x3
    · obtain ⟨x, ⟨x1, x2⟩, x3, x4⟩ := (ht.and_eventually (((gat t ⟨ta, tb⟩).eventually
        (hA.mem_nhds h1)).and (Iio_mem_nhds tb))).exists
      exact (x2.resolve_left (ne_of_lt x4)).2.2 x3
  have ZA0 : ZA ⊆ Icc a b := fun x hx => hx.1
  have hcA : IsClosed ZA := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have t1 : t ∈ Icc a b := closure_minimal ZA0 isClosed_Icc ht
    refine ⟨t1, or_iff_not_imp_left.2 fun hb0 => ?_⟩
    have ta := t1.1.lt_of_ne (Ne.symm hb0)
    rw [mem_closure_iff_frequently] at ht
    have tb : t < b := by
      refine t1.2.lt_of_ne ?_
      rintro rfl
      obtain ⟨x, ⟨x1, x2⟩, x3⟩ := (ht.and_eventually (Ioi_mem_nhds (max_lt hb' ta))).exists
      rcases x2 with rfl | ⟨x4, -, x5⟩
      · exact absurd (lt_of_le_of_lt (le_max_right _ _) x3) (lt_irrefl _)
      · exact (hb2 ⟨lt_of_le_of_lt (le_max_left _ _) x3, x4⟩ : g x ∈ _ \ A).2 x5
    have h0 : g t ∉ η '' S h := fun h1 => by
      obtain ⟨x, ⟨x1, x2⟩, x3, x4⟩ := (ht.and_eventually (((gat t ⟨ta, tb⟩).eventually
          (hO.mem_nhds h1)).and (Ioi_mem_nhds ta))).exists
      exact (x2.resolve_left (ne_of_gt x4)).2.1 x3
    refine ⟨tb, h0, ?_⟩
    by_contra h1
    obtain ⟨x, ⟨x1, x2⟩, x3, x4⟩ := (ht.and_eventually (((gat t ⟨ta, tb⟩).eventually (hB.mem_nhds
        (hW t ⟨ta, tb⟩ h0 h1))).and (Ioi_mem_nhds ta))).exists
    exact x3.2 (x2.resolve_left (ne_of_gt x4)).2.2
  obtain ⟨q, hq, hqm⟩ := (isCompact_Icc.of_isClosed_subset hcB ZB0).exists_isLeast ⟨b, ⟨hab.le,
      le_rfl⟩, .inl rfl⟩
  obtain ⟨p, ⟨hp, hpq'⟩, hpm⟩ := (isCompact_Icc.of_isClosed_subset (hcA.inter isClosed_Iic)
      (inter_subset_left.trans ZA0)).exists_isGreatest ⟨a, ⟨⟨le_rfl, hab.le⟩, .inl rfl⟩, hq.1.1⟩
  have hpq : p < q := by
    refine lt_of_le_of_ne hpq' ?_
    rintro rfl
    rcases hp.2 with e | ⟨h1, h2, h3⟩ <;> rcases hq.2 with e' | ⟨h1', h2', h3'⟩
    · exact hab.ne (e.symm.trans e')
    · exact h1'.ne' e
    · exact h1.ne e'
    · exact h3' h3
  have hin : ∀ t ∈ Ioo p q, t ∈ Ioo a b := fun t ht => ⟨hp.1.1.trans_lt ht.1, ht.2.trans_le hq.1.2⟩
  have himg : ∀ t ∈ Ioo p q, g t ∈ η '' S h := fun t ht => by
    by_contra h1
    have h2 := hin t ht
    by_cases h3 : g t ∈ A
    · exact absurd (hpm ⟨⟨Ioo_subset_Icc_self h2, .inr ⟨h2.2, h1, h3⟩⟩, ht.2.le⟩) (not_le.2 ht.1)
    · exact absurd (hqm ⟨Ioo_subset_Icc_self h2, .inr ⟨h2.1, h1, h3⟩⟩) (not_le.2 ht.2)
  obtain ⟨k, k1, k2⟩ := E.exists_lift (gc.mono hin) himg
  -- the two ends
  have lp : ∃ w, Tendsto g (𝓝[>] p) (𝓝 w) ∧ w.im < h' ∧ w ∉ η '' S h ∧ (∀ s' ∈ Ioo x' y',
      w ≠ ((s' : ℝ) : ℂ)) ∧ ∀ᶠ t in 𝓝[>] p, g t ∈ A := by
    by_cases e : p = a
    · rw [e]
      exact ⟨x', ga, by simpa using E.h0', E.real_out _, fun s' hs' e' => hs'.1.ne (by
          exact_mod_cast e'), ga1⟩
    · obtain ⟨h1, h2, h3⟩ := hp.2.resolve_left e
      have h4 : p ∈ Ioo a b := ⟨hp.1.1.lt_of_ne (Ne.symm e), h1⟩
      refine ⟨g p, (gat p h4).tendsto.mono_left nhdsWithin_le_nhds, (gm p h4).2, h2,
          fun s' _ e' => ?_, ((gat p h4).tendsto.mono_left nhdsWithin_le_nhds).eventually
          (hA.mem_nhds h3)⟩
      have := (gm p h4).1; rw [e', ofReal_im] at this; exact lt_irrefl _ this
  have lq : ∃ w, Tendsto g (𝓝[<] q) (𝓝 w) ∧ w.im < h' ∧ w ∉ η '' S h ∧ (∀ s' ∈ Ioo x' y',
      w ≠ ((s' : ℝ) : ℂ)) ∧ ∀ᶠ t in 𝓝[<] q, g t ∈ (S h' \ Vl η h m) \ A := by
    by_cases e : q = b
    · rw [e]
      exact ⟨y', gb, by simpa using E.h0', E.real_out _, fun s' hs' e' => hs'.2.ne' (by
          exact_mod_cast e'), gb1⟩
    · obtain ⟨h1, h2, h3⟩ := hq.2.resolve_left e
      have h4 : q ∈ Ioo a b := ⟨h1, hq.1.2.lt_of_ne e⟩
      refine ⟨g q, (gat q h4).tendsto.mono_left nhdsWithin_le_nhds, (gm q h4).2, h2,
          fun s' _ e' => ?_, ((gat q h4).tendsto.mono_left nhdsWithin_le_nhds).eventually
          (hB.mem_nhds (hW q h4 h2 h3))⟩
      have := (gm q h4).1; rw [e', ofReal_im] at this; exact lt_irrefl _ this
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := hL p q k hp.1.1 hpq hq.1.2 k1 k2
  have ip : ∀ᶠ t in 𝓝[>] p, k t ∈ S h ∧ η (k t) = g t := mem_of_superset (Ioo_mem_nhdsGT hpq) k2
  have iq : ∀ᶠ t in 𝓝[<] q, k t ∈ S h ∧ η (k t) = g t := mem_of_superset (Ioo_mem_nhdsLT hpq) k2
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := lp
  obtain ⟨w', w1', w2', w3', w4', w5'⟩ := lq
  have ez := E.end_real hz w1 ip w2 w3
  have ez' := E.end_real hz' w1' iq w2' w3'
  have out : ∀ {l : Filter ℝ} [l.NeBot] {z w : ℂ}, Tendsto k l (𝓝 z) → Tendsto g l (𝓝 w)
      → (∀ᶠ t in l, k t ∈ S h ∧ η (k t) = g t) → z = (z.re : ℂ) → (∀ s' ∈ Ioo x' y', w ≠ ((s' : ℝ)
      : ℂ)) → z.re ∉ Ioo α β := fun {l _ z w} j1 j2 j3 j4 j5 j6 => by
    obtain ⟨s', hs', j7⟩ := hv _ j6
    rw [← j4] at j7
    have j8 : Tendsto (fun t => η (k t)) l (𝓝 (s' : ℂ)) := j7.comp (tendsto_nhdsWithin_iff.2 ⟨j1,
        j3.mono fun t ht => ht.1⟩)
    exact j5 s' hs' (tendsto_nhds_unique j2 (j8.congr' (j3.mono fun t ht => ht.2)))
  refine ⟨p, q, k, ⟨hp.1.1, hpq, hq.1.2, ?_, ?_, k1, k2⟩, z.re, z'.re, ?_, ?_, by rwa [← ez],
      by rwa [← ez']⟩
  · exact hp.2.imp id fun h => h.2.1
  · exact hq.2.imp id fun h => h.2.1
  · have h1 : z.re ≤ m := le_of_tendsto ((continuous_re.tendsto z).comp hz) (by
      filter_upwards [ip, w5] with t h1 h2
      by_contra! h3
      exact (a4 _ h1.1 h3).2 (by rw [h1.2]; exact h2))
    by_contra! h2
    exact out hz w1 ip ez w4 ⟨h2, by linarith⟩
  · have h1 : m ≤ z'.re := ge_of_tendsto ((continuous_re.tendsto z').comp hz') (by
      filter_upwards [iq, w5'] with t h1 h2
      by_contra! h3
      exact h2.2 (by rw [← h1.2]; exact a3 _ h1.1 h3))
    by_contra! h2
    exact out hz' w1' iq ez' w4' ⟨by linarith, h2⟩

/-- below the top stays below the top -/
lemma below (E : Et η h h' d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ z ∈ S h, z.im ≤ h - δ → (η z).im ≤ h' - ε :=
  by
  obtain ⟨ε, ε0, δ', δ0, h1⟩ := E.low
  have hd : (0 : ℝ) < d := by exact_mod_cast E.d0
  rcases lt_or_ge (h - δ) δ' with h2 | h2
  · exact ⟨ε, ε0, fun z hz h3 => h1 z hz (h3.trans_lt h2)⟩
  have hR : Icc (0 : ℝ) d ×ℂ Icc δ' (h - δ) ⊆ S h := fun z hz =>
    ⟨δ0.trans_le hz.2.1, by linarith [hz.2.2]⟩
  obtain ⟨w, hw, h3⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn (s :=
      Icc (0 : ℝ) d ×ℂ Icc δ' (h - δ)) ⟨⟨0, δ'⟩, ⟨le_rfl, hd.le⟩, le_rfl, h2⟩
      (continuous_im.comp_continuousOn (E.hol.continuousOn.mono hR))
  have h4 := (E.maps (hR hw)).2
  have hp : ∀ (k : ℕ), ∀ z ∈ S h, (η (z + k * d)).im = (η z).im := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro z hz
      have h5 := E.per (z + k * d) (by simpa [S] using hz)
      rw [show z + ((k + 1 : ℕ) : ℂ) * d = z + k * d + d by push_cast; ring, h5, add_im,
        ih z hz];
      simp
  refine ⟨min ε (h' - (η w).im), lt_min ε0 (by linarith), fun z hz h5 => ?_⟩
  rcases lt_or_ge z.im δ' with h6 | h6
  · linarith [h1 z hz h6, min_le_left ε (h' - (η w).im)]
  suffices h7 : (η z).im ≤ (η w).im by linarith [min_le_right ε (h' - (η w).im)]
  set j := ⌊z.re / d⌋ with hj
  have j1 : (j : ℝ) * d ≤ z.re := (le_div_iff₀ hd).1 (Int.floor_le _)
  have j2 : z.re < (j + 1) * d := (div_lt_iff₀ hd).1 (Int.lt_floor_add_one _)
  set z₀ : ℂ := z - (j * d : ℝ) with hz0
  have k1 : z₀ ∈ Icc (0 : ℝ) d ×ℂ Icc δ' (h - δ) :=
    by
    refine ⟨?_, ?_⟩
    · change z₀.re ∈ Icc (0 : ℝ) d; rw [hz0, sub_re, ofReal_re];
      exact ⟨by linarith, by linarith⟩
    · change z₀.im ∈ Icc δ' (h - δ); rw [hz0, sub_im, ofReal_im, sub_zero]; exact ⟨h6, h5⟩
  have k2 : (η z₀).im ≤ (η w).im := h3 k1
  have k3 : (η z).im = (η z₀).im :=
    by
    obtain ⟨n, hn | hn⟩ := j.eq_nat_or_neg
    · rw [← hp n z₀ (hR k1)]; congr 2; rw [hz0, hn]; push_cast; ring
    · rw [← hp n z hz]; congr 2; rw [hz0, hn]; push_cast; ring
  rw [k3]; exact k2

/-- **The arc to the top.** -/
theorem esc_arc (E : Et η h h' d) {x' : ℝ} (hab : a < b) (gc : ContinuousOn g (Ioo a b))
    (gm : ∀ t ∈ Ioo a b, g t ∈ S h') (ga : Tendsto g (𝓝[>] a) (𝓝 (x' : ℂ)))
    (gb : Tendsto (fun t => (g t).im) (𝓝[<] b) (𝓝 h')) (hL : Lnd η h g a b) :
    ∃ p k,
      Cmp η h g a b p b k ∧
        (∃ x : ℝ, Tendsto k (𝓝[>] p) (𝓝 (x : ℂ))) ∧
          Tendsto (fun t => (k t).im) (𝓝[<] b) (𝓝 h) :=
  by
  have hO : IsOpen (η '' S h) := Chains.open_image E.hol E.inj (isOpen_S h) Subset.rfl
  have gat : ∀ t ∈ Ioo a b, ContinuousAt g t := fun t ht =>
    gc.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨ε, ε0, hε⟩ := E.cov
  obtain ⟨b', hb', hb2⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1
      ((gb.eventually_const_lt (show h' - ε < h' by linarith)).and (Ioo_mem_nhdsLT hab))
  have hbb : ∀ t ∈ Ioo b' b, g t ∈ η '' S h := fun t ht => hε _ (gm t (hb2 ht).2) (hb2 ht).1
  set Z : Set ℝ := {t | t ∈ Icc a b ∧ (t = a ∨ t < b ∧ g t ∉ η '' S h)} with hZ
  have Z0 : Z ⊆ Icc a b := fun x hx => hx.1
  have hc : IsClosed Z :=
    by
    refine isClosed_of_closure_subset fun t ht => ?_
    have t1 : t ∈ Icc a b := closure_minimal Z0 isClosed_Icc ht
    refine ⟨t1, or_iff_not_imp_left.2 fun hb0 => ?_⟩
    have ta := t1.1.lt_of_ne (Ne.symm hb0)
    rw [mem_closure_iff_frequently] at ht
    have tb : t < b := by
      refine t1.2.lt_of_ne ?_
      rintro rfl
      obtain ⟨x, ⟨x1, x2⟩, x3⟩ := (ht.and_eventually (Ioi_mem_nhds (max_lt hb' ta))).exists
      rcases x2 with rfl | ⟨x4, x5⟩
      · exact absurd (lt_of_le_of_lt (le_max_right _ _) x3) (lt_irrefl _)
      · exact x5 (hbb x ⟨lt_of_le_of_lt (le_max_left _ _) x3, x4⟩)
    refine ⟨tb, fun h1 => ?_⟩
    obtain ⟨x, ⟨x1, x2⟩, x3, x4⟩ :=
      (ht.and_eventually
          (((gat t ⟨ta, tb⟩).eventually (hO.mem_nhds h1)).and (Ioi_mem_nhds ta))).exists
    exact (x2.resolve_left (ne_of_gt x4)).2 x3
  obtain ⟨p, hp, hpm⟩ :=
    (isCompact_Icc.of_isClosed_subset hc Z0).exists_isGreatest
      ⟨a, ⟨le_rfl, hab.le⟩, .inl rfl⟩
  have hpb : p < b := hp.2.elim (fun e => e ▸ hab) fun h => h.1
  have hin : ∀ t ∈ Ioo p b, t ∈ Ioo a b := fun t ht => ⟨hp.1.1.trans_lt ht.1, ht.2⟩
  have himg : ∀ t ∈ Ioo p b, g t ∈ η '' S h := fun t ht =>
    by
    by_contra h1
    exact absurd (hpm ⟨Ioo_subset_Icc_self (hin t ht), .inr ⟨ht.2, h1⟩⟩) (not_le.2 ht.1)
  obtain ⟨k, k1, k2⟩ := E.exists_lift (gc.mono hin) himg
  have lp : ∃ w, Tendsto g (𝓝[>] p) (𝓝 w) ∧ w.im < h' ∧ w ∉ η '' S h :=
    by
    by_cases e : p = a
    · rw [e]; exact ⟨x', ga, by simpa using E.h0', E.real_out _⟩
    · obtain ⟨h1, h2⟩ := hp.2.resolve_left e
      have h4 : p ∈ Ioo a b := ⟨hp.1.1.lt_of_ne (Ne.symm e), h1⟩
      exact ⟨g p, (gat p h4).tendsto.mono_left nhdsWithin_le_nhds, (gm p h4).2, h2⟩
  obtain ⟨⟨z, hz⟩, -⟩ := hL p b k hp.1.1 hpb le_rfl k1 k2
  obtain ⟨w, w1, w2, w3⟩ := lp
  have ez := E.end_real hz w1 (mem_of_superset (Ioo_mem_nhdsGT hpb) k2) w2 w3
  refine
    ⟨p, k, ⟨hp.1.1, hpb, le_rfl, hp.2.imp id fun h => h.2, .inl rfl, k1, k2⟩,
      ⟨z.re, by rwa [← ez]⟩, ?_⟩
  rw [tendsto_order]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨ε', e0, he⟩ := E.below (δ := h - y) (by linarith)
    filter_upwards [gb.eventually_const_lt (show h' - ε' < h' by linarith),
      Ioo_mem_nhdsLT hpb] with t h1 h2
    by_contra! h3
    have := he _ (k2 t h2).1 (by linarith)
    rw [(k2 t h2).2] at this; linarith
  · filter_upwards [Ioo_mem_nhdsLT hpb] with t h2 using (k2 t h2).1.2.trans hy

end Et

end MLC.Wy
