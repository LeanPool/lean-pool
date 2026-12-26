/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Next

/-! # The triangle that is cut off

`Rim.exists_ear`: as long as there are edges, there are an edge `v → w` and a corner `z` such that
the triangle `v w z` contains no other corner, no edge enters it, and it lies in the region. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

theorem ccw_bary3 (a b c p q x : Pt) : ccw a b c * ccw p q x =
    ccw b c x * ccw p q a + ccw c a x * ccw p q b + ccw a b x * ccw p q c := by
  simp only [ccw]; ring

theorem cTri_sub {p q r a b c : Pt} (hD : 0 < ccw a b c) (ha : a ∈ CTri p q r) (hb : b ∈ CTri p q r)
    (hc : c ∈ CTri p q r) : CTri a b c ⊆ CTri p q r := by
  have key : ∀ {p q x : Pt}, x ∈ CTri a b c → 0 ≤ ccw p q a → 0 ≤ ccw p q b → 0 ≤ ccw p q c →
      0 ≤ ccw p q x := by
    intro p q x hx h1 h2 h3
    have h4 := ccw_bary3 a b c p q x
    have := mul_nonneg hx.2.1 h1
    have := mul_nonneg hx.2.2 h2
    have := mul_nonneg hx.1 h3
    by_contra h5
    nlinarith [mul_pos hD (neg_pos.2 (not_le.1 h5))]
  exact fun x hx => ⟨key hx ha.1 hb.1 hc.1, key hx ha.2.1 hb.2.1 hc.2.1, key hx ha.2.2 hb.2.2
    hc.2.2⟩

theorem left_mem_cTri {p q r : Pt} (h : 0 < ccw p q r) : p ∈ CTri p q r :=
  ⟨by simp, by rw [ccw_rot]; exact h.le, by simp⟩

theorem mid_mem_cTri {p q r : Pt} (h : 0 < ccw p q r) : q ∈ CTri p q r := by
  rw [← cTri_rot]; exact left_mem_cTri (by rwa [ccw_rot])

theorem right_mem_cTri {p q r : Pt} (h : 0 < ccw p q r) : r ∈ CTri p q r := by
  rw [← cTri_rot, ← cTri_rot]; exact left_mem_cTri (by rwa [ccw_rot'])

theorem convex_left (a b : Pt) : Convex ℝ {y | 0 < ccw a b y} := by
  intro x hx y hy s t hs ht hst
  change 0 < ccw _ _ _
  rw [ccw_combo _ _ _ _ hst]
  have hx : 0 < ccw a b x := hx
  have hy : 0 < ccw a b y := hy
  rcases hs.eq_or_lt with rfl | hs
  · have : t = 1 := by linarith
    rw [this]; linarith
  · have := mul_pos hs hx; have := mul_nonneg ht hy.le; linarith

theorem convex_inTri (p q r : Pt) : Convex ℝ {y | InTri p q r y} :=
  (convex_left p q).inter ((convex_left q r).inter (convex_left r p))

/-- beside a side, inside the triangle -/
theorem inTri_side {p q r m : Pt} (hD : 0 < ccw p q r) (hm : m ∈ openSegment ℝ p q) :
    {x | InTri p q r x} ∈ 𝓝[{y | 0 < ccw p q y}] m := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hm
  have h1 : 0 < ccw q r (s • p + t • q) := by
    rw [ccw_combo _ _ _ _ hst, ccw_rot]; simpa using mul_pos hs hD
  have h2 : 0 < ccw r p (s • p + t • q) := by
    have : ccw r p q = ccw p q r := ccw_rot' p q r
    rw [ccw_combo _ _ _ _ hst, this]; simpa using mul_pos ht hD
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (((isOpen_lt continuous_const (continuous_ccw q r)).mem_nhds h1 |> fun h =>
      inter_mem h ((isOpen_lt continuous_const (continuous_ccw r p)).mem_nhds h2))))

theorem exists_inTri {p q r : Pt} (hD : 0 < ccw p q r) : ∃ g, InTri p q r g := by
  have h1 : InTri p q r ((1 / 3 : ℝ) • p + (1 / 3 : ℝ) • q + (1 / 3 : ℝ) • r) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · have : ccw p q r = ccw p q r := rfl
      simp only [ccw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
      nlinarith
  exact ⟨_, h1⟩

/-- near a point of the closed triangle there are points of the open one -/
theorem near_inTri {p q r x : Pt} (hD : 0 < ccw p q r) (hx : x ∈ CTri p q r) {U : Set Pt}
    (hU : U ∈ 𝓝 x) : ∃ y ∈ U, InTri p q r y := by
  obtain ⟨g, hg⟩ := exists_inTri hD
  obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := g) hU
  refine ⟨_, hm, ?_, ?_, ?_⟩ <;> rw [ccw_combo _ _ _ _ hst]
  · linarith [mul_nonneg hs.le hx.1, mul_pos ht hg.1]
  · linarith [mul_nonneg hs.le hx.2.1, mul_pos ht hg.2.1]
  · linarith [mul_nonneg hs.le hx.2.2, mul_pos ht hg.2.2]

theorem not_inTri_left {p q r : Pt} : ¬ InTri p q r p := fun h => by have := h.1; simp at this
theorem not_inTri_mid {p q r : Pt} : ¬ InTri p q r q := fun h => by have := h.1; simp at this
theorem not_inTri_right {p q r : Pt} : ¬ InTri p q r r := fun h => by have := h.2.1; simp at this

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

/-- An *ear*: the triangle `v w z` with the edge `v → w` can be cut off. -/
structure Ear (p : V → Pt) (W : Finset (V × V)) (v w z : V) : Prop where
  mem : (v, w) ∈ W
  pos : 0 < ccw (p v) (p w) (p z)
  /-- no other corner in the closed triangle -/
  empty : ∀ c, p c ∈ CTri (p v) (p w) (p z) → c = v ∨ c = w ∨ c = z
  /-- no edge enters the triangle -/
  free : ∀ a b, (a, b) ∈ W → ∀ x ∈ segment ℝ (p a) (p b), ¬ InTri (p v) (p w) (p z) x
  one : ∀ᶠ y in Al, InTri (p v) (p w) (p z) y → wind p (ind W) y = 1

theorem Rim.exists_ear (h : Rim p W) (hW : W.Nonempty) : ∃ v w z, Ear p W v w z := by
  classical
  obtain ⟨v, hv⟩ := exists_first p hW
  obtain ⟨w, hw⟩ := hv.on
  obtain ⟨u, hu, hD, hnext⟩ := h.next hv hw
  have hvw : v ≠ w := h.ne hw
  have hwu : w ≠ u := fun e => (ne_of_ccw hD.ne').2.1 (by rw [e])
  have huv : u ≠ v := h.ne hu
  -- the corners in the triangle `v w u`
  let Y : Finset V := Finset.univ.filter fun y => On W y ∧ y ≠ v ∧ y ≠ w ∧ p y ∈ CTri (p v) (p w)
    (p u)
  have hYu : u ∈ Y := by
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨_, hu⟩, huv, hwu.symm, right_mem_cTri hD⟩
  have hYpos : ∀ y ∈ Y, p y ∈ CTri (p v) (p w) (p u) ∧ 0 < ccw (p v) (p w) (p y) := by
    intro y hy
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨hy.2.2.2, lt_of_le_of_ne hy.2.2.2.1 fun e => ?_⟩
    exact h.thin v w y hw (mem_openSegment_of_ne_left_right (fun e => hy.2.1 (h.inj e.symm))
      (fun e => hy.2.2.1 (h.inj e.symm)) (mem_side hD hy.2.2.2 e.symm))
  obtain ⟨z, hz, hnear⟩ := exists_near p hD Y ⟨u, hYu⟩ hYpos
  have hzT := (hYpos z hz).1
  have hpos := (hYpos z hz).2
  have hsub : CTri (p v) (p w) (p z) ⊆ CTri (p v) (p w) (p u) :=
    cTri_sub hpos (left_mem_cTri hD) (mid_mem_cTri hD) hzT
  have hsubO : ∀ x, InTri (p v) (p w) (p z) x → InTri (p v) (p w) (p u) x := by
    intro x hx
    have h1 := hsub hx.cTri
    refine ⟨hx.1, ?_, ?_⟩
    · have h2 := ccw_bary3 (p v) (p w) (p z) (p w) (p u) x
      have h3 : 0 < ccw (p w) (p u) (p v) := by rw [ccw_rot]; exact hD
      rw [ccw_self_left, mul_zero, add_zero] at h2
      have h4 := mul_pos hx.2.1 h3
      have h5 := mul_nonneg hx.1.le hzT.2.1
      by_contra h6
      nlinarith [mul_nonneg hpos.le (neg_nonneg.2 (not_lt.1 h6))]
    · have h2 := ccw_bary3 (p v) (p w) (p z) (p u) (p v) x
      have h3 : 0 < ccw (p u) (p v) (p w) := by rw [ccw_rot']; exact hD
      rw [ccw_self_right, mul_zero, zero_add] at h2
      have h4 := mul_pos hx.2.2 h3
      have h5 := mul_nonneg hx.1.le hzT.2.2
      by_contra h6
      nlinarith [mul_nonneg hpos.le (neg_nonneg.2 (not_lt.1 h6))]
  -- an edge does not reach the near side of the line `w z` from inside the triangle
  have key : ∀ a b, ((a, b) ∈ W ∨ (b, a) ∈ W) → ∀ x ∈ openSegment ℝ (p a) (p b),
      InTri (p v) (p w) (p z) x → ¬ 0 < ccw (p w) (p z) (p a) := by
    intro a b hab x hx hxT ha
    have hOa : On W a := by
      rcases hab with hab | hab
      · exact ⟨b, hab⟩
      · exact h.on_right hab
    by_cases haT : p a ∈ CTri (p v) (p w) (p u)
    · by_cases hav : a = v
      · subst hav
        obtain ⟨s, t, hs, ht, hst, e⟩ := hx
        have h1 := hxT.1
        rw [ccw_line hst e] at h1
        have h2 : 0 < ccw (p a) (p w) (p b) := by
          by_contra h4; nlinarith [mul_nonneg ht.le (neg_nonneg.2 (not_lt.1 h4))]
        have h3 := (hsubO x hxT).2.2
        rw [ccw_swap, ccw_line hst e] at h3
        nlinarith [mul_nonneg ht.le (hnext b hab h2)]
      by_cases haw : a = w
      · subst haw; simp at ha
      · exact ((hnear a (by simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
                            exact ⟨hOa, hav, haw, haT⟩)).1).not_gt ha
    · obtain ⟨x', hx', hs⟩ := exists_exit (hsubO x hxT) haT
      have hxa : x' ∈ openSegment ℝ (p a) (p b) := by
        obtain ⟨s, t, hs, ht, hst, e⟩ := hx
        obtain ⟨s', t', hs', ht', hst', e'⟩ := hx'
        refine ⟨s' * s + t', s' * t, by positivity, by positivity, ?_, ?_⟩
        · have : s' * s + t' + s' * t = s' * (s + t) + t' := by ring
          rw [this, hst, mul_one, hst']
        · rw [← e', ← e]; module
      have hx'pos : 0 < ccw (p w) (p z) x' := by
        obtain ⟨s', t', hs', ht', hst', e'⟩ := hx'
        rw [← e', ccw_combo _ _ _ _ hst']
        exact add_pos (mul_pos hs' hxT.2.1) (mul_pos ht' ha)
      have hcor : ∀ c, p c ≠ x' := fun c e => h.thin' hab c (e ▸ hxa)
      have hline : ccw (p a) (p b) x = 0 :=
        ccw_seg (openSegment_subset_segment _ _ _ hx)
      rcases hs with hs | hs | hs
      · have h1 := mem_openSegment_of_ne_left_right (hcor v) (hcor w) hs
        have h2 := hxT.1
        rcases h.cross hab (.inl hw) hxa h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hline] at h2; exact lt_irrefl _ h2
        · rw [ccw_swap, hline, neg_zero] at h2; exact lt_irrefl _ h2
      · obtain ⟨s, t, hs, ht, hst, e⟩ := hs
        rw [← e, ccw_combo _ _ _ _ hst, ccw_self_left, mul_zero, zero_add] at hx'pos
        nlinarith [mul_nonneg ht (neg_nonneg.2 (hnear u hYu).1)]
      · have h1 := mem_openSegment_of_ne_left_right (hcor u) (hcor v) hs
        have h2 := (hsubO x hxT).2.2
        rcases h.cross hab (.inl hu) hxa h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hline] at h2; exact lt_irrefl _ h2
        · rw [ccw_swap, hline, neg_zero] at h2; exact lt_irrefl _ h2
  have emptyOn : ∀ c, On W c → p c ∈ CTri (p v) (p w) (p z) → c = v ∨ c = w ∨ c = z := by
    intro c hc hcT
    by_cases h1 : c = v
    · exact .inl h1
    by_cases h2 : c = w
    · exact .inr (.inl h2)
    · refine .inr (.inr (h.inj ((hnear c ?_).2 hcT)))
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc, h1, h2, hsub hcT⟩
  have notOn : ∀ c, On W c → ¬ InTri (p v) (p w) (p z) (p c) := by
    intro c hc hcT
    rcases emptyOn c hc hcT.cTri with rfl | rfl | rfl
    · exact not_inTri_left hcT
    · exact not_inTri_mid hcT
    · exact not_inTri_right hcT
  have free : ∀ a b, (a, b) ∈ W → ∀ x ∈ segment ℝ (p a) (p b), ¬ InTri (p v) (p w) (p z) x := by
    intro a b hab x hx hxT
    have ha : p a ≠ x := by rintro rfl; exact notOn a ⟨b, hab⟩ hxT
    have hb : p b ≠ x := by rintro rfl; exact notOn b (h.on_right hab) hxT
    have hx := mem_openSegment_of_ne_left_right ha hb hx
    have h1 := key a b (.inl hab) x hx hxT
    have h2 := key b a (.inr hab) x (by rwa [openSegment_symm]) hxT
    obtain ⟨s, t, hs, ht, hst, e⟩ := hx
    have h3 := hxT.2.1
    rw [← e, ccw_combo _ _ _ _ hst] at h3
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 (not_lt.1 h1)), mul_nonneg ht.le (neg_nonneg.2
      (not_lt.1 h2))]
  have one : ∀ᶠ y in Al, InTri (p v) (p w) (p z) y → wind p (ind W) y = 1 := by
    have hm : (1 / 2 : ℝ) • p v + (1 / 2 : ℝ) • p w ∈ openSegment ℝ (p v) (p w) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    exact h.region_one (convex_inTri _ _ _).isPreconnected (fun a b hab x hx hs => free a b hab x
      hs hx)
      hw hm (inTri_side hpos hm)
  refine ⟨v, w, z, hw, hpos, fun c hc => ?_, free, one⟩
  by_cases hOn : On W c
  · exact emptyOn c hOn hc
  · exfalso
    have h1 := h.dead c fun b hb => hOn ⟨b, hb⟩
    obtain ⟨u, hu, t, ht, h2⟩ := mem_inf_iff.1 h1
    obtain ⟨U, hU, ho, hcU⟩ := mem_nhds_iff.1 hu
    obtain ⟨y, hy, hy'⟩ := near_inTri hpos hc (ho.mem_nhds hcU)
    have ht : ∀ᶠ y in Al, y ∈ t := ht
    obtain ⟨y, ⟨h3, h4⟩, h5, h6⟩ := exists_gm (ho.inter (isOpen_inTri _ _ _)) ⟨y, hy, hy'⟩ (ht.and
      one)
    have h7 : y ∈ {y | wind p (ind W) y = 0} := by rw [h2]; exact ⟨hU h3, h5⟩
    have h8 : wind p (ind W) y = 0 := h7
    rw [h6 h4] at h8
    exact one_ne_zero h8

end VertexGuards
