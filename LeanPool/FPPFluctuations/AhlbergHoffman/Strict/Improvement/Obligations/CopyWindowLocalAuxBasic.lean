/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.RecordEdges

/-!
# Helpers for `copyWindow_local`: walks sharing a window record are reindexings of each other

Two parametrized walks whose records over a window of nominal levels `[A, B]` agree (`roadRecord`)
agree, up to a
shift `κ` of the occurrence coordinate, on the vertex occurrences and on the clock of the window
(`occurrence_reindex`). `WindowAgree` packages this together with the equality of the weights paid
on the edges of
the window; it transports first cuts (`WindowAgree.cutParameter_eq`), walk points, the fractional
occurrence cost,
the forward excess (`WindowAgree.forwardExcess_eq`, `WindowAgree.forward_cuts`) and the set of
triples of positions,
levels and forward excesses over the occurrences of a level window (`WindowAgree.triples_eq`).
-/

@[expose] public section

open Set
open AhlbergHoffman.Strict.R415.P1

namespace AhlbergHoffman.Strict.Improvement.CopyWindowLocal

theorem cut_lt_last {p : ParametrizedWalk} {A B : ℝ} (h : A < B) :
    cutParameter p A < lastParameter p B := by
  by_contra hc
  have := clock_monotone p (not_lt.mp hc)
  rw [clock_lastParameter, clock_cutParameter] at this
  linarith

/-- Equal records of two walks over a nondegenerate occurrence window give a shift `κ` carrying the
vertex occurrences
and the clock of the first window onto those of the second. -/
theorem occurrence_reindex {p q : ParametrizedWalk} {l r l' r' : ℝ} (hlr : l < r) (hlr' : l' < r')
    (h : occurrenceRecord p l r = occurrenceRecord q l' r') :
    ∃ κ : ℤ, l' = l + κ ∧ r' = r + κ ∧
      (∀ j ∈ Finset.Icc ⌊l⌋ ⌈r⌉, q.val.1 (j + κ) = p.val.1 j) ∧
      (∀ u ∈ Icc l r, q.val.2 (u + κ) = p.val.2 u) := by
  have h2 := congrArg Prod.snd h
  rw [Roads.occurrenceRecord_list hlr, Roads.occurrenceRecord_list hlr'] at h2
  have hfc : ⌊l⌋ < ⌈r⌉ := Int.floor_lt_ceil_of_lt hlr
  have hfc' : ⌊l'⌋ < ⌈r'⌉ := Int.floor_lt_ceil_of_lt hlr'
  have hlen := congrArg List.length h2
  simp only [List.length_map, List.length_range] at hlen
  have hN2 : (⌈r'⌉ - ⌊l'⌋).toNat = (⌈r⌉ - ⌊l⌋).toNat := hlen.symm
  rw [hN2] at h2
  have hent : ∀ k < (⌈r⌉ - ⌊l⌋).toNat, occurrenceEntry (p, l, r) k = occurrenceEntry (q, l', r') k
  := by
    intro k hk
    exact (List.map_inj_left.mp h2) k (List.mem_range.mpr hk)
  have key : ∀ k < (⌈r⌉ - ⌊l⌋).toNat,
      p.val.1 (⌊l⌋ + k) = q.val.1 (⌊l'⌋ + k) ∧ p.val.1 (⌊l⌋ + k + 1) = q.val.1 (⌊l'⌋ + k + 1) ∧
      max l ((⌊l⌋ + k : ℤ) : ℝ) - ((⌊l⌋ + k : ℤ) : ℝ) = max l' ((⌊l'⌋ + k : ℤ) : ℝ) - ((⌊l'⌋ + k :
      ℤ) : ℝ) ∧
      min r (((⌊l⌋ + k : ℤ) : ℝ) + 1) - ((⌊l⌋ + k : ℤ) : ℝ) = min r' (((⌊l'⌋ + k : ℤ) : ℝ) + 1) -
      ((⌊l'⌋ + k : ℤ) : ℝ) ∧
      segmentClock p (max l ((⌊l⌋ + k : ℤ) : ℝ)) (min r (((⌊l⌋ + k : ℤ) : ℝ) + 1)) =
        segmentClock q (max l' ((⌊l'⌋ + k : ℤ) : ℝ)) (min r' (((⌊l'⌋ + k : ℤ) : ℝ) + 1)) := by
    intro k hk
    have := hent k hk
    simp only [occurrenceEntry, occurrenceLeft, occurrenceRight, occurrenceIndex, Prod.mk.injEq]
      at this
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := this
    exact ⟨h1, h2, h3, h4, h5⟩
  have hNz : (((⌈r⌉ - ⌊l⌋).toNat : ℕ) : ℤ) = ⌈r⌉ - ⌊l⌋ := Int.toNat_of_nonneg (by omega)
  have hceil : ⌈r'⌉ - ⌊l'⌋ = ⌈r⌉ - ⌊l⌋ := by omega
  set κ : ℤ := ⌊l'⌋ - ⌊l⌋ with hκ
  -- the left end
  have hl' : l' = l + κ := by
    have h0 := (key 0 (by omega)).2.2.1
    simp only [Nat.cast_zero, add_zero, max_eq_left (Int.floor_le l), max_eq_left (Int.floor_le l')]
    at h0
    rw [hκ]; push_cast; linarith
  -- the right end
  have hr' : r' = r + κ := by
    have h0 := (key ((⌈r⌉ - ⌊l⌋).toNat - 1) (by omega)).2.2.2.1
    have e1 : ⌊l⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) + 1 = ⌈r⌉ := by omega
    have e2 : ⌊l'⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) + 1 = ⌈r'⌉ := by omega
    have e1' : ((⌊l⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 = (⌈r⌉ : ℝ) := by
      exact_mod_cast e1
    have e2' : ((⌊l'⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 = (⌈r'⌉ : ℝ) := by
      exact_mod_cast e2
    rw [e1', e2', min_eq_left (Int.le_ceil r), min_eq_left (Int.le_ceil r')] at h0
    have e3 : ((⌈r'⌉ : ℤ) : ℝ) - ⌈r⌉ = κ := by
      have : ⌈r'⌉ - ⌈r⌉ = κ := by omega
      exact_mod_cast this
    have e4 : (((⌊l⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) : ℤ) : ℝ)) = (⌈r⌉ : ℝ) - 1 := by linarith
    have e5 : (((⌊l'⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) : ℤ) : ℝ)) = (⌈r'⌉ : ℝ) - 1 := by linarith
    rw [e4, e5] at h0
    linarith
  refine ⟨κ, hl', hr', ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hjr : j < ⌈r⌉
    · have h1 := (key (j - ⌊l⌋).toNat (by omega)).1
      have e1 : ⌊l⌋ + ((j - ⌊l⌋).toNat : ℤ) = j := by omega
      have e2 : ⌊l'⌋ + ((j - ⌊l⌋).toNat : ℤ) = j + κ := by omega
      rw [e1, e2] at h1
      exact h1.symm
    · have hj' : j = ⌈r⌉ := by omega
      have h1 := (key ((⌈r⌉ - ⌊l⌋).toNat - 1) (by omega)).2.1
      have e1 : ⌊l⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) + 1 = j := by omega
      have e2 : ⌊l'⌋ + (((⌈r⌉ - ⌊l⌋).toNat - 1 : ℕ) : ℤ) + 1 = j + κ := by omega
      rw [e1, e2] at h1
      exact h1.symm
  · intro u hu
    obtain ⟨hlu, hur⟩ := hu
    set i : ℤ := min ⌊u⌋ (⌈r⌉ - 1) with hi
    have hi1 : ⌊l⌋ ≤ i := by
      have := Int.floor_mono hlu
      omega
    have hi2 : i ≤ ⌈r⌉ - 1 := min_le_right _ _
    have hi3 : i ≤ ⌊u⌋ := min_le_left _ _
    have hk : (i - ⌊l⌋).toNat < (⌈r⌉ - ⌊l⌋).toNat := by omega
    have e1 : ⌊l⌋ + ((i - ⌊l⌋).toNat : ℤ) = i := by omega
    have e2 : ⌊l'⌋ + ((i - ⌊l⌋).toNat : ℤ) = i + κ := by omega
    have h5 := (key (i - ⌊l⌋).toNat hk).2.2.2.2
    rw [e1, e2] at h5
    have hiu : (i : ℝ) ≤ u := (Int.cast_le.mpr hi3).trans (Int.floor_le u)
    have hiu' : u ≤ (i : ℝ) + 1 := by
      by_cases hc : ⌊u⌋ ≤ ⌈r⌉ - 1
      · have : i = ⌊u⌋ := min_eq_left hc
        rw [this]; exact (Int.lt_floor_add_one u).le
      · have : i = ⌈r⌉ - 1 := min_eq_right (by omega)
        rw [this]; push_cast; linarith [Int.le_ceil r]
    have hlt : max l (i : ℝ) < min r ((i : ℝ) + 1) := by
      refine max_lt (lt_min hlr ?_) (lt_min ?_ (by linarith))
      · have := Int.lt_floor_add_one l
        have h6 : (⌊l⌋ : ℝ) ≤ i := Int.cast_le.mpr hi1
        linarith
      · have h6 : ((i : ℤ) : ℝ) ≤ ((⌈r⌉ - 1 : ℤ) : ℝ) := Int.cast_le.mpr hi2
        have := Int.ceil_lt_add_one r
        push_cast at h6
        linarith
    set a := max l (i : ℝ) with ha
    set b := min r ((i : ℝ) + 1) with hb
    have hau : a ≤ u := max_le hlu hiu
    have hub : u ≤ b := le_min hur hiu'
    have hba : 0 < b - a := sub_pos.mpr hlt
    have ht0 : 0 ≤ (u - a) / (b - a) := div_nonneg (sub_nonneg.mpr hau) hba.le
    have ht1 : (u - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
    have hmax : max l' ((i + κ : ℤ) : ℝ) = a + κ := by
      rw [hl']; push_cast; rw [ha, max_add_add_right]
    have hmin : min r' (((i + κ : ℤ) : ℝ) + 1) = b + κ := by
      rw [hr']; push_cast
      rw [hb, show (i : ℝ) + κ + 1 = ((i : ℝ) + 1) + κ by ring, min_add_add_right]
    rw [hmax, hmin] at h5
    have h6 := congrArg (fun f : C(unitInterval, ℝ) => f ⟨(u - a) / (b - a), ht0, ht1⟩) h5
    simp only [segmentClock, ContinuousMap.coe_mk] at h6
    have e3 : a + (u - a) / (b - a) * (b - a) = u := by field_simp; ring
    have e4 : a + κ + (u - a) / (b - a) * (b + κ - (a + κ)) = u + κ := by
      rw [show b + κ - (a + κ) = b - a by ring]; linarith [e3]
    rw [e3, e4] at h6
    exact h6.symm


/-- Data of two walks `p`, `q` whose records over the window `[A, B]` of nominal levels agree, with
`q` the
reindexing by `κ` of `p` on the occurrences of the window, and with the weights `ω`, `ω'` agreeing
  on the
edges of `p` in the window. -/
structure WindowAgree (p q : ParametrizedWalk) (ω ω' : Config) (A B : ℝ) (κ : ℤ) : Prop where
  cut : cutParameter q A = cutParameter p A + κ
  last : lastParameter q B = lastParameter p B + κ
  vertex : ∀ j ∈ Finset.Icc ⌊cutParameter p A⌋ ⌈lastParameter p B⌉, q.val.1 (j + κ) = p.val.1 j
  clock : ∀ u ∈ Icc (cutParameter p A) (lastParameter p B), q.val.2 (u + κ) = p.val.2 u
  weight : ∀ j ∈ Finset.Ico ⌊cutParameter p A⌋ ⌈lastParameter p B⌉,
    ω' ⟨s(p.val.1 j, p.val.1 (j + 1)), p.property.1 j⟩ = ω ⟨s(p.val.1 j, p.val.1 (j + 1)),
        p.property.1 j⟩

variable {p q : ParametrizedWalk} {ω ω' : Config} {A B lo hi : ℝ} {κ : ℤ}

theorem WindowAgree.symm (h : WindowAgree p q ω ω' A B κ) : WindowAgree q p ω' ω A B (-κ) := by
  have hl : ⌊cutParameter q A⌋ = ⌊cutParameter p A⌋ + κ := by
    rw [h.cut, Int.floor_add_intCast]
  have hr : ⌈lastParameter q B⌉ = ⌈lastParameter p B⌉ + κ := by
    rw [h.last, Int.ceil_add_intCast]
  refine ⟨by rw [h.cut]; push_cast; ring, by rw [h.last]; push_cast; ring, ?_, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc, hl, hr] at hj
    have := h.vertex (j + -κ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show j + -κ + κ = j by omega] at this
    exact this.symm
  · intro u hu
    rw [h.cut, h.last] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hmem : u + ((-κ : ℤ) : ℝ) ∈ Icc (cutParameter p A) (lastParameter p B) := by
      push_cast; constructor <;> linarith
    have := h.clock _ hmem
    rw [show u + ((-κ : ℤ) : ℝ) + κ = u by push_cast; ring] at this
    exact this.symm
  · intro j hj
    rw [Finset.mem_Ico, hl, hr] at hj
    have hmem : j + -κ ∈ Finset.Ico ⌊cutParameter p A⌋ ⌈lastParameter p B⌉ :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hw := h.weight _ hmem
    have hv0 := h.vertex (j + -κ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hv1 := h.vertex (j + -κ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show j + -κ + κ = j by omega] at hv0
    rw [show j + -κ + 1 + κ = j + 1 by omega] at hv1
    have he : (⟨s(q.val.1 j, q.val.1 (j + 1)),
        q.property.1 j⟩ : Edge) = ⟨s(p.val.1 (j + -κ), p.val.1 (j + -κ +
    1)), p.property.1 _⟩ := by
      apply Subtype.ext
      change s(_, _) = s(_, _)
      rw [hv0, hv1]
    rw [he]
    exact hw.symm

/-- The first cuts of levels in the window are shifted by `κ`. -/
theorem WindowAgree.cutParameter_eq (h : WindowAgree p q ω ω' A B κ) {t : ℝ}
    (ht : t ∈ Icc A B) : cutParameter q t = cutParameter p t + κ := by
  have hcl : cutParameter p A ≤ cutParameter p t := cutParameter_mono p ht.1
  have hcr : cutParameter p t ≤ lastParameter p B := cutParameter_le_lastParameter p ht.2
  apply le_antisymm
  · refine (cutParameter_le_iff q t _).mpr ?_
    rw [h.clock _ ⟨hcl, hcr⟩]
    exact cutParameter_mem p t
  · by_contra hcon
    replace hcon := lt_of_not_ge hcon
    have h1 : cutParameter q A ≤ cutParameter q t := cutParameter_mono q ht.1
    rw [h.cut] at h1
    have hmem : cutParameter q t - κ ∈ Icc (cutParameter p A) (lastParameter p B) :=
      ⟨by linarith, by linarith⟩
    have h2 := h.clock _ hmem
    rw [sub_add_cancel, clock_cutParameter] at h2
    have h3 := (cutParameter_le_iff p t (cutParameter q t - κ)).mpr h2.le
    linarith


theorem WindowAgree.walkPoint_eq (h : WindowAgree p q ω ω' A B κ) {u : ℝ}
    (hu1 : cutParameter p A ≤ u) (hu2 : u < lastParameter p B) :
    walkPoint q (u + κ) = walkPoint p u := by
  have hf1 : ⌊cutParameter p A⌋ ≤ ⌊u⌋ := Int.floor_mono hu1
  have hf2 : ⌊u⌋ + 1 ≤ ⌈lastParameter p B⌉ := by
    have h1 : (⌊u⌋ : ℝ) < ⌈lastParameter p B⌉ :=
      lt_of_le_of_lt (Int.floor_le u) (lt_of_lt_of_le hu2 (Int.le_ceil _))
    have := Int.cast_lt.mp h1
    omega
  have hv0 := h.vertex ⌊u⌋ (Finset.mem_Icc.mpr ⟨hf1, by omega⟩)
  have hv1 := h.vertex (⌊u⌋ + 1) (Finset.mem_Icc.mpr ⟨by omega, hf2⟩)
  have hf : u + (κ : ℝ) - ((⌊u⌋ + κ : ℤ) : ℝ) = u - (⌊u⌋ : ℤ) := by push_cast; ring
  simp only [walkPoint, Int.floor_add_intCast, hf]
  rw [show ⌊u⌋ + κ + 1 = (⌊u⌋ + 1) + κ by omega, hv0, hv1]

theorem occurrenceOverlap_add (a b : ℝ) (k κ : ℤ) :
    Roads.occurrenceOverlap (a + κ) (b + κ) (k + κ) = Roads.occurrenceOverlap a b k := by
  unfold Roads.occurrenceOverlap
  push_cast
  rw [show (k : ℝ) + κ + 1 = ((k : ℝ) + 1) + κ by ring, min_add_add_right, max_add_add_right]
  congr 1
  ring

theorem occurrenceOverlap_eq_zero {a b : ℝ} {k : ℤ} (h : b ≤ k) : Roads.occurrenceOverlap a b k = 0
:= by
  unfold Roads.occurrenceOverlap
  have h1 : min b ((k : ℝ) + 1) ≤ b := min_le_left _ _
  have h2 : (k : ℝ) ≤ max a k := le_max_right _ _
  exact max_eq_left (by linarith)

theorem WindowAgree.cost_eq (h : WindowAgree p q ω ω' A B κ) {a b : ℝ}
    (ha : cutParameter p A ≤ a) (hb : b < lastParameter p B) :
    fractionalOccurrenceCost ω' q (a + κ) (b + κ) = fractionalOccurrenceCost ω p a b := by
  unfold fractionalOccurrenceCost
  rw [Int.floor_add_intCast, Int.ceil_add_intCast, ← Finset.map_add_right_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [addRightEmbedding_apply]
  rw [occurrenceOverlap_add]
  by_cases hkb : (k : ℝ) < b
  · have hk1 : ⌊cutParameter p A⌋ ≤ k := le_trans (Int.floor_mono ha) (Finset.mem_Icc.mp hk).1
    have hk2 : k + 1 ≤ ⌈lastParameter p B⌉ := by
      have h1 : (k : ℝ) < ⌈lastParameter p B⌉ :=
        lt_of_lt_of_le (lt_trans hkb hb) (Int.le_ceil _)
      have := Int.cast_lt.mp h1
      omega
    have hv0 := h.vertex k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    have hv1 := h.vertex (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)
    have he : (⟨s(q.val.1 (k + κ), q.val.1 (k + κ + 1)), q.property.1 (k + κ)⟩ : Edge) =
        ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ := by
      apply Subtype.ext
      change s(_, _) = s(_, _)
      rw [hv0, show k + κ + 1 = (k + 1) + κ by omega, hv1]
    rw [he, h.weight k (Finset.mem_Ico.mpr ⟨hk1, by omega⟩)]
  · rw [occurrenceOverlap_eq_zero (not_lt.mp hkb), zero_mul, zero_mul]

theorem WindowAgree.forwardExcess_eq (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (n : ℕ+)
{a b : ℝ}
    (ha : cutParameter p A ≤ a) (hab : a ≤ b) (hb : b < lastParameter p B) :
    forwardExcess hh n ω' q (a + κ) (b + κ) = forwardExcess hh n ω p a b := by
  unfold forwardExcess
  rw [h.cost_eq ha hb, h.walkPoint_eq ha (lt_of_le_of_lt hab hb), h.walkPoint_eq (ha.trans hab) hb]


theorem cutParameter_lt_lastParameter_of_lt (p : ParametrizedWalk) {t B : ℝ} (h : t < B) :
    cutParameter p t < lastParameter p B :=
  lt_of_le_of_lt (cutParameter_le_lastParameter p le_rfl)
    ((lastParameter_lt_iff p t _).mpr (by rw [clock_lastParameter]; exact h))

theorem WindowAgree.forward_cuts (h : WindowAgree p q ω ω' (lo - 1) (hi + 1) κ) (hh : Plane →L[ℝ] ℝ)
    (n : ℕ+) {s t : ℝ} (hs : lo ≤ s) (hst : s ≤ t) (ht : t ≤ hi) :
    forwardExcess hh n ω' q (cutParameter q s) (cutParameter q t) =
      forwardExcess hh n ω p (cutParameter p s) (cutParameter p t) := by
  rw [h.cutParameter_eq ⟨by linarith, by linarith⟩, h.cutParameter_eq ⟨by linarith, by linarith⟩]
  exact h.forwardExcess_eq hh n (cutParameter_mono p (by linarith)) (cutParameter_mono p hst)
    (cutParameter_lt_lastParameter_of_lt p (by linarith))

/-- The triples of a walk at the occurrences whose nominal level lies in `[lo, hi]`: position, level
and the
excess from the first cut of the integer part of the level. -/
def triplesOf (hh : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (lo hi : ℝ) :
    Set (Plane × ℝ × ℝ) :=
  {z | ∃ u : ℝ, lo ≤ p.val.2 u ∧ p.val.2 u ≤ hi ∧
    z = (walkPoint p u, p.val.2 u, forwardExcess hh n ω p (cutParameter p ⌊p.val.2 u⌋) u)}

theorem WindowAgree.triples_subset (h : WindowAgree p q ω ω' (lo - 1) (hi + 1) κ) (hh : Plane →L[ℝ]
ℝ)
    (n : ℕ+) : triplesOf hh n ω p lo hi ⊆ triplesOf hh n ω' q lo hi := by
  rintro _ ⟨u, hlo, hhi, rfl⟩
  have hu1 : cutParameter p (lo - 1) ≤ u := (cutParameter_le_iff p _ _).mpr (by linarith)
  have hu2 : u < lastParameter p (hi + 1) := by
    by_contra hcon
    have := clock_monotone p (not_lt.mp hcon)
    rw [clock_lastParameter] at this
    linarith
  have hcl : q.val.2 (u + κ) = p.val.2 u := h.clock u ⟨hu1, hu2.le⟩
  refine ⟨u + κ, by rw [hcl]; exact hlo, by rw [hcl]; exact hhi, ?_⟩
  rw [hcl, h.walkPoint_eq hu1 hu2]
  have hfl1 : p.val.2 u - 1 < ⌊p.val.2 u⌋ := Int.sub_one_lt_floor _
  have hfl2 : (⌊p.val.2 u⌋ : ℝ) ≤ p.val.2 u := Int.floor_le _
  have hcut := h.cutParameter_eq (t := (⌊p.val.2 u⌋ : ℝ)) ⟨by linarith, by linarith⟩
  have hcu : cutParameter p ⌊p.val.2 u⌋ ≤ u := (cutParameter_le_iff p _ _).mpr hfl2
  rw [hcut, h.forwardExcess_eq hh n (cutParameter_mono p (by linarith)) hcu hu2]

theorem WindowAgree.triples_eq (h : WindowAgree p q ω ω' (lo - 1) (hi + 1) κ) (hh : Plane →L[ℝ] ℝ)
    (n : ℕ+) : triplesOf hh n ω' q lo hi = triplesOf hh n ω p lo hi :=
  Set.Subset.antisymm (h.symm.triples_subset hh n) (h.triples_subset hh n)


/-- Walks with equal records over the level window `[A, B]`, whose window edges carry equal weights,
are related by
a `WindowAgree`. -/
theorem windowAgree_of_record_eq {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} (hAB : A < B)
    (hrec : roadRecord p A B hAB.le = roadRecord q A B hAB.le)
    (hw : ∀ j ∈ Finset.Ico ⌊cutParameter p A⌋ ⌈lastParameter p B⌉,
      ω' ⟨s(p.val.1 j, p.val.1 (j + 1)), p.property.1 j⟩ = ω ⟨s(p.val.1 j, p.val.1 (j + 1)),
          p.property.1 j⟩) :
    ∃ κ : ℤ, WindowAgree p q ω ω' A B κ := by
  rw [roadRecord_eq_occurrenceRecord, roadRecord_eq_occurrenceRecord] at hrec
  obtain ⟨κ, h1, h2, h3, h4⟩ := occurrence_reindex (cut_lt_last hAB) (cut_lt_last hAB) hrec
  exact ⟨κ, ⟨h1, h2, h3, h4, hw⟩⟩

end AhlbergHoffman.Strict.Improvement.CopyWindowLocal
