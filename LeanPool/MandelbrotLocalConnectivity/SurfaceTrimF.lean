/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimE

/-! ## 15. Existence of the walk -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

lemma enum (s : Finset ℝ) :
    ∃ c : ℕ → ℝ,
      (∀ i < s.card, c i ∈ s) ∧
        (∀ i j, i < j → j < s.card → c i < c j) ∧ ∀ x ∈ s, ∃ i < s.card, c i = x :=
  by
  refine
    ⟨fun i => if h : i < s.card then s.orderEmbOfFin rfl ⟨i, h⟩ else 0, fun i hi => ?_,
      fun i j hij hj => ?_, fun x hx => ?_⟩
  · simp only [hi, dite_true]; exact s.orderEmbOfFin_mem rfl _
  · simp only [hij.trans hj, hj, dite_true]; exact (s.orderEmbOfFin rfl).strictMono hij
  · have : x ∈ Set.range (s.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, i.isLt, by simp⟩

open scoped Classical in
/-- the disk at the height `y` -/
def dk (R : Frame F x₀ K n) (P : ZMod p → ℂ → ℂ) (t : ℝ) (γ : ℝ → ℂ) (y : ℝ) : Option R.Disk :=
  if h : ∃ Y, InDisk R P t Y (γ y) then some h.choose else none

omit [NeZero p] in
lemma dk_eq {t : ℝ} {γ : ℝ → ℂ} {y : ℝ} {Y : R.Disk} (h : InDisk R P t Y (γ y)) :
    dk R P t γ y = some Y :=
  by
  classical
  have h1 : ∃ Y, InDisk R P t Y (γ y) := ⟨Y, h⟩
  rw [dk, dite_eq_left h1]; exact congrArg some (disk_unique h1.choose_spec.1 h.1)

omit [NeZero p] in
lemma dk_some {t : ℝ} {γ : ℝ → ℂ} {y : ℝ} {Y : R.Disk} (h : dk R P t γ y = some Y) :
    InDisk R P t Y (γ y) :=
  by
  classical
  by_cases h1 : ∃ Y, InDisk R P t Y (γ y)
  · obtain ⟨Y', h2⟩ := h1
    rw [dk_eq h2] at h; exact Option.some.inj h ▸ h2
  · rw [dk, dite_eq_right h1] at h; exact absurd h (by simp)

omit [NeZero p] in
lemma dk_none {t : ℝ} {γ : ℝ → ℂ} {y : ℝ} (h : dk R P t γ y = none) :
    ∀ Y, ¬InDisk R P t Y (γ y) := fun Y hY => by
  rw [dk_eq hY] at h
  exact absurd h (by simp)

section WalkProof
variable (T : Strips R U h P) {hn : (n : ZMod p) = 0} {t₀ η t : ℝ}
  (H : Fine R hn U h P t₀ η t) (C : Covers R h P t₀)
include T H

omit [NeZero p] in
/-- A gap with trivial lift returns to the same disk. -/
lemma triv_same {γ : ℝ → ℂ} {c d : ℝ} (hcd : c < d) (hγ : ContinuousAt γ d)
    (hfree : ∀ y ∈ Ioo c d, ∀ Y, ¬InDisk R P t Y (γ y)) {Y Y' : R.Disk}
    (hY' : InDisk R P t Y' (γ d)) {ψ : ℝ → ℂ} (hψ : LiftOn h C.Q Y γ (Icc c d) ψ)
    (hd : (ψ d).im = t) : Y' = Y :=
  by
  have hdI : d ∈ Icc c d := ⟨hcd.le, le_rfl⟩
  rcases
    gap_end T H C hγ hY' (l := 𝓝[<] d) nhdsWithin_le_nhds
      ((show ∀ᶠ y in 𝓝[<] d, y ∈ Ioo c d from Ioo_mem_nhdsLT hcd).mono hfree) (hψ.mem d hdI)
      (hψ.eq d hdI) with
    h1 | h1
  · exact h1.1
  · linarith [H.le_η, H.η_le, H.pos, H.thin.lt Y.val.1]

/-- Between two passages without a non-trivial gap the disk does not change. -/
lemma dk_const {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo 0 1)) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hu : ∃ Y, InDisk R P t Y (γ u)) (hv : ∃ Y, InDisk R P t Y (γ v))
    (hno : ∀ c d, u ≤ c → c < v → ¬NT R h P C t γ b c d) : dk R P t γ u = dk R P t γ v :=
  by
  classical
  have ht := H.pos
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hμ : ContinuousOn (fun y => F^[n] (γ y)) (Icc a b) :=
    (R.dbl.cont.iterate n).comp_continuousOn (hγ.mono hsub)
  have hVc : IsClosed (⋃ j, Vc K P t j) :=
    isClosed_iUnion_of_finite fun j =>
      (T.compact_Vc H.thin ht (by linarith [H.le_η, H.η_le]) j).isClosed
  have hE : IsCompact (Icc a b ∩ (fun y => F^[n] (γ y)) ⁻¹' ⋃ j, Vc K P t j) :=
    isCompact_Icc.of_isClosed_subset (hμ.preimage_isClosed_of_isClosed isClosed_Icc hVc)
      inter_subset_left
  refine
    const_of_gaps hE (fun y hy => ?_) ⟨⟨hau, huv.trans hvb⟩, (inDisk_iff H).1 hu⟩
      ⟨⟨hau.trans huv, hvb⟩, (inDisk_iff H).1 hv⟩ huv fun c d huc hdv hG => ?_
  · obtain ⟨Y, hY⟩ := (inDisk_iff H).2 hy.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        (near_disk (hγ.continuousAt (isOpen_Ioo.mem_nhds (hsub hy.1))) hY),
      self_mem_nhdsWithin] with z hz hz'
    obtain ⟨Y', hY'⟩ := (inDisk_iff H).2 hz'.2
    rw [dk_eq hY, dk_eq hY', hz Y' hY']
  · obtain ⟨hc, hd, hcd, hfr⟩ := hG
    have hfree : ∀ y ∈ Ioo c d, ∀ Y, ¬InDisk R P t Y (γ y) := fun y hy Y hY =>
      hfr y hy ⟨⟨hc.1.1.trans hy.1.le, hy.2.le.trans hd.1.2⟩, (inDisk_iff H).1 ⟨Y, hY⟩⟩
    obtain ⟨Y, hY⟩ := (inDisk_iff H).2 hc.2
    obtain ⟨Y', hY'⟩ := (inDisk_iff H).2 hd.2
    have h1 := hno c d huc (hcd.trans_le hdv)
    have h2 : ∃ ψ, LiftOn h C.Q Y γ (Icc c d) ψ ∧ (ψ c).im = t ∧ (ψ d).im = t := by
      by_contra h3; exact h1 ⟨hcd, hd.1.2, hfree, Y, hY, .inr ⟨⟨Y', hY'⟩, h3⟩⟩
    obtain ⟨ψ, h3, -, h4⟩ := h2
    rw [dk_eq hY, dk_eq hY',
      triv_same T H C hcd (hγ.continuousAt (isOpen_Ioo.mem_nhds (hsub hd.1))) hfree hY' h3
        h4]

variable (E : D.Quads h P) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {a b : ℝ}
  (Z : Trim R hn E t₀ η t ℓ a b)
include hℓ Z

/-- The first gap of a trimmed lift is not trivial. -/
lemma first_NT : ∃ d, NT R h P C t (fun y => lp D.qh (ℓ, y)) b a d :=
  by
  classical
  have ht := H.pos
  set γ : ℝ → ℂ := fun y => lp D.qh (ℓ, y)
  have hab := Z.lt
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨Z.a_pos, hab.trans Z.b_lt⟩
  have hγ : ContinuousOn γ (Ioo 0 1) := fun y hy =>
    (leaf_diff hℓ hy).continuousAt.continuousWithinAt
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1, haI.1], by linarith [hy.2, Z.b_lt]⟩
  have hYa : InDisk R P t (R.prim hn (D.hs ℓ.1)) (γ a) := Z.start
  obtain ⟨ε, hε, h1⟩ :=
    Metric.eventually_nhds_iff.1
      (near_disk (hγ.continuousAt (isOpen_Ioo.mem_nhds haI)) hYa)
  have h2 : ∀ y, a < y → y < b → y < a + ε → ∀ Y, ¬InDisk R P t Y (γ y) :=
    fun y hy hyb hyε Y hY =>
    by
    have h3 := h1 (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith) Y hY
    subst h3;
    exact
      Z.avoid y ⟨hy, hyb⟩ _ hY.1
        hY.2
          -- the end of the first gap
  have hex :
    ∃ d,
      a < d ∧
        d ≤ b ∧
          (∀ y ∈ Ioo a d, ∀ Y, ¬InDisk R P t Y (γ y)) ∧
            ((∀ Y', ¬InDisk R P t Y' (γ d)) → d = b) :=
    by
    have hμ : ContinuousOn (fun y => F^[n] (γ y)) (Icc a b) :=
      (R.dbl.cont.iterate n).comp_continuousOn (hγ.mono hsub)
    have hVc : IsClosed (⋃ j, Vc K P t j) :=
      isClosed_iUnion_of_finite fun j =>
        (T.compact_Vc H.thin ht (by linarith [H.le_η, H.η_le]) j).isClosed
    have hE : IsCompact (Icc a b ∩ (fun y => F^[n] (γ y)) ⁻¹' ⋃ j, Vc K P t j) :=
      isCompact_Icc.of_isClosed_subset (hμ.preimage_isClosed_of_isClosed isClosed_Icc hVc)
        inter_subset_left
    have hE' := hE.inter_right (isClosed_Ici (a := min b (a + ε)))
    have hmb : a < min b (a + ε) := lt_min hab (by linarith)
    have h3 : ∀ y, a < y → y ≤ b → (∃ Y, InDisk R P t Y (γ y)) → min b (a + ε) ≤ y :=
      fun y hy hyb ⟨Y, hY⟩ => by
      by_contra h4
      push Not at h4
      rw [lt_min_iff] at h4
      exact h2 y hy h4.1 h4.2 Y hY
    by_cases hne :
      (Icc a b ∩ (fun y => F^[n] (γ y)) ⁻¹' (⋃ j, Vc K P t j) ∩
          Ici (min b (a + ε))).Nonempty
    · obtain ⟨d, hd, hmin⟩ := hE'.exists_isLeast hne
      refine ⟨d, hmb.trans_le hd.2, hd.1.1.2, fun y hy Y hY => ?_, fun h4 => ?_⟩
      · have hyb := hy.2.le.trans hd.1.1.2
        exact
          absurd (hmin ⟨⟨⟨hy.1.le, hyb⟩, (inDisk_iff H).1 ⟨Y, hY⟩⟩, h3 y hy.1 hyb ⟨Y, hY⟩⟩)
            (not_le.2 hy.2)
      · obtain ⟨Y, hY⟩ := (inDisk_iff H).2 hd.1.2; exact absurd hY (h4 Y)
    · exact
        ⟨b, hab, le_rfl, fun y hy Y hY =>
          hne
            ⟨y, ⟨⟨hy.1.le, hy.2.le⟩, (inDisk_iff H).1 ⟨Y, hY⟩⟩, h3 y hy.1 hy.2.le ⟨Y, hY⟩⟩,
          fun _ => rfl⟩
  obtain ⟨d, had, hdb, hfree, hd⟩ := hex
  refine ⟨d, had, hdb, hfree, _, hYa, ?_⟩
  by_cases h3 : ∃ Y', InDisk R P t Y' (γ d)
  swap
  · push Not at h3; exact .inl ⟨h3, hd h3⟩
  refine .inr ⟨h3, ?_⟩
  rintro ⟨ψ, hψ, h4, h5⟩
  obtain ⟨Y', hY'⟩ := h3
  have hd1 : d < 1 := hdb.trans_lt Z.b_lt
  have h6 :=
    triv_same T H C had (hγ.continuousAt (isOpen_Ioo.mem_nhds ⟨haI.1.trans had, hd1⟩)) hfree
      hY' hψ h5
  subst h6
  have hdb' : d = b := by
    rcases hdb.lt_or_eq with h7 | h7
    · exact absurd hY'.2 (Z.avoid d ⟨had, h7⟩ _ hY'.1)
    · exact h7
  subst hdb'
  have h8 := triv_low T H E C hℓ Z.a_pos had hd1 Z.start_low hψ h4 h5
  rcases Z.stop with h9 | ⟨j, h9, -, h10⟩
  · exact h9 (H.Vc_sub _ hY'.2).2
  · have h11 : R.prim hn (D.hs ℓ.1) = R.prim hn j := disk_unique hY'.1 h9
    have h12 : D.hs ℓ.1 = j := congrArg (fun Y : R.Disk => Y.val.1) h11
    linarith [h10 h12.symm, H.η_le, H.pos, H.le_η]

theorem exists_walk : Nonempty (Walk R h P U C η t (fun y => lp D.qh (ℓ, y)) a b) := by
  classical
  have ht := H.pos
  set γ : ℝ → ℂ := fun y => lp D.qh (ℓ, y) with hγd
  have hγ : ContinuousOn γ (Ioo 0 1) := fun y hy => (leaf_diff hℓ
      hy).continuousAt.continuousWithinAt
  have hU : ∀ y ∈ Ico a b, F^[n] (γ y) ∈ U := fun y hy => Z.dom y ⟨Z.a_pos.trans_le hy.1, hy.2⟩
  have hbU : (∀ Y, ¬ InDisk R P t Y (γ b)) → F^[n] (γ b) ∉ U := fun h1 => Z.stop.resolve_right fun
      ⟨j, h2, h3, _⟩ => h1 _ ⟨h2, h3⟩
  have hfin := finite_NT T H C hγ Z.a_pos Z.b_lt hU hbU
  obtain ⟨c, hc1, hc2, hc3⟩ := enum hfin.toFinset
  set N := hfin.toFinset.card
  have hc4 : ∀ i, ∃ d, i < N → NT R h P C t γ b (c i) d := fun i => by
    by_cases hi : i < N
    · obtain ⟨-, d, hd⟩ := hfin.mem_toFinset.1 (hc1 i hi); exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose d hd using hc4
  have hac : ∀ i < N, a ≤ c i := fun i hi => (hfin.mem_toFinset.1 (hc1 i hi)).1
  obtain ⟨d₀, hd₀⟩ := first_NT T H C E hℓ Z
  obtain ⟨i₀, hi₀, hi₀'⟩ := hc3 a (hfin.mem_toFinset.2 ⟨le_rfl, d₀, hd₀⟩)
  have hN : 0 < N := by omega
  have hc0 : c 0 = a := by
    rcases Nat.eq_zero_or_pos i₀ with h1 | h1
    · rw [← h1, hi₀']
    · linarith [hc2 0 i₀ h1 hi₀, hac 0 hN]
  have hinE : ∀ i < N, ∃ Y, InDisk R P t Y (γ (c i)) :=
    fun i hi => by obtain ⟨-, -, -, Y, hY, -⟩ := hd i hi; exact ⟨Y, hY⟩
  have hdc : ∀ i j, i < j → j < N → d i ≤ c j := fun i j hij hj => le_of_not_gt fun h1 => by
    obtain ⟨Y, hY⟩ := hinE j hj
    exact (hd i (hij.trans hj)).2.2.1 (c j) ⟨hc2 i j hij hj, h1⟩ Y hY
  -- no non-trivial gap starts between two consecutive ones
  have hno : ∀ i, i + 1 < N → ∀ c' d', d i ≤ c' → c' < c (i + 1) → ¬ NT R h P C t γ b c' d' :=
      fun i hi c' d' h1 h2 h3 => by
    have h4 := (hd i (by omega)).1
    obtain ⟨j, hj, rfl⟩ := hc3 c' (hfin.mem_toFinset.2 ⟨by linarith [hac i (by omega)], d', h3⟩)
    have h5 : i < j := by
      by_contra h6
      rcases (not_lt.1 h6).lt_or_eq with h7 | h7
      · linarith [hc2 j i h7 (by omega)]
      · subst h7; linarith
    rcases (show i + 1 ≤ j from h5).lt_or_eq with h7 | h7
    · linarith [hc2 _ _ h7 hj]
    · subst h7; linarith
  have hno' : ∀ i, i + 1 = N → ∀ c' d', d i ≤ c' → ¬ NT R h P C t γ b c' d' := fun i hi c' d' h1
      h3 => by
    have h4 := (hd i (by omega)).1
    obtain ⟨j, hj, rfl⟩ := hc3 c' (hfin.mem_toFinset.2 ⟨by linarith [hac i (by omega)], d', h3⟩)
    rcases (show j ≤ i by omega).lt_or_eq with h7 | h7
    · linarith [hc2 j i h7 (by omega)]
    · subst h7; linarith
  have hend : ∀ i < N, dk R P t γ (d i) = none → i + 1 = N ∧ d i = b ∧ F^[n] (γ b) ∉ U :=
      fun i hi h1 => by
    have h2 := dk_none h1
    obtain ⟨-, -, -, Y, -, h3⟩ := hd i hi
    have h4 : d i = b := by
      rcases h3 with h3 | h3
      · exact h3.2
      · obtain ⟨Y', hY'⟩ := h3.1; exact absurd hY' (h2 Y')
    refine ⟨?_, h4, hbU (h4 ▸ h2)⟩
    by_contra h5
    have h6 : i + 1 < N := by omega
    have h7 := hd (i + 1) h6
    linarith [hdc i (i + 1) (by omega) h6, h7.1, h7.2.1]
  have hesc : ∀ i, i + 1 = N → F^[n] (γ b) ∉ U → dk R P t γ (d i) = none := fun i hi hbn => by
    by_contra h1
    obtain ⟨Y, h1⟩ := Option.ne_none_iff_exists'.1 h1
    have h2 := dk_some h1
    have hi' : i < N := by omega
    have hda : a < d i := (hac i hi').trans_lt (hd i hi').1
    have hdb := (hd i hi').2.1
    -- the last passage before `b`
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1, Z.a_pos],
        by linarith [hy.2, Z.b_lt]⟩
    have hμ : ContinuousOn (fun y => F^[n] (γ y)) (Icc a b) := (R.dbl.cont.iterate
        n).comp_continuousOn (hγ.mono hsub)
    have hVc : IsClosed (⋃ j, Vc K P t j) := isClosed_iUnion_of_finite fun j => (T.compact_Vc
        H.thin ht (by linarith [H.le_η, H.η_le]) j).isClosed
    have hE : IsCompact (Icc a b ∩ (fun y => F^[n] (γ y)) ⁻¹' ⋃ j, Vc K P t j) :=
        isCompact_Icc.of_isClosed_subset (hμ.preimage_isClosed_of_isClosed isClosed_Icc hVc)
        inter_subset_left
    obtain ⟨u, hu, hmax⟩ := hE.exists_isGreatest ⟨d i, ⟨hda.le, hdb⟩, (inDisk_iff H).1 ⟨Y, h2⟩⟩
    have hbE : ∀ Y', ¬ InDisk R P t Y' (γ b) := fun Y' hY' => hbn (H.Vc_sub _ hY'.2).2
    obtain ⟨Y', hY'⟩ := (inDisk_iff H).2 hu.2
    have hub : u < b := lt_of_le_of_ne hu.1.2 fun h3 => hbE Y' (h3 ▸ hY')
    refine hno' i hi u b (hmax ⟨⟨hda.le, hdb⟩, (inDisk_iff H).1 ⟨Y, h2⟩⟩) ⟨hub, le_rfl,
        fun y hy Y'' hY'' => ?_, Y', hY', .inl ⟨hbE, rfl⟩⟩
    linarith [hmax ⟨⟨hu.1.1.trans hy.1.le, hy.2.le⟩, (inDisk_iff H).1 ⟨Y'', hY''⟩⟩, hy.1]
  have hlift : ∀ i, ∃ (Y : R.Disk) (J : Set ℝ) (φ : ℝ → ℂ), IsOpen J ∧ (i < N → InDisk R P t Y (γ
      (c i)) ∧ (Ico (c i) (d i) ⊆ J ∧ J ⊆ Ioo 0 1) ∧ ((∃ Y', InDisk R P t Y' (γ (d i))) → d i ∈ J) ∧
      LiftOn h C.Q Y γ J φ ∧ (φ (c i)).im = t ∧ ((∃ Y', InDisk R P t Y' (γ (d i)))
          → h Y.val.1 - η < (φ (d i)).im)) := fun i => by
    by_cases hi : i < N
    swap
    · exact ⟨R.prim hn 0, ∅, fun _ => 0, isOpen_empty, fun h => absurd h hi⟩
    obtain ⟨h1, h2, h3, Y, hY, h4⟩ := hd i hi
    have hci : 0 < c i := Z.a_pos.trans_le (hac i hi)
    obtain ⟨J, φ, k1, k2, k3, k4, k5, k6⟩ := gap_lift T H C hγ hci h1 (h2.trans_lt Z.b_lt)
        (fun y hy => hU y ⟨(hac i hi).trans hy.1, hy.2.trans_le h2⟩) h3 hY
    refine ⟨Y, J, φ, k1, fun _ => ⟨hY, ⟨k2, k3⟩, k4, k5, k6, fun h5 => ?_⟩⟩
    have hdJ := k4 h5
    obtain ⟨Y', hY'⟩ := h5
    have hIJ : Icc (c i) (d i) ⊆ J := fun y hy => by
      rcases hy.2.lt_or_eq with h | rfl
      · exact k2 ⟨hy.1, h⟩
      · exact hdJ
    rcases gap_end T H C (hγ.continuousAt (isOpen_Ioo.mem_nhds (k3 hdJ))) hY' (l := 𝓝[<] (d i))
        nhdsWithin_le_nhds
        ((show ∀ᶠ y in 𝓝[<] (d i), y ∈ Ioo (c i) (d i) from Ioo_mem_nhdsLT h1).mono h3)
            (k5.mem _ hdJ) (k5.eq _ hdJ) with ⟨-, h6⟩ | h6
    · rcases h4 with h4 | h4
      · exact absurd hY' (h4.1 Y')
      · exact absurd ⟨φ, ⟨k5.cont.mono hIJ, fun y hy => k5.mem y (hIJ hy), fun y hy => k5.eq y
          (hIJ hy)⟩, k6, h6⟩ h4.2
    · exact h6
  choose src J φ hJo hW using hlift
  have hsome : ∀ i, (dk R P t γ (d i)).isSome → ∃ Y', InDisk R P t Y' (γ (d i)) := fun i h1 => by
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 h1; exact ⟨Y, dk_some hY⟩
  have hdE : ∀ i, i + 1 < N → ∃ Y', InDisk R P t Y' (γ (d i)) := fun i hi => hsome i (by
    by_contra h1
    have := (hend i (by omega) (by simpa using h1)).1; omega)
  refine ⟨⟨N, hN, c, d, hc0, hac, fun i hi => (hd i hi).1, fun i hi => (hd i hi).2.1,
      fun i hi => hdc i _ (by omega) hi, src, fun i => dk R P t γ (d i), fun i hi => (hW i hi).1,
    fun i hi Y hY => dk_some hY, hend, hesc, fun i hi => ?_, fun i hi => (hd i hi).2.2.1,
        fun i hi y hy Y hY => ?_, fun i hi y hy Y hY => ?_, ?_, J, hJo, fun i hi => (hW i hi).2.1,
    fun i hi h1 => (hW i hi).2.2.1 (hsome i h1), φ, fun i hi => (hW i hi).2.2.2.1,
        fun i hi => (hW i hi).2.2.2.2.1, fun i hi h1 => (hW i hi).2.2.2.2.2 (hsome i h1)⟩⟩
  · have h1 := (hd i (by omega)).1
    have h2 := hd (i + 1) hi
    rw [← dk_eq (hW (i + 1) hi).1]
    exact dk_const T H C hγ Z.a_pos Z.b_lt (by linarith [hac i (by omega)]) (hdc i _ (by omega)
        hi) (h2.1.le.trans h2.2.1) (hdE i hi) (hinE _ hi) (hno i hi)
  · have h1 := (hd i (by omega)).1
    have h2 := hd (i + 1) hi
    have h3 := dk_const T H C hγ Z.a_pos Z.b_lt (by linarith [hac i (by omega), hy.1])
        hy.2 (h2.1.le.trans h2.2.1) ⟨Y, hY⟩ (hinE _ hi) (fun c' d' h4 h5 => hno i hi c' d'
        (hy.1.trans h4) h5)
    rw [dk_eq hY, dk_eq (hW (i + 1) hi).1] at h3
    exact Option.some.inj h3
  · have h1 := hd i (by omega)
    change dk R P t γ (d i) = some Y
    rw [← dk_eq hY]
    by_cases h2 : ∃ Y', InDisk R P t Y' (γ (d i))
    · exact dk_const T H C hγ Z.a_pos Z.b_lt (by linarith [hac i (by omega), h1.1])
        hy.1 hy.2 h2 ⟨Y, hY⟩ (fun c' d' h4 _ => hno' i hi c' d' h4)
    · have h3 := (hend i (by omega) (by rw [dk, dite_eq_right h2])).2.1
      rw [le_antisymm (h3 ▸ hy.2) hy.1]
  · intro i hi u v Y h1 huv hv hu hv' hfree
    have h2 := hd i hi
    have h3 : v ≤ b ∧ ¬ NT R h P C t γ b u v := by
      by_cases h4 : i + 1 < N
      · rw [ite_eq_left h4] at hv
        have h5 := hd _ h4
        exact ⟨hv.trans (h5.1.le.trans h5.2.1), hno i h4 u v h1 (huv.trans_le hv)⟩
      · rw [ite_eq_right h4] at hv
        exact ⟨hv, hno' i (by omega) u v h1⟩
    by_contra h4
    exact h3.2 ⟨huv, h3.1, hfree, Y, hu, .inr ⟨⟨Y, hv'⟩, h4⟩⟩

end WalkProof

/--
**The segments of the trimmed lifts exist for actual maps.** No hypothesis on the leaves:
transversality is not needed.
-/
theorem exists_segData (hDC : Pseudo.DiskChart) (T : Strips R U h P) (hn : (n : ZMod p) = 0)
    (E : D.Quads h P) {t₀ η₀ : ℝ} (H : ThinAt R U h P t₀) (hη₀ : 0 < η₀)
    (hη₀' : 4 * η₀ ≤ t₀) :
    ∃ η t, η ≤ η₀ ∧ Fine R hn U h P t₀ η t ∧ Nonempty (SegData R hn E t₀ η t) :=
  by
  classical
  obtain ⟨η, hη, hηη, L, hLm, hL, hmass, hmid⟩ := exists_kept E T H hη₀ (by linarith)
  obtain ⟨t, hf⟩ := T.exists_fine hn H hη (by linarith)
  obtain ⟨C⟩ := T.exists_covers hDC H
  refine
    ⟨η, t, hηη, hf, ?_⟩
      -- discard the finitely many leaves through critical fibres
  let bad : Set (Fin D.m × ℝ) :=
    {ℓ | ℓ ∈ Lv D.XH ∧ ∃ y ∈ Ioo (0 : ℝ) 1, lp D.qh (ℓ, y) ∈ F^[n] ⁻¹' CV F x₀ n}
  have hbad : bad.Finite := finite_leaves (R.dbl.finite_pre (finite_CV F x₀ n) n)
  obtain ⟨L', hL'⟩ : ∃ L', L' = L \ bad := ⟨_, rfl⟩
  have hLm' : MeasurableSet L' := hL' ▸ hLm.diff hbad.measurableSet
  have hsub : L' ⊆ L := hL' ▸ sdiff_subset
  have hmass' : (lm D.XH).real L'ᶜ ≤ 1 :=
    by
    refine le_trans ?_ hmass
    have h1 : lm D.XH L'ᶜ ≤ lm D.XH Lᶜ :=
      by
      refine
        (measure_mono (t := Lᶜ ∪ bad) fun ℓ hℓ => ?_).trans
          ((measure_union_le _ _).trans (by rw [lm_finite hbad, add_zero]))
      by_contra h2; rw [mem_union, not_or, mem_compl_iff, not_not] at h2
      exact hℓ (hL' ▸ h2)
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  replace hmid := fun ℓ hℓ => hmid ℓ (hsub hℓ)
  have hoff : ∀ ℓ ∈ L', ∀ y ∈ Ioo (0 : ℝ) 1, F^[n] (lp D.qh (ℓ, y)) ∉ CV F x₀ n :=
    fun ℓ hℓ y hy h1 => by rw [hL'] at hℓ; exact hℓ.2 ⟨hL hℓ.1, y, hy, h1⟩
  replace hL := hsub.trans hL
  clear hsub hL' hmass hLm
  clear_value bad
  obtain ⟨a, ha⟩ : ∃ a : Fin D.m × ℝ → ℝ, a = L'.indicator (aT R hn E t₀ t) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin D.m × ℝ → ℝ, b = L'.indicator (bT R hn E t₀ t) := ⟨_, rfl⟩
  have hind :
    ∀ f : Fin D.m × ℝ → ℝ,
      (∀ r, MeasurableSet (L' ∩ {ℓ | r < f ℓ})) → Measurable (L'.indicator f) :=
    fun f hf => by
    refine measurable_of_Ioi fun r => ?_
    have h1 : L'.indicator f ⁻¹' Ioi r = (L' ∩ {ℓ | r < f ℓ}) ∪ (L'ᶜ ∩ {_ℓ | r < 0}) := by
      ext ℓ; by_cases hℓ : ℓ ∈ L' <;> simp [hℓ]
    rw [h1]; exact (hf r).union (hLm'.compl.inter (.const _))
  have hma : Measurable a :=
    ha ▸
      hind _ fun r => by
        convert hLm'.inter (meas_aT E T hn hf r) using 1
        ext ℓ; constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, hL h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2.2⟩
  have hmb : Measurable b :=
    hb ▸
      hind _ fun r =>
        by
        convert
          hLm'.diff
            (MeasurableSet.iInter fun m : ℕ =>
              meas_bT E T hn hf (r + 1 / ((m : ℝ) + 1))) using
          1
        ext ℓ; constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun h3 => ?_⟩
          obtain ⟨m, hm⟩ :=
            exists_nat_one_div_lt (sub_pos.2 (show r < bT R hn E t₀ t ℓ from h2))
          linarith [(mem_iInter.1 h3 m).2]
        · rintro ⟨h1, h2⟩
          refine
            ⟨h1,
              show r < bT R hn E t₀ t ℓ from
                lt_of_not_ge fun h3 => h2 (mem_iInter.2 fun m => ⟨hL h1, ?_⟩)⟩
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
  have hab : ∀ ℓ, ℓ ∈ L' → Trim R hn E t₀ η t ℓ (a ℓ) (b ℓ) := fun ℓ hℓ => by
    rw [ha, hb, indicator_of_mem hℓ, indicator_of_mem hℓ];
    exact (exists_trim E (hL hℓ) T hn hf).2.2.2.2
  clear hind
  clear ha hb
  have w : ∀ ℓ, ℓ ∈ L' → Walk R h P U C η t (fun y => lp D.qh (ℓ, y)) (a ℓ) (b ℓ) :=
    fun ℓ hℓ => (exists_walk T hf C E (hL hℓ) (hab ℓ hℓ)).some
  exact
    ⟨{  toCovers := C
        L := L'
        meas_L := hLm'
        L_sub := hL
        mass := hmass'
        a := a
        b := b
        meas_a := hma
        meas_b := hmb
        trim := hab
        off := fun ℓ hℓ y hy =>
          hoff ℓ hℓ y ⟨(hab ℓ hℓ).a_pos.trans_le hy.1, hy.2.trans_lt (hab ℓ hℓ).b_lt⟩
        true_end := fun ℓ hℓ hb =>
          by
          obtain ⟨y₁, y₂, -, -, -, h2⟩ := hmid ℓ hℓ
          exact true_end E T hn hf h2 (hab ℓ hℓ) hb
        N := fun ℓ => if hℓ : ℓ ∈ L' then (w ℓ hℓ).N else 0
        N_pos := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).N_pos
        c := fun ℓ => if hℓ : ℓ ∈ L' then (w ℓ hℓ).c else 0
        d := fun ℓ => if hℓ : ℓ ∈ L' then (w ℓ hℓ).d else 0
        c_zero := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).c_zero
        le_c := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).le_c
        c_lt_d := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).c_lt_d
        d_le := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).d_le
        d_le_c := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).d_le_c
        src := fun ℓ => if hℓ : ℓ ∈ L' then (w ℓ hℓ).src else fun _ => R.prim hn 0
        tgt := fun ℓ => if hℓ : ℓ ∈ L' then (w ℓ hℓ).tgt else fun _ => none
        src_mem := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).src_mem
        tgt_mem := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).tgt_mem
        tgt_none := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).tgt_none
        tgt_esc := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).tgt_esc
        tgt_src := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).tgt_src
        free := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).free
        pass := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).pass
        pass_last := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).pass_last
        triv := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).triv
        J := fun ℓ => if hℓ : ℓ ∈ L' then (w ℓ hℓ).J else fun _ => ∅
        J_open := fun ℓ i => by
          by_cases hℓ : ℓ ∈ L'
          · simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).J_open i
          · simp only [dite_eq_right hℓ]; exact isOpen_empty
        J_sub := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).J_sub
        J_end := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).J_end
        lift := fun ℓ => if hℓ : ℓ ∈ L' then (w ℓ hℓ).lift else fun _ _ => 0
        lift_on := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).lift_on
        lift_start := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).lift_start
        lift_end := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).lift_end }⟩

end MLC.Surf
