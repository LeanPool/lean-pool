/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsG
public import LeanPool.MandelbrotLocalConnectivity.CtM
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimF
public import LeanPool.MandelbrotLocalConnectivity.PnA

/-!
# The segments of one escaping lift

`EPath R hn U P t γ i₀ a s`: a curve `γ` over `(0, s)` that lies over `U`, leaves every compact
subset of `U` at `s`, and is in no primary disk after the height `a`, where it is in the primary
disk `i₀`.
**`exists_walkS`**: such a curve has a finite list of non-trivial segments over `[a, s)`, the last
of which escapes (`WalkS`; these are the fields of `EscData` for one leaf).

`m` is the last height at which the curve is in a closed thin disk, `VisS` the compact set of
these heights in `[a, m]`. A gap of `VisS` is bad (`BadS`) if it has no trivial lift. There are
finitely many bad gaps, since
each contains a point far from the disks (`far_pt`, `Pn.gaps_finite`). The segments are the bad
gaps and `(m, s)`. The first one starts at `a`: a trivial gap would return to the primary disk.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

/-! ## 1. The disk at a height -/

open scoped Classical in
/-- the disk at the height `y` -/
def dkS (R : FrameS F x₀ K n) (P : ZMod p → ℂ → ℂ) (t : ℝ) (γ : ℝ → ℂ) (y : ℝ) : Option R.Disk :=
  if h : ∃ Y, InDiskS R P t Y (γ y) then some h.choose else none

omit [NeZero p] in
lemma dkS_eq {t : ℝ} {γ : ℝ → ℂ} {y : ℝ} {Y : R.Disk} (h : InDiskS R P t Y (γ y)) :
    dkS R P t γ y = some Y :=
  by
  classical
  have h1 : ∃ Y, InDiskS R P t Y (γ y) := ⟨Y, h⟩
  rw [dkS, dite_eq_left h1]; exact congrArg some (disk_unique h1.choose_spec.1 h.1)

/-- the heights in `[a, m]` at which the curve is in a closed thin disk -/
def VisS (F : ℕ → ℂ → ℂ) (K : ℕ → ZMod p → Set ℂ) (n : ℕ) (P : ZMod p → ℂ → ℂ) (t : ℝ)
    (γ : ℝ → ℂ) (a m : ℝ) : Set ℝ :=
  Icc a m ∩ (fun y => ft F 0 n (γ y)) ⁻¹' ⋃ j, Vc (K 0) P t j

/-- the gap `(c, d)` has no trivial lift -/
def BadS (R : FrameS F x₀ K n) {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t₀ : ℝ}
    (C : CoversS R h P t₀) (t : ℝ) (γ : ℝ → ℂ) (c d : ℝ) : Prop :=
  ∃ Y,
    InDiskS R P t Y (γ c) ∧
      ¬∃ ψ, LiftOnS h C.Q Y γ (Icc c d) ψ ∧ (ψ c).im = t ∧ (ψ d).im = t

/-! ## 2. Lifts of the segments -/

/-- the heights at which the curve is over `U`, outside the islands -/
def BaseS (F : ℕ → ℂ → ℂ) (K : ℕ → ZMod p → Set ℂ) (n : ℕ) (U : Set ℂ) (γ : ℝ → ℂ) (s : ℝ) :
    Set ℝ :=
  Ioo 0 s ∩ (fun y => ft F 0 n (γ y)) ⁻¹' (U \ ⋃ j, K 0 j)

section Lift
variable (T : StripsS R U h P) {t₀ η t : ℝ} (H : FineS R U h P t₀ η t)
  (C : CoversS R h P t₀) {γ : ℝ → ℂ} {s : ℝ} (hγ : ContinuousOn γ (Ioo 0 s))
include T hγ

omit h [NeZero p] T in
lemma contAt {y : ℝ} (hy : y ∈ Ioo 0 s) : ContinuousAt γ y :=
  hγ.continuousAt (isOpen_Ioo.mem_nhds hy)

lemma open_base : IsOpen (BaseS F K n U γ s) :=
  ((ft_cont' R.dbl 0 n).comp_continuousOn hγ).isOpen_inter_preimage isOpen_Ioo T.isOpen_base

include H C in
omit [NeZero p] in
/-- an end of a segment is over `U`, outside the islands -/
lemma end_base {y : ℝ} (hy : y ∈ Ioo 0 s) {Y : R.Disk} (hY : InDiskS R P t Y (γ y))
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 y)
    (hfree : ∀ᶠ y in l, ∀ Y', ¬InDiskS R P t Y' (γ y)) : y ∈ BaseS F K n U γ s :=
  by
  obtain ⟨z, hz, -, hzy⟩ := bdry T H C (contAt hγ hy) hY hl hfree
  refine ⟨hy, ?_⟩
  rw [mem_preimage, ← hzy, C.g_Q Y z hz]; exact T.maps _ hz

include H in
/-- **The lift of a segment that starts at `Y`**, over the component of the good heights. -/
lemma comp_lift {c : ℝ} (hc : c ∈ Ioo 0 s) {Y : R.Disk} (hY : InDiskS R P t Y (γ c))
    (hfree : ∀ᶠ y in 𝓝[>] c, ∀ Y', ¬InDiskS R P t Y' (γ y)) :
    IsOpen (connectedComponentIn (BaseS F K n U γ s) c) ∧
      ∃ ψ,
        LiftOnS h C.Q Y γ (connectedComponentIn (BaseS F K n U γ s) c) ψ ∧ (ψ c).im = t :=
  by
  have hcB := end_base T H C hγ hc hY nhdsWithin_le_nhds hfree
  have hJo := (open_base T hγ).connectedComponentIn (x := c)
  obtain ⟨z, hz, hzt, hzc⟩ := bdry T H C (contAt hγ hc) hY nhdsWithin_le_nhds hfree
  have hJ : Convex ℝ (connectedComponentIn (BaseS F K n U γ s) c) :=
    isPreconnected_connectedComponentIn.ordConnected.convex
  have hs := connectedComponentIn_subset (BaseS F K n U γ s) c
  obtain ⟨ψ, h1, h2⟩ :=
    lift_Q T C hJ hJo (hγ.mono fun y hy => (hs hy).1) (fun y hy => (hs hy).2)
      (mem_connectedComponentIn hcB) hz hzc
  exact ⟨hJo, ψ, h1, by rw [h2, hzt]⟩
end Lift

/-! ## 3. Gaps -/

section Gap
variable (T : StripsS R U h P) {t₀ η t : ℝ} (H : FineS R U h P t₀ η t)
  (C : CoversS R h P t₀) {γ : ℝ → ℂ} {s : ℝ} (hγ : ContinuousOn γ (Ioo 0 s))
  (hU : ∀ y ∈ Ioo 0 s, ft F 0 n (γ y) ∈ U)
include T H

lemma closed_Vc : IsClosed (⋃ j, Vc (K 0) P t j) :=
  isClosed_iUnion_of_finite fun j =>
    (T.compact_Vc H.thin H.pos (by linarith [H.le_η, H.η_le, H.pos]) j).isClosed

variable {a m : ℝ} (ha : 0 < a) (hm : m < s)

include hγ ha hm in
lemma compact_Vis : IsCompact (VisS F K n P t γ a m) :=
  by
  have hμ : ContinuousOn (fun y => ft F 0 n (γ y)) (Icc a m) :=
    (ft_cont' R.dbl 0 n).comp_continuousOn
      (hγ.mono fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hm⟩)
  exact
    isCompact_Icc.of_isClosed_subset
      (hμ.preimage_isClosed_of_isClosed isClosed_Icc (closed_Vc T H)) inter_subset_left

omit [NeZero p] T in
lemma mem_Vis {y : ℝ} :
    y ∈ VisS F K n P t γ a m ↔ y ∈ Icc a m ∧ ∃ Y, InDiskS R P t Y (γ y) :=
  and_congr_right fun _ => (inDisk_iff H).symm

omit [NeZero p] T in
lemma gap_free {c d : ℝ} (hG : Gap (VisS F K n P t γ a m) c d) :
    ∀ y ∈ Ioo c d, ∀ Y, ¬InDiskS R P t Y (γ y) := fun y hy Y hY =>
  hG.2.2.2 y hy ((mem_Vis H).2 ⟨⟨hG.1.1.1.trans hy.1.le, hy.2.le.trans hG.2.1.1.2⟩, Y, hY⟩)

omit [NeZero p] T H in
lemma ev_right {c d : ℝ} (hcd : c < d) {p : ℝ → Prop} (h : ∀ y ∈ Ioo c d, p y) :
    ∀ᶠ y in 𝓝[>] c, p y := by filter_upwards [Ioo_mem_nhdsGT hcd] with y hy using h y hy
omit [NeZero p] T H in
lemma ev_left {c d : ℝ} (hcd : c < d) {p : ℝ → Prop} (h : ∀ y ∈ Ioo c d, p y) :
    ∀ᶠ y in 𝓝[<] d, p y := by filter_upwards [Ioo_mem_nhdsLT hcd] with y hy using h y hy

include hγ hU C ha hm

/-- the lift of a gap; it is trivial, or it ends high -/
lemma gap_liftS {c d : ℝ} (hG : Gap (VisS F K n P t γ a m) c d) {Y : R.Disk}
    (hY : InDiskS R P t Y (γ c)) :
    Icc c d ⊆ connectedComponentIn (BaseS F K n U γ s) c ∧
      ∃ ψ,
        LiftOnS h C.Q Y γ (connectedComponentIn (BaseS F K n U γ s) c) ψ ∧
          (ψ c).im = t ∧ (BadS R C t γ c d → h Y.val.1 - η < (ψ d).im) :=
  by
  have hcd := hG.2.2.1
  have hfree := gap_free H hG
  have hcI : c ∈ Ioo 0 s := ⟨ha.trans_le hG.1.1.1, hG.1.1.2.trans_lt hm⟩
  have hdI : d ∈ Ioo 0 s := ⟨ha.trans_le hG.2.1.1.1, hG.2.1.1.2.trans_lt hm⟩
  obtain ⟨Y', hY'⟩ := ((mem_Vis H).1 hG.2.1).2
  have hcB := end_base T H C hγ hcI hY nhdsWithin_le_nhds (ev_right hcd hfree)
  have hdB := end_base T H C hγ hdI hY' nhdsWithin_le_nhds (ev_left hcd hfree)
  have hsub : Icc c d ⊆ BaseS F K n U γ s := fun y hy =>
    by
    rcases hy.1.eq_or_lt with rfl | h1
    · exact hcB
    · rcases hy.2.eq_or_lt with rfl | h2
      · exact hdB
      · have hyI : y ∈ Ioo 0 s := ⟨hcI.1.trans h1, h2.trans hdI.2⟩
        exact ⟨hyI, mem_base (hU y hyI) (hfree y ⟨h1, h2⟩) H⟩
  have hJ : Icc c d ⊆ connectedComponentIn (BaseS F K n U γ s) c :=
    isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, hcd.le⟩ hsub
  obtain ⟨-, ψ, h1, h2⟩ := comp_lift T H C hγ hcI hY (ev_right hcd hfree)
  have hdJ := hJ ⟨hcd.le, le_rfl⟩
  refine ⟨hJ, ψ, h1, h2, fun ⟨Y₁, hY₁, hb⟩ => ?_⟩
  obtain rfl : Y₁ = Y := disk_unique hY₁.1 hY.1
  rcases
    gap_end T H C (contAt hγ hdI) hY' (l := 𝓝[<] d) nhdsWithin_le_nhds (ev_left hcd hfree)
      (h1.mem d hdJ) (h1.eq d hdJ) with
    ⟨-, h3⟩ | h3
  · exact
      absurd
        ⟨ψ, ⟨h1.cont.mono hJ, fun y hy => h1.mem y (hJ hy), fun y hy => h1.eq y (hJ hy)⟩,
          h2, h3⟩
        hb
  · exact h3

/-- **A bad gap contains a point far from the disks.** -/
lemma far_pt {c d : ℝ} (hG : Gap (VisS F K n P t γ a m) c d) (hb : BadS R C t γ c d) :
    ∃ y ∈ Icc c d, ft F 0 n (γ y) ∉ ⋃ j, Vt (K 0) P (t₀ / 2) j :=
  by
  obtain ⟨Y, hY, -⟩ := id hb
  have ht := H.pos; have g1 := H.le_η; have g2 := H.η_le
  obtain ⟨hJ, ψ, h1, h2, h3⟩ := gap_liftS T H C hγ hU ha hm hG hY
  replace h3 := h3 hb
  obtain ⟨y, hy, hy'⟩ :=
    intermediate_value_Icc hG.2.2.1.le (continuous_im.comp_continuousOn (h1.cont.mono hJ))
      (show t₀ / 2 ∈ Icc _ _ from ⟨by
        simp only [comp_apply]
        rw [h2]
        linarith, by
        simp only [comp_apply]
        linarith [H.thin.lt Y.val.1]⟩)
  simp only [comp_apply] at hy'
  refine ⟨y, hy, fun h4 => ?_⟩
  obtain ⟨j, h4⟩ := mem_iUnion.1 h4
  rw [← h1.eq y (hJ hy), C.g_Q Y _ (h1.mem y (hJ hy))] at h4
  have := ((T.low H.thin (by linarith) ⟨(h1.mem y (hJ hy)).1, by linarith⟩).1 h4).2
  linarith

/-- **There are finitely many bad gaps.** -/
lemma finite_bad :
    {w : ℝ × ℝ | Gap (VisS F K n P t γ a m) w.1 w.2 ∧ BadS R C t γ w.1 w.2}.Finite :=
  by
  have ht := H.pos; have g1 := H.le_η; have g2 := H.η_le
  refine Pn.gaps_finite (compact_Vis T H hγ ha hm) fun y hy => ?_
  have hyI : y ∈ Ioo 0 s := ⟨ha.trans_le hy.1.1, hy.1.2.trans_lt hm⟩
  have hVo : IsOpen (⋃ j, Vt (K 0) P (t₀ / 2) j) :=
    isOpen_iUnion fun j => (T.cov j).collar.nhd _ (by linarith) (by linarith [H.thin.lt j])
  have h1 : ContinuousAt (fun y => ft F 0 n (γ y)) y :=
    (ft_cont' R.dbl 0 n).continuousAt.comp (contAt hγ hyI)
  have h2 : ft F 0 n (γ y) ∈ ⋃ j, Vt (K 0) P (t₀ / 2) j := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2;
    exact mem_iUnion.2 ⟨j, Strips.Vc_sub_Vt (by linarith) j hj⟩
  obtain ⟨ε, hε, h3⟩ :=
    Metric.eventually_nhds_iff_ball.1 (h1.eventually_mem (hVo.mem_nhds h2))
  refine ⟨ε, hε, fun c d hG hb hc hd => ?_⟩
  obtain ⟨z, hz, h4⟩ := far_pt T H C hγ hU ha hm hG hb
  exact h4 (h3 z ((convex_ball y ε).ordConnected.out hc hd hz))

omit [NeZero p] hU in
/-- a gap that is not bad returns to the same disk -/
lemma triv_sameS {c d : ℝ} (hG : Gap (VisS F K n P t γ a m) c d) (hb : ¬BadS R C t γ c d)
    {Y Y' : R.Disk} (hY : InDiskS R P t Y (γ c)) (hY' : InDiskS R P t Y' (γ d)) : Y' = Y :=
  by
  classical
  obtain ⟨ψ, h1, -, h2⟩ : ∃ ψ, LiftOnS h C.Q Y γ (Icc c d) ψ ∧ (ψ c).im = t ∧ (ψ d).im = t := by
    by_contra h1; exact hb ⟨Y, hY, h1⟩
  have hdJ : d ∈ Icc c d := ⟨hG.2.2.1.le, le_rfl⟩
  rcases
    gap_end T H C (contAt hγ ⟨ha.trans_le hG.2.1.1.1, hG.2.1.1.2.trans_lt hm⟩) hY' (l :=
      𝓝[<] d) nhdsWithin_le_nhds (ev_left hG.2.2.1 (gap_free H hG)) (h1.mem d hdJ)
      (h1.eq d hdJ) with
    h3 | h3
  · exact h3.1
  · linarith [H.le_η, H.η_le, H.pos, H.thin.lt Y.val.1]

omit hU in
/-- Between two visits without a bad gap the disk does not change. -/
lemma dkS_const {u v : ℝ} (hu : u ∈ VisS F K n P t γ a m) (hv : v ∈ VisS F K n P t γ a m)
    (huv : u ≤ v)
    (hno : ∀ c d, u ≤ c → d ≤ v → Gap (VisS F K n P t γ a m) c d → ¬BadS R C t γ c d) :
    dkS R P t γ u = dkS R P t γ v :=
  by
  refine
    const_of_gaps (compact_Vis T H hγ ha hm) (fun y hy => ?_) hu hv huv
      fun c d huc hdv hG => ?_
  · obtain ⟨hyI, Y, hY⟩ := (mem_Vis H).1 hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        (near_disk (contAt hγ ⟨ha.trans_le hyI.1, hyI.2.trans_lt hm⟩) hY),
      self_mem_nhdsWithin] with z hz hz'
    obtain ⟨-, Y', hY'⟩ := (mem_Vis H).1 hz'
    rw [dkS_eq hY, dkS_eq hY', hz Y' hY']
  · obtain ⟨-, Y, hY⟩ := (mem_Vis H).1 hG.1
    obtain ⟨-, Y', hY'⟩ := (mem_Vis H).1 hG.2.1
    rw [dkS_eq hY, dkS_eq hY', triv_sameS T H C hγ ha hm hG (hno c d huc hdv hG) hY hY']

end Gap

/-! ## 4. The walk -/

/-- An escaping curve; `a` is its last height in a primary disk. -/
structure EPath (R : FrameS F x₀ K n) (hn : (n : ZMod p) = 0) (U : Set ℂ)
    (P : ZMod p → ℂ → ℂ) (t : ℝ) (γ : ℝ → ℂ) (i₀ : ZMod p) (a s : ℝ) : Prop where
  a_pos : 0 < a
  a_lt : a < s
  cont : ContinuousOn γ (Ioo 0 s)
  inU : ∀ y ∈ Ioo 0 s, ft F 0 n (γ y) ∈ U
  esc : ∀ A ⊆ U, IsCompact A → ∀ᶠ y in 𝓝[<] s, ft F 0 n (γ y) ∉ A
  start : InDiskS R P t (R.prim hn i₀) (γ a)
  avoid : ∀ y ∈ Ioo a s, ∀ j, ¬InDiskS R P t (R.prim hn j) (γ y)

/-- The segments of an escaping curve: the fields of `EscData` for one leaf. -/
structure WalkS (R : FrameS F x₀ K n) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) {t₀ : ℝ}
    (C : CoversS R h P t₀) (η t : ℝ) (γ : ℝ → ℂ) (Y₀ : R.Disk) (a s : ℝ) where
  /-- The number of segments of the escaping leaf. -/
  N : ℕ
  N_pos : 0 < N
  /-- The starting height of each segment. -/
  c : ℕ → ℝ
  /-- The ending height of each segment. -/
  d : ℕ → ℝ
  c_zero : c 0 = a
  c_lt_d : ∀ i < N, c i < d i
  d_le_c : ∀ i, i + 1 < N → d i ≤ c (i + 1)
  d_last : ∀ i, i + 1 = N → d i = s
  /-- The source disk for each segment. -/
  src : ℕ → R.Disk
  src_zero : src 0 = Y₀
  src_mem : ∀ i < N, InDiskS R P t (src i) (γ (c i))
  tgt_mem : ∀ i, i + 1 < N → InDiskS R P t (src (i + 1)) (γ (d i))
  free : ∀ i < N, ∀ y ∈ Ioo (c i) (d i), ∀ Y, ¬InDiskS R P t Y (γ y)
  pass :
    ∀ i,
      i + 1 < N → ∀ y ∈ Icc (d i) (c (i + 1)), ∀ Y, InDiskS R P t Y (γ y) → Y = src (i + 1)
  triv :
    ∀ i,
      i + 1 < N →
        ∀ u v,
          d i ≤ u →
            u < v →
              v ≤ c (i + 1) →
                InDiskS R P t (src (i + 1)) (γ u) →
                  InDiskS R P t (src (i + 1)) (γ v) →
                    (∀ y ∈ Ioo u v, ∀ Y, ¬InDiskS R P t Y (γ y)) →
                      ∃ ψ,
                        LiftOnS h C.Q (src (i + 1)) γ (Icc u v) ψ ∧
                          (ψ u).im = t ∧ (ψ v).im = t
  /-- The open height interval on which the segment lift is defined. -/
  J : ℕ → Set ℝ
  J_open : ∀ i, IsOpen (J i)
  J_sub : ∀ i < N, Ico (c i) (d i) ⊆ J i ∧ J i ⊆ Ioo 0 s
  J_end : ∀ i, i + 1 < N → d i ∈ J i
  /-- The lift into the covering strip of the source disk. -/
  lift : ℕ → ℝ → ℂ
  lift_on : ∀ i < N, LiftOnS h C.Q (src i) γ (J i) (lift i)
  lift_start : ∀ i < N, (lift i (c i)).im = t
  lift_end : ∀ i, i + 1 < N → h (src i).val.1 - η < (lift i (d i)).im
  lift_last : ∀ i, i + 1 = N → Tendsto (fun y => (lift i y).im) (𝓝[<] s) (𝓝 (h (src i).val.1))

section Walk
variable (T : StripsS R U h P) {hn : (n : ZMod p) = 0} {t₀ η t : ℝ}
  (H : FineS R U h P t₀ η t) (C : CoversS R h P t₀) {γ : ℝ → ℂ} {i₀ : ZMod p} {a s : ℝ}
  (Z : EPath R hn U P t γ i₀ a s)
include T H Z

/-- the last visit to a disk -/
lemma exists_m :
    ∃ m ∈ Ico a s,
      (∃ Y, InDiskS R P t Y (γ m)) ∧ ∀ y ∈ Ioo m s, ∀ Y, ¬InDiskS R P t Y (γ y) :=
  by
  have hA : IsCompact (⋃ j, Vc (K 0) P t j) :=
    isCompact_iUnion fun j =>
      T.compact_Vc H.thin H.pos (by linarith [H.le_η, H.η_le, H.pos]) j
  obtain ⟨b, hb, h1⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1
      (Z.esc _ (iUnion_subset fun j => (H.Vc_sub j).trans inter_subset_right) hA)
  replace hb : b < s := hb
  have h2 := compact_Vis T H Z.cont Z.a_pos (max_lt Z.a_lt hb) (a := a) (m := max a b)
  obtain ⟨m, hm, h3⟩ :=
    Pn.last_visit h2 ⟨a, (mem_Vis H).2 ⟨⟨le_rfl, le_max_left _ _⟩, _, Z.start⟩⟩
  refine
    ⟨m, ⟨hm.1.1, hm.1.2.trans_lt (max_lt Z.a_lt hb)⟩, ((mem_Vis H).1 hm).2, fun y hy Y hY =>
      ?_⟩
  rcases le_or_gt y (max a b) with h4 | h4
  · exact h3 y hy.1 ((mem_Vis H).2 ⟨⟨hm.1.1.trans hy.1.le, h4⟩, Y, hY⟩)
  · exact h1 ⟨(le_max_right _ _).trans_lt h4, hy.2⟩ ((inDisk_iff H).1 ⟨Y, hY⟩)

include C in
/-- the first gap is bad -/
lemma first_bad {m : ℝ} (hm : m ∈ Ioo a s) (hmY : ∃ Y, InDiskS R P t Y (γ m)) :
    ∃ d, Gap (VisS F K n P t γ a m) a d ∧ BadS R C t γ a d :=
  by
  have hE := compact_Vis T H Z.cont Z.a_pos hm.2
  have haE : a ∈ VisS F K n P t γ a m := (mem_Vis H).2 ⟨⟨le_rfl, hm.1.le⟩, _, Z.start⟩
  have hmE : m ∈ VisS F K n P t γ a m :=
    (mem_Vis H).2
      ⟨⟨hm.1.le, le_rfl⟩, hmY⟩
        -- the curve is free right after `a`
  obtain ⟨ε, hε, h1⟩ :=
    Metric.eventually_nhds_iff.1 (near_disk (contAt Z.cont ⟨Z.a_pos, Z.a_lt⟩) Z.start)
  have h2 : ∀ y ∈ Ioo a (min m (a + ε)), y ∉ VisS F K n P t γ a m := fun y hy hyE =>
    by
    rw [mem_Ioo, lt_min_iff] at hy
    obtain ⟨-, Y, hY⟩ := (mem_Vis H).1 hyE
    obtain rfl :=
      h1 (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.1, hy.2.2]) Y
        hY
    exact Z.avoid y ⟨hy.1, hy.2.1.trans hm.2⟩ _ hY
  have h3 : a < min m (a + ε) := lt_min hm.1 (by linarith)
  obtain ⟨y, hy⟩ := exists_between h3
  obtain ⟨c, d, hG, hycd, hac, -⟩ :=
    Pn.exists_gap hE haE hmE hy.1 (hy.2.trans_le (min_le_left _ _)) (h2 y hy)
  obtain rfl : a = c := by
    rcases hac.eq_or_lt with h4 | h4
    · exact h4
    · exact absurd hG.1 (h2 c ⟨h4, hycd.1.trans hy.2⟩)
  refine ⟨d, hG, by_contra fun hb => ?_⟩
  obtain ⟨hdI, Y', hY'⟩ := (mem_Vis H).1 hG.2.1
  obtain rfl := triv_sameS T H C Z.cont Z.a_pos hm.2 hG hb Z.start hY'
  exact Z.avoid d ⟨hG.2.2.1, hdI.2.trans_lt hm.2⟩ _ hY'

/-- **The segments of an escaping curve exist.** -/
theorem exists_walkS : Nonempty (WalkS R h P C η t γ (R.prim hn i₀) a s) := by
  classical
  obtain ⟨m, hm, hmY, hlast⟩ := exists_m T H Z
  have hγ := Z.cont
  have hU := Z.inU
  have ha := Z.a_pos
  obtain ⟨E, hEd⟩ : ∃ E, E = VisS F K n P t γ a m := ⟨_, rfl⟩
  have hmE : m ∈ VisS F K n P t γ a m := (mem_Vis H).2 ⟨⟨hm.1, le_rfl⟩, hmY⟩
  have hfin := (finite_bad T H C hγ hU ha hm.2).image Prod.fst |>.union (finite_singleton m)
  obtain ⟨c, hc1, hc2, hc3⟩ := enum hfin.toFinset
  obtain ⟨N, hNd⟩ : ∃ N, N = hfin.toFinset.card := ⟨_, rfl⟩
  rw [← hNd] at hc1 hc2 hc3
  -- the starts of the segments
  have hs1 : ∀ i < N, (∃ d, Gap (VisS F K n P t γ a m) (c i) d ∧ BadS R C t γ (c i) d) ∨ c i =
      m := fun i hi => by
    rcases hfin.mem_toFinset.1 (hc1 i hi) with ⟨w, hw, h1⟩ | h1
    · exact .inl ⟨w.2, h1 ▸ hw⟩
    · exact .inr h1
  have hs2 : ∀ x, (∃ d, Gap (VisS F K n P t γ a m) x d ∧ BadS R C t γ x d) ∨ x = m → ∃ i < N,
      c i = x := fun x hx => by
    refine hc3 x (hfin.mem_toFinset.2 ?_)
    rcases hx with ⟨d, h1⟩ | h1
    · exact .inl ⟨(x, d), h1, rfl⟩
    · exact .inr h1
  have hcE : ∀ i < N, c i ∈ VisS F K n P t γ a m := fun i hi => by
    rcases hs1 i hi with ⟨d, h1, -⟩ | h1
    · exact h1.1
    · rw [h1]; exact hmE
  obtain ⟨j, hj, hjm⟩ := hs2 m (.inr rfl)
  have hN : 0 < N := by omega
  have hjN : j + 1 = N := by
    by_contra h1
    have h2 := hc2 j (j + 1) (by omega) (by omega)
    linarith [(hcE (j + 1) (by omega)).1.2]
  have hcl : ∀ i, i + 1 = N → c i = m := fun i hi => by rw [show i = j by omega, hjm]
  have hc0 : c 0 = a := by
    obtain ⟨i, hi, h1⟩ : ∃ i < N, c i = a := by
      rcases hm.1.eq_or_lt with h1 | h1
      · exact hs2 a (.inr h1)
      · exact hs2 a (.inl (first_bad T H C Z ⟨h1, hm.2⟩ hmY))
    rcases Nat.eq_zero_or_pos i with h2 | h2
    · rw [← h2, h1]
    · linarith [hc2 0 i h2 hi, (hcE 0 hN).1.1]
  have hbad : ∀ i, ∃ d, i + 1 < N → Gap (VisS F K n P t γ a m) (c i) d ∧ BadS R C t γ (c i) d :=
      fun i => by
    by_cases hi : i + 1 < N
    · rcases hs1 i (by omega) with ⟨d, h1⟩ | h1
      · exact ⟨d, fun _ => h1⟩
      · have := hc2 i j (by omega) hj; linarith
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using hbad
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ i, d i = if i + 1 < N then e i else s := ⟨_, fun _ => rfl⟩
  have hd1 : ∀ i, i + 1 < N → d i = e i := fun i hi => by rw [hd, ite_eq_left hi]
  have hd2 : ∀ i, i + 1 = N → d i = s := fun i hi => by rw [hd, ite_eq_right (by omega)]
  have hG : ∀ i, i + 1 < N → Gap (VisS F K n P t γ a m) (c i) (d i) ∧ BadS R C t γ (c i) (d i) :=
      fun i hi => by rw [hd1 i hi]; exact he i hi
  have hcI : ∀ i < N, c i ∈ Ioo 0 s := fun i hi => ⟨ha.trans_le (hcE i hi).1.1, (hcE i
      hi).1.2.trans_lt hm.2⟩
  have hcd : ∀ i < N, c i < d i := fun i hi => by
    by_cases h1 : i + 1 < N
    · exact (hG i h1).1.2.2.1
    · rw [hd2 i (by omega)]; exact (hcI i hi).2
  have hdc : ∀ i, i + 1 < N → d i ≤ c (i + 1) := fun i hi => le_of_not_gt fun h1 => (hG i
      hi).1.2.2.2 _ ⟨hc2 i (i + 1) (by omega) hi, h1⟩ (hcE _ hi)
  have hfree : ∀ i < N, ∀ y ∈ Ioo (c i) (d i), ∀ Y, ¬ InDiskS R P t Y (γ y) := fun i hi => by
    by_cases h1 : i + 1 < N
    · exact gap_free H (hG i h1).1
    · rw [hd2 i (by omega), hcl i (by omega)]; exact hlast
  -- no bad gap between two consecutive ones
  have hno : ∀ i, i + 1 < N → ∀ u v, d i ≤ u → v ≤ c (i + 1) → Gap (VisS F K n P t γ a m)
      u v → ¬ BadS R C t γ u v := fun i hi u v h1 h2 h3 h4 => by
    obtain ⟨k, hk, rfl⟩ := hs2 u (.inl ⟨v, h3, h4⟩)
    have h5 : c i < c k := (hcd i (by omega)).trans_le h1
    have h6 : c k < c (i + 1) := h3.2.2.1.trans_le h2
    rcases lt_trichotomy k i with h7 | h7 | h7
    · linarith [hc2 k i h7 (by omega)]
    · rw [h7] at h5; exact lt_irrefl _ h5
    · rcases (show i + 1 ≤ k from h7).eq_or_lt with h8 | h8
      · rw [h8] at h6; exact lt_irrefl _ h6
      · linarith [hc2 _ _ h8 hk]
  have hsrc : ∀ i, ∃ Y, i < N → InDiskS R P t Y (γ (c i)) := fun i => by
    by_cases hi : i < N
    · obtain ⟨-, Y, hY⟩ := (mem_Vis H).1 (hcE i hi); exact ⟨Y, fun _ => hY⟩
    · exact ⟨R.prim hn i₀, fun h => absurd h hi⟩
  choose src hsrc using hsrc
  have hpass : ∀ i, i + 1 < N → ∀ y ∈ Icc (d i) (c (i + 1)), ∀ Y, InDiskS R P t Y (γ y) → Y =
      src (i + 1) := fun i hi y hy Y hY => by
    have hyE : y ∈ VisS F K n P t γ a m := (mem_Vis H).2 ⟨⟨(hG i hi).1.2.1.1.1.trans hy.1,
        hy.2.trans (hcE _ hi).1.2⟩, Y, hY⟩
    have h1 := dkS_const T H C hγ ha hm.2 hyE (hcE _ hi) hy.2 fun u v h1 h2 => hno i hi u v
        (hy.1.trans h1) h2
    rw [dkS_eq hY, dkS_eq (hsrc _ hi)] at h1
    exact Option.some.inj h1
  have hlift : ∀ i, ∃ ψ, i < N → LiftOnS h C.Q (src i) γ (connectedComponentIn (BaseS F K n U γ s)
      (c i)) ψ ∧ (ψ (c i)).im = t ∧ Ico (c i) (d i) ⊆ connectedComponentIn (BaseS F K n U γ s)
      (c i) ∧
      (i + 1 < N → d i ∈ connectedComponentIn (BaseS F K n U γ s) (c i) ∧ h (src i).val.1 - η < (ψ
          (d i)).im) := fun i => by
    by_cases hi : i < N
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
    by_cases h1 : i + 1 < N
    · obtain ⟨h2, ψ, h3, h4, h5⟩ := gap_liftS T H C hγ hU ha hm.2 (hG i h1).1 (hsrc i hi)
      exact ⟨ψ, fun _ => ⟨h3, h4, Ico_subset_Icc_self.trans h2, fun _ => ⟨h2 ⟨(hcd i hi).le,
          le_rfl⟩, h5 (hG i h1).2⟩⟩⟩
    · have hfr := ev_right (hcd i hi) (hfree i hi)
      obtain ⟨-, ψ, h3, h4⟩ := comp_lift T H C hγ (hcI i hi) (hsrc i hi) hfr
      refine ⟨ψ, fun _ => ⟨h3, h4, ?_, fun h => absurd h h1⟩⟩
      refine isPreconnected_Ico.subset_connectedComponentIn ⟨le_rfl, hcd i hi⟩ fun y hy => ?_
      rcases hy.1.eq_or_lt with rfl | h5
      · exact end_base T H C hγ (hcI i hi) (hsrc i hi) nhdsWithin_le_nhds hfr
      · have hyI : y ∈ Ioo 0 s := ⟨(hcI i hi).1.trans h5, hy.2.trans_le (hd2 i (by omega)).le⟩
        exact ⟨hyI, mem_base (hU y hyI) (hfree i hi y ⟨h5, hy.2⟩) H⟩
  choose ψ hψ using hlift
  have hsub := fun i => connectedComponentIn_subset (BaseS F K n U γ s) (c i)
  refine ⟨⟨N, hN, c, d, hc0, hcd, hdc, hd2, src, ?_, hsrc, fun i hi => ?_, hfree, hpass,
      fun i hi u v h1 h2 h3 h4 h5 h6 => ?_, fun i => connectedComponentIn (BaseS F K n U γ s)
      (c i), fun i => (open_base T hγ).connectedComponentIn,
    fun i hi => ⟨(hψ i hi).2.2.1, (hsub i).trans inter_subset_left⟩, fun i hi => ((hψ i (by
        omega)).2.2.2 hi).1, ψ, fun i hi => (hψ i hi).1, fun i hi => (hψ i hi).2.1,
        fun i hi => ((hψ i (by omega)).2.2.2 hi).2, fun i hi => ?_⟩⟩
  · exact disk_unique (hsrc 0 hN).1 (hc0 ▸ Z.start.1)
  · obtain ⟨-, Y, hY⟩ := (mem_Vis H).1 (hG i hi).1.2.1
    exact hpass i hi (d i) ⟨le_rfl, hdc i hi⟩ Y hY ▸ hY
  · have huE : u ∈ VisS F K n P t γ a m := (mem_Vis H).2 ⟨⟨(hG i hi).1.2.1.1.1.trans h1,
      h2.le.trans (h3.trans (hcE _ hi).1.2)⟩, _, h4⟩
    have hvE : v ∈ VisS F K n P t γ a m := (mem_Vis H).2 ⟨⟨huE.1.1.trans h2.le, h3.trans (hcE _
        hi).1.2⟩, _, h5⟩
    have h7 := hno i hi u v h1 h3 ⟨huE, hvE, h2, fun y hy hyE => by
      obtain ⟨-, Y, hY⟩ := (mem_Vis H).1 hyE; exact h6 y hy Y hY⟩
    by_contra h8; exact h7 ⟨_, h4, h8⟩
  · have hi' : i < N := by omega
    have h1 : ∀ᶠ y in 𝓝[<] s, y ∈ connectedComponentIn (BaseS F K n U γ s) (c i) := by
      filter_upwards [Ioo_mem_nhdsLT (hcI i hi').2] with y hy
      exact (hψ i hi').2.2.1 ⟨hy.1.le, by rw [hd2 i hi]; exact hy.2⟩
    refine im_top (T.cov (src i).val.1) (T.KU _) (h1.mono fun y hy => (hψ i hi').1.mem y hy)
        fun A hA hAc => ?_
    filter_upwards [h1, Z.esc A hA hAc] with y hy h2
    rwa [← C.g_Q _ _ ((hψ i hi').1.mem y hy), (hψ i hi').1.eq y hy]
end Walk

end MLC.Ct
