/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignModel

/-! # Finite regulated trees in the filled Julia set, and the disks of level `l`

Common lemmas for the proof of `MLC.AlignM.KahnTree`. -/

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory

namespace MLC.KahnTree
open MLC.Prim

variable {K : Set ℂ} {φ : Set ℂ → ℂ → ℂ} {Y : Set ℂ} {o x y z u v w : ℂ}

/-! ## 1. The hull of a finite set -/

/-- the union of the regulated arcs from `o` to the points of `Y` -/
def hull (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y : Set ℂ) : Set ℂ := ⋃ y ∈ Y, seg K φ o y

lemma in_comp {S F : Set ℂ} (hS : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ s ∈ S, s ∈ F) : y ∈ connectedComponentIn F x :=
  hS.subset_connectedComponentIn hx h hy

lemma mem_hull : u ∈ hull K φ o Y ↔ ∃ y ∈ Y, u ∈ seg K φ o y := by simp [hull]

/-- the standing assumptions: a finite set `Y` in a full locally connected continuum -/
structure Fin' (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y : Set ℂ) : Prop where
  H : Cont K φ
  hJ : JordanFact
  hAF : ArcFact
  ho : o ∈ K
  oY : o ∈ Y
  hY : Y ⊆ K
  fin : Y.Finite

namespace Fin'
variable (A : Fin' K φ o Y)
include A

local notation "⟦" x ", " z "⟧" => seg K φ x z
local notation "Q" => hull K φ o Y

lemma sub : Q ⊆ K := fun u hu => by
  obtain ⟨y, hy, h⟩ := mem_hull.1 hu
  exact (A.H.seg_spec A.hAF A.ho (A.hY hy)).2.1 h

lemma left (hx : x ∈ K) (hy : y ∈ K) : x ∈ ⟦x, y⟧ := (A.H.seg_spec A.hAF hx hy).1.left_mem
lemma right (hx : x ∈ K) (hy : y ∈ K) : y ∈ ⟦x, y⟧ := (A.H.seg_spec A.hAF hx hy).1.right_mem
lemma segK (hx : x ∈ K) (hy : y ∈ K) : ⟦x, y⟧ ⊆ K := (A.H.seg_spec A.hAF hx hy).2.1
lemma symm (hx : x ∈ K) (hy : y ∈ K) : ⟦y, x⟧ = ⟦x, y⟧ := A.H.seg_symm A.hJ A.hAF hx hy
lemma cpt (hx : x ∈ K) (hy : y ∈ K) : IsCompact ⟦x, y⟧ := (A.H.seg_spec A.hAF hx hy).1.isCompact
lemma pre (hx : x ∈ K) (hy : y ∈ K) : IsPreconnected ⟦x, y⟧ :=
  (A.H.seg_spec A.hAF hx hy).1.isPreconnected
lemma self (hx : x ∈ K) : ⟦x, x⟧ = {x} := A.H.seg_self A.hAF hx

lemma Y_sub : Y ⊆ Q := fun y hy => mem_hull.2 ⟨y, hy, A.right A.ho (A.hY hy)⟩
lemma o_mem : o ∈ Q := A.Y_sub A.oY

lemma compact : IsCompact Q := A.fin.isCompact_biUnion fun _ hy => A.cpt A.ho (A.hY hy)

/-- the hull is convex -/
lemma seg_sub (hu : u ∈ Q) (hv : v ∈ Q) : ⟦u, v⟧ ⊆ Q := by
  obtain ⟨y, hy, h⟩ := mem_hull.1 hu
  obtain ⟨y', hy', h'⟩ := mem_hull.1 hv
  have h1 := A.H.seg_sub A.hJ A.hAF A.ho (A.hY hy) h (A.left A.ho (A.hY hy))
  have h2 := A.H.seg_sub A.hJ A.hAF A.ho (A.hY hy') (A.left A.ho (A.hY hy')) h'
  intro w hw
  rcases A.H.seg_triangle A.hJ A.hAF (A.sub hu) A.ho (A.sub hv) hw with h3 | h3
  · exact mem_hull.2 ⟨y, hy, h1 h3⟩
  · exact mem_hull.2 ⟨y', hy', h2 h3⟩

lemma conn : IsPreconnected Q := by
  refine
    isPreconnected_of_forall o fun u hu =>
      ⟨⟦o, u⟧, A.seg_sub A.o_mem hu, A.left A.ho (A.sub hu), A.right A.ho (A.sub hu),
        A.pre A.ho (A.sub hu)⟩

/-- `[u', u]` is small for `u'` in the hull near `u` -/
lemma near (_hu : u ∈ Q) {O : Set ℂ} (hO : O ∈ 𝓝 u) : ∀ᶠ u' in 𝓝[Q] u, ⟦u', u⟧ ⊆ O :=
  by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 hO
  rw [hull, nhdsWithin_biUnion A.fin, eventually_iSup]
  intro y
  rw [eventually_iSup]
  intro hy
  by_cases h : u ∈ ⟦o, y⟧
  · obtain ⟨η, hη, h1⟩ := A.H.seg_small A.hJ A.hAF A.ho (A.hY hy) h hδ
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hη)] with u' h2 h3
    exact (h1 u' h2 h3).trans hδ'
  · have : 𝓝[⟦o, y⟧] u = ⊥ := by
      rw [← notMem_closure_iff_nhdsWithin_eq_bot,
        (A.cpt A.ho (A.hY hy)).isClosed.closure_eq];
      exact h
    rw [this]; exact eventually_bot

/-- **A connected subset of the hull is convex.** -/
lemma conv {C : Set ℂ} (hC : IsPreconnected C) (hCQ : C ⊆ Q) (hx : x ∈ C) (hy : y ∈ C) :
    ⟦x, y⟧ ⊆ C := by
  intro w hw
  by_contra hwC
  refine
    hC.induction₂' (fun u v => w ∉ ⟦u, v⟧) (fun u hu => ?_)
      (fun a b c ha hb hc h1 h2 h => ?_) hx hy hw
  · have hne : u ≠ w := fun h => hwC (h ▸ hu)
    filter_upwards [nhdsWithin_mono u hCQ
        (A.near (hCQ hu) (isOpen_compl_singleton.mem_nhds hne)),
      self_mem_nhdsWithin] with v h1 h2
    refine
      ⟨fun h => h1 (by rwa [A.symm (A.sub (hCQ hu)) (A.sub (hCQ h2))]) rfl, fun h =>
        h1 h rfl⟩
  · exact
      (A.H.seg_triangle A.hJ A.hAF (A.sub (hCQ ha)) (A.sub (hCQ hb)) (A.sub (hCQ hc))
            h).elim
        h1 h2

lemma tri (hx : x ∈ K) (hw : w ∈ K) (hz : z ∈ K) : ⟦x, z⟧ ⊆ ⟦x, w⟧ ∪ ⟦w, z⟧ :=
  A.H.seg_triangle A.hJ A.hAF hx hw hz
lemma sub' (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ ⟦x, z⟧) (hv : v ∈ ⟦x, z⟧) :
    ⟦u, v⟧ ⊆ ⟦x, z⟧ :=
  A.H.seg_sub A.hJ A.hAF hx hz hu hv
lemma split (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ ⟦x, z⟧) :
    ⟦x, u⟧ ∪ ⟦u, z⟧ = ⟦x, z⟧ ∧ ⟦x, u⟧ ∩ ⟦u, z⟧ = { u } :=
  A.H.seg_split A.hJ A.hAF hx hz hu

/-- the first point of `[x, z]` in a closed set -/
lemma first (hx : x ∈ K) (hz : z ∈ K) {B : Set ℂ} (hB : IsClosed B) (hzB : z ∈ B) :
    ∃ q ∈ B, q ∈ ⟦x, z⟧ ∧ ⟦x, q⟧ ∩ B = { q } :=
  by
  obtain ⟨h1, h2⟩ := A.H.seg_spec A.hAF hx hz
  obtain ⟨q, hq, A', h3, h4, h5⟩ := h1.first hB hzB
  exact ⟨q, hq, h3 h4.right_mem, by rw [A.H.seg_eq A.hJ A.hAF h4 (h2.mono h3)]; exact h5⟩

/-- two arcs that meet only at their common end -/
lemma join (hx : x ∈ K) (hu : u ∈ K) (hz : z ∈ K) (h : ⟦x, u⟧ ∩ ⟦u, z⟧ = { u }) :
    ⟦x, z⟧ = ⟦x, u⟧ ∪ ⟦u, z⟧ :=
  by
  obtain ⟨h1, h2⟩ := A.H.seg_spec A.hAF hx hu
  obtain ⟨h3, h4⟩ := A.H.seg_spec A.hAF hu hz
  exact A.H.seg_eq A.hJ A.hAF (h1.concat h3 h) (h2.union h4)

/-! ### A convex metric on the hull -/

omit A in
lemma exists_meas (h : Arc x y Y) :
    ∃ ν : Measure ℂ,
      IsFiniteMeasure ν ∧
        (∀ w, ν { w } = 0) ∧
          ∀ u ∈ Y,
            ∀ v ∈ Y,
              u ≠ v →
                ∀ S, IsPreconnected S → IsClosed S → S ⊆ Y → u ∈ S → v ∈ S → 0 < ν S :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  have hm : AEMeasurable γ (volume.restrict (Icc a b)) := hc.aemeasurable measurableSet_Icc
  have hap :
    ∀ S,
      MeasurableSet S →
        (Measure.map γ (volume.restrict (Icc a b))) S = volume (γ ⁻¹' S ∩ Icc a b) :=
    fun S hS => by
    rw [Measure.map_apply_of_aemeasurable hm hS, Measure.restrict_apply' measurableSet_Icc]
  refine ⟨Measure.map γ (volume.restrict (Icc a b)), inferInstance, fun w => ?_, ?_⟩
  · rw [hap _ (measurableSet_singleton w)]
    have h1 : (γ ⁻¹' { w } ∩ Icc a b).Subsingleton := fun s hs t ht =>
      hi hs.2 ht.2 ((show γ s = w from hs.1).trans (show γ t = w from ht.1).symm)
    exact h1.measure_zero _
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne S hS hSc hSY h1 h2
    rw [hap _ hSc.measurableSet]
    have key :
      ∀ s ∈ Icc a b,
        ∀ t ∈ Icc a b, s < t → γ s ∈ S → γ t ∈ S → 0 < volume (γ ⁻¹' S ∩ Icc a b) :=
      fun s hs t ht hst h1 h2 =>
      by
      have hsub : Icc s t ⊆ γ ⁻¹' S ∩ Icc a b := fun r hr =>
        by
        have hr' : r ∈ Icc a b := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
        refine ⟨?_, hr'⟩
        by_contra hrS
        obtain ⟨v, hv, hv1, hv2⟩ :=
          isPreconnected_closed_iff.1 hS (γ '' Icc a r) (γ '' Icc r b)
            (isCompact_Icc.image_of_continuousOn
                (hc.mono (Icc_subset_Icc le_rfl hr'.2))).isClosed
            (isCompact_Icc.image_of_continuousOn
                (hc.mono (Icc_subset_Icc hr'.1 le_rfl))).isClosed
            (by rw [← image_union, Icc_union_Icc_eq_Icc hr'.1 hr'.2]; exact hSY)
            ⟨_, h1, s, ⟨hs.1, hr.1⟩, rfl⟩ ⟨_, h2, t, ⟨hr.2, ht.2⟩, rfl⟩
        obtain ⟨m, hm, rfl⟩ := hv1
        obtain ⟨m', hm', he⟩ := hv2
        have := hi ⟨hr'.1.trans hm'.1, hm'.2⟩ ⟨hm.1, hm.2.trans hr'.2⟩ he
        have e : m = r := le_antisymm hm.2 (this ▸ hm'.1)
        exact hrS (e ▸ hv)
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Icc]; simpa using hst
    rcases lt_or_gt_of_ne (fun h : s = t => hne (by rw [h])) with h | h
    · exact key s hs t ht h h1 h2
    · exact key t ht s hs h h2 h1

/-- a measure on the hull without atoms that charges all arcs -/
lemma measure :
    ∃ ν : Measure ℂ,
      IsFiniteMeasure ν ∧ (∀ w, ν { w } = 0) ∧ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 0 < ν ⟦u, v⟧ :=
  by
  have h1 : ∀ y ∈ Y, _ := fun y hy => exists_meas (A.H.seg_spec A.hAF A.ho (A.hY hy)).1
  choose! ν n1 n2 n3 using h1
  let F := A.fin.toFinset
  have hF : ∀ {y}, y ∈ F ↔ y ∈ Y := A.fin.mem_toFinset
  refine ⟨∑ y ∈ F, ν y, ⟨?_⟩, fun w => ?_, ?_⟩
  · rw [_root_.sum_apply]
    exact
      ENNReal.sum_lt_top.2 fun y hy => by have := n1 y (hF.1 hy); exact measure_lt_top _ _
  · rw [_root_.sum_apply]; exact Finset.sum_eq_zero fun y hy => n2 y (hF.1 hy) w
  have base : ∀ y ∈ Y, ∀ u ∈ ⟦o, y⟧, ∀ v ∈ ⟦o, y⟧, u ≠ v → 0 < (∑ y ∈ F, ν y) ⟦u, v⟧ :=
    fun y hy u hu v hv hne => by
    have hK := A.segK A.ho (A.hY hy)
    rw [_root_.sum_apply]
    refine
      lt_of_lt_of_le ?_
        (Finset.single_le_sum (f := fun y => ν y ⟦u, v⟧) (fun _ _ => zero_le) (hF.2 hy))
    exact
      n3 y hy u hu v hv hne _ (A.pre (hK hu) (hK hv)) (A.cpt (hK hu) (hK hv)).isClosed
        (A.sub' A.ho (A.hY hy) hu hv) (A.left (hK hu) (hK hv)) (A.right (hK hu) (hK hv))
  intro u hu v hv hne
  obtain ⟨y, hy, hu'⟩ := mem_hull.1 hu
  obtain ⟨y', hy', hv'⟩ := mem_hull.1 hv
  have huK := A.sub hu
  have hvK := A.sub hv
  by_cases h : u ∈ ⟦v, o⟧
  · rw [A.symm A.ho hvK] at h
    exact base y' hy' u (A.sub' A.ho (A.hY hy') (A.left A.ho (A.hY hy')) hv' h) v hv' hne
  · obtain ⟨w, hw, h1, h2⟩ := A.H.seg_branch A.hJ A.hAF huK hvK A.ho h
    rw [A.symm A.ho huK] at h2
    refine
      lt_of_lt_of_le
        (base y hy u hu' w (A.sub' A.ho (A.hY hy) (A.left A.ho (A.hY hy)) hu' h2) hw.symm)
        (measure_mono ?_)
    exact A.sub' huK hvK (A.left huK hvK) h1

/--
**Geodesics of the hull depend continuously on their ends.** `c u v s` runs through `[u, v]` for
`s ∈ [0, 1]`.
-/
theorem geod :
    ∃ c : ℂ → ℂ → ℝ → ℂ,
      ContinuousOn (fun q : ℂ × ℂ × ℝ => c q.1 q.2.1 q.2.2) (Q ×ˢ Q ×ˢ Icc 0 1) ∧
        (∀ u ∈ Q, ∀ v ∈ Q, ∀ s ∈ Icc (0 : ℝ) 1, c u v s ∈ ⟦u, v⟧) ∧
          (∀ u ∈ Q, ∀ v ∈ Q, c u v 0 = u) ∧
            (∀ u ∈ Q, ∀ v ∈ Q, c u v 1 = v) ∧
              ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → InjOn (c u v) (Icc 0 1) :=
  by
  obtain ⟨ν, n1, n2, n3⟩ := A.measure
  let d : ℂ → ℂ → ℝ := fun u v => ν.real ⟦u, v⟧
  have dn : ∀ u v, 0 ≤ d u v := fun u v => measureReal_nonneg
  have ds : ∀ u ∈ Q, d u u = 0 := fun u hu => by
    simp only [d]
    rw [A.self (A.sub hu), measureReal_def, n2]; rfl
  have dy : ∀ u ∈ Q, ∀ v ∈ Q, d v u = d u v := fun u hu v hv => by
    simp only [d]
    rw [A.symm (A.sub hu) (A.sub hv)]
  have dp : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 0 < d u v := fun u hu v hv h =>
    ENNReal.toReal_pos (n3 u hu v hv h).ne' (measure_ne_top _ _)
  have dt : ∀ u ∈ Q, ∀ w ∈ Q, ∀ v ∈ Q, d u v ≤ d u w + d w v := fun u hu w hw v hv =>
    (measureReal_mono (A.tri (A.sub hu) (A.sub hw) (A.sub hv))).trans
      (measureReal_union_le _ _)
  have da : ∀ u ∈ Q, ∀ v ∈ Q, ∀ w ∈ ⟦u, v⟧, d u v = d u w + d w v := fun u hu v hv w hw =>
    by
    have hwQ := A.seg_sub hu hv hw
    obtain ⟨h1, h2⟩ := A.split (A.sub hu) (A.sub hv) hw
    have h3 :=
      measureReal_union_add_inter (μ := ν) (s := ⟦u, w⟧)
        (A.cpt (A.sub hwQ) (A.sub hv)).isClosed.measurableSet
    rw [h1, h2, measureReal_def ν { w }, n2 w] at h3
    simpa [d] using h3
  have dc : ∀ u ∈ Q, ∀ ε > 0, ∀ᶠ u' in 𝓝[Q] u, d u' u < ε := fun u hu ε hε =>
    by
    have h1 :
      Tendsto (fun r => ν (closedBall u r)) (𝓝[>] 0) (𝓝 (ν (⋂ r > 0, closedBall u r))) :=
      tendsto_measure_biInter_gt
        (fun r _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
        (fun i j _ h => closedBall_subset_closedBall h) ⟨1, one_pos, measure_ne_top _ _⟩
    have h2 : (⋂ r > (0 : ℝ), closedBall u r) = { u } :=
      by
      ext w; simp only [mem_iInter, mem_closedBall, mem_singleton_iff]
      exact
        ⟨fun h => dist_le_zero.1 (le_of_forall_gt_imp_ge_of_dense h), fun h r hr => by
          rw [h, dist_self]; exact hr.le⟩
    rw [h2, n2] at h1
    obtain ⟨r, hr, hr0⟩ :=
      ((h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
          self_mem_nhdsWithin).exists
    filter_upwards [A.near hu (closedBall_mem_nhds u hr0)] with u' hu'
    exact
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1
        ((measure_mono hu').trans_lt hr)
  have dcont :
    ∀ {ι : Type} {l : Filter ι} {g h : ι → ℂ} {u v : ℂ},
      u ∈ Q →
        v ∈ Q →
          (∀ᶠ i in l, g i ∈ Q) →
            (∀ᶠ i in l, h i ∈ Q) →
              Tendsto g l (𝓝 u) →
                Tendsto h l (𝓝 v) → Tendsto (fun i => d (g i) (h i)) l (𝓝 (d u v)) :=
    fun {ι l g h u v} hu hv hg hh tg th =>
    by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have t1 :=
      (tendsto_nhdsWithin_iff.2 ⟨tg, hg⟩).eventually (dc u hu (ε / 2) (half_pos hε))
    have t2 :=
      (tendsto_nhdsWithin_iff.2 ⟨th, hh⟩).eventually (dc v hv (ε / 2) (half_pos hε))
    filter_upwards [t1, t2, hg, hh] with i e1 e2 e3 e4
    have a1 := dt _ e3 _ hu _ e4
    have a2 := dt _ hu _ hv _ e4
    have a3 := dt _ hu _ e3 _ hv
    have a4 := dt _ e3 _ e4 _ hv
    rw [dy _ e3 _ hu] at a3
    rw [dy _ e4 _ hv] at a2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have dbtw : ∀ u ∈ Q, ∀ v ∈ Q, ∀ w ∈ Q, d u w + d w v = d u v → w ∈ ⟦u, v⟧ :=
    fun u hu v hv w hw h => by
    have huK := A.sub hu; have hvK := A.sub hv; have hwK := A.sub hw
    obtain ⟨m, hm, hm1, hm2⟩ := A.first hwK huK (A.cpt huK hvK).isClosed (A.left huK hvK)
    have hmQ := A.seg_sub hu hv hm
    have hmK := A.sub hmQ
    have key : ∀ e ∈ Q, e ∈ ⟦u, v⟧ → d w e = d w m + d m e := fun e he he' =>
      by
      refine da w hw e he m ?_
      rw [A.join hwK hmK (A.sub he)]
      · exact Or.inl (A.right hwK hmK)
      · refine
          Subset.antisymm (fun r hr => ?_)
            (singleton_subset_iff.2 ⟨A.right hwK hmK, A.left hmK (A.sub he)⟩)
        rw [← hm2]; exact ⟨hr.1, A.sub' huK hvK hm he' hr.2⟩
    have k1 := key u hu (A.left huK hvK)
    have k2 := key v hv (A.right huK hvK)
    have k3 := da u hu v hv m hm
    rw [dy u hu w hw] at k1
    rw [dy u hu m hmQ] at k1
    have : d w m = 0 := by linarith [dn w m]
    by_contra hcon
    exact (dp w hw m hmQ fun h => hcon (h ▸ hm)).ne' this
  have duni : ∀ u ∈ Q, ∀ v ∈ Q, ∀ w ∈ ⟦u, v⟧, ∀ w' ∈ ⟦u, v⟧, d u w = d u w' → w = w' :=
    by
    have key : ∀ u ∈ Q, ∀ w ∈ Q, ∀ w' ∈ Q, w ∈ ⟦u, w'⟧ → d u w = d u w' → w = w' :=
      fun u hu w hw w' hw' h h' => by
      by_contra hne
      have := da u hu w' hw' w h
      linarith [dp w hw w' hw' hne]
    intro u hu v hv w hw w' hw' h
    have hQ := A.seg_sub hu hv
    rcases A.H.seg_linear A.hJ A.hAF (A.sub hu) (A.sub hv) hw hw' with h1 | h1
    · exact key u hu w (hQ hw) w' (hQ hw') h1 h
    · exact (key u hu w' (hQ hw') w (hQ hw) h1 h.symm).symm
  have ex : ∀ u ∈ Q, ∀ v ∈ Q, ∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ ⟦u, v⟧, d u w = s * d u v :=
    fun u hu v hv s hs =>
    by
    have h1 : ContinuousOn (d u) ⟦u, v⟧ := fun w hw =>
      dcont hu (A.seg_sub hu hv hw) (Eventually.of_forall fun _ => hu)
        (eventually_of_mem self_mem_nhdsWithin fun r hr => A.seg_sub hu hv hr)
        tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h2 :=
      (A.pre (A.sub hu) (A.sub hv)).intermediate_value (A.left (A.sub hu) (A.sub hv))
        (A.right (A.sub hu) (A.sub hv)) h1
    obtain ⟨w, hw, hw'⟩ := h2 (show s * d u v ∈ Icc (d u u) (d u v) by
      rw [ds u hu];
          exact ⟨mul_nonneg hs.1 (dn _ _), mul_le_of_le_one_left (dn _ _) hs.2⟩)
    exact ⟨w, hw, hw'⟩
  choose! c c1 c2 using ex
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine
    ⟨c, ?_, c1, fun u hu v hv => ?_, fun u hu v hv => ?_, fun u hu v hv hne s hs t ht h =>
      ?_⟩
  · rintro ⟨u, v, s⟩ ⟨hu, hv, hs⟩
    have hu : u ∈ Q := hu
    have hv : v ∈ Q := hv
    have hs : s ∈ Icc (0 : ℝ) 1 := hs
    have hev :
      ∀ᶠ q : ℂ × ℂ × ℝ in 𝓝[Q ×ˢ Q ×ˢ Icc 0 1] (u, v, s),
        q.1 ∈ Q ∧ q.2.1 ∈ Q ∧ q.2.2 ∈ Icc (0 : ℝ) 1 :=
      eventually_of_mem self_mem_nhdsWithin fun q hq => hq
    refine
      A.compact.tendsto_nhds_of_unique_mapClusterPt
        (hev.mono fun q hq => A.seg_sub hq.1 hq.2.1 (c1 _ hq.1 _ hq.2.1 _ hq.2.2))
        fun w hw hcl => ?_
    obtain ⟨U, hU, hUw⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have hev' : ∀ᶠ q : ℂ × ℂ × ℝ in U, q.1 ∈ Q ∧ q.2.1 ∈ Q ∧ q.2.2 ∈ Icc (0 : ℝ) 1 := hU hev
    have t0 : Tendsto (fun q : ℂ × ℂ × ℝ => q) U (𝓝 (u, v, s)) :=
      tendsto_id'.2 (hU.trans nhdsWithin_le_nhds)
    have t1 : Tendsto (fun q : ℂ × ℂ × ℝ => q.1) U (𝓝 u) :=
      (continuous_fst.tendsto _).comp t0
    have t2 : Tendsto (fun q : ℂ × ℂ × ℝ => q.2.1) U (𝓝 v) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp t0
    have t3 : Tendsto (fun q : ℂ × ℂ × ℝ => q.2.2) U (𝓝 s) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp t0
    have m1 : ∀ᶠ q : ℂ × ℂ × ℝ in U, q.1 ∈ Q := hev'.mono fun q hq => hq.1
    have m2 : ∀ᶠ q : ℂ × ℂ × ℝ in U, q.2.1 ∈ Q := hev'.mono fun q hq => hq.2.1
    have m3 : ∀ᶠ q : ℂ × ℂ × ℝ in U, c q.1 q.2.1 q.2.2 ∈ Q :=
      hev'.mono fun q hq => A.seg_sub hq.1 hq.2.1 (c1 _ hq.1 _ hq.2.1 _ hq.2.2)
    have e1 : d u w = s * d u v :=
      tendsto_nhds_unique (dcont hu hw m1 m3 t1 hUw)
        ((t3.mul (dcont hu hv m1 m2 t1 t2)).congr'
          (hev'.mono fun q hq => (c2 _ hq.1 _ hq.2.1 _ hq.2.2).symm))
    have e2 : d w v = (1 - s) * d u v :=
      tendsto_nhds_unique (dcont hw hv m3 m2 hUw t2)
        (((tendsto_const_nhds.sub t3).mul (dcont hu hv m1 m2 t1 t2)).congr'
          (hev'.mono fun q hq =>
            by
            have := da _ hq.1 _ hq.2.1 _ (c1 _ hq.1 _ hq.2.1 _ hq.2.2)
            rw [c2 _ hq.1 _ hq.2.1 _ hq.2.2] at this
            linarith))
    exact
      duni u hu v hv w (dbtw u hu v hv w hw (by rw [e1, e2]; ring)) _ (c1 u hu v hv s hs)
        (by rw [e1, c2 u hu v hv s hs])
  · exact
      duni u hu v hv _ (c1 u hu v hv 0 i0) _ (A.left (A.sub hu) (A.sub hv))
        (by rw [c2 u hu v hv 0 i0, ds u hu, zero_mul])
  · exact
      duni u hu v hv _ (c1 u hu v hv 1 i1) _ (A.right (A.sub hu) (A.sub hv))
        (by rw [c2 u hu v hv 1 i1, one_mul])
  · have := c2 u hu v hv s hs
    rw [h, c2 u hu v hv t ht] at this
    exact (mul_right_cancel₀ (dp u hu v hv hne).ne' this).symm

end Fin'

/-! ## 2. Disks on a finite tree -/

/--
A closed set `E` (the disks) and a finite tree in `K`: the components of `E` are convex, and
locally there is only one.
-/
structure Dk (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y E : Set ℂ) : Prop where
  A : Fin' K φ o Y
  cl : IsClosed E
  EK : E ⊆ K
  conv : ∀ u ∈ E, ∀ v ∈ connectedComponentIn E u, seg K φ u v ⊆ E
  loc : ∀ u ∈ E, ∃ O ∈ 𝓝 u, O ∩ E ⊆ connectedComponentIn E u

/-- `x` and `y` are the ends of a subarc of the tree that lies between two disks -/
structure Ed (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y E : Set ℂ) (x y : ℂ) : Prop where
  xQ : x ∈ hull K φ o Y
  yQ : y ∈ hull K φ o Y
  xE : x ∈ E
  yE : y ∈ E
  ne : x ≠ y
  int : ∀ w ∈ seg K φ x y, w ≠ x → w ≠ y → w ∉ E

/-- a component of the tree without the disks -/
def IsX (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y E X : Set ℂ) : Prop :=
  ∃ u ∈ hull K φ o Y \ E, X = connectedComponentIn (hull K φ o Y \ E) u

namespace IsX
variable {E X X' : Set ℂ}
lemma pre (h : IsX K φ o Y E X) : IsPreconnected X := by
  obtain ⟨u, -, rfl⟩ := h; exact isPreconnected_connectedComponentIn
lemma sub (h : IsX K φ o Y E X) : X ⊆ hull K φ o Y \ E := by
  obtain ⟨u, -, rfl⟩ := h; exact connectedComponentIn_subset _ _
lemma nonempty (h : IsX K φ o Y E X) : X.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := h; exact ⟨u, mem_connectedComponentIn hu⟩
lemma eq_comp (h : IsX K φ o Y E X) (hu : u ∈ X) : X = connectedComponentIn (hull K φ o Y \ E)
    u := by
  obtain ⟨v, -, rfl⟩ := h; exact connectedComponentIn_eq hu
lemma eq_of (h : IsX K φ o Y E X) (h' : IsX K φ o Y E X') (hu : u ∈ X) (hu' : u ∈ X') :
    X = X' :=
  (h.eq_comp hu).trans (h'.eq_comp hu').symm
end IsX

namespace Dk
variable {E X X' : Set ℂ} (B : Dk K φ o Y E)
include B

local notation "⟦" x ", " z "⟧" => seg K φ x z
local notation "Q" => hull K φ o Y
local notation "cp" => connectedComponentIn E

lemma seg_cp (hu : u ∈ E) (hv : v ∈ cp u) : ⟦u, v⟧ ⊆ cp u :=
  by
  have hvE := connectedComponentIn_subset _ _ hv
  exact
    (B.A.pre (B.EK hu) (B.EK hvE)).subset_connectedComponentIn
      (B.A.left (B.EK hu) (B.EK hvE)) (B.conv u hu v hv)

lemma mid (hx : x ∈ K) (hy : y ∈ K) (h : x ≠ y) : ∃ w ∈ ⟦x, y⟧, w ≠ x ∧ w ≠ y := by
  obtain ⟨w, h1, h2, h3⟩ := B.A.H.seg_near B.A.hAF hx hy h (dist_pos.2 h.symm)
  exact ⟨w, h1, h2, fun h => h3.ne (by rw [h])⟩

lemma cl_X (hX : IsX K φ o Y E X) : closure X ⊆ Q :=
  closure_minimal (hX.sub.trans sdiff_subset) B.A.compact.isClosed

/-- the half-open arc from a point of `X` to a point of its closure is in `X` -/
lemma half (hX : IsX K φ o Y E X) (hu : u ∈ X) {q : ℂ} (hq : q ∈ closure X)
    (hw : w ∈ ⟦u, q⟧) (hwq : w ≠ q) : w ∈ X :=
  by
  have hqQ := B.cl_X hX hq
  have hXQ := hX.sub.trans sdiff_subset
  have h1 :=
    eventually_nhdsWithin_iff.1
      (B.A.near hqQ
        (isOpen_compl_singleton.mem_nhds (show q ∈ ({ w } : Set ℂ)ᶜ from hwq.symm)))
  obtain ⟨q', h2, h3⟩ := ((mem_closure_iff_frequently.1 hq).and_eventually h1).exists
  rcases B.A.tri (B.A.sub (hXQ hu)) (B.A.sub (hXQ h2)) (B.A.sub hqQ) hw with h | h
  · exact B.A.conv hX.pre hXQ hu h2 h
  · exact absurd rfl (h3 (hXQ h2) h)

/-- the open arc between two points of the closure of `X` is in `X` -/
lemma thru (hX : IsX K φ o Y E X) {q q' : ℂ} (hq : q ∈ closure X) (hq' : q' ∈ closure X)
    (hw : w ∈ ⟦q, q'⟧) (h1 : w ≠ q) (h2 : w ≠ q') : w ∈ X :=
  by
  obtain ⟨u, hu⟩ := hX.nonempty
  have hK := fun {r} (hr : r ∈ closure X) => B.A.sub (B.cl_X hX hr)
  rcases B.A.tri (hK hq) (hK (subset_closure hu)) (hK hq') hw with h | h
  · rw [B.A.symm (hK (subset_closure hu)) (hK hq)] at h; exact B.half hX hu hq h h1
  · exact B.half hX hu hq' h h2

/--
**the closure of a component of the tree without the disks meets each disk in at most one point**
-/
lemma one (hX : IsX K φ o Y E X) {q q' : ℂ} (hq : q ∈ closure X) (hq' : q' ∈ closure X)
    (hE : q ∈ E) (h : q' ∈ cp q) : q = q' :=
  by
  by_contra hne
  obtain ⟨w, h1, h2, h3⟩ := B.mid (B.EK hE) (B.EK (connectedComponentIn_subset _ _ h)) hne
  exact (hX.sub (B.thru hX hq hq' h1 h2 h3)).2 (B.conv q hE q' h h1)

lemma ed (hX : IsX K φ o Y E X) {q q' : ℂ} (hq : q ∈ closure X) (hq' : q' ∈ closure X)
    (hE : q ∈ E) (hE' : q' ∈ E) (h : q ≠ q') : Ed K φ o Y E q q' :=
  ⟨B.cl_X hX hq, B.cl_X hX hq', hE, hE', h, fun _ hw h1 h2 =>
    (hX.sub (B.thru hX hq hq' hw h1 h2)).2⟩

lemma ed_symm (h : Ed K φ o Y E x y) : Ed K φ o Y E y x :=
  ⟨h.yQ, h.xQ, h.yE, h.xE, h.ne.symm, fun w hw h1 h2 =>
    h.int w (by rwa [B.A.symm (B.A.sub h.xQ) (B.A.sub h.yQ)] at hw) h2 h1⟩

lemma ends (h : Ed K φ o Y E x y) : y ∉ cp x := fun hy => by
  obtain ⟨w, h1, h2, h3⟩ := B.mid (B.EK h.xE) (B.EK h.yE) h.ne
  exact h.int w h1 h2 h3 (B.conv x h.xE y hy h1)

lemma ends' (h : Ed K φ o Y E x y) : cp x ≠ cp y := fun e =>
  B.ends h (e ▸ mem_connectedComponentIn h.yE)

lemma left_cl (h : Ed K φ o Y E x y) (hw : w ∈ ⟦x, y⟧) (h1 : w ≠ x) (h2 : w ≠ y) :
    x ∈ closure (connectedComponentIn (Q \ E) w) :=
  by
  have hxK := B.A.sub h.xQ
  have hyK := B.A.sub h.yQ
  have hwK := B.A.segK hxK hyK hw
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨r, r1, r2, r3⟩ := B.A.H.seg_near B.A.hAF hxK hwK h1.symm hε
  refine ⟨r, ?_, by rwa [dist_comm]⟩
  have hrK := B.A.segK hxK hwK r1
  have hsub : ⟦r, w⟧ ⊆ ⟦x, w⟧ := B.A.sub' hxK hwK r1 (B.A.right hxK hwK)
  have hsub' : ⟦x, w⟧ ⊆ ⟦x, y⟧ := B.A.sub' hxK hyK (B.A.left hxK hyK) hw
  refine
    in_comp (B.A.pre hrK hwK) (B.A.right hrK hwK) (B.A.left hrK hwK) fun s hs =>
      ⟨B.A.seg_sub h.xQ h.yQ (hsub' (hsub hs)), ?_⟩
  refine h.int s (hsub' (hsub hs)) (fun e => r2 ?_) fun e => h2 ?_
  · exact B.A.H.seg_antisymm B.A.hJ B.A.hAF hxK hwK r1 (e ▸ hs)
  · refine B.A.H.seg_antisymm B.A.hJ B.A.hAF hyK hxK (by rwa [B.A.symm hxK hyK]) ?_
    rw [B.A.symm hxK hwK]; exact e ▸ hsub hs

lemma ofEd (h : Ed K φ o Y E x y) : ∃ X, IsX K φ o Y E X ∧ x ∈ closure X ∧ y ∈ closure X :=
  by
  obtain ⟨w, h1, h2, h3⟩ := B.mid (B.EK h.xE) (B.EK h.yE) h.ne
  refine
    ⟨_, ⟨w, ⟨B.A.seg_sub h.xQ h.yQ h1, h.int w h1 h2 h3⟩, rfl⟩, B.left_cl h h1 h2 h3,
      B.left_cl (B.ed_symm h) ?_ h3 h2⟩
  rwa [B.A.symm (B.EK h.xE) (B.EK h.yE)]

/-- the arc between two disks is unique -/
lemma bridge {x' y' : ℂ} (h : Ed K φ o Y E x y) (h' : Ed K φ o Y E x' y') (hx : x' ∈ cp x)
    (hy : y' ∈ cp y) : x = x' :=
  by
  have hK := fun {r} (hr : r ∈ Q) => B.A.sub hr
  have s1 := B.conv x h.xE x' hx
  have hy' : y ∈ cp y' := by rw [← connectedComponentIn_eq hy]; exact mem_connectedComponentIn h.yE
  have s2 := B.conv y' h'.yE y hy'
  have hP : IsPreconnected (⟦x, x'⟧ ∪ ⟦x', y'⟧ ∪ ⟦y', y⟧) :=
    ((B.A.pre (hK h.xQ) (hK h'.xQ)).union x' (B.A.right (hK h.xQ) (hK h'.xQ))
          (B.A.left (hK h'.xQ) (hK h'.yQ)) (B.A.pre (hK h'.xQ) (hK h'.yQ))).union
      y' (Or.inr (B.A.right (hK h'.xQ) (hK h'.yQ))) (B.A.left (hK h'.yQ) (hK h.yQ))
      (B.A.pre (hK h'.yQ) (hK h.yQ))
  have hs :=
    B.A.conv hP
      (union_subset (union_subset (B.A.seg_sub h.xQ h'.xQ) (B.A.seg_sub h'.xQ h'.yQ))
        (B.A.seg_sub h'.yQ h.yQ))
      (Or.inl (Or.inl (B.A.left (hK h.xQ) (hK h'.xQ))))
      (Or.inr (B.A.right (hK h'.yQ) (hK h.yQ)))
  have hx' : x ∈ ⟦x', y'⟧ :=
    by
    rw [← (B.A.cpt (hK h'.xQ) (hK h'.yQ)).isClosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨r, r1, r2, r3⟩ :=
      B.A.H.seg_near B.A.hAF (hK h.xQ) (hK h.yQ) h.ne (lt_min hε (dist_pos.2 h.ne.symm))
    have r4 : r ∉ E :=
      h.int r r1 r2 fun e => (r3.trans_le (min_le_right _ _)).ne (by rw [e])
    refine ⟨r, ?_, by rw [dist_comm]; exact r3.trans_le (min_le_left _ _)⟩
    rcases hs r1 with (h1 | h1) | h1
    · exact absurd (s1 h1) r4
    · exact h1
    · exact absurd (s2 h1) r4
  by_contra hne
  by_cases e : x = y'
  · exact B.ends h (e ▸ hy')
  · exact h'.int x hx' hne e h.xE

/-- between two different disks there is an arc outside the disks -/
lemma find (hu : u ∈ Q) (hv : v ∈ Q) (huE : u ∈ E) (hvE : v ∈ E) (h : v ∉ cp u) :
    ∃ x ∈ ⟦u, v⟧, ∃ y ∈ ⟦u, v⟧, Ed K φ o Y E x y :=
  by
  have huK := B.EK huE; have hvK := B.EK hvE
  obtain ⟨m, hm, hmE⟩ : ∃ m ∈ ⟦u, v⟧, m ∉ E :=
    by
    by_contra hcon; push Not at hcon
    exact
      h
        ((B.A.pre huK hvK).subset_connectedComponentIn (B.A.left huK hvK) hcon
          (B.A.right huK hvK))
  have hmK := B.A.segK huK hvK hm
  have hmQ := B.A.seg_sub hu hv hm
  obtain ⟨x, hx, x1, x2⟩ := B.A.first hmK huK B.cl huE
  obtain ⟨y, hy, y1, y2⟩ := B.A.first hmK hvK B.cl hvE
  have x3 := B.A.sub' huK hvK hm (B.A.left huK hvK) x1
  have y3 := B.A.sub' huK hvK hm (B.A.right huK hvK) y1
  obtain ⟨s1, s2⟩ := B.A.split huK hvK hm
  refine
    ⟨x, x3, y, y3, B.A.seg_sub hu hv x3, B.A.seg_sub hu hv y3, hx, hy, fun e => ?_,
      fun w hw h1 h2 hwE => ?_⟩
  · have : x ∈ ⟦u, m⟧ ∩ ⟦m, v⟧ := ⟨by rwa [← B.A.symm huK hmK], e ▸ y1⟩
    rw [s2] at this; exact hmE (this ▸ hx)
  · rcases B.A.tri (B.EK hx) hmK (B.EK hy) hw with h | h
    · rw [B.A.symm hmK (B.EK hx)] at h
      have : w ∈ ⟦m, x⟧ ∩ E := ⟨h, hwE⟩
      rw [x2] at this; exact h1 this
    · have : w ∈ ⟦m, y⟧ ∩ E := ⟨h, hwE⟩
      rw [y2] at this; exact h2 this

/-! ### The graph of the disks -/

variable {V : Type} {G : SimpleGraph V} {j : Set ℂ → V} (hj : Function.Injective j)
  (hG :
    ∀ u v,
      G.Adj u v ↔
        ∃ x y,
          Ed K φ o Y E x y ∧
            u = j (connectedComponentIn E x) ∧ v = j (connectedComponentIn E y))
include hj hG

/-- a walk is carried by a closed connected subset of the tree, which meets no other disks
-/
lemma carry {c d : V} (W : G.Walk c d) :
    ∀ x ∈ Q ∩ E,
      c = j (cp x) →
        ∀ y ∈ Q ∩ E,
          d = j (cp y) →
            ∃ S,
              IsClosed S ∧
                IsPreconnected S ∧
                  S ⊆ Q ∧ x ∈ S ∧ y ∈ S ∧ ∀ w ∈ S ∩ E, j (cp w) ∈ W.support :=
  by
  have base :
    ∀ x ∈ Q ∩ E,
      ∀ y ∈ Q ∩ E,
        cp x = cp y →
          IsClosed ⟦x, y⟧ ∧
            IsPreconnected ⟦x, y⟧ ∧
              ⟦x, y⟧ ⊆ Q ∧ x ∈ ⟦x, y⟧ ∧ y ∈ ⟦x, y⟧ ∧ ∀ w ∈ ⟦x, y⟧, cp w = cp x :=
    fun x hx y hy e => by
    have hxK := B.EK hx.2; have hyK := B.EK hy.2
    exact
      ⟨(B.A.cpt hxK hyK).isClosed, B.A.pre hxK hyK, B.A.seg_sub hx.1 hy.1, B.A.left hxK hyK,
        B.A.right hxK hyK, fun w hw =>
        (connectedComponentIn_eq
            (B.seg_cp hx.2 (e ▸ mem_connectedComponentIn hy.2) hw)).symm⟩
  induction W with
  | nil =>
    intro x hx h1 y hy h2
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base x hx y hy (hj (h1.symm.trans h2))
    exact ⟨_, b1, b2, b3, b4, b5, fun w hw => by rw [b6 w hw.1, ← h1]; simp⟩
  | cons hadj W ih =>
    intro x hx h1 y hy h2
    obtain ⟨e, e', he, h3, h4⟩ := (hG _ _).1 hadj
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base x hx e ⟨he.xQ, he.xE⟩ (hj (h1.symm.trans h3))
    obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := ih e' ⟨he.yQ, he.yE⟩ h4 y hy h2
    have heK := B.EK he.xE; have heK' := B.EK he.yE
    refine
      ⟨⟦x, e⟧ ∪ (⟦e, e'⟧ ∪ S), b1.union ((B.A.cpt heK heK').isClosed.union s1),
        b2.union e b5 (Or.inl (B.A.left heK heK'))
          ((B.A.pre heK heK').union e' (B.A.right heK heK') s4 s2),
        union_subset b3 (union_subset (B.A.seg_sub he.xQ he.yQ) s3), Or.inl b4,
        Or.inr (Or.inr s5), ?_⟩
    rintro w ⟨hw | hw | hw, hwE⟩
    · rw [b6 w hw, ← h1]; simp
    · by_cases w1 : w = e
      · rw [w1, ← h3]; simp
      by_cases w2 : w = e'
      · rw [w2, ← h4]; simp
      exact absurd hwE (he.int w hw w1 w2)
    · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (s6 w ⟨hw, hwE⟩)

/-- the tree property of the blocks -/
lemma sep {X X' : Set ℂ} (hX : IsX K φ o Y E X) (hX' : IsX K φ o Y E X') {q r q' r' : ℂ}
    (hq : q ∈ closure X ∩ E) (hr : r ∈ closure X ∩ E) (hq' : q' ∈ closure X' ∩ E)
    (hr' : r' ∈ closure X' ∩ E) (hv : cp r = cp r') (W : G.Walk (j (cp q)) (j (cp q')))
    (hW : j (cp r) ∉ W.support) : X = X' :=
  by
  have cQ := fun {r} (h : r ∈ closure X) => B.cl_X hX h
  have cQ' := fun {r} (h : r ∈ closure X') => B.cl_X hX' h
  obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ :=
    B.carry hj hG W q ⟨cQ hq.1, hq.2⟩ rfl q' ⟨cQ' hq'.1, hq'.2⟩ rfl
  have hrS : r ∉ S := fun h => hW (s6 r ⟨h, hr.2⟩)
  have hK := fun {r} (hr : r ∈ E) => B.EK hr
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 s1.isOpen_compl r hrS
  obtain ⟨w, w1, w2, w3⟩ :=
    B.A.H.seg_near B.A.hAF (hK hr.2) (hK hq.2) (fun h => hrS (h ▸ s4)) hρ
  have wS : w ∉ S := hρ' w3
  have wX : w ∈ X := B.thru hX hr.1 hq.1 w1 w2 fun h => wS (h ▸ s4)
  have hP : IsPreconnected (S ∪ (⟦q', r'⟧ ∪ ⟦r', r⟧)) :=
    s2.union q' s5 (Or.inl (B.A.left (hK hq'.2) (hK hr'.2)))
      ((B.A.pre (hK hq'.2) (hK hr'.2)).union r' (B.A.right (hK hq'.2) (hK hr'.2))
        (B.A.left (hK hr'.2) (hK hr.2)) (B.A.pre (hK hr'.2) (hK hr.2)))
  have h1 :=
    B.A.conv hP
      (union_subset s3
        (union_subset (B.A.seg_sub (cQ' hq'.1) (cQ' hr'.1))
          (B.A.seg_sub (cQ' hr'.1) (cQ hr.1))))
      (Or.inr (Or.inr (B.A.right (hK hr'.2) (hK hr.2)))) (Or.inl s4) w1
  have wE := (hX.sub wX).2
  rcases h1 with h | h | h
  · exact absurd h wS
  · refine hX.eq_of hX' wX (B.thru hX' hq'.1 hr'.1 h ?_ ?_)
    · rintro rfl; exact wE hq'.2
    · rintro rfl; exact wE hr'.2
  · exact absurd (B.conv r' hr'.2 r (hv ▸ mem_connectedComponentIn hr.2) h) wE

/--
**[Kah06, 4.3, 4.7]**: the graph of the disks is a tree of complete graphs; the blocks are the
components of the tree without the disks.
-/
def blocks : Amp.Blocks.{0, 0} G
    where
  B := { X : Set ℂ // IsX K φ o Y E X }
  verts X := {v | ∃ q ∈ closure X.val ∩ E, v = j (cp q)}
  complete := by
    rintro ⟨X, hX⟩ _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact
      (hG _ _).2 ⟨q, q', B.ed hX hq.1 hq'.1 hq.2 hq'.2 fun h => hne (by rw [h]), rfl, rfl⟩
  cover := by
    intro u v h
    obtain ⟨x, y, h1, rfl, rfl⟩ := (hG _ _).1 h
    obtain ⟨X, hX, h2, h3⟩ := B.ofEd h1
    exact ⟨⟨X, hX⟩, ⟨x, ⟨h2, h1.xE⟩, rfl⟩, ⟨y, ⟨h3, h1.yE⟩, rfl⟩⟩
  edge_unique :=
    by
    rintro u v ⟨X, hX⟩ ⟨X', hX'⟩ hne ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩ ⟨q', hq', e1⟩ ⟨r', hr', e2⟩
    refine
      Subtype.ext
        (B.sep hj hG hX hX' hq hr hq' hr' (hj e2) (SimpleGraph.Walk.nil.copy rfl e1) ?_)
    simpa using hne.symm
  sep :=
    by
    rintro v u u' ⟨X, hX⟩ ⟨X', hX'⟩ ⟨r, hr, rfl⟩ ⟨r', hr', e⟩ ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩ -
      - ⟨W, hW⟩
    exact Subtype.ext (B.sep hj hG hX hX' hq hr hq' hr' (hj e) W hW)

omit hj in
/-- the graph is connected -/
lemma reach : ∀ x ∈ Q ∩ E, ∀ y ∈ Q ∩ E, G.Reachable (j (cp x)) (j (cp y)) := by
  intro x hx y hy
  -- the vertices at a point of the tree
  let R : ℂ → Set V := fun u => {v | (u ∈ E ∧ v = j (cp u)) ∨ (u ∉ E ∧ ∃ q ∈ closure
      (connectedComponentIn (Q \ E) u) ∩ E, v = j (cp q))}
  have hf : ∀ u ∈ Q, u ∉ E → ∀ e ∈ Q ∩ E, ∃ q ∈ ⟦u, e⟧, q ∈ E ∧ q ∈ closure (connectedComponentIn
      (Q \ E) u) := fun u hu huE e he => by
    obtain ⟨q, hq, q1, q2⟩ := B.A.first (B.A.sub hu) (B.EK he.2) B.cl he.2
    have hqQ := B.A.seg_sub hu he.1 q1
    refine ⟨q, q1, hq, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
    have huq : u ≠ q := fun h => huE (h ▸ hq)
    obtain ⟨r, r1, r2, r3⟩ := B.A.H.seg_near B.A.hAF (B.EK hq) (B.A.sub hu) huq.symm hε
    refine ⟨r, ?_, by rwa [dist_comm]⟩
    rw [B.A.symm (B.A.sub hu) (B.EK hq)] at r1
    have hrQ := B.A.seg_sub hu hqQ r1
    refine in_comp (B.A.pre (B.A.sub hu) (B.A.sub hrQ)) (B.A.left (B.A.sub hu) (B.A.sub hrQ))
        (B.A.right (B.A.sub hu) (B.A.sub hrQ)) fun s hs => ⟨B.A.seg_sub hu hrQ hs, fun hsE => ?_⟩
    have h1 : s ∈ ⟦u, q⟧ ∩ E := ⟨B.A.sub' (B.A.sub hu) (B.EK hq) (B.A.left (B.A.sub hu) (B.EK hq))
        r1 hs, hsE⟩
    rw [q2] at h1
    have h2 : q ∈ ⟦u, r⟧ := h1 ▸ hs
    exact r2 (B.A.H.seg_antisymm B.A.hJ B.A.hAF (B.EK hq) (B.A.sub hu) (by rwa [B.A.symm (B.A.sub
        hu) (B.EK hq)]) (by rwa [B.A.symm (B.A.sub hu) (B.A.sub hrQ)]))
  have hne : ∀ u ∈ Q, (R u).Nonempty := fun u hu => by
    by_cases h : u ∈ E
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨q, -, h1, h2⟩ := hf u hu h x hx
      exact ⟨_, Or.inr ⟨h, q, ⟨h2, h1⟩, rfl⟩⟩
  have hX : ∀ u ∈ Q, u ∉ E → IsX K φ o Y E (connectedComponentIn (Q \ E) u) := fun u hu h => ⟨u,
      ⟨hu, h⟩, rfl⟩
  have adj : ∀ {X}, IsX K φ o Y E X → ∀ q ∈ closure X ∩ E, ∀ q' ∈ closure X ∩ E, G.Reachable (j
      (cp q)) (j (cp q')) := fun hX q hq q' hq' => by
    by_cases h : q = q'
    · rw [h]
    · exact ((hG _ _).2 ⟨q, q', B.ed hX hq.1 hq'.1 hq.2 hq'.2 h, rfl, rfl⟩).reachable
  have key : ∀ u ∈ Q, ∀ᶠ u' in 𝓝[Q] u, ∀ v ∈ R u, ∀ v' ∈ R u', G.Reachable v v' := fun u hu => by
    by_cases h : u ∈ E
    · obtain ⟨O, hO, hO'⟩ := B.loc u h
      filter_upwards [B.A.near hu hO, self_mem_nhdsWithin] with u' h1 hu' v hv v' hv'
      obtain ⟨-, rfl⟩ | ⟨h2, -⟩ := hv
      swap; · exact absurd h h2
      obtain ⟨h2, rfl⟩ | ⟨h2, q', hq', rfl⟩ := hv'
      · rw [connectedComponentIn_eq (hO' ⟨h1 (B.A.left (B.A.sub hu') (B.A.sub hu)), h2⟩)]
      · obtain ⟨q, q1, q2, q3⟩ := hf u' hu' h2 u ⟨hu, h⟩
        rw [connectedComponentIn_eq (hO' ⟨h1 q1, q2⟩)]
        exact adj (hX u' hu' h2) q ⟨q3, q2⟩ q' hq'
    · filter_upwards [B.A.near hu (B.cl.isOpen_compl.mem_nhds h), self_mem_nhdsWithin]
        with u' h1 hu' v hv v' hv'
      obtain ⟨h2, -⟩ | ⟨-, q, hq, rfl⟩ := hv
      · exact absurd h2 h
      have hK := B.A.sub hu; have hK' := B.A.sub hu'
      have h3 : u ∈ connectedComponentIn (Q \ E) u' := in_comp (B.A.pre hK' hK) (B.A.left hK' hK)
          (B.A.right hK' hK) fun s hs => ⟨B.A.seg_sub hu' hu hs, h1 hs⟩
      obtain ⟨h2, -⟩ | ⟨-, q', hq', rfl⟩ := hv'
      · exact absurd h2 (h1 (B.A.left hK' hK))
      rw [connectedComponentIn_eq h3] at hq'
      exact adj (hX u hu h) q hq q' hq'
  refine B.A.conn.induction₂' (fun u u' => ∀ v ∈ R u, ∀ v' ∈ R u', G.Reachable v v')
      (fun u hu => ?_) (fun a b c _ hb _ h1 h2 v hv v' hv' => ?_) hx.1 hy.1 _ (Or.inl ⟨hx.2, rfl⟩)
      _ (Or.inl ⟨hy.2, rfl⟩)
  · filter_upwards [key u hu] with u' h
    exact ⟨h, fun v hv v' hv' => (h v' hv' v hv).symm⟩
  · obtain ⟨m, hm⟩ := hne b hb
    exact (h1 v hv m hm).trans (h2 m hm v' hv')

/--
A walk passes through all disks on the arc between its ends: the count of [Jas26a, A.5, "The
distances (2.2)", Step 3].
-/
lemma dist_le (hx : x ∈ Q ∩ E) (hy : y ∈ Q ∩ E) (hxy : cp x ≠ cp y) (s : Finset (Set ℂ))
    (hs : ∀ C ∈ s, C ≠ cp x ∧ C ≠ cp y ∧ ∃ w ∈ ⟦x, y⟧, w ∈ E ∧ C = cp w) :
    s.card + 1 ≤ G.dist (j (cp x)) (j (cp y)) := by
  classical
  obtain ⟨W, hW⟩ := (B.reach hG x hx y hy).exists_walk_length_eq_dist
  obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := B.carry hj hG W x hx rfl y hy rfl
  have h1 := B.A.conv s2 s3 s4 s5
  have h2 : (insert (cp x) (insert (cp y) s)).image j ⊆ W.support.toFinset :=
    by
    intro v hv
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hv
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.1 hC with rfl | hC
    · simp
    rcases Finset.mem_insert.1 hC with rfl | hC
    · simp
    obtain ⟨-, -, w, w1, w2, rfl⟩ := hs C hC
    exact s6 w ⟨h1 w1, w2⟩
  have h3 := (Finset.card_le_card h2).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hj, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, SimpleGraph.Walk.length_support, hW] at h3
  · omega
  · exact fun h => (hs _ h).2.1 rfl
  · rw [Finset.mem_insert]; rintro (h | h)
    · exact hxy h
    · exact (hs _ h).1 rfl

end Dk
end MLC.KahnTree

/-! ## 3. The model: disks and trees of level `l` -/

namespace MLC.KahnTree
open MLC.Prim
open MLC.Thurston (z)
open MLC.Height (basin)
open MLC.AlignM (DD DT BB UU tree)

section Mod
variable {a : ℂ} {p : ℕ} {φ : Set ℂ → ℂ → ℂ} {V W : Set ℂ} {u v w x y : ℂ}

/-- the postcritical set -/
def PO (a : ℂ) : Set ℂ := range (z a)

/-- the vertices of the tree of level `l` -/
def YY (a : ℂ) (l : ℕ) : Set ℂ := (f a)^[l] ⁻¹' PO a

/-- the tree of level `l` without the disks: the union of the arcs `[0, y]`, `P^l(y) ∈ O` -/
def QQ (a : ℂ) (φ : Set ℂ → ℂ → ℂ) (l : ℕ) : Set ℂ := hull (fill a) φ 0 (YY a l)

lemma fill_iter' (n : ℕ) : (f a)^[n] w ∈ fill a ↔ w ∈ fill a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', fill_iff, ih]

lemma PO_fin (M : Model a p φ) : (PO a).Finite := by
  refine ((finite_Iio p).image (z a)).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i % p, Nat.mod_lt _ M.pos, z_mod M.per i⟩

lemma YY_zero (l : ℕ) : (0 : ℂ) ∈ YY a l := ⟨l, rfl⟩
lemma YY_one (l : ℕ) : a ∈ YY a l := ⟨l + 1, by simp [z, Function.iterate_succ_apply, f]⟩

lemma YY_sub (M : Model a p φ) (l : ℕ) : YY a l ⊆ fill a := by
  rintro w ⟨i, hi⟩
  exact (fill_iter' l).1 (hi ▸ M.z_fill i)

/-- the tree of level `l` is a finite tree -/
lemma finA (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) (l : ℕ) :
    Fin' (fill a) φ 0 (YY a l) :=
  ⟨M.cont, hJ, hAF, M.z_fill 0, YY_zero l, YY_sub M l,
    (AlignM.double_f a).finite_pre (PO_fin M) l⟩

/-! ### The disks are closures of Fatou components -/

lemma basin_eq (M : Model a p φ) {i : ℕ} (_hi : i < p) : basin a p i = closure (U a i) :=
  by
  have hBf : ∀ {k w}, w ∈ BB a p k → w ∈ fill a := fun {k w} hw =>
    by
    obtain ⟨ε, hε, h⟩ := super_attr M.pos M.per k
    have hw : Tendsto (fun n => (f a)^[p * n] w) atTop (𝓝 (z a k)) := hw
    obtain ⟨n, hn⟩ := (hw.eventually (ball_mem_nhds _ hε)).exists
    exact (fill_iter' _).1 (h _ hn).1
  have hBo : ∀ k, IsOpen (BB a p k) := fun k =>
    by
    obtain ⟨ε, hε, h⟩ := super_attr M.pos M.per k
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hw : Tendsto (fun n => (f a)^[p * n] w) atTop (𝓝 (z a k)) := hw
    obtain ⟨n, hn⟩ := (hw.eventually (ball_mem_nhds _ hε)).exists
    filter_upwards [(isOpen_ball.preimage (fit_cont a (p * n))).mem_nhds hn] with v hv
    have h1 := (h _ hv).2
    refine
      (tendsto_add_atTop_iff_nat (f := fun n => (f a)^[p * n] v) n).1 (h1.congr fun m => ?_)
    rw [← Function.iterate_add_apply]; congr 1; ring
  have hc := U_comp M.pos M.per i
  rw [AlignM.basin_eq']
  congr 1
  refine Subset.antisymm ?_ ?_
  · refine
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (AlignM.cen_mem M.per i)) ?_
    exact (connectedComponentIn_subset _ _).trans (interior_maximal (fun w => hBf) (hBo i))
  · refine hc.conn.subset_connectedComponentIn (z_mem_U M.pos M.per i) ?_
    refine
      hc.conn.subset_left_of_subset_union (v := ⋃ k ∈ {k | z a k ≠ z a i}, BB a p k) (hBo i)
        (isOpen_biUnion fun k _ => hBo k) ?_ ?_
        ⟨z a i, z_mem_U M.pos M.per i, AlignM.cen_mem M.per i⟩
    · refine
        disjoint_iUnion₂_right.2 fun k hk =>
          disjoint_left.2 fun w hw hw' =>
            hk (tendsto_nhds_unique (f := fun n => (f a)^[p * n] w) hw' hw)
    · intro w hw
      obtain ⟨k, hk⟩ := M.attr w (hc.sub_int hw)
      have hk : w ∈ BB a p k := hk.congr fun n => by rw [mul_comm]
      by_cases h : z a k = z a i
      · left; have hk' : Tendsto (fun n => (f a)^[p * n] w) atTop (𝓝 (z a k)) := hk
        rw [h] at hk'; exact hk'
      · exact Or.inr (mem_iUnion₂.2 ⟨k, h, hk⟩)

lemma U_mod (M : Model a p φ) (i : ℕ) : U a (i % p) = U a i := by unfold U; rw [z_mod M.per]

/-- the Fatou components of level `l` -/
def Fm (a : ℂ) (l : ℕ) (V : Set ℂ) : Prop := Comp (fill a) V ∧ ∃ i, (f a)^[l] '' V = U a i

lemma U_im (M : Model a p φ) (i : ℕ) : f a '' U a i = U a (i + 1) :=
  ((U_comp M.pos M.per _).image M.cont.compact).eq_of (U_comp M.pos M.per _)
    ⟨z a (i + 1), ⟨z a i, z_mem_U M.pos M.per _, (Function.iterate_succ_apply' _ _ _).symm⟩,
      z_mem_U M.pos M.per _⟩

lemma Fm_step (M : Model a p φ) {l : ℕ} (h : Fm a (l + 1) V) : Fm a l (f a '' V) :=
  ⟨h.1.image M.cont.compact, by obtain ⟨i, hi⟩ := h.2; exact ⟨i, by rw [← hi,
      Function.iterate_succ, image_comp]⟩⟩

lemma Fm_mono (M : Model a p φ) {l : ℕ} (h : Fm a l V) (m : ℕ) : Fm a (l + m) V :=
  by
  refine ⟨h.1, ?_⟩
  induction m with
  | zero => exact h.2
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, by rw [← add_assoc, Function.iterate_succ', image_comp, hi, U_im M]⟩
lemma f_cl (M : Model a p φ) (hV : Comp (fill a) V) :
    f a '' closure V = closure (f a '' V) :=
  Subset.antisymm (image_closure_subset_closure_image (f_cont a))
    (closure_minimal (image_mono subset_closure)
      ((M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV)).image
          (f_cont a)).isClosed)

lemma pull (M : Model a p φ) (hW : Comp (fill a) W) (hw : f a w ∈ closure W) :
    ∃ V, Comp (fill a) V ∧ f a '' V = W ∧ w ∈ closure V :=
  by
  obtain ⟨q, hq⟩ := hW.nonempty
  obtain ⟨v, rfl⟩ := f_surj a q
  have hvi := int_iff.1 (hW.sub_int hq)
  have hV : Comp (fill a) (connectedComponentIn (interior (fill a)) v) := ⟨v, hvi, rfl⟩
  have hvV := mem_connectedComponentIn hvi
  set V := connectedComponentIn (interior (fill a)) v
  have e1 : f a '' V = W := (hV.image M.cont.compact).eq_of hW ⟨_, ⟨v, hvV, rfl⟩, hq⟩
  have e2 : f a '' ((fun w => -w) '' V) = W := by
    rw [← e1, ← image_comp]
    exact image_congr fun u _ => f_neg a u
  rw [← e1, ← f_cl M hV] at hw
  obtain ⟨u, hu, h⟩ := hw
  rcases f_eq h with h | h
  · exact ⟨V, hV, e1, h ▸ hu⟩
  · refine ⟨_, hV.neg, e2, image_closure_subset_closure_image continuous_neg ⟨u, hu, ?_⟩⟩
    simp [h]

/-- `P^{-l}(D)` is the union of the closures of the Fatou components of level `l` -/
lemma mem_DT [NeZero p] (M : Model a p φ) {l : ℕ} :
    w ∈ DT a p l ↔ ∃ V, Fm a l V ∧ w ∈ closure V := by
  induction l generalizing w with
  |
    zero =>
    simp only [DT, Surf.Tn, Function.iterate_zero, preimage_id_eq, id, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have hi : w ∈ basin a p i.val := hi
      rw [basin_eq M i.val_lt] at hi
      exact ⟨_, ⟨U_comp M.pos M.per _, i.val, by simp⟩, hi⟩
    · rintro ⟨V, ⟨-, i, hi⟩, h⟩
      refine ⟨(i : ZMod p), ?_⟩
      change w ∈ basin a p (i : ZMod p).val
      rw [basin_eq M (ZMod.val_lt _), ZMod.val_natCast, U_mod M, ← hi]; simpa using h
  | succ l ih =>
    rw [DT, Surf.mem_Tn_succ, ih]; constructor
    · rintro ⟨W, hW, hw⟩
      obtain ⟨V, h1, h2, h3⟩ := pull M hW.1 hw
      obtain ⟨i, hi⟩ := hW.2
      exact ⟨V, ⟨h1, i, by rw [Function.iterate_succ, image_comp, h2, hi]⟩, h3⟩
    · rintro ⟨V, hV, hw⟩
      exact ⟨_, Fm_step M hV, image_closure_subset_closure_image (f_cont a) ⟨w, hw, rfl⟩⟩

/-- the disks of level `l` are pairwise disjoint -/
lemma Fm_disj (M : Model a p φ) (Mo : Height.Model a p) {l : ℕ} (hV : Fm a l V)
    (hW : Fm a l W) (h1 : w ∈ closure V) (h2 : w ∈ closure W) : V = W := by
  induction l generalizing V W w with
  | zero =>
    obtain ⟨-, i, hi⟩ := hV
    obtain ⟨-, k, hk⟩ := hW
    simp only [Function.iterate_zero, image_id_eq, id] at hi hk
    rw [hi, ← U_mod M i] at h1 ⊢
    rw [hk, ← U_mod M k] at h2 ⊢
    by_contra hne
    have :=
      Mo.disj (i % p) (Nat.mod_lt _ M.pos) (k % p) (Nat.mod_lt _ M.pos) fun h =>
        hne (by rw [h])
    rw [basin_eq M (Nat.mod_lt _ M.pos), basin_eq M (Nat.mod_lt _ M.pos)] at this
    exact disjoint_left.1 this h1 h2
  | succ l
    ih =>
    have e :=
      ih (Fm_step M hV) (Fm_step M hW)
        (image_closure_subset_closure_image (f_cont a) ⟨w, h1, rfl⟩)
        (image_closure_subset_closure_image (f_cont a) ⟨w, h2, rfl⟩)
    obtain ⟨v, hv⟩ := hV.1.nonempty
    obtain ⟨v', hv', hvv⟩ : f a v ∈ f a '' W := e ▸ ⟨v, hv, rfl⟩
    rcases f_eq hvv with h | h
    · exact hV.1.eq_of hW.1 ⟨v, hv, h ▸ hv'⟩
    have eW : W = (fun w => -w) '' V := hW.1.eq_of hV.1.neg ⟨v', hv', v, hv, by simp [h]⟩
    by_contra hne
    have n1 : -w ∈ closure W := by rw [eW]; exact
      image_closure_subset_closure_image continuous_neg ⟨w, h1, rfl⟩
    have eV : V = (fun w => -w) '' W := by rw [eW, ← image_comp]; simp
    have n2 : -w ∈ closure V := by
      rw [eV]
      exact image_closure_subset_closure_image continuous_neg ⟨w, h2, rfl⟩
    have h0 : w = -w := M.cont.cl_inter hV.1 hW.1 hne ⟨h1, h2⟩ ⟨n2, n1⟩
    have h0 : w = 0 := by linear_combination (1 / 2 : ℂ) * h0
    have hi : (0 : ℂ) ∈ interior (fill a) := z_int M.pos M.per 0
    exact
      hne (hV.1.eq_of hW.1 ⟨0, hV.1.mem_of_int (h0 ▸ h1) hi, hW.1.mem_of_int (h0 ▸ h2) hi⟩)

lemma Fm_fin (M : Model a p φ) (l : ℕ) : {V | Fm a l V}.Finite :=
  by
  refine
    (((AlignM.double_f a).finite_pre (PO_fin M) l).image fun w =>
          connectedComponentIn (interior (fill a)) w).subset
      ?_
  rintro V ⟨hV, i, hi⟩
  obtain ⟨w, hw, h⟩ : z a i ∈ (f a)^[l] '' V := hi ▸ z_mem_U M.pos M.per i
  exact ⟨w, ⟨i, h.symm⟩, (hV.eq_comp hw).symm⟩

lemma closedE (M : Model a p φ) (P : Set ℂ → Prop) {l : ℕ} :
    IsClosed {w | ∃ V, (Fm a l V ∧ P V) ∧ w ∈ closure V} :=
  by
  have :
    {w | ∃ V, (Fm a l V ∧ P V) ∧ w ∈ closure V} = ⋃ V ∈ {V | Fm a l V ∧ P V}, closure V :=
    by ext w; simp
  rw [this];
  exact
    ((Fm_fin M l).subset
          (fun V h => h.1 : {V | Fm a l V ∧ P V} ⊆ {V | Fm a l V})).isClosed_biUnion
      fun _ _ => isClosed_closure

lemma DT_closed [NeZero p] (M : Model a p φ) (l : ℕ) : IsClosed (DT a p l) := by
  have : DT a p l = {w | ∃ V, (Fm a l V ∧ True) ∧ w ∈ closure V} := by ext w; rw [mem_DT M]; simp
  rw [this]; exact closedE M _

lemma split_DT [NeZero p] (M : Model a p φ) (l : ℕ) (V : Set ℂ) :
    DT a p l ⊆ closure V ∪ {w | ∃ W, (Fm a l W ∧ W ≠ V) ∧ w ∈ closure W} := fun w hw =>
  by
  obtain ⟨W, h1, h2⟩ := (mem_DT M).1 hw
  by_cases h : W = V
  · exact Or.inl (h ▸ h2)
  · exact Or.inr ⟨W, ⟨h1, h⟩, h2⟩

/-- the disk of level `l` that contains a point -/
lemma comp_DT [NeZero p] (M : Model a p φ) (Mo : Height.Model a p) {l : ℕ} (hV : Fm a l V)
    (hw : w ∈ closure V) : connectedComponentIn (DT a p l) w = closure V :=
  by
  have hwE : w ∈ DT a p l := (mem_DT M).2 ⟨V, hV, hw⟩
  refine
    Subset.antisymm ?_
      (hV.1.conn.closure.subset_connectedComponentIn hw fun u hu =>
        (mem_DT M).2 ⟨V, hV, hu⟩)
  refine
    AmpFinal.stay isClosed_closure (closedE M fun W => W ≠ V) (disjoint_left.2 ?_)
      isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (split_DT M l V))
      ⟨w, mem_connectedComponentIn hwE, hw⟩
  rintro u hu ⟨W, ⟨h1, h2⟩, h3⟩
  exact h2 (Fm_disj M Mo h1 hV h3 hu)

/-- an arc between two points of the closure of a Fatou component stays there -/
lemma seg_cl (M : Model a p φ) (hAF : ArcFact) (hV : Comp (fill a) V) (hu : u ∈ closure V)
    (hv : v ∈ closure V) : seg (fill a) φ u v ⊆ closure V :=
  by
  obtain ⟨⟨γ, s, t, hst, hc, hi, e1, e2, e3⟩, h2⟩ :=
    M.cont.seg_spec hAF (M.cont.cl_sub hV hu) (M.cont.cl_sub hV hv)
  rw [← e3]
  rintro _ ⟨r, hr, rfl⟩
  exact
    M.cont.ordConn hV hc hi (fun r hr => h2.1 (e3 ▸ ⟨r, hr, rfl⟩)) (left_mem_Icc.2 hst)
      (right_mem_Icc.2 hst) (e1 ▸ hu) (e2 ▸ hv) hr.1 hr.2

/-- **The disks of level `l` on the tree of level `l`.** -/
lemma dk [NeZero p] (M : Model a p φ) (Mo : Height.Model a p) (hJ : JordanFact)
    (hAF : ArcFact) (l : ℕ) : Dk (fill a) φ 0 (YY a l) (DT a p l)
    where
  A := finA M hJ hAF l
  cl := DT_closed M l
  EK := fun w hw => by obtain ⟨V, h1, h2⟩ := (mem_DT M).1 hw; exact M.cont.cl_sub h1.1 h2
  conv := fun u hu v hv => by
    obtain ⟨V, h1, h2⟩ := (mem_DT M).1 hu
    rw [comp_DT M Mo h1 h2] at hv
    exact fun w hw => (mem_DT M).2 ⟨V, h1, seg_cl M hAF h1.1 h2 hv hw⟩
  loc := fun u hu => by
    obtain ⟨V, h1, h2⟩ := (mem_DT M).1 hu
    refine ⟨_, (closedE M (l := l) fun W => W ≠ V).isOpen_compl.mem_nhds ?_, ?_⟩
    · rintro ⟨W, ⟨h3, h4⟩, h5⟩; exact h4 (Fm_disj M Mo h3 h1 h5 h2)
    · rw [comp_DT M Mo h1 h2]
      rintro w ⟨h3, h4⟩
      exact (split_DT M l V h4).resolve_right h3

lemma DT_mono [NeZero p] (M : Model a p φ) (l m : ℕ) : DT a p l ⊆ DT a p (l + m) := fun w hw => by
  obtain ⟨V, h1, h2⟩ := (mem_DT M).1 hw; exact (mem_DT M).2 ⟨V, Fm_mono M h1 m, h2⟩

/-- the disks of level `l` are disks of all higher levels -/
lemma comp_mono [NeZero p] (M : Model a p φ) (Mo : Height.Model a p) {l : ℕ} (m : ℕ)
    (hw : w ∈ DT a p l) :
    connectedComponentIn (DT a p (l + m)) w = connectedComponentIn (DT a p l) w :=
  by
  obtain ⟨V, h1, h2⟩ := (mem_DT M).1 hw
  rw [comp_DT M Mo h1 h2, comp_DT M Mo (Fm_mono M h1 m) h2]

lemma zero_DT [NeZero p] (M : Model a p φ) (l : ℕ) : (0 : ℂ) ∈ DT a p l :=
  (mem_DT M).2
    ⟨U a 0, by simpa using Fm_mono M (l := 0) ⟨U_comp M.pos M.per 0, 0, by simp⟩ l,
      subset_closure (z_mem_U M.pos M.per 0)⟩

/-! ### The dynamics on the arcs -/

/--
`P^n` maps an arc without interior points in `P^{-l}(D)`, `n ≤ l + 1`, homeomorphically onto an arc
-/
lemma map_seg [NeZero p] (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) {l : ℕ}
    (hx : x ∈ fill a) (hy : y ∈ fill a)
    (h : ∀ w ∈ seg (fill a) φ x y, w ≠ x → w ≠ y → w ∉ DT a p l) {n : ℕ} (hn : n ≤ l + 1) :
    InjOn (f a)^[n] (seg (fill a) φ x y) ∧
      (f a)^[n] '' seg (fill a) φ x y = seg (fill a) φ ((f a)^[n] x) ((f a)^[n] y) :=
  by
  induction n with
  | zero => simp [injOn_id]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ :=
      M.lemma_A_2b hJ hAF (fill_iter hx n) (fill_iter hy n) fun h0 =>
        by
        rw [← h2] at h0
        obtain ⟨w, hw, hw0⟩ := h0
        by_cases w1 : w = x
        · left; rw [← w1, hw0]
        by_cases w2 : w = y
        · right; rw [← w2, hw0]
        refine (h w hw w1 w2 ?_).elim
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ l by omega)
        refine DT_mono M n m ?_
        change (f a)^[n] w ∈ ⋃ i, DD a p i
        rw [hw0]; exact zero_DT M 0
    rw [Function.iterate_succ']
    exact
      ⟨(h3.mono h2.subset).comp h1 (mapsTo_image _ _), by
        rw [image_comp, h2, h4, Function.comp_apply, Function.comp_apply]⟩

lemma neg_seg (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) (hy : y ∈ fill a) :
    (fun w => -w) '' seg (fill a) φ 0 y = seg (fill a) φ 0 (-y) :=
  by
  obtain ⟨h1, h2⟩ := M.cont.seg_spec hAF (M.z_fill 0) hy
  have h3 := h1.image (f := fun w => -w) continuous_neg.continuousOn neg_injective.injOn
  have e : -(z a 0) = 0 := by simp
  rw [e] at h3
  exact (M.cont.seg_eq hJ hAF h3 (M.reg_neg h2)).symm

/-- **the tree of level `l + 1` is the preimage of the tree of level `l`** -/
lemma QQ_succ (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) (l : ℕ) : QQ a φ (l + 1) =
    f a ⁻¹' QQ a φ l := by
  have h0 : (0 : ℂ) ∈ fill a := M.z_fill 0
  have key : ∀ y ∈ YY a (l + 1), f a '' seg (fill a) φ 0 y = seg (fill a) φ a (f a y) :=
      fun y hy => by
    have := (M.lemma_A_2b hJ hAF h0 (YY_sub M _ hy) fun _ => Or.inl rfl).2
    simpa [f] using this
  have A := finA M hJ hAF l
  ext w; constructor
  · intro hw
    obtain ⟨y, hy, h⟩ := mem_hull.1 hw
    refine A.seg_sub (A.Y_sub (YY_one l)) (A.Y_sub (show f a y ∈ YY a l from ?_)) (key y hy ▸ ⟨w,
        h, rfl⟩ : f a w ∈ seg (fill a) φ a (f a y))
    simpa [YY] using hy
  · intro hw
    have hw : f a w ∈ QQ a φ l := hw
    obtain ⟨y, hy, h⟩ := mem_hull.1 hw
    have haK := A.hY (YY_one l)
    have hyK := A.hY hy
    -- `f w` is on `[a, y']` for a vertex `y'`
    obtain ⟨y', hy', h'⟩ : ∃ y' ∈ YY a l, f a w ∈ seg (fill a) φ a y' := by
      rcases A.tri h0 haK hyK h with h1 | h1
      · exact ⟨0, YY_zero l, by rw [A.symm h0 haK]; exact h1⟩
      · exact ⟨y, hy, h1⟩
    obtain ⟨v, rfl⟩ := f_surj a y'
    have hv : v ∈ YY a (l + 1) := by simpa [YY] using hy'
    rw [← key v hv] at h'
    obtain ⟨u, hu, hu'⟩ := h'
    rcases f_eq hu' with e | e
    · exact mem_hull.2 ⟨v, hv, e ▸ hu⟩
    · refine mem_hull.2 ⟨-v, ?_, ?_⟩
      · have : f a (-v) ∈ YY a l := by rw [f_neg]; exact hy'
        simpa [YY] using this
      · rw [← neg_seg M hJ hAF (YY_sub M _ hv)]; exact ⟨u, hu, by simp [e]⟩

lemma QQ_eq (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) (l : ℕ) :
    QQ a φ l = (f a)^[l] ⁻¹' QQ a φ 0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [QQ_succ M hJ hAF, ih, ← preimage_comp, ← Function.iterate_succ]

/-! ### The Hubbard tree -/

/-- **The Hubbard tree is the union of the disks and of the arcs `[0, P^j(0)]`.** -/
lemma tree_eq (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) :
    tree a p φ = (⋃ i, DD a p i) ∪ QQ a φ 0 :=
  by
  have A := finA M hJ hAF 0
  have hz : ∀ i, z a i ∈ YY a 0 := fun i => ⟨i, rfl⟩
  unfold tree; congr 1
  refine
    Subset.antisymm
      (iUnion₂_subset fun i _ =>
        iUnion₂_subset fun j _ => A.seg_sub (A.Y_sub (hz i)) (A.Y_sub (hz j)))
      fun w hw => ?_
  obtain ⟨y, ⟨j, hj⟩, h⟩ := mem_hull.1 hw
  have hj : z a j = y := hj
  refine mem_iUnion₂.2 ⟨0, M.pos, mem_iUnion₂.2 ⟨j % p, Nat.mod_lt _ M.pos, ?_⟩⟩
  rw [z_mod M.per, hj]; exact h

/-- the preimages of the Hubbard tree -/
lemma pre_tree (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) (l : ℕ) :
    (f a)^[l] ⁻¹' tree a p φ = DT a p l ∪ QQ a φ l := by
  rw [tree_eq M hJ hAF, preimage_union, ← QQ_eq M hJ hAF]; rfl

/-! ### Topology of the Hubbard tree -/

lemma YY_mono (l : ℕ) : YY a l ⊆ YY a (l + 1) :=
  by
  rintro w ⟨i, hi⟩
  refine ⟨i + 1, ?_⟩
  change (f a)^[i + 1] 0 = (f a)^[l + 1] w
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact congrArg (f a) hi

lemma QQ_mono (l : ℕ) : QQ a φ l ⊆ QQ a φ (l + 1) := biUnion_subset_biUnion_left (YY_mono l)

lemma DD_eq [NeZero p] (M : Model a p φ) (i : ZMod p) : DD a p i = closure (U a i.val) :=
  basin_eq M i.val_lt

lemma tree_compact [NeZero p] (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) :
    IsCompact (tree a p φ) := by
  rw [tree_eq M hJ hAF]
  refine (isCompact_iUnion fun i => ?_).union (finA M hJ hAF 0).compact
  rw [DD_eq M];
  exact
    M.cont.compact.of_isClosed_subset isClosed_closure
      (M.cont.cl_sub (U_comp M.pos M.per _))

lemma tree_sub [NeZero p] (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) :
    tree a p φ ⊆ fill a := by
  rw [tree_eq M hJ hAF]
  refine union_subset (iUnion_subset fun i => ?_) (finA M hJ hAF 0).sub
  rw [DD_eq M]; exact M.cont.cl_sub (U_comp M.pos M.per _)

lemma z_QQ (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) (i l : ℕ) : z a i ∈ QQ a φ l :=
  (finA M hJ hAF l).Y_sub ⟨l + i, Function.iterate_add_apply _ _ _ _⟩

lemma tree_conn [NeZero p] (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) :
    IsConnected (tree a p φ) := by
  have A := finA M hJ hAF 0
  rw [tree_eq M hJ hAF]
  refine ⟨⟨0, Or.inr A.o_mem⟩, isPreconnected_of_forall 0 ?_⟩
  rintro w (hw | hw)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    have hi' := hi
    rw [DD_eq M] at hi'
    exact
      ⟨closure (U a i.val) ∪ QQ a φ 0,
        union_subset_union_left _ (by rw [← DD_eq M]; exact subset_iUnion _ _),
        Or.inr A.o_mem, Or.inl hi',
        (U_comp M.pos M.per _).conn.closure.union (z a i.val)
          (subset_closure (z_mem_U M.pos M.per _)) (z_QQ M hJ hAF _ _) A.conn⟩
  · exact ⟨_, subset_union_right, A.o_mem, hw, A.conn⟩

lemma tree_sub_pre [NeZero p] (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) :
    tree a p φ ⊆ f a ⁻¹' tree a p φ :=
  by
  have h := pre_tree M hJ hAF 1
  rw [Function.iterate_one] at h
  rw [h, tree_eq M hJ hAF]
  exact union_subset_union (DT_mono M 0 1) (QQ_mono 0)

/-- the Hubbard tree is convex -/
lemma tree_seg [NeZero p] (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) {c c' : ℂ}
    (hc : c ∈ tree a p φ) (hc' : c' ∈ tree a p φ) : seg (fill a) φ c c' ⊆ tree a p φ :=
  by
  have A := finA M hJ hAF 0
  have hK := tree_sub M hJ hAF
  have key : ∀ c ∈ tree a p φ, ∃ i, seg (fill a) φ c (z a i) ⊆ tree a p φ := fun c hc =>
    by
    rw [tree_eq M hJ hAF] at hc ⊢
    rcases hc with hc | hc
    · obtain ⟨V, ⟨hV, i, hi⟩, h⟩ := (mem_DT M (l := 0)).1 hc
      simp only [Function.iterate_zero, image_id_eq, id] at hi
      subst hi
      exact
        ⟨i, fun w hw =>
          Or.inl
            ((mem_DT M (l := 0)).2
              ⟨_, ⟨hV, i, by simp⟩,
                seg_cl M hAF hV h (subset_closure (z_mem_U M.pos M.per i)) hw⟩)⟩
    · exact ⟨0, (A.seg_sub hc A.o_mem).trans subset_union_right⟩
  obtain ⟨i, hi⟩ := key c hc
  obtain ⟨k, hk⟩ := key c' hc'
  intro w hw
  rcases A.tri (hK hc) (M.z_fill i) (hK hc') hw with h | h
  · exact hi h
  rcases A.tri (M.z_fill i) (M.z_fill k) (hK hc') h with h | h
  · rw [tree_eq M hJ hAF];
    exact Or.inr (A.seg_sub (z_QQ M hJ hAF i 0) (z_QQ M hJ hAF k 0) h)
  · rw [A.symm (hK hc') (M.z_fill k)] at h; exact hk h

/-- local connectedness of a subset of the plane -/
def LC (S : Set ℂ) : Prop := ∀ u ∈ S, ∀ O ∈ 𝓝 u, ∃ N ⊆ O ∩ S, IsPreconnected N ∧ u ∈ N ∧ N ∈ 𝓝[S] u

lemma LC.union {S S' : Set ℂ} (h : LC S) (h' : LC S') (hS : IsClosed S)
    (hS' : IsClosed S') : LC (S ∪ S') :=
  by
  intro u hu O hO
  have bot : ∀ {S : Set ℂ}, IsClosed S → u ∉ S → 𝓝[S] u = ⊥ := fun hS h => by
    rwa [← notMem_closure_iff_nhdsWithin_eq_bot, hS.closure_eq]
  rw [nhdsWithin_union]
  by_cases h1 : u ∈ S <;> by_cases h2 : u ∈ S'
  · obtain ⟨N, n1, n2, n3, n4⟩ := h u h1 O hO
    obtain ⟨N', m1, m2, m3, m4⟩ := h' u h2 O hO
    exact
      ⟨N ∪ N',
        union_subset (n1.trans (inter_subset_inter_right _ subset_union_left))
          (m1.trans (inter_subset_inter_right _ subset_union_right)),
        n2.union u n3 m3 m2, Or.inl n3,
        mem_sup.2
          ⟨mem_of_superset n4 subset_union_left, mem_of_superset m4 subset_union_right⟩⟩
  · obtain ⟨N, n1, n2, n3, n4⟩ := h u h1 O hO
    exact
      ⟨N, n1.trans (inter_subset_inter_right _ subset_union_left), n2, n3, by
        rw [bot hS' h2, sup_bot_eq]; exact n4⟩
  · obtain ⟨N, n1, n2, n3, n4⟩ := h' u h2 O hO
    exact
      ⟨N, n1.trans (inter_subset_inter_right _ subset_union_right), n2, n3, by
        rw [bot hS h1, bot_sup_eq]; exact n4⟩
  · exact (hu.elim h1 h2).elim

lemma LC.space {S : Set ℂ} (h : LC S) : LocallyConnectedSpace S :=
  by
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨u, hu⟩ O hO
  obtain ⟨O', hO', hs⟩ := mem_nhds_subtype _ _ _ |>.1 hO
  obtain ⟨N, n1, n2, n3, n4⟩ := h u hu O' hO'
  refine
    ⟨Subtype.val ⁻¹' N, preimage_coe_mem_nhds_subtype.2 n4, ?_, fun w hw => hs (n1 hw).1⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 (n1.trans inter_subset_right)]
  exact n2

lemma Fin'.lc {K : Set ℂ} {φ : Set ℂ → ℂ → ℂ} {o : ℂ} {Y : Set ℂ} (A : Fin' K φ o Y) :
    LC (hull K φ o Y) := by
  intro u hu O hO
  have h1 := A.near hu hO
  refine
    ⟨⋃ u' ∈ {u' ∈ hull K φ o Y | seg K φ u' u ⊆ O}, seg K φ u' u,
      iUnion₂_subset fun u' h => subset_inter h.2 (A.seg_sub h.1 hu), ?_, ?_, ?_⟩
  · refine isPreconnected_of_forall u fun w hw => ?_
    obtain ⟨u', h, hw⟩ := mem_iUnion₂.1 hw
    exact
      ⟨_, subset_biUnion_of_mem (u := fun u' => seg K φ u' u) h,
        A.right (A.sub h.1) (A.sub hu), hw, A.pre (A.sub h.1) (A.sub hu)⟩
  · refine mem_iUnion₂.2 ⟨u, ⟨hu, ?_⟩, A.left (A.sub hu) (A.sub hu)⟩
    rw [A.self (A.sub hu)]; exact singleton_subset_iff.2 (mem_of_mem_nhds hO)
  · filter_upwards [h1, self_mem_nhdsWithin] with u' h2 h3
    exact mem_iUnion₂.2 ⟨u', ⟨h3, h2⟩, A.left (A.sub h3) (A.sub hu)⟩

lemma lc_cl {K : Set ℂ} {φ : Set ℂ → ℂ → ℂ} (H : Cont K φ) (hV : Comp K V) :
    LC (closure V) := by
  intro u hu O hO
  have hc := H.compact.of_isClosed_subset isClosed_closure (H.cl_sub hV)
  obtain ⟨ψ, p1, p2⟩ := exists_inv hc (H.cont V hV) (H.inj V hV)
  rw [H.im V hV] at p1
  have hφ : ∀ w ∈ closure V, φ V w ∈ closedBall (0 : ℂ) 1 := fun w hw =>
    H.im V hV ▸ ⟨w, hw, rfl⟩
  obtain ⟨r, hr, hr'⟩ :=
    Metric.mem_nhdsWithin_iff.1
      ((p1 (φ V u) (hφ u hu)) (show O ∈ 𝓝 (ψ (φ V u)) by rwa [p2 u hu]))
  refine
    ⟨ψ '' (ball (φ V u) r ∩ closedBall 0 1), ?_, ?_,
      ⟨φ V u, ⟨mem_ball_self hr, hφ u hu⟩, p2 u hu⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨hr' hw, ?_⟩
    obtain ⟨v, hv, rfl⟩ : w ∈ φ V '' closure V := by rw [H.im V hV]; exact hw.2
    rwa [p2 v hv]
  · exact
      ((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected.image _
        (p1.mono inter_subset_right)
  · filter_upwards [H.cont V hV u hu (ball_mem_nhds _ hr), self_mem_nhdsWithin] with w h1 h2
    exact ⟨φ V w, ⟨h1, hφ w h2⟩, p2 w h2⟩

/-- the Hubbard tree is locally connected -/
lemma tree_lc [NeZero p] (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) :
    LocallyConnectedSpace (tree a p φ) :=
  by
  refine LC.space ?_
  rw [tree_eq M hJ hAF]
  have hD : ∀ i, IsClosed (DD a p i) := fun i => isClosed_closure
  have h1 : ∀ s : Finset (ZMod p), LC (⋃ i ∈ s, DD a p i) := fun s => by
    classical
      induction s using Finset.induction_on with
    | empty => intro u hu; simp at hu
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact
        LC.union (by rw [DD_eq M]; exact lc_cl M.cont (U_comp M.pos M.per _)) ih (hD i)
          (s.finite_toSet.isClosed_biUnion fun i _ => hD i)
  have h2 := h1 Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at h2
  exact
    h2.union (finA M hJ hAF 0).lc (isClosed_iUnion_of_finite hD)
      (finA M hJ hAF 0).compact.isClosed

/-- the preimages of the Hubbard tree touch each `D_i` from outside in finitely many points
-/
lemma touch_fin [NeZero p] (M : Model a p φ) (Mo : Height.Model a p) (hJ : JordanFact)
    (hAF : ArcFact) (m : ℕ) (i : ZMod p) :
    (closure ((f a)^[m] ⁻¹' tree a p φ \ DD a p i) ∩ DD a p i).Finite :=
  by
  have A := finA M hJ hAF m
  have hV := U_comp M.pos M.per (a := a) i.val
  have hF : Fm a m (U a i.val) := by simpa using Fm_mono M (l := 0) ⟨hV, i.val, by simp⟩ m
  have e :
    (f a)^[m] ⁻¹' tree a p φ \ DD a p i ⊆
      {w | ∃ W, (Fm a m W ∧ W ≠ U a i.val) ∧ w ∈ closure W} ∪
        ⋃ y ∈ YY a m, seg (fill a) φ 0 y \ DD a p i :=
    by
    rw [pre_tree M hJ hAF]
    rintro w ⟨hw | hw, h⟩
    · refine Or.inl ((split_DT M m (U a i.val) hw).resolve_left ?_)
      rwa [← DD_eq M]
    · obtain ⟨y, hy, h'⟩ := mem_hull.1 hw
      exact Or.inr (mem_iUnion₂.2 ⟨y, hy, h', h⟩)
  refine
    Set.Finite.subset (s :=
      ⋃ y ∈ YY a m, closure (seg (fill a) φ 0 y \ DD a p i) ∩ DD a p i)
      (A.fin.biUnion fun y hy => ?_) ?_
  · by_cases hne : ∃ q, q ∈ seg (fill a) φ 0 y ∩ DD a p i
    swap
    · refine Set.finite_empty.subset fun w hw => (hne ⟨w, ?_, hw.2⟩).elim
      rw [← (A.cpt A.ho (A.hY hy)).isClosed.closure_eq];
      exact closure_mono sdiff_subset hw.1
    obtain ⟨q, hq, hqD⟩ := hne
    have h0 := A.ho; have hyK := A.hY hy
    have hqK := A.segK h0 hyK hq
    have hDc : IsClosed (DD a p i) := isClosed_closure
    obtain ⟨q₁, a1, a2, a3⟩ := A.first h0 hqK hDc hqD
    obtain ⟨q₂, b1, b2, b3⟩ := A.first hyK hqK hDc hqD
    have hDK : DD a p i ⊆ fill a := by rw [DD_eq M]; exact M.cont.cl_sub hV
    have h12 : seg (fill a) φ q₁ q₂ ⊆ DD a p i := by
      rw [DD_eq M] at a1 b1 ⊢; exact seg_cl M hAF hV a1 b1
    have hs : seg (fill a) φ 0 y \ DD a p i ⊆ seg (fill a) φ 0 q₁ ∪ seg (fill a) φ y q₂ :=
      by
      rintro w ⟨hw, hwD⟩
      rcases A.tri h0 (hDK a1) hyK hw with h | h
      · exact Or.inl h
      rcases A.tri (hDK a1) (hDK b1) hyK h with h | h
      · exact absurd (h12 h) hwD
      · right; rwa [A.symm hyK (hDK b1)] at h
    refine ((finite_singleton q₂).insert q₁).subset fun w hw => ?_
    rcases
      closure_minimal hs ((A.cpt h0 (hDK a1)).isClosed.union (A.cpt hyK (hDK b1)).isClosed)
        hw.1 with
      h | h
    · left; have : w ∈ seg (fill a) φ 0 q₁ ∩ DD a p i := ⟨h, hw.2⟩
      rw [a3] at this; exact this
    · right; have : w ∈ seg (fill a) φ y q₂ ∩ DD a p i := ⟨h, hw.2⟩
      rw [b3] at this; exact this
  · rintro w ⟨h1, h2⟩
    have h3 := closure_mono e h1
    rw [closure_union, (closedE M _).closure_eq, A.fin.closure_biUnion] at h3
    rcases h3 with ⟨W, ⟨h3, h4⟩, h5⟩ | h3
    · rw [DD_eq M] at h2; exact (h4 (Fm_disj M Mo h3 hF h5 h2)).elim
    · obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 h3
      exact mem_iUnion₂.2 ⟨y, hy, h, h2⟩

end Mod
end MLC.KahnTree
