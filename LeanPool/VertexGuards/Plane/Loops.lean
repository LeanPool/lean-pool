/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Overlap

/-! # Pairwise disjoint simple closed polygons

`σ v` is the corner after `v`. `Loops.left_const`: a function that is constant near every point off
the polygons has one value along the left side of a whole polygon. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

/-- pairwise disjoint simple closed polygons, each with a direction -/
structure Loops (V : Type*) where
  /-- The planar point assigned to each polygon vertex. -/
  p : V → Pt
  /-- the next corner on the same polygon -/
  σ : Equiv.Perm V
  inj : Function.Injective p
  two : ∀ v, σ (σ v) ≠ v
  on : ∀ u v, p u ∈ segment ℝ (p v) (p (σ v)) → u = v ∨ u = σ v
  dis : ∀ u v, u ≠ v → Disjoint (openSegment ℝ (p v) (p (σ v))) (segment ℝ (p u) (p (σ u)))

theorem gmL_spread {q : Pt → Prop} {a b z : Pt} (h : ∀ᶠ y in GmL a b z, q y) :
    ∀ᶠ z' in 𝓝 z, ∀ᶠ y in GmL a b z', q y := by
  obtain ⟨u, hu, t, ht, h1⟩ := mem_inf_iff.1 h
  obtain ⟨U, ho, hz, hU⟩ := mem_nhdsWithin.1 hu
  filter_upwards [ho.mem_nhds hz] with z' hz'
  have h2 : {y | q y} = u ∩ t := h1
  change {y | q y} ∈ GmL a b z'
  rw [h2]
  exact inter_mem (mem_inf_of_left (mem_nhdsWithin.2 ⟨U, ho, hz', hU⟩)) (mem_inf_of_right ht)

/-- if a function has a value beside each point of an edge, it is the same along the whole edge -/
theorem edge_const {α : Type*} {f : Pt → α} {a b : Pt} (hab : a ≠ b)
    (h : ∀ m ∈ openSegment ℝ a b, ∃ r, ∀ᶠ y in GmL a b m, f y = r) :
    ∃ r, ∀ m ∈ openSegment ℝ a b, ∀ᶠ y in GmL a b m, f y = r := by
  choose g hg using h
  let G : openSegment ℝ a b → α := fun z => g z.val z.property
  have n : ∀ m ∈ openSegment ℝ a b, (GmL a b m).NeBot := fun m hm =>
    gmL_neBot hab (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
  have h1 : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨z, hz⟩
    have h2 := gmL_spread (hg z hz)
    have h3 : Tendsto (Subtype.val : openSegment ℝ a b → Pt) (𝓝 ⟨z, hz⟩) (𝓝 z) :=
      continuous_subtypeVal.tendsto _
    filter_upwards [h3.eventually h2] with ⟨w, hw⟩ h4
    have := n w hw
    exact gm_unique (hg w hw) h4
  have : PreconnectedSpace (openSegment ℝ a b) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_openSegment a b).isPreconnected
  have h0 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ openSegment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  refine ⟨G ⟨_, h0⟩, fun z hz => ?_⟩
  rw [← h1.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨_, h0⟩]
  exact hg z hz

theorem isClosed_seg (a b : Pt) : IsClosed (segment ℝ a b) := by
  rw [← convexHull_pair]; exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed

namespace Loops

variable {V : Type*} (O : Loops V)

/-- all points on the polygons -/
def tr : Set Pt := ⋃ v, segment ℝ (O.p v) (O.p (O.σ v))

theorem ne (v : V) : O.σ v ≠ v := fun e => O.two v (by rw [e, e])

theorem pne (v : V) : O.p v ≠ O.p (O.σ v) := fun e => O.ne v (O.inj e.symm)

theorem mem_tr {z : Pt} : z ∈ O.tr ↔ ∃ v, z ∈ segment ℝ (O.p v) (O.p (O.σ v)) := Set.mem_iUnion

variable [Fintype V]

omit [Fintype V] in
theorem isClosed_tr [Finite V] : IsClosed O.tr :=
  isClosed_iUnion_of_finite fun _ => isClosed_seg _ _

omit [Fintype V] in
/-- a neighborhood of `q` that meets only the edges through `q` -/
theorem disc [Finite V] (q : Pt) : ∃ U, IsOpen U ∧ Convex ℝ U ∧ q ∈ U ∧
    ∀ u, ∀ x ∈ U, x ∈ segment ℝ (O.p u) (O.p (O.σ u)) → q ∈ segment ℝ (O.p u) (O.p (O.σ u)) := by
  classical
  have h1 : ∀ᶠ x in 𝓝 q, ∀ u, x ∈ segment ℝ (O.p u) (O.p (O.σ u)) →
      q ∈ segment ℝ (O.p u) (O.p (O.σ u)) := by
    rw [eventually_all]; intro u
    by_cases h2 : q ∈ segment ℝ (O.p u) (O.p (O.σ u))
    · exact Eventually.of_forall fun _ _ => h2
    · filter_upwards [(isClosed_seg _ _).isOpen_compl.eventually_mem h2] with x hx hx'
      exact (hx hx').elim
  obtain ⟨ε, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨Metric.ball q ε, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self he,
    fun u x hx hx' => h2 x hx u hx'⟩

omit [Fintype V] in
/-- beside an inner point of an edge, a function that is constant off the polygons has a value on
each side -/
theorem germ [Finite V] {α : Type*} {f : Pt → α} (hf : LC f O.trᶜ) {v : V} {m : Pt}
    (hm : m ∈ openSegment ℝ (O.p v) (O.p (O.σ v))) :
    (∃ r, ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, f y = r) ∧
      ∃ r, ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, f y = r := by
  classical
  obtain ⟨U, hU, hUc, hmU, hd⟩ := O.disc m
  have h0 : ccw (O.p v) (O.p (O.σ v)) m = 0 := ccw_seg (openSegment_subset_segment _ _ _ hm)
  have key : ∀ a b : Pt, a ≠ b → ccw a b m = 0 → (∀ x ∈ segment ℝ (O.p v) (O.p (O.σ v)), ccw a b x
    = 0) →
      ∃ r, ∀ᶠ y in GmL a b m, f y = r := by
    intro a b hab h0 hx0
    have n := gmL_neBot hab h0.ge
    have h2 : ∀ᶠ y in GmL a b m, y ∈ U ∩ {y | 0 < ccw a b y} :=
      mem_inf_of_left (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hmU)) self_mem_nhdsWithin)
    obtain ⟨r, hr⟩ := LC.on (O := U ∩ {y | 0 < ccw a b y}) (hf.mono (by
      rintro x ⟨hx, hx'⟩ hxt
      obtain ⟨u, hu⟩ := O.mem_tr.1 hxt
      have h3 := hd u x hx hu
      have h4 : u = v := by
        by_contra h5; exact Set.disjoint_left.1 (O.dis u v h5) hm h3
      subst h4
      exact (hx0 x hu).not_gt hx')) (hUc.inter (convex_left a b)).isPreconnected
        (h2.exists.imp fun _ h => h)
    refine ⟨r, ?_⟩
    filter_upwards [h2, hr.filter_mono inf_le_right] with y h3 h4 using h4 h3
  exact ⟨key _ _ (O.pne v) h0 fun x hx => ccw_seg hx,
    key _ _ (O.pne v).symm (by rw [ccw_swap, h0, neg_zero]) fun x hx => by rw [ccw_swap, ccw_seg
      hx, neg_zero]⟩

omit [Fintype V] in
/-- Around a corner on the left: there is a connected set off the polygons that lies beside both
edges at the corner. -/
theorem walk [Finite V] (v : V) : ∃ K : Set Pt, IsPreconnected K ∧ K.Nonempty ∧ K ⊆ O.trᶜ ∧
    (∃ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)), K ∈ 𝓝[{y | 0 < ccw (O.p v) (O.p (O.σ v)) y}] m) ∧
    ∃ m ∈ openSegment ℝ (O.p (O.σ v)) (O.p (O.σ (O.σ v))),
      K ∈ 𝓝[{y | 0 < ccw (O.p (O.σ v)) (O.p (O.σ (O.σ v))) y}] m := by
  classical
  obtain ⟨U, hU, hUc, hqU, hd⟩ := O.disc (O.p (O.σ v))
  -- the edges at the corner
  have hd' : ∀ u, ∀ x ∈ U, x ∈ segment ℝ (O.p u) (O.p (O.σ u)) → u = v ∨ u = O.σ v := by
    intro u x hx hx'
    rcases O.on _ _ (hd u x hx hx') with h | h
    · exact .inr h.symm
    · exact .inl (O.σ.injective h.symm)
  have haq := O.pne v
  have hqb := O.pne (O.σ v)
  have nb1 := O.on (O.σ (O.σ v)) v
  have nb2 := O.on v (O.σ v)
  have n1 : O.σ (O.σ v) ≠ v := O.two v
  have n2 : O.σ (O.σ v) ≠ O.σ v := O.ne _
  have n3 : O.σ v ≠ v := O.ne v
  set a := O.p v with ha
  set q := O.p (O.σ v) with hq
  set b := O.p (O.σ (O.σ v)) with hb
  have cyc1 : ccw q b a = ccw a q b := ccw_rot a q b
  obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := a) (hU.mem_nhds hqU)
  obtain ⟨s', t', hs', ht', hst', hm'⟩ := near_end (b := b) (hU.mem_nhds hqU)
  have hmo : s • q + t • a ∈ openSegment ℝ a q := by
    rw [openSegment_symm]; exact ⟨s, t, hs, ht, hst, rfl⟩
  have hmo' : s' • q + t' • b ∈ openSegment ℝ q b := ⟨s', t', hs', ht', hst', rfl⟩
  have o1 : IsOpen {y | 0 < ccw a q y} := isOpen_lt continuous_const (continuous_ccw _ _)
  have o2 : IsOpen {y | 0 < ccw q b y} := isOpen_lt continuous_const (continuous_ccw _ _)
  rcases lt_or_ge 0 (ccw a q b) with hδ | hδ
  · -- a left turn: the sector is convex
    have h1 : 0 < ccw q b (s • q + t • a) := by
      rw [ccw_combo _ _ _ _ hst, cyc1]; simpa using mul_pos ht hδ
    have h2 : 0 < ccw a q (s' • q + t' • b) := by
      rw [ccw_combo _ _ _ _ hst']; simpa using mul_pos ht' hδ
    have hK : U ∩ ({y | 0 < ccw a q y} ∩ {y | 0 < ccw q b y}) ∈ 𝓝[{y | 0 < ccw a q y}] (s • q + t
      • a) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm)) (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (o2.mem_nhds h1)))
    have n : (GmL a q (s • q + t • a)).NeBot :=
      gmL_neBot haq (ccw_seg (openSegment_subset_segment _ _ _ hmo)).ge
    refine ⟨U ∩ ({y | 0 < ccw a q y} ∩ {y | 0 < ccw q b y}),
      (hUc.inter ((convex_left _ _).inter (convex_left _ _))).isPreconnected, ?_, ?_,
      ⟨_, hmo, hK⟩, ⟨_, hmo', ?_⟩⟩
    · have h3 : ∀ᶠ y in GmL a q (s • q + t • a), y ∈ U ∩ ({y | 0 < ccw a q y} ∩ {y | 0 < ccw q b
        y}) :=
        mem_inf_of_left hK
      exact h3.exists.imp fun _ h => h
    · rintro x ⟨hx, hx1, hx2⟩ hxt
      obtain ⟨u, hu⟩ := O.mem_tr.1 hxt
      rcases hd' u x hx hu with rfl | rfl
      · exact (ccw_seg hu).not_gt hx1
      · exact (ccw_seg hu).not_gt hx2
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm')) (inter_mem
        (mem_nhdsWithin_of_mem_nhds (o1.mem_nhds h2)) self_mem_nhdsWithin)
  · -- a right turn or none: two half disks that meet
    obtain ⟨r, hr1, hr2⟩ : ∃ r, 0 < ccw a q r ∧ 0 < ccw q b r := by
      rcases hδ.lt_or_eq with hδ | hδ
      · refine ⟨q + (q - a) - (b - q), ?_, ?_⟩
        · have : ccw a q (q + (q - a) - (b - q)) = - ccw a q b := by
            simp only [ccw, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
          rw [this]; linarith
        · have : ccw q b (q + (q - a) - (b - q)) = - ccw a q b := by
            simp only [ccw, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
          rw [this]; linarith
      · obtain ⟨r, hr⟩ := ccw_perp haq
        refine ⟨r, hr, ?_⟩
        obtain ⟨α, e⟩ := line_param haq hδ
        have h1 : 1 < α := by
          by_contra h2
          push Not at h2
          rcases h2.lt_or_eq with h2 | h2
          · rcases lt_or_ge 0 α with h3 | h3
            · have := nb1 (by rw [e]; exact ⟨1 - α, α, by linarith, h3.le, by ring, rfl⟩)
              rcases this with h4 | h4
              · exact n1 h4
              · exact n2 h4
            · have h4 : a ∈ segment ℝ q b := by
                have h5 : (1 : ℝ) - α ≠ 0 := by linarith
                refine ⟨-α / (1 - α), 1 / (1 - α), div_nonneg (by linarith) (by linarith),
                  div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
                rw [e]
                have h6 : (1 / (1 - α)) * (1 - α) = 1 := by field_simp
                have h7 : -α / (1 - α) + 1 / (1 - α) * α = 0 := by field_simp; ring
                calc
                  _ = (-α / (1 - α) + 1 / (1 - α) * α) • q + ((1 / (1 - α)) * (1 - α)) • a := by
                    module
                  _ = a := by rw [h6, h7]; simp
              rcases nb2 h4 with h5 | h5
              · exact n3 h5.symm
              · exact n1 h5.symm
          · rw [h2] at e
            exact hqb (by rw [e]; simp)
        have : ccw q b r = (α - 1) * ccw a q r := by
          rw [e]; simp only [ccw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]; ring
        rw [this]; exact mul_pos (by linarith) hr
    obtain ⟨s1, t1, hs1, ht1, hst1, hx⟩ := near_end (b := r) (hU.mem_nhds hqU)
    have hx1 : 0 < ccw a q (s1 • q + t1 • r) := by
      rw [ccw_combo _ _ _ _ hst1]; simpa using mul_pos ht1 hr1
    have hx2 : 0 < ccw q b (s1 • q + t1 • r) := by
      rw [ccw_combo _ _ _ _ hst1]; simpa using mul_pos ht1 hr2
    refine ⟨(U ∩ {y | 0 < ccw a q y}) ∪ (U ∩ {y | 0 < ccw q b y}),
      IsPreconnected.union (s1 • q + t1 • r) ⟨hx, hx1⟩ ⟨hx, hx2⟩ (hUc.inter (convex_left _
        _)).isPreconnected
        (hUc.inter (convex_left _ _)).isPreconnected, ⟨_, .inl ⟨hx, hx1⟩⟩, ?_, ⟨_, hmo, ?_⟩, ⟨_,
          hmo', ?_⟩⟩
    · have c1 : ∀ x ∈ segment ℝ a q, ccw q b x ≤ 0 := by
        rintro x ⟨s, t, hs, ht, hst, e⟩
        rw [← e, ccw_combo _ _ _ _ hst, cyc1]
        simp only [ccw_self_left, mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hs hδ
      have c2 : ∀ x ∈ segment ℝ q b, ccw a q x ≤ 0 := by
        rintro x ⟨s, t, hs, ht, hst, e⟩
        rw [← e, ccw_combo _ _ _ _ hst]
        simp only [ccw_self_right, mul_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos ht hδ
      rintro x (⟨hx, hx1⟩ | ⟨hx, hx1⟩) hxt <;>
      · obtain ⟨u, hu⟩ := O.mem_tr.1 hxt
        rcases hd' u x hx hu with rfl | rfl
        · first | exact (ccw_seg hu).not_gt hx1 | exact (c1 x hu).not_gt hx1
        · first | exact (ccw_seg hu).not_gt hx1 | exact (c2 x hu).not_gt hx1
    · exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm))
        self_mem_nhdsWithin)
        Set.subset_union_left
    · exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm'))
        self_mem_nhdsWithin)
        Set.subset_union_right

omit [Fintype V] in
/-- **A function that is constant off the polygons has one value along the left side of a polygon.**
-/
theorem left_const [Finite V] {α : Type*} {f : Pt → α} (hf : LC f O.trᶜ) :
    ∃ g : V → α, (∀ v, g (O.σ v) = g v) ∧
      ∀ v, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
        ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, f y = g v := by
  classical
  choose g hg using fun v => edge_const (O.pne v) fun m hm => (O.germ hf hm).1
  refine ⟨g, fun v => ?_, hg⟩
  obtain ⟨K, hK, hne, hKt, ⟨m, hm, h1⟩, m', hm', h2⟩ := O.walk v
  obtain ⟨r, hr⟩ := LC.on (hf.mono hKt) hK hne
  have key : ∀ v, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
      K ∈ 𝓝[{y | 0 < ccw (O.p v) (O.p (O.σ v)) y}] m → g v = r := by
    intro v m hm h1
    have n := gmL_neBot (O.pne v) (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
    have h3 : ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, y ∈ K := mem_inf_of_left h1
    refine gm_unique (hg v m hm) ?_
    filter_upwards [h3, hr.filter_mono inf_le_right] with y h4 h5 using h5 h4
  rw [key v m hm h1, key _ m' hm' h2]

end Loops

end VertexGuards
