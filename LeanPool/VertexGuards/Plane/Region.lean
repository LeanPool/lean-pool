/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Turned
public import LeanPool.VertexGuards.Plane.Rim

/-! # The region by counting edges

For directed polygons with the region on the left, the signed number of edges below a point is 1 in
the region and 0 outside (`Loops.region_wind`). So the edges of a region have the properties of
`Rim` (`Loops.rim`). -/

@[expose] public section

open Filter Topology

namespace VertexGuards

namespace Loops

variable {V : Type*} [Fintype V] [DecidableEq V] (O : Loops V)

/-- the directed edges that start in `I` -/
def W (I : Finset V) : Finset (V × V) := I.image fun v => (v, O.σ v)

omit [Fintype V] in
theorem mem_W {I : Finset V} {a b : V} : (a, b) ∈ O.W I ↔ a ∈ I ∧ b = O.σ a := by
  simp only [W, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩; exact ⟨hv, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨a, h, rfl, rfl⟩

theorem cyc {I : Finset V} (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) : Cyc (ind (O.W I)) := by
  intro a
  have h1 : ∑ b, ind (O.W I) a b = if a ∈ I then 1 else 0 := by
    simp only [ind, mem_W]
    by_cases h : a ∈ I <;> simp [h]
  have h2 : ∑ b, ind (O.W I) b a = if a ∈ I then 1 else 0 := by
    simp only [ind, mem_W]
    have h3 : ∀ b, (b ∈ I ∧ a = O.σ b) ↔ (b = O.σ.symm a ∧ a ∈ I) := by
      intro b
      constructor
      · rintro ⟨h4, rfl⟩; exact ⟨by simp, (hI b).2 h4⟩
      · rintro ⟨rfl, h4⟩; exact ⟨(hI _).1 (by simpa using h4), by simp⟩
    simp only [h3]
    by_cases h : a ∈ I <;> simp [h]
  rw [h1, h2]

omit [Fintype V] in
theorem net_W {I : Finset V} (v : V) : net (ind (O.W I)) v (O.σ v) = if v ∈ I then 1 else 0 := by
  have h2 : (O.σ v, v) ∉ O.W I := fun h => O.two v (O.mem_W.1 h).2.symm
  have h3 : ((v, O.σ v) ∈ O.W I) ↔ v ∈ I := by rw [mem_W]; simp
  simp only [net, ind, ite_eq_right h2, sub_zero, h3]

omit [Fintype V] in
theorem net_W_mem {I : Finset V} {a b : V} (h : net (ind (O.W I)) a b ≠ 0) :
    (a ∈ I ∧ b = O.σ a) ∨ (b ∈ I ∧ a = O.σ b) := by
  rcases net_ind_ne h with h | h
  · exact .inl (O.mem_W.1 h)
  · exact .inr (O.mem_W.1 h)

omit [Fintype V] in
theorem trace_sub (I : Finset V) : trace O.p (ind (O.W I)) ⊆ O.tr := by
  rintro z ⟨a, b, h1, h2⟩
  rcases O.net_W_mem h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact O.mem_tr.2 ⟨a, h2⟩
  · exact O.mem_tr.2 ⟨b, by rwa [segment_symm]⟩

/-- the number jumps by 1 at the edges in `I` and not at the other edges -/
theorem jump {I : Finset V} (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) {v : V} {m : Pt}
    (hm : m ∈ openSegment ℝ (O.p v) (O.p (O.σ v))) :
    ∃ r, (∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, wind O.p (ind (O.W I)) y = r) ∧
      ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, wind O.p (ind (O.W I)) y = r + if v ∈ I then 1 else 0
        := by
  have := wind_jump O.inj (O.cyc hI) (O.ne v).symm hm (by
    intro a' b' h1 h2 h3 h4
    rcases O.net_W_mem h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · by_cases h5 : a' = v
      · subst h5; exact h2 rfl
      · exact Set.disjoint_left.1 (O.dis _ _ h5) hm h4
    · by_cases h5 : b' = v
      · subst h5; exact h3 rfl
      · rw [segment_symm] at h4
        exact Set.disjoint_left.1 (O.dis _ _ h5) hm h4)
  rwa [net_W] at this

omit [DecidableEq V] [Fintype V] in
theorem off_corners {z : Pt} (hz : z ∉ Set.range O.p) (h : z ∈ O.tr) :
    ∃ v, z ∈ openSegment ℝ (O.p v) (O.p (O.σ v)) := by
  classical
  obtain ⟨v, hv⟩ := O.mem_tr.1 h
  exact ⟨v, mem_openSegment_of_ne_left_right (fun e => hz ⟨v, e⟩) (fun e => hz ⟨_, e⟩) hv⟩

omit [DecidableEq V] in
omit [Fintype V] in
/-- a vertical line to the left of all corners -/
theorem exists_left [Finite V] (p : V → Pt) : ∃ M : ℝ, ∀ v, M < (p v).1 := by
  classical
  obtain ⟨M, hM⟩ := (Set.finite_range fun v => (p v).1).bddBelow
  exact ⟨M - 1, fun v => by linarith [hM ⟨v, rfl⟩]⟩

/-- **The signed number of edges below `x` is 1 for `x` in the region and 0 outside.** -/
theorem region_wind {P : Set Pt} (hf : O.tr = frontier P) (hl : O.LeftOf P) (hc : IsCompact P) :
    ∀ᶠ x in Al, (x ∈ P → wind O.p (ind (O.W Finset.univ)) x = 1) ∧
      (x ∉ P → wind O.p (ind (O.W Finset.univ)) x = 0) := by
  classical
  have hI : ∀ v, O.σ v ∈ (Finset.univ : Finset V) ↔ v ∈ (Finset.univ : Finset V) := by simp
  let d : Pt → ℚ := fun x => wind O.p (ind (O.W Finset.univ)) x - if x ∈ P then 1 else 0
  have hd : LC d (Set.range O.p)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ O.tr
    · obtain ⟨v, hv⟩ := O.off_corners hz hz'
      obtain ⟨r, h1, h2⟩ := O.jump hI hv
      obtain ⟨h3, h4⟩ := hl v z hv
      refine ⟨r, ?_⟩
      rw [gm_split (O.pne v)]
      refine mem_sup.2 ⟨?_, ?_⟩
      · filter_upwards [h2, h3] with y h5 h6
        simp only [d, h5, h6]; simp
      · filter_upwards [h1, h4] with y h5 h6
        simp only [d, h5, h6]; simp
    · obtain ⟨r, h1⟩ := wind_lc O.inj (O.cyc hI) z fun h => hz' (O.trace_sub _ h)
      obtain ⟨A, h2⟩ := lc_mem hf.symm z hz'
      refine ⟨r - if A then 1 else 0, ?_⟩
      filter_upwards [h1, h2] with y h3 h4
      simp only [d, h3, h4]
  -- far to the left, no edge lies below and no point is in the region
  obtain ⟨M, hM⟩ := exists_left O.p
  obtain ⟨M', hM'⟩ := (hc.image continuous_fst).bddBelow
  have hfar : ∀ x : Pt, x.1 < min M M' → d x = 0 := by
    intro x hx
    have h1 : x ∉ P := fun h => by
      have := hM' ⟨x, h, rfl⟩
      linarith [hx.trans_le (min_le_right M M')]
    have h2 : wind O.p (ind (O.W Finset.univ)) x = 0 := wind_far fun a b _ => by
      linarith [hx.trans_le (min_le_left M M'), hM a]
    simp only [d, h2, ite_eq_right h1, sub_zero]
  have ho : IsOpen {x : Pt | x.1 < min M M'} := isOpen_lt continuous_fst continuous_const
  have hne : {x : Pt | x.1 < min M M'}.Nonempty := ⟨(min M M' - 1, 0), by
    change min M M' - 1 < min M M'; linarith⟩
  have hsub : {x : Pt | x.1 < min M M'} ⊆ (Set.range O.p)ᶜ := by
    rintro x hx ⟨v, rfl⟩
    have hx : (O.p v).1 < min M M' := hx
    linarith [hM v, min_le_left M M']
  obtain ⟨r, hr⟩ := LC.on hd (conn_compl (Set.finite_range O.p)) (hne.mono hsub)
  obtain ⟨y, hy, hy'⟩ := exists_gm ho hne hr
  have h0 : r = 0 := by rw [← hy' (hsub hy), hfar y hy]
  have h3 : ∀ᶠ y in Al, ∀ z ∈ Set.range O.p, y ≠ z :=
    (eventually_countable_ball (Set.finite_range O.p).countable).2 fun z _ => ae_ne z
  filter_upwards [hr, h3] with x h1 h2
  have h4 : d x = 0 := by rw [h1 fun h => h2 x h rfl, h0]
  simp only [d] at h4
  constructor
  · intro h5; rw [ite_eq_left h5] at h4; linarith
  · intro h5; rw [ite_eq_right h5] at h4; linarith

/-- directed polygons for which this number is 0 or 1 have the properties of `Rim` -/
theorem rim (h01 : ∀ᶠ x in Al, wind O.p (ind (O.W Finset.univ)) x = 0 ∨
    wind O.p (ind (O.W Finset.univ)) x = 1) : Rim O.p (O.W Finset.univ) where
  inj := O.inj
  asym a b h1 h2 := by
    obtain ⟨_, rfl⟩ := O.mem_W.1 h1
    exact O.two a (O.mem_W.1 h2).2.symm
  cyc := O.cyc (by simp)
  thin a b c h1 h2 := by
    obtain ⟨_, rfl⟩ := O.mem_W.1 h1
    rcases O.on _ _ (openSegment_subset_segment _ _ _ h2) with rfl | rfl
    · exact O.pne _ (left_mem_openSegment_iff.1 h2)
    · exact O.pne _ (right_mem_openSegment_iff.1 h2)
  dis := by
    rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 hne
    obtain ⟨_, rfl⟩ := O.mem_W.1 h1
    obtain ⟨_, rfl⟩ := O.mem_W.1 h2
    have h3 : c ≠ a := by rintro rfl; exact hne rfl
    exact (O.dis c a h3).mono_right (openSegment_subset_segment _ _ _)
  val := h01
  dead c h := (h (O.σ c) (O.mem_W.2 ⟨Finset.mem_univ _, rfl⟩)).elim

end Loops

end VertexGuards
