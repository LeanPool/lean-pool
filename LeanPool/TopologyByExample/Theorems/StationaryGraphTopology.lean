/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.StationaryGraphFrame
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# The topology of an interval-labelled stationary graph

Initial portions of the graph have disjoint clopen refinements of countable covers.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
namespace TopologyByExample.StationaryGraph

variable {ι : Type*} [LinearOrder ι] (F : Frame ι)

/-- A point in the graph. -/
@[ext] structure Graph where
  /-- The ordinal of this point in the selected set of levels. -/
  level : F.levels

/-- Ordinal coordinate. -/
abbrev idx (x : Graph F) : ι := x.level.val

/-- Interval coordinate. -/
abbrev height (x : Graph F) : unitInterval := F.color x.level

/-- A rectangular neighbourhood ending at ordinal coordinate `b`. -/
def box (l b : ι) (V : Set unitInterval) : Set (Graph F) :=
  {y | l < idx F y ∧ idx F y ≤ b ∧ height F y ∈ V}

instance : TopologicalSpace (Graph F) where
  IsOpen U := ∀ x ∈ U, ∃ l < idx F x, ∃ V : Set unitInterval, IsOpen V ∧
    height F x ∈ V ∧ box F l (idx F x) V ⊆ U
  isOpen_univ := fun x _ ↦ by
    obtain ⟨l, hl⟩ := F.below x.level
    exact ⟨l, hl, univ, isOpen_univ, trivial, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x ⟨hx,hy⟩
    obtain ⟨l, hl, A, hA, hxA, hsA⟩ := hU x hx
    obtain ⟨m, hm, B, hB, hxB, hsB⟩ := hV x hy
    refine ⟨max l m, max_lt hl hm, A ∩ B, hA.inter hB, ⟨hxA, hxB⟩, ?_⟩
    rintro y ⟨hy, hy', ha, hb⟩
    exact ⟨hsA ⟨(max_lt_iff.mp hy).1, hy', ha⟩, hsB ⟨(max_lt_iff.mp hy).2, hy', hb⟩⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨l, hl, V, hV, h, hs⟩ := hS U hU x hxU
    exact ⟨l, hl, V, hV, h, hs.trans (subset_sUnion_of_mem hU)⟩

variable {F}

theorem isOpen_box (l b : ι) {V : Set unitInterval} (hV : IsOpen V) :
    IsOpen (box F l b V) := by
  rintro x ⟨hl,hb,hx⟩
  refine ⟨l, hl, V, hV, hx, ?_⟩
  rintro y ⟨hy,hy',hv⟩
  exact ⟨hy, hy'.trans hb, hv⟩

theorem isClopen_initial (b : ι) : IsClopen {x : Graph F | idx F x ≤ b} := by
  constructor
  · apply isOpen_compl_iff.mp
    intro x hx
    refine ⟨b, lt_of_not_ge hx, univ, isOpen_univ, trivial, ?_⟩
    exact fun _ hy ↦ not_le_of_gt hy.1
  · intro x hx
    obtain ⟨l,hl⟩ := F.below x.level
    exact ⟨l,hl,univ,isOpen_univ,trivial,fun _ hy ↦ hy.2.1.trans hx⟩

theorem continuous_height : Continuous (height F) := by
  apply continuous_def.2
  intro U hU x hx
  obtain ⟨l,hl⟩ := F.below x.level
  exact ⟨l,hl,U,hU,hx,fun _ hy ↦ hy.2.2⟩

private theorem idx_injective : Function.Injective (idx F) :=
  fun _ _ h ↦ Graph.ext (Subtype.ext h)

instance : T2Space (Graph F) := by
  apply T2Space.mk
  intro x y h
  have hxy : idx F x ≠ idx F y := fun e ↦ h (idx_injective e)
  rcases lt_or_gt_of_ne hxy with h' | h'
  · let U := {z : Graph F | idx F z ≤ idx F x}
    have hc : IsClopen U := isClopen_initial _
    exact ⟨U,Uᶜ,hc.2,hc.1.isOpen_compl,le_rfl,not_le_of_gt h',disjoint_compl_right⟩
  · let U := {z : Graph F | idx F z ≤ idx F y}
    have hc : IsClopen U := isClopen_initial _
    exact ⟨Uᶜ,U,hc.1.isOpen_compl,hc.2,not_le_of_gt h',le_rfl,disjoint_compl_left⟩

instance [WellFoundedLT ι] : ScatteredSpace (Graph F) := by
  apply scatteredSpace_iff_exists_isolated.2
  intro s hs
  obtain ⟨_, ⟨x,hx,rfl⟩, hmin⟩ := wellFounded_lt.has_min _ (hs.image (idx F))
  refine ⟨x,hx,_,(isClopen_initial (idx F x)).2.mem_nhds le_rfl,?_⟩
  rintro y ⟨hy,hy'⟩
  exact idx_injective (le_antisymm hy (le_of_not_gt (hmin _ ⟨y,hy',rfl⟩)))

/-- A choice of a cover index near every point of an initial portion, locally constant there. -/
private def Selects (b : ι) (U : ℕ → Set (Graph F)) (c : Graph F → ℕ) : Prop :=
  ∀ x, idx F x ≤ b → x ∈ U (c x) ∧ ∃ O : Set (Graph F), IsOpen O ∧ x ∈ O ∧
    ∀ y ∈ O, c y = c x

private theorem select_bounded [WellFoundedLT ι] (b : ι) :
    ∀ (U : ℕ → Set (Graph F)), (∀ n, IsOpen (U n)) →
      (∀ x, idx F x ≤ b → ∃ n, x ∈ U n) → ∃ c, Selects b U c := by
  classical
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro U hU hcover
    obtain ⟨d,hd,hloc⟩ := F.blocks b
    have patch (V : ℕ → Set (Graph F)) (hV : ∀ n, IsOpen (V n))
        (hc : ∀ x, idx F x < b → ∃ n, x ∈ V n) :
        ∃ c : Graph F → ℕ, ∀ x, idx F x < b → x ∈ V (c x) ∧
          ∃ O : Set (Graph F), IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, idx F y < b ∧ c y = c x := by
      have hh (j : ι) (hj : j < b) := ih j hj V hV (fun x hx ↦ hc x (hx.trans_lt hj))
      let lab (j : ι) : Graph F → ℕ := if hj : j < b then (hh j hj).choose else fun _ ↦ 0
      have hlab (j : ι) (hj : j < b) : Selects j V (lab j) := by
        simpa [lab, hj] using (hh j hj).choose_spec
      let c (x : Graph F) := lab (d x.level) x
      refine ⟨c,fun x hx ↦ ?_⟩
      obtain ⟨hb,hb'⟩ := hd x.level hx
      obtain ⟨hv,O,hO,hxO,ho⟩ := hlab _ hb' x hb
      obtain ⟨l,hl,hlo⟩ := hloc x.level hx
      refine ⟨hv,O ∩ box F l (idx F x) univ,hO.inter (isOpen_box _ _ isOpen_univ),
        ⟨hxO,hl,le_rfl,trivial⟩,?_⟩
      rintro y ⟨hyO,hy,hy',_⟩
      exact ⟨hy'.trans_lt hx, by simpa [c,hlo y.level hy hy'] using ho y hyO⟩
    by_cases he : ∃ p : Graph F, idx F p = b
    · obtain ⟨p, rfl⟩ := he
      obtain ⟨i,hpi⟩ := hcover p le_rfl
      obtain ⟨l,hl,V,hV,hpV,hs⟩ := hU i p hpi
      obtain ⟨K,hKn,hK,hKV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hpV)
      let R : Set (Graph F) := {y | idx F y ≤ l} ∪ height F ⁻¹' Kᶜ
      have hR : IsOpen R :=
        (isClopen_initial l).2.union (hK.isOpen_compl.preimage continuous_height)
      let V' (n : ℕ) := if n = i then U n else U n ∩ R
      have ho n : IsOpen (V' n) := by
        by_cases h : n = i
        · simpa only [V',ite_eq_left h] using hU n
        · simpa only [V',ite_eq_right h] using (hU n).inter hR
      have hc (x : Graph F) (hx : idx F x < idx F p) : ∃ n, x ∈ V' n := by
        obtain ⟨n,hn⟩ := hcover x hx.le
        by_cases he : n = i
        · exact ⟨n,by simpa [V',he] using hn⟩
        by_cases h : x ∈ R
        · exact ⟨n,by simp [V',he,hn,h]⟩
        have hlow : l < idx F x := lt_of_not_ge fun e ↦ h (Or.inl e)
        have hk : height F x ∈ K := by by_contra e; exact h (Or.inr e)
        exact ⟨i,by simpa [V'] using hs (show x ∈ box F l _ V from ⟨hlow,hx.le,hKV hk⟩)⟩
      obtain ⟨a,ha⟩ := patch V' ho hc
      let c (x : Graph F) := if idx F x < idx F p then a x else i
      refine ⟨c,fun x hx ↦ ?_⟩
      rcases hx.lt_or_eq with hlt | heq
      · obtain ⟨hv,O,hO,hxO,hh⟩ := ha x hlt
        refine ⟨?_,O,hO,hxO,?_⟩
        · rw [show c x = a x from ite_eq_left hlt]
          by_cases e : a x = i
          · simpa [V',e] using hv
          · exact (show x ∈ U (a x) ∩ R by simpa [V',e] using hv).1
        · intro y hy
          obtain ⟨hy',eq⟩ := hh y hy
          simp only [c, ite_eq_left hy', ite_eq_left hlt, eq]
      · have ex : x = p := idx_injective heq
        subst x
        refine ⟨by simpa [c] using hpi,box F l (idx F p) (interior K),
          isOpen_box _ _ isOpen_interior,⟨hl,le_rfl,mem_interior_iff_mem_nhds.mpr hKn⟩,?_⟩
        rintro y ⟨hy,hy',hyK⟩
        by_cases hlt : idx F y < idx F p
        · have hv := (ha y hlt).1
          have hi : a y = i := by
            by_contra e
            have hr := (show y ∈ U (a y) ∩ R by simpa [V',e] using hv).2
            exact hr.elim (not_le_of_gt hy) (fun h ↦ h (interior_subset hyK))
          simp only [c, ite_eq_left hlt, lt_irrefl, ite_false, hi]
        · simp only [c, ite_eq_right hlt, lt_irrefl, ite_false]
    · obtain ⟨c,hc⟩ := patch U hU (fun x hx ↦ hcover x hx.le)
      refine ⟨c,fun x hx ↦ ?_⟩
      have hlt := hx.lt_of_ne fun eq ↦ he ⟨x,eq⟩
      obtain ⟨hm,O,hO,hxO,ho⟩ := hc x hlt
      exact ⟨hm,O,hO,hxO,fun y hy ↦ (ho y hy).2⟩

/-- A countable cover on a bounded part admits open, disjoint fibres indexed by its members. -/
theorem bounded_refinement [WellFoundedLT ι] (b : ι) (U : ℕ → Set (Graph F))
    (hU : ∀ n, IsOpen (U n)) (h : ∀ x, idx F x ≤ b → ∃ n, x ∈ U n) :
    ∃ c : Graph F → ℕ, (∀ x, idx F x ≤ b → x ∈ U (c x)) ∧
      ∀ n, IsOpen {x | idx F x ≤ b ∧ c x = n} := by
  obtain ⟨c,hc⟩ := select_bounded b U hU h
  refine ⟨c,fun x hx ↦ (hc x hx).1,fun n ↦ isOpen_iff_mem_nhds.2 ?_⟩
  rintro x ⟨hx,rfl⟩
  obtain ⟨_,O,hO,hxO,ho⟩ := hc x hx
  exact Filter.mem_of_superset (inter_mem ((isClopen_initial b).2.mem_nhds hx)
    (hO.mem_nhds hxO)) (fun y hy ↦ ⟨hy.1,ho y hy.2⟩)

/-- A two-member cover of an initial segment has a clopen partition subordinate to it. -/
theorem bounded_pair [WellFoundedLT ι] (b : ι) {U V : Set (Graph F)}
    (hU : IsOpen U) (hV : IsOpen V) (hc : ∀ x, idx F x ≤ b → x ∈ U ∨ x ∈ V) :
    ∃ K : Set (Graph F), IsClopen K ∧ K ⊆ U ∧
      ∀ x, idx F x ≤ b → x ∉ K → x ∈ V := by
  classical
  let A (n : ℕ) := if n = 0 then U else V
  have hA n : IsOpen (A n) := by by_cases hn : n = 0 <;> simp [A,hn,hU,hV]
  obtain ⟨c,hs,ho⟩ := bounded_refinement b A hA (fun x hx ↦ (hc x hx).elim
    (fun h ↦ ⟨0,by simpa [A] using h⟩) (fun h ↦ ⟨1,by simpa [A] using h⟩))
  let K := {x : Graph F | idx F x ≤ b ∧ c x = 0}
  have case0 {x : Graph F} (hx : idx F x ≤ b) (he : c x = 0) : x ∈ U := by
    simpa [A,he] using hs x hx
  refine ⟨K,⟨isOpen_compl_iff.mp ?_, ho 0⟩,fun _ hx ↦ case0 hx.1 hx.2,?_⟩
  · apply isOpen_iff_mem_nhds.2
    intro x hx
    by_cases h : idx F x ≤ b
    · have hn : c x ≠ 0 := fun e ↦ hx ⟨h,e⟩
      exact mem_of_superset ((ho (c x)).mem_nhds ⟨h,rfl⟩) fun y hy hyK ↦
        hn (hy.2.symm.trans hyK.2)
    · exact mem_of_superset ((isClopen_initial (F := F) b).1.isOpen_compl.mem_nhds h)
        fun _ hy hyK ↦ hy hyK.1
  · intro x hx hy
    have hn : c x ≠ 0 := fun e ↦ hy ⟨hx,e⟩
    simpa [A,hn] using hs x hx

instance [WellFoundedLT ι] : ZeroDimensionalSpace (Graph F) := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ IsClopen.isOpen h)
  intro p U hp hU
  obtain ⟨K,hK,hs,hc⟩ := bounded_pair (idx F p) hU isClosed_singleton.isOpen_compl
    (fun x _ ↦ by
      by_cases h : x = p
      · exact Or.inl (h ▸ hp)
      · exact Or.inr h)
  exact ⟨K,hK,by by_contra h; exact hc p le_rfl h rfl,hs⟩

end TopologyByExample.StationaryGraph
