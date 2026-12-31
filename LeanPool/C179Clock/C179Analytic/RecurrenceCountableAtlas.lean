/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.RecurrenceRegularChart

/-! # Recurrence Countable Atlas

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.RecurrenceCountableAtlas
open Set Module Filter Topology RecurrenceRegularJet RecurrenceRegularChart

/-- Real coordinate vectors indexed by `Fin n`. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

/-- Countably many analytic parametrizations from open Euclidean sets,
with exact union, not just a cover by larger sets. -/
@[expose] def Covered {d : ℕ} (N : ℕ) (S : Set (Coord d)) : Prop :=
  ∃ A : Set (Set (Coord d)), A.Countable ∧
    (∀ T ∈ A, ∃ m ≤ N, ∃ (W : Set (Coord m)) (φ : Coord m → Coord d),
      IsOpen W ∧ AnalyticOnNhd ℝ φ W ∧ φ '' W = T) ∧ ⋃₀ A = S

private theorem covered_open {d} {V : Set (Coord d)} (h : IsOpen V) : Covered d V := by
  refine ⟨{V}, countable_singleton _, ?_, sUnion_singleton _⟩
  intro T hT
  have hTV : T = V := mem_singleton_iff.mp hT
  subst T
  exact ⟨d,le_rfl,V,fun y => y,h,analyticOnNhd_id,image_id' V⟩

private theorem covered_iUnion {d N} {I : Type*} [Countable I] (V : I → Set (Coord d))
    (h : ∀ i, Covered N (V i)) : Covered N (⋃ i, V i) := by
  classical
  choose A hc hr he using h
  refine ⟨⋃ i, A i, countable_iUnion hc, ?_, ?_⟩
  · intro T hT
    obtain ⟨i,hi⟩ := mem_iUnion.mp hT
    exact hr i T hi
  · ext x
    constructor
    · rintro ⟨T,ht,hx⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨i, he i ▸ (show x ∈ ⋃₀ A i from ⟨T,hi,hx⟩)⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [← he i] at hi
      obtain ⟨T,hT,hxT⟩ := hi
      exact ⟨T,mem_iUnion.mpr ⟨i,hT⟩,hxT⟩

private theorem covered_union {d N} {S T : Set (Coord d)}
    (hs : Covered N S) (ht : Covered N T) : Covered N (S ∪ T) := by
  obtain ⟨A, hA, hrepA,rfl⟩ := hs
  obtain ⟨B, hB, hrepB,rfl⟩ := ht
  refine ⟨A ∪ B,hA.union hB,?_,sUnion_union A B⟩
  intro t h
  exact h.elim (hrepA t) (hrepB t)

private theorem covered_image {m d N} {S W : Set (Coord m)} {φ : Coord m → Coord d}
    (hm : m ≤ N) (hS : Covered m S) (hSW : S ⊆ W) (hφ : AnalyticOnNhd ℝ φ W) :
    Covered N (φ '' S) := by
  obtain ⟨A,hA,hrep,rfl⟩ := hS
  refine ⟨Set.image φ '' A,hA.image _,?_,image_sUnion.symm⟩
  rintro _ ⟨T,hT,rfl⟩
  obtain ⟨j,hj,V,g,hV,hg,he⟩ := hrep T hT
  refine ⟨j,hj.trans hm,V,fun y => φ (g y),hV,?_,?_⟩
  · intro z hz
    have hz' : g z ∈ T := he ▸ (show g z ∈ g '' V from ⟨z,hz,rfl⟩)
    exact (hφ _ (hSW ⟨T,hT,hz'⟩)).comp (hg z hz)
  · rw [← he, image_image]

/-- Choose open chart neighborhoods *within one fixed zero-set cut*. The
intersection with S and the cut must be retained after selecting neighborhoods. -/
private theorem select_cut {d} (S Z : Set (Coord d)) :
    let L := {V : Set (Coord d) | IsOpen V ∧ Covered d ((V ∩ Z) ∩ S)}
    Covered d ((⋃₀ L ∩ Z) ∩ S) := by
  intro L
  obtain ⟨T,hTc,hTL,he⟩ := TopologicalSpace.isOpen_sUnion_countable L (fun V hV => hV.1)
  let : Countable T := hTc.to_subtype
  have h := covered_iUnion (fun V : T => ((V.val ∩ Z) ∩ S)) (fun V => (hTL V.property).2)
  have hEq : (⋃ V : T, (V.val ∩ Z) ∩ S) = (⋃₀ L ∩ Z) ∩ S := by
    rw [← he]
    ext x
    constructor
    · intro hx
      obtain ⟨V,hV⟩ := mem_iUnion.mp hx
      exact ⟨⟨⟨V.val,V.property,hV.1.1⟩,hV.1.2⟩,hV.2⟩
    · rintro ⟨⟨⟨V,hV,hxV⟩,hxZ⟩,hxS⟩
      exact mem_iUnion.mpr ⟨⟨V,hV⟩,⟨hxV,hxZ⟩,hxS⟩
  exact hEq ▸ h

/-- Native positive-denominator nine-minor fit set for exactly thirteen ordered samples. -/
@[expose] def fits {d} (U : Set (Coord d)) (Y : Fin 13 → Coord d → ℝ) : Set (Coord d) :=
  {y ∈ U | 0 < Y 2 y - Y 1 y ∧ ∀ i, residual Y i y = 0}

/-- Countable analytic image charts exactly cover the entire nonlinear
13-mark incidence locus in each finite-dimensional analytic sample chart.
Every chart lies in the original fit locus including the strict inequality. -/
theorem countable_positive_thirteen_mark_fit_atlas (d : ℕ) {U : Set (Coord d)}
    (hU : IsOpen U) (Y : Fin 13 → Coord d → ℝ) (hY : ∀ j, AnalyticOnNhd ℝ (Y j) U) :
    Covered d (fits U Y) := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d IH =>
    let S := fits U Y
    let Key := Fin 9 × ℕ × ℕ
    let Z (a : Key) : Set (Coord d) := {y | jet (residual Y a.1) a.2.1 a.2.2 y = 0}
    let L (a : Key) := {V : Set (Coord d) | IsOpen V ∧ Covered d ((V ∩ Z a) ∩ S)}
    let B (a : Key) := (⋃₀ (L a) ∩ Z a) ∩ S
    have hB : ∀ a, Covered d (B a) := fun a => select_cut S (Z a)
    have he : S = interior S ∪ ⋃ a, B a := by
      ext x
      constructor
      · intro hx
        by_cases hI : x ∈ interior S
        · exact Or.inl hI
        · have hx' : x ∈ U ∧ 0 < Y 2 x - Y 1 x ∧ ∀ i, residual Y i x = 0 := hx
          have hn : ¬ (∀ᶠ z in 𝓝 x, ∀ i, residual Y i z = 0) := by
            intro heq
            apply hI
            apply mem_interior_iff_mem_nhds.mpr
            have hct : ContinuousAt (fun z => Y 2 z - Y 1 z) x := (hY 2 x hx'.1).continuousAt.sub
              (hY 1 x hx'.1).continuousAt
            have hp : ∀ᶠ y in 𝓝 x, 0 < Y 2 y - Y 1 y :=
              hct.eventually (isOpen_Ioi.mem_nhds hx'.2.1)
            filter_upwards [hU.mem_nhds hx'.1,hp,heq] with z h1 h2 h3
            exact ⟨h1,h2,h3⟩
          obtain ⟨i,n,k,m,hm,V,W,φ,hV,hxV,hVU,hW,hφ,hY',hcut,hxIm,hIm⟩ :=
            thirteen_mark_nonflat_fit_lower_chart hU Y hY hx'.1 hx'.2.1 hx'.2.2 hn
          rw [Module.finrank_fin_fun] at hm
          have hmd : m < d := by omega
          let a : Key := (i,n,k)
          have hsmall := IH m hmd hW (fun j z => Y j (φ z)) hY'
          have hpush := covered_image hmd.le hsmall (fun z hz => hz.1) hφ
          have hpart : φ '' (fits W (fun j z => Y j (φ z))) = (V ∩ Z a) ∩ S := by
            change φ '' {z ∈ W | 0 < Y 2 (φ z) - Y 1 (φ z) ∧ ∀ j, residual Y j (φ z) = 0} = _
            rw [hIm]
            ext y
            constructor
            · rintro ⟨hy,hz,hf⟩
              exact ⟨⟨hy,hz⟩,hVU hy,hf⟩
            · rintro ⟨⟨hy,hz⟩,hys⟩
              exact ⟨hy,hz,hys.2⟩
          have hVL : V ∈ L a := ⟨hV,hpart ▸ hpush⟩
          have hxin : x ∈ (V ∩ Z a) ∩ S := hpart ▸ hxIm
          exact Or.inr (mem_iUnion.mpr ⟨a,⟨⟨V,hVL,hxV⟩,hxin.1.2⟩,hx⟩)
      · rintro (hi | hb)
        · exact interior_subset hi
        · obtain ⟨a,ha⟩ := mem_iUnion.mp hb
          exact ha.2
    change Covered d S
    rw [he]
    exact covered_union (covered_open isOpen_interior) (covered_iUnion B hB)

end C179Analytic.RecurrenceCountableAtlas
