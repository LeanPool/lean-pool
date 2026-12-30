/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Ready

/-! # Infra86 diagram -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

include ready in
/-- A small doubled list lies in the image of a small marked subpair. -/
theorem Infra86Ready.small_cover_doubled
    {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (M : MarkedPair K S W P)
    (hνT : ν ∈ T) (hMT : M.μ ∈ T) (hνM : ν ≤ M.μ)
    {ι : Type u} (xs : ι → Occurrence K S.doubled M.asDoubled) (hι : #ι ≤ ν) :
    ∃ (N : MarkedPair K S W P) (m : MarkedArrow K S W P N M),
      N.μ = ν ∧ ∀ i, ∃ y : Occurrence K S.doubled N.asDoubled, m.asDoubled.mapOcc y = xs i := by
  classical
  let inX : Occurrence K S (W.asSystem M.hμ M.X) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inl x.1, x.2⟩
  let inY : Occurrence K S (W.asSystem M.hμ M.Y) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inr x.1, x.2⟩
  have hinX : Function.Injective inX := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  have hinY : Function.Injective inY := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  let s := inX ⁻¹' Set.range xs
  let t := inY ⁻¹' Set.range xs
  have hs : #s ≤ ν := by
    have h : #s ≤ #(Set.range xs) :=
      mk_le_of_injective (f := fun x : s => (⟨inX x.val, x.property⟩ : Set.range xs))
        (fun a b hab => Subtype.ext (hinX (congrArg Subtype.val hab)))
    exact h.trans (mk_range_le.trans hι)
  have ht : #t ≤ ν := by
    have h : #t ≤ #(Set.range xs) :=
      mk_le_of_injective (f := fun x : t => (⟨inY x.val, x.property⟩ : Set.range xs))
        (fun a b hab => Subtype.ext (hinY (congrArg Subtype.val hab)))
    exact h.trans (mk_range_le.trans hι)
  obtain ⟨N, m, hlevel, hs', ht'⟩ := ready.small_cover hν M hνT hMT hνM s t hs ht
  refine ⟨N, m, hlevel, ?_⟩
  intro i
  cases hxi : xs i with
  | mk v x =>
    cases v with
    | inl v =>
      have hx : (⟨v, x⟩ : Occurrence K S (W.asSystem M.hμ M.X)) ∈ s := ⟨i, hxi⟩
      obtain ⟨⟨w, y⟩, hy⟩ := hs' hx
      refine ⟨⟨Sum.inl w, y⟩, ?_⟩
      exact congrArg inX hy
    | inr v =>
      have hx : (⟨v, x⟩ : Occurrence K S (W.asSystem M.hμ M.Y)) ∈ t := ⟨i, hxi⟩
      obtain ⟨⟨w, y⟩, hy⟩ := ht' hx
      refine ⟨⟨Sum.inr w, y⟩, ?_⟩
      exact congrArg inY hy

/-- Diagrams are compared after lifting to each common eligible level at which
the list is bounded. -/
def Infra86Ready.diagramEq {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) : Prop :=
  ∀ ρ (hρ : ρ ∈ T) (hμρ : μ ≤ ρ) (hνρ : ν ≤ ρ), #ι < ρ →
    DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i))

/-- Raising a bounded doubled list along a canonical arrow preserves and reflects its orbit. -/
theorem Infra86Ready.canonicalOrbit_lift {ρ τ : Cardinal.{u}} (hρ : ρ ∈ T) (hτ : τ ∈ T)
    (hρτ : ρ < τ) {ι : Type u}
    (xs ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled)
    (hι : #ι < ρ) :
    DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ) xs ys ↔
      DoubledPairOrbitEq (ready.canonicalPair hR hτ) (ready.canonicalPair hR hτ)
        (fun i => (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le).asDoubled.mapOcc (xs i))
        (fun i => (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le).asDoubled.mapOcc (ys i)) := by
  have hlρ := ready.canonicalPair_level hR hρ
  have hlτ := ready.canonicalPair_level hR hτ
  exact ready.doubled_orbit_comparison _ _ _ _
    (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le)
    (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le)
    (hlρ.symm ▸ hρ) rfl (hlτ.symm ▸ hτ) rfl (by rw [hlρ, hlτ]; exact hρτ)
    xs ys (by rw [hlρ]; exact hι)

/-- Raising a common comparison level does not change the orbit of lifted lists. -/
theorem Infra86Ready.canonicalOrbit_compare_levels
    {μ ν ρ τ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hρ : ρ ∈ T) (hτ : τ ∈ T)
    (hμρ : μ ≤ ρ) (hνρ : ν ≤ ρ) (hρτ : ρ < τ) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) (hι : #ι < ρ) :
    DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i)) ↔
    DoubledPairOrbitEq (ready.canonicalPair hR hτ) (ready.canonicalPair hR hτ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hτ (hμρ.trans hρτ.le)).asDoubled.mapOcc
        (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hτ (hνρ.trans hρτ.le)).asDoubled.mapOcc
        (ys i)) := by
  have h := ready.canonicalOrbit_lift hR hW harr hiso hρ hτ hρτ
    (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
    (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i)) hι
  simpa only [← SystemArrow.mapOcc_comp, ← ready.canonicalArrow_comp hR hW harr hiso] using h

/-- A single common level suffices to test the canonical diagram relation. -/
theorem Infra86Ready.diagramEq_of_level
    {μ ν ρ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hρ : ρ ∈ T)
    (hμρ : μ ≤ ρ) (hνρ : ν ≤ ρ) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) (hι : #ι < ρ)
    (h : DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i))) :
    ready.diagramEq hR hW harr hiso hμ hν xs ys := by
  intro τ hτ hμτ hντ hιτ
  rcases lt_trichotomy ρ τ with hlt | heq | hgt
  · exact (ready.canonicalOrbit_compare_levels hR hW harr hiso hμ hν hρ hτ hμρ hνρ hlt
      xs ys hι).mp h
  · subst τ
    exact h
  · exact (ready.canonicalOrbit_compare_levels hR hW harr hiso hμ hν hτ hρ hμτ hντ hgt
      xs ys hιτ).mpr h

theorem Infra86Ready.diagramEq_refl {μ : Cardinal.{u}} (hμ : μ ∈ T)
    {ι : Type u} (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled) :
    ready.diagramEq hR hW harr hiso hμ hμ xs xs := by
  intro ρ hρ hμρ _ _
  exact DoubledPairOrbitEq.refl _ _

/-- Canonical lifts preserve diagrams even when the list is not bounded at the source. -/
theorem Infra86Ready.diagramEq_canonical_lift {μ ν : Cardinal.{u}}
    (hμ : μ ∈ T) (hν : ν ∈ T) (hμν : μ ≤ ν) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled) :
    ready.diagramEq hR hW harr hiso hμ hν xs
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hν hμν).asDoubled.mapOcc (xs i)) := by
  intro ρ hρ hμρ hνρ _
  simpa only [← SystemArrow.mapOcc_comp, ← ready.canonicalArrow_comp hR hW harr hiso] using
    DoubledPairOrbitEq.refl (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))

theorem Infra86Ready.diagramEq_empty {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) :
    ready.diagramEq hR hW harr hiso hμ hν
      (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) := by
  intro ρ hρ hμρ hνρ _
  have heq : (fun i : PEmpty.{u + 1} =>
      (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc i.elim) =
    (fun i : PEmpty.{u + 1} =>
      (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc i.elim) := by
    funext i
    exact i.elim
  rw [← heq]
  exact DoubledPairOrbitEq.refl _ _

theorem Infra86Ready.diagramEq_symm {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (h : ready.diagramEq hR hW harr hiso hμ hν xs ys) :
    ready.diagramEq hR hW harr hiso hν hμ ys xs := by
  intro ρ hρ hνρ hμρ hι
  exact (h ρ hρ hμρ hνρ hι).symm

theorem Infra86Ready.diagramEq_trans
    {μ ν κ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hκ : κ ∈ T) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (zs : ι → Occurrence K S.doubled (ready.canonicalPair hR hκ).asDoubled)
    (hxy : ready.diagramEq hR hW harr hiso hμ hν xs ys)
    (hyz : ready.diagramEq hR hW harr hiso hν hκ ys zs) :
    ready.diagramEq hR hW harr hiso hμ hκ xs zs := by
  intro τ hτ hμτ hκτ hιτ
  obtain ⟨ρ, hbound, hρ⟩ := ready.subclass.2.1 (τ ⊔ ν)
  have hτρ : τ ≤ ρ := le_sup_left.trans hbound
  have hνρ : ν ≤ ρ := le_sup_right.trans hbound
  have hμρ : μ ≤ ρ := hμτ.trans hτρ
  have hκρ : κ ≤ ρ := hκτ.trans hτρ
  have hιρ : #ι < ρ := hιτ.trans_le hτρ
  have h := (hxy ρ hρ hμρ hνρ hιρ).trans (hyz ρ hρ hνρ hκρ hιρ)
  exact ready.diagramEq_of_level hR hW harr hiso hμ hκ hρ hμρ hκρ xs zs hιρ h
    τ hτ hμτ hκτ hιτ

/-- At the same level, bounded diagram equality is the marked-pair orbit. -/
theorem Infra86Ready.diagramEq_iff_orbit {μ : Cardinal.{u}} (hμ : μ ∈ T) {ι : Type u}
    (xs ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hι : #ι < μ) :
    ready.diagramEq hR hW harr hiso hμ hμ xs ys ↔
      DoubledPairOrbitEq (ready.canonicalPair hR hμ) (ready.canonicalPair hR hμ) xs ys := by
  have hmap := ready.canonicalArrow_refl hR hW harr hiso hμ
  constructor
  · intro h
    simpa only [hmap, SystemArrow.mapOcc_refl] using h μ hμ le_rfl le_rfl hι
  · intro h
    apply ready.diagramEq_of_level hR hW harr hiso hμ hμ hμ le_rfl le_rfl xs ys hι
    simpa only [hmap, SystemArrow.mapOcc_refl] using h

include hW harr hiso in
theorem Infra86Ready.canonicalOrbit_endomorphism {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (f : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hμ))
    {ι : Type u} (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hι : #ι < μ) :
    DoubledPairOrbitEq (ready.canonicalPair hR hμ) (ready.canonicalPair hR hμ) xs
      (fun i => f.asDoubled.mapOcc (xs i)) := by
  obtain ⟨τ, hbound, hτ⟩ := ready.subclass.2.1 (Order.succ μ)
  have hμτ : μ < τ := (Order.lt_succ μ).trans_le hbound
  let g := ready.canonicalArrow hR hW harr hiso hμ hτ hμτ.le
  have hlμ := ready.canonicalPair_level hR hμ
  have hlτ := ready.canonicalPair_level hR hτ
  have hcmp := ready.doubled_orbit_comparison _ _ _ _ g (infra82MarkedCompGeneral f g)
    (hlμ.symm ▸ hμ) rfl (hlτ.symm ▸ hτ) rfl (by rw [hlμ, hlτ]; exact hμτ)
    xs xs (by rw [hlμ]; exact hι)
  apply (ready.canonicalOrbit_lift hR hW harr hiso hμ hτ hμτ xs
    (fun i => f.asDoubled.mapOcc (xs i)) hι).mpr
  simpa only [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp] using
    hcmp.mp (DoubledPairOrbitEq.refl _ xs)

/-- Every marked arrow preserves the diagrams of lists bounded at both levels. -/
theorem Infra86Ready.diagramEq_preserved
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    (f : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν))
    {ι : Type u} (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hιμ : #ι < μ) (hιν : #ι < ν) :
    ready.diagramEq hR hW harr hiso hμ hν xs (fun i => f.asDoubled.mapOcc (xs i)) := by
  rcases le_total μ ν with hle | hle
  · by_cases hlt : μ < ν
    · let g := ready.canonicalArrow hR hW harr hiso hμ hν hle
      have hlμ := ready.canonicalPair_level hR hμ
      have hlν := ready.canonicalPair_level hR hν
      have hcmp := ready.doubled_orbit_comparison _ _ _ _ g f
        (hlμ.symm ▸ hμ) rfl (hlν.symm ▸ hν) rfl (by rw [hlμ, hlν]; exact hlt)
        xs xs (by rw [hlμ]; exact hιμ)
      apply ready.diagramEq_of_level hR hW harr hiso hμ hν hν hle le_rfl
        xs (fun i => f.asDoubled.mapOcc (xs i)) hιν
      simpa only [ready.canonicalArrow_refl hR hW harr hiso hν, SystemArrow.mapOcc_refl]
        using hcmp.mp (DoubledPairOrbitEq.refl _ xs)
    · have heq : μ = ν := le_antisymm hle (le_of_not_gt hlt)
      subst ν
      exact (ready.diagramEq_iff_orbit hR hW harr hiso hμ xs
        (fun i => f.asDoubled.mapOcc (xs i)) hιμ).mpr
          (ready.canonicalOrbit_endomorphism hR hW harr hiso hμ f xs hιμ)
  · let g := ready.canonicalArrow hR hW harr hiso hν hμ hle
    have horb := ready.canonicalOrbit_endomorphism hR hW harr hiso hμ
      (infra82MarkedCompGeneral f g) xs hιμ
    apply ready.diagramEq_of_level hR hW harr hiso hμ hν hμ le_rfl hle
      xs (fun i => f.asDoubled.mapOcc (xs i)) hιμ
    simpa only [ready.canonicalArrow_refl hR hW harr hiso hμ, SystemArrow.mapOcc_refl,
      MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp] using horb

/-- Every bounded diagram is represented at any other sufficiently large selected level. -/
theorem Infra86Ready.diagramEq_represented
    {μ ρ : Cardinal.{u}} (hμ : μ ∈ T) (hρ : ρ ∈ T) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hιμ : #ι < μ) (hιρ : #ι < ρ) :
    ∃ ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled,
      ready.diagramEq hR hW harr hiso hμ hρ xs ys := by
  classical
  rcases le_total μ ρ with hle | hle
  · let f := ready.canonicalArrow hR hW harr hiso hμ hρ hle
    exact ⟨fun i => f.asDoubled.mapOcc (xs i),
      ready.diagramEq_preserved hR hW harr hiso hμ hρ f xs hιμ hιρ⟩
  · obtain ⟨N, m, hlevel, hcover⟩ :=
      ready.small_cover_doubled (hR.1 (ready.subclass.1 hρ)) (ready.canonicalPair hR hμ)
        hρ (by rw [ready.canonicalPair_level hR hμ]; exact hμ)
        (by rw [ready.canonicalPair_level hR hμ]; exact hle) xs hιρ.le
    subst ρ
    obtain ⟨a, haX, haY⟩ := ready.canonicalPair_covers hR N hρ
    let ysN : ι → Occurrence K S.doubled N.asDoubled := fun i => Classical.choose (hcover i)
    let ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled :=
      fun i => a.asDoubled.mapOcc (ysN i)
    let f := infra82MarkedCompGeneral (a.inverse haX haY) m
    have hmap : ∀ i, f.asDoubled.mapOcc (ys i) = xs i := by
      intro i
      rw [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp]
      change m.asDoubled.mapOcc
        ((a.inverse haX haY).asDoubled.mapOcc (a.asDoubled.mapOcc (ysN i))) = xs i
      rw [a.inverse_mapOcc_left haX haY]
      exact Classical.choose_spec (hcover i)
    refine ⟨ys, ready.diagramEq_symm hR hW harr hiso hρ hμ
      ys xs ?_⟩
    have h := ready.diagramEq_preserved hR hW harr hiso hρ hμ f ys hιρ hιμ
    simpa only [hmap] using h

/-- The number of bounded diagrams of a fixed arity is independent of the level. -/
theorem Infra86Ready.diagram_count_bound (α : Type u) :
    ∃ B : Cardinal.{u}, ∀ {ι : Type u} (μ : ι → Cardinal.{u}) (hμ : ∀ i, μ i ∈ T)
      (xs : ∀ i, α → Occurrence K S.doubled (ready.canonicalPair hR (hμ i)).asDoubled),
      (∀ i, #α < μ i) →
      (∀ i j, i ≠ j → ¬ ready.diagramEq hR hW harr hiso (hμ i) (hμ j) (xs i) (xs j)) →
      #ι ≤ B := by
  classical
  obtain ⟨ρ, hbound, hρ⟩ := ready.subclass.2.1 (Order.succ #α)
  have hαρ : #α < ρ := (Order.lt_succ #α).trans_le hbound
  refine ⟨#(α → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled), ?_⟩
  intro ι μ hμ xs hα hdistinct
  let rep : ∀ i, α → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled :=
    fun i => Classical.choose (ready.diagramEq_represented hR hW harr hiso (hμ i) hρ
      (xs i) (hα i) hαρ)
  have hrep : ∀ i, ready.diagramEq hR hW harr hiso (hμ i) hρ (xs i) (rep i) :=
    fun i => Classical.choose_spec (ready.diagramEq_represented hR hW harr hiso (hμ i) hρ
      (xs i) (hα i) hαρ)
  apply mk_le_of_injective (f := rep)
  intro i j hij
  by_contra hne
  apply hdistinct i j hne
  apply ready.diagramEq_trans hR hW harr hiso (hμ i) hρ (hμ j) (xs i) (rep i) (xs j)
    (hrep i)
  rw [hij]
  exact ready.diagramEq_symm hR hW harr hiso (hμ j) hρ (xs j) (rep j) (hrep j)

theorem Infra86Ready.diagramEq_reindex {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι κ : Type u} (e : ι ≃ κ)
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) :
    ready.diagramEq hR hW harr hiso hμ hν xs ys ↔
      ready.diagramEq hR hW harr hiso hμ hν (fun i => xs (e.symm i))
        (fun i => ys (e.symm i)) := by
  have hcard : #ι = #κ := Cardinal.mk_congr e
  constructor
  · intro h ρ hρ hμρ hνρ hκ
    exact (DoubledPairOrbitEq.reindex e _ _).mp (h ρ hρ hμρ hνρ (hcard ▸ hκ))
  · intro h ρ hρ hμρ hνρ hι
    exact (DoubledPairOrbitEq.reindex e _ _).mpr (h ρ hρ hμρ hνρ (hcard ▸ hι))

theorem Infra86Ready.diagramEq_restrict {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι κ : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (xs' : κ → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys' : κ → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (h : ready.diagramEq hR hW harr hiso hμ hν (Sum.elim xs xs') (Sum.elim ys ys')) :
    ready.diagramEq hR hW harr hiso hμ hν xs ys ∧
      ready.diagramEq hR hW harr hiso hμ hν xs' ys' := by
  obtain ⟨ρ, hbound, hρ⟩ := ready.subclass.2.1 (Order.succ ((μ ⊔ ν) ⊔ #(ι ⊕ κ)))
  have hsmall : (μ ⊔ ν) ⊔ #(ι ⊕ κ) < ρ := (Order.lt_succ _).trans_le hbound
  have hμρ : μ ≤ ρ := le_of_lt (le_sup_left.trans_lt (le_sup_left.trans_lt hsmall))
  have hνρ : ν ≤ ρ := le_of_lt (le_sup_right.trans_lt (le_sup_left.trans_lt hsmall))
  have hsum : #(ι ⊕ κ) < ρ := le_sup_right.trans_lt hsmall
  have hι : #ι < ρ := (mk_le_of_injective (Sum.inl_injective (β := κ))).trans_lt hsum
  have hκ : #κ < ρ := (mk_le_of_injective (Sum.inr_injective (α := ι))).trans_lt hsum
  let a := (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled
  let b := (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled
  have hboth : DoubledPairOrbitEq _ _
      (Sum.elim (fun i => a.mapOcc (xs i)) (fun i => a.mapOcc (xs' i)))
      (Sum.elim (fun i => b.mapOcc (ys i)) (fun i => b.mapOcc (ys' i))) := by
    convert h ρ hρ hμρ hνρ hsum using 1 <;> funext i <;> cases i <;> rfl
  obtain ⟨hleft, hright⟩ := DoubledPairOrbitEq.restrict _ _ _ _ hboth
  exact ⟨ready.diagramEq_of_level hR hW harr hiso hμ hν hρ hμρ hνρ xs ys hι hleft,
    ready.diagramEq_of_level hR hW harr hiso hμ hν hρ hμρ hνρ xs' ys' hκ hright⟩

end
end AEC
