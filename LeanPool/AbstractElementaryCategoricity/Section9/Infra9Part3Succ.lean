/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementStrictness
public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementRefinement
import LeanPool.AbstractElementaryCategoricity.Section9.IncrementMarked
import LeanPool.AbstractElementaryCategoricity.Section9.IncrementAtlas
import LeanPool.AbstractElementaryCategoricity.Section8.Infra86NamedCoordinates

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:222-231
- step: Suppose the assertion is known for $ C_{n}. $
- excerpt: Proof. We induct on the number of axes. At depth zero the working package and the
  prescription r are the given ones. Suppose the assertion is known for $ C_{n}. $ By the exact
  type correspondence for the root projection, r determines a unique type over every $
  C_{n}-object. $ Projection commutes with free lifting, so this prescription is stationary,
  including under mixed arrows. Theorem 8.6 therefore supplies the working scheme $ C_{n+1} =
  (C_{n})^{b}. $
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- One marked increment of a marked cube of the iteration. -/
theorem infra_9_3_succ_increment (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {n : ℕ} (C : CubeScheme K n) (p : StationaryPrescription K _ C.W) (working : C.IsMarked)
    (hp : p.CommutesWithIso ∧ p.TiedAlongGeneral) :
    ∃ D : CubeScheme K (n + 1), D.IsMarked ∧ Nonempty (CubeScheme.Increment C D p) := by
  obtain ⟨source, T, ready⟩ := infra_86_ready C.W p working.package working.arrows
    working.ddFixed hp.1 hp.2 working.componentwiseIso working.eligible C.W.eligible
      working.eligible
  obtain ⟨U, hU, subU, coords⟩ := ready.canonicalCoordinates_diagramEq working.eligible
    working.package working.arrows hp.1 working.componentwiseIso working.eligible hp.2
  obtain ⟨V, A, hV, hA, _, _, _, extendIso⟩ := infra_82_positional_iso_extension hU
    working.package working.arrows hp.1 working.componentwiseIso working.eligible
  let R := U ∩ (V ∩ A)
  have hR : EligibleSubclass C.W.eligible R := hU.inter (hV.inter hA)
  have subR : R ⊆ T := fun _ h => subU h.1
  have coordinates {μ ν} (hμ : μ ∈ R) (hν : ν ∈ R) := coords hμ.1 hν.1
  obtain ⟨μ₀, _, h₀⟩ := hR.2.1 ℵ₀
  obtain ⟨I, lo, ne, namedPackage⟩ := ready.namedCoordinate_package working.eligible
    working.package working.arrows hp.1 hR h₀ subR
  obtain ⟨chart, chartIso, chartArrows⟩ := ready.namedCoordinate_charts working.eligible
    working.package working.arrows hp.1 hR h₀ subR @coordinates
  let N := ready.namedCoordinateScheme working.eligible working.package working.arrows hp.1 hR h₀
    subR
  let Wb := N.withTemplate (N.template.withFixedSupport I)
  have iso : ComponentwiseIso Wb := by
    intro μ hμ X Y f
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  let M {μ} (hμ : μ ∈ Wb.eligible) := ready.canonicalPair working.eligible (subR hμ.1)
  have level {μ} (hμ : μ ∈ Wb.eligible) : (M hμ).μ = μ := ready.canonicalPair_level _ _
  have bij {μ} (hμ : μ ∈ Wb.eligible) (X : Wb.Object μ hμ) :
      ∀ v, Function.Bijective ((chart hμ X).onVertex v) :=
    N.isStructIso_bijective X _ _ (chartIso μ hμ X)
  let H : CubeScheme.IncrementAtlas C p Wb :=
    { levels := hR.tail μ₀
      atObj := fun hμ X => CubeScheme.PairChart.ofPair (M hμ) (level hμ) (chart hμ X) (bij hμ X)
      law := fun {μ ν hμ hν} X Y f => (chartArrows hμ hν X Y f).trans
        (CubeScheme.PairChart.matches_ofPair (M hμ) (M hν) (level hμ) (level hν)
          (chart hμ X) (bij hμ X) (chart hν Y) (bij hν Y) f).symm }
  obtain ⟨inc⟩ := H.exists_increment namedPackage iso
    (fun X Y hμ => extendIso X Y hμ.1.2)
  exact inc.exists_marked working (CubeScheme.Doubling.package Wb namedPackage)
    (CubeScheme.Doubling.componentwiseIso Wb iso)

/-- **A successor of Theorem 9.3 inside a prescribed class of levels.** The marked successor
`C_{n+1}` of `C_n`, with its increment, the lifted prescription and the iteration it continues,
whose levels lie in a given eligible subclass `T₀` of the levels of `C_n`. -/
structure SuccStep {K : AbstractElementaryClass.{u}} (W : WorkingScheme K oneVertexShape)
    (r : StationaryPrescription K _ W)
    {n : ℕ} (C : CubeScheme K n) (p : StationaryPrescription K _ C.W) (T₀ : Set Cardinal.{u}) where
  /-- The cube scheme of dimension one higher than the incoming scheme. -/
  D : CubeScheme K (n + 1)
  /-- The stationary prescription on the successor cube scheme. -/
  q : StationaryPrescription K _ D.W
  /-- The increment from the previous scheme to the successor scheme. -/
  step : CubeScheme.Increment C D p
  marked : D.IsMarked
  sub : D.W.eligible ⊆ T₀
  lift : step.lower.toSchemeProjection.LiftsPrescription q p
  iter : CubeScheme.IteratedIncrement W r (n + 1) D q

/-- **The successor step of Theorem 9.3 at sufficiently closed levels** (text.md:58: "at
sufficiently closed levels"; text.md:4: closure requirements "imposed for each fixed finite
iteration depth"). The levels of `C_{n+1}` may be refined into any given eligible subclass. -/
theorem infra_9_3_succ_step_at (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {n : ℕ} {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    (C : CubeScheme K n) (p : StationaryPrescription K _ C.W) (working : C.IsMarked)
    (prev : CubeScheme.IteratedIncrement W r n C p) (T₀ : Set Cardinal.{u})
    (hT₀ : EligibleSubclass C.W.eligible T₀) : Nonempty (SuccStep W r C p T₀) := by
  have hp : p.CommutesWithIso ∧ p.TiedAlongGeneral := by
    cases prev <;> exact ⟨by assumption, by assumption⟩
  obtain ⟨D, marked, ⟨step⟩⟩ := infra_9_3_succ_increment K C p working hp
  have h₀ : EligibleSubclass D.W.eligible (D.W.eligible ∩ T₀) :=
    ⟨Set.inter_subset_left, (step.levels.inter hT₀).2.1, (step.levels.inter hT₀).2.2⟩
  obtain ⟨T, hT, q, lift, iso, tied⟩ := step.lower.toSchemeProjection.exists_liftPrescription
    ⟨∅⟩ marked.package working.package step.lower_comparison _ h₀ p hp.2
  let sub := hT.trans h₀
  exact ⟨⟨D.restrictLevels sub, q, step.restrictLevels sub, marked.restrictLevels sub,
    fun _ h => (hT.1 h).2, lift,
    CubeScheme.IteratedIncrement.succ prev working (step.restrictLevels sub) lift iso tied⟩⟩

/-- **The successor step of Theorem 9.3, with its increment.** One marked increment of a marked
`C_n` of the iteration over `W` is a marked `C_{n+1}` of the same iteration, and the increment
presenting it over `C_n` is kept (it is the link `C_n → C_{n+1}` used by the coherent systems of
Theorem 10.9). -/
theorem infra_9_3_succ_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] {n : ℕ}
    {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    (C : CubeScheme K n) (p : StationaryPrescription K _ C.W) (working : C.IsMarked)
    (prev : CubeScheme.IteratedIncrement W r n C p) :
    ∃ (D : CubeScheme K (n + 1)) (q : StationaryPrescription K _ D.W),
      D.IsMarked ∧ Nonempty (CubeScheme.Increment C D p) ∧
        CubeScheme.IteratedIncrement W r (n + 1) D q := by
  obtain ⟨s⟩ := infra_9_3_succ_step_at K C p working prev C.W.eligible working.eligible
  exact ⟨s.D, s.q, s.marked, ⟨s.step⟩, s.iter⟩

theorem infra_9_3_succ (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (W : WorkingScheme K oneVertexShape) (r : StationaryPrescription K _ W) (_hr :
      r.CommutesWithIso)
    (_hrTA : r.TiedAlongGeneral)
    (ih : ∃ (C : CubeScheme K n) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement W r n C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset))) :
    ∃ (C : CubeScheme K (n + 1)) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement W r (n + 1) C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin (n + 1))) (h : s ⊂ t),
          ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  obtain ⟨C, p, working, prev, _⟩ := ih
  obtain ⟨D, q, marked, _, next⟩ := infra_9_3_succ_step K C p working prev
  exact ⟨D, q, marked, next, next.strictFaces⟩

end
end AEC
