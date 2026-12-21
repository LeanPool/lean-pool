/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DoubledCubePresentation
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82PointedGeneralSupport

/-! # Increment charts -/

@[expose] public section

namespace AEC.CubeScheme

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {C : CubeScheme K n}
  {p : StationaryPrescription K _ C.W}

/-- A pair at the *specified* level with its mark indexed by prescription positions.
The chart identifies the doubled system of the named realization, not just its base. -/
structure PairChart (C : CubeScheme K n) (p : StationaryPrescription K _ C.W)
    {μ : Cardinal.{u}} (hμ : μ ∈ C.W.eligible) (Z : SystemObject K (cubeShape n).doubled) where
  /-- The object represented on the lower side of the marked-pair chart. -/
  lower : C.W.Object μ hμ
  /-- The object represented on the upper side of the marked-pair chart. -/
  upper : C.W.Object μ hμ
  /-- The inclusion from the lower object into the upper object. -/
  incl : SystemArrow K _ (C.W.asSystem hμ lower) (C.W.asSystem hμ upper)
  perm : C.W.permitted lower upper incl
  /-- The occurrences in the upper object realizing the prescribed mark of the lower object. -/
  mark : (p.assign hμ lower).idx → Occurrence K _ (C.W.asSystem hμ upper)
  realizes : SameGaloisType (asTuple incl perm mark) (p.assign hμ lower) (Equiv.refl _)
    (Equiv.refl _)
  dominated : AllDominated incl perm _ mark
  /-- The map identifying the chart diagram with the doubled marked pair. -/
  chart : SystemArrow K _ Z (MarkedPair.asDoubled
    (⟨μ, hμ, lower, upper, incl, perm, _, mark, Equiv.refl _, realizes, dominated⟩ :
      MarkedPair K _ C.W p))
  bij : ∀ v, Function.Bijective (chart.onVertex v)

namespace PairChart

variable {μ ν : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
  {Z Z' : SystemObject K (cubeShape n).doubled}

/-- Read the marked pair underlying a chart. -/
def pair (A : PairChart C p hμ Z) : MarkedPair K _ C.W p :=
  ⟨μ, hμ, A.lower, A.upper, A.incl, A.perm, _, A.mark, Equiv.refl _, A.realizes, A.dominated⟩

/-- Whether a chart arrow corresponds to a marked comparison of the underlying pairs. -/
def Matches (A : PairChart C p hμ Z) (B : PairChart C p hν Z') (f : SystemArrow K _ Z Z') : Prop :=
  ∃ a : MarkedArrow K _ C.W p A.pair B.pair,
    a.markMap = (p.arity hμ A.lower).trans (p.arity hν B.lower).symm ∧
      A.chart.comp a.asDoubled = f.comp B.chart

/-- Regard a marked pair as a chart at the specified eligible level. -/
def ofPair (M : MarkedPair K _ C.W p) (h : M.μ = μ)
    (f : SystemArrow K _ Z M.asDoubled) (hf : ∀ v, Function.Bijective (f.onVertex v)) :
    PairChart C p hμ Z := by
  subst μ
  exact ⟨M.X, M.Y, M.incl, M.incl_arrow, fun i => M.b (M.realEq.symm i), M.realizes,
    fun _ c hc => infra_82_isolated_reindex_mark_general _ _ M.realEq.symm _ c (M.dominated _ c hc),
    f, hf⟩

/-- Normalizing the level and the tuple's index leaves the positional arrow test intact.
This changes the index equivalence, never the system components of a witness. -/
theorem matches_ofPair (M N : MarkedPair K _ C.W p) (h : M.μ = μ) (k : N.μ = ν)
    (c : SystemArrow K _ Z M.asDoubled) (hc : ∀ v, Function.Bijective (c.onVertex v))
    (d : SystemArrow K _ Z' N.asDoubled) (hd : ∀ v, Function.Bijective (d.onVertex v))
    (f : SystemArrow K _ Z Z') :
    (ofPair (hμ := hμ) M h c hc).Matches (ofPair (hμ := hν) N k d hd) f ↔
      ∃ a : MarkedArrow K _ C.W p M N, a.markMap = (M.realEq.trans (p.arity _ M.X)).trans
        (N.realEq.trans (p.arity _ N.X)).symm ∧ c.comp a.asDoubled = f.comp d := by
  subst μ ν
  let e := (p.arity _ M.X).trans (p.arity _ N.X).symm
  let t := (M.realEq.trans (p.arity _ M.X)).trans (N.realEq.trans (p.arity _ N.X)).symm
  constructor
  · rintro ⟨a, ha, sq⟩
    refine ⟨⟨a.onX, a.onY, a.onX_arrow, a.onY_arrow, a.comm, t, ?_⟩, rfl, ?_⟩
    · intro i
      have hv := a.preserves_mark (M.realEq i)
      change a.onY.mapOcc (M.b (M.realEq.symm (M.realEq i))) =
        N.b (N.realEq.symm (a.markMap (M.realEq i))) at hv
      rw [M.realEq.symm_apply_apply, ha] at hv
      exact hv
    · exact sq
  · rintro ⟨a, ha, sq⟩
    refine ⟨⟨a.onX, a.onY, a.onX_arrow, a.onY_arrow, a.comm, e, ?_⟩, rfl, ?_⟩
    · intro i
      have hv := a.preserves_mark (M.realEq.symm i)
      rw [ha] at hv
      exact hv.trans (congrArg (fun z => N.b (N.realEq.symm (e z))) (M.realEq.apply_symm_apply i))
    · exact sq

end PairChart
end AEC.CubeScheme
