/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuCommon
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.12, witnessed lists with the same singleton types have the same whole type
- excerpt: aec.tex 3075 "Lemma 7.12 supplies witnesses for any actual list with the specified
  finite products and identifies their whole types."
- note: piece of `infra_713s_unique`; general-scheme form of `general_lemma_7_12` (one-vertex).
- proof: aec.tex 3051 "Two lists supplied with witnessing chains have a unique whole amalgamation
  type over A, determined by the successive marginal types over A", 3058 "The final common
  ambient identifies every mark." The common object of `infra_713s_wu_common` identifies the two
  chains' marks; each chain's ambient `top` identifies its marks with its list; the three
  identifications compose at the level `μ` (Theorem 6.6 amalgamation, `infra_79s_amalgam_subclass`,
  aec.tex 2643 "At sufficiently closed levels, C has amalgamation"). Port of
  `lemma_7_12_of_marks` / `infra_712u_marks_of_common`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The whole list of marks of a witnessing chain, in its last stage, over `A` (any scheme). -/
def General.TiedListWitnessingChain.marksWhole {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]
    (C : General.TiedListWitnessingChain L) : TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := C.stage ⊤
  incl := C.into ⊤
  incl_arrow := C.into_arrow ⊤
  idx := Σ i, L.indexAt i
  val := fun p => C.mark p.1 ⊤ (WithTop.coe_lt_top p.1) p.2

/-- **Lemma 7.12 (uniqueness, arbitrary scheme).** -/
theorem infra_713s_witness_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ →
        Nonempty (General.TiedListWitnessingChain L) →
        Nonempty (General.TiedListWitnessingChain L') →
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e.toEquiv ei) (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wu_common W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L L' _ _ _ _ e ei hfin hsz ⟨C⟩ ⟨C'⟩ hone
  have hap := H2 μ m2 hμ
  obtain ⟨N, g, g', hg, hg', hA, hmk⟩ := H1 μ m1 hμ X L L' e ei hfin hsz C C' hone
  let σ := Equiv.sigmaCongr e.toEquiv ei
  -- the chain's ambient identifies the list with the marks (`C.top`)
  have hL : SameGaloisType L.whole C.marksWhole σ σ :=
    ⟨μ, hμ, C.top, C.listToTop, C.toTop, C.listToTop_arrow, C.toTop_arrow,
      fun v => (C.comm_A v).symm, fun p => (C.mark_spec (σ.symm p).1 (σ.symm p).2).symm⟩
  have hL' : SameGaloisType C'.marksWhole L'.whole (Equiv.refl _) (Equiv.refl _) :=
    ⟨μ, hμ, C'.top, C'.toTop, C'.listToTop, C'.toTop_arrow, C'.listToTop_arrow,
      C'.comm_A, fun p => C'.mark_spec p.1 p.2⟩
  -- the common object identifies the two chains' marks (aec.tex 3058)
  have hM : SameGaloisType C.marksWhole C'.marksWhole σ (Equiv.refl _) := by
    refine ⟨μ, hμ, N, g, g', hg, hg', fun v => ?_, fun p => ?_⟩
    · exact congrArg (fun f => SystemArrow.onVertex f v) hA
    · let Φ1 : (Σ i, L.indexAt i) → Occurrence K S (W.asSystem hμ N) :=
        fun q => g.mapOcc (C.mark q.1 ⊤ (WithTop.coe_lt_top q.1) q.2)
      let Φ2 : (Σ i, L'.indexAt i) → Occurrence K S (W.asSystem hμ N) :=
        fun q => g'.mapOcc (C'.mark q.1 ⊤ (WithTop.coe_lt_top q.1) q.2)
      obtain ⟨q, rfl⟩ := σ.surjective p
      change Φ1 (σ.symm (σ q)) = Φ2 (σ q)
      exact (congrArg Φ1 (σ.symm_apply_apply q)).trans (hmk q.1 q.2)
  have h12 := infra_79s_trans_at hW hap (p := L.whole) (r1 := C.marksWhole)
    (r2 := C'.marksWhole) rfl le_rfl le_rfl hL hM
  exact infra_79s_trans_at hW hap (p := L.whole) (r1 := C'.marksWhole) (r2 := L'.whole)
    rfl le_rfl le_rfl h12 hL'

end
end AEC
