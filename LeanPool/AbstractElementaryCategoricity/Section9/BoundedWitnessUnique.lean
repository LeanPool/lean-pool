/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuRecursion
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWitnessUnique

/-!
Lemma 7.12(2) (uniqueness of witnessing chains) for lists whose entries are only bounded in
total size. The recursion `infra_713s_wu_good` uses only the bound on the total size; finiteness
of the entries is never used. Proposition 9.1 compares witnessed sequences of tuples that may be
infinite.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.12 (uniqueness), bounded entries.** `infra_713s_witness_unique` without the
finiteness of the entries. -/
theorem infra_713s_witness_unique_bounded {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        #(Σ i, L.indexAt i) < μ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        SameGaloisType C.marksWhole C'.marksWhole (Equiv.sigmaCongr e.toEquiv ei)
          (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wu_succ W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L L' _ _ _ _ e ei hsz C C' hone
  have Hs : infra713sWuSuccHyp W μ hμ := H1 μ m1 hμ
  have hap := H2 μ m2 hμ
  obtain ⟨⟨hG, hG', hA, hmk⟩, -, -, -⟩ := infra_713s_wu_good C C' e ei Hs hap hW hsz hone ⊤
  let σ := Equiv.sigmaCongr e.toEquiv ei
  refine ⟨μ, hμ, _, hG.arr, hG'.arr, hG.arr_perm, hG'.arr_perm, fun v => ?_, fun p => ?_⟩
  · have h : SystemArrow.comp (C.into ⊤) hG.arr = SystemArrow.comp (C'.into ⊤) hG'.arr :=
      infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hA o
      rw [hG.arr_apply, hG'.arr_apply] at this
      exact this)
    exact congrArg (fun f => SystemArrow.onVertex f v) h
  · obtain ⟨q, rfl⟩ := σ.surjective p
    have := hmk q.1 (WithTop.coe_lt_top q.1) q.2
    rw [hG.arr_apply, hG'.arr_apply] at this
    have h := infra_713s_wu_occ_inj this
    change hG.arr.mapOcc (C.mark (σ.symm (σ q)).1 ⊤ (WithTop.coe_lt_top _) (σ.symm (σ q)).2) = _
    rw [σ.symm_apply_apply]
    exact h

end
end AEC
