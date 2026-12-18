/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Remaining
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10Remaining
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12Remaining
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part13Remaining

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:585-589
- step: refine the levels: Proposition 11.7 gives G_L as a working package, Claim 11.10 its fresh
  types, Claims 11.12 and 11.13 their clauses, on levels of countable cofinality.
- excerpt: aec.tex 4424 "Refine the levels using Proposition 11.7. All the one-dimensional calculus
  and dominated-hull results are then available for G_L. The rest of the proof is given in four
  claims."; 541 "Eligible working levels have countable cofinality and are strong limits closed
  under the displayed bounds."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496
  (Dec 15). INTERPRETATION: the levels are cut to countable cofinality (aec.tex 541, used at 4492
  "these exist because the eligible level µ has cofinality ω") and above ℵ₀ and λ₀. For n ≠ 0 Claim
  11.10 uses the second assertion for zero axes (hamal0, aec.tex 4500). Proved (Dec 15):
  Proposition 11.7 gives W and the faces (GLSchemeBase); Claim 11.10 gives FreshUniqueness on an
  eligible subclass T10 of W's levels, and W is restricted to T10 (WorkingScheme.restrictEligible;
  the package clauses restrict level by level) to form GLSchemeData; Claims 11.12/11.13 levels are
  intersected, cut above max(ℵ₁, λ₀) and to countable cofinality.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Restricting the eligible levels keeps the presentation clause (Definition 5.2(2)-(3)): every
clause is stated level by level. -/
theorem infra_11_9_termPresentations_restrict {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (h : HasTermPresentations W)
    (T : Set Cardinal.{u}) (hT : T ⊆ W.eligible) (hu : ∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) :
    HasTermPresentations (W.restrictEligible T hT hu) := by
  refine ⟨h.finiteSupport, ?_⟩
  obtain ⟨fs, pres, e, h1, h2, h3, h4⟩ := h.present
  refine ⟨fs, @fun μ hμ I _ _ _ hI => pres (hT hμ) I hI,
    @fun μ hμ I _ _ _ hI v => e (hT hμ) I hI v, ?_, ?_, ?_, ?_⟩
  · intro μ hμ I _ _ _ hI i j hij x
    exact h1 (hT hμ) I hI hij x
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ f
    exact h2 (hT hμ) (hT hν) I J hI hJ f
  · intro μ hμ X
    exact h3 (hT hμ) X
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α hαμ hαν v t U hU ρ
    exact h4 (hT hμ) (hT hν) I J hI hJ hαμ hαν v t U hU ρ

theorem infra_11_9_sc_scheme (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (h1 : ∀ μ ∈ T, ClassifyExtend D n L μ)
    (hamal0 : n ≠ 0 → ∀ μ ∈ T, ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ) :
    ∃ (S : SystemShape.{u}) (W : WorkingScheme K S) (Gd : GLSchemeData W D n L)
      (T' : Set Cardinal.{u}), EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
        ChosenRankCost K S W Gd T' hT' ∧ ComplementsEmbed K S W Gd T' hT' ∧
        ∀ μ ∈ T', Ordinal.cof μ.ord = ℵ₀ ∧ ℵ₀ < μ ∧ D.lam0 ≤ μ := by
  classical
  -- Proposition 11.7 (aec.tex 4424 "Refine the levels using Proposition 11.7")
  obtain ⟨W, hpack, hTW, -, face, huni, hreal, hperm, harr⟩ :=
    infra_11_7_remaining K D hD hD0 hls0 hL Set.univ T hT hcat
  let Gb : GLSchemeBase W D n L :=
    { face := face, uniform := fun μ hμ X => (huni μ hμ X).1, realize := hreal,
      permitted_iff := hperm, arrow_exists := harr }
  have hWW : EligibleSubclass W.eligible W.eligible := ⟨subset_rfl, hTW.2.1, hTW.2.2⟩
  have hWu : EligibleSubclass Set.univ W.eligible := hTW.trans hT
  -- Claim 11.10 at its levels
  obtain ⟨T10, hsub, hel, hfr⟩ : ∃ T10 : Set Cardinal.{u}, T10 ⊆ W.eligible ∧
      EligibleSubclass W.eligible T10 ∧ ∀ μ ∈ T10, FreshUniqueness K D (n := n) (L := L) μ := by
    by_cases hn : n = 0
    · obtain ⟨Ta, hTa, hfa⟩ := (infra_11_10_remaining K D hD hD0 hls0 hL).1
      have hTau : EligibleSubclass Set.univ Ta := ⟨fun _ _ => trivial, hTa.2.1, hTa.2.2⟩
      have hI := hWu.inter hTau
      exact ⟨W.eligible ∩ Ta, fun μ hμ => hμ.1, ⟨fun μ hμ => hμ.1, hI.2.1, hI.2.2⟩,
        fun μ hμ => hfa μ hμ.2 (hcat μ (hTW.1 hμ.1)) hn⟩
    · obtain ⟨Tb, hTb, hfb⟩ :=
        (infra_11_10_remaining K D hD hD0 hls0 hL).2 (glShape n) W hpack ⟨W.eligible, hWW⟩ Gb hn
      exact ⟨Tb, hTb.1, hTb, fun μ hμ =>
        hfb μ hμ (hcat μ (hTW.1 (hTb.1 hμ))) (h1 μ (hTW.1 (hTb.1 hμ)))
          (hamal0 hn μ (hTW.1 (hTb.1 hμ)))⟩
  -- the scheme G_L on those levels
  let W' := W.restrictEligible T10 hsub hel.2.1
  have hpack' : IsWorkingPackage W' :=
    isWorkingPackage_of_core (hpack.core.restrictEligible T10 hsub hel.2.1)
      (infra_11_9_termPresentations_restrict hpack.presentations T10 hsub hel.2.1)
  let Gd : GLSchemeData W' D n L :=
    { face := fun μ hμ X =>
        { G := (Gb.face μ (hsub hμ) X).G, PG := (Gb.face μ (hsub hμ) X).PG,
          F := { vertex := (Gb.face μ (hsub hμ) X).F.vertex,
                 carrier := (Gb.face μ (hsub hμ) X).F.carrier } }
      uniform := fun μ hμ X => Gb.uniform μ (hsub hμ) X
      realize := fun μ hμ G PG hG => Gb.realize μ (hsub hμ) G PG hG
      permitted_iff := fun μ ν hμ hν X Y sf => Gb.permitted_iff μ ν (hsub hμ) (hsub hν) X Y sf
      arrow_exists := fun μ ν hμ hν X Y f => Gb.arrow_exists μ ν (hsub hμ) (hsub hν) X Y f
      fresh := hfr }
  have hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W'.eligible T5 :=
    ⟨T10, ⟨subset_rfl, hel.2.1, hel.2.2⟩⟩
  -- Claims 11.12 and 11.13 at their levels
  obtain ⟨T12, hT12, hT12t, -, -, hch⟩ :=
    infra_11_12_remaining K (glShape n) W' hpack' Gd hD hls0 hT5
  obtain ⟨T13, hT13, hT13t, -, hemb⟩ :=
    infra_11_13_remaining K (glShape n) W' hpack' Gd hD hD0 hls0 hT5
  -- countable cofinality, above ℵ₀ and λ₀ (aec.tex 541)
  have hI3 := ((hT12.inter hT13).tail (Order.succ ℵ₀ ⊔ D.lam0)).countableCofinality
  have hT10T : EligibleSubclass T T10 := hel.trans hTW
  refine ⟨glShape n, W', Gd, _, hI3.trans hT10T, ⟨hI3.1, hI3.2.1⟩, ?_, ?_, ?_⟩
  · intro μ hμ
    exact hch μ hμ.1.1.1
  · intro μ hμ
    exact hemb μ hμ.1.1.2
  · intro μ hμ
    refine ⟨hμ.2, Order.succ_le_iff.mp (le_sup_left.trans hμ.1.2), le_sup_right.trans hμ.1.2⟩

end
end AEC
