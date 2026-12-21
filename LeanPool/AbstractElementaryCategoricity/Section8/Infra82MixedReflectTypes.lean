/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.ReflectGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82ReflectSmallType
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveTest
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveCompute

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:112-120
- step: To check that the small isomorphism transports the types, test a parameter tuple of the
  size required by the uniform testing bound.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "To check that the small isomorphism transports the
types, test a parameter tuple of the size required by the uniform testing bound. Match that test
upstairs over both approximation lists. Each list computes the free extension of its small type
there, and the large pair isomorphism identifies the answers. Transport back to the small bases. The
answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types. Apply the
small pair isomorphism test."
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub took an arbitrary base isomorphism
`e` and only the orbit hypothesis, so its conclusion was the whole reflection claim and `e` could
not
be used. "The small isomorphism" of the English is the one built in the previous paragraph (3331
"Small-level homogeneity extends this match to an isomorphism of the small bases"): it carries the
first small approximation list `Z` (an isolating fragment of the joint `(b₁, t₁)`, Definition 7.4
all-domination) to its realized copy `Wcopy` in the second small base, realized jointly with the
second small approximation list `Z₂` of `(b₂, t₂)` (3331 "realize a copy of this list over the
second small approximation list"). Those are now hypotheses, with the large pair isomorphism `β` of
the orbit hypothesis given by its components (`PairOrbitEq`), exactly as the caller
`infra_82_mixed_reflect_above` has them. The levels are those of an eligible subclass `T` of `R`;
`[CategoricalUnbounded K]` and the Definition 8.1 hypothesis `hTA` (3303) are threaded as in
`infra_82_mixed_preserve_lift_list`.
REPAIR OF STUB DECOMPOSITION (Dec 8, second): "Apply the small pair isomorphism test" is
`infra_82_mixed_preserve_test` (via `infra_82_pointed_eligible`), which needs `hcompIso :
IsOrdinaryScheme W`
and `hElig : EligibleSubclass W.eligible W.eligible`. Both are standing assumptions of Section 8 and
already hypotheses of `lemma_8_2` / `Lemma82Steps` / `infra_82_remaining`: aec.tex 3301 "Throughout
this
Section, C is a working scheme whose arrows are precisely the componentwise strong embeddings
preserving
its specified maps and distinguished data. In particular, there is no additional condition on
intersections or on bases" (no extra isomorphism condition, i.e. `IsOrdinaryScheme`, Definition
5.2) and
3301 "An unbounded output class is asserted under the eligible-subclass hypothesis of Convention
5.3"
(`hElig`). Proof: the small-level type match is `infra_82_reflect_small_type`; the base entries
follow
from it (as at the end of `infra_82_mixed_preserve_compute`); then the small pair isomorphism test.
-/
theorem infra_82_mixed_reflect_types {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (β : MarkedArrow K S W P N₁ N₂),
            β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap) →
            (∀ v, Function.Bijective (β.onX.onVertex v)) →
            (∀ v, Function.Bijective (β.onY.onVertex v)) →
            (∀ i, β.onY.mapOcc (f₁.onY.mapOcc (t₁ i)) = f₂.onY.mapOcc (t₂ i)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            IsIsolatingFragment
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            IsIsolatingFragment
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (Equiv.refl (M₂.bIdx ⊕ ι)) Z₂ →
          ∀ (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
              (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) →
          ∀ (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X)),
            W.permitted (X := M₁.X) (Y := M₂.X) e →
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = Wcopy j) →
            PairOrbitEq M₁ M₂ σ t₁ t₂ := by
  obtain ⟨T1, hT1, hSm⟩ := infra_82_reflect_small_type W P _hpack _hiso hTA R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T, hT, hTest⟩ :=
    infra_82_mixed_preserve_test W P _hpack _harr _hiso hcompIso hElig T1 hT1W
  refine ⟨T, EligibleSubclass.trans hT hT1, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hM hMeq hN hNeq hlt ι t₁ t₂ hι σ β hβσ _hX _hY hβt γ Z hZ γ₂ Z₂ hZ₂
    Wcopy hCopy e he hbij hmatch
  -- the small-level type match
  have hsgt := hSm M₁ M₂ N₁ N₂ f₁ f₂ (hT.1 hM) hMeq (hT.1 hN) hNeq hlt t₁ t₂ hι σ β hβσ hβt
    Z hZ Z₂ hZ₂ Wcopy hCopy e he hbij hmatch
  -- `e` takes the indicated base entries to their counterparts
  have hbase : ∀ i (x : Occurrence K S (W.asSystem M₁.hμ M₁.X)),
      t₁ i = M₁.incl.mapOcc x → t₂ i = M₂.incl.mapOcc (e.mapOcc x) := by
    intro i x hx
    obtain ⟨ρ, hρ, top, g1, g2, -, -, hc, hv⟩ := hsgt
    have hident := hv (Sum.inl i)
    change g1.mapOcc (t₁ i) = g2.mapOcc (t₂ i) at hident
    rw [hx] at hident
    have hpush := DFunLike.congr_fun (hc x.1) x.2
    change (g1.onVertex x.1) ((M₁.incl.onVertex x.1) x.2) =
      (g2.onVertex x.1) ((M₂.incl.onVertex x.1) ((e.onVertex x.1) x.2)) at hpush
    have hcomm : g1.mapOcc (M₁.incl.mapOcc x) = g2.mapOcc (M₂.incl.mapOcc (e.mapOcc x)) :=
      congrArg (fun z : ((W.asSystem hρ top).obj x.1).carrier =>
        (⟨x.1, z⟩ : Occurrence K S (W.asSystem hρ top))) hpush
    exact mapOcc_injective g2 (hident.symm.trans hcomm)
  -- apply the small pair isomorphism test
  exact hTest M₁ M₂ hM hMeq e he hbij σ t₁ t₂ hι hbase hsgt

end
end AEC
