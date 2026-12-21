/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9FirstZero
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScCategorical
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScScheme
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScTransport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScCore

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion
- excerpt: aec.tex 4424 "It remains to prove the second assertion for a fixed shape L whose first
  assertion has now been established. Refine the levels using Proposition 11.7. All the
  one-dimensional calculus and dominated-hull results are then available for G_L. The rest of the
  proof is given in four claims." 4492 "We finish the second assertion of the theorem. ... Construct
  alternating isomorphisms between subextensions of the two targets ... Claim 11.12 ... Claim 11.13,
  transported by the current isomorphism, embeds the enlarged subextension into the second target
  ... The union of these countably many coherent isomorphisms covers both targets".
- levels: the categoricity levels (first assertion plus a root isomorphism, 4413 "In particular G_L
  is categorical at these levels"), fed to Proposition 11.7; then Claim 11.10's, Claim 11.12's and
  Claim 11.13's, cut to countable cofinality (541).
- note: assembly (Dec 15). REPAIR OF STUB DECOMPOSITION: split into infra_11_9_sc_root_iso,
  sc_categorical, sc_scheme (levels and the scheme G_L), sc_transport (systems to objects of G_L),
  sc_core (the back-and-forth: sc_exhaust, sc_init, sc_forth, sc_back, sc_union, sc_reflect). For
  n ≠ 0, Claim 11.10 uses the second assertion for zero axes (aec.tex 4500 "The already proved
  second assertion for zero axes"), so the zero-axis case is done first, inside this proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_9_second (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T) (h : ∀ μ ∈ T, ClassifyExtend D n L μ) :
    ∃ T', EligibleSubclass T T' ∧ ∀ μ ∈ T', ClassifyAmalgam D n L μ := by
  classical
  have pipe : ∀ {m : ℕ} {M : Set (Finset (Fin m))} (hM : Admissible m M) (T1 : Set Cardinal.{u}),
      EligibleSubclass Set.univ T1 → (∀ μ ∈ T1, ClassifyExtend D m M μ) →
      (m ≠ 0 → ∀ μ ∈ T1, ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ) →
      ∃ T', EligibleSubclass T1 T' ∧ ∀ μ ∈ T', ClassifyAmalgam D m M μ := by
    intro m M hM T1 hT1 h1 hamal0
    obtain ⟨Tr, hTr, hroot⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hM
    have hcat : ∀ μ ∈ T1 ∩ Tr, GLCategoricalAt D m M μ := fun μ hμ =>
      infra_11_9_sc_categorical K D (h1 μ hμ.1) (hroot μ hμ.2)
    obtain ⟨S, W, Gd, T', hT', hTt, hchosen, hembed, hlev⟩ :=
      infra_11_9_sc_scheme K D hD hD0 hls0 hM (T1 ∩ Tr) (hT1.inter hTr) hcat
        (fun μ hμ => h1 μ hμ.1) (fun hm μ hμ => hamal0 hm μ hμ.1)
    refine ⟨T', ⟨fun μ hμ => (hT'.1 hμ).1, hT'.2.1, hT'.2.2⟩, fun μ hμ => ?_⟩
    exact infra_11_9_sc_transport Gd hD hls0 (Tail.mem hTt hμ) (hlev μ hμ).2.2
      (infra_11_9_sc_core K W Gd hD hls0 T' hTt hchosen hembed hlev μ hμ)
  obtain ⟨T0, hT0, h0⟩ := infra_11_9_first_zero K D hD hls0
  obtain ⟨T0', hT0', h0'⟩ := pipe Admissible.nil T0 hT0 h0 (fun h0ne => absurd rfl h0ne)
  have hT0u : EligibleSubclass Set.univ T0' := hT0'.trans hT0
  obtain ⟨T', hT', h2⟩ := pipe hL (T ∩ T0') (hT.inter hT0u) (fun μ hμ => h μ hμ.1)
    (fun _ μ hμ => h0' μ hμ.2)
  exact ⟨T', ⟨fun μ hμ => (hT'.1 hμ).1, hT'.2.1, hT'.2.2⟩, h2⟩

end
end AEC
