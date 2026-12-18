/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part4Section
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part4PairProduct

/-!
- result: Theorem 10.5 (The geometry of the minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:184-194
- step: If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined
  while retaining F, x.
- excerpt: Proof. Choose a maximal independent subset S of a finite F. Every y ∈ F \S fails to
  independently extend S, so Lemma 10.4 says that every model containing S in the actual
  configuration must contain all of F. A point that fails to independently extend S is therefore
  forced by F. If x independently extends S, the avoiding dominated model from Lemma 10.4 can be
  adjoined while retaining F, x. It contains F by the preceding observation and omits x. Thus F
  does not force x. This proves the first assertion and its independence of the choice of S.

Proof (aec.tex 4022, Lemma 10.4 converse, and 4040). Put `S`, the points `G` forced by `S`, and
`x` in one section `N` of size `λ₀` (`infra_10_4_section`); there `S, x` is a product
(`infra_10_4_pair_product`). By the construction of the product `tp(S/M₀) ⊗ p₀`
(`ProductAxioms.tower`, Proposition 6.12) some amalgam `W` of `N` contains a model `B ≥ M₀` of
size `λ₀` with the copy of `S` but not the copy of `x` ("a coupling witnessing that S does not
force x", 4024). `B` contains the copies of `G`, because `S` forces them ("It contains F by the
preceding observation and omits x", 4040). So `G ∪ S` does not force `x`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_5_omit_union (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (_hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (G : Set M.carrier) (hG : G.Finite) (_hGP : G ⊆ {z | InPointSet D M incl z})
    (_hxG : x ∉ G) (hfor : ∀ y ∈ G, Forces D M incl {y | y ∈ xs} y) :
    ¬ Forces D M incl (G ∪ {y | y ∈ xs}) x := by
  intro hFor
  obtain ⟨N, g, f0, b, hN, hg, hf0, hcardN, hcomp, hb, hcov⟩ :=
    infra_10_4_section K D M incl hM hstrong hcard hls0 (G ∪ {y | y ∈ xs})
      (hG.union (List.finite_toSet xs)) x
  obtain ⟨ys, hys, hprod⟩ := infra_10_4_pair_product K D hD M incl xs x hI hindep N g f0 b hN hg
    hf0 hcardN hcomp hb (fun a ha => hcov a (Or.inr ha))
  obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hcardW, hcardB, hface, hS, hout⟩ :=
    hD.tower N f0 ys b hN hf0 hcardN hprod
  -- `B` contains the copy of `S`
  have hSB : ∀ a ∈ {y | y ∈ xs}, ∀ c, g c = a → ∃ d, dW d = h c := by
    intro a ha c hc
    have hmem : a ∈ ys.map g := by rw [hys]; exact ha
    obtain ⟨c', hc', hgc'⟩ := List.mem_map.mp hmem
    have : c' = c := g.injective (hgc'.trans hc.symm)
    subst this
    exact hS c' hc'
  -- ... hence of `G`, forced by `S`
  have hGB : ∀ a ∈ G, ∀ c, g c = a → ∃ d, dW d = h c := by
    intro a ha c hc
    exact hfor a ha N g f0 c hN hg hf0 hcardN hcomp hc (fun a' ha' => hcov a' (Or.inr ha'))
      W h B d0 dW hW hB hh hdW hcardW hcardB hface hSB
  obtain ⟨d, hd⟩ := hFor N g f0 b hN hg hf0 hcardN hcomp hb hcov W h B d0 dW hW hB hh hdW
    hcardW hcardB hface (fun a ha c hc => ha.elim (fun haG => hGB a haG c hc)
      (fun haS => hSB a haS c hc))
  exact hout d hd

end
end AEC
