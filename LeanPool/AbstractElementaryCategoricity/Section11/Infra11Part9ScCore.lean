/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScExhaust
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScInit
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScForth
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScBack
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScUnion

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:887-892
- step: the back-and-forth: alternating forth and back steps along the two exhaustions, then the
  union.
- excerpt: aec.tex 4492-4496 "Construct alternating isomorphisms between subextensions of the two
  targets. ... A back step applies the same construction with the roles interchanged. The union of
  these countably many coherent isomorphisms covers both targets"
- note: Proved (Dec 15): exhaust both targets (sc_exhaust), start from id_X (sc_init), and at round
  k do a forth step on the k-th list of Y and a back step on the k-th list of Z (sc_forth,
  sc_back); the ω-chain covers both targets and its union is the isomorphism (sc_union). REPAIR OF
  STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_9_sc_core (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hlev : ∀ μ ∈ T, Ordinal.cof μ.ord = ℵ₀ ∧ ℵ₀ < μ ∧ D.lam0 ≤ μ) :
    ∀ μ (hμ : μ ∈ T), infra119SchemeAmalgam Gd (Tail.mem hT hμ) := by
  intro μ hμ X Y Z sfY sfZ hsfY hsfZ fY fZ hfY hfZ hfYa hfZa CY CZ hCY hCZ e
  obtain ⟨hcof, hω, hlam⟩ := hlev μ hμ
  obtain ⟨ιY, dY, hdY, hYex⟩ := infra_11_9_sc_exhaust Gd hcof Y
  obtain ⟨ιZ, dZ, hdZ, hZex⟩ := infra_11_9_sc_exhaust Gd hcof Z
  obtain ⟨A0⟩ := infra_11_9_sc_init Gd hD hls0 hlam hfY hfZ hCY hCZ hsfY hsfZ hfYa hfZa
    (e := e)
  -- one round: a forth step on the k-th list of Y, then a back step on the k-th list of Z
  have hstep : ∀ k (B : Infra119Stage Gd sfY sfZ fY fZ CY CZ e),
      ∃ B' : Infra119Stage Gd sfY sfZ fY fZ CY CZ e, B.Le B' ∧
        (∀ i, ∃ x, B'.uy.onVertex (dY k i).1 x = (dY k i).2) ∧
        (∀ i, ∃ x, B'.uz.onVertex (dZ k i).1 x = (dZ k i).2) := by
    intro k B
    obtain ⟨B1, h1, hc1⟩ := infra_11_9_sc_forth Gd hD hls0 hlam hfY hfZ hCY hCZ T hT hμ
      hchosen hembed hω B (dY k) (hdY k)
    obtain ⟨B2, h2, hc2⟩ := infra_11_9_sc_back Gd hD hls0 hlam hfY hfZ hCY hCZ T hT hμ
      hchosen hembed hω B1 (dZ k) (hdZ k)
    refine ⟨B2, fun t a => ?_, fun i => ?_, hc2⟩
    · obtain ⟨b, hb1, hb2⟩ := h1 t a
      obtain ⟨c, hc1', hc2'⟩ := h2 t b
      exact ⟨c, hc1'.trans hb1, hc2'.trans hb2⟩
    · obtain ⟨x, hx⟩ := hc1 i
      obtain ⟨c, hc, -⟩ := h2 _ x
      exact ⟨c, hc.trans hx⟩
  choose F hF using hstep
  let A : ℕ → Infra119Stage Gd sfY sfZ fY fZ CY CZ e := fun k => Nat.rec A0 F k
  have hA : ∀ k, A (k + 1) = F k (A k) := fun k => rfl
  refine infra_11_9_sc_union Gd hD hls0 hlam hfY hfZ hCY hCZ A
    (fun k => by rw [hA]; exact (hF k (A k)).1) (fun t y => ?_) (fun t z => ?_)
  · obtain ⟨k, i, hki⟩ := hYex t y
    have h := (hF k (A k)).2.1 i
    rw [hki] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨k + 1, x, hx⟩
  · obtain ⟨k, i, hki⟩ := hZex t z
    have h := (hF k (A k)).2.2 i
    rw [hki] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨k + 1, x, hx⟩

end
end AEC
