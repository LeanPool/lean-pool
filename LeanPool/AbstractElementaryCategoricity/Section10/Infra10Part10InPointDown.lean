/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
# Hole tip `infra_10_10_inPoint_down`

Downward absoluteness of `P` for Corollary 10.10.
Strong maps over `M₀` reflect singleton products (`ProductAxioms.map_strong`), and
`LS(K) ≤ λ₀` supplies a section of size `λ₀` inside the domain.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Function

/-- Downward absoluteness of `P`. If `y ∈ P(B)` lies in the image of a strong pointed map, a
`λ₀`-witness can be rebuilt inside the domain (Löwenheim–Skolem hull of `M₀ ∪ {x}`, keeping
the type equal to `p₀`). -/
theorem infra_10_10_inPoint_down {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {A B : PointedModel K D} (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
    (hf : K.Strong f) (hcopy : f.comp A.copy = B.copy) {y : B.M.carrier}
    (hy : InPointSet D B.M B.copy y) (hx : ∃ x, f x = y) :
    ∃ x, f x = y ∧ InPointSet D A.M A.copy x := by
  classical
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨N, f0, g, b, hN, hf0, hg, hcardN, hcomp, hb, hreal⟩ := hy
  have hMemA : K.Mem A.M := K.strong_mem_cod A.copy A.copy_strong
  have hMemB : K.Mem B.M := K.strong_mem_cod B.copy B.copy_strong
  have hprodB : D.productCopies B.M B.copy [f x] := by
    have hprodN : D.productCopies N f0 [b] := (D.singleton N f0 b).mpr hreal
    have hmap :=
      (hD.map_strong N B.M f0 g [b] hN hMemB hf0 hg).mp hprodN
    simpa [hcomp, hb, List.map_cons, List.map_nil] using hmap
  have hprodA : D.productCopies A.M A.copy [x] := by
    have hmap :=
      (hD.map_strong A.M B.M A.copy f [x] hMemA hMemB A.copy_strong hf).mpr
        (by simpa [hcopy, List.map_cons, List.map_nil] using hprodB)
    exact hmap
  have hrealA : D.realizes A.M A.copy x := (D.singleton A.M A.copy x).mp hprodA
  have hinf0 : ℵ₀ ≤ D.lam0 := by
    obtain ⟨N0, g0, a, _, _, hN0, _, hmiss⟩ :=
      D.exists_ext D.M0 (Language.Embedding.refl K.τ D.M0.carrier) D.inM0
        (K.strong_refl _ D.inM0) D.card_eq
    have hns : ¬ Surjective (⇑g0) := fun hs => by
      obtain ⟨b0, hb0⟩ := hs a
      exact hmiss b0 hb0
    by_contra hsmall
    have hlt : #D.M0.carrier < ℵ₀ := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      rw [hmk]
      exact lt_of_not_ge hsmall
    have hltN : #N0.carrier < ℵ₀ := by
      have hmk : #N0.carrier = D.lam0 := by simpa [Model.card] using hN0
      rw [hmk]
      exact lt_of_not_ge hsmall
    have : Finite D.M0.carrier := mk_lt_aleph0_iff.mp hlt
    have : Finite N0.carrier := mk_lt_aleph0_iff.mp hltN
    have heq : #D.M0.carrier = #N0.carrier := by
      have h1 : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      have h2 : #N0.carrier = D.lam0 := by simpa [Model.card] using hN0
      exact h1.trans h2.symm
    have eeqv : D.M0.carrier ≃ N0.carrier := Classical.choice (Cardinal.eq.mp heq)
    have : Fintype D.M0.carrier := Fintype.ofFinite _
    have : Fintype N0.carrier := Fintype.ofFinite _
    exact hns ((Finite.injective_iff_surjective_of_equiv eeqv).mp g0.injective)
  let gen : Set A.M.carrier := Set.range A.copy ∪ {x}
  have hgen : #gen ≤ D.lam0 := by
    have hrange : #(Set.range A.copy) ≤ D.lam0 := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      exact mk_range_le.trans (le_of_eq hmk)
    have hsing : #({x} : Set A.M.carrier) ≤ D.lam0 := by
      rw [mk_singleton]
      exact one_le_aleph0.trans hinf0
    calc #gen ≤ #(Set.range A.copy) + #({x} : Set A.M.carrier) := mk_union_le _ _
      _ ≤ D.lam0 + D.lam0 := add_le_add hrange hsing
      _ = D.lam0 := add_eq_self hinf0
  have hAle : D.lam0 ≤ Model.card A.M := by
    have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
    have hle : #D.M0.carrier ≤ #A.M.carrier := mk_le_of_injective A.copy.injective
    simpa [Model.card] using (hmk.symm.trans_le hle)
  obtain ⟨A0, i, hA0, hi, hcard0, hcov⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf0 A.M hMemA hAle gen hgen
  have hcopyimg : ∀ z, ∃ w, i w = A.copy z :=
    fun z => hcov (A.copy z) (Set.mem_union_left {x} (Set.mem_range_self z))
  obtain ⟨x0, hx0⟩ : ∃ x0, i x0 = x :=
    hcov x (Set.mem_union_right (Set.range A.copy) (Set.mem_singleton x))
  let copy0 := factorEmbedding A.copy i hcopyimg
  have hcopy0 : K.Strong copy0 :=
    strong_factorEmbedding A.copy i A.copy_strong hi hcopyimg
  have hcomp0 : i.comp copy0 = A.copy := factorEmbedding_comp A.copy i hcopyimg
  have hprod0 : D.productCopies A0 copy0 [x0] := by
    have hthere : D.productCopies A.M (i.comp copy0) (List.map i [x0]) := by
      simpa [hcomp0, hx0, List.map_cons, List.map_nil] using hprodA
    exact (hD.map_strong A0 A.M copy0 i [x0] hA0 hMemA hcopy0 hi).mpr hthere
  have hreal0 : D.realizes A0 copy0 x0 := (D.singleton A0 copy0 x0).mp hprod0
  refine ⟨x, rfl, ?_⟩
  exact ⟨A0, copy0, i, x0, hA0, hcopy0, hi, hcard0, hcomp0, hx0, hreal0⟩

end
end AEC
