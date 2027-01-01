/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction

/-!
# Hole tip `infra_10_4_section`

Definition 10.3 (aec.tex 4012): "Two sections lie in a third section of size λ₀, by the
Löwenheim–Skolem axiom and coherence." A finite configuration `F ∪ {x}` of `M` lies in one
strong section `N` of size `λ₀` containing `M₀` (`λ₀` is a sufficiently closed level,
Proposition 10.2, so `LS(K) ≤ λ₀`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_4_section (K : AbstractElementaryClass.{u})
    (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (F : Set M.carrier) (hF : F.Finite) (x : M.carrier) :
    ∃ (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier)
      (f0 : Language.Embedding K.τ D.M0.carrier N.carrier) (b : N.carrier),
      K.Mem N ∧ K.Strong g ∧ K.Strong f0 ∧ Model.card N = D.lam0 ∧
      g.comp f0 = incl ∧ g b = x ∧ ∀ a ∈ F, ∃ c, g c = a := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  let covered : Set M.carrier := Set.range incl ∪ (F ∪ {x})
  have hrange : #(Set.range (⇑incl)) ≤ D.lam0 := by
    calc
      #(Set.range (⇑incl)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
      _ = Model.card D.M0 := by simp [Model.card]
      _ = D.lam0 := D.card_eq
  have hfin : #(F ∪ {x} : Set M.carrier) ≤ ℵ₀ :=
    le_of_lt (Set.Finite.mk_lt_aleph0 (hF.union (Set.finite_singleton x)))
  have hcovle : #covered ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    exact Cardinal.add_le_of_le hinf hrange (hfin.trans hinf)
  obtain ⟨N, e, hN, he, hcardN, hcover⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hcard covered hcovle
  have himg : ∀ a, ∃ b, e b = incl a := fun a => hcover (incl a) (Or.inl ⟨a, rfl⟩)
  let f0 := factorEmbedding (L := K.τ) incl e himg
  have hfac : e.comp f0 = incl := factorEmbedding_comp (L := K.τ) incl e himg
  have hf0 : K.Strong f0 := K.coherence f0 incl e hstrong he hfac
  obtain ⟨b, hb⟩ := hcover x (Or.inr (Or.inr rfl))
  exact ⟨N, e, f0, b, hN, he, hf0, hcardN, hfac, hb,
    fun a ha => hcover a (Or.inr (Or.inl ha))⟩

end
end AEC
