/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7KnownProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7SameType

/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: source/openai-tex/build/sections/10-geometry.tex:315-320
- step: Each realization is outside that model by Lemma 10.1.
- excerpt: Proof. A product can be witnessed by successive free realizations in models containing
  all preceding entries. Each realization is outside that model by Lemma 10.1. Its point set is
  relatively closed, so the realization is outside the geometric span of P (B) and the earlier
  entries. This proves one implication.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_7_free_later_long (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) (hT5 : ∃ T5 : Set Cardinal.{u},
      EligibleSubclass W.eligible T5) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ∃ T : Set Cardinal.{u}, StrongTail W.eligible T ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        C.IsLargeObject T lam B → K.Mem B.M → K.Mem N → K.Strong g → Model.card N = Model.card B.M →
        ∀ xs : List N.carrier, 2 ≤ xs.length → (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
            ∀ i : Fin xs.length, i.val ≠ 0 →
              ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
                (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N'.carrier)
                (b : Language.Embedding K.τ B.M.carrier M'.carrier),
                K.Mem N' ∧ K.Mem M' ∧ K.Strong h ∧ K.Strong k ∧ K.Strong b ∧
                (∀ x, k (b x) = h (g x)) ∧
                (∀ j : Fin xs.length, j < i → ∃ y, k y = h (xs.get j)) ∧
                ∀ y, k y ≠ h (xs.get i) := by
  obtain ⟨l1, hl1, hkp⟩ := infra_10_7_known_product K D hD hD0 hls0 W hW hlev hne C hPS
  obtain ⟨l2, hl2, T, hT, -, hst⟩ := infra_10_7_same_type K D hD hD0 hls0 W hW hlev hne C hT5
  refine ⟨max l1 l2, lt_max_of_lt_left hl1, T, hT, ?_⟩
  intro B N g hBW hB hN hg hNc xs hlen hpts hindep i hi
  obtain ⟨N₀, g₀, ys, hN₀, hg₀, hcN₀, hlen', hreal, hwit⟩ :=
    hkp T B (hBW.mono (le_max_left _ _)) hB xs.length
  obtain ⟨N', h, h₀, hN', hh, hh₀, hcomm, hmap⟩ :=
    hst B N g (hBW.mono (le_max_right _ _)) hB hN hg hNc xs hpts hindep N₀ g₀ ys hN₀ hg₀ hcN₀ hlen'
      hreal hwit
  have key : ∀ j : Fin xs.length, h (xs.get j) = h₀ (ys.get (Fin.cast hlen'.symm j)) := by
    intro j
    have := List.getElem_of_eq hmap (i := j.val) (by simp)
    simpa using this
  obtain ⟨M', k, b, hM', hk, hb, hkb, hprev, hout⟩ := hwit (Fin.cast hlen'.symm i)
  refine ⟨N', h, M', h₀.comp k, b, hN', hM', hh, K.strong_trans k h₀ hk hh₀, hb, ?_, ?_, ?_⟩
  · intro x
    simp only [Language.Embedding.comp_apply, hkb, hcomm]
  · intro j hj
    obtain ⟨y, hy⟩ := hprev (Fin.cast hlen'.symm j) hj
    exact ⟨y, by simp only [Language.Embedding.comp_apply, hy, key j]⟩
  · intro y hy
    apply hout y
    apply h₀.injective
    rw [← key i]
    simpa only [Language.Embedding.comp_apply] using hy

end
end AEC
