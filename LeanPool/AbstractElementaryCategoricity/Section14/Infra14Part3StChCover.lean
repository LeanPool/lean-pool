/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:329-336
- step: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so
  these unions are the two original systems.
- excerpt: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so
  these unions are the two original systems.

Reading off the chain (aec.tex 5284): the stages form a chain, so they are directed; every point is
some enumeration value below some α_i, and the next index after i is a successor index whose
requested segment contains it. REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_ch_cover {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (J : Type u) [LinearOrder J] [WellFoundedLT J] (hnomax : ∀ i : J, ∃ j, i < j)
    (α : J → κ.ord.ToType) (hα : Monotone α) (hcof : ∀ a, ∃ i, a < α i)
    (eX : ∀ t, κ.ord.ToType → (X.vertex t).carrier) (eY : ∀ t, κ.ord.ToType → (Y.vertex t).carrier)
    (heX : ∀ t, Function.Surjective (eX t)) (heY : ∀ t, Function.Surjective (eY t))
    (S : J → LiftStage D PX PY h HX HY A κ) (hle : ∀ i j, i ≤ j → (S i).Le (S j))
    (hreqX : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eX t a ∈ Set.range ((S i).intoX.onVertex t))
    (hreqY : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eY t a ∈ Set.range ((S i).intoY.onVertex t)) :
    (∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k)) ∧
      (∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x) ∧
      ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y := by
  have hsucc : ∀ i : J, ∃ i', i < i' ∧ ∀ k, k < i' → k ≤ i := by
    intro i
    obtain ⟨j, hj⟩ := hnomax i
    have hne : ({k | i < k} : Set J).Nonempty := ⟨j, hj⟩
    refine ⟨(wellFounded_lt (α := J)).min _ hne, (wellFounded_lt (α := J)).min_mem _ hne,
      fun k hk => ?_⟩
    by_contra hki
    exact (wellFounded_lt (α := J)).not_lt_min _ (show k ∈ {k | i < k} from not_le.1 hki) hk
  have hcov : ∀ a, ∃ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∧ a < α i := by
    intro a
    obtain ⟨i, hi⟩ := hcof a
    obtain ⟨i', hii', hmx⟩ := hsucc i
    exact ⟨i', ⟨i, hii', hmx⟩, hi.trans_le (hα hii'.le)⟩
  refine ⟨fun i j => ⟨max i j, hle _ _ (le_max_left _ _), hle _ _ (le_max_right _ _)⟩, ?_, ?_⟩
  · intro t x
    obtain ⟨a, rfl⟩ := heX t x
    obtain ⟨i, hi, ha⟩ := hcov a
    obtain ⟨y, hy⟩ := hreqX i hi t a ha
    exact ⟨i, y, hy⟩
  · intro t y
    obtain ⟨a, rfl⟩ := heY t y
    obtain ⟨i, hi, ha⟩ := hcov a
    obtain ⟨z, hz⟩ := hreqY i hi t a ha
    exact ⟨i, z, hz⟩

end
end AEC
