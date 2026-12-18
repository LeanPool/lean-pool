/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:49-50
- step: At zero axes it is pointed categoricity.
- excerpt: aec.tex 4676 "We prove the theorem by induction on the number of axes. At zero axes it
  is pointed categoricity."; 3657 "For n = 0 the boundary is empty."; 4420 "On no axes, the first
  assertion is exactly the assertion that a prescribed isomorphism of the root models is an
  isomorphism of the systems."
- note: REPAIR OF STUB DECOMPOSITION: zero-axis case of `infra_12_2_step` (Dec 15). On no axes the
  only face is `∅ = univ`, there is no proper boundary, and an exact lift is a pointed root
  isomorphism, supplied by `infra_11_9_sc_root_iso` (pointed categoricity, Proposition 10.6 with
  the fixed diagram ∆), moved to every face along the identity inclusions of `∅ = univ`. Proved Dec
  15.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_step_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {L : Set (Finset (Fin 0))} (hL : Admissible 0 L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D 0 L μ := by
  obtain ⟨T, hT, hiso⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
  refine ⟨T, hT, ?_⟩
  intro μ hμ X Y PX PY hX hY h hh
  obtain ⟨e0, he0⟩ := hiso μ hμ X Y PX PY hX hY
  have hz : ∀ t : Finset (Fin 0), t = ∅ := fun t => Subsingleton.elim _ _
  have hsX : ∀ t, Function.Surjective (X.le (Finset.empty_subset t)) := by
    intro t
    obtain rfl := hz t
    rw [X.le_refl]
    exact fun x => ⟨x, rfl⟩
  have hsY : ∀ t, Function.Surjective (Y.le (Finset.empty_subset t)) := by
    intro t
    obtain rfl := hz t
    rw [Y.le_refl]
    exact fun x => ⟨x, rfl⟩
  let eX : ∀ t, (X.vertex ∅).carrier ≃[K.τ] (X.vertex t).carrier := fun t =>
    embeddingEquivOfSurjective (X.le (Finset.empty_subset t)) (hsX t)
  let eY : ∀ t, (Y.vertex ∅).carrier ≃[K.τ] (Y.vertex t).carrier := fun t =>
    embeddingEquivOfSurjective (Y.le (Finset.empty_subset t)) (hsY t)
  have heX : ∀ t y, eX t y = X.le (Finset.empty_subset t) y := fun _ _ => rfl
  have heY : ∀ t y, eY t y = Y.le (Finset.empty_subset t) y := fun _ _ => rfl
  let e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier := fun t =>
    (eY t).comp (e0.comp (eX t).symm)
  have he : ∀ t y, e t (X.le (Finset.empty_subset t) y) = Y.le (Finset.empty_subset t) (e0 y) := by
    intro t y
    change eY t (e0 ((eX t).symm (X.le (Finset.empty_subset t) y))) = _
    rw [← heX t y, Language.Equiv.symm_apply_apply, heY]
  refine ⟨e, fun t => strong_of_equiv K (e t) (X.inK t), ?_, ?_, ?_⟩
  · intro t a
    have hX' := congrArg (fun f => f a) (PX.copy_comm (Finset.empty_subset t))
    have hY' := congrArg (fun f => f a) (PY.copy_comm (Finset.empty_subset t))
    simp only [Language.Embedding.comp_apply] at hX' hY'
    rw [← hX', he, he0, hY']
  · intro s hs x
    exact absurd (Subsingleton.elim s Finset.univ) hs
  · intro s t hst x
    obtain rfl := hz s
    obtain rfl := hz t
    rw [X.le_refl, Y.le_refl]
    rfl

end
end AEC
