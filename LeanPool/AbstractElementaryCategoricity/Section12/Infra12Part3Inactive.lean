/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2SuccInactive

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: top label inactive: every vertex is the vertex at its largest active lower label, contained
  in the largest active label u, so the prescribed map at u gives all comparisons.
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a
  proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its
  largest active lower label, which is contained in u. Thus the map at u already gives all the
  comparisons in question."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): inactive-top case of `infra_12_3_above` (aec.tex
  4680), as for `infra_12_2_succ_inactive`. Proof route: Corollary 10.10
  (`infra_12_2_inactive_bij`) makes `X_{a(s)} → X_s` and `X_u → X_top` bijective above its
  threshold; every occurrence is moved to `X_u` along these bijections, the prescribed maps commute
  with the inclusions, and the bounded diagram is carried by the strong isomorphism `h_u` and by
  the strong inclusions into the tops.
- note: INTERPRETATION (Dec 15, restating an over-strong statement): the bound σ of the compared
  diagram is infinite (`hσinf`), as in Lemma 12.3 and `infra_12_3_above`; aec.tex 1745 (Proposition
  4.2) "t(σ) > ℓ + σ a categoricity cardinal for every infinite σ" (bounded diagrams are only
  defined for infinite bounds), and 4696 "Choose an infinite cardinal σ < µ bounding the lengths of
  the lists." Proof: for n = 0 the top is the empty label, which is active; otherwise the lift of
  Theorem 12.2's inactive case (`infra_12_2_succ_inactive`, built from the map at u) is a strong
  isomorphism of the tops that carries each occurrence to its prescribed image, so the diagrams
  agree (Proposition 4.2, `of_strong`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : Finset.univ ∉ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.val).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (_hσinf : aleph0 ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i => Y.le (Finset.subset_univ _)
                (h.onFace (occ i).1.val (occ i).1.property (occ i).2))
                := by
  cases n with
  | zero =>
    exfalso
    obtain ⟨a, ha⟩ := hL.exists_largest (Finset.univ : Finset (Fin 0))
    apply htop
    rw [Finset.univ_eq_empty, ← Finset.eq_empty_of_isEmpty a]
    exact ha.1
  | succ m =>
    obtain ⟨T, hT, hlift⟩ := infra_12_2_succ_inactive K D hD hD0 hls0 m hL htop
    refine ⟨T, hT, ?_⟩
    intro μ hμ _ X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc
    obtain ⟨e, hes, -, hagree, hsq⟩ := hlift μ hμ X Y PX PY hX hY h hh
    refine SD.of_strong hσ (X.inK _) (Y.inK _) hXc hYc _ _ (e Finset.univ).toEmbedding hσinf
      (hes _) ?_
    intro i
    change e Finset.univ (X.le _ (occ i).2) = _
    rw [hsq (occ i).1.val Finset.univ (Finset.subset_univ _) (occ i).2,
      hagree (occ i).1.val (occ i).1.property (occ i).2]

end
end AEC
