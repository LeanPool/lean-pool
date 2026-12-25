/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtDefs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the limit step: the coherent union of a chain of stages, mapped into the ambient
- excerpt: aec.tex 3062 "At limits take the coherent unions."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart
  of `infra_712_limit`. Proved (Dec 8): `general_54_directed_union` (union bounded through the
  ambient, no index bound — REPAIR OF STUB DECOMPOSITION) (identity law from injectivity), the map
  into the ambient by its universal property, as in `infra_78s_el_cocone`.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) limit step (scheme).** -/
theorem infra_713s_wt_limit {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (N : W.Object μ hμ) (ι : Type u) [LinearOrder ι] [Nonempty ι] :
    ∀ (M : ι → W.Object μ hμ)
      (m : ∀ {i j : ι}, i ≤ j → SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ (M j))),
      (∀ {i j : ι} (h : i ≤ j), W.permitted (X := M i) (Y := M j) (m h)) →
      (∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (v : S.Vertex),
        ((m hjk).onVertex v).comp ((m hij).onVertex v) = (m (hij.trans hjk)).onVertex v) →
      ∀ (g : ∀ i, SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ N)),
        (∀ i, W.permitted (X := M i) (Y := N) (g i)) →
        (∀ {i j : ι} (hij : i ≤ j) (v : S.Vertex),
          ((g j).onVertex v).comp ((m hij).onVertex v) = (g i).onVertex v) →
        ∃ (U : W.Object μ hμ) (u : ∀ i, SystemArrow K S (W.asSystem hμ (M i)) (W.asSystem hμ U))
          (h : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ N)),
          (∀ i, W.permitted (X := M i) (Y := U) (u i)) ∧ W.permitted (X := U) (Y := N) h ∧
          (∀ {i j : ι} (hij : i ≤ j) (v : S.Vertex),
            ((u j).onVertex v).comp ((m hij).onVertex v) = (u i).onVertex v) ∧
          (∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (u i).onVertex v y = x) ∧
          ∀ i (v : S.Vertex), (h.onVertex v).comp ((u i).onVertex v) = (g i).onVertex v := by
  intro M m hm hcomp g hg hgc
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the self-steps are idempotent injective arrows, hence identities
  have hid : ∀ i, (fun i j (h : i ≤ j) => m h) i i le_rfl = SystemArrow.refl _ := fun i => by
    apply SystemArrow.ext; intro v; ext x
    exact ((m (le_refl i)).onVertex v).injective (DFunLike.congr_fun (hcomp (le_refl i)
      (le_refl i) v) x)
  have htr : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (m hij) (m hjk) = m (hij.trans hjk) :=
    fun i j k hij hjk => SystemArrow.ext fun v => hcomp hij hjk v
  -- the union has size μ: it embeds into the common ambient `N` (aec.tex 3062 "maintain a
  -- common ambient"), so no bound on the index set is needed.
  -- REPAIR OF STUB DECOMPOSITION (Dec 8): the former hypothesis `#ι ≤ μ` is dropped; the
  -- pre-chain only knows `#(Σ i, L.indexAt i) < μ`, and empty entries can make `L.δ` long.
  have hcov : ∀ v, ∃ A : Set (Σ i, ((W.asSystem hμ (M i)).obj v).carrier), #A ≤ μ ∧
      ∀ i (x : ((W.asSystem hμ (M i)).obj v).carrier), ∃ p, p ∈ A ∧
        ∃ (k : ι) (hik : i ≤ k) (hpk : p.1 ≤ k), (m hik).onVertex v x = (m hpk).onVertex v p.2 := by
    intro v
    let G : (Σ i, ((W.asSystem hμ (M i)).obj v).carrier) → ((W.asSystem hμ N).obj v).carrier :=
      fun p => (g p.1).onVertex v p.2
    let r : Set.range G → (Σ i, ((W.asSystem hμ (M i)).obj v).carrier) :=
      fun y => Classical.choose y.property
    have hr : ∀ y, G (r y) = y.val := fun y => Classical.choose_spec y.property
    refine ⟨Set.range r, ?_, fun i x => ?_⟩
    · calc #(Set.range r) ≤ #(Set.range G) := Cardinal.mk_range_le
        _ ≤ #((W.asSystem hμ N).obj v).carrier := Cardinal.mk_subtype_le _
        _ = μ := W.vertex_card hμ N v
    · let y : Set.range G := ⟨G ⟨i, x⟩, ⟨i, x⟩, rfl⟩
      refine ⟨r y, ⟨y, rfl⟩, max i (r y).1, le_max_left _ _, le_max_right _ _, ?_⟩
      apply ((g (max i (r y).1)).onVertex v).injective
      have h1 := DFunLike.congr_fun (hgc (le_max_left i (r y).1) v) x
      have h2 := DFunLike.congr_fun (hgc (le_max_right i (r y).1) v) (r y).2
      rw [Language.Embedding.comp_apply] at h1 h2
      rw [h1, h2]
      exact (hr y).symm
  obtain ⟨U, u, hu, huc, hcovU, univ⟩ := General.general_54_directed_union W hW hμ ι M
    (fun i j h => m h) (fun i j h => hm h) hid htr hcov
  obtain ⟨h, hh, hhc⟩ := univ hμ N g hg (fun i j hij => SystemArrow.ext fun v => hgc hij v) le_rfl
  exact ⟨U, u, h, hu, hh, fun hij v => congrArg (fun e => e.onVertex v) (huc _ _ hij), hcovU,
    fun i v => congrArg (fun e => e.onVertex v) (hhc i)⟩

end
end AEC
