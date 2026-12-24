/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbEngine
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEsGalois
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the mark keeps realizing p at a limit stage — the Galois type of b over X is unchanged when
  the pair X_a ≤ Y_a is moved into the union pair
- excerpt: aec.tex 2948 "with a single fixed b in all the upper objects"; 2944 "a realization b of
  the free lift of p"
- note: piece of `infra_78s_eb_limit`; the diagrams over small queries in X are preserved by the
  leg Y_a → Y_∞ (`infra_78s_es_galois`). Proved (Dec 8): the stage's mark type gives the diagrams
  of p over small queries (`infra_612s_dEq_of_sameGalois`), the leg preserves them
  (`diagram_preserved`), and `infra_78s_es_galois` concludes. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The mark type at a union.** -/
theorem infra_78s_el_galois (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible)
        {X : W.Object μ hμ} (p : TupleOver K S W hμ X), p.ν = μ → #p.idx < μ →
        ∀ {X0 Y0 Xu Yu : W.Object κ hκ}
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0))
          (lX : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Xu))
          (hlX : W.permitted (X := X0) (Y := Xu) lX)
          (lY : SystemArrow K S (W.asSystem hκ Y0) (W.asSystem hκ Yu))
          (_hlY : W.permitted (X := Y0) (Y := Yu) lY)
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          SystemArrow.comp j0 lY = SystemArrow.comp lX ju →
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) →
          SameGaloisType p ((asTuple ju hju (lY.mapOcc ∘ b0)).restrict (SystemArrow.comp ι0 lX)
            (W.comp _ _ hι0 hlX)) (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T, hT, H⟩ := infra_78s_es_galois W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ κ hμT hκT hμκ hμ hκ X p hν hpμ X0 Y0 Xu Yu ι0 hι0 j0 hj0 b0 lX hlX lY hlY ju hju hsq hg
  have hsqv : ∀ v x, lY.onVertex v (j0.onVertex v x) = ju.onVertex v (lX.onVertex v x) :=
    fun v x => DFunLike.congr_fun (congrArg (fun e => e.onVertex v) hsq) x
  refine H μ κ hμT hκT hμκ hμ p ((asTuple ju hju (lY.mapOcc ∘ b0)).restrict
    (SystemArrow.comp ι0 lX) (W.comp _ _ hι0 hlX)) (Equiv.refl _) hν rfl hpμ (fun {β} Z hβ => ?_)
  have hκ0 := W.eligible_infinite κ hκ
  have hs : #(p.idx ⊕ β) < κ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ0 (hpμ.trans hμκ) (hβ.trans hμκ)
  have D1 := infra_612s_dEq_of_sameGalois hg Z hpμ hβ
  have D2 := W.diagram_preserved Y0 Yu lY hlY
    (alignJoint (Equiv.refl _) (typeJoint (p := (asTuple j0 hj0 b0).restrict ι0 hι0) Z)) hs hs
  have D3 := W.diagram_trans _ _ _ _ _ _ D1 D2
  refine infra_613s_diagramEq_of_eq D3 (fun t => ?_) (fun t => ?_)
  · rcases t with t | t <;> rfl
  · rcases t with t | t
    · rfl
    · change (⟨(Z t).1, lY.onVertex (Z t).1 (j0.onVertex (Z t).1 (ι0.onVertex (Z t).1 (Z t).2))⟩ :
          Occurrence K S (W.asSystem hκ Yu)) =
        ⟨(Z t).1, ju.onVertex (Z t).1 (lX.onVertex (Z t).1 (ι0.onVertex (Z t).1 (Z t).2))⟩
      rw [hsqv]

end
end AEC
