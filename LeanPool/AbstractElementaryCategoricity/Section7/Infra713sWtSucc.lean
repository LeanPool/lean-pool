/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtDefs
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralTheorem79Scheme

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the successor step: an all-dominated realization over the stage and the next mark, embedded
  into the ambient
- excerpt: aec.tex 3062 "For the first assertion, maintain a common ambient containing the original
  list and the already constructed witnessing chain. ... Theorem 7.9 supplies an all-dominated
  realization over M_i + b_i. Primeness embeds it into a compatible actual ambient over this
  tuple."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart
  of `infra_712_succ`. Proved (Dec 8): Theorem 7.9 existence and its primeness clause
  (`general_theorem_7_9_scheme`).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) successor step (scheme).** -/
theorem infra_713s_wt_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X N : W.Object μ hμ)
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
        (_hg : W.permitted (X := X) (Y := N) g) (idx : Type u) [Finite idx]
        (b' : idx → Occurrence K S (W.asSystem hμ N)),
        ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
          (hf : W.permitted (X := X) (Y := Y) f) (b : idx → Occurrence K S (W.asSystem hμ Y))
          (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N)),
          AllDominated f hf idx b ∧ W.permitted (X := Y) (Y := N) h ∧
          SystemArrow.comp f h = g ∧ ∀ k, h.mapOcc (b k) = b' k := by
  obtain ⟨T, hE, H⟩ := general_theorem_7_9_scheme W hW T5 hT5 Cl
  refine ⟨T, hE, ?_⟩
  intro μ hμT hμ X N g hg idx _ b'
  let p : TupleOver K S W hμ X := ⟨μ, hμ, N, g, hg, idx, b'⟩
  have hfin : Finite p.idx := inferInstanceAs (Finite idx)
  have hidx : #p.idx < μ := (Cardinal.lt_aleph0_of_finite p.idx).trans_le (W.eligible_infinite μ hμ)
  -- "Theorem 7.9 supplies an all-dominated realization over M_i + b_i."
  obtain ⟨Y, f, hf, b, hAll, hS⟩ := (H μ hμT X p).1 rfl hfin
  -- "Primeness embeds it into a compatible actual ambient over this tuple."
  obtain ⟨h, hh, hcomp, hb⟩ := (H μ hμT X p).2.2 rfl hidx Y f hf b hAll hS μ hμ N g hg b' le_rfl
    (SameGaloisType.refl p)
  exact ⟨Y, f, hf, b, h, hAll, hh, hcomp, hb⟩

end
end AEC
