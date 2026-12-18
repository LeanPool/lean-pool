/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7PrimeAvoid
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTied
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedLevel
public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedLocalCharacter
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreePoint

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:35-37
- step: bridge step (b'): a tied free lift of p₀ (`IsTiedFreeMixed`) to any object of the
  single-model scheme is not in the image of that object: the free lift of a nonalgebraic type is
  nonalgebraic.
- excerpt: aec.tex 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\)
  there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688
  (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a
  further extension."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (b') of `infra_10_3_swap_tail` (the
  converse direction of (b) needed when a tied product is read back as a configuration of
  Definition 10.3, step (e)). No paper statement changes. Proved (Dec 15): p₀ coded over M₀ is
  nonalgebraic (`RealizesStrong` reflects realization along `fH` to M₀, contradicting
  `D.nonalgebraic`), so Lemma 10.1 (`infra_10_1_remaining`, with an approximation sequence from
  `infra_78_exists_seq_ge` at σ = ℵ₀) makes its tied free lift nonalgebraic.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_free_out (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) =
        (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (μ : Cardinal.{u}) (hμ : μ ∈ (singleModelDataOfCategorical K).eligible)
      (B : (singleModelDataOfCategorical K).scheme.Object μ hμ)
        (f : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
          hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hμ B))
      (qB : TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hμ B)
        (eB : PUnit.{u+1} ≃ qB.idx),
      IsTiedFreeMixed f (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ =>
        (SMObject.ofModelEquiv H hH hHc) b)) qB eB →
      ∀ x, qB.incl.onVertex PUnit.unit x ≠ (qB.val (eB PUnit.unit)).2 := by
  classical
  intro H hH hHc fH b iH hfH hb hiH μ hμ B f qB eB hT
  let P := singleModelDataOfCategorical K
  have hL0 : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hrec1 : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
  have hνμ : D.lam0 ≤ μ := by
    have a := P.scheme.vertex_card hL0 (SMObject.ofModel D.M0 D.inM0 D.card_eq) PUnit.unit
    have b' := P.scheme.vertex_card hμ B PUnit.unit
    exact a.symm.le.trans
      ((Cardinal.mk_le_of_injective (f.onVertex PUnit.unit).injective).trans b'.le)
  let p := pointsOver K D hD0 iH trivial (idx := PUnit.{u+1})
    (fun _ => (SMObject.ofModelEquiv H hH hHc) b)
  have hp : ∀ (i : p.idx)
      (x' : ((P.scheme.asSystem hL0 (SMObject.ofModel D.M0 D.inM0 D.card_eq)).obj (p.val
        i).1).carrier),
      p.incl.onVertex (p.val i).1 x' ≠ (p.val i).2 := by
    intro i x' hx
    let m : D.M0.carrier := (SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq).symm x'
    have hxm : x' = (SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m :=
      ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq).apply_symm_apply x').symm
    have h1 : iH.onVertex PUnit.unit x' = (SMObject.ofModelEquiv H hH hHc) b := hx
    rw [hxm, hiH m] at h1
    have h2 : fH m = b := (SMObject.ofModelEquiv H hH hHc).injective h1
    have h3 := (hreal D.M0 H (Language.Embedding.refl K.τ D.M0.carrier) fH m D.inM0 hH
      (K.strong_refl D.M0 D.inM0) hfH).mpr
    have h4 : D.realizes H ((fH).comp (Language.Embedding.refl K.τ D.M0.carrier)) (fH m) := by
      rw [h2]; exact hb
    exact D.nonalgebraic m (h3 h4)
  obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hL0 hrec1
    (Order.succ_le_of_lt h0) p rfl (by
      change #(PUnit.{u + 1}) ≤ ℵ₀
      exact Cardinal.mk_le_aleph0) (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
  have hfreeM : General.IsTiedFreeMixed f p qB eB :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  intro x hx
  exact infra_10_1_remaining P.scheme P.isWorkingPackage f trivial hνμ p qB eB
    ⟨Equiv.refl _⟩ hp seq hlong ht hfreeM (eB PUnit.unit) x hx

end
end AEC
