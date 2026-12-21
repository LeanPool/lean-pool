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
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapFree
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapCode
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreePoint
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapFree

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/06-calculus.tex:571-578
- step: bridge step (c): a configuration of Definition 10.3 (entries `v` in a size-λ₀ model B ≥ M₀
  of an amalgam, the new entry `x` a realization of p₀ outside B) is the tied product `tp(v) ⊗ p₀`
  (`IsProductTied`) of the coded tuples over the coded copy of M₀.
- excerpt: aec.tex 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $,
  realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The
  joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices.";
  3961 "A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0
  $, computed in such a section, is the product of the corresponding copies of $ p\_0 $."; 3967 "an
  identification of two copies of that type is witnessed in an amalgam"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (c) of `infra_10_3_swap_tail`. Uses (b)
  for the last entry, coding a size-λ₀ section of the amalgam as the common host. No paper
  statement changes. Proved (Dec 15): a size-λ₀ section W′ of the amalgam containing S and B
  (`exists_section_two`); the coded B with the B-preimages of `v` is the realization of tp(v), the
  coded W′ point of `x` is the tied free lift of p₀ by (b) (`infra_10_3_swap_free`), and W′ itself
  witnesses both Galois identifications.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (iS : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
      K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq)
        m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
    ∀ (k : ℕ) (v : Fin k → S.carrier) (x : S.carrier),
      D.realizes S fS x → (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ i : Fin (k), ∃ d, dW d = h (v i)) ∧ ∀ d, dW d ≠ h x) →
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) =
        (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (E : ULift.{u} (Fin k) ⊕ PUnit.{u+1} ≃ ULift.{u} (Fin (k + 1))),
      (∀ i, E (Sum.inl i) = ⟨i.down.castSucc⟩) → E (Sum.inr PUnit.unit) = ⟨Fin.last k⟩ →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i =>
        (SMObject.ofModelEquiv S hS hSc) (v i.down))) (pointsOver K D hD0 iH trivial (idx :=
        PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b))
          (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i =>
            (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v x) i.down)))
            E := by
  classical
  intro S hS hSc fS iS hfS hiS k v x hx hamal H hH hHc fH b iH hfH hb hiH E hEl hEr
  obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hv, hxout⟩ := hamal
  have hls : ls K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  obtain ⟨W', s, gS, gB, hW', hs, hgS, hgB, hW'c, hsS, hsB⟩ :=
    exists_section_two K D.lam0 hls hD0.1.le hW h dW hh hdW hSc hBc
  choose d hd using hv
  obtain ⟨iB, hiB⟩ := infra_10_3_swap_code K D hD0 D.M0 B D.inM0 hB D.card_eq hBc d0 hd0
  obtain ⟨jS, hjS⟩ := infra_10_3_swap_code K D hD0 S W' hS hW' hSc hW'c gS hgS
  obtain ⟨jB, hjB⟩ := infra_10_3_swap_code K D hD0 B W' hB hW' hBc hW'c gB hgB
  have hgSB : ∀ m, gS (fS m) = gB (d0 m) := fun m =>
    s.injective (by rw [hsS, hsB]; exact DFunLike.congr_fun hcomm m)
  have hgv : ∀ i, gS (v i) = gB (d i) := fun i => s.injective (by rw [hsS, hsB, hd])
  have hxW : D.realizes W' (gB.comp d0) (gS x) := by
    have e1 : gB.comp d0 = gS.comp fS := by
      ext m
      exact (hgSB m).symm
    rw [e1]
    exact (hreal S W' fS gS x hS hW' hfS hgS).mp hx
  have hxout' : ∀ y, gB y ≠ gS x := fun y hy => hxout y (by rw [← hsB, hy, hsS])
  have hfree := infra_10_3_swap_free K D hD0 hreal H hH hHc fH b iH hfH hb hiH B W' hB hW' hBc
    hW'c d0 gB (gS x) iB jB hd0 hgB hiB hjB hxW hxout'
  have hbase : ∀ m', jS.onVertex PUnit.unit (iS.onVertex PUnit.unit m') =
      jB.onVertex PUnit.unit (iB.onVertex PUnit.unit m') := by
    intro m'
    obtain ⟨m, rfl⟩ := (SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq).surjective m'
    rw [hiS, hjS, hiB, hjB, hgSB]
  refine ⟨pointsOver K D hD0 iB trivial (idx := ULift.{u} (Fin k))
      (fun i => SMObject.ofModelEquiv B hB hBc (d i.down)), Equiv.refl _, ?_,
    pointsOver K D hD0 jB trivial (idx := PUnit.{u+1})
      (fun _ => SMObject.ofModelEquiv W' hW' hW'c (gS x)), Equiv.refl _, hfree, ?_⟩
  · refine ⟨D.lam0, hD0.2.1, SMObject.ofModel W' hW' hW'c, jS, jB, trivial, trivial, ?_, ?_⟩
    · intro u
      cases u
      ext m'
      exact hbase m'
    · intro i
      refine Sigma.ext rfl (heq_of_eq ?_)
      change jS.onVertex PUnit.unit (SMObject.ofModelEquiv S hS hSc (v i.down)) =
        jB.onVertex PUnit.unit (SMObject.ofModelEquiv B hB hBc (d i.down))
      rw [hjS, hjB, hgv]
  · refine ⟨D.lam0, hD0.2.1, SMObject.ofModel W' hW' hW'c, jS, SystemArrow.refl _, trivial, trivial,
      ?_, ?_⟩
    · intro u
      cases u
      ext m'
      exact hbase m'
    · rintro (i | ⟨⟩)
      · have hEi : E (Sum.inl i) = ⟨i.down.castSucc⟩ := hEl i
        refine Sigma.ext rfl (heq_of_eq ?_)
        change jS.onVertex PUnit.unit (SMObject.ofModelEquiv S hS hSc
            ((Fin.snoc (α := fun _ => S.carrier) v x) (E (Sum.inl i)).down)) =
          jB.onVertex PUnit.unit (SMObject.ofModelEquiv B hB hBc (d i.down))
        rw [hEi]
        simp only [Fin.snoc_castSucc]
        rw [hjS, hjB, hgv]
      · refine Sigma.ext rfl (heq_of_eq ?_)
        change jS.onVertex PUnit.unit (SMObject.ofModelEquiv S hS hSc
            ((Fin.snoc (α := fun _ => S.carrier) v x) (E (Sum.inr PUnit.unit)).down)) =
          SMObject.ofModelEquiv W' hW' hW'c (gS x)
        rw [hEr]
        simp only [Fin.snoc_last]
        rw [hjS]

end
end AEC
