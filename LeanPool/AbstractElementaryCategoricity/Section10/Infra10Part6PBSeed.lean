/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBSeedLift
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StTestingLevel

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:288-289
- step: Existence of p^B is mixed free extension of p₀, and Lemma 10.1 gives nonalgebraicity.
- note: over a model `Bm` at a sufficiently closed level µ > λ₀ with a strong copy of `M₀`, a
  realization of `p₀` outside `Bm` in an extension at level µ. Restrict to a λ₀-section `A ⊆ Bm`
  containing the copy, take the nonalgebraic extension of `p₀` over `A` (Proposition 10.2), lift it
  freely to `Bm` (`infra_10_6_pB_seed_lift`); its restriction to `A` agrees with the original on
  every test below λ₀, so the bounded testing theorem at the closed level λ₀ (Theorem 4.11(2))
  identifies the two over `A` and the lift realizes `p₀` (Definition 10.3: "a ∈ P(M) means that in
  a strong section N ≤_K M of size λ₀ containing M₀ ∪ {a}, the type tp(a/M₀) is p₀").
- excerpt: Existence of $ p^{B}$ is mixed free extension of $ p_{0},$ and Lemma 10.1 gives
  nonalgebraicity.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_6_pB_seed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : D.lam0 < μ)
    (Bm : Model K.τ) (c : Language.Embedding K.τ D.M0.carrier Bm.carrier) (hBm : K.Mem Bm)
    (hc : K.Strong c) (hBc : Model.card Bm = μ) :
    ∃ (H : Model K.τ) (g : Language.Embedding K.τ Bm.carrier H.carrier) (b : H.carrier),
      K.Mem H ∧ K.Strong g ∧ Model.card H = μ ∧ (∀ y, g y ≠ b) ∧ D.realizes H (g.comp c) b := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hls0 : ls K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  -- a λ₀-section `A` of `Bm` containing the copy of `M₀`
  obtain ⟨A, sA, hA, hsA, hAc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf Bm hBm
    (by rw [hBc]; exact hlμ.le) (Set.range c) (Cardinal.mk_range_le.trans D.card_eq.le)
  have hcm : ∀ m, ∃ y, sA y = c m := fun m => hcov _ ⟨m, rfl⟩
  let fa := factorEmbedding c sA hcm
  have hfa : K.Strong fa := strongFactorEmbedding c sA hc hsA hcm
  have hfac : sA.comp fa = c := factorEmbedding_comp c sA hcm
  -- the nonalgebraic extension of `p₀` over `A` (Proposition 10.2)
  obtain ⟨N₀, gN, a, hN₀, hgN, hN₀c, hreal, hout⟩ := D.exists_ext A fa hA hfa hAc
  -- its mixed free extension to `Bm`, realized outside `Bm` (Theorem 6.10, Lemma 10.1)
  obtain ⟨H, g, b, hH, hg, hHc, hbout, hJ⟩ := infra_10_6_pB_seed_lift K D hD0 μ hμ hlμ Bm hBm hBc
    A sA hA hsA hAc N₀ gN a hN₀ hgN hN₀c hout
  refine ⟨H, g, b, hH, hg, hHc, hbout, ?_⟩
  -- a λ₀-section `H'` of `H` containing the image of `A` and `b`
  have hHl : D.lam0 ≤ Model.card H := by rw [hHc]; exact hlμ.le
  obtain ⟨H', sH, hH', hsH, hH'c, hcovH⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf H hH
    hHl (Set.range (g.comp sA) ∪ {b}) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hAc.le
      · rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hinf)
  have hcA : ∀ x, ∃ y, sH y = (g.comp sA) x := fun x => hcovH _ (Or.inl ⟨x, rfl⟩)
  let gA := factorEmbedding (g.comp sA) sH hcA
  have hgsA : K.Strong (g.comp sA) := K.strong_trans _ _ hsA hg
  have hgA : K.Strong gA := strongFactorEmbedding (g.comp sA) sH hgsA hsH hcA
  have hgAc : sH.comp gA = g.comp sA := factorEmbedding_comp (g.comp sA) sH hcA
  obtain ⟨b', hb'⟩ := hcovH b (Or.inr rfl)
  -- the two realizations over `A` agree on every test below λ₀, hence are identified (Thm 4.11(2))
  have hH'm : ∀ ρ, aleph0 ≤ ρ → ρ < D.lam0 →
      (singleModelDataOfCategorical K).D.t ρ ≤ Model.card H := fun ρ h0 hρ =>
    (hD0.closedLevel.t_lt h0 hρ).le.trans hHl
  obtain ⟨N', h, h₀, hN', hh, hh₀, -, hcomm, hmap⟩ :=
    infra_10_7_st_testing_level K D hD0 D.lam0 hD0.closedLevel A H' N₀ hAc hH'c hN₀c hA gA gN hH'
      hN₀ hgA hgN 1 (fun _ => b') (fun _ => a) (by
        intro β hβ Z
        have hβl : #β < D.lam0 :=
          hβ.trans_lt (Cardinal.add_lt_of_lt hinf (hD0.closedLevel.g_lt le_rfl hD0.1)
            hD0.closedLevel.ls_lt)
        have J1 := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) D.lam0 sH hsH
          (fun _ : Fin 1 => b') (fun _ : Fin 1 => b) (fun _ => hb') (gA ∘ Z) (g ∘ sA ∘ Z)
          (fun z => congrArg (fun e => e (Z z)) hgAc)
        exact J1.trans hH hH'm (hJ β hβl Z))
  -- transport `p₀` along the identification (Definition 10.3; strong maps preserve and reflect P)
  have hgAfa : K.Strong (gA.comp fa) := K.strong_trans _ _ hfa hgA
  have hgNfa : K.Strong (gN.comp fa) := K.strong_trans _ _ hfa hgN
  have r1 : D.realizes N' (h₀.comp (gN.comp fa)) (h₀ a) :=
    (D.realizes_strong hD (gN.comp fa) h₀ hN₀ hN' hgNfa hh₀ a).mpr hreal
  have e1 : h₀.comp (gN.comp fa) = h.comp (gA.comp fa) := by
    ext m; exact (hcomm (fa m)).symm
  rw [e1, show h₀ a = h b' from (hmap 0).symm] at r1
  have r2 : D.realizes H' (gA.comp fa) b' :=
    (D.realizes_strong hD (gA.comp fa) h hH' hN' hgAfa hh b').mp r1
  have r3 := (D.realizes_strong hD (gA.comp fa) sH hH' hH hgAfa hsH b').mpr r2
  have e2 : sH.comp (gA.comp fa) = g.comp c := by
    ext m
    change sH (gA (fa m)) = g (c m)
    rw [← hfac]
    exact congrArg (fun e => e (fa m)) hgAc
  rw [e2, hb'] at r3
  exact r3

end
end AEC
