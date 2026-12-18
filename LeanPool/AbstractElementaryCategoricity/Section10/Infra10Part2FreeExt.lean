/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalTypeDefs
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2SeedAt
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2TestingAt

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:57-58
- step: A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1.
- excerpt: Suppose that no nonalgebraic singleton type at this level is minimal in the stated
  sense. A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1. ... Freely
  extend each of the two split types to that base. Their restrictions to the splitting model are
  different, so they remain different, and Lemma 10.1 keeps them nonalgebraic.
- note: the free extension of `p` to `B` is taken at a larger sufficiently closed level µ (mixed
  free extension, `infra_10_2_seed_at`, realized outside `B`), cut to a λ₀-section, and identified
  with `p` over `A` by bounded testing at the closed level λ₀ (`infra_10_2_testing_at`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Every nonalgebraic λ₀-type over `A` has a nonalgebraic extension over any strong λ₀-extension
`B` of `A`, witnessed by a map of realizing models. -/
theorem infra_10_2_free_ext (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {A B : Model K.τ} (hA : K.Mem A)
    (hB : K.Mem B) (hAc : Model.card A = lam0) (hBc : Model.card B = lam0)
    (e : Language.Embedding K.τ A.carrier B.carrier) (he : K.Strong e) (p : LamType K lam0 A) :
    ∃ q : LamType K lam0 B, LamType.WExt e p q := by
  classical
  have hCL := hL.closedLevel
  have hinf : aleph0 ≤ lam0 := hL.1.le
  have hls0 : ls K ≤ lam0 := hCL.ls_lt.le
  obtain ⟨μ, hμle, hμ⟩ := exists_lamClosedLevel K (Order.succ lam0)
  have hlμ : lam0 < μ := (Order.lt_succ lam0).trans_le hμle
  obtain ⟨Bm, ι, hBm, hι, hBmc⟩ := exists_extend_to_card K (singleModelDataOfCategorical K).E
    lam0 μ hinf hls0 hlμ.le hCL.cat B hB hBc
  obtain ⟨H, g, b, hH, hg, hHc, hout, hJ⟩ := infra_10_2_seed_at K lam0 hL μ hμ hlμ Bm hBm hBmc A
    (ι.comp e) hA (K.strong_trans _ _ he hι) hAc p.N p.g p.c p.mem p.strong p.card p.out
  -- a λ₀-section of `H` containing the image of `B` and the realization (aec.tex 2802)
  obtain ⟨S, t, hS, ht, hSc, hcovS⟩ := exists_strong_hull_exact_card K lam0 hls0 hinf H hH
    (by rw [hHc]; exact hlμ.le) (Set.range (g.comp ι) ∪ {b}) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hBc.le
      · rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hinf)
  have hk : ∀ y, ∃ z, t z = (g.comp ι) y := fun y => hcovS _ (Or.inl ⟨y, rfl⟩)
  obtain ⟨b', hb'⟩ := hcovS b (Or.inr rfl)
  let k := factorEmbedding (g.comp ι) t hk
  have hks : K.Strong k := strongFactorEmbedding (g.comp ι) t (K.strong_trans _ _ hι hg) ht hk
  have htk : ∀ y, t (k y) = g (ι y) := fun y =>
    congrArg (fun f => f y) (factorEmbedding_comp (g.comp ι) t hk)
  let q : LamType K lam0 B := ⟨S, k, b', hS, hks, hSc, fun y hy => hout (ι y) (by
    rw [← htk, hy, hb'])⟩
  -- bounded testing at λ₀ identifies the realizations over `A`
  have hsmall : (singleModelDataOfCategorical K).g aleph0 + ls K < lam0 :=
    Cardinal.add_lt_of_lt hinf (hCL.g_lt le_rfl hL.1) hCL.ls_lt
  obtain ⟨P, h, h₀, hP, hh, hh₀, -, hcomm, hc⟩ := infra_10_2_testing_at K lam0 hL lam0 hCL A S p.N
    hAc hSc p.card hA (k.comp e) p.g hS p.mem (K.strong_trans _ _ he hks) p.strong 1
    (fun _ => b') (fun _ => p.c) (fun β hβ Z => by
      have JA := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) lam0 t ht
        (fun _ : Fin 1 => b') (fun _ : Fin 1 => b) (fun _ => hb')
        ((k.comp e) ∘ Z) (g ∘ (ι.comp e) ∘ Z) (fun z => by
          simp only [Function.comp_apply, Language.Embedding.comp_apply]; exact htk _)
      exact JA.trans hH (fun ρ h0 hρ => by rw [hHc]; exact (hCL.t_lt h0 hρ).le.trans hlμ.le)
        (hJ β (lt_of_le_of_lt hβ hsmall) Z))
  have hext : LamType.Extends e p q :=
    ⟨P, h₀, h, hP, hh₀, hh, fun x => (hcomm x).symm, (hc 0).symm⟩
  obtain ⟨q', hq', -⟩ := hext.toWExt hL
  exact ⟨q', hq'⟩

end
end AEC
