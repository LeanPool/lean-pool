/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapCode
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapSymm
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapRealize

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: symmetry for the last two entries: if `y` is freely realized over the earlier entries `l`,
  and `z` is outside a size-λ₀ model holding the copy of M₀, `l` and `y`, then `y` is outside some
  size-λ₀ model holding the copy of M₀, `l` and `z` (in an amalgam with the section).
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the
  underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the
  indicated permutation of coordinates."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the only non-formal content of
  `infra_10_3_sem_perm_swap`. Open: it is the binary symmetry clause of Proposition 6.12 (with
  associativity, to pass the earlier entries `l`), proved in the single-model scheme
  (`proposition_6_12`, clauses 3 and 4, AEC/Section6/ProductTied.lean). It does not follow from the
  fields of `MinimalData` with `RealizesStrong` alone: those give one Galois type for each
  nonalgebraic extension of p₀ over each size-λ₀ model (`unique_ext`), but the witnessing model for
  `z` need not contain the witnessing model for `y`, so comparing the two orders needs Proposition
  6.12's independence of choices and symmetry. Bridge plan (to be split once its statements are
  fixed): (a) code the section and the copy of M₀ as level-λ₀ objects of
  `(singleModelDataOfCategorical K).scheme` (`SMObject.ofModel`, λ₀ eligible by `hD0`; tuples by
  `pointsOver`); (b) Proposition 10.2's last sentence, "This extension is its free lift": a
  realization of p₀ outside a size-λ₀ model is a tied free lift of p₀ (`IsTiedFreeMixed`), by Lemma
  10.1 and `unique_ext`; (c) the two configurations are tied products `(tp(l) ⊗ p₀) ⊗ p₀`
  (`IsProductTied`); (d) clauses 3 and 4 of `proposition_6_12` at level λ₀ (`lamClosed_wide_lt`
  places λ₀ in its tail for σ = ℵ₀) give the same Galois type with the last two coordinates
  exchanged; (e) a tied product realizes the swapped configuration (Lemma 10.1), and the Galois
  identification gives the amalgam with the section.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): now the assembly of the bridge (a)–(e):
  `infra_10_3_swap_code` (a), `infra_10_3_swap_free` (b) and `infra_10_3_swap_free_out` (b'),
  `infra_10_3_swap_product` (c), `infra_10_3_swap_symm` (d), `infra_10_3_swap_realize` (e). The
  configuration (l, y, z) is the tied product (tp(l) ⊗ p₀) ⊗ p₀ by (c) twice, (d) exchanges y and
  z, and (e) reads the exchanged tuple back as a configuration. The first step's witness comes from
  the `snoc` case of `SemProductIn` (for l = [], the copy of M₀ itself, by nonalgebraicity).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_tail (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (l : List S.carrier) (y z : S.carrier),
      K.Mem S → K.Strong fS → Model.card S = D.lam0 →
      D.SemProductIn S fS (l ++ [y]) → D.realizes S fS z →
      (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ w ∈ (l ++ [y]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h z) →
      ∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ w ∈ (l ++ [z]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h y := by
  classical
  intro S fS l y z hS hfS hSc hprod hz hwit
  -- the product equivalences Fin n ⊕ PUnit ≃ Fin (n + 1)
  have hE : ∀ n : ℕ, ∃ E : ULift.{u} (Fin n) ⊕ PUnit.{u+1} ≃ ULift.{u} (Fin (n + 1)),
      (∀ i, E (Sum.inl i) = ⟨i.down.castSucc⟩) ∧ ∀ j, E (Sum.inr j) = ⟨Fin.last n⟩ := by
    intro n
    refine ⟨(Equiv.sumCongr Equiv.ulift (Equiv.ofUnique PUnit.{u+1} (Fin 1))).trans
      (finSumFinEquiv.trans Equiv.ulift.symm), fun i => ?_, fun j => ?_⟩
    · rfl
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
      congr 1
  -- the copy of M₀, the section, and a reference realization of p₀
  obtain ⟨iS, hiS⟩ := infra_10_3_swap_code K D hD0 D.M0 S D.inM0 hS D.card_eq hSc fS hfS
  obtain ⟨H, g, b, hH, hg, hHc, hb, hbout⟩ :=
    D.exists_ext D.M0 (Language.Embedding.refl K.τ D.M0.carrier) D.inM0
      (K.strong_refl _ D.inM0) D.card_eq
  rw [Language.Embedding.comp_refl] at hb
  obtain ⟨iH, hiH⟩ := infra_10_3_swap_code K D hD0 D.M0 H D.inM0 hH D.card_eq hHc g hg
  -- the earlier configuration (l, y)
  have hy : D.realizes S fS y ∧ (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ w ∈ l, ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h y) := by
    generalize hL : l ++ [y] = L at hprod
    cases hprod with
    | nil => simp at hL
    | single a ha =>
      obtain ⟨h1, h2⟩ := List.append_inj' (hL.trans (List.nil_append [a]).symm) rfl
      subst h1
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      refine ⟨ha, S, Language.Embedding.refl K.τ S.carrier, D.M0,
        Language.Embedding.refl K.τ D.M0.carrier, fS, hS, D.inM0, K.strong_refl _ hS,
        K.strong_refl _ D.inM0, hfS, D.card_eq, ?_, by simp, ?_⟩
      · rw [Language.Embedding.refl_comp, Language.Embedding.comp_refl]
      · intro d hd
        have h0 := (hreal D.M0 S (Language.Embedding.refl K.τ D.M0.carrier) fS d D.inM0 hS
          (K.strong_refl _ D.inM0) hfS).2
        rw [Language.Embedding.comp_refl] at h0
        exact D.nonalgebraic d (h0 (by simpa [hd] using ha))
    | snoc xs x hxs hx hw =>
      obtain ⟨h1, h2⟩ := List.append_inj' hL rfl
      subst h1
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      exact ⟨hx, hw⟩
  obtain ⟨hyr, W1, h1, B1, d01, dW1, hW1, hB1, hh1, hd01, hdW1, hB1c, hc1, hin1, hout1⟩ := hy
  -- Fin-indexed forms
  set k := l.length with hk
  set v : Fin k → S.carrier := fun i => l.get i with hv
  have hvy : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ => S.carrier) v y i ∈ l ++ [y] := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [hv]
  obtain ⟨E1, hE1l, hE1r⟩ := hE k
  obtain ⟨E2, hE2l, hE2r⟩ := hE (k + 1)
  have hc1' := infra_10_3_swap_product K D hD0 hreal S hS hSc fS iS hfS hiS k v y hyr
    ⟨W1, h1, B1, d01, dW1, hW1, hB1, hh1, hd01, hdW1, hB1c, hc1,
      fun i => hin1 _ (by simp [hv]), hout1⟩
    H hH hHc g b iH hg hb hiH E1 hE1l (hE1r _)
  obtain ⟨W2, h2, B2, d02, dW2, hW2, hB2, hh2, hd02, hdW2, hB2c, hc2, hin2, hout2⟩ := hwit
  have hc2' := infra_10_3_swap_product K D hD0 hreal S hS hSc fS iS hfS hiS (k + 1)
    (Fin.snoc (α := fun _ => S.carrier) v y) z hz
    ⟨W2, h2, B2, d02, dW2, hW2, hB2, hh2, hd02, hdW2, hB2c, hc2,
      fun i => hin2 _ (hvy i), hout2⟩
    H hH hHc g b iH hg hb hiH E2 hE2l (hE2r _)
  have hsym := infra_10_3_swap_symm K D hD0 S hS hSc fS iS hfS hiS k v y z
    (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => SMObject.ofModelEquiv H hH hHc b))
    rfl (by exact Cardinal.mk_le_aleph0 (α := PUnit.{u+1}))
    E1 E2 hE1l hE1r hE2l hE2r hc1' hc2'
  obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc, hin, hout⟩ :=
    infra_10_3_swap_realize K D hD0 hreal S hS hSc fS iS hfS hiS (k + 1)
      (Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v z) y)
      H hH hHc g b iH hg hb hiH
      (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i =>
        SMObject.ofModelEquiv S hS hSc ((Fin.snoc (α := fun _ => S.carrier) v y) i.down)))
      (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i =>
        SMObject.ofModelEquiv S hS hSc ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α :=
        fun _ => S.carrier) v y) z) i.down)))
      E2 (Equiv.refl _) rfl rfl (Cardinal.mk_le_aleph0 (α :=
        ULift.{u} (Fin (k + 1)))) hc2' (hE2r _).symm hsym
  refine ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc, ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨i, rfl⟩ := List.get_of_mem hw
      simpa [hv] using hin i.castSucc
    · simp only [List.mem_singleton] at hw
      subst hw
      simpa using hin (Fin.last k)
  · simpa using hout

end
end AEC
