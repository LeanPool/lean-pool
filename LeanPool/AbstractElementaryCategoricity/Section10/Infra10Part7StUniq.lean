/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqAmalg
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSection
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqFresh

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:327-328
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note (Dec 8, interpretation): joint diagrams compared at every test size below λ₀ (aec.tex 4078
  "the comparisons and local-character bounds used here fit below it"), not below μ.
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product
  with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $
  tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Uniqueness of products (Proposition 6.12): two equally long lists of copies of `p₀`, each
having product with the same test `Z ⊆ B` over `M₀`, have the same joint diagram with `Z`. -/
theorem infra_10_7_st_uniq (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∀ (μ : Cardinal.{u}), ClosedLevel K (singleModelDataOfCategorical K).E
      (singleModelDataOfCategorical K).D (singleModelDataOfCategorical K).g μ →
    ∀ (B : PointedModel K D), Model.card B.M = μ → K.Mem B.M →
    ∀ (N N₀ : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
      (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier),
      K.Mem N → K.Mem N₀ → K.Strong g → K.Strong g₀ →
      ∀ (u : List N.carrier) (v : List N₀.carrier) (n : ℕ) (hu : u.length = n)
        (hv : v.length = n) (β : Type u) (Z : β → B.M.carrier),
        HasProductWithOverM0 D B g u Z → HasProductWithOverM0 D B g₀ v Z →
        JointAgree (singleModelDataOfCategorical K).D D.lam0 (u.get ∘ Fin.cast hu.symm)
          (v.get ∘ Fin.cast hv.symm) (g ∘ Z) (g₀ ∘ Z) := by
  classical
  intro μ hμ B hBc hBm N N₀ g g₀ hN hN₀ hg hg₀ u v n hu hv β Z hP hP₀
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hM0c : #D.M0.carrier = D.lam0 := D.card_eq
  have hBl : D.lam0 ≤ Model.card B.M := by
    rw [← hM0c]; exact Cardinal.mk_le_of_injective B.copy.injective
  have hcardM : ∀ M : Model K.τ, D.lam0 ≤ Model.card M → ∀ ρ, aleph0 ≤ ρ → ρ < D.lam0 →
      (singleModelDataOfCategorical K).D.t ρ ≤ Model.card M :=
    fun M hM ρ h0 hρ => (hD0.closedLevel.t_lt h0 hρ).le.trans hM
  obtain ⟨N', h, A, fa, a, hN', hh, hA, hfa, ha, hAc, hac, hAZ, hprod⟩ := hP
  obtain ⟨N₀', h₀, A₀, fa₀, a₀, hN₀', hh₀, hA₀, hfa₀, ha₀, hA₀c, hac₀, hAZ₀, hprod₀⟩ := hP₀
  have hN'c : D.lam0 ≤ Model.card N' := by
    rw [← hAc]; exact Cardinal.mk_le_of_injective a.injective
  have hN₀'c : D.lam0 ≤ Model.card N₀' := by
    rw [← hA₀c]; exact Cardinal.mk_le_of_injective a₀.injective
  -- the test has size at most λ₀ (it lies in `A`)
  have hZc : #(Set.range Z) ≤ D.lam0 := by
    rw [← hAc]
    refine Cardinal.mk_le_of_injective
      (f := fun t : Set.range Z => Classical.choose (hAZ (Classical.choose t.property))) ?_
    intro t t' htt
    have e1 := Classical.choose_spec (hAZ (Classical.choose t.property))
    have e2 := Classical.choose_spec (hAZ (Classical.choose t'.property))
    have z1 := Classical.choose_spec t.property
    have z2 := Classical.choose_spec t'.property
    apply Subtype.ext
    rw [← z1, ← z2]
    apply g.injective; apply h.injective
    rw [← e1, ← e2]
    exact congrArg a htt
  -- a λ₀-section `C` of `B` containing the copy of `M₀` and `Z`
  obtain ⟨C, sC, hC, hsC, hCc, hcovC⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf B.M
    hBm hBl (Set.range B.copy ∪ Set.range Z) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ hZc)
      exact Cardinal.mk_range_le.trans hM0c.le)
  have hcm' : ∀ m, ∃ y, sC y = B.copy m := fun m => hcovC _ (Or.inl ⟨m, rfl⟩)
  let fm := factorEmbedding B.copy sC hcm'
  have hfm : ∀ m, sC (fm m) = B.copy m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp B.copy sC hcm')
  have hfms : K.Strong fm := strongFactorEmbedding B.copy sC B.copy_strong hsC hcm'
  let cz : β → C.carrier := fun z => Classical.choose (hcovC _ (Or.inr ⟨z, rfl⟩))
  have hcz : ∀ z, sC (cz z) = Z z := fun z => Classical.choose_spec (hcovC _ (Or.inr ⟨z, rfl⟩))
  -- λ₀-sections of the two hosts containing the bases, the lists and `C`
  let eC : Language.Embedding K.τ C.carrier N'.carrier := (h.comp g).comp sC
  let eC₀ : Language.Embedding K.τ C.carrier N₀'.carrier := (h₀.comp g₀).comp sC
  have heC : K.Strong eC := K.strong_trans _ _ hsC (K.strong_trans _ _ hg hh)
  have heC₀ : K.Strong eC₀ := K.strong_trans _ _ hsC (K.strong_trans _ _ hg₀ hh₀)
  obtain ⟨S, s, a', u', hS, hs, ha', hSc, has, hu'm, hprod', hcovS⟩ :=
    infra_10_7_st_uniq_section K D hD hD0 hls0 A N' fa a hA hN' hfa ha hAc (u.map h) hprod
      (Set.range eC) (Cardinal.mk_range_le.trans hCc.le)
  obtain ⟨S₀, s₀, a₀', v', hS₀, hs₀, ha₀', hS₀c, has₀, hv'm, hprod₀', hcovS₀⟩ :=
    infra_10_7_st_uniq_section K D hD hD0 hls0 A₀ N₀' fa₀ a₀ hA₀ hN₀' hfa₀ ha₀ hA₀c (v.map h₀)
      hprod₀ (Set.range eC₀) (Cardinal.mk_range_le.trans hCc.le)
  have hcS' : ∀ x, ∃ y, s y = eC x := fun x => hcovS _ ⟨x, rfl⟩
  have hcS₀' : ∀ x, ∃ y, s₀ y = eC₀ x := fun x => hcovS₀ _ ⟨x, rfl⟩
  let cS := factorEmbedding eC s hcS'
  let cS₀ := factorEmbedding eC₀ s₀ hcS₀'
  have hcS : K.Strong cS := strongFactorEmbedding eC s heC hs hcS'
  have hcS₀ : K.Strong cS₀ := strongFactorEmbedding eC₀ s₀ heC₀ hs₀ hcS₀'
  have hcSa : ∀ x, s (cS x) = h (g (sC x)) := fun x =>
    congrArg (fun e => e x) (factorEmbedding_comp eC s hcS')
  have hcS₀a : ∀ x, s₀ (cS₀ x) = h₀ (g₀ (sC x)) := fun x =>
    congrArg (fun e => e x) (factorEmbedding_comp eC₀ s₀ hcS₀')
  -- amalgamate the two sections over `C` at the closed level λ₀
  obtain ⟨P, p, p₀, hP, hp, hp₀, hPc, hpp⟩ := hD0.closedLevel.amalgamation C S S₀ cS cS₀ hC hS
    hS₀ hcS hcS₀ hCc hSc hS₀c
  -- the bases see `M₀` through `C`
  have hfaC : ∀ m, a' (fa m) = cS (fm m) := by
    intro m; apply s.injective; rw [has, hcSa, hac, hfm]
  have hfaC₀ : ∀ m, a₀' (fa₀ m) = cS₀ (fm m) := by
    intro m; apply s₀.injective; rw [has₀, hcS₀a, hac₀, hfm]
  -- and they contain the test `Z` through `C`
  have hZA : ∀ z, ∃ y, a' y = cS (cz z) := by
    intro z; obtain ⟨y, hy⟩ := hAZ z
    exact ⟨y, s.injective (by rw [has, hcSa, hy, hcz])⟩
  have hZA₀ : ∀ z, ∃ y, a₀' y = cS₀ (cz z) := by
    intro z; obtain ⟨y, hy⟩ := hAZ₀ z
    exact ⟨y, s₀.injective (by rw [has₀, hcS₀a, hy, hcz])⟩
  -- a fresh product over `P`
  let fP : Language.Embedding K.τ D.M0.carrier P.carrier := (p.comp cS).comp fm
  have hfP : K.Strong fP := K.strong_trans _ _ hfms (K.strong_trans _ _ hcS hp)
  obtain ⟨Q, e, w, hQ, he, hQc, hwlen, hwprod⟩ :=
    infra_10_7_st_uniq_fresh K D hD hD0 hls0 P fP hP hfP hPc n
  have hwA := hwprod.restrict (fa := fa) (p.comp a') (K.strong_trans _ _ ha' hp)
    (fun m => by simp [fP, hfaC])
  have hwA₀ := hwprod.restrict (fa := fa₀) (p₀.comp a₀') (K.strong_trans _ _ ha₀' hp₀)
    (fun m => by simp [fP, hfaC₀, hpp])
  have hu'len : u'.length = n := by
    have := congrArg List.length hu'm; simp at this; omega
  have hv'len : v'.length = n := by
    have := congrArg List.length hv'm; simp at this; omega
  obtain ⟨P1, r, r', hP1, hr, hr', hP1c, hrr, hmap1⟩ :=
    infra_10_7_st_uniq_amalg K D hD hD0 hls0 A S Q fa a' (e.comp (p.comp a')) hA hS hQ hfa ha'
      (K.strong_trans _ _ (K.strong_trans _ _ ha' hp) he) hAc hSc hQc u' w (by omega)
      hprod' hwA
  obtain ⟨P2, r₀, r₀', hP2, hr₀, hr₀', hP2c, hrr₀, hmap2⟩ :=
    infra_10_7_st_uniq_amalg K D hD hD0 hls0 A₀ S₀ Q fa₀ a₀' (e.comp (p₀.comp a₀')) hA₀ hS₀ hQ
      hfa₀ ha₀' (K.strong_trans _ _ (K.strong_trans _ _ ha₀' hp₀) he) hA₀c hS₀c hQc v' w
      (by omega) hprod₀' hwA₀
  -- the test in each model
  let ZQ : β → Q.carrier := fun z => e (p (cS (cz z)))
  have hZ1 : ∀ z, r (cS (cz z)) = r' (ZQ z) := by
    intro z; obtain ⟨y, hy⟩ := hZA z
    have := hrr y; rw [hy] at this; simpa [ZQ, hy] using this
  have hZ2 : ∀ z, r₀ (cS₀ (cz z)) = r₀' (ZQ z) := by
    intro z; obtain ⟨y, hy⟩ := hZA₀ z
    have := hrr₀ y; rw [hy] at this
    simpa [ZQ, hy, hpp] using this
  have hwl : (w.map r').length = n := by simp [hwlen]
  have hwl₀ : (w.map r₀').length = n := by simp [hwlen]
  have hul : (u.map h).length = n := by simp [hu]
  have hvl : (v.map h₀).length = n := by simp [hv]
  have J1 := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 h hh
    u (u.map h) hu hul rfl (g ∘ Z) (fun z => h (g (Z z))) (fun z => rfl)
  have J2 := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 s hs
    u' (u.map h) hu'len hul hu'm (fun z => cS (cz z)) (fun z => h (g (Z z)))
    (fun z => by rw [hcSa, hcz])
  have J3 := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 r hr
    u' (w.map r') hu'len hwl hmap1 (fun z => cS (cz z)) (fun z => r' (ZQ z)) hZ1
  have J4 := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 r' hr'
    w (w.map r') hwlen hwl rfl ZQ (fun z => r' (ZQ z)) (fun z => rfl)
  have J1' := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 h₀
    hh₀ v (v.map h₀) hv hvl rfl (g₀ ∘ Z) (fun z => h₀ (g₀ (Z z))) (fun z => rfl)
  have J2' := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 s₀
    hs₀ v' (v.map h₀) hv'len hvl hv'm (fun z => cS₀ (cz z)) (fun z => h₀ (g₀ (Z z)))
    (fun z => by rw [hcS₀a, hcz])
  have J3' := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 r₀
    hr₀ v' (w.map r₀') hv'len hwl₀ hmap2 (fun z => cS₀ (cz z)) (fun z => r₀' (ZQ z)) hZ2
  have J4' := JointAgree.of_strong_list (SD := (singleModelDataOfCategorical K).D) D.lam0 r₀'
    hr₀' w (w.map r₀') hwlen hwl₀ rfl ZQ (fun z => r₀' (ZQ z)) (fun z => rfl)
  have hSl : D.lam0 ≤ Model.card S := hSc.ge
  have hS₀l : D.lam0 ≤ Model.card S₀ := hS₀c.ge
  have hQl : D.lam0 ≤ Model.card Q := hQc.ge
  have hP1l : D.lam0 ≤ Model.card P1 := hP1c.ge
  have hP2l : D.lam0 ≤ Model.card P2 := hP2c.ge
  have K1 := ((J1.trans hN' (hcardM _ hN'c) J2.symm).trans hS (hcardM _ hSl) J3).trans hP1
    (hcardM _ hP1l) J4.symm
  have K2 := ((J1'.trans hN₀' (hcardM _ hN₀'c) J2'.symm).trans hS₀ (hcardM _ hS₀l) J3').trans
    hP2 (hcardM _ hP2l) J4'.symm
  exact K1.trans hQ (hcardM _ hQl) K2.symm

end
end AEC
