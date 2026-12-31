/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section11.GLSchemeBase
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10OrbitBound
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3SepCount
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3SepParams
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3SepFirst
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3SepTransfer
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3SepBridge
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3SepNodeArrow

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:185-188
- step: (g) separation: with A the reference images of the splitting tests (at most χ), the 2^ε
  lists j_η(f_η), read in an object of G_L presenting R_ε, lie in pairwise different orbits over A.
- excerpt: aec.tex 4718 "Let A be the list of all reference images of the splitting tests. Its
  length is at most χ, since there were at most χ splitting nodes and each test had length at most
  σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the
  same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow
  preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ε.
  Consequently the 2^ε lists j_η (f_η) lie in different orbits over A."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of
  its file note). INTERPRETATION: "different orbits over A" is the negated working-scheme diagram
  equality of Lemma 6.1 (`W.DiagramEq` over the parameters A), as in Claim 11.10 (`OrbitFamily`);
  the leaves are the functions `Set.Iio ε → Bool` with ε = `sc.ε.ord`.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_separate (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms) (_hD0 : D.LamClosed) (_hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (_hL : Admissible m L)
    (W : WorkingScheme K (glShape m)) (_hpack : IsWorkingPackage W) (Gb : GLSchemeBase W D m L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (hμ : μ ∈ W.eligible) (sc : TreeScale μ) {α β : Type u}, #α ≤ sc.σ → #β ≤ sc.σ →
        ∀ {X : GeometricSystem K m L} {f : α → (X.vertex Finset.univ).carrier}
          (Tr : BranchTree K D L Q μ sc.ε.ord β X f), Tr.Splits SD → (∀ η, Tr.LeafIsoAt η) →
          ∃ F : OrbitFamily W hμ sc α, #F.Branch = (2 : Cardinal.{u}) ^ sc.ε ∧
            ∀ b1 b2, b1 ≠ b2 →
              ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
                (Sum.elim (F.image b2) F.param) := by
  have hTu : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
    ⟨fun _ _ => trivial, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨Set.univ, hTu, fun μ _ hμ sc α β hα hβ X f Tr hsplit hleaf => ?_⟩
  classical
  obtain ⟨U, φ, hφp, hφb, -⟩ :=
    Gb.realize μ hμ (Tr.R _ le_rfl) (Tr.PR _ le_rfl) (Tr.R_uniform _ le_rfl)
  let j := fun η => Classical.choose (hleaf η)
  have hj := fun η => Classical.choose_spec (hleaf η)
  let leaf : (sc.ε.ord.ToType → Bool) → (Set.Iio sc.ε.ord → Bool) :=
    fun b x => b (Ordinal.ToType.mk x)
  have hsi : ∀ i : Set.Iio sc.ε.ord, Order.succ i.val ≤ sc.ε.ord := by
    intro i; exact Order.succ_le_of_lt i.property
  let refImg : (Σ i : Set.Iio sc.ε.ord, (Set.Iio i.val → Bool) × β) →
      ((Gb.G U).vertex Finset.univ).carrier := fun p =>
    φ.onVertex Finset.univ ((Tr.R _ le_rfl).le (Finset.subset_univ _)
      ((Tr.incR (hsi p.1) le_rfl).onVertex _
        ((Tr.b _ (hsi p.1) (branchSnoc p.2.1 false)).onFace _ (Tr.testFace p.1.val (hsi p.1) p.2.1
          p.2.2).property
          (Tr.test p.1.val (hsi p.1) p.2.1 false p.2.2))))
  let A : Set (Occurrence K (glShape m) (W.asSystem hμ U)) := Set.range (fun p =>
    Gb.topOcc U (refImg p))
  have hA : #A ≤ sc.χ := by
    have h1 := Cardinal.mk_range_le_lift (f := fun p => Gb.topOcc U (refImg p))
    have h2 := infra_12_3_sep_params sc hβ
    have h3 : Cardinal.lift.{u} #(Σ i : Set.Iio sc.ε.ord, (Set.Iio i.val → Bool) × β) ≤
        Cardinal.lift.{u + 1} sc.χ := by
      simpa using Cardinal.lift_le.{u}.mpr h2
    exact Cardinal.lift_le.{u + 1}.mp (h1.trans h3)
  let img : (sc.ε.ord.ToType → Bool) → α → Occurrence K (glShape m) (W.asSystem hμ U) := fun b a =>
    Gb.topOcc U (φ.onVertex Finset.univ (j (leaf b) Finset.univ (Tr.copyF _ le_rfl (leaf b) a)))
  let F : OrbitFamily W hμ sc α :=
    { U := U, ρ := A, param := Subtype.val, paramCard := hA, Branch := sc.ε.ord.ToType → Bool,
      image := img }
  refine ⟨F, infra_12_3_sep_count sc, fun b1 b2 hb => ?_⟩
  have hl : leaf b1 ≠ leaf b2 := fun h => hb (funext fun y => by
    have := congrFun h (Ordinal.ToType.mk.symm y)
    simpa [leaf] using this)
  obtain ⟨i, hi, hres, hdiff⟩ := infra_12_3_sep_first _ _ hl
  let i' : Set.Iio sc.ε.ord := ⟨i, (Order.lt_succ i).trans_le hi⟩
  let ν := branchRestrict ((Order.le_succ i).trans hi) (leaf b1)
  -- the parameter part, read at the top vertex
  let pv : A → ((Gb.G U).vertex Finset.univ).carrier := fun p =>
    refImg (Classical.choose p.property)
  have hpv : ∀ p : A, Gb.topOcc U (pv p) = p.val := fun p => Classical.choose_spec p.property
  have hpv' : ∀ r, pv ⟨Gb.topOcc U (refImg r), ⟨r, rfl⟩⟩ = refImg r := fun r =>
    Gb.topOcc_injective U (hpv _)
  have hlist : ∀ b, Sum.elim (F.image b) F.param = fun k => Gb.topOcc U
      (Sum.elim (fun a => φ.onVertex Finset.univ (j (leaf b) Finset.univ (Tr.copyF _ le_rfl (leaf
        b) a))) pv k) := by
    intro b
    funext k
    cases k with
    | inl a => rfl
    | inr p => exact (hpv p).symm
  have hlen : #(α ⊕ A) < μ := by
    have hσχ : sc.σ < sc.χ := by
      have h2 : (2 : Cardinal.{u}) ^ sc.σ ≤ sc.χ ^ sc.σ :=
        Cardinal.power_le_power_right ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans sc.chi_inf)
      exact (Cardinal.cantor sc.σ).trans_le (h2.trans_eq sc.chi_pow)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (sc.chi_inf.trans sc.chi_lt.le)
      ((hα.trans hσχ.le).trans_lt sc.chi_lt)
      (hA.trans_lt sc.chi_lt)
  have key : ∀ b b', branchRestrict hi (leaf b) = branchSnoc ν false →
      branchRestrict hi (leaf b') = branchSnoc ν true →
      ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b) F.param)
        (Sum.elim (F.image b') F.param) := by
    intro b b' h0 h1 hE
    obtain ⟨hjs0, hjp0, hje0, hjc0⟩ := hj (leaf b)
    obtain ⟨hjs1, hjp1, hje1, hjc1⟩ := hj (leaf b')
    obtain ⟨g0, hg0s, hg0f, hg0t⟩ :=
      infra_12_3_sep_node_arrow Tr i hi (leaf b) _ h0 (j (leaf b)) hje0 hjc0
    obtain ⟨g1, hg1s, hg1f, hg1t⟩ :=
      infra_12_3_sep_node_arrow Tr i hi (leaf b') _ h1 (j (leaf b')) hje1 hjc1
    obtain ⟨σ, hσ', hinf, c0, c1, hns⟩ := hsplit i hi ν
    let G0 := (φ.onVertex Finset.univ).comp ((j (leaf b) Finset.univ).toEmbedding.comp g0)
    let G1 := (φ.onVertex Finset.univ).comp ((j (leaf b') Finset.univ).toEmbedding.comp g1)
    have hG0 : K.Strong G0 := K.strong_trans _ _ (K.strong_trans _ _ hg0s (hjs0 _))
      (φ.onVertex_strong _)
    have hG1 : K.Strong G1 := K.strong_trans _ _ (K.strong_trans _ _ hg1s (hjs1 _))
      (φ.onVertex_strong _)
    obtain ⟨cN, hnN⟩ := infra_12_3_sep_transfer K SD ((Tr.C _ hi _).inK _) ((Tr.C _ hi _).inK _)
      ((Gb.G U).inK Finset.univ) hσ' hinf c0 c1 _ _ G0 G1 hG0 hG1 hns
    rw [hlist b, hlist b'] at hE
    obtain ⟨e, hes, heuv⟩ := infra_12_3_sep_bridge W Gb U hlen _ _ hE
    apply hnN
    refine SD.of_strong hσ' _ _ cN cN _ _ e hinf hes fun k => ?_
    cases k with
    | inl a =>
      have := heuv (Sum.inl a)
      simp only [Sum.elim_inl] at this
      change e (G0 (topTestList _ _ _ _ (Sum.inl a))) = G1 (topTestList _ _ _ _ (Sum.inl a))
      simp only [topTestList, Sum.elim_inl, G0, G1, Language.Embedding.comp_apply]
      rw [hg0f, hg1f]
      exact this
    | inr k =>
      let r : Σ i : Set.Iio sc.ε.ord, (Set.Iio i.val → Bool) × β := ⟨i', ν, k⟩
      have hr := heuv (Sum.inr ⟨Gb.topOcc U (refImg r), ⟨r, rfl⟩⟩)
      simp only [Sum.elim_inr, hpv'] at hr
      change e (G0 (topTestList _ _ _ _ (Sum.inr k))) = G1 (topTestList _ _ _ _ (Sum.inr k))
      simp only [topTestList, Sum.elim_inr, G0, G1, Language.Embedding.comp_apply]
      have e0 := hg0t _ (Tr.testFace i hi ν k).property (Tr.test i hi ν false k)
      have e1 := hg1t _ (Tr.testFace i hi ν k).property (Tr.test i hi ν true k)
      rw [Language.Equiv.coe_toEmbedding, Language.Equiv.coe_toEmbedding, e0, e1,
        ← Tr.test_same i hi ν k]
      exact hr
  by_cases hc : leaf b1 i' = false
  · have hc2 : leaf b2 i' = true := by
      have := hdiff; cases h2 : leaf b2 i' <;> simp_all [i']
    refine key b1 b2 ?_ ?_
    · rw [← branchSnoc_restrict hi (leaf b1)]; exact congrArg _ hc
    · rw [← branchSnoc_restrict hi (leaf b2), ← hres]; exact congrArg _ hc2
  · have hc1 : leaf b1 i' = true := by simpa using hc
    have hc2 : leaf b2 i' = false := by
      have := hdiff; cases h2 : leaf b2 i' <;> simp_all [i']
    intro hE
    refine key b2 b1 ?_ ?_ (W.diagram_symm _ _ _ _ hE)
    · rw [← branchSnoc_restrict hi (leaf b2), ← hres]; exact congrArg _ hc2
    · rw [← branchSnoc_restrict hi (leaf b1)]; exact congrArg _ hc1

end
end AEC
