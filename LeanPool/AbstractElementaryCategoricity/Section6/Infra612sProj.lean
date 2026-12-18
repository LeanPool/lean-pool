/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sPerm

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: finite products commute with coordinate projections
- excerpt: aec.tex 2733 "Finite products associate, are permutation invariant, and commute with
  coordinate projections."
- proof: the English array argument in `n` dimensions as for permutations
  (`infra_612s_finite_generic` for `j` and for the subproduct `j'`, `infra_612s_comb`, Theorem 6.6
  closes), restricting the generic entries of `j` to the chosen factors; level copies by
  `infra_612s_finiteLevel_copy`.
- note: any-scheme port of the single-model `infra_612_tied_finite_proj_level (via copies)`
  (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the
  smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of
  `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Restricting a finite tied product to a subfamily of factors, all partial products at the
level of `A` (proved).** -/
theorem infra_612s_tied_finite_proj_level
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hσlt : σ < μ)
    {A : W.Object μ hμ} (n m : ℕ)
    (b : Fin n → TupleOver K S W hμ A)
    (hb : ∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ) (sf : Fin m ↪ Fin n)
    (j j' : TupleOver K S W hμ A)
    (E : (Σ i, (b i).idx) ≃ j.idx) (E' : (Σ i, (b (sf i)).idx) ≃ j'.idx)
    (h : General.IsFiniteProductTiedLevel n b j E)
    (h' : General.IsFiniteProductTiedLevel m (fun i => b (sf i)) j' E')
    (hj : j.ν = μ) (hj' : j'.ν = μ) :
    SameGaloisType (j.reindex (fun t : (Σ i, (b (sf i)).idx) => E ⟨sf t.1, t.2⟩)) j'
      (Equiv.refl _) E'.symm := by
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hqσ : #(Σ i, (b (sf i)).idx) ≤ σ := infra_612s_card_sigma_fin _ hσ (fun i => (hb _).2)
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ :=
    infra_72_differing_test hW tail hμT
      (j.reindex (fun t : (Σ i, (b (sf i)).idx) => E ⟨sf t.1, t.2⟩)) j'
      (Equiv.refl _) E'.symm hj hj' (hqσ.trans_lt hσlt) hneq
  apply hnot
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt (hqσ.trans_lt hσlt) hμ0))
  have ht : σ + #β < μ := add_lt_of_lt (hμ0.le) hσlt hβμ
  have hcinf : ℵ₀ ≤ σ + #β := hσ.trans le_self_add
  obtain ⟨s, hs, hsmono⟩ := infra_612s_increasing_seqs tail hμT Hseq σ hσ hσlt b hb ht le_self_add
  obtain ⟨F, hFc, hFi, hF⟩ := infra_612s_finite_generic hW tail hμT Hseq σ hσ hσlt ht n b j E h hb s
    hs Y le_add_self
  obtain ⟨F', hF'c, hF'i, hF'⟩ := infra_612s_finite_generic hW tail hμT Hseq σ hσ hσlt ht m
    (fun i => b (sf i)) j' E' h' (fun i => hb (sf i)) (fun i => s (sf i)) (fun i => hs (sf i)) Y
    le_add_self
  let κ : Fin n → Type u := fun i => (s i).κIndex
  let G : (i : Fin n) → ((l : Fin n) → κ l) → Set (κ i) := fun i k =>
    F i k ∪ (if hi : ∃ a, sf a = i then
      (fun v : κ i => cast (congrArg κ (Classical.choose_spec hi).symm) v) ⁻¹'
        F' (Classical.choose hi) (fun a => k (sf a)) else ∅)
  obtain ⟨k, hk⟩ := infra_612s_comb n κ hcinf
    (fun i => ((hs i).1.trans le_self_add).trans_lt (hs i).2) hsmono G
    (fun i k => by
      refine (Cardinal.mk_union_le _ _).trans ?_
      have h2 : #((if hi : ∃ a, sf a = i then
          (fun v : κ i => cast (congrArg κ (Classical.choose_spec hi).symm) v) ⁻¹'
            F' (Classical.choose hi) (fun a => k (sf a)) else ∅ : Set (κ i))) ≤ σ + #β := by
        split_ifs with hi
        · exact (Cardinal.mk_preimage_of_injective _ _ (fun _ _ hh => (cast_inj _).1 hh)).trans
            (hF'c _ _)
        · simp
      calc _ ≤ (σ + #β) + (σ + #β) := add_le_add (hFc i k) h2
        _ = σ + #β := Cardinal.add_eq_self hcinf)
    (fun i k k' hkk => by
      change F i k ∪ _ = F i k' ∪ _
      rw [hFi i k k' hkk]
      congr 1
      by_cases hi : ∃ a, sf a = i
      · simp only [dite_eq_left hi]
        rw [hF'i (Classical.choose hi) (fun a => k (sf a)) (fun a => k' (sf a)) (fun a ha =>
          hkk (sf a) (fun hh => ha (sf.injective (hh.trans (Classical.choose_spec hi).symm))))]
      · simp only [dite_eq_right hi])
  have hk1 : ∀ i, k i ∉ F i k := fun i hi => hk i (Or.inl hi)
  have h3 : ∀ (a c : Fin m) (hc : c = a) (h' : κ (sf a) = κ (sf c)),
      k (sf a) ∈ F' a (fun a => k (sf a)) → cast h' (k (sf a)) ∈ F' c (fun a => k (sf a)) := by
    intro a c hc h' hm; subst hc; simpa using hm
  have hk2 : ∀ a, k (sf a) ∉ F' a (fun a => k (sf a)) := fun a ha => by
    have h0 : ∃ a', sf a' = sf a := ⟨a, rfl⟩
    apply hk (sf a)
    refine Or.inr ?_
    show k (sf a) ∈ (if hi : ∃ a', sf a' = sf a then
      (fun v : κ (sf a) => cast (congrArg κ (Classical.choose_spec hi).symm) v) ⁻¹'
        F' (Classical.choose hi) (fun a => k (sf a)) else ∅)
    rw [dite_eq_left h0]
    exact h3 a _ (sf.injective (Classical.choose_spec h0)) _ ha
  have D1 := hF k hk1
  have D2 := hF' (fun a => k (sf a)) hk2
  have D1' := infra_612s_dEq_comp D1
    (Sum.map (fun t : (Σ a, (b (sf a)).idx) => (⟨sf t.1, t.2⟩ : Σ i, (b i).idx)) id)
    (Sum.map_injective.2 ⟨fun t t' htt => by
      obtain ⟨a, x⟩ := t
      obtain ⟨a', x'⟩ := t'
      simp only [Sigma.mk.inj_iff] at htt
      obtain ⟨h1, h2⟩ := htt
      obtain rfl := sf.injective h1
      rw [eq_of_heq h2], Function.injective_id⟩)
    (xs' := alignJoint (Equiv.refl _)
      (typeJoint (p := j.reindex (fun t : (Σ i, (b (sf i)).idx) => E ⟨sf t.1, t.2⟩)) Y))
    (ys' := Sum.elim (fun u : Σ a, (b (sf a)).idx => (s (sf u.1)).family (k (sf u.1)) u.2) Y)
    (by rintro (u | d) <;> rfl) (by rintro (u | d) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ D1' (W.diagram_symm _ _ _ _ D2)


/-- **Proposition 6.12 (any scheme): finite products commute with coordinate projections.** -/
theorem infra_612s_proj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (n m : ℕ) (b : Fin n → TupleOver K S W hμ A), (∀ i, (b i).ν = μ ∧ #(b i).idx < μ) →
          ∀ (s : Fin m ↪ Fin n) (j j' : TupleOver K S W hμ A)
            (E : (Σ i, (b i).idx) ≃ j.idx) (E' : (Σ i, (b (s i)).idx) ≃ j'.idx),
            General.IsFiniteProductTiedLevel n b j E →
            General.IsFiniteProductTiedLevel m (fun i => b (s i)) j' E' →
            ∀ (jc jc' : TupleOver K S W hμ A) (r : jc.idx ≃ j.idx) (r' : jc'.idx ≃ j'.idx),
            SameGaloisType j jc (Equiv.refl j.idx) r →
            SameGaloisType j' jc' (Equiv.refl j'.idx) r' → jc.ν = μ → jc'.ν = μ →
            SameGaloisType
              (jc.reindex (fun t : (Σ i, (b (s i)).idx) => r.symm (E ⟨s t.1, t.2⟩))) jc'
              (Equiv.refl _) (r'.trans E'.symm)) := by
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨T2, h2, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T3, h3, Hind⟩ := infra_612s_indep W hW T5 hT5
  refine ⟨((tail.T ∩ T1) ∩ T2) ∩ T3, ((tail.subclass.inter h1).inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨⟨hμT, hμ1⟩, hμ2⟩, hμ3⟩ hμ A p q hp hq hpμ hqμ n m b hb sf j j' E E' h h'
    jc jc' r r' hR hR' hjc hjc'
  classical
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hwit : ∀ (x y : TupleOver K S W hμ A), x.ν = μ → y.ν = μ → #y.idx < μ →
      ∃ (z : TupleOver K S W x.hν x.host) (ez : y.idx ≃ z.idx),
        z.ν = μ ∧ General.IsTiedFreeMixed x.incl y z ez := by
    intro x y hx hy hyμ
    have hxT : x.ν ∈ T2 := by rw [hx]; exact hμ2
    obtain ⟨z, ez, hzν, -, hTz⟩ := Hex μ x.ν hμ2 hxT hμ x.hν hx.ge x.incl x.incl_arrow y hy hyμ
    exact ⟨z, ez, hzν.trans hx, hTz⟩
  let σ : Cardinal.{u} := max (Finset.univ.sup fun i : Fin n => #(b i).idx) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσlt : σ < μ :=
    max_lt ((Finset.sup_lt_iff (bot_le.trans_lt hμ0)).2 (fun i _ => (hb i).2)) hμ0
  have hbσ : ∀ i, (b i).ν = μ ∧ #(b i).idx ≤ σ := fun i => ⟨(hb i).1,
    (Finset.le_sup (f := fun i : Fin n => #(b i).idx) (Finset.mem_univ i)).trans (le_max_left _ _)⟩
  exact infra_612s_tied_finite_proj_level hW tail hμT
    (fun q hq hqμ lam hlam => Hseq μ hμ1 hμ q hq hqμ lam hlam) σ hσ hσlt n m b hbσ sf jc jc'
    (E.trans r.symm) (E'.trans r'.symm)
    (infra_612s_finiteLevel_copy σ hσ hσlt hwit
      (fun p q hp hq hpμ hqμ => Hind μ hμ3 hμ A p q hp hq hpμ hqμ) n b hbσ j E h jc r hR hjc)
    (infra_612s_finiteLevel_copy σ hσ hσlt hwit
      (fun p q hp hq hpμ hqμ => Hind μ hμ3 hμ A p q hp hq hpμ hqμ) m (fun i => b (sf i))
      (fun i => hbσ (sf i)) j' E' h' jc' r' hR' hjc') hjc hjc'

end
end AEC
