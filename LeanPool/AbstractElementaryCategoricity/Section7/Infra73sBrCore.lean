/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sBrSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sBrPlace
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sBrMoved

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the block copy: a bounded fragment Z_0 such that every competitor has the restriction of q
  to a
  block copy i : A_* → A whose image contains the approximation list
- excerpt: aec.tex 2866-2876 "Choose an infinite χ large enough for the testing theorem at arity σ,
  for the
  approximation lists for q and its marginal p, and for the finitely many joint comparisons made
  below.
  These choices are uniform in σ. ... Present A = F (I) on a well-order of the level cardinality µ.
  We may
  choose I to have more than σ disjoint consecutive blocks, each of order type and cardinality µ
  ... Let
  J_0 consist of the supports of the approximation lists, together with an initial segment of order
  type
  χ^+ in every candidate block. Its size has a bound depending only on σ. Let Z_0 be the set of all
  term
  values on J_0. ... Choose q^1 ≠ q^0 = q with the same marginal p and the same diagram on Z_0. By
  Lemma
  6.4, give both types placements over the displayed presentation of A, and amalgamate their support
  orders over I. ... We can therefore choose a candidate block J whose interior contains neither a
  hit nor
  a cut of either placement. Set A_* = F (J_0 ∪ J) ≤ A. ... The restrictions of q^0 and q^1 to A_*
  are
  equal. ... The testing theorem proves equality over A_*. ... an isomorphism f: A_* ≃ A may be
  chosen to
  fix those bounded lists, by bounded diagram homogeneity."
- note: piece of `infra_73s_block_restrict`; port of `infra_73_block_restriction`
  (BlockRestriction.lean)
  to the General presentation API (`TermPresentationData` / `General.NaturalPresentation`: `pres`,
  `natural`, `arrow`; Lemma 6.4 `General.general_64_wellOrdered`; homogeneity `W.diagram_iso`;
  testing
  `infra_72_differing_test`). The order combinatorics (`Infra73MeetsBlock`, `infra_73_clean_block`,
  `infra73Mv`, `infra_73_reservoir`) are order-generic and are reused. The input bound `c` is "χ
  large
  enough for the testing theorem ... and for the finitely many joint comparisons made below"
  (2866): the
  approximation list is at least `c(σ)` long. Here A_* is returned with its inclusion
  `i` and a preimage `xs` of the list; the isomorphism f is `infra_73s_br_fix`. Assembled (Dec 8)
  over
  `infra_73s_br_seq` (a list of length (τ+ℵ₀)⁺), `infra_73s_br_place` (Lemma 6.4 placements),
  `infra_73s_br_moved` (the moved test), with `infra_73_clean_block` and `infra_72_differing_test`
  inline.
  The bounds are functions of σ = |q| + ℵ₀ only: τ(σ) = max(c(σ), σ, ℵ₀), χ(σ) = 2^max(g(σ), σ, b)
  (so
  χ^σ = χ, σ < χ, labels < χ, and the testing bound g(σ) ≤ χ: "χ large enough for the testing
  theorem at
  arity σ"), h(σ) = max(|labels|, ℵ₀, (τ+ℵ₀)⁺, χ⁺) ("Choose h(σ) to bound the size of Z_0 for these
  uniform
  choices"), and the level class is the testing tail, the approximation-list class and the levels
  closed
  under these functions. Interpretation (uniformity in σ read as: for each bound `c` one `h` and
  one eligible subclass serve every σ below the level), not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_73s_br_levels {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {T5 : Set Cardinal.{u}} (hT5 : EligibleSubclass W.eligible T5)
    (tail : Infra72TestingTail W T5) (F : Cardinal.{u} → Cardinal.{u}) :
    EligibleSubclass T5 (testingClosed tail.C F) := by
  refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed tail.C hT5.2.2 F⟩
  obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under tail.C.P T5 hT5.2.1 hT5.2.2 F κ
  exact ⟨μ, hκ, hcl, h0, hgμ⟩

theorem infra_73s_diag_comp {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν ν' : Cardinal.{u}} {hν : ν ∈ W.eligible} {hν' : ν' ∈ W.eligible}
    {X : W.Object ν hν} {Y : W.Object ν' hν'} (hνν' : ν = ν') {α β : Type u} (φ : β → α)
    (xs : α → Occurrence K S (W.asSystem hν X)) (ys : α → Occurrence K S (W.asSystem hν' Y))
    (hα : #α < ν) (hβ : #β < ν) (h : W.DiagramEq (X := X) (Y := Y) xs ys) :
    W.DiagramEq (X := X) (Y := Y) (fun b => xs (φ b)) (fun b => ys (φ b)) := by
  subst hνν'
  have : hν = hν' := proof_irrel _ _
  subst this
  exact General.diagEq_comp_map φ xs ys hα hβ h

private theorem termSupportUnion_card {lab : Type u} {arity : lab → ℕ} {I ι : Type u}
    [LinearOrder I] (terms : ι → SupportTerm lab arity I) {bound : Cardinal.{u}}
    (hinf : ℵ₀ ≤ bound) (hι : #ι ≤ bound) : #(⋃ x, termSupport (terms x)) ≤ bound :=
  (infra_73_card_iUnion_countable _ (fun x => infra_73_card_termSupport (terms x))).trans
    ((mul_le_mul' hι hinf).trans (mul_eq_self hinf).le)

private theorem blockReservoir_card {Bk M R : Type u} [LinearOrder M] [LinearOrder R]
    (ρ : R ↪o M) {bound : Cardinal.{u}} (hinf : ℵ₀ ≤ bound)
    (hBk : #Bk ≤ bound) (hR : #R ≤ bound) :
    #({x : Bk ×ₗ M | (ofLex x).2 ∈ Set.range ρ} : Set (Bk ×ₗ M)) ≤ bound := by
  classical
  let Res : Set (Bk ×ₗ M) := {x | (ofLex x).2 ∈ Set.range ρ}
  let Fm : Res → Bk × R := fun x => ((ofLex x.val).1, Classical.choose x.property)
  have hF : Function.Injective Fm := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [Fm, Prod.mk.injEq] at hxy
    apply Subtype.ext
    change x = y
    have h2 : (ofLex x).2 = (ofLex y).2 := by
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, hxy.2]
    exact congrArg toLex (Prod.ext hxy.1 h2)
  refine (mk_le_of_injective hF).trans ?_
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hBk hR).trans (mul_eq_self hinf).le

private theorem blockAvoidsTermSupports {Bk M L0 L1 lab ι0 ι1 : Type u}
    {arity : lab → ℕ} [LinearOrder Bk] [LinearOrder M] [LinearOrder L0] [LinearOrder L1]
    (slot0 : Bk ×ₗ M ↪o L0) (slot1 : Bk ×ₗ M ↪o L1)
    (z0 : ι0 → SupportTerm lab arity L0) (z1 : ι1 → SupportTerm lab arity L1)
    {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (h0 : #ι0 ≤ σ) (h1 : #ι1 ≤ σ) (hBk : σ < #Bk) :
    ∃ b : Bk, (∀ a k, ¬ Infra73MeetsBlock slot0 ((z0 a).pos k) b) ∧
      (∀ a k, ¬ Infra73MeetsBlock slot1 ((z1 a).pos k) b) := by
  obtain ⟨b, hb0, hb1⟩ := infra_73_clean_block slot0 slot1 (⋃ a, termSupport (z0 a))
    (⋃ a, termSupport (z1 a)) hσ (termSupportUnion_card z0 hσ h0)
    (termSupportUnion_card z1 hσ h1) hBk
  exact ⟨b, fun a k => hb0 _ (Set.mem_iUnion.mpr ⟨a, k, rfl⟩),
    fun a k => hb1 _ (Set.mem_iUnion.mpr ⟨a, k, rfl⟩)⟩

private theorem unionBlock_card {Bk M : Type u} {μ : Cardinal.{u}}
    (J : Set (Bk ×ₗ M)) (b : Bk) (hI : #(Bk ×ₗ M) = μ) (hM : #M = μ) :
    #(J ∪ {x | (ofLex x).1 = b} : Set (Bk ×ₗ M)) = μ := by
  let Sset : Set (Bk ×ₗ M) := J ∪ {x | (ofLex x).1 = b}
  refine le_antisymm ((mk_set_le Sset).trans hI.le) ?_
  rw [← hM]
  refine mk_le_of_injective (f := fun m : M => (⟨toLex (b, m), Or.inr rfl⟩ : Sset)) ?_
  intro m m' hmm
  exact congrArg (fun x : Sset => (ofLex x.val).2) hmm

private theorem moveSupportIntoReservoir {Bk M lab ι : Type u} {arity : lab → ℕ}
    [LinearOrder Bk] [LinearOrder M] [WellFoundedLT M]
    {χ : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) (hι : #ι ≤ χ)
    (b : Bk) (ρ : (Order.succ χ).ord.ToType ↪o M) (J : Set (Bk ×ₗ M))
    (hρ : ∀ x : Bk ×ₗ M, (ofLex x).2 ∈ Set.range ρ → x ∈ J)
    (s : ι → SupportTerm lab arity (Bk ×ₗ M))
    (hJ : ∀ j k, (s j).pos k ∈ J ∪ {x | (ofLex x).1 = b}) :
    let T : Set (Bk ×ₗ M) := ⋃ j, termSupport (s j)
    let hs : ∀ j k, (s j).pos k ∈ T := fun j k => Set.mem_iUnion.mpr ⟨j, k, rfl⟩
    ∃ mv : Bk ×ₗ M → Bk ×ₗ M, ∃ mono : StrictMonoOn mv T,
      (∀ x ∈ T, (ofLex x).1 ≠ b → mv x = x) ∧
      (∀ x ∈ T, (ofLex x).1 = b → (ofLex (mv x)).1 = b) ∧
      ∀ j, termSupport (infra73MoveTerm mv T mono (s j) (hs j)) ⊆ J := by
  classical
  intro T hs
  let Tb : Set M := {m | toLex (b, m) ∈ T}
  have hTb : #Tb ≤ χ := by
    refine (mk_le_of_injective (f := fun m : Tb => (⟨toLex (b, m.val), m.property⟩ : T)) ?_).trans
      (termSupportUnion_card s hχ hι)
    intro m m' hmm
    apply Subtype.ext
    exact congrArg (fun x : T => (ofLex x.val).2) hmm
  obtain ⟨emb⟩ := infra_73_reservoir χ Tb hTb
  let mv := infra73Mv b ρ T emb
  have mono : StrictMonoOn mv T := infra_73_mv_strictMonoOn b ρ T emb
  have hout : ∀ x ∈ T, (ofLex x).1 ≠ b → mv x = x :=
    fun x _ hx => infra_73_mv_out b ρ T emb x hx
  refine ⟨mv, mono, hout, fun x hx hb => (infra_73_mv_in b ρ T emb x hx hb).1, ?_⟩
  rintro j _ ⟨k, rfl⟩
  change mv ((s j).pos k) ∈ J
  by_cases hxb : (ofLex ((s j).pos k)).1 = b
  · exact hρ _ (infra_73_mv_in b ρ T emb _ (hs j k) hxb).2
  · rw [hout _ (hs j k) hxb]
    exact (hJ j k).elim id (fun hb => (hxb hb).elim)

private theorem blockPresentation_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (X Y : W.Object μ hμ) (hμinf : ℵ₀ ≤ μ) :
    ∃ ψ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y),
      W.permitted (X := X) (Y := Y) ψ ∧
      ∃ back : Occurrence K S (W.asSystem hμ Y) → Occurrence K S (W.asSystem hμ X),
        ∀ o, General.occMap ψ (back o) = o := by
  classical
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso X Y _ _ h0).1 (W.diagram_empty X Y)
  have hbij := W.isStructIso_bijective _ _ ψ hψ
  refine ⟨ψ, W.structural_iso _ _ ψ hψ,
    fun o => ⟨o.1, Function.surjInv (hbij o.1).2 o.2⟩, ?_⟩
  rintro ⟨v, x⟩
  exact congrArg (Sigma.mk v) (Function.surjInv_eq (hbij v).2 x)

private theorem blockOrder_card {σ μ : Cardinal.{u}} (hμinf : ℵ₀ ≤ μ) (hσμ : σ < μ) :
    #((Order.succ σ).ord.ToType ×ₗ lvlOrder μ) = μ := by
  change #((Order.succ σ).ord.ToType × lvlOrder μ) = μ
  rw [mk_prod, lift_id, lift_id, mk_ord_toType, mk_lvlOrder hμinf]
  exact Cardinal.mul_eq_right hμinf (Order.succ_le_of_lt hσμ)
    ((zero_le (a := σ)).trans_lt (Order.lt_succ σ)).ne'

private theorem comparisonBound_power {x σ : Cardinal.{u}} (hinf : ℵ₀ ≤ σ) (hσx : σ ≤ x) :
    ((2 : Cardinal.{u}) ^ x) ^ σ = 2 ^ x := by
  rw [← power_mul, mul_eq_left (hinf.trans hσx) hσx (aleph0_pos.trans_le hinf).ne']

private theorem infra73_card_terms_bound {ι α : Type u} {L0 H : Cardinal.{u}}
    {J0 : Set α} (hterms : #ι ≤ L0 * max ℵ₀ #J0) (hL0H : L0 ≤ H) (hHinf : ℵ₀ ≤ H)
    (hJ0 : #J0 ≤ H) : #ι ≤ H := by
  calc
    #ι ≤ L0 * max ℵ₀ #J0 := hterms
    _ ≤ H * H := mul_le_mul' hL0H (max_le hHinf hJ0)
    _ = H := mul_eq_self hHinf

private theorem infra73_union_card_bound {α : Type u} {H : Cardinal.{u}} {S R : Set α}
    (hHinf : ℵ₀ ≤ H) (hS : #S ≤ H) (hR : #R ≤ H) : #((S ∪ R : Set α)) ≤ H :=
  (mk_union_le _ _).trans ((add_le_add hS hR).trans (add_eq_self hHinf).le)

private theorem infra73_full_bound {ι α : Type u} {L0 H : Cardinal.{u}} {J0 S R : Set α}
    (hterms : #ι ≤ L0 * max ℵ₀ #J0) (hL0H : L0 ≤ H) (hHinf : ℵ₀ ≤ H)
    (hJ0 : J0 = S ∪ R) (hS : #S ≤ H) (hR : #R ≤ H) : #ι ≤ H := by
  apply infra73_card_terms_bound hterms hL0H hHinf
  rw [hJ0]
  exact infra73_union_card_bound hHinf hS hR

private theorem infra73_max_components_lt {a b c μ : Cardinal.{u}}
    (h : max (max a b) c < μ) : a < μ ∧ b < μ ∧ c < μ :=
  ⟨lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h,
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h,
    lt_of_le_of_lt (le_max_right _ _) h⟩

/-- **Prop 7.3, block restriction: the block copy A_* (any scheme).** -/
theorem infra_73s_br_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (c : Cardinal.{u} → Cardinal.{u}) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∃ seq : ApproximationSequence q, c (#q.idx + ℵ₀) ≤ seq.τ ∧ seq.τ < μ ∧
          seq.τ + ℵ₀ < #(seq.κIndex) ∧
        ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ #ι < μ ∧
          ∀ (q' : TupleOver K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
            SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
            W.DiagramEq (X := q.host) (Y := q'.host)
              (alignJoint e (typeJoint (p := q) Z)) (alignJoint e' (typeJoint (p := q') Z)) →
            ∃ (Astar : W.Object μ hμ) (i : SystemArrow K S (W.asSystem hμ Astar) (W.asSystem hμ A))
              (hi : W.permitted (X := Astar) (Y := A) i)
              (xs : seq.κIndex × q.idx → Occurrence K S (W.asSystem hμ Astar)),
              (∀ k j, (⟨(xs (k, j)).1, i.onVertex (xs (k, j)).1 (xs (k, j)).2⟩ :
                Occurrence K S (W.asSystem hμ A)) = seq.family k j) ∧
              SameGaloisType (q.restrict i hi) (q'.restrict i hi) e e' := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T69, hT69, H69⟩ := infra_69s_exists_seq W hW T5 hT5
  have := S.vertexFinite
  let L0 : Cardinal.{u} := #(General.SigLab tail.fs)
  let τf : Cardinal.{u} → Cardinal.{u} := fun σ => max (max (c σ) σ) ℵ₀
  let χf : Cardinal.{u} → Cardinal.{u} := fun σ =>
    2 ^ max (tail.g σ) (max σ (General.labelSup tail.fs))
  let hf : Cardinal.{u} → Cardinal.{u} := fun σ =>
    max (max L0 ℵ₀) (max (Order.succ (τf σ + ℵ₀)) (Order.succ (χf σ)))
  let F : Cardinal.{u} → Cardinal.{u} := fun σ => max (max (τf σ) (χf σ)) (hf σ)
  refine ⟨hf, (tail.T ∩ T69) ∩ testingClosed tail.C F,
    (tail.subclass.inter hT69).inter (infra_73s_br_levels hT5 tail F), ?_⟩
  rintro μ ⟨⟨hμT, hμ69⟩, hμF⟩ hμ A q uIdx cIdx e hq hidx
  set σ : Cardinal.{u} := #q.idx + ℵ₀ with hσdef
  have hσ : ℵ₀ ≤ σ := le_add_self; have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hμinf : ℵ₀ ≤ μ := hμ0.le; have hσμ : σ < μ := add_lt_of_lt hμinf hidx hμ0
  have hFμ : F σ < μ := hμF.2.2 σ hσ hσμ
  obtain ⟨hτμ, hχμ, hhμ⟩ := infra73_max_components_lt hFμ; let χ : Cardinal.{u} := χf σ
  -- an approximation list of length `(τ + ℵ₀)⁺`
  obtain ⟨seq0, hlam, hlong0, hτ0μ, hτ0⟩ := H69 μ hμ69 hμ q hq hidx (max (c σ) σ)
    ((le_max_left _ _).trans_lt hτμ)
  obtain ⟨seq, hτeq, hκcard, -⟩ := infra_73s_br_seq seq0 hlong0
  refine ⟨seq, ?_, ?_, ?_, ?_⟩
  · rw [hτeq.trans hτ0]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [hτeq.trans hτ0]; exact hτμ
  · rw [hκcard, hτeq]; exact Order.lt_succ (seq0.τ + ℵ₀)
  -- bounds
  let H : Cardinal.{u} := hf σ
  have hHinf : ℵ₀ ≤ H := (le_max_right L0 ℵ₀).trans (le_max_left _ _)
  have hτH : Order.succ (τf σ + ℵ₀) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hχH : Order.succ χ ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hσH : σ ≤ H := (le_max_right (c σ) σ).trans ((le_max_left _ ℵ₀).trans
    (le_self_add.trans ((Order.le_succ _).trans hτH)))
  let x0 : Cardinal.{u} := max (tail.g σ) (max σ (General.labelSup tail.fs))
  have hx0 : ℵ₀ ≤ x0 := hσ.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hxχ : x0 < χ := cantor x0
  have hσχ : σ < χ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hxχ
  have hlabχ : ∀ v, #(tail.fs.Lab v) < χ := fun v =>
    ((le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hxχ
  have hpow : χ ^ σ = χ := comparisonBound_power hσ ((le_max_left _ _).trans (le_max_right _ _))
  -- the block presentation `A ≅ F(Bk ×ₗ M)`
  let Bk : Type u := (Order.succ σ).ord.ToType
  let M : Type u := lvlOrder μ
  have hBk : #Bk = Order.succ σ := mk_ord_toType _; have hM : #M = μ := mk_lvlOrder hμinf
  have : Nonempty Bk := Cardinal.mk_ne_zero_iff.mp
    (hBk ▸ ((zero_le (a := σ)).trans_lt (Order.lt_succ σ)).ne')
  have : Nonempty (Bk ×ₗ M) := ⟨toLex (Classical.arbitrary Bk, Classical.arbitrary M)⟩
  have : Fact (IsPadded (Bk ×ₗ M)) := ⟨ret_padded _⟩
  have hI : #(Bk ×ₗ M) = μ := blockOrder_card hμinf hσμ
  obtain ⟨ψ, hψp, back, hback⟩ := blockPresentation_iso (tail.N.pres hμ (Bk ×ₗ M) hI) A hμinf
  choose repI hrepI using tail.N.exists_termRep hμ (Bk ×ₗ M) hI
  -- `J₀`: supports of the list and a reservoir of type `χ⁺` in every block
  have hres_le : (Order.succ χ).ord ≤ (max μ 1).ord :=
    Cardinal.ord_le_ord.mpr ((Order.succ_le_of_lt hχμ).trans (le_max_left _ _))
  let ρres : (Order.succ χ).ord.ToType ↪o M := infra73ToTypeLe hres_le
  let L : seq.κIndex × q.idx →
      SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun x => repI (back (seq.family x.1 x.2))
  let SeqSupp : Set (Bk ×ₗ M) := ⋃ x, termSupport (L x)
  let Res : Set (Bk ×ₗ M) := {x | (ofLex x).2 ∈ Set.range ρres}
  let J0 : Set (Bk ×ₗ M) := SeqSupp ∪ Res
  let ιZ : Type u :=
    {t : SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) //
      termSupport t ⊆ J0}
  let Z : ιZ → Occurrence K S (W.asSystem hμ A) :=
    fun t => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI t.val)
  have hfam : #(seq.κIndex × q.idx) ≤ H := by
    rw [mk_prod, lift_id, lift_id, hκcard, hτ0]
    calc Order.succ (τf σ + ℵ₀) * #q.idx ≤ H * H := mul_le_mul' hτH (le_self_add.trans hσH)
      _ = H := mul_eq_self hHinf
  have hιZ := infra73_full_bound (ι := ιZ) (S := SeqSupp) (R := Res)
    (infra_73_card_terms J0) (by exact (le_max_left L0 ℵ₀).trans (le_max_left _ _)) hHinf rfl
    (termSupportUnion_card L hHinf hfam)
    (blockReservoir_card ρres hHinf
      (hBk.trans_le ((Order.succ_le_succ hσχ.le).trans hχH)) (by rwa [mk_ord_toType]))
  refine ⟨ιZ, Z, hιZ, hιZ.trans_lt hhμ, ?_⟩
  intro q' e' hq'ν hMarg hDE
  -- Lemma 6.4 placements of `q` and `q'`
  have hidx' : #q'.idx = #q.idx := Cardinal.mk_congr (e'.trans e.symm)
  have hidxσ' : #q'.idx ≤ σ := hidx'.le.trans le_self_add
  obtain ⟨Jq, _, _, _, hJq, slot0, z0, hz0⟩ :=
    infra_73s_br_place hW tail hμT hI ψ hψp q hq σ χ hσ hσχ hχμ hpow hlabχ le_self_add
  obtain ⟨Jq', _, _, _, hJq', slot1, z1, hz1⟩ :=
    infra_73s_br_place hW tail hμT hI ψ hψp q' hq'ν σ χ hσ hσχ hχμ hpow hlabχ hidxσ'
  -- a candidate block met by neither placement
  obtain ⟨b, clean0, clean1⟩ := blockAvoidsTermSupports slot0 slot1 z0 z1 hσ le_self_add hidxσ'
    (hBk.symm ▸ Order.lt_succ σ)
  -- `A_* = F(J₀ ∪ J)`
  let Sset : Set (Bk ×ₗ M) := J0 ∪ {x | (ofLex x).1 = b}
  have : Nonempty Sset := ⟨⟨toLex (b, Classical.arbitrary M), Or.inr rfl⟩⟩
  have : Fact (IsPadded Sset) := ⟨ret_padded _⟩
  have hS : #Sset = μ := unionBlock_card J0 b hI hM
  let incS : Sset ↪o (Bk ×ₗ M) := OrderEmbedding.subtype _
  obtain ⟨arr, harr, hspec⟩ := (tail.N.atLevel hμ).arrow Sset (Bk ×ₗ M) incS hS hI
  let Astar : W.Object μ hμ := tail.N.pres hμ Sset hS
  let i : SystemArrow K S (W.asSystem hμ Astar) (W.asSystem hμ A) := SystemArrow.comp arr ψ
  have hi : W.permitted (X := Astar) (Y := A) i := W.comp arr ψ harr hψp
  have himg : ∀ t : SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) Sset,
      General.occMap i (tail.N.occ hμ Sset hS t) =
        General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI (SupportTerm.along incS t)) := by
    intro t
    have h1 := (tail.N.atLevel hμ).occMap_arrow_eq_pushOcc incS hS hI arr hspec
      (tail.N.occ hμ Sset hS t)
    have h2 := (tail.N.atLevel hμ).pushOcc_term incS hS hI t.label.1 (General.sigTerm t)
    exact (congrArg (General.occMap ψ) h1).trans (congrArg (General.occMap ψ) h2)
  have hsub : ∀ x, termSupport (L x) ⊆ Sset := fun x y hy =>
    Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x, hy⟩))
  let xs : seq.κIndex × q.idx → Occurrence K S (W.asSystem hμ Astar) :=
    fun x => tail.N.occ hμ Sset hS ((L x).restrict Sset (hsub x))
  refine ⟨Astar, i, hi, xs, ?_, ?_⟩
  · intro k j
    have h := himg ((L (k, j)).restrict Sset (hsub (k, j)))
    rw [SupportTerm.along_restrict, hrepI, hback] at h
    exact h
  -- the restrictions to `A_*` agree on every test (the testing theorem)
  by_contra hneq
  have hιμ : #(uIdx ⊕ cIdx) < μ := by rw [← Cardinal.mk_congr e]; exact hidx
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT (q.restrict i hi)
    (q'.restrict i hi) e e' hq hq'ν hιμ hneq
  have hσ' : max #(uIdx ⊕ cIdx) ℵ₀ = σ := by
    rw [← Cardinal.mk_congr e, hσdef, add_eq_max' le_rfl]
  rw [hσ'] at hβ
  have hβχ : #β ≤ χ := hβ.trans ((le_max_left _ _).trans hxχ.le)
  apply hnot
  choose repS hrepS using tail.N.exists_termRep hμ Sset hS
  let sT : β → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun j => SupportTerm.along incS (repS (Y j))
  have hY : ∀ j, General.occMap i (Y j) =
      General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI (sT j)) := by
    intro j; rw [← himg, hrepS]
  let T : Set (Bk ×ₗ M) := ⋃ j, termSupport (sT j)
  have hsT : ∀ j k, (sT j).pos k ∈ T := fun j k => Set.mem_iUnion.mpr ⟨j, k, rfl⟩
  obtain ⟨mv, hmono, hout, hin, hmJ0⟩ :=
    moveSupportIntoReservoir (hx0.trans hxχ.le) hβχ b ρres J0 (fun _ hr => Or.inr hr) sT
      (fun j k => ((repS (Y j)).pos k).property)
  let mT : β → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M) :=
    fun j => infra73MoveTerm mv T hmono (sT j) (hsT j)
  let κm : β → ιZ := fun j => ⟨mT j, hmJ0 j⟩
  have hlen0 : #(q.idx ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμinf hidx (hβχ.trans_lt hχμ)
  have hlen1 : #(q'.idx ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id, hidx']; exact add_lt_of_lt hμinf hidx (hβχ.trans_lt hχμ)
  have hlenβ : #((uIdx ⊕ cIdx) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμinf hιμ (hβχ.trans_lt hχμ)
  have hlenZ : #((uIdx ⊕ cIdx) ⊕ ιZ) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hμinf hιμ (hιZ.trans_lt hhμ)
  have a0 := infra_73s_br_moved tail hI ψ q hJq slot0 z0 hz0 b clean0 mv T hmono hout hin
    hβχ hlen0 sT hsT
  have a1 := infra_73s_br_moved tail hI ψ q' hJq' slot1 z1 hz1 b clean1 mv T hmono hout hin
    hβχ hlen1 sT hsT
  have al0 := infra_73s_diag_comp rfl (Sum.map e.symm id) _ _ (by rw [hq]; exact hlen0)
    (by rw [hq]; exact hlenβ) a0
  have al1 := infra_73s_diag_comp rfl (Sum.map e'.symm id) _ _ (by rw [hq'ν]; exact hlen1)
    (by rw [hq'ν]; exact hlenβ) a1
  have hZ := infra_73s_diag_comp (hq.trans hq'ν.symm) (Sum.map id κm) _ _
    (by rw [hq]; exact hlenZ) (by rw [hq]; exact hlenβ) hDE
  have hZ' : W.DiagramEq (X := q.host) (Y := q'.host)
      (fun c => typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (mT j))) (Sum.map e.symm id c))
      (fun c => typeJoint (p := q') (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (mT j))) (Sum.map e'.symm id c)) := by
    convert hZ using 1 <;> funext c <;> cases c <;> rfl
  have hc := W.diagram_trans _ _ _ _ _ _ al0
    (W.diagram_trans _ _ _ _ _ _ hZ' (W.diagram_symm _ _ _ _ al1))
  have e1 : alignJoint e (typeJoint (p := q.restrict i hi) Y) =
      fun c => typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (sT j))) (Sum.map e.symm id c) := by
    funext c
    cases c with
    | inl x => rfl
    | inr j =>
      exact congrArg (fun o : Occurrence K S (W.asSystem hμ A) =>
        (⟨o.1, q.incl.onVertex o.1 o.2⟩ : Occurrence K S (W.asSystem q.hν q.host))) (hY j)
  have e2 : alignJoint e' (typeJoint (p := q'.restrict i hi) Y) =
      fun c => typeJoint (p := q') (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (sT j))) (Sum.map e'.symm id c) := by
    funext c
    cases c with
    | inl x => rfl
    | inr j =>
      exact congrArg (fun o : Occurrence K S (W.asSystem hμ A) =>
        (⟨o.1, q'.incl.onVertex o.1 o.2⟩ : Occurrence K S (W.asSystem q'.hν q'.host))) (hY j)
  rw [← e1, ← e2] at hc
  exact hc

end
end AEC
