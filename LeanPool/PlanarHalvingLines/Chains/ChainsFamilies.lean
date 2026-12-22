/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Chains.ChainsFlows

/-! # Weights and rectangle masses of chain families -/

@[expose] public section

namespace Halving.Chains.Chain

open Finset Halving.Flags

section Fam

variable {V : Type*}

/-- The wsum given by `(fam.map Prod.fst).sum`. -/
def wsum (fam : List (ℝ × List V)) : ℝ := (fam.map Prod.fst).sum

open Classical in
/-- The msum given by `(fam.map fun p => if ∃ P ∈ p.2, Q P then p.1 else 0).sum`. -/
noncomputable def msum (fam : List (ℝ × List V)) (Q : V → Prop) : ℝ :=
  (fam.map fun p => if ∃ P ∈ p.2, Q P then p.1 else 0).sum

/-- The fam of given by `S.toList.map fun a => (w a, ch a)`. -/
noncomputable def famOf {α : Type*} (S : Finset α) (w : α → ℝ) (ch : α → List V) :
    List (ℝ × List V) :=
  S.toList.map fun a => (w a, ch a)

theorem wsum_append (l₁ l₂ : List (ℝ × List V)) : wsum (l₁ ++ l₂) = wsum l₁ + wsum l₂ := by
  simp [wsum]

theorem msum_append (l₁ l₂ : List (ℝ × List V)) (Q : V → Prop) :
    msum (l₁ ++ l₂) Q = msum l₁ Q + msum l₂ Q := by
  simp [msum]

theorem wsum_famOf {α : Type*} (S : Finset α) (w : α → ℝ) (ch : α → List V) :
    wsum (famOf S w ch) = ∑ a ∈ S, w a := by
  simp [wsum, famOf, Function.comp_def]

open Classical in
theorem msum_famOf {α : Type*} (S : Finset α) (w : α → ℝ) (ch : α → List V) (Q : V → Prop) :
    msum (famOf S w ch) Q = ∑ a ∈ S, if ∃ P ∈ ch a, Q P then w a else 0 := by
  simp [msum, famOf, Function.comp_def]

theorem mem_famOf {α : Type*} {S : Finset α} {w : α → ℝ} {ch : α → List V} {p : ℝ × List V}
    (h : p ∈ famOf S w ch) : ∃ a ∈ S, p = (w a, ch a) := by
  simp only [famOf, List.mem_map, mem_toList] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, rfl⟩

theorem msum_nonneg {fam : List (ℝ × List V)} (h : ∀ p ∈ fam, 0 ≤ p.1) (Q : V → Prop) :
    0 ≤ msum fam Q := by
  classical
  unfold msum
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  split_ifs
  · exact h p hp
  · exact le_rfl

/-- The uniform condition `∀ p ∈ fam, 0 ≤ p.1 ∧ (∀ P ∈ p.2, P ∈ U) ∧ p.2.IsChain Rel`. -/
def Good (U : Finset V) (Rel : V → V → Prop) (fam : List (ℝ × List V)) : Prop :=
  ∀ p ∈ fam, 0 ≤ p.1 ∧ (∀ P ∈ p.2, P ∈ U) ∧ p.2.IsChain Rel

theorem Good.append {U : Finset V} {Rel : V → V → Prop} {l₁ l₂ : List (ℝ × List V)}
    (h₁ : Good U Rel l₁) (h₂ : Good U Rel l₂) : Good U Rel (l₁ ++ l₂) := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact h₁ p h
  · exact h₂ p h

theorem good_famOf {α : Type*} {U : Finset V} {Rel : V → V → Prop} {S : Finset α} {w : α → ℝ}
    {ch : α → List V} (h : ∀ a ∈ S, 0 ≤ w a ∧ (∀ P ∈ ch a, P ∈ U) ∧ (ch a).IsChain Rel) :
    Good U Rel (famOf S w ch) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := mem_famOf hp
  exact h a ha

open Classical in
theorem msum_single {α : Type*} (S : Finset α) (c : ℝ) (f : α → V) (Q : V → Prop) :
    msum (famOf S (fun _ => c) fun a => [f a]) Q = c * (S.filter fun a => Q (f a)).card := by
  rw [msum_famOf]
  simp only [List.mem_singleton, exists_eq_left]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

open Classical in
theorem msum_const {α : Type*} (S : Finset α) (c : ℝ) (ch : α → List V) (Q : V → Prop) :
    msum (famOf S (fun _ => c) ch) Q = c * (S.filter fun a => ∃ P ∈ ch a, Q P).card := by
  rw [msum_famOf, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

open Classical in
theorem msum_sigma_const {α β : Type*} (s : Finset α) (t : α → Finset β) (c : ℝ)
    (ch : α → β → List V) (Q : V → Prop) :
    msum (famOf (s.sigma fun a => t a) (fun _ => c) fun a => ch a.1 a.2) Q =
      c * ∑ a ∈ s, (((t a).filter fun b => ∃ P ∈ ch a b, Q P).card : ℝ) := by
  rw [msum_famOf, sum_sigma, mul_sum]
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

end Fam

section Pairs
variable {V : Type*} [DecidableEq V]

/-- The uend given by `if a ∈ U then a else b`. -/
def uend (U : Finset V) (a b : V) : V := if a ∈ U then a else b

theorem card_xp (L G U' : Finset V) :
    (L ∩ U').card * (G \ U').card + (L \ U').card * (G ∩ U').card =
      ((L ×ˢ G).filter fun p => p.1 ∈ U' ↔ p.2 ∉ U').card := by
  rw [← card_product, ← card_product, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_product, mem_inter, mem_sdiff, mem_filter]
    tauto
  · rw [disjoint_left]
    intro p h1 h2
    simp only [mem_product, mem_inter, mem_sdiff] at h1 h2
    tauto

open Classical in
theorem card_xp_filter_le (L G U : Finset V) (Q : V → Prop) :
    ((L ×ˢ G).filter fun p => p.1 ∈ U.filter Q ↔ p.2 ∉ U.filter Q).card ≤
      ((L ×ˢ G).filter fun p => (p.1 ∈ U ↔ p.2 ∉ U) ∧ Q (uend U p.1 p.2)).card +
      ((L ×ˢ G).filter fun p => p.1 ∈ U ∧ p.2 ∈ U ∧ ¬ (Q p.1 ↔ Q p.2)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  rw [mem_filter] at hp
  rw [mem_union, mem_filter, mem_filter]
  obtain ⟨hp1, hp2⟩ := hp
  simp only [mem_filter] at hp2
  unfold uend
  by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ U
  · right; exact ⟨hp1, h1, h2, by tauto⟩
  · left; refine ⟨hp1, by tauto, ?_⟩; rw [ite_eq_left h1]; tauto
  · left; refine ⟨hp1, by tauto, ?_⟩; rw [ite_eq_right h1]; tauto
  · exfalso; tauto

theorem card_filter_product {α β : Type*} (R : Finset α) (U : Finset β) (p : α × β → Prop)
    [DecidablePred p] :
    ((R ×ˢ U).filter p).card = ∑ i ∈ R, (U.filter fun l => p (i, l)).card := by
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro i _
  rw [card_filter]

end Pairs

section Families

variable {N : ℕ} (F : FlagSetup N)

/-- The numerical ch rel used in the chain estimate. -/
def chRel (sI θ : ℝ) (P Q : Fin N) : Prop :=
  F.x P < F.x Q ∧ 0 ≤ (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ∧
    (F.y Q - sI * F.x Q) - (F.y P - sI * F.x P) ≤ θ * (F.x Q - F.x P)

/-- The rect given by `F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y`. -/
def rect (sI : ℝ) (X Y : Set ℝ) (P : Fin N) : Prop := F.x P ∈ X ∧ F.y P - sI * F.x P ∈ Y

/-- The sh le given by `F.x P ≤ F.x Q ∧ F.y P - sI * F.x P ≤ F.y Q - sI * F.x Q`. -/
def shLe (sI : ℝ) (P Q : Fin N) : Prop :=
  F.x P ≤ F.x Q ∧ F.y P - sI * F.x P ≤ F.y Q - sI * F.x Q

theorem rect_conv (sI : ℝ) {X Y : Set ℝ} (hX : X.OrdConnected) (hY : Y.OrdConnected) :
    ∀ a b c, rect F sI X Y a → rect F sI X Y c → shLe F sI a b → shLe F sI b c →
      rect F sI X Y b := by
  intro a b c ha hc hab hbc
  exact ⟨hX.out ha.1 hc.1 ⟨hab.1, hbc.1⟩, hY.out ha.2 hc.2 ⟨hab.2, hbc.2⟩⟩

theorem shLe_of_chRel {sI θ : ℝ} {P Q : Fin N} (h : chRel F sI θ P Q) : shLe F sI P Q :=
  ⟨h.1.le, by linarith [h.2.1]⟩
theorem chRel_of_slope {I : Set ℝ} {sI θ : ℝ} (hθ : ∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ)
    {l g : Fin N} (hx : F.x l < F.x g) (hs : (F.y g - F.y l) / (F.x g - F.x l) ∈ I) :
    chRel F sI θ l g :=
  rel_of_slope hx (hθ _ hs).1 (hθ _ hs).2

theorem chRel_act {I : Set ℝ} {sI θ : ℝ} (hθ : ∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) {j : ℕ}
    (hj : j ∈ F.exSteps I) : chRel F sI θ (F.out j) (F.inn j) := by
  obtain ⟨h1, h2, h3⟩ := (mem_exSteps F.toStepSys).1 hj
  exact chRel_of_slope F hθ (exSlope_mem F.toStepSys h1 h2).1 h3

open Classical in
theorem famA (I : Set ℝ) (U : Finset (Fin N)) (Rel : Fin N → Fin N → Prop) :
    ∃ fam, Good U Rel fam ∧ wsum fam = ((F.active I ∩ U).card : ℝ) / N ∧
      ∀ Q : Fin N → Prop, ((F.active I ∩ U.filter Q).card : ℝ) / N ≤ msum fam Q := by
  refine ⟨famOf (F.active I ∩ U) (fun _ => (1 : ℝ) / N) fun P => [P], ?_, ?_, ?_⟩
  · refine good_famOf fun a ha => ⟨by positivity, ?_, List.IsChain.singleton a⟩
    intro P hP; rw [List.mem_singleton.1 hP]; exact (mem_inter.1 ha).2
  · rw [wsum_famOf, sum_const, nsmul_eq_mul]; ring
  · intro Q
    rw [msum_single, inter_filter]
    apply le_of_eq; ring

open Classical in
theorem famBx (I : Set ℝ) (U : Finset (Fin N)) (Rel : Fin N → Fin N → Prop) :
    ∃ fam, Good U Rel fam ∧ wsum fam = F.Bm I U ∧
      ∀ Q : Fin N → Prop,
        (((F.crossSteps I U).filter fun j => Q (uend U (F.out j) (F.inn j))).card : ℝ) / N ≤
          msum fam Q := by
  refine ⟨famOf (F.crossSteps I U) (fun _ => (1 : ℝ) / N) fun j => [uend U (F.out j) (F.inn j)],
    ?_, ?_, ?_⟩
  · refine good_famOf fun j hj => ⟨by positivity, ?_, List.IsChain.singleton _⟩
    intro P hP
    rw [List.mem_singleton.1 hP]
    have hj' : (F.out j ∈ U ↔ F.inn j ∉ U) := by
      unfold StepSys.crossSteps at hj; exact (mem_filter.1 hj).2
    unfold uend; split_ifs with h
    · exact h
    · by_contra h'; exact h (hj'.2 h')
  · rw [wsum_famOf, sum_const, nsmul_eq_mul, StepSys.Bm]; ring
  · intro Q
    rw [msum_single]
    apply le_of_eq; ring

open Classical in
theorem Bm_filter_le (I : Set ℝ) (U : Finset (Fin N)) (Q : Fin N → Prop) :
    F.Bm I (U.filter Q) ≤
      (((F.crossSteps I U).filter fun j => Q (uend U (F.out j) (F.inn j))).card : ℝ) / N +
      ((((F.exSteps I) ×ˢ U).filter fun e => e.2 ∈ Ls F.M e.1 ∧ F.inn e.1 ∈ U ∧
          ¬ (Q e.2 ↔ Q (F.inn e.1))).card : ℝ) / N := by
  rw [StepSys.Bm, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le]
  set S := F.crossSteps I (U.filter Q)
  have hsplit := card_filter_add_card_filter_not (s := S) (fun j => F.out j ∈ U ∧ F.inn j ∈ U)
  rw [← hsplit, add_comm]
  apply add_le_add
  · apply card_le_card
    intro j hj
    simp only [S, StepSys.crossSteps, mem_filter] at hj ⊢
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
    refine ⟨⟨hj1, ?_⟩, ?_⟩
    · by_cases h1 : F.out j ∈ U <;> by_cases h2 : F.inn j ∈ U <;> simp_all
    · unfold uend
      by_cases h1 : F.out j ∈ U <;> by_cases h2 : F.inn j ∈ U <;> simp_all
  · apply card_le_card_of_injOn (fun j => (j, F.out j))
    · intro j hj
      simp only [S, StepSys.crossSteps, coe_filter, Set.mem_ofPred_eq, mem_filter] at hj ⊢
      obtain ⟨⟨hj1, hj2⟩, hj3, hj4⟩ := hj
      obtain ⟨a1, a2, -⟩ := (mem_exSteps F.toStepSys).1 hj1
      refine ⟨mem_product.2 ⟨hj1, hj3⟩, ?_, hj4, ?_⟩
      · rw [Ls_ex F.toStepSys a1 a2]; exact mem_singleton_self _
      · simp_all
    · intro a _ b _ h
      exact (Prod.ext_iff.1 h).1

open Classical in
theorem famBm {I : Set ℝ} (hI : I.OrdConnected) {sI θ : ℝ} (hθ : ∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ)
    (U : Finset (Fin N)) :
    ∃ fam, Good U (chRel F sI θ) fam ∧
      wsum fam ≤ ((F.active I ∩ U).card : ℝ) / N + F.Bm I U ∧
      ∀ X Y : Set ℝ, X.OrdConnected → Y.OrdConnected →
        ((((F.exSteps I) ×ˢ U).filter fun e => e.2 ∈ Ls F.M e.1 ∧ F.inn e.1 ∈ U ∧
          ¬ (rect F sI X Y e.2 ↔ rect F sI X Y (F.inn e.1))).card : ℝ) / N ≤
          2 * msum fam (rect F sI X Y) := by
  have hF := act_flow F.toStepSys hI
  obtain ⟨H, ch, hcard, hU, hch, hcross⟩ := hF.chains (U := U) F.T
    (fun k hk => ((mem_exSteps F.toStepSys).1 hk).1.le)
  refine ⟨famOf H (fun _ => (1 : ℝ) / N) ch, ?_, ?_, ?_⟩
  · refine good_famOf fun h hh => ⟨by positivity, hU h hh, ?_⟩
    refine hch (chRel F sI θ) ?_ h hh
    intro k hk l hl _ _
    obtain ⟨a1, a2, -⟩ := (mem_exSteps F.toStepSys).1 hk
    rw [Ls_ex F.toStepSys a1 a2, mem_singleton] at hl
    rw [hl]; exact chRel_act F hθ hk
  · rw [wsum_famOf, sum_const, nsmul_eq_mul, StepSys.Bm, ← add_div, ← Nat.cast_add]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Nat.cast_le]
    refine le_trans hcard (add_le_add ?_ ?_)
    · apply card_le_card
      intro g hg
      simp only [mem_filter] at hg
      obtain ⟨hgU, k, hk, hgk⟩ := hg
      obtain ⟨a1, a2, -⟩ := (mem_exSteps F.toStepSys).1 hk
      rw [Gs_ex F.toStepSys a1 a2, mem_singleton] at hgk
      exact mem_inter.2 ⟨(mem_active F.toStepSys).2 ⟨k, hk, Or.inr hgk⟩, hgU⟩
    · apply card_le_card_of_injOn Prod.fst
      · intro e he
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at he
        obtain ⟨⟨he1, he2⟩, he3, he4⟩ := he
        obtain ⟨a1, a2, -⟩ := (mem_exSteps F.toStepSys).1 he1
        rw [Ls_ex F.toStepSys a1 a2, mem_singleton] at he3
        simp only [StepSys.crossSteps, coe_filter, Set.mem_ofPred_eq]
        refine ⟨he1, ?_⟩
        rw [← he3]
        exact ⟨fun _ => he4, fun _ => he2⟩
      · intro a ha b hb hab
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at ha hb
        obtain ⟨a1, a2, -⟩ := (mem_exSteps F.toStepSys).1 ha.1.1
        have ha3 := ha.2.1; have hb3 := hb.2.1
        rw [Ls_ex F.toStepSys a1 a2, mem_singleton] at ha3
        rw [← hab, Ls_ex F.toStepSys a1 a2, mem_singleton] at hb3
        exact Prod.ext hab (ha3.trans hb3.symm)
  · intro X Y hX hY
    have := hcross (shLe F sI) (fun a => ⟨le_rfl, le_rfl⟩)
      (fun a b c h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩) ?_ (rect F sI X Y)
      (rect_conv F sI hX hY)
    · rw [msum_const]
      have key := (Nat.cast_le (α := ℝ)).2 this
      push_cast at key
      refine le_trans (div_le_div_of_nonneg_right key (Nat.cast_nonneg _)) (le_of_eq ?_)
      ring
    · intro k hk l hl _ _
      obtain ⟨a1, a2, -⟩ := (mem_exSteps F.toStepSys).1 hk
      rw [Ls_ex F.toStepSys a1 a2, mem_singleton] at hl
      rw [hl]; exact shLe_of_chRel F (chRel_act F hθ hk)

/-- The dc given by `(Ls (Mc F) i).card`. -/
noncomputable def Dc (i : ℕ) : ℕ := (Ls (Mc F) i).card

open Classical in
/--
The filtered set `((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p => p.1 ∈ U' ↔ p.2 ∉ U').card`
used by `Chain`.
-/
noncomputable def xpc (i : ℕ) (U' : Finset (Fin N)) : ℕ :=
  ((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p => p.1 ∈ U' ↔ p.2 ∉ U').card

open Classical in
theorem B'_eq (I : Set ℝ) (U' : Finset (Fin N)) :
    F.B' I U' = ∑ i ∈ compR F I, (xpc F i U' : ℝ) / (N * Dc F i) := by
  unfold FlagSetup.B' compR
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs
  · unfold StepSys.cross xpc Dc
    rw [← card_xp]
    rfl
  · rfl

open Classical in
theorem famCx (I : Set ℝ) (U : Finset (Fin N)) (Rel : Fin N → Fin N → Prop) :
    ∃ fam, Good U Rel fam ∧ wsum fam = F.B' I U ∧
      ∀ Q : Fin N → Prop,
        ∑ i ∈ compR F I, ((((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p =>
            (p.1 ∈ U ↔ p.2 ∉ U) ∧ Q (uend U p.1 p.2)).card : ℕ) : ℝ) / (N * Dc F i) ≤
          msum fam Q := by
  let S := (compR F I).sigma fun i =>
    (Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p => p.1 ∈ U ↔ p.2 ∉ U
  refine ⟨famOf S (fun a => (1 : ℝ) / (N * Dc F a.1)) fun a => [uend U a.2.1 a.2.2], ?_, ?_, ?_⟩
  · refine good_famOf fun a ha => ⟨by positivity, ?_, List.IsChain.singleton _⟩
    intro P hP
    rw [List.mem_singleton.1 hP]
    have ha' := (mem_filter.1 (mem_sigma.1 ha).2).2
    unfold uend; split_ifs with h
    · exact h
    · by_contra h'; exact h (ha'.2 h')
  · rw [wsum_famOf, B'_eq, sum_sigma]
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [sum_const, nsmul_eq_mul]
    unfold xpc
    ring
  · intro Q
    rw [msum_famOf, sum_sigma]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    dsimp only
    simp only [List.mem_singleton, exists_eq_left]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
    ring

open Classical in
theorem B'_filter_le (I : Set ℝ) (U : Finset (Fin N)) (Q : Fin N → Prop) :
    F.B' I (U.filter Q) ≤
      ∑ i ∈ compR F I, ((((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p =>
            (p.1 ∈ U ↔ p.2 ∉ U) ∧ Q (uend U p.1 p.2)).card : ℕ) : ℝ) / (N * Dc F i) +
      ∑ i ∈ compR F I, ((((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p =>
            p.1 ∈ U ∧ p.2 ∈ U ∧ ¬ (Q p.1 ↔ Q p.2)).card : ℕ) : ℝ) / (N * Dc F i) := by
  rw [B'_eq, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  exact card_xp_filter_le _ _ U Q

/-- The product over `i ∈ compR F I` of `max (Dc F i) 1`. -/
noncomputable def Kc (I : Set ℝ) : ℕ := ∏ i ∈ compR F I, max (Dc F i) 1

theorem Kc_pos (I : Set ℝ) : 0 < Kc F I := by
  unfold Kc
  apply prod_pos
  intro i _; exact lt_max_of_lt_right Nat.one_pos

theorem Dc_dvd {I : Set ℝ} {i : ℕ} (hi : i ∈ compR F I) (hD : 0 < Dc F i) : Dc F i ∣ Kc F I := by
  have h : Dc F i ∣ max (Dc F i) 1 := by rw [max_eq_left hD]
  exact h.trans (dvd_prod_of_mem _ hi)

theorem sum_c_card (I : Set ℝ) (U : Finset (Fin N)) (P2 : Fin N → Fin N → Prop)
    [∀ a b, Decidable (P2 a b)] :
    ∑ c ∈ range (Kc F I), (((compR F I) ×ˢ U).filter fun e => e.2 ∈ Ls (Mc F) e.1 ∧
        P2 e.2 (shift (Ls (Mc F) e.1) (Gs (Mc F) e.1) c e.2)).card =
      ∑ i ∈ compR F I, (Kc F I / Dc F i) *
        ((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p => p.1 ∈ U ∧ P2 p.1 p.2).card := by
  simp only [card_filter_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hfl : ∀ c, (U.filter fun l => l ∈ Ls (Mc F) i ∧
      P2 l (shift (Ls (Mc F) i) (Gs (Mc F) i) c l)) =
      (Ls (Mc F) i).filter fun l => l ∈ U ∧ P2 l (shift (Ls (Mc F) i) (Gs (Mc F) i) c l) := by
    intro c; ext l; simp only [mem_filter]; tauto
  simp only [hfl]
  rcases Nat.eq_zero_or_pos (Dc F i) with hD | hD
  · have hL : Ls (Mc F) i = ∅ := card_eq_zero.1 hD
    simp [hL]
  · have hc := card_Lc_eq F (compR_lt F hi)
    have hK : Kc F I = (Gs (Mc F) i).card * (Kc F I / Dc F i) := by
      rw [← hc]; exact (Nat.mul_div_cancel' (Dc_dvd F hi hD)).symm
    rw [hK, sum_card_shift hc _ (fun l g => l ∈ U ∧ P2 l g)]
    rw [← hK]
    simp only [card_filter_product]

theorem cast_Kdiv {I : Set ℝ} {i : ℕ} (hi : i ∈ compR F I) (x : ℝ) :
    (1 : ℝ) / (N * Kc F I) * (((Kc F I / Dc F i : ℕ) : ℝ) * x) = x / (N * Dc F i) := by
  rcases Nat.eq_zero_or_pos (Dc F i) with hD | hD
  · simp [hD]
  · have hK := Kc_pos F I
    rw [Nat.cast_div (Dc_dvd F hi hD) (by exact_mod_cast hD.ne')]
    have : (Kc F I : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have : (Dc F i : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp

theorem comp_edge {I : Set ℝ} {sI θ : ℝ} (hθ : ∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) (c : ℕ) :
    ∀ k ∈ compR F I, ∀ l ∈ Ls (Mc F) k,
      chRel F sI θ l (shift (Ls (Mc F) k) (Gs (Mc F) k) c l) := by
  intro k hk l hl
  have hg := shift_mem (card_Lc_eq F (compR_lt F hk)) hl c
  obtain ⟨hx, hs⟩ := comp_slope F hk hl hg
  exact chRel_of_slope F hθ hx hs

open Classical in
theorem famCm {I : Set ℝ} (hI : I.OrdConnected) {sI θ : ℝ} (hθ : ∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ)
    (U : Finset (Fin N)) :
    ∃ fam, Good U (chRel F sI θ) fam ∧
      wsum fam ≤ ((F.active I ∩ U).card : ℝ) / N + F.B' I U ∧
      ∀ X Y : Set ℝ, X.OrdConnected → Y.OrdConnected →
        ∑ i ∈ compR F I, ((((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p =>
            p.1 ∈ U ∧ p.2 ∈ U ∧ ¬ (rect F sI X Y p.1 ↔ rect F sI X Y p.2)).card : ℕ) : ℝ) /
            (N * Dc F i) ≤ 2 * msum fam (rect F sI X Y) := by
  set K := Kc F I
  have hex := fun c : ℕ => (comp_flow F hI c).chains (U := U) (2 * F.m)
    (fun k hk => by have := compR_lt F hk; omega)
  choose Hf chf hcard hU hch hcross using hex
  refine ⟨famOf ((range K).sigma fun c => Hf c) (fun _ => (1 : ℝ) / (N * K))
    fun a => chf a.1 a.2, ?_, ?_, ?_⟩
  · refine good_famOf fun a ha => ⟨by positivity, hU a.1 a.2 (mem_sigma.1 ha).2,
      hch a.1 (chRel F sI θ) (fun k hk l hl _ _ => comp_edge F hθ a.1 k hk l hl) a.2
        (mem_sigma.1 ha).2⟩
  · rw [wsum_famOf, sum_const, nsmul_eq_mul, card_sigma]
    have hgain : (U.filter fun g => ∃ k ∈ compR F I, g ∈ Gs (Mc F) k).card ≤
        (F.active I ∩ U).card := by
      apply card_le_card
      intro g hg
      simp only [mem_filter] at hg
      obtain ⟨hgU, k, hk, hgk⟩ := hg
      exact mem_inter.2 ⟨Gc_active F hk hgk, hgU⟩
    have hsum : ∑ c ∈ range K, (Hf c).card ≤
        K * (F.active I ∩ U).card + ∑ i ∈ compR F I, (K / Dc F i) * xpc F i U := by
      calc ∑ c ∈ range K, (Hf c).card
          ≤ ∑ c ∈ range K, ((F.active I ∩ U).card +
              (((compR F I) ×ˢ U).filter fun e => e.2 ∈ Ls (Mc F) e.1 ∧
                shift (Ls (Mc F) e.1) (Gs (Mc F) e.1) c e.2 ∉ U).card) := by
            apply sum_le_sum; intro c _
            exact le_trans (hcard c) (add_le_add_left hgain _)
        _ = K * (F.active I ∩ U).card + ∑ i ∈ compR F I, (K / Dc F i) *
              ((Ls (Mc F) i ×ˢ Gs (Mc F) i).filter fun p => p.1 ∈ U ∧ p.2 ∉ U).card := by
            rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
            congr 1
            exact sum_c_card F I U (fun _ g => g ∉ U)
        _ ≤ _ := by
            apply Nat.add_le_add_left
            apply sum_le_sum; intro i _
            apply Nat.mul_le_mul_left
            apply card_le_card
            intro p hp
            simp only [mem_filter] at hp ⊢
            exact ⟨hp.1, by tauto⟩
    have hsumR : (∑ c ∈ range K, ((Hf c).card : ℝ)) ≤
        K * ((F.active I ∩ U).card : ℝ) +
          ∑ i ∈ compR F I, ((K / Dc F i : ℕ) : ℝ) * (xpc F i U : ℝ) := by
      exact_mod_cast hsum
    rw [B'_eq]
    calc ((∑ c ∈ range K, (Hf c).card : ℕ) : ℝ) * (1 / (N * K))
        = 1 / (N * K) * ∑ c ∈ range K, ((Hf c).card : ℝ) := by push_cast; ring
      _ ≤ 1 / (N * K) * (K * ((F.active I ∩ U).card : ℝ) +
          ∑ i ∈ compR F I, ((K / Dc F i : ℕ) : ℝ) * (xpc F i U : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumR (by positivity)
      _ = ((F.active I ∩ U).card : ℝ) / N +
          ∑ i ∈ compR F I, (xpc F i U : ℝ) / (N * Dc F i) := by
          rw [mul_add, mul_sum]
          congr 1
          · have : (K : ℝ) ≠ 0 := by exact_mod_cast (Kc_pos F I).ne'
            rcases Nat.eq_zero_or_pos N with hN | hN
            · simp [hN]
            · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
              field_simp
          · apply sum_congr rfl; intro i hi; exact cast_Kdiv F hi _
  · intro X Y hX hY
    rw [msum_sigma_const]
    have hle := sum_le_sum fun c (_ : c ∈ range K) =>
      hcross c (shLe F sI) (fun a => ⟨le_rfl, le_rfl⟩)
        (fun a b c h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩)
        (fun k hk l hl _ _ => shLe_of_chRel F (comp_edge F hθ c k hk l hl)) (rect F sI X Y)
        (rect_conv F sI hX hY)
    have h3 := (sum_c_card F I U (fun l g => g ∈ U ∧
        ¬ (rect F sI X Y l ↔ rect F sI X Y g))).symm.le.trans hle
    have h4 := (Nat.cast_le (α := ℝ)).2 h3
    push_cast at h4
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left h4
      (by positivity : (0 : ℝ) ≤ 1 / (N * K))) (le_of_eq ?_))
    · rw [mul_sum]
      apply sum_congr rfl; intro i hi; exact (cast_Kdiv F hi _).symm
    · rw [← mul_sum]; ring

end Families

end Halving.Chains.Chain
