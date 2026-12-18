/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.SupportClosure
public import LeanPool.AbstractElementaryCategoricity.Section6.StationaryFreeExtension
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevelAmalgam
public import LeanPool.AbstractElementaryCategoricity.Section5.SingleModelPackage
public import LeanPool.AbstractElementaryCategoricity.Section5.TermTemplate
public import LeanPool.AbstractElementaryCategoricity.Section4.CompactPlacement
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Linter.Style

/-!
# Fresh strips for Proposition 6.15

Same-level packaging for `SingleModelData`, with `G = P.E`. Two constructions live here:

* `infra_615_terminal` — the one-sided enlargement `J ⊕ₗ (ℕ ×ₗ lvlOrder μ)`. Every old
  position lies to the left of every fiber. This is infrastructure, not Proposition 6.15.
* The two-sided enlargement used by `proposition_6_15`: a cut of `J`, a convex strip of
  countably many `μ`-fibers inserted at the cut, and old points on both sides. Side-of-strip
  colors are passed to Lemma 6.14 and used when a realized support sits in the fresh fiber.

A general presentation `G ≠ P.E` is not claimed.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal FirstOrder Function Set Sum

attribute [local instance] Classical.propDecidable

variable {K : AbstractElementaryClass.{u}}

/-! ## Levels closed for every smaller tuple length -/

/-- The padded profile recursion is monotone in the tuple-length parameter. -/
theorem infra_615_pad_mono_arg {σ σ' b β₀ : Cardinal.{u}} (hσ : σ ≤ σ') (i : Ordinal.{u}) :
    infra69PadRecursion σ b β₀ i ≤ infra69PadRecursion σ' b β₀ i := by
  refine WellFounded.induction
    (C := fun i => infra69PadRecursion σ b β₀ i ≤ infra69PadRecursion σ' b β₀ i)
    wellFounded_lt i ?_
  intro i ih
  by_cases h0 : i = 0
  · rw [h0, infra_69_pad_recursion_zero, infra_69_pad_recursion_zero]
  · by_cases hsuc : ∃ j, i = Order.succ j
    · obtain ⟨j, hj⟩ := hsuc
      have hlt : j < i := by rw [hj]; exact Order.lt_succ j
      rw [hj, infra_69_pad_recursion_succ, infra_69_pad_recursion_succ]
      exact add_le_add (add_le_add (power_le_power_left two_ne_zero (ih j hlt)) hσ) le_rfl
    · rw [infra_69_pad_recursion_limit h0 (fun j hj => hsuc ⟨j, hj⟩),
        infra_69_pad_recursion_limit h0 (fun j hj => hsuc ⟨j, hj⟩)]
      have : Nonempty (Set.Iio i) := ⟨⟨0,
        lt_of_le_of_ne (bot_le : (0 : Ordinal.{u}) ≤ i) (Ne.symm h0)⟩⟩
      exact ciSup_le fun t => (ih t.1 t.2).trans
        (le_ciSup (f := fun t : Set.Iio i => infra69PadRecursion σ' b β₀ t.1)
          bddAbove_of_small t)

/-- Countable tower closing `{D.t, P.g}` and the profile recursion at every smaller length. -/
noncomputable def infra615Tower (P : SingleModelData K) (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => max κ (Order.succ (max (ls K) ℵ₀))
  | n + 1 =>
      let prev := infra615Tower P κ n
      Order.succ (max
        ((2 : Cardinal.{u}) ^ prev ⊔ closureBound P.D.t P.g prev)
        (infra69PadRecursion prev (max (ls K) ℵ₀) prev (Order.succ prev).ord))

theorem infra_615_tower_strictMono (P : SingleModelData K) (κ : Cardinal.{u}) :
    StrictMono (infra615Tower P κ) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hlt : infra615Tower P κ n <
      max ((2 : Cardinal.{u}) ^ infra615Tower P κ n ⊔
          closureBound P.D.t P.g (infra615Tower P κ n))
        (infra69PadRecursion (infra615Tower P κ n) (max (ls K) ℵ₀)
          (infra615Tower P κ n) (Order.succ (infra615Tower P κ n)).ord) :=
    (cantor _).trans_le (le_sup_left.trans (le_max_left _ _))
  exact hlt.trans (Order.lt_succ _)

theorem infra_615_tower_le_iSup (P : SingleModelData K) (κ : Cardinal.{u}) (n : ℕ) :
    infra615Tower P κ n ≤ ⨆ n, infra615Tower P κ n :=
  le_ciSup (f := infra615Tower P κ) bddAbove_of_small n

/-- Eligible levels at which every smaller infinite length is profile-recursion closed.
Approximation sequences for the exhaustion are taken at those lengths. -/
def infra615Closed (P : SingleModelData K) : Set Cardinal.{u} :=
  {μ | μ ∈ P.eligible ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → ∀ β₀, β₀ < μ →
    infra69PadRecursionClosed σ (max (ls K) ℵ₀) β₀ μ}

theorem infra_615_tail (P : SingleModelData K) :
    infra615Closed P ⊆ P.eligible ∧
      ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ infra615Closed P := by
  refine ⟨fun μ hμ => hμ.1, fun κ => ?_⟩
  let b : Cardinal.{u} := max (ls K) ℵ₀
  let t := P.D.t
  let g := P.g
  let tower := infra615Tower P κ
  let μ : Cardinal.{u} := ⨆ n, tower n
  have hμge : κ ≤ μ := le_trans (le_max_left _ _) (infra_615_tower_le_iSup P κ 0)
  have hinf : ℵ₀ ≤ μ :=
    le_trans (le_max_right (ls K) ℵ₀)
      (le_trans (le_of_lt (Order.lt_succ (max (ls K) ℵ₀)))
        (le_trans (le_max_right κ _) (infra_615_tower_le_iSup P κ 0)))
  have hSL : μ.IsStrongLimit := by
    refine ⟨(aleph0_pos.trans_le hinf).ne', fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hx
    exact (power_le_power_left two_ne_zero (le_of_lt hn)).trans_lt
      (((le_sup_left : (2 : Cardinal.{u}) ^ tower n ≤ _).trans (le_max_left _ _)).trans_lt
        ((Order.lt_succ _).trans_le (infra_615_tower_le_iSup P κ (n + 1))))
  have hcof : Ordinal.cof μ.ord = ℵ₀ := by
    rw [Ordinal.iSup_ord]
    exact cof_iSup_nat_of_strictMono (fun n => (tower n).ord)
      fun i j hij => ord_lt_ord.mpr (infra_615_tower_strictMono P κ hij)
  have hworking : IsWorkingLevel μ := ⟨hinf, hSL, hcof⟩
  have hclosedFun : IsClosurePoint {t, g} μ := by
    refine ⟨hworking, fun u hu => ⟨fun θ _ hθμ => ?_⟩⟩
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hθμ
    have hbound : t θ ⊔ g θ ≤ closureBound t g (tower n) := le_closureBound t g (le_of_lt hn)
    have hstep : closureBound t g (tower n) < tower (n + 1) :=
      ((le_sup_right : closureBound t g (tower n) ≤ _).trans (le_max_left _ _)).trans_lt
        (Order.lt_succ _)
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact (le_sup_left.trans hbound).trans_lt
        (hstep.trans_le (infra_615_tower_le_iSup P κ (n + 1)))
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      exact (le_sup_right.trans hbound).trans_lt
        (hstep.trans_le (infra_615_tower_le_iSup P κ (n + 1)))
  have hls : ls K < μ := by
    refine (Order.lt_succ (ls K)).trans_le ?_
    refine le_trans ?_ (infra_615_tower_le_iSup P κ 0)
    refine le_trans (Order.succ_le_succ (le_max_left (ls K) ℵ₀))
      (le_max_right κ _)
  have hrec : ∀ σ, ℵ₀ ≤ σ → σ < μ → ∀ β₀, β₀ < μ →
      infra69PadRecursionClosed σ b β₀ μ := by
    intro σ hσinf hσμ β₀ hβ
    obtain ⟨nσ, hnσ⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hσμ
    obtain ⟨nβ, hnβ⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hβ
    let N := max nσ nβ
    have hσN : σ ≤ tower N :=
      (le_of_lt hnσ).trans ((infra_615_tower_strictMono P κ).monotone (le_max_left nσ nβ))
    have hβN : β₀ ≤ tower N :=
      (le_of_lt hnβ).trans ((infra_615_tower_strictMono P κ).monotone (le_max_right nσ nβ))
    have hord : (Order.succ σ).ord ≤ (Order.succ (tower N)).ord :=
      ord_le_ord.mpr (Order.succ_le_succ hσN)
    have hle : infra69PadRecursion σ b β₀ (Order.succ σ).ord ≤
        infra69PadRecursion (tower N) b (tower N) (Order.succ (tower N)).ord := by
      refine le_trans (infra_615_pad_mono_arg hσN _) ?_
      refine le_trans (infra_69_pad_recursion_mono_start hβN _) ?_
      exact infra_69_pad_recursion_mono _ _ _ hord
    have hlt : infra69PadRecursion (tower N) b (tower N) (Order.succ (tower N)).ord <
        tower (N + 1) := by
      refine lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
    exact hle.trans_lt (hlt.trans_le (infra_615_tower_le_iSup P κ (N + 1)))
  exact ⟨μ, hμge, ⟨⟨hclosedFun, hls⟩, hrec⟩⟩

/-! ## The terminal strip -/

/-- `J` with a terminal strip of countably many copies of the level well-order. -/
abbrev FreshOrder (J : Type u) (μ : Cardinal.{u}) : Type u :=
  J ⊕ₗ (ℕ ×ₗ lvlOrder μ)

/-- The `n`-th fiber, sitting in the right summand. -/
def freshFiber {J : Type u} (μ : Cardinal.{u}) (n : ℕ) : Set (FreshOrder J μ) :=
  Set.range (fun a : lvlOrder μ => Sum.inrₗ (toLex (n, a)))

theorem freshFiber_subset_inr {J : Type u} (μ : Cardinal.{u}) (n : ℕ) :
    freshFiber (J := J) μ n ⊆ Set.range Sum.inr := by
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨toLex (n, a), rfl⟩

theorem freshFiber_card {J : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (n : ℕ) :
    #(freshFiber (J := J) μ n) = μ := by
  let f : lvlOrder μ → FreshOrder J μ := fun a => Sum.inrₗ (toLex (n, a))
  have hinj : Injective f := by
    intro a b h
    have h' : toLex (n, a) = toLex (n, b) := by
      simpa [f, Sum.inrₗ] using h
    have := congrArg ofLex h'
    simpa using (Prod.ext_iff.mp this).2
  have hrange : freshFiber (J := J) μ n = Set.range f := rfl
  rw [hrange, mk_range_eq f hinj, mk_lvlOrder hμ]

theorem freshFiber_disjoint {J : Type u} (μ : Cardinal.{u}) :
    Pairwise (Disjoint on freshFiber (J := J) μ) := by
  intro m n hmn
  change Disjoint (freshFiber μ m) (freshFiber μ n)
  rw [Set.disjoint_left]
  intro x hm hn
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  have hpt : toLex (m, a) = toLex (n, b) := by
    have h := ha.trans hb.symm
    simpa [Sum.inrₗ] using h
  exact hmn (congrArg Prod.fst (congrArg ofLex hpt))

theorem freshFiber_convex {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) (n : ℕ) :
    IsConvexRegion (freshFiber (J := J) μ n) := by
  intro x hx y hy z hxz hzy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rcases hz : ofLex z with j | p
  · exfalso
    rw [← toLex_ofLex z, hz] at hxz
    exact Sum.Lex.not_inr_le_inl hxz
  · have hz' : z = Sum.inrₗ p := by rw [← toLex_ofLex z, hz]
    subst hz'
    have hle1 : toLex (n, a) ≤ p := (Sum.Lex.inr_le_inr_iff).mp hxz
    have hle2 : p ≤ toLex (n, b) := (Sum.Lex.inr_le_inr_iff).mp hzy
    have hk1 := Prod.Lex.toLex_le_toLex.mp
      (show toLex (n, a) ≤ toLex (ofLex p) by simpa [toLex_ofLex] using hle1)
    have hk2 := Prod.Lex.toLex_le_toLex.mp
      (show toLex (ofLex p) ≤ toLex (n, b) by simpa [toLex_ofLex] using hle2)
    rcases hk1 with hlt | ⟨hk, _hac⟩
    · rcases hk2 with hlt' | ⟨hk', _⟩
      · exact (lt_asymm hlt hlt').elim
      · rw [← hk'] at hlt
        exact (lt_irrefl _ hlt).elim
    · have hfst : (ofLex p).1 = n := by simpa using hk.symm
      have heq : p = toLex (n, (ofLex p).2) := by
        rw [← toLex_ofLex p]
        exact congrArg toLex (Prod.ext hfst rfl)
      exact ⟨(ofLex p).2, congrArg Sum.inrₗ heq.symm⟩

theorem freshOrder_card {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    #(ℕ ×ₗ lvlOrder μ) = μ := by
  change #(ℕ × lvlOrder μ) = μ
  rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, mk_lvlOrder hμ]
  simp only [Cardinal.lift_id']
  exact mul_eq_right hμ hμ aleph0_ne_zero


/-! ## Realizing one bounded tuple in the next fiber -/

private theorem sigma_card_le_of_nat_embedding {α : Type u} {β : α → Type}
    {κ : Cardinal.{u}} (hα : #α ≤ κ) (hκ : ℵ₀ ≤ κ) (embed : ∀ a, β a ↪ ℕ) :
    #(Σ a, β a) ≤ κ := by
  let f : (Σ a, β a) → α × ℕ := fun x => (x.1, embed x.1 x.2)
  have h_injective : Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ equality
    have same_index : a = b := congrArg Prod.fst equality
    subst b
    exact congrArg (Sigma.mk a) ((embed a).injective (congrArg Prod.snd equality))
  have h_prod : #(α × ℕ) = #α * ℵ₀ := by
    rw [mk_prod, mk_nat, lift_aleph0, lift_id']
  exact (mk_le_of_injective h_injective).trans (by
    rw [h_prod]
    exact (mul_le_mul' hα le_rfl).trans_eq (Cardinal.mul_eq_left hκ hκ aleph0_ne_zero))

private theorem sameNaturalDiagram_of_moved_summand
    (P : SingleModelData K) {I : Type u} [LinearOrder I] [Nonempty I]
    {α β : Type u} {ρ : Cardinal.{u}} (hjoint : #(α ⊕ β) ≤ ρ)
    (fixed : α → SupportTerm P.E.lab P.E.arity I)
    (original : β → SupportTerm P.E.lab P.E.arity I)
    (positions : ∀ b, Fin (P.E.arity (original b).label) → I)
    (increasing : ∀ b, StrictMono (positions b))
    (fixed_lt : ∀ a b k l, (fixed a).pos k < (original b).pos l ↔
      (fixed a).pos k < positions b l)
    (lt_fixed : ∀ a b k l, (original b).pos l < (fixed a).pos k ↔
      positions b l < (fixed a).pos k)
    (moved_lt : ∀ b₁ b₂ k l, (original b₁).pos k < (original b₂).pos l ↔
      positions b₁ k < positions b₂ l) :
    SameNaturalDiagram K P.E P.D ρ hjoint (Sum.elim fixed original)
      (Sum.elim fixed (fun b => ⟨(original b).label, positions b, increasing b⟩)) := by
  refine sameNaturalDiagram_of_pattern _ _ (fun c => by cases c <;> rfl) ?_
  rintro (a | b) (a' | b') k l hk hl hk' hl'
  · rfl
  · exact fixed_lt a b' ⟨k, hk⟩ ⟨l, hl⟩
  · exact lt_fixed a' b ⟨l, hl⟩ ⟨k, hk⟩
  · exact moved_lt b b' ⟨k, hk⟩ ⟨l, hl⟩

private theorem same_reindex_below_closed_level
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (closed : ClosedLevel K P.E P.D P.g μ)
    {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N)
    (hMμ : μ ≤ M.card) (hNμ : μ ≤ N.card)
    {α β : Type u} {σ ρ : Cardinal.{u}}
    (hσ : ℵ₀ ≤ σ) (hρ : ℵ₀ ≤ ρ) (hσμ : σ < μ) (hρμ : ρ < μ)
    {hα : #α ≤ σ} {hβ : #β ≤ ρ}
    {hMσ : P.D.t σ ≤ M.card} {hNσ : P.D.t σ ≤ N.card}
    {hMρ : P.D.t ρ ≤ M.card} {hNρ : P.D.t ρ ≤ N.card}
    {xs : α → M.carrier} {ys : α → N.carrier}
    (same : P.D.same hα hM hN hMσ hNσ xs ys) (f : β → α) :
    P.D.same hβ hM hN hMρ hNρ (xs ∘ f) (ys ∘ f) := by
  let bound := max (max σ ρ) (ls K)
  have hσbound : σ ≤ bound := (le_max_left σ ρ).trans (le_max_left _ _)
  have hρbound : ρ ≤ bound := (le_max_right σ ρ).trans (le_max_left _ _)
  have ht : P.D.t bound ≤ μ :=
    (closed.t_lt (hσ.trans hσbound) (max_lt (max_lt hσμ hρμ) (P.ls_lt hμ))).le
  exact P.D.same_relevel hα hσ hρ hσbound hρbound (le_max_right _ _) hM hN
    hMσ hNσ (ht.trans hMμ) (ht.trans hNμ) hMρ hNρ xs ys same hβ f

private theorem same_saturated_joint_in_strip
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμel : μ ∈ P.eligible)
    (hL : ClosedLevel K P.E P.D P.g μ)
    {S I U J : Type u} [LinearOrder S] [Nonempty S] [LinearOrder I] [Nonempty I]
    [LinearOrder U] [Nonempty U] [LinearOrder J] [Nonempty J]
    (eS : S ↪o I) (sU : S ↪o U) (uIncl : U ↪o J)
    {B : Model K.τ} (hB : K.Mem B)
    (incl : (P.E.obj I).carrier ↪[K.τ] B.carrier) (hcard : B.card = μ)
    (hUE : (P.E.obj U).card = μ) (hstripCard : (P.E.obj J).card = μ)
    {α : Type u} (d : α → B.carrier) (Z : SMObject K μ)
    (zs : (P.E.obj S).carrier ⊕ α → Z.model.carrier)
    (hDZ : SingleModelData.DiagramEq hμel hμel Z (SMObject.ofModel B hB hcard) zs
      (fun t => SMObject.ofModelEquiv B hB hcard (Sum.elim (fun x => incl (P.E.map eS x)) d t)))
    (eZU : Z.model.carrier ≃[K.τ] (P.E.obj U).carrier)
    (e1 : (P.E.obj U).carrier ≃[K.τ] (P.E.obj U).carrier)
    (w0 : α → (P.E.obj U).carrier)
    (hjointU : Sum.elim (fun x => P.E.map sU x) w0 = fun t => e1.symm (eZU (zs t)))
    {ρJ : Cardinal.{u}} (hρJinf : ℵ₀ ≤ ρJ) (hρJμ : ρJ < μ)
    (hsumle : #((P.E.obj S).carrier ⊕ α) ≤ ρJ) :
    P.D.same hsumle hB (P.hE J) ((hL.t_lt hρJinf hρJμ).le.trans hcard.ge)
      ((hL.t_lt hρJinf hρJμ).le.trans hstripCard.ge)
      (Sum.elim (fun x => incl (P.E.map eS x)) d)
      (Sum.elim (fun x => P.E.map uIncl (P.E.map sU x)) (fun i => P.E.map uIncl (w0 i))) := by
  let Bobj := SMObject.ofModel B hB hcard
  let eB := SMObject.ofModelEquiv B hB hcard
  let z := fun i => P.E.map uIncl (w0 i)
  have hsz : #((P.E.obj S).carrier ⊕ α) < μ := hsumle.trans_lt hρJμ
  let σ0 : Cardinal.{u} := max #((P.E.obj S).carrier ⊕ α) ℵ₀
  have hσ0 : ℵ₀ ≤ σ0 := le_max_right _ _
  have hσ0μ : σ0 < μ := max_lt hsz (P.aleph0_lt hμel)
  have ht0 : P.D.t σ0 ≤ μ := (hL.t_lt hσ0 hσ0μ).le
  have hSD :=
    (SingleModelData.diagramEq_iff_sameD hμel hμel Z Bobj zs
      (fun t => eB (Sum.elim (fun x => incl (P.E.map eS x)) d t)) hsz hsz).1 hDZ
  obtain ⟨_, _, _, _, hsameZ⟩ := hSD
  have hleft : P.D.same (le_max_left _ _) hB Bobj.mem
      (ht0.trans hcard.ge) (ht0.trans Bobj.card.ge)
      (Sum.elim (fun x => incl (P.E.map eS x)) d)
      (fun t => eB (Sum.elim (fun x => incl (P.E.map eS x)) d t)) :=
    P.D.of_strong (le_max_left _ _) hB Bobj.mem (ht0.trans hcard.ge) (ht0.trans Bobj.card.ge)
      _ _ eB.toEmbedding hσ0 (strong_of_equiv K eB hB) fun _ => rfl
  have hBZ : P.D.same (le_max_left _ _) hB Z.mem
      (ht0.trans hcard.ge)
      (ht0.trans Z.card.ge)
      (Sum.elim (fun x => incl (P.E.map eS x)) d) zs :=
    P.D.trans (le_max_left _ _) hB Bobj.mem Z.mem
      (ht0.trans hcard.ge)
      (ht0.trans Bobj.card.ge)
      (ht0.trans Z.card.ge)
      _ _ _ hleft (P.D.symm (le_max_left _ _) Z.mem Bobj.mem _ _ _ _ hsameZ)
  have hZU' : P.D.same (le_max_left _ _) Z.mem (P.hE U)
      (ht0.trans Z.card.ge) (ht0.trans hUE.ge)
      zs (fun t => eZU (zs t)) :=
    P.D.of_strong (le_max_left _ _) Z.mem (P.hE U)
      (ht0.trans Z.card.ge) (ht0.trans hUE.ge)
      zs (fun t => eZU (zs t)) eZU.toEmbedding hσ0
      (strong_of_equiv K eZU Z.mem) fun _ => rfl
  have hU' : P.D.same (le_max_left _ _) (P.hE U) (P.hE U)
      (ht0.trans hUE.ge) (ht0.trans hUE.ge)
      (fun t => eZU (zs t)) (fun t => e1.symm (eZU (zs t))) :=
    P.D.of_strong (le_max_left _ _) (P.hE U) (P.hE U)
      (ht0.trans hUE.ge) (ht0.trans hUE.ge)
      (fun t => eZU (zs t)) (fun t => e1.symm (eZU (zs t)))
      e1.symm.toEmbedding hσ0 (strong_of_equiv K e1.symm (P.hE U)) fun _ => rfl
  have hEqU : (fun t => e1.symm (eZU (zs t))) =
      Sum.elim (fun x => P.E.map sU x) w0 := hjointU.symm
  have hIncl : P.D.same (le_max_left _ _) (P.hE U) (P.hE _)
      (ht0.trans hUE.ge) (ht0.trans hstripCard.ge)
      (Sum.elim (fun x => P.E.map sU x) w0)
      (fun t => P.E.map uIncl ((Sum.elim (fun x => P.E.map sU x) w0) t)) :=
    P.D.of_strong (le_max_left _ _) (P.hE U) (P.hE _)
      (ht0.trans hUE.ge) (ht0.trans hstripCard.ge)
      (Sum.elim (fun x => P.E.map sU x) w0)
      (fun t => P.E.map uIncl ((Sum.elim (fun x => P.E.map sU x) w0) t))
      (P.E.map uIncl) hσ0 (P.E.map_strong uIncl) fun _ => rfl
  have hstripEq : (fun t => P.E.map uIncl ((Sum.elim (fun x => P.E.map sU x) w0) t)) =
      Sum.elim (fun x => P.E.map uIncl (P.E.map sU x)) z := by
    funext t
    cases t <;> rfl
  have hchain : P.D.same (le_max_left _ _) hB (P.hE _)
      (ht0.trans hcard.ge) (ht0.trans hstripCard.ge)
      (Sum.elim (fun x => incl (P.E.map eS x)) d)
      (Sum.elim (fun x => P.E.map uIncl (P.E.map sU x)) z) := by
    have h1 := P.D.trans (le_max_left _ _) hB Z.mem (P.hE U)
      (ht0.trans hcard.ge) (ht0.trans Z.card.ge) (ht0.trans hUE.ge) _ _ _ hBZ hZU'
    have h2 := P.D.trans (le_max_left _ _) hB (P.hE U) (P.hE U)
      (ht0.trans hcard.ge) (ht0.trans hUE.ge) (ht0.trans hUE.ge) _ _ _ h1 hU'
    rw [hEqU] at h2
    have h3 := P.D.trans (le_max_left _ _) hB (P.hE U) (P.hE _)
      (ht0.trans hcard.ge) (ht0.trans hUE.ge) (ht0.trans hstripCard.ge) _ _ _ h2 hIncl
    rw [hstripEq] at h3
    exact h3
  exact same_reindex_below_closed_level P hμel hL hB (P.hE _)
    hcard.ge hstripCard.ge hσ0 hρJinf hσ0μ hρJμ hchain id

private noncomputable def stripTuple (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμel : μ ∈ P.eligible)
    {I : Type u} [LinearOrder I] [Nonempty I] (hIA : (P.E.obj I).card = μ)
    {B : Model K.τ} (hB : K.Mem B) (hcard : B.card = μ)
    (incl : (P.E.obj I).carrier ↪[K.τ] B.carrier) (hstrong : K.Strong incl)
    {α : Type u} (d : α → B.carrier) :
    TupleOver K oneVertexShape P.scheme hμel (SMObject.ofModel (P.E.obj I) (P.hE I) hIA) := by
  let A := SMObject.ofModel (P.E.obj I) (P.hE I) hIA
  let Bobj := SMObject.ofModel B hB hcard
  let eA := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA
  let eB := SMObject.ofModelEquiv B hB hcard
  let toB : Language.Embedding K.τ A.model.carrier B.carrier :=
    incl.comp eA.symm.toEmbedding
  have htoB : K.Strong toB :=
    K.strong_trans _ _ (strong_of_equiv K eA.symm A.mem) hstrong
  let toBobj := eB.toEmbedding.comp toB
  have htoBobj : K.Strong toBobj :=
    K.strong_trans _ _ htoB (strong_of_equiv K eB hB)
  exact
    { ν := μ
      hν := hμel
      host := Bobj
      incl := oneVertexArrow toBobj htoBobj
      incl_arrow := trivial
      idx := α
      val := fun i => Bobj.occ (eB (d i)) }

private theorem same_query_of_approximation
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμel : μ ∈ P.eligible)
    (hL : ClosedLevel K P.E P.D P.g μ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hIA : (P.E.obj I).card = μ)
    {B : Model K.τ} (hB : K.Mem B) (hcard : B.card = μ)
    (incl : (P.E.obj I).carrier ↪[K.τ] B.carrier) (hstrong : K.Strong incl)
    {α β : Type u} (d : α → B.carrier) (q q' : β → (P.E.obj I).carrier)
    (seq : ApproximationSequence (stripTuple P hμel hIA hB hcard incl hstrong d))
    {ρ : Cardinal.{u}} (hjoint : #(α ⊕ β) ≤ ρ) (_hρinf : ℵ₀ ≤ ρ) (_hρμ : ρ < μ)
    (h₀ : P.D.t ρ ≤ B.card) (htI : P.D.t ρ ≤ (P.E.obj I).card)
    (hβτ : #β ≤ seq.τ) (hκbound : #β + ℵ₀ < #seq.κIndex)
    (hcopy :
      let A := SMObject.ofModel (P.E.obj I) (P.hE I) hIA
      let eA := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA
      ∀ i : seq.κIndex, P.D.same hjoint (P.hE I) (P.hE I) htI htI
        (Sum.elim (fun a => eA.symm (A.val (seq.family i a))) q)
        (Sum.elim (fun a => eA.symm (A.val (seq.family i a))) q')) :
    P.D.same hjoint hB hB h₀ h₀ (Sum.elim d (fun b => incl (q b)))
      (Sum.elim d (fun b => incl (q' b))) := by
  let A := SMObject.ofModel (P.E.obj I) (P.hE I) hIA
  let Bobj := SMObject.ofModel B hB hcard
  let eA := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA
  let eB := SMObject.ofModelEquiv B hB hcard
  let toB := incl.comp eA.symm.toEmbedding
  let toBobj := eB.toEmbedding.comp toB
  let p := stripTuple P hμel hIA hB hcard incl hstrong d
  let seqElt : seq.κIndex × α → (P.E.obj I).carrier :=
    fun ij => eA.symm (A.val (seq.family ij.1 ij.2))
  let Zq : β → Occurrence K oneVertexShape A.system := fun b => A.occ (eA (q b))
  let Zq' : β → Occurrence K oneVertexShape A.system := fun b => A.occ (eA (q' b))
  have hαμ : #(α ⊕ β) < μ := hjoint.trans_lt _hρμ
  have htA : P.D.t ρ ≤ Model.card A.model :=
    (h₀.trans (le_of_eq hcard)).trans A.card.ge
  have hAgree : ∀ i, P.scheme.DiagramEq (X := A) (Y := A)
      (seqJoint (seq.family i) Zq) (seqJoint (seq.family i) Zq') := by
    intro i
    let left := Sum.elim (fun a => seqElt (i, a)) q
    let right := Sum.elim (fun a => seqElt (i, a)) q'
    have hEA := P.D.of_strong hjoint (P.hE I) A.mem htI htA left
      (fun t => eA (left t)) eA.toEmbedding _hρinf
      (strong_of_equiv K eA (P.hE I)) fun _ => rfl
    have hEA' := P.D.of_strong hjoint (P.hE I) A.mem htI htA right
      (fun t => eA (right t)) eA.toEmbedding _hρinf
      (strong_of_equiv K eA (P.hE I)) fun _ => rfl
    have hAA := P.D.trans hjoint A.mem (P.hE I) A.mem htA htI htA _ _ _
      (P.D.symm hjoint (P.hE I) A.mem htI htA _ _ hEA)
      (P.D.trans hjoint (P.hE I) (P.hE I) A.mem htI htI htA _ _ _ (hcopy i) hEA')
    let σ0 : Cardinal.{u} := max #(α ⊕ β) ℵ₀
    have hσ0 : ℵ₀ ≤ σ0 := le_max_right _ _
    have hσ0ρ : σ0 ≤ ρ := max_le hjoint _hρinf
    have ht0 : P.D.t σ0 ≤ Model.card A.model := (P.D.mono _ _ hσ0ρ).trans htA
    let σ' : Cardinal.{u} := max (max ρ σ0) (ls K)
    have hσ' : ℵ₀ ≤ σ' := _hρinf.trans ((le_max_left ρ σ0).trans (le_max_left _ _))
    have hσ'μ : σ' < μ := max_lt (max_lt _hρμ (hσ0ρ.trans_lt _hρμ)) (P.ls_lt hμel)
    have ht' : P.D.t σ' ≤ Model.card A.model := (hL.t_lt hσ' hσ'μ).le.trans A.card.ge
    have hAA0 := P.D.same_relevel hjoint _hρinf hσ0
      ((le_max_left ρ σ0).trans (le_max_left _ (ls K)))
      ((le_max_right ρ σ0).trans (le_max_left _ (ls K)))
      (le_max_right _ (ls K)) A.mem A.mem htA htA ht' ht' ht0 ht0 _ _ hAA (le_max_left _ _) id
    have hEq := (SingleModelData.diagramEq_iff_sameD hμel hμel A A
      (fun t => eA (left t)) (fun t => eA (right t)) hαμ hαμ).mpr
      ⟨A.mem, A.mem, ht0, ht0, hAA0⟩
    have hvalL : (fun t => A.val (seqJoint (seq.family i) Zq t)) =
        fun t => eA (left t) := by
      funext t
      cases t with
      | inl a => exact (eA.apply_symm_apply (A.val (seq.family i a))).symm
      | inr b => rfl
    have hvalR : (fun t => A.val (seqJoint (seq.family i) Zq' t)) =
        fun t => eA (right t) := by
      funext t
      cases t with
      | inl a => exact (eA.apply_symm_apply (A.val (seq.family i a))).symm
      | inr b => rfl
    change SingleModelData.DiagramEq hμel hμel A A
      (fun t => A.val (seqJoint (seq.family i) Zq t))
      (fun t => A.val (seqJoint (seq.family i) Zq' t))
    rw [hvalL, hvalR]
    exact hEq
  have hMajTrans : IsMajorityValue seq Zq hμel Bobj (typeJoint (p := p) Zq') := by
    have hsub : ∀ i, ¬ P.scheme.DiagramEq (X := A) (Y := Bobj)
        (seqJoint (seq.family i) Zq) (typeJoint (p := p) Zq') →
        ¬ P.scheme.DiagramEq (X := A) (Y := Bobj)
        (seqJoint (seq.family i) Zq') (typeJoint (p := p) Zq') := by
      intro i hbad hgood
      exact hbad (P.scheme.diagram_trans A A Bobj (seqJoint (seq.family i) Zq)
        (seqJoint (seq.family i) Zq') (typeJoint (p := p) Zq') (hAgree i) hgood)
    exact (mk_subtype_mono hsub).trans (infra_610_majority_eq_type seq Zq' hβτ)
  have hJoints := infra_610_majority_unique seq Zq
    (xs := typeJoint (p := p) Zq) (ys := typeJoint (p := p) Zq')
    (infra_610_majority_eq_type seq Zq hβτ) hMajTrans hκbound
  have hcarrier : (fun t => Bobj.val (typeJoint (p := p) Zq t)) =
      fun t => eB ((Sum.elim d (fun b => incl (q b))) t) := by
    funext t
    cases t with
    | inl a => rfl
    | inr b =>
      rw [show Bobj.val (typeJoint (p := p) Zq (Sum.inr b)) = toBobj (eA (q b)) from rfl]
      simp [toBobj, toB, eA.symm_apply_apply, Sum.elim]
  have hcarrier' : (fun t => Bobj.val (typeJoint (p := p) Zq' t)) =
      fun t => eB ((Sum.elim d (fun b => incl (q' b))) t) := by
    funext t
    cases t with
    | inl a => rfl
    | inr b =>
      rw [show Bobj.val (typeJoint (p := p) Zq' (Sum.inr b)) = toBobj (eA (q' b)) from rfl]
      simp [toBobj, toB, eA.symm_apply_apply, Sum.elim]
  have hSame := (SingleModelData.diagramEq_iff_sameD hμel hμel Bobj Bobj
    (fun t => Bobj.val (typeJoint (p := p) Zq t))
    (fun t => Bobj.val (typeJoint (p := p) Zq' t)) hαμ hαμ).mp hJoints
  rw [hcarrier, hcarrier'] at hSame
  obtain ⟨_, _, hBc, _, hBB⟩ := hSame
  have hσB : ℵ₀ ≤ max #(α ⊕ β) ℵ₀ := le_max_right _ _
  have hσBρ : max #(α ⊕ β) ℵ₀ ≤ ρ := max_le hjoint _hρinf
  have htB : P.D.t (max #(α ⊕ β) ℵ₀) ≤ Model.card B := (P.D.mono _ _ hσBρ).trans h₀
  let leftB := Sum.elim d (fun b => incl (q b))
  let rightB := Sum.elim d (fun b => incl (q' b))
  have hBackL := P.D.of_strong (le_max_left _ _) Bobj.mem hB hBc htB
    (fun t => eB (leftB t)) leftB eB.symm.toEmbedding hσB
    (strong_of_equiv K eB.symm Bobj.mem) fun _ => eB.symm_apply_apply _
  have hBackR := P.D.of_strong (le_max_left _ _) Bobj.mem hB hBc htB
    (fun t => eB (rightB t)) rightB eB.symm.toEmbedding hσB
    (strong_of_equiv K eB.symm Bobj.mem) fun _ => eB.symm_apply_apply _
  have hBB' := P.D.trans (le_max_left _ _) hB Bobj.mem hB htB hBc htB _ _ _
    (P.D.symm (le_max_left _ _) Bobj.mem hB hBc htB _ _ hBackL)
    (P.D.trans (le_max_left _ _) Bobj.mem Bobj.mem hB hBc hBc htB _ _ _ hBB hBackR)
  exact
    same_reindex_below_closed_level P hμel hL hB hB
      hcard.ge hcard.ge hσB _hρinf (hσBρ.trans_lt _hρμ) _hρμ hBB' id

private theorem same_reindexed_strip_joint
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμel : μ ∈ P.eligible)
    (hL : ClosedLevel K P.E P.D P.g μ)
    {S I U J : Type u} [LinearOrder S] [Nonempty S] [LinearOrder I] [Nonempty I]
    [LinearOrder U] [Nonempty U] [LinearOrder J] [Nonempty J]
    (eS : S ↪o I) (sU : S ↪o U) (uIncl : U ↪o J) (slotEmb : I ↪o J)
    (hembed : ∀ i, uIncl (sU i) = slotEmb (eS i))
    {B : Model K.τ} (hB : K.Mem B)
    (incl : (P.E.obj I).carrier ↪[K.τ] B.carrier) (hcard : B.card = μ)
    (hUE : (P.E.obj U).card = μ) (hstripCard : (P.E.obj J).card = μ)
    {α β : Type u} (d : α → B.carrier) (Z : SMObject K μ)
    (zs : (P.E.obj S).carrier ⊕ α → Z.model.carrier)
    (hDZ : SingleModelData.DiagramEq hμel hμel Z (SMObject.ofModel B hB hcard) zs
      (fun t => SMObject.ofModelEquiv B hB hcard (Sum.elim (fun x => incl (P.E.map eS x)) d t)))
    (eZU : Z.model.carrier ≃[K.τ] (P.E.obj U).carrier)
    (e1 : (P.E.obj U).carrier ≃[K.τ] (P.E.obj U).carrier)
    (w0 : α → (P.E.obj U).carrier)
    (hjointU : Sum.elim (fun x => P.E.map sU x) w0 = fun t => e1.symm (eZU (zs t)))
    {σ ρ : Cardinal.{u}} (hασ : #α ≤ σ) (hσμ : σ < μ)
    (hES : (P.E.obj S).card < μ) (_hρinf : ℵ₀ ≤ ρ) (_hρμ : ρ < μ)
    (hjoint : #(α ⊕ β) ≤ ρ) (h₀ : P.D.t ρ ≤ B.card) (h₁ : P.D.t ρ ≤ (P.E.obj J).card)
    (xS : β → (P.E.obj S).carrier) (q' : β → (P.E.obj I).carrier)
    (hq'eq : q' = fun b => P.E.map eS (xS b)) :
    P.D.same hjoint hB (P.hE J) h₀ h₁ (Sum.elim d (fun b => incl (q' b)))
      (Sum.elim (fun a => P.E.map uIncl (w0 a)) (fun b => P.E.map slotEmb (q' b))) := by
  let z : α → (P.E.obj J).carrier := fun a => P.E.map uIncl (w0 a)
  let ρS : Cardinal.{u} := max (P.E.obj S).card ℵ₀
  have hρSinf : ℵ₀ ≤ ρS := le_max_right _ _
  have hρSμ : ρS < μ := max_lt hES (P.aleph0_lt hμel)
  -- Reindex the saturated joint. The index map sends the tuple coordinates to the
  -- `d`/`w0` summand and the query coordinates to the chosen elements of `E(S)`.
  let ιr : α ⊕ β → (P.E.obj S).carrier ⊕ α
    | .inl a => .inr a
    | .inr b => .inl (xS b)
  let ρJ : Cardinal.{u} := max ρS σ
  have hρJinf : ℵ₀ ≤ ρJ := hρSinf.trans (le_max_left _ _)
  have hρJμ : ρJ < μ := max_lt hρSμ hσμ
  have htJ : P.D.t ρJ ≤ μ := (hL.t_lt hρJinf hρJμ).le
  have hsumle : #((P.E.obj S).carrier ⊕ α) ≤ ρJ := by
    have h1 : #(P.E.obj S).carrier ≤ ρJ :=
      (le_max_left (Model.card (P.E.obj S)) ℵ₀).trans (le_max_left ρS σ)
    have h2 : #α ≤ ρJ := hασ.trans (le_max_right ρS σ)
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add h1 h2).trans (le_of_eq (add_eq_self hρJinf))
  have hfull :
      P.D.same hsumle hB (P.hE _)
        (htJ.trans hcard.ge) (htJ.trans hstripCard.ge)
        (Sum.elim (fun x => incl (P.E.map eS x)) d)
        (Sum.elim (fun x => P.E.map uIncl (P.E.map sU x)) z) := by
    exact same_saturated_joint_in_strip P hμel hL eS sU uIncl hB incl hcard hUE hstripCard
      d Z zs hDZ eZU e1 w0 hjointU hρJinf hρJμ hsumle
  have hre : P.D.same hjoint hB (P.hE _) h₀ h₁
      (fun t => (Sum.elim (fun x => incl (P.E.map eS x)) d) (ιr t))
      (fun t => (Sum.elim (fun x => P.E.map uIncl (P.E.map sU x)) z) (ιr t)) := by
    exact same_reindex_below_closed_level P hμel hL hB (P.hE _)
      hcard.ge hstripCard.ge hρJinf _hρinf hρJμ _hρμ hfull ιr
  have hLft : (fun t => (Sum.elim (fun x => incl (P.E.map eS x)) d) (ιr t)) =
      Sum.elim d (fun b => incl (q' b)) := by
    funext t
    cases t with
    | inl a => rfl
    | inr b =>
        rw [hq'eq]
        rfl
  have hRgt : (fun t => (Sum.elim (fun x => P.E.map uIncl (P.E.map sU x)) z) (ιr t)) =
      Sum.elim z (fun b => P.E.map (slotEmb) (q' b)) := by
    funext t
    cases t with
    | inl a => rfl
    | inr b =>
        dsimp [ιr, Sum.elim]
        have hcomp : P.E.map (sU.trans uIncl) (xS b) =
            P.E.map uIncl (P.E.map sU (xS b)) := by
          rw [P.E.map_comp]
          rfl
        have htrans : sU.trans uIncl =
            eS.trans (slotEmb) := by
          ext i
          exact hembed i
        rw [← hcomp, htrans, P.E.map_comp, hq'eq]
        rfl
  simpa [hLft, hRgt] using hre

private theorem same_small_strip_test
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμel : μ ∈ P.eligible)
    (hL : ClosedLevel K P.E P.D P.g μ)
    {I Jt U : Type u} [LinearOrder I] [Nonempty I] [LinearOrder Jt] [Nonempty Jt]
    [LinearOrder U] [Nonempty U]
    (hIA : (P.E.obj I).card = μ) (hUE : (P.E.obj U).card = μ)
    (hstripCard : (P.E.obj Jt).card = μ)
    (slotEmb : I ↪o Jt) (Vs : Set Jt) (color : I → ℕ)
    (hltF : ∀ i, ∀ a ∈ Vs, slotEmb i < a ↔ color i = 0)
    (hFlt : ∀ i, ∀ a ∈ Vs, a < slotEmb i ↔ color i = 1)
    (S Tset : Set I) [Nonempty ↥S] (sU : ↥S ↪o U) (uIncl : U ↪o Jt)
    (hembed : ∀ i : ↥S, uIncl (sU i) = slotEmb i.1)
    (separates : ∀ x : U, (∃ s : ↥S, x = sU s) ∨ uIncl x ∈ Vs)
    (hES : (P.E.obj ↥S).card < μ)
    {B : Model K.τ} (hB : K.Mem B) (hcard : B.card = μ)
    (incl : (P.E.obj I).carrier ↪[K.τ] B.carrier) (hstrong : K.Strong incl)
    {α β : Type u} (d : α → B.carrier) (q : β → (P.E.obj I).carrier)
    (seq : ApproximationSequence (stripTuple P hμel hIA hB hcard incl hstrong d))
    (coversSequence : ∀ i a k,
      (supportTermOf P.E ((SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA).symm
        ((SMObject.ofModel (P.E.obj I) (P.hE I) hIA).val (seq.family i a)))).pos k ∈ Tset)
    {σ τ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (hασ : #α ≤ σ)
    (hgle : P.g σ + ls K ≤ τ) (hτinf : ℵ₀ ≤ τ)
    (hseqτ : seq.τ = τ) (hseqκ : #seq.κIndex = (2 : Cardinal.{u}) ^ max σ τ)
    (hclose : ∀ {ι : Type u}, #ι ≤ max σ τ → ∀ p : ι → I, (∀ i, p i ∈ S) →
      ∀ {η : Type u}, #η ≤ max σ τ → ∀ q : η → I,
        ∃ q' : η → I, (∀ i, q' i ∈ S) ∧
          SameOrderDiagram (Sum.elim (Sum.elim p (Subtype.val : ↥Tset → I)) q)
            (Sum.elim (Sum.elim p (Subtype.val : ↥Tset → I)) q') ∧
          ∀ i, color (q i) = color (q' i))
    (Z : SMObject K μ) (zs : (P.E.obj ↥S).carrier ⊕ α → Z.model.carrier)
    (hDZ : SingleModelData.DiagramEq hμel hμel Z (SMObject.ofModel B hB hcard) zs
      (fun t => SMObject.ofModelEquiv B hB hcard
        (Sum.elim (fun x => incl (P.E.map (OrderEmbedding.subtype (· ∈ S)) x)) d t)))
    (eZU : Z.model.carrier ≃[K.τ] (P.E.obj U).carrier)
    (e1 : (P.E.obj U).carrier ≃[K.τ] (P.E.obj U).carrier)
    (w0 : α → (P.E.obj U).carrier)
    (hjointU : Sum.elim (fun x => P.E.map sU x) w0 = fun t => e1.symm (eZU (zs t)))
    (_hβ : #β ≤ P.g σ + ls K) {ρ : Cardinal.{u}} (_hρinf : ℵ₀ ≤ ρ) (_hρμ : ρ < μ)
    (hjoint : #(α ⊕ β) ≤ ρ) (h₀ : P.D.t ρ ≤ B.card) (h₁ : P.D.t ρ ≤ (P.E.obj Jt).card) :
    P.D.same hjoint hB (P.hE Jt) h₀ h₁
      (Sum.elim d (fun b => incl (q b)))
      (Sum.elim (fun a => P.E.map uIncl (w0 a)) (fun b => P.E.map slotEmb (q b))) := by
  classical
  let eS : ↥S ↪o I := OrderEmbedding.subtype (· ∈ S)
  let z : α → (P.E.obj Jt).carrier := fun a => P.E.map uIncl (w0 a)
  let χC : Cardinal.{u} := max σ τ
  have hχC : ℵ₀ ≤ χC := hσ.trans (le_max_left _ _)
  let A := SMObject.ofModel (P.E.obj I) (P.hE I) hIA
  let eA := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA
  let seqElt : seq.κIndex × α → (P.E.obj I).carrier :=
    fun ij => eA.symm (A.val (seq.family ij.1 ij.2))
  -- `q` is a testing query. Its positions move into `S` by the widened closure,
  -- and the saturated joint over `E(S)` matches `d` with `z` on that move.
  -- The approximation sequence is the majority witness that the move does not
  -- change the diagram of `d`; naturality of terms does the same for `z`.
  let tq : β → SupportTerm P.E.lab P.E.arity I := fun b => supportTermOf P.E (q b)
  let qIdx := Σ b : β, Fin (P.E.arity (tq b).label)
  let qPos : qIdx → I := fun s => (tq s.1).pos s.2
  have hqIdx : #qIdx ≤ χC := sigma_card_le_of_nat_embedding
    (_hβ.trans (hgle.trans (le_max_right σ τ))) hχC fun _ => Fin.valEmbedding
  -- Old supports of `w0`: the χ-parameter of the closure. The fixed `T★` already
  -- holds the approximation supports, so every move fixes both.
  let w0Term : α → SupportTerm P.E.lab P.E.arity U := fun i => supportTermOf P.E (w0 i)
  let rIdx := Σ i : α,
    {k : Fin (P.E.arity (w0Term i).label) // ∃ j : ↥S, (w0Term i).pos k = sU j}
  let rPos : rIdx → ↥S := fun s => Classical.choose s.2.2
  have hrchoose : ∀ s : rIdx, (w0Term s.1).pos s.2.1 = sU (rPos s) :=
    fun s => Classical.choose_spec s.2.2
  have hrIdx : #rIdx ≤ χC := sigma_card_le_of_nat_embedding
    (hασ.trans (le_max_left σ τ)) hχC
    fun i => (Function.Embedding.subtype _).trans Fin.valEmbedding
  obtain ⟨qPos', hqS, hpat, hcol⟩ := hclose (ι := rIdx) hrIdx
    (fun s => eS (rPos s)) (fun s => (rPos s).2) hqIdx qPos
  -- The moved positions still carry the query terms, now inside `S`.
  have hqlt : ∀ b, StrictMono fun k : Fin (P.E.arity (tq b).label) =>
      qPos' ⟨b, k⟩ := by
    intro b i j hij
    have hlt := (hpat.2 (Sum.inr ⟨b, i⟩) (Sum.inr ⟨b, j⟩)).1
      ((tq b).increasing hij)
    simpa [qPos] using hlt
  let tq' : β → SupportTerm P.E.lab P.E.arity I := fun b =>
    ⟨(tq b).label, fun k => qPos' ⟨b, k⟩, hqlt b⟩
  let q' : β → (P.E.obj I).carrier := fun b => P.E.realize (tq' b)
  let tS : β → SupportTerm P.E.lab P.E.arity ↥S := fun b =>
    ⟨(tq b).label, fun k => ⟨qPos' ⟨b, k⟩, hqS ⟨b, k⟩⟩, hqlt b⟩
  let xS : β → (P.E.obj ↥S).carrier := fun b => P.E.realize (tS b)
  have hq'eq : q' = fun b => P.E.map eS (xS b) := by
    funext b
    have halong : tq' b = SupportTerm.along eS (tS b) := by
      apply SupportTerm.ext_of_label_eq rfl
      intro k
      simp [tq']
    change P.E.realize (tq' b) = P.E.map eS (P.E.realize (tS b))
    rw [halong, ← P.E.realize_along]
  -- On the moved query, both sides are reindexings of the saturated joint.
  have hmoved := same_reindexed_strip_joint P hμel hL eS sU uIncl slotEmb hembed
    hB incl hcard hUE hstripCard d Z zs hDZ eZU e1 w0 hjointU hασ hσμ hES _hρinf _hρμ
    hjoint h₀ h₁ xS q' hq'eq
  -- Moving the query does not change the diagram of `z`. Supports that land in
  -- `S` are χ-parameters of the closure, so the move fixes them. A support in the
  -- fresh fiber lies entirely on one side of a query position, and that side is the
  -- color Lemma 6.14 preserves.
  have hzMove : P.D.same hjoint (P.hE _) (P.hE _) h₁ h₁
      (Sum.elim z (fun b => P.E.map (slotEmb) (q b)))
      (Sum.elim z (fun b => P.E.map (slotEmb) (q' b))) := by
    let emb := slotEmb
    let tL : α → SupportTerm P.E.lab P.E.arity (Jt) :=
      fun i => SupportTerm.along uIncl (w0Term i)
    let tR : β → SupportTerm P.E.lab P.E.arity (Jt) :=
      fun b => SupportTerm.along emb (tq b)
    let tR' : β → SupportTerm P.E.lab P.E.arity (Jt) :=
      fun b => SupportTerm.along emb (tq' b)
    let tA : α ⊕ β → SupportTerm P.E.lab P.E.arity (Jt) := Sum.elim tL tR
    let tA' : α ⊕ β → SupportTerm P.E.lab P.E.arity (Jt) := Sum.elim tL tR'
    have hzl : ∀ (i : α) (b : β) (k : Fin (P.E.arity (w0Term i).label))
        (l : Fin (P.E.arity (tq b).label)),
        uIncl ((w0Term i).pos k) < emb ((tq b).pos l) ↔
          uIncl ((w0Term i).pos k) < emb ((tq' b).pos l) := by
      intro i b k l
      let x := (w0Term i).pos k
      rcases separates x with ⟨s, hxs⟩ | ha
      · let r : rIdx := ⟨i, ⟨k, ⟨s, hxs⟩⟩⟩
        have hr : rPos r = s :=
          sU.injective ((hrchoose r).symm.trans hxs)
        have hiff := hpat.2 (Sum.inl (Sum.inl r)) (Sum.inr ⟨b, l⟩)
        simp only [Sum.elim, hr] at hiff
        have hux : uIncl x = emb (eS s) := by rw [hxs]; exact hembed s
        rw [hux]
        simp only [emb.lt_iff_lt]
        exact hiff
      · exact (hFlt _ _ ha).trans
          ((Iff.of_eq (congrArg (· = 1) (hcol ⟨b, l⟩))).trans (hFlt _ _ ha).symm)
    have hlz : ∀ (i : α) (b : β) (k : Fin (P.E.arity (w0Term i).label))
        (l : Fin (P.E.arity (tq b).label)),
        emb ((tq b).pos l) < uIncl ((w0Term i).pos k) ↔
          emb ((tq' b).pos l) < uIncl ((w0Term i).pos k) := by
      intro i b k l
      let x := (w0Term i).pos k
      rcases separates x with ⟨s, hxs⟩ | ha
      · let r : rIdx := ⟨i, ⟨k, ⟨s, hxs⟩⟩⟩
        have hr : rPos r = s :=
          sU.injective ((hrchoose r).symm.trans hxs)
        have hiff := hpat.2 (Sum.inr ⟨b, l⟩) (Sum.inl (Sum.inl r))
        simp only [Sum.elim, hr] at hiff
        have hux : uIncl x = emb (eS s) := by rw [hxs]; exact hembed s
        rw [hux]
        simp only [emb.lt_iff_lt]
        exact hiff
      · exact (hltF _ _ ha).trans
          ((Iff.of_eq (congrArg (· = 0) (hcol ⟨b, l⟩))).trans (hltF _ _ ha).symm)
    have hqq : ∀ (b b' : β) (k : Fin (P.E.arity (tq b).label))
        (l : Fin (P.E.arity (tq b').label)),
        emb ((tq b).pos k) < emb ((tq b').pos l) ↔
          emb ((tq' b).pos k) < emb ((tq' b').pos l) := by
      intro b b' k l
      simp only [emb.lt_iff_lt]
      exact hpat.2 (Sum.inr ⟨b, k⟩) (Sum.inr ⟨b', l⟩)
    have hnat := sameNaturalDiagram_of_moved_summand P hjoint tL tR
      (fun b k => emb ((tq' b).pos k)) (fun b => emb.strictMono.comp (tq' b).increasing)
      hzl hlz hqq
    have hsame := hnat.same (hσinf := _hρinf) h₁ h₁ (P.hE _) (P.hE _)
    have hreL : ∀ i, P.E.realize (tL i) = z i := fun i => by
      change P.E.realize (SupportTerm.along uIncl (supportTermOf P.E (w0 i))) = z i
      rw [← P.E.realize_along, realize_supportTermOf P.E (w0 i)]
    have hreR : ∀ b, P.E.realize (tR b) = P.E.map emb (q b) := fun b => by
      change P.E.realize (SupportTerm.along emb (tq b)) = P.E.map emb (q b)
      rw [← P.E.realize_along, realize_supportTermOf P.E (q b)]
    have hreR' : ∀ b, P.E.realize (tR' b) = P.E.map emb (q' b) := fun b => by
      change P.E.realize (SupportTerm.along emb (tq' b)) = P.E.map emb (q' b)
      rw [← P.E.realize_along]
    have hfun : (fun c => P.E.realize (tA c)) =
        Sum.elim z (fun b => P.E.map emb (q b)) := by
      funext c
      cases c with
      | inl i => exact hreL i
      | inr b => exact hreR b
    have hfun' : (fun c => P.E.realize (tA' c)) =
        Sum.elim z (fun b => P.E.map emb (q' b)) := by
      funext c
      cases c with
      | inl i => exact hreL i
      | inr b => exact hreR' b
    change P.D.same hjoint (P.hE _) (P.hE _) h₁ h₁
      (fun c => P.E.realize (tA c)) (fun c => P.E.realize (tA' c)) at hsame
    rw [hfun, hfun'] at hsame
    exact hsame
  -- Moving the query does not change the diagram of `d`. Every approximation copy
  -- has its supports in `T★`, which the closure fixes, so the copy has the same
  -- diagram with `q` and with `q'`. The type of `d` is the majority value on both.
  have htI : P.D.t ρ ≤ Model.card (P.E.obj I) :=
    (h₀.trans (le_of_eq hcard)).trans hIA.ge
  have hcopy : ∀ i : seq.κIndex, P.D.same hjoint (P.hE I) (P.hE I) htI htI
      (Sum.elim (fun a => seqElt (i, a)) q)
      (Sum.elim (fun a => seqElt (i, a)) q') := by
    intro i
    let tC : α → SupportTerm P.E.lab P.E.arity I :=
      fun a => supportTermOf P.E (seqElt (i, a))
    let tAll : α ⊕ β → SupportTerm P.E.lab P.E.arity I := Sum.elim tC tq
    let tAll' : α ⊕ β → SupportTerm P.E.lab P.E.arity I := Sum.elim tC tq'
    have hCT : ∀ a b (k : Fin (P.E.arity (tC a).label))
        (l : Fin (P.E.arity (tq b).label)),
        (tC a).pos k < (tq b).pos l ↔ (tC a).pos k < (tq' b).pos l := by
      intro a b k l
      have hmem : (tC a).pos k ∈ Tset := coversSequence i a k
      let t : ↥Tset := ⟨(tC a).pos k, hmem⟩
      have hiff := hpat.2 (Sum.inl (Sum.inr t)) (Sum.inr ⟨b, l⟩)
      simp only [Sum.elim] at hiff
      exact hiff
    have hTC : ∀ a b (k : Fin (P.E.arity (tC a).label))
        (l : Fin (P.E.arity (tq b).label)),
        (tq b).pos l < (tC a).pos k ↔ (tq' b).pos l < (tC a).pos k := by
      intro a b k l
      have hmem : (tC a).pos k ∈ Tset := coversSequence i a k
      let t : ↥Tset := ⟨(tC a).pos k, hmem⟩
      have hiff := hpat.2 (Sum.inr ⟨b, l⟩) (Sum.inl (Sum.inr t))
      simp only [Sum.elim] at hiff
      exact hiff
    have hQQ : ∀ b b' (k : Fin (P.E.arity (tq b).label))
        (l : Fin (P.E.arity (tq b').label)),
        (tq b).pos k < (tq b').pos l ↔ (tq' b).pos k < (tq' b').pos l := by
      intro b b' k l
      have hiff := hpat.2 (Sum.inr ⟨b, k⟩) (Sum.inr ⟨b', l⟩)
      simp only [Sum.elim] at hiff
      exact hiff
    have hnat := sameNaturalDiagram_of_moved_summand P hjoint tC tq
      (fun b => (tq' b).pos) (fun b => (tq' b).increasing) hCT hTC hQQ
    have hsame := hnat.same (hσinf := _hρinf) htI htI (P.hE I) (P.hE I)
    have hfun : (fun c => P.E.realize (tAll c)) =
        Sum.elim (fun a => seqElt (i, a)) q := by
      funext c
      cases c with
      | inl a => exact realize_supportTermOf P.E (seqElt (i, a))
      | inr b => exact realize_supportTermOf P.E (q b)
    have hfun' : (fun c => P.E.realize (tAll' c)) =
        Sum.elim (fun a => seqElt (i, a)) q' := by
      funext c
      cases c with
      | inl a => exact realize_supportTermOf P.E (seqElt (i, a))
      | inr b => rfl
    rw [hfun, hfun'] at hsame
    exact hsame
  have hβτ : #β ≤ seq.τ := (_hβ.trans hgle).trans_eq hseqτ.symm
  have hκbound : #β + ℵ₀ < #seq.κIndex := by
    have hle : #β + ℵ₀ ≤ τ := by
      exact (add_le_add (_hβ.trans hgle) hτinf).trans (le_of_eq (add_eq_self hτinf))
    rw [hseqκ]
    exact hle.trans_lt ((le_max_right σ τ).trans_lt (cantor χC))
  have hdMove := same_query_of_approximation P hμel hL hIA hB hcard incl hstrong
    d q q' seq hjoint _hρinf _hρμ h₀ htI hβτ hκbound hcopy
  have hstep := P.D.trans hjoint hB hB (P.hE _) h₀ h₀ h₁ _ _ _ hdMove hmoved
  exact P.D.trans hjoint hB (P.hE _) (P.hE _) h₀ h₁ h₁ _ _ _ hstep
    (P.D.symm hjoint (P.hE _) (P.hE _) h₁ h₁ _ _ hzMove)

private theorem align_strip_parameters
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμel : μ ∈ P.eligible)
    (hL : ClosedLevel K P.E P.D P.g μ)
    {S I U : Type u} [LinearOrder S] [Nonempty S] [LinearOrder I] [Nonempty I]
    [LinearOrder U] [Nonempty U]
    (eS : S ↪o I) (sU : S ↪o U)
    (hIA : (P.E.obj I).card = μ) (hUE : (P.E.obj U).card = μ)
    (hES : (P.E.obj S).card < μ) (Z : SMObject K μ)
    (eZU : Z.model.carrier ≃[K.τ] (P.E.obj U).carrier)
    (fZ : (SMObject.ofModel (P.E.obj I) (P.hE I) hIA).model.carrier ↪[K.τ] Z.model.carrier)
    (hfZ : K.Strong fZ)
    {α : Type u} (zs : (P.E.obj S).carrier ⊕ α → Z.model.carrier)
    (hzs : ∀ x, zs (Sum.inl x) = fZ (SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA
      (P.E.map eS x))) :
    ∃ e1 : (P.E.obj U).carrier ≃[K.τ] (P.E.obj U).carrier,
      ∀ x, e1 (P.E.map sU x) = eZU (zs (Sum.inl x)) := by
  let A := SMObject.ofModel (P.E.obj I) (P.hE I) hIA
  let eA := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA
  let xsS : (P.E.obj S).carrier → A.model.carrier := fun x => eA (P.E.map eS x)
  let ρS : Cardinal.{u} := max (Model.card (P.E.obj S)) ℵ₀
  have hρSinf : ℵ₀ ≤ ρS := le_max_right _ _
  have hρSμ : ρS < μ := max_lt hES (P.aleph0_lt hμel)
  have hρSle : #(P.E.obj S).carrier ≤ ρS := le_max_left _ _
  have htμ : P.D.t ρS ≤ μ := (hL.t_lt hρSinf hρSμ).le
  have hterms : SameNaturalDiagram K P.E P.D ρS hρSle
      (fun x => SupportTerm.along eS (supportTermOf P.E x))
      (fun x => SupportTerm.along sU (supportTermOf P.E x)) :=
    sameNaturalDiagram_of_pattern
      (fun x => SupportTerm.along eS (supportTermOf P.E x))
      (fun x => SupportTerm.along sU (supportTermOf P.E x))
      (fun _ => rfl)
      (by
        intro c d k l hk hl hk' hl'
        simp [SupportTerm.along])
  have hDS : P.D.same hρSle (P.hE I) (P.hE U) (htμ.trans hIA.ge) (htμ.trans hUE.ge)
      (fun x => P.E.realize (SupportTerm.along eS (supportTermOf P.E x)))
      (fun x => P.E.realize (SupportTerm.along sU (supportTermOf P.E x))) :=
    hterms.same hρSinf (htμ.trans hIA.ge) (htμ.trans hUE.ge) (P.hE I) (P.hE U)
  have hmapI : (fun x => P.E.realize (SupportTerm.along eS (supportTermOf P.E x))) =
      fun x => P.E.map eS x := funext fun x => by
    rw [← P.E.realize_along, realize_supportTermOf]
  have hmapU : (fun x => P.E.realize (SupportTerm.along sU (supportTermOf P.E x))) =
      fun x => P.E.map sU x := funext fun x => by
    rw [← P.E.realize_along, realize_supportTermOf]
  have hDS' : P.D.same hρSle (P.hE I) (P.hE U) (htμ.trans hIA.ge) (htμ.trans hUE.ge)
      (fun x => P.E.map eS x) (fun x => P.E.map sU x) := by
    simpa [hmapI, hmapU] using hDS
  -- Push the parameter list through the charts into `E(U)`.
  have hZA : P.D.same hρSle (P.hE I) A.mem (htμ.trans hIA.ge) (htμ.trans A.card.ge)
      (fun x => P.E.map eS x) xsS := by
    have hxs : xsS = fun x => eA (P.E.map eS x) := rfl
    refine P.D.of_strong hρSle (P.hE I) A.mem (htμ.trans hIA.ge) (htμ.trans A.card.ge)
      (fun x => P.E.map eS x) xsS eA.toEmbedding hρSinf
      (strong_of_equiv K eA (P.hE I)) fun x => rfl
  have hZlist : (fun x => fZ (xsS x)) = fun x => zs (Sum.inl x) :=
    funext fun x => (hzs x).symm
  have hZF : P.D.same hρSle A.mem Z.mem (htμ.trans A.card.ge) (htμ.trans Z.card.ge)
      xsS (fun x => zs (Sum.inl x)) := by
    rw [← hZlist]
    exact P.D.of_strong hρSle A.mem Z.mem (htμ.trans A.card.ge) (htμ.trans Z.card.ge)
      xsS (fun x => fZ (xsS x)) fZ hρSinf hfZ fun _ => rfl
  have hZU : P.D.same hρSle Z.mem (P.hE U) (htμ.trans Z.card.ge) (htμ.trans hUE.ge)
      (fun x => zs (Sum.inl x)) (fun x => eZU (zs (Sum.inl x))) :=
    P.D.of_strong hρSle Z.mem (P.hE U) (htμ.trans Z.card.ge) (htμ.trans hUE.ge)
      (fun x => zs (Sum.inl x)) (fun x => eZU (zs (Sum.inl x))) eZU.toEmbedding hρSinf
      (strong_of_equiv K eZU Z.mem) fun _ => rfl
  have hparam : P.D.same hρSle (P.hE U) (P.hE U) (htμ.trans hUE.ge) (htμ.trans hUE.ge)
      (fun x => P.E.map sU x) (fun x => eZU (zs (Sum.inl x))) := by
    have h1 := P.D.symm hρSle (P.hE I) (P.hE U) (htμ.trans hIA.ge) (htμ.trans hUE.ge) _ _ hDS'
    have h2 := P.D.trans hρSle (P.hE U) (P.hE I) A.mem (htμ.trans hUE.ge)
      (htμ.trans hIA.ge) (htμ.trans A.card.ge) _ _ _ h1 hZA
    have h3 := P.D.trans hρSle (P.hE U) A.mem Z.mem (htμ.trans hUE.ge)
      (htμ.trans A.card.ge) (htμ.trans Z.card.ge) _ _ _ h2 hZF
    exact P.D.trans hρSle (P.hE U) Z.mem (P.hE U) (htμ.trans hUE.ge)
      (htμ.trans Z.card.ge) (htμ.trans hUE.ge) _ _ _ h3 hZU
  have hSame : P.D.SameD (P.E.obj U) (P.E.obj U)
      (fun x => P.E.map sU x) (fun x => eZU (zs (Sum.inl x))) :=
    ⟨P.hE U, P.hE U, htμ.trans hUE.ge, htμ.trans hUE.ge, hparam⟩
  exact SingleModelData.sameD_equiv hμel hUE hUE hSame hES

/-- **Infra `infra_615_realize_in_substrip`.** A bounded tuple in a strong `μ`-extension of
`E(I)` lifts in `E(Jt)`. The enlargement `Jt` contains `I` (via `slotEmb`) and an arbitrary region
`Vs` of size `μ` (a substrip of the paper's Proposition 6.15; no well-ordered copy of `μ` is
needed). `color i = 0` means `slotEmb i` is strictly left of `Vs`, and `color i = 1` means it is
strictly right. Lemma 6.14 is applied to this color, and the color conjunct is used when a support
of the realized tuple sits in `Vs`. -/
theorem infra_615_realize_in_substrip
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt]
    (slotEmb : I ↪o Jt)
    (Vs : Set Jt) (hVcard : #Vs = μ)
    (color : I → ℕ)
    (hltF : ∀ i, ∀ a ∈ Vs, slotEmb i < a ↔ color i = 0)
    (hFlt : ∀ i, ∀ a ∈ Vs, a < slotEmb i ↔ color i = 1)
    (hJcard : #Jt = μ)
    {B : Model K.τ}
    (incl : Language.Embedding K.τ (P.E.obj I).carrier B.carrier)
    (hB : K.Mem B) (hstrong : K.Strong incl) (hcard : Model.card B = μ)
    {α : Type u} (d : α → B.carrier) (hα : #α < μ) :
    ∃ z : α → (P.E.obj Jt).carrier,
      LiftsTuple P.E P.D hB incl μ slotEmb d z := by
  classical
  have hμel : μ ∈ P.eligible := hμ.1
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  have hL : ClosedLevel K P.E P.D P.g μ :=
    ClosedLevel.of_closurePoint P.tester hμel.1 hμel.2
  by_cases hempty : IsEmpty α
  · let := hempty
    refine ⟨fun i => isEmptyElim i, ?_⟩
    have hIμ : ∀ ρ, ℵ₀ ≤ ρ → ρ < μ → P.D.t ρ ≤ Model.card (P.E.obj I) := by
      intro ρ hρinf hρμ
      exact (hL.t_lt hρinf hρμ).le.trans (P.card_obj_eq hμel I hI).ge
    have h := liftsTuple_of_base (E := P.E) (D := P.D) (hB := hB) (incl := incl)
      hstrong hIμ (slotEmb) (fun i : α => isEmptyElim i)
    have hdz : (fun i : α => incl (isEmptyElim i)) = d := funext fun i => isEmptyElim i
    have hzz : (fun i : α => P.E.map (slotEmb) (isEmptyElim i)) =
        fun i : α => isEmptyElim i := funext fun i => isEmptyElim i
    rw [hdz, hzz] at h
    exact h
  · -- nonempty tuple: approximate, close supports, saturate into one fiber, test by 6.6
    let σ : Cardinal.{u} := max (#α) ℵ₀
    have hσ : ℵ₀ ≤ σ := le_max_right _ _
    have hσμ : σ < μ := max_lt hα (P.aleph0_lt hμel)
    have hgμ : P.g σ < μ := hL.g_lt hσ hσμ
    let τ : Cardinal.{u} := max (P.g σ + ls K) ℵ₀
    have hτinf : ℵ₀ ≤ τ := le_max_right _ _
    have hτμ : τ < μ :=
      max_lt (add_lt_of_lt (P.aleph0_le hμel) hgμ (P.ls_lt hμel)) (P.aleph0_lt hμel)
    have hgle : P.g σ + ls K ≤ τ := le_max_left _ _
    let κApx : Cardinal.{u} := (2 : Cardinal.{u}) ^ max σ τ
    have hmaxμ : max σ τ < μ := max_lt hσμ hτμ
    have hκμ : κApx < μ := hμel.1.working.strongLimit.isStrongPrelimit hmaxμ
    have hκinf : ℵ₀ ≤ κApx :=
      (hσ.trans (le_max_left σ τ)).trans (le_of_lt (cantor (max σ τ)))
    have hprod : κApx * #α < μ := by
      have hσle : σ ≤ κApx := (le_max_left σ τ).trans (le_of_lt (cantor (max σ τ)))
      have hmul : κApx * σ = κApx :=
        mul_eq_left hκinf hσle (ne_of_gt (aleph0_pos.trans_le hσ))
      have hle : κApx * #α ≤ κApx * σ := mul_le_mul' le_rfl (le_max_left _ _)
      exact (hle.trans (le_of_eq hmul)).trans_lt hκμ
    have hIA : Model.card (P.E.obj I) = μ := P.card_obj_eq hμel I hI
    let A := SMObject.ofModel (P.E.obj I) (P.hE I) hIA
    let Bobj := SMObject.ofModel B hB hcard
    let eA := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) hIA
    let eB := SMObject.ofModelEquiv B hB hcard
    let toB : Language.Embedding K.τ A.model.carrier B.carrier :=
      incl.comp eA.symm.toEmbedding
    have htoB : K.Strong toB :=
      K.strong_trans _ _ (strong_of_equiv K eA.symm A.mem) hstrong
    let toBobj := eB.toEmbedding.comp toB
    have htoBobj : K.Strong toBobj :=
      K.strong_trans _ _ htoB (strong_of_equiv K eB hB)
    let p := stripTuple P hμel hIA hB hcard incl hstrong d
    have hβ₀ : max (max σ τ) (max (ls K) ℵ₀) < μ :=
      max_lt (max_lt hσμ hτμ) (max_lt (P.ls_lt hμel) (P.aleph0_lt hμel))
    obtain ⟨seq, hseqτ, hseqκ⟩ :=
      P.exists_approximationSequence hμel A p rfl σ τ κApx hσ hσμ (le_max_left (#α) ℵ₀)
        hτinf hτμ hκinf hκμ hprod (hμ.2 σ hσ hσμ _ hβ₀)
    let seqElt : seq.κIndex × α → (P.E.obj I).carrier :=
      fun ij => eA.symm (A.val (seq.family ij.1 ij.2))
    let Tset : Set I := ⋃ ij, Set.range (supportTermOf P.E (seqElt ij)).pos
    have hTset : #↥Tset ≤ κApx := by
      have : Nonempty α := not_isEmpty_iff.mp hempty
      have : Nonempty seq.κIndex :=
        mk_ne_zero_iff.mp (by rw [hseqκ]; exact (aleph0_pos.trans_le hκinf).ne')
      have hσle : σ ≤ κApx := (le_max_left σ τ).trans (le_of_lt (cantor (max σ τ)))
      have hmulσ : κApx * σ = κApx :=
        mul_eq_left hκinf hσle (ne_of_gt (aleph0_pos.trans_le hσ))
      have hidx : #(seq.κIndex × α) ≤ κApx := by
        rw [mk_prod, lift_id, lift_id, hseqκ]
        exact (mul_le_mul' le_rfl (le_max_left (#α) ℵ₀)).trans (le_of_eq hmulσ)
      have hfin : ∀ ij, #(Set.range (supportTermOf P.E (seqElt ij)).pos) ≤ ℵ₀ := fun ij => by
        have h := mk_range_le_lift (f := (supportTermOf P.E (seqElt ij)).pos)
        rw [lift_uzero] at h
        refine h.trans ?_
        rw [mk_fin, lift_natCast]
        exact natCast_le_aleph0
      have hsup : (⨆ ij, #(Set.range (supportTermOf P.E (seqElt ij)).pos)) ≤ ℵ₀ :=
        ciSup_le' hfin
      exact ((mk_iUnion_le _).trans (mul_le_mul' hidx hsup)).trans
        (le_of_eq (mul_eq_left hκinf hκinf aleph0_ne_zero))
    let Tstar : ↥Tset → I := Subtype.val
    let i0 : I := Classical.arbitrary I
    let χC : Cardinal.{u} := max σ τ
    have hχC : ℵ₀ ≤ χC := hσ.trans (le_max_left σ τ)
    have hχClam : χC ≤ κApx := (le_of_lt (cantor χC)).trans
      (by rw [show κApx = (2 : Cardinal.{u}) ^ χC from rfl])
    obtain ⟨S, hS0, _hTmem, hScard, hclose⟩ :=
      lemma_6_14_proof (J := I) color χC κApx hχC hχClam
        Tstar hTset ({i0} : Set I) (by
          rw [mk_singleton]
          exact one_le_aleph0.trans hκinf)
    have hSne : S.Nonempty := ⟨i0, hS0 (by simp)⟩
    let : Nonempty ↥S := ⟨⟨i0, hS0 (by simp)⟩⟩
    let eS : ↥S ↪o I := OrderEmbedding.subtype (· ∈ S)
    have h2μ : (2 : Cardinal.{u}) ^ κApx < μ :=
      hμel.1.working.strongLimit.isStrongPrelimit hκμ
    have hSμ : #↥S < μ := hScard.trans_lt h2μ
    have hsum : #↥S + ls K < μ := add_lt_of_lt (P.aleph0_le hμel) hSμ (P.ls_lt hμel)
    have hES : Model.card (P.E.obj ↥S) < μ := by
      have hupper := P.E.card_upper (I := ↥S)
      rw [P.E.ell_eq] at hupper
      exact hupper.trans_lt hsum
    let xsS : (P.E.obj ↥S).carrier → A.model.carrier := fun x => eA (P.E.map eS x)
    let baseS : (P.E.obj ↥S).carrier → Bobj.model.carrier := fun x => toBobj (xsS x)
    have hEq : SingleModelData.DiagramEq hμel hμel A Bobj xsS baseS :=
      SingleModelData.diagramEq_of_strong hμel hμel A Bobj toBobj htoBobj xsS hES hES
    obtain ⟨Z, fZ, zs, hfZ, hzs, hDZ⟩ :=
      SingleModelData.exists_saturation hμel hμel A Bobj xsS baseS
        (Sum.elim baseS (fun i => eB (d i))) hES hα (fun _ => rfl) hEq
    -- `S` together with the fresh fiber, inside the enlargement `Jt`.
    let inU : Jt → Prop := fun x =>
      (∃ i : ↥S, x = slotEmb i.1) ∨ x ∈ Vs
    have hVne : Vs.Nonempty :=
      Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp
        (by rw [hVcard]; exact (aleph0_pos.trans_le (P.aleph0_le hμel)).ne'))
    have hUne : Nonempty {x // inU x} :=
      ⟨⟨hVne.some, Or.inr hVne.some_mem⟩⟩
    let : Nonempty {x // inU x} := hUne
    have hUcard : #{x // inU x} = μ := by
      let f : Vs → {x // inU x} := fun a => ⟨a.1, Or.inr a.2⟩
      have hinj : Injective f := by
        intro a b h
        exact Subtype.ext (congrArg (fun x : {x // inU x} => x.1) h)
      apply le_antisymm
      · exact (mk_le_of_injective (Subtype.val_injective (p := inU))).trans_eq hJcard
      · exact hVcard.symm.trans_le (mk_le_of_injective hinj)
    let U : Type u := {x // inU x}
    have hUE : Model.card (P.E.obj U) = μ := P.card_obj_eq hμel U hUcard
    obtain ⟨eZU⟩ := (P.categorical hμel).unique_model Z.model (P.E.obj U) Z.mem (P.hE U)
      Z.card hUE
    let sU : ↥S ↪o U :=
      OrderEmbedding.ofStrictMono (fun i => ⟨slotEmb i.1, Or.inl ⟨i, rfl⟩⟩)
        (by
          intro i j hij
          exact (Subtype.mk_lt_mk).mpr
            (slotEmb.strictMono (Subtype.coe_lt_coe.mp hij)))
    let uIncl : U ↪o Jt := OrderEmbedding.subtype inU
    obtain ⟨e1, he1⟩ := align_strip_parameters P hμel hL eS sU hIA hUE hES Z eZU fZ hfZ zs hzs
    let w0 : α → (P.E.obj U).carrier := fun i => e1.symm (eZU (zs (Sum.inr i)))
    have hjointU : Sum.elim (fun x => P.E.map sU x) w0 =
        fun t => e1.symm (eZU (zs t)) := by
      funext t
      cases t with
      | inl x =>
          simp only [Sum.elim]
          rw [← he1 x, e1.symm_apply_apply]
      | inr i =>
          simp only [Sum.elim]
          rfl
    let z : α → (P.E.obj (Jt)).carrier := fun i => P.E.map uIncl (w0 i)
    have hILcard : #Jt = μ := hJcard
    have hstripCard : Model.card (P.E.obj (Jt)) = μ :=
      P.card_obj_eq hμel _ hILcard
    refine ⟨z, ?_⟩
    -- Testing queries are small enough for Lemma 6.14 and the approximation sequence.
    have hsmall : ∀ {β : Type u} (_hβ : #β ≤ P.g σ + ls K) (ρ : Cardinal.{u})
        (_hρinf : ℵ₀ ≤ ρ) (_hρμ : ρ < μ) (q : β → (P.E.obj I).carrier)
        (hjoint : #(α ⊕ β) ≤ ρ)
        (h₀ : P.D.t ρ ≤ Model.card B)
        (h₁ : P.D.t ρ ≤ Model.card (P.E.obj (Jt))),
        P.D.same hjoint hB (P.hE _) h₀ h₁
          (Sum.elim d (fun b => incl (q b)))
          (Sum.elim z (fun b => P.E.map (slotEmb) (q b))) := by
      intro β _hβ ρ _hρinf _hρμ q hjoint h₀ h₁
      have charted : SingleModelData.DiagramEq hμel hμel Z Bobj zs
          (fun t => eB (Sum.elim (fun x => incl (P.E.map eS x)) d t)) := by
        have image_eq : (fun t => eB (Sum.elim (fun x => incl (P.E.map eS x)) d t)) =
            Sum.elim baseS (fun i => eB (d i)) := by
          funext t
          cases t <;> simp [baseS, xsS, toBobj, toB]
        exact image_eq.symm ▸ hDZ
      exact same_small_strip_test P hμel hL hIA hUE hstripCard slotEmb Vs color hltF hFlt
        S Tset sU uIncl (fun _ => rfl)
        (fun x => x.2.imp (fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩) id)
        hES hB hcard incl hstrong d q seq
        (fun i a k => Set.mem_iUnion.mpr ⟨(i, a), Set.mem_range_self k⟩)
        hσ hσμ (le_max_left (#α) ℵ₀) hgle hτinf hseqτ hseqκ hclose Z zs charted
        eZU e1 w0 hjointU _hβ _hρinf _hρμ hjoint h₀ h₁
    obtain ⟨Qa, gB, gE, hQa, hgB, hgE, _hc, hbase, hd⟩ :=
      hL.exists_tuple_amalgam hσ hσμ (le_max_left (#α) ℵ₀)
        (P.E.obj I) B (P.E.obj (Jt))
        incl (P.E.map (slotEmb)) d z
        (P.hE I) hB (P.hE _) hstrong (P.E.map_strong _)
        hIA hcard hstripCard hsmall
    intro β ρ hρinf hρμ p hj hBc hJc
    exact P.D.same_of_amalgam hB (P.hE _) hQa gB gE hgB hgE
      (Sum.elim d (fun b => incl (p b)))
      (Sum.elim z (fun b => P.E.map (slotEmb) (p b)))
      (by
        rintro (a | b)
        · exact hd a
        · exact hbase (p b))
      hρinf hj hBc hJc


/-- **Infra `infra_615_realize_at_cut`.** The case of `infra_615_realize_in_substrip` where the
substrip is the image of the standard fiber `fiberEmb : lvlOrder μ ↪o Jt`. -/
theorem infra_615_realize_at_cut
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt]
    (slotEmb : I ↪o Jt)
    (fiberEmb : lvlOrder μ ↪o Jt)
    (color : I → ℕ)
    (hltF : ∀ i a, slotEmb i < fiberEmb a ↔ color i = 0)
    (hFlt : ∀ i a, fiberEmb a < slotEmb i ↔ color i = 1)
    (hJcard : #Jt = μ)
    {B : Model K.τ}
    (incl : Language.Embedding K.τ (P.E.obj I).carrier B.carrier)
    (hB : K.Mem B) (hstrong : K.Strong incl) (hcard : Model.card B = μ)
    {α : Type u} (d : α → B.carrier) (hα : #α < μ) :
    ∃ z : α → (P.E.obj Jt).carrier,
      LiftsTuple P.E P.D hB incl μ slotEmb d z :=
  infra_615_realize_in_substrip P hμ hI slotEmb (Set.range fiberEmb)
    (by rw [mk_range_eq _ fiberEmb.injective, mk_lvlOrder (P.aleph0_le hμ.1)]) color
    (by rintro i _ ⟨a, rfl⟩; exact hltF i a) (by rintro i _ ⟨a, rfl⟩; exact hFlt i a)
    hJcard incl hB hstrong hcard d hα

/-- **Infra `infra_615_realize_in_fiber`.** Terminal special case of
`infra_615_realize_at_cut`: the fiber is the right summand of `I ⊕ₗ lvlOrder μ`, so
every old position has color `0`. -/
theorem infra_615_realize_in_fiber
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (hI : #I = μ)
    {B : Model K.τ}
    (incl : Language.Embedding K.τ (P.E.obj I).carrier B.carrier)
    (hB : K.Mem B) (hstrong : K.Strong incl) (hcard : Model.card B = μ)
    {α : Type u} (d : α → B.carrier) (hα : #α < μ) :
    ∃ z : α → (P.E.obj (I ⊕ₗ lvlOrder μ)).carrier,
      LiftsTuple P.E P.D hB incl μ (sumLexEmbedLeftIncl I (lvlOrder μ)) d z := by
  let fiberEmb : lvlOrder μ ↪o (I ⊕ₗ lvlOrder μ) :=
    OrderEmbedding.ofStrictMono (fun a => Sum.inrₗ a) Sum.Lex.inr_strictMono
  exact infra_615_realize_at_cut P hμ hI (sumLexEmbedLeftIncl I (lvlOrder μ)) fiberEmb
    (fun _ => 0)
    (fun i a => Iff.intro (fun _ => rfl) (fun _ => Sum.Lex.inl_lt_inr i a))
    (fun i a => Iff.intro
      (fun h => (Sum.Lex.not_inr_le_inl (α := I) (β := lvlOrder μ) h.le).elim)
      (fun h => (Nat.zero_ne_one h).elim))
    (by
      change #(I ⊕ lvlOrder μ) = μ
      rw [mk_sum, lift_id, lift_id, hI, mk_lvlOrder (P.aleph0_le hμ.1),
        add_eq_self (P.aleph0_le hμ.1)])
    incl hB hstrong hcard d hα

/-! ## The initial segment through the first `n` fibers -/

/-- `Base 0 = J`, and `Base (n+1)` appends one fresh copy of the level well-order. -/
def StripBase {J : Type u} (μ : Cardinal.{u}) : ℕ → Type u
  | 0 => J
  | n + 1 => StripBase (J := J) μ n ⊕ₗ lvlOrder μ

noncomputable instance stripBaseLinear {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) (n : ℕ) :
    LinearOrder (StripBase (J := J) μ n) := by
  induction n with
  | zero =>
      dsimp [StripBase]
      infer_instance
  | succ n ih =>
      dsimp [StripBase]
      letI : LinearOrder (StripBase (J := J) μ n) := ih
      infer_instance

noncomputable instance stripBase_nonempty {J : Type u} [Nonempty J] (μ : Cardinal.{u}) (n : ℕ) :
    Nonempty (StripBase (J := J) μ n) := by
  induction n with
  | zero =>
      dsimp [StripBase]
      infer_instance
  | succ n ih =>
      dsimp [StripBase]
      let : Nonempty (StripBase (J := J) μ n) := ih
      infer_instance

noncomputable instance stripBase_wf {J : Type u} [LinearOrder J] [WellFoundedLT J]
    (μ : Cardinal.{u}) (n : ℕ) : WellFoundedLT (StripBase (J := J) μ n) := by
  induction n with
  | zero =>
      dsimp [StripBase]
      infer_instance
  | succ n ih =>
      dsimp [StripBase]
      let : WellFoundedLT (StripBase (J := J) μ n) := ih
      infer_instance

theorem stripBase_card {J : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hJ : #J = μ) (n : ℕ) :
    #(StripBase (J := J) μ n) = μ := by
  induction n with
  | zero =>
      dsimp [StripBase]
      exact hJ
  | succ n ih =>
      dsimp [StripBase]
      change #(StripBase (J := J) μ n ⊕ lvlOrder μ) = μ
      rw [mk_sum, lift_id, lift_id, ih, mk_lvlOrder hμ, add_eq_self hμ]

/-- Send `Base n` into the terminal strip: previous points stay, and the newest summand is
fiber `n - 1`. -/
def stripBaseFun {J : Type u} (μ : Cardinal.{u}) : (n : ℕ) → StripBase (J := J) μ n → FreshOrder J μ
  | 0, j => Sum.inlₗ j
  | n + 1, x =>
      match ofLex x with
      | Sum.inl y => stripBaseFun μ n y
      | Sum.inr a => Sum.inrₗ (toLex (n, a))

theorem stripBaseFun_lt_fiber {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) (n : ℕ)
    (x : StripBase (J := J) μ n) (a : lvlOrder μ) :
    stripBaseFun μ n x < Sum.inrₗ (toLex (n, a)) := by
  induction n with
  | zero =>
      unfold stripBaseFun
      exact Sum.Lex.inl_lt_inr x (toLex (0, a))
  | succ n ih =>
      cases hx : ofLex x with
      | inl y =>
          have hlt := ih y
          have hstep : Sum.inrₗ (toLex (n, a)) < Sum.inrₗ (toLex (n + 1, a)) :=
            (Sum.Lex.inr_lt_inr_iff (α := J) (β := ℕ ×ₗ lvlOrder μ)).mpr
              ((Prod.Lex.toLex_lt_toLex).mpr (Or.inl (Nat.lt_succ_self n)))
          have hy : stripBaseFun μ (n + 1) x = stripBaseFun μ n y := by
            simp [stripBaseFun, hx]
          rw [hy]
          exact lt_trans hlt hstep
      | inr b =>
          have hpair : toLex (n, b) < toLex (n + 1, a) :=
            (Prod.Lex.toLex_lt_toLex).mpr (Or.inl (Nat.lt_succ_self n))
          have hx' : stripBaseFun μ (n + 1) x = Sum.inrₗ (toLex (n, b)) := by
            simp [stripBaseFun, hx]
          rw [hx']
          exact (Sum.Lex.inr_lt_inr_iff (α := J) (β := ℕ ×ₗ lvlOrder μ)).mpr hpair

theorem stripBaseFun_strictMono {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) (n : ℕ) :
    StrictMono (stripBaseFun (J := J) μ n) := by
  induction n with
  | zero =>
      intro a b h
      unfold stripBaseFun
      exact (Sum.Lex.inl_lt_inl_iff (α := J) (β := ℕ ×ₗ lvlOrder μ)).mpr h
  | succ n ih =>
      intro x y hxy
      cases hx : ofLex x with
      | inl x0 =>
          cases hy : ofLex y with
          | inl y0 =>
              have hlt : x0 < y0 := by
                have hxeq : x = Sum.inlₗ x0 := by rw [← toLex_ofLex x, hx]
                have hyeq : y = Sum.inlₗ y0 := by rw [← toLex_ofLex y, hy]
                rw [hxeq, hyeq] at hxy
                exact (Sum.Lex.inl_lt_inl_iff
                  (α := StripBase (J := J) μ n) (β := lvlOrder μ)).mp hxy
              have hx' : stripBaseFun μ (n + 1) x = stripBaseFun μ n x0 := by
                simp [stripBaseFun, hx]
              have hy' : stripBaseFun μ (n + 1) y = stripBaseFun μ n y0 := by
                simp [stripBaseFun, hy]
              rw [hx', hy']
              exact ih hlt
          | inr b =>
              have hx' : stripBaseFun μ (n + 1) x = stripBaseFun μ n x0 := by
                simp [stripBaseFun, hx]
              have hy' : stripBaseFun μ (n + 1) y = Sum.inrₗ (toLex (n, b)) := by
                simp [stripBaseFun, hy]
              rw [hx', hy']
              exact stripBaseFun_lt_fiber μ n x0 b
      | inr a =>
          cases hy : ofLex y with
          | inl y0 =>
              exfalso
              have hxeq : x = Sum.inrₗ a := by rw [← toLex_ofLex x, hx]
              have hyeq : y = Sum.inlₗ y0 := by rw [← toLex_ofLex y, hy]
              rw [hxeq, hyeq] at hxy
              exact Sum.Lex.not_inr_le_inl
                (α := StripBase (J := J) μ n) (β := lvlOrder μ) hxy.le
          | inr b =>
              have hlt : a < b := by
                have hxeq : x = Sum.inrₗ a := by rw [← toLex_ofLex x, hx]
                have hyeq : y = Sum.inrₗ b := by rw [← toLex_ofLex y, hy]
                rw [hxeq, hyeq] at hxy
                exact (Sum.Lex.inr_lt_inr_iff
                  (α := StripBase (J := J) μ n) (β := lvlOrder μ)).mp hxy
              have hx' : stripBaseFun μ (n + 1) x = Sum.inrₗ (toLex (n, a)) := by
                simp [stripBaseFun, hx]
              have hy' : stripBaseFun μ (n + 1) y = Sum.inrₗ (toLex (n, b)) := by
                simp [stripBaseFun, hy]
              rw [hx', hy']
              exact (Sum.Lex.inr_lt_inr_iff (α := J) (β := ℕ ×ₗ lvlOrder μ)).mpr
                ((Prod.Lex.toLex_lt_toLex).mpr (Or.inr ⟨rfl, hlt⟩))

/-- Include the base order into the designated auxiliary strip. -/
noncomputable def stripBaseEmb {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) (n : ℕ) :
    StripBase (J := J) μ n ↪o FreshOrder J μ :=
  OrderEmbedding.ofStrictMono (stripBaseFun μ n) (stripBaseFun_strictMono μ n)

/-- The far-left copy of `J` in the segment that already contains the first `n` fibers. -/
noncomputable def baseIncl {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) :
    (n : ℕ) → (J ↪o StripBase (J := J) μ (n + 1))
  | 0 => sumLexEmbedLeftIncl J (lvlOrder μ)
  | n + 1 =>
      (baseIncl μ n).trans (sumLexEmbedLeftIncl (StripBase (J := J) μ (n + 1)) (lvlOrder μ))

theorem stripBaseFun_left {J : Type u} (μ : Cardinal.{u}) (n : ℕ)
    (x : StripBase (J := J) μ n) :
    stripBaseFun μ (n + 1) (Sum.inlₗ x) = stripBaseFun μ n x := by
  simp only [stripBaseFun, ofLex_toLex]

theorem baseIncl_push {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) (n : ℕ) :
    (baseIncl μ n).trans (stripBaseEmb μ (n + 1)) =
      sumLexEmbedLeftIncl J (ℕ ×ₗ lvlOrder μ) := by
  ext j
  induction n with
  | zero =>
      change stripBaseFun μ 1 (Sum.inlₗ j) = Sum.inlₗ j
      exact stripBaseFun_left μ 0 j
  | succ n ih =>
      change stripBaseFun μ (n + 2) (Sum.inlₗ (baseIncl μ n j)) = Sum.inlₗ j
      exact (stripBaseFun_left μ (n + 1) (baseIncl μ n j)).trans ih

/-- Appending one fiber and reading it in the terminal strip is the previous segment. -/
theorem stripBase_step {J : Type u} [LinearOrder J] (μ : Cardinal.{u}) (n : ℕ) :
    (sumLexEmbedLeftIncl (StripBase (J := J) μ n) (lvlOrder μ)).trans (stripBaseEmb μ (n + 1)) =
      stripBaseEmb μ n := by
  ext x
  exact stripBaseFun_left μ n x

theorem infra_615_push_step (P : SingleModelData K) {J : Type u} [LinearOrder J] [Nonempty J]
    (μ : Cardinal.{u}) (n : ℕ) (x : (P.E.obj (StripBase (J := J) μ (n + 1))).carrier) :
    P.E.map (stripBaseEmb μ (n + 2))
        (P.E.map (sumLexEmbedLeftIncl (StripBase (J := J) μ (n + 1)) (lvlOrder μ)) x) =
      P.E.map (stripBaseEmb μ (n + 1)) x := by
  let left := sumLexEmbedLeftIncl (StripBase (J := J) μ (n + 1)) (lvlOrder μ)
  have happ := congrArg (fun (e : Language.Embedding K.τ
      (P.E.obj (StripBase (J := J) μ (n + 1))).carrier
      (P.E.obj (FreshOrder J μ)).carrier) => e x)
    (P.E.map_comp left (stripBaseEmb μ (n + 2)))
  have hcomp : ((P.E.map (stripBaseEmb μ (n + 2))).comp (P.E.map left)) x =
      P.E.map (stripBaseEmb μ (n + 2)) (P.E.map left x) := rfl
  exact hcomp.symm.trans (happ.symm.trans
    (congrArg (fun e => P.E.map e x) (stripBase_step μ (n + 1))))

theorem infra_615_push_base (P : SingleModelData K) {J : Type u} [LinearOrder J] [Nonempty J]
    (μ : Cardinal.{u}) (n : ℕ) (a : (P.E.obj J).carrier) :
    P.E.map (stripBaseEmb μ (n + 1)) (P.E.map (baseIncl (J := J) μ n) a) =
      P.E.map (sumLexEmbedLeftIncl J (ℕ ×ₗ lvlOrder μ)) a := by
  have happ := congrArg (fun (e : Language.Embedding K.τ (P.E.obj J).carrier
      (P.E.obj (FreshOrder J μ)).carrier) => e a)
    (P.E.map_comp (baseIncl (J := J) μ n) (stripBaseEmb μ (n + 1)))
  have hcomp : ((P.E.map (stripBaseEmb μ (n + 1))).comp
      (P.E.map (baseIncl (J := J) μ n))) a =
    P.E.map (stripBaseEmb μ (n + 1)) (P.E.map (baseIncl (J := J) μ n) a) := rfl
  exact hcomp.symm.trans (happ.symm.trans
    (congrArg (fun e => P.E.map e a) (baseIncl_push μ n)))

/-! ## Exhausting the extension -/

/-- A lift realized in an amalgam over `E(S)` is a lift over `E(I)`, once the amalgam
identifies the two copies of `E(I)`. -/
theorem infra_615_transport
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {I : Type u} [LinearOrder I] [Nonempty I]
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj I).carrier B.carrier) (hB : K.Mem B)
    (_hcard : Model.card B = μ)
    {S : Type u} [LinearOrder S] [Nonempty S]
    (e : I ↪o S) (_hS : #S = μ)
    {Q : Model K.τ}
    (gB : Language.Embedding K.τ B.carrier Q.carrier)
    (gS : Language.Embedding K.τ (P.E.obj S).carrier Q.carrier)
    (hQ : K.Mem Q) (hgB : K.Strong gB) (hcQ : Model.card Q = μ)
    (hagree : ∀ a, gB (f a) = gS (P.E.map e a))
    {α : Type u} (d : α → B.carrier)
    (z : α → (P.E.obj (S ⊕ₗ lvlOrder μ)).carrier)
    (hz : LiftsTuple P.E P.D hQ gS μ (sumLexEmbedLeftIncl S (lvlOrder μ))
      (fun i => gB (d i)) z) :
    LiftsTuple P.E P.D hB f μ (e.trans (sumLexEmbedLeftIncl S (lvlOrder μ))) d z := by
  intro β ρ hρinf hρμ p hj hBc hJc
  have hμel : μ ∈ P.eligible := hμ.1
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  have hL : ClosedLevel K P.E P.D P.g μ :=
    ClosedLevel.of_closurePoint P.tester hμel.1 hμel.2
  have hQc : P.D.t ρ ≤ Model.card Q := (hL.t_lt hρinf hρμ).le.trans hcQ.ge
  have h1 := hz ρ hρinf hρμ (fun b => P.E.map e (p b)) hj hQc hJc
  have hLft : (Sum.elim (fun i => gB (d i)) (fun b => gS (P.E.map e (p b)))) =
      fun t => gB ((Sum.elim d (fun b => f (p b))) t) := by
    funext t
    cases t with
    | inl i => rfl
    | inr b => exact (hagree (p b)).symm
  have hRgt : (Sum.elim z (fun b =>
        P.E.map (sumLexEmbedLeftIncl S (lvlOrder μ)) (P.E.map e (p b)))) =
      Sum.elim z (fun b =>
        P.E.map (e.trans (sumLexEmbedLeftIncl S (lvlOrder μ))) (p b)) := by
    funext t
    cases t with
    | inl i => rfl
    | inr b =>
        change P.E.map (sumLexEmbedLeftIncl S (lvlOrder μ)) (P.E.map e (p b)) =
          P.E.map (e.trans (sumLexEmbedLeftIncl S (lvlOrder μ))) (p b)
        rw [P.E.map_comp]
        rfl
  rw [hLft, hRgt] at h1
  exact P.D.trans hj hB hQ (P.hE _) hBc hQc hJc _ _ _
    (P.D.of_strong hj hB hQ hBc hQc (Sum.elim d (fun b => f (p b)))
      (fun t => gB ((Sum.elim d (fun b => f (p b))) t)) gB hρinf hgB
      fun _ => rfl) h1

/-- One inductive step: amalgamate the assigned segment with `B`, realize the next
enumeration in the following fiber, and keep the lift over the original base. -/
theorem infra_615_step
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {J : Type u} [LinearOrder J] [Nonempty J]
    (hJ : #J = μ)
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hcard : Model.card B = μ)
    (hL : ClosedLevel K P.E P.D P.g μ)
    {n : ℕ} {M M' : Model K.τ}
    (j : Language.Embedding K.τ M.carrier B.carrier) (_hj : K.Strong j)
    (hM : Model.card M < μ)
    (j' : Language.Embedding K.τ M'.carrier B.carrier) (hj' : K.Strong j')
    (hM' : Model.card M' < μ)
    (ι : M.carrier → M'.carrier) (hι : ∀ x, j' (ι x) = j x)
    (prev : Language.Embedding K.τ M.carrier
      (P.E.obj (StripBase (J := J) μ (n + 1))).carrier)
    (_hprev : K.Strong prev)
    (hlift : LiftsTuple P.E P.D hB f μ (baseIncl μ n) (fun x => j x) prev) :
    ∃ step : Language.Embedding K.τ M'.carrier
        (P.E.obj (StripBase (J := J) μ (n + 2))).carrier,
      K.Strong step ∧
      LiftsTuple P.E P.D hB f μ (baseIncl μ (n + 1)) (fun x => j' x) step ∧
      ∀ x, step (ι x) =
        P.E.map (sumLexEmbedLeftIncl (StripBase (J := J) μ (n + 1)) (lvlOrder μ))
          (prev x) := by
  have hμel : μ ∈ P.eligible := hμ.1
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  let σ : Cardinal.{u} := max (Model.card M) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσμ : σ < μ := max_lt hM (P.aleph0_lt hμel)
  obtain ⟨Q, gB, gS, hQ, hgB, hgS, hcQ, hbase, htup⟩ :=
    hL.exists_tuple_amalgam hσ hσμ (le_max_left _ _) (P.E.obj J) B
      (P.E.obj (StripBase (J := J) μ (n + 1))) f (P.E.map (baseIncl μ n))
      (fun x => j x) (fun x => prev x) (P.hE J) hB (P.hE _) hf (P.E.map_strong _)
      (P.card_obj_eq hμel J hJ) hcard
      (P.card_obj_eq hμel _ (stripBase_card (P.aleph0_le hμel) hJ (n + 1)))
      (fun {β} _hβ ρ hρinf hρμ p hj h₀ h₁ => hlift ρ hρinf hρμ p hj h₀ h₁)
  obtain ⟨z, hz⟩ := infra_615_realize_in_fiber P hμ
    (stripBase_card (P.aleph0_le hμel) hJ (n + 1)) gS hQ hgS hcQ
    (fun x => gB (j' x)) hM'
  have hzB := infra_615_transport P hμ f hB hcard (baseIncl μ n)
    (stripBase_card (P.aleph0_le hμel) hJ (n + 1)) gB gS hQ hgB hcQ hbase
    (fun x => j' x) z hz
  obtain ⟨step, hstep, hstepz⟩ := exists_strong_of_liftsTuple hL hcard (baseIncl μ (n + 1))
    (le_of_eq (P.card_obj_eq hμel _
      (stripBase_card (P.aleph0_le hμel) hJ (n + 2))).symm)
    j' hj' hM' hzB
  refine ⟨step, hstep, ?_, ?_⟩
  · intro β ρ hρinf hρμ p hj hBc hJc
    rw [show z = fun x => step x from funext fun x => (hstepz x).symm] at hzB
    exact hzB ρ hρinf hρμ p hj hBc hJc
  · intro x
    rw [hstepz]
    have hρinf : ℵ₀ ≤ Model.card M' ⊔ ℵ₀ := le_sup_right
    have hρμ : Model.card M' ⊔ ℵ₀ < μ := max_lt hM' (P.aleph0_lt hμel)
    have hjρ : #(M'.carrier ⊕ PUnit.{u + 1}) ≤ Model.card M' ⊔ ℵ₀ := by
      rw [mk_sum, lift_id, lift_id, mk_punit]
      exact add_le_of_le hρinf le_sup_left (one_le_aleph0.trans le_sup_right)
    have hQc : P.D.t (Model.card M' ⊔ ℵ₀) ≤ Model.card Q :=
      (hL.t_lt hρinf hρμ).le.trans hcQ.ge
    have hSc : P.D.t (Model.card M' ⊔ ℵ₀) ≤
        Model.card (P.E.obj (StripBase (J := J) μ (n + 2))) :=
      (hL.t_lt hρinf hρμ).le.trans
        (le_of_eq (P.card_obj_eq hμel _
          (stripBase_card (P.aleph0_le hμel) hJ (n + 2))).symm)
    have hsame := hz (Model.card M' ⊔ ℵ₀) hρinf hρμ (fun _ : PUnit.{u + 1} => prev x)
      hjρ hQc hSc
    have hxeq : gB (j' (ι x)) = gS (prev x) := (congrArg gB (hι x)).trans (htup x)
    exact (P.D.preserves_atomic hjρ hQ (P.hE _) hQc hSc _ _ hsame
      (Sum.inl (ι x)) (Sum.inr PUnit.unit)).mp hxeq

/-- **Infra `infra_615_exhaust_embed`.** Every same-level strong extension of `E(J)` embeds
strongly into `E(J ⊕ₗ H)` over the left inclusion. Countable strong tower, amalgamation with
the segment used so far, one fiber per stage, then a countable union of the strong copies. -/
theorem infra_615_exhaust_embed
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {J : Type u} [LinearOrder J] [Nonempty J]
    (hJ : #J = μ)
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hcard : Model.card B = μ) :
    ∃ g : Language.Embedding K.τ B.carrier
        (P.E.obj (FreshOrder J μ)).carrier,
      K.Strong g ∧ ∀ a, g (f a) =
        P.E.map (sumLexEmbedLeftIncl J (ℕ ×ₗ lvlOrder μ)) a := by
  classical
  have hμel : μ ∈ P.eligible := hμ.1
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  have hL : ClosedLevel K P.E P.D P.g μ :=
    ClosedLevel.of_closurePoint P.tester hμel.1 hμel.2
  obtain ⟨M, j, hj, hMc, hmono, hcov, _⟩ :=
    exists_strong_tower hB (P.aleph0_le hμel) hμel.1.working.countableCof (P.ls_lt hμel)
      hcard (fun e : PEmpty.{u + 1} => e.elim)
      (by rw [mk_pempty]; exact aleph0_pos.trans_le (P.aleph0_le hμel))
  choose ι hι using hmono
  obtain ⟨z0, hz0⟩ := infra_615_realize_in_fiber P hμ hJ f hB hf hcard
    (fun x => j 0 x) (hMc 0)
  obtain ⟨s0, hs0, hs0z⟩ := exists_strong_of_liftsTuple hL hcard (baseIncl (J := J) μ 0)
    (le_of_eq (P.card_obj_eq hμel _
      (stripBase_card (P.aleph0_le hμel) hJ 1)).symm)
    (j 0) (hj 0) (hMc 0) hz0
  have hlift0 : LiftsTuple P.E P.D hB f μ (baseIncl (J := J) μ 0) (fun x => j 0 x)
      (fun x => s0 x) := by
    rw [show z0 = fun x => s0 x from funext fun x => (hs0z x).symm] at hz0
    exact hz0
  have hstep : ∀ n (prev : Language.Embedding K.τ (M n).carrier
        (P.E.obj (StripBase (J := J) μ (n + 1))).carrier),
      K.Strong prev →
      LiftsTuple P.E P.D hB f μ (baseIncl (J := J) μ n) (fun x => j n x) prev →
      ∃ step : Language.Embedding K.τ (M (n + 1)).carrier
          (P.E.obj (StripBase (J := J) μ (n + 2))).carrier,
        K.Strong step ∧
        LiftsTuple P.E P.D hB f μ (baseIncl (J := J) μ (n + 1))
          (fun x => j (n + 1) x) step ∧
        ∀ x, step (ι n x) =
          P.E.map (sumLexEmbedLeftIncl (StripBase (J := J) μ (n + 1)) (lvlOrder μ))
            (prev x) :=
    fun n prev hp hl => infra_615_step P hμ hJ f hB hf hcard hL (j n) (hj n) (hMc n)
      (j (n + 1)) (hj (n + 1)) (hMc (n + 1)) (ι n) (hι n) prev hp hl
  let S : ∀ n, {s : Language.Embedding K.τ (M n).carrier
      (P.E.obj (StripBase (J := J) μ (n + 1))).carrier //
      K.Strong s ∧
        LiftsTuple P.E P.D hB f μ (baseIncl (J := J) μ n) (fun x => j n x) s} :=
    fun n => Nat.rec (motive := fun n => {s : Language.Embedding K.τ (M n).carrier
        (P.E.obj (StripBase (J := J) μ (n + 1))).carrier //
        K.Strong s ∧ LiftsTuple P.E P.D hB f μ (baseIncl (J := J) μ n)
          (fun x => j n x) s})
      ⟨s0, hs0, hlift0⟩
      (fun n P =>
        let e := hstep n P.1 P.2.1 P.2.2
        ⟨Classical.choose e, (Classical.choose_spec e).1, (Classical.choose_spec e).2.1⟩) n
  have hS : ∀ n x, (S (n + 1)).1 (ι n x) =
      P.E.map (sumLexEmbedLeftIncl (StripBase (J := J) μ (n + 1)) (lvlOrder μ))
        ((S n).1 x) :=
    fun n x => (Classical.choose_spec (hstep n (S n).1 (S n).2.1 (S n).2.2)).2.2 x
  let h : ∀ n, Language.Embedding K.τ (M n).carrier
      (P.E.obj (FreshOrder J μ)).carrier :=
    fun n => (P.E.map (stripBaseEmb μ (n + 1))).comp (S n).1
  have hh : ∀ n, K.Strong (h n) := fun n =>
    K.strong_trans _ _ (S n).2.1 (P.E.map_strong _)
  have hcoh : ∀ n x y, j (n + 1) y = j n x → (h (n + 1)) y = (h n) x := by
    intro n x y hxy
    have hy : y = ι n x := (j (n + 1)).injective (hxy.trans (hι n x).symm)
    rw [hy]
    change P.E.map (stripBaseEmb μ (n + 2)) ((S (n + 1)).1 (ι n x)) =
      P.E.map (stripBaseEmb μ (n + 1)) ((S n).1 x)
    rw [hS n x]
    exact infra_615_push_step P μ n ((S n).1 x)
  obtain ⟨F, hF, hFj⟩ := exists_strong_of_nat_exhaustion hB (P.hE (FreshOrder J μ)) M j hj
    (fun n x => ⟨ι n x, hι n x⟩) hcov h hh hcoh
  refine ⟨F, hF, fun a => ?_⟩
  obtain ⟨n, x, hx⟩ := hcov (f a)
  rw [← hx, hFj]
  have hfix : (S n).1 x = P.E.map (baseIncl (J := J) μ n) a := by
    have hρinf : ℵ₀ ≤ Model.card (M n) ⊔ ℵ₀ := le_sup_right
    have hρμ : Model.card (M n) ⊔ ℵ₀ < μ := max_lt (hMc n) (P.aleph0_lt hμel)
    have hjρ : #((M n).carrier ⊕ PUnit.{u + 1}) ≤ Model.card (M n) ⊔ ℵ₀ := by
      rw [mk_sum, lift_id, lift_id, mk_punit]
      exact add_le_of_le hρinf le_sup_left (one_le_aleph0.trans le_sup_right)
    have hBc : P.D.t (Model.card (M n) ⊔ ℵ₀) ≤ Model.card B :=
      (hL.t_lt hρinf hρμ).le.trans hcard.ge
    have hGc : P.D.t (Model.card (M n) ⊔ ℵ₀) ≤
        Model.card (P.E.obj (StripBase (J := J) μ (n + 1))) :=
      (hL.t_lt hρinf hρμ).le.trans
        (le_of_eq (P.card_obj_eq hμel _
          (stripBase_card (P.aleph0_le hμel) hJ (n + 1))).symm)
    have hsame := (S n).2.2 (Model.card (M n) ⊔ ℵ₀) hρinf hρμ
      (fun _ : PUnit.{u + 1} => a) hjρ hBc hGc
    exact (P.D.preserves_atomic hjρ hB (P.hE _) hBc hGc _ _ hsame
      (Sum.inl x) (Sum.inr PUnit.unit)).mp hx
  change P.E.map (stripBaseEmb μ (n + 1)) ((S n).1 x) =
    P.E.map (sumLexEmbedLeftIncl J (ℕ ×ₗ lvlOrder μ)) a
  rw [hfix]
  exact infra_615_push_base P μ n a


/-! ## Two-sided strip -/

/-- A lift along an arbitrary order embedding, not only a terminal sum. -/
theorem infra_615_transport_emb
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {I : Type u} [LinearOrder I] [Nonempty I]
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj I).carrier B.carrier) (hB : K.Mem B)
    (_hcard : Model.card B = μ)
    {S : Type u} [LinearOrder S] [Nonempty S]
    {Splus : Type u} [LinearOrder Splus] [Nonempty Splus]
    (e : I ↪o S) (eStep : S ↪o Splus)
    {Q : Model K.τ}
    (gB : Language.Embedding K.τ B.carrier Q.carrier)
    (gS : Language.Embedding K.τ (P.E.obj S).carrier Q.carrier)
    (hQ : K.Mem Q) (hgB : K.Strong gB) (hcQ : Model.card Q = μ)
    (hagree : ∀ a, gB (f a) = gS (P.E.map e a))
    {α : Type u} (d : α → B.carrier)
    (z : α → (P.E.obj Splus).carrier)
    (hz : LiftsTuple P.E P.D hQ gS μ eStep (fun i => gB (d i)) z) :
    LiftsTuple P.E P.D hB f μ (e.trans eStep) d z := by
  intro β ρ hρinf hρμ p hj hBc hJc
  have hμel : μ ∈ P.eligible := hμ.1
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  have hL : ClosedLevel K P.E P.D P.g μ :=
    ClosedLevel.of_closurePoint P.tester hμel.1 hμel.2
  have hQc : P.D.t ρ ≤ Model.card Q := (hL.t_lt hρinf hρμ).le.trans hcQ.ge
  have h1 := hz ρ hρinf hρμ (fun b => P.E.map e (p b)) hj hQc hJc
  have hLft : (Sum.elim (fun i => gB (d i)) (fun b => gS (P.E.map e (p b)))) =
      fun t => gB ((Sum.elim d (fun b => f (p b))) t) := by
    funext t
    cases t with
    | inl i => rfl
    | inr b => exact (hagree (p b)).symm
  have hRgt : (Sum.elim z (fun b => P.E.map eStep (P.E.map e (p b)))) =
      Sum.elim z (fun b => P.E.map (e.trans eStep) (p b)) := by
    funext t
    cases t with
    | inl i => rfl
    | inr b =>
      change P.E.map eStep (P.E.map e (p b)) = P.E.map (e.trans eStep) (p b)
      rw [P.E.map_comp]
      rfl
  rw [hLft, hRgt] at h1
  exact P.D.trans hj hB hQ (P.hE _) hBc hQc hJc _ _ _
    (P.D.of_strong hj hB hQ hBc hQc (Sum.elim d (fun b => f (p b)))
      (fun t => gB ((Sum.elim d (fun b => f (p b))) t)) gB hρinf hgB
      fun _ => rfl) h1

theorem eq_inlₗ {α β : Type u} {x : α ⊕ₗ β} {a : α} (h : ofLex x = Sum.inl a) :
    x = Sum.inlₗ a := by
  rw [← toLex_ofLex x]
  exact congrArg toLex h

theorem eq_inrₗ {α β : Type u} {x : α ⊕ₗ β} {b : β} (h : ofLex x = Sum.inr b) :
    x = Sum.inrₗ b := by
  rw [← toLex_ofLex x]
  exact congrArg toLex h

/-! ## Cut, left tower, right copy -/

section Geometry

variable {L R : Type u} [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R]

/-- Full enlargement: left copy, every fiber, right copy. -/
abbrev MTop (μ : Cardinal.{u}) :=
  L ⊕ₗ ((ℕ ×ₗ lvlOrder μ) ⊕ₗ R)

/-- Read `L ⊕ₗ R` in the full enlargement: left stays left of the strip, right stays right. -/
def baseIntoFun (μ : Cardinal.{u}) : (L ⊕ₗ R) → MTop (L := L) (R := R) μ
  | x =>
    match ofLex x with
    | Sum.inl l => Sum.inlₗ l
    | Sum.inr r => Sum.inrₗ (Sum.inrₗ r)

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
@[simp] theorem baseIntoFun_inl (μ : Cardinal.{u}) (l : L) :
    baseIntoFun (L := L) (R := R) μ (Sum.inlₗ l) = Sum.inlₗ l := rfl

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
@[simp] theorem baseIntoFun_inr (μ : Cardinal.{u}) (r : R) :
    baseIntoFun (L := L) (R := R) μ (Sum.inrₗ r) = Sum.inrₗ (Sum.inrₗ r) := rfl

/-- Embed the base's left and right parts around the middle strip. -/
noncomputable def baseInto (μ : Cardinal.{u}) : (L ⊕ₗ R) ↪o MTop (L := L) (R := R) μ :=
  OrderEmbedding.ofStrictMono (baseIntoFun (L := L) (R := R) μ) (by
    intro x y hxy
    cases hx : ofLex x with
    | inl xl =>
      cases hy : ofLex y with
      | inl yl =>
        have hx' := eq_inlₗ hx
        have hy' := eq_inlₗ hy
        have hlt : xl < yl := by
          rw [hx', hy'] at hxy
          exact (Sum.Lex.inl_lt_inl_iff).mp hxy
        rw [hx', hy', baseIntoFun_inl, baseIntoFun_inl]
        exact (Sum.Lex.inl_lt_inl_iff).mpr hlt
      | inr yr =>
        rw [eq_inlₗ hx, eq_inrₗ hy, baseIntoFun_inl, baseIntoFun_inr]
        exact Sum.Lex.inl_lt_inr _ _
    | inr xr =>
      cases hy : ofLex y with
      | inl yl =>
        exfalso
        rw [eq_inrₗ hx, eq_inlₗ hy] at hxy
        exact Sum.Lex.not_inr_le_inl hxy.le
      | inr yr =>
        have hlt : xr < yr := by
          rw [eq_inrₗ hx, eq_inrₗ hy] at hxy
          exact (Sum.Lex.inr_lt_inr_iff).mp hxy
        rw [eq_inrₗ hx, eq_inrₗ hy, baseIntoFun_inr, baseIntoFun_inr]
        exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inr_lt_inr_iff).mpr hlt))

omit [Nonempty L] [Nonempty R] in
@[simp] theorem baseInto_apply (μ : Cardinal.{u}) (x : L ⊕ₗ R) :
    baseInto (L := L) (R := R) μ x = baseIntoFun (L := L) (R := R) μ x := rfl

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
theorem sum_card_lr {μ : Cardinal.{u}} (h0 : #(L ⊕ₗ R) = μ) : #L + #R = μ := by
  rw [← h0]
  change #L + #R = #(L ⊕ R)
  rw [mk_sum, lift_id, lift_id]

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
theorem mtop_card {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (h0 : #(L ⊕ₗ R) = μ) :
    #(MTop (L := L) (R := R) μ) = μ := by
  have hLR := sum_card_lr h0
  have hH : #(ℕ × lvlOrder μ) = μ := by
    rw [mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, mk_lvlOrder hμ]
    simp only [Cardinal.lift_id']
    exact mul_eq_right hμ hμ aleph0_ne_zero
  change #(L ⊕ ((ℕ × lvlOrder μ) ⊕ R)) = μ
  rw [mk_sum, mk_sum, lift_id, lift_id, lift_id, lift_id, hH, add_comm μ #R,
    ← add_assoc, hLR, add_eq_self hμ]

/-- The positions assigned to the inserted middle strip. -/
def midStrip (μ : Cardinal.{u}) : Set (MTop (L := L) (R := R) μ) :=
  Set.range (fun h : ℕ ×ₗ lvlOrder μ => Sum.inrₗ (Sum.inlₗ h))

/-- The positions assigned to the indicated level of the middle strip. -/
def midV (μ : Cardinal.{u}) (n : ℕ) : Set (MTop (L := L) (R := R) μ) :=
  Set.range (fun a : lvlOrder μ => Sum.inrₗ (Sum.inlₗ (toLex (n, a))))

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
theorem midV_subset (μ : Cardinal.{u}) (n : ℕ) :
    midV (L := L) (R := R) μ n ⊆ midStrip (L := L) (R := R) μ := by
  rintro _ ⟨a, rfl⟩
  exact ⟨toLex (n, a), rfl⟩

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
theorem midV_card {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (n : ℕ) :
    #(midV (L := L) (R := R) μ n) = μ := by
  let f : lvlOrder μ → MTop (L := L) (R := R) μ :=
    fun a => Sum.inrₗ (Sum.inlₗ (toLex (n, a)))
  have hinj : Injective f := by
    intro a b h
    have h1 : Sum.inlₗ (toLex (n, a)) = Sum.inlₗ (toLex (n, b)) :=
      Sum.inr_injective (congrArg ofLex h)
    have h2 : toLex (n, a) = toLex (n, b) := Sum.inl_injective (congrArg ofLex h1)
    exact (Prod.ext_iff.mp (congrArg ofLex h2)).2
  rw [show midV (L := L) (R := R) μ n = Set.range f from rfl, mk_range_eq f hinj, mk_lvlOrder hμ]

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
theorem midStrip_card {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    #(midStrip (L := L) (R := R) μ) = μ := by
  let f : (ℕ ×ₗ lvlOrder μ) → MTop (L := L) (R := R) μ := fun h => Sum.inrₗ (Sum.inlₗ h)
  have hinj : Injective f := by
    intro a b h
    have h1 : Sum.inlₗ a = Sum.inlₗ b := Sum.inr_injective (congrArg ofLex h)
    exact Sum.inl_injective (congrArg ofLex h1)
  rw [show midStrip (L := L) (R := R) μ = Set.range f from rfl, mk_range_eq f hinj]
  exact freshOrder_card hμ

theorem lexNat_between {ν : Cardinal.{u}} {n : ℕ} {a b : lvlOrder ν} {p : ℕ ×ₗ lvlOrder ν}
    (h1 : toLex (n, a) ≤ p) (h2 : p ≤ toLex (n, b)) : ∃ c, p = toLex (n, c) := by
  have hk1 := Prod.Lex.toLex_le_toLex.mp
    (show toLex (n, a) ≤ toLex (ofLex p) by simpa [toLex_ofLex] using h1)
  have hk2 := Prod.Lex.toLex_le_toLex.mp
    (show toLex (ofLex p) ≤ toLex (n, b) by simpa [toLex_ofLex] using h2)
  rcases hk1 with hlt | ⟨hk, _⟩
  · rcases hk2 with hlt' | ⟨hk', _⟩
    · exact (lt_asymm hlt hlt').elim
    · exact (lt_irrefl _ (by rwa [← hk'] at hlt)).elim
  · refine ⟨(ofLex p).2, ?_⟩
    rw [← toLex_ofLex p]
    exact congrArg toLex (Prod.ext (by simpa using hk.symm) rfl)

omit [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R] in
theorem midV_disjoint (μ : Cardinal.{u}) :
    Pairwise (Function.onFun Disjoint (midV (L := L) (R := R) μ)) := by
  intro m n hmn
  change Disjoint (midV (L := L) (R := R) μ m) (midV (L := L) (R := R) μ n)
  rw [Set.disjoint_left]
  intro x hm hn
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  have hpair : toLex (m, a) = toLex (n, b) := by
    have h := ha.trans hb.symm
    have h1 : Sum.inlₗ (toLex (m, a)) = Sum.inlₗ (toLex (n, b)) :=
      Sum.inr_injective (congrArg ofLex h)
    exact Sum.inl_injective (congrArg ofLex h1)
  exact hmn (congrArg Prod.fst (congrArg ofLex hpair))

omit [Nonempty L] [Nonempty R] in
theorem midV_convex (μ : Cardinal.{u}) (n : ℕ) :
    IsConvexRegion (midV (L := L) (R := R) μ n) := by
  intro x hx y hy z hxz hzy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  cases hz : ofLex z with
  | inl l =>
    exfalso
    rw [eq_inlₗ hz] at hxz
    exact Sum.Lex.not_inr_le_inl hxz
  | inr p =>
    cases hp : ofLex p with
    | inr r =>
      exfalso
      have hz' : z = Sum.inrₗ (Sum.inrₗ r) := by rw [eq_inrₗ hz, eq_inrₗ hp]
      rw [hz'] at hzy
      exact Sum.Lex.not_inr_le_inl ((Sum.Lex.inr_le_inr_iff).mp hzy)
    | inl q =>
      have hz' : z = Sum.inrₗ (Sum.inlₗ q) := by rw [eq_inrₗ hz, eq_inlₗ hp]
      rw [hz'] at hxz hzy
      have h1 : toLex (n, a) ≤ q :=
        (Sum.Lex.inl_le_inl_iff).mp ((Sum.Lex.inr_le_inr_iff).mp hxz)
      have h2 : q ≤ toLex (n, b) :=
        (Sum.Lex.inl_le_inl_iff).mp ((Sum.Lex.inr_le_inr_iff).mp hzy)
      obtain ⟨c, hc⟩ := lexNat_between h1 h2
      exact ⟨c, by rw [hz', hc]⟩

omit [Nonempty L] [Nonempty R] in
theorem midStrip_convex (μ : Cardinal.{u}) :
    IsConvexRegion (midStrip (L := L) (R := R) μ) := by
  intro x hx y hy z hxz hzy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  cases hz : ofLex z with
  | inl l =>
    exfalso
    rw [eq_inlₗ hz] at hxz
    exact Sum.Lex.not_inr_le_inl hxz
  | inr w =>
    cases hw : ofLex w with
    | inr r =>
      exfalso
      have hz' : z = Sum.inrₗ (Sum.inrₗ r) := by rw [eq_inrₗ hz, eq_inrₗ hw]
      rw [hz'] at hzy
      exact Sum.Lex.not_inr_le_inl ((Sum.Lex.inr_le_inr_iff).mp hzy)
    | inl h =>
      exact ⟨h, by rw [eq_inrₗ hz, eq_inlₗ hw]⟩

end Geometry

/-! ## The cut of an arbitrary order -/

end
end AEC
