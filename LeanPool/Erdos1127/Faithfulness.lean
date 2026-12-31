/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Geometry
public import LeanPool.Erdos1127.Syntax
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.Algebra.Order.CompleteField

/-!
# Soundness of `ZFC` in `ZFSet` and Exact Faithfulness of `chSentence` & `erdos1127Sentence`

Equips Mathlib's `ZFSet.{u}` with the canonical `ZFCLanguage`-structure `(· ∈ ·)` and proves:

1. `zfSet_models_ZFC`: `ZFSet.{u} ⊨ ZFC`, giving unconditional `ZFC_consistent` and
   `exists_countable_ZFC_model`.
2. Full realization equivalences in `ZFSet.{u}` for all set-theoretic predicates defined in
   `Erdos1127.Syntax`.
3. `CH_sentence_faithful`: `(ZFSet.{0} ⊨ chSentence) ↔ ContinuumHypothesis`.
4. `erdos1127_sentence_faithful`: `(ZFSet.{0} ⊨ erdos1127Sentence) ↔ Erdos1127Statement`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Cardinal Ordinal FirstOrder BigOperators

universe u

namespace Erdos1127
namespace ZFCLanguage

/-! ### 1. Canonical `ZFCLanguage`-Structure on `ZFSet` -/

/-- Canonical `ZFCLanguage`-structure on Mathlib's `ZFSet.{u}` interpreting `∈ₘ` as `ZFSet`'s
  membership. -/
instance zfSetStructure : ZFCLanguage.Structure ZFSet.{u} where
  funMap := fun f => PEmpty.elim f
  RelMap := fun {n} r xs =>
    match n, r with
    | 2, PUnit.unit => xs 0 ∈ xs 1

@[simp]
lemma zfSet_mem_iff (x y : ZFSet.{u}) : (x ∈ₘ y) ↔ x ∈ y := Iff.rfl

private lemma zfSet_mk_func_mem (F : ZFSet.{u}) (i : F.out.Type) :
    ZFSet.mk (F.out.Func i) ∈ F := by
  have h : ZFSet.mk (F.out.Func i) ∈ ZFSet.mk F.out :=
    ZFSet.mk_mem_iff.mpr ⟨i, PSet.Equiv.refl _⟩
  rwa [ZFSet.mk_out] at h

/-- Construct the graph of any Lean function `g : X → Y` on `ZFSet` elements as a `ZFSet`. -/
private noncomputable def zfGraph {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.{u} :=
  ZFSet.range fun i : X.out.Type =>
    ZFSet.pair (ZFSet.mk (X.out.Func i)) (g ⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩).val

private lemma mem_zfGraph_iff {X Y : ZFSet.{u}} (g : X → Y) (p : ZFSet.{u}) :
    p ∈ zfGraph g ↔ ∃ x : X, p = ZFSet.pair x.val (g x).val := by
  simp only [zfGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    have hx' := hx
    rw [← ZFSet.mk_out X, ← ZFSet.mk_out x, ZFSet.mk_mem_iff] at hx'
    rcases hx' with ⟨i, hi⟩
    have heq : ZFSet.mk (X.out.Func i) = x := by
      rw [← ZFSet.mk_out x]
      exact ZFSet.sound hi.symm
    refine ⟨i, ?_⟩
    have hsub : (⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩ : X) = ⟨x, hx⟩ :=
      Subtype.ext heq
    rw [hsub]
    exact congrArg (fun a => ZFSet.pair a _) heq

private lemma zfGraph_isFunc {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.IsFunc X Y (zfGraph g) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases (mem_zfGraph_iff g p).mp hp with ⟨x, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨x.property, (g x).property⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).val, (mem_zfGraph_iff g _).mpr ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    intro y hy
    rcases (mem_zfGraph_iff g _).mp hy with ⟨x', hx'⟩
    have hx_eq : x = x'.val := (ZFSet.pair_inj.mp hx').1
    have hy_eq : y = (g x').val := (ZFSet.pair_inj.mp hx').2
    have hsub : x' = ⟨x, hx⟩ := Subtype.ext hx_eq.symm
    rw [hy_eq, hsub]

/-- Extract the underlying Lean function `X → Y` from a `ZFSet` function `f`. -/
noncomputable def zfToFun {X Y f : ZFSet.{u}} (hf : ZFSet.IsFunc X Y f) : X → Y :=
  fun x =>
    have hex : ∃ y, ZFSet.pair x.val y ∈ f := (hf.2 x.val x.property).exists
    let y := Classical.choose hex
    have hyf : ZFSet.pair x.val y ∈ f := Classical.choose_spec hex
    have hyY : y ∈ Y := (ZFSet.pair_mem_prod.mp (hf.1 hyf)).2
    ⟨y, hyY⟩

private lemma pair_mem_iff_zfToFun {X Y f : ZFSet.{u}} (hf : ZFSet.IsFunc X Y f)
    (x : X) (y : ZFSet.{u}) :
    ZFSet.pair x.val y ∈ f ↔ y = (zfToFun hf x).val := by
  have hspec : ZFSet.pair x.val (zfToFun hf x).val ∈ f :=
    Classical.choose_spec (hf.2 x.val x.property).exists
  constructor
  · intro h
    exact (hf.2 x.val x.property).unique h hspec
  · rintro rfl
    exact hspec

/-- Subsets of `X : ZFSet.{u}` correspond bijectively to elements of `ZFSet.powerset X`. -/
private noncomputable def zfOfSet {X : ZFSet.{u}} (S : Set X) : ZFSet.{u} :=
  X.sep fun x => ∃ hx : x ∈ X, ⟨x, hx⟩ ∈ S

private lemma mem_zfOfSet_iff {X : ZFSet.{u}} (S : Set X) (x : ZFSet.{u}) :
    x ∈ zfOfSet S ↔ ∃ hx : x ∈ X, ⟨x, hx⟩ ∈ S := by
  simp only [zfOfSet, ZFSet.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private lemma zfOfSet_subset {X : ZFSet.{u}} (S : Set X) : zfOfSet S ⊆ X :=
  fun _ hx => (mem_zfOfSet_iff S _).mp hx |>.1

/-- Convert `x : ZFSet.{u}` to a `Type u` via `Shrink x`. -/
private lemma card_le_iff_exists_inj {X Y : ZFSet.{u}} :
    X.card ≤ Y.card ↔ ∃ g : X → Y, Function.Injective g := by
  constructor
  · intro h
    have h' : #(Shrink.{u} X) ≤ #(Shrink.{u} Y) := h
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h'
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact ⟨fun x => eY.symm (f (eX x)),
      eY.symm.injective.comp (f.injective.comp eX.injective)⟩
  · rintro ⟨g, hg⟩
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact Cardinal.mk_le_of_injective (eY.injective.comp (hg.comp eX.symm.injective))

private lemma card_eq_iff_exists_bij {X Y : ZFSet.{u}} :
    X.card = Y.card ↔ ∃ g : X → Y, Function.Bijective g := by
  constructor
  · intro h
    have h' : #(Shrink.{u} X) = #(Shrink.{u} Y) := h
    obtain ⟨f⟩ := Cardinal.eq.mp h'
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    let e : X ≃ Y := eX.trans (f.trans eY.symm)
    exact ⟨e, e.bijective⟩
  · rintro ⟨g, hg⟩
    let e : X ≃ Y := Equiv.ofBijective g hg
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact Cardinal.mk_congr (eX.symm.trans (e.trans eY))

/-! ### 2. Realization of Set-Theoretic Predicates in `ZFSet` -/

lemma zfSet_opair_iff (p a b : ZFSet.{u}) :
    (∃ s₁ s₂ : ZFSet.{u},
      (∀ z, z ∈ s₁ ↔ z = a) ∧
      (∀ z, z ∈ s₂ ↔ z = a ∨ z = b) ∧
      (∀ z, z ∈ p ↔ z = s₁ ∨ z = s₂)) ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s₁, s₂, h₁, h₂, h₃⟩
    have hs₁ : s₁ = ({a} : ZFSet.{u}) := by ext z; simp [h₁]
    have hs₂ : s₂ = ({a, b} : ZFSet.{u}) := by ext z; simp [h₂]
    subst hs₁ hs₂
    ext z
    simp [ZFSet.pair, h₃]
  · rintro rfl
    refine ⟨{a}, {a, b}, ?_, ?_, ?_⟩
    · intro z; simp
    · intro z; simp
    · intro z; simp [ZFSet.pair]

lemma zfSet_realize_opairF {n : ℕ} (p a b : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (opairF p a b).Realize v xs ↔ xs p = ZFSet.pair (xs a) (xs b) := by
  simpa using zfSet_opair_iff (xs p) (xs a) (xs b)

lemma zfSet_realize_memOpairF {n : ℕ} (r a b : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (memOpairF r a b).Realize v xs ↔ ZFSet.pair (xs a) (xs b) ∈ xs r := by
  simp only [realize_memOpairF, zfSet_mem_iff, zfSet_opair_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro h; exact ⟨ZFSet.pair (xs a) (xs b), h, rfl⟩

@[simp]
lemma zfSet_realize_isFuncF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFuncF f X Y).Realize v xs ↔ ZFSet.IsFunc (xs X) (xs Y) (xs f) := by
  simp only [isFuncF, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, zfSet_realize_opairF,
    zfSet_realize_memOpairF, realize_eqF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc, ZFSet.IsFunc, ZFSet.subset_def, ZFSet.mem_prod]
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx => ?_⟩
    obtain ⟨y, _, hxy, huniq⟩ := htot x hx
    exact ⟨y, hxy, fun y' hy' => huniq y' hy'⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx => ?_⟩
    obtain ⟨y, hxy, huniq⟩ := htot x hx
    obtain ⟨_, _, b, hbY, heq⟩ := hsub (ZFSet.pair x y) hxy
    have hby : b = y := (ZFSet.pair_inj.mp heq).2.symm
    exact ⟨y, hby ▸ hbY, hxy, fun y' hxy' => huniq y' hxy'⟩

@[simp]
lemma zfSet_realize_isInjF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInjF f X Y).Realize v xs ↔
      ZFSet.IsFunc (xs X) (xs Y) (xs f) ∧
      ∀ x₁ ∈ xs X, ∀ x₂ ∈ xs X, ∀ y ∈ xs Y,
        ZFSet.pair x₁ y ∈ xs f → ZFSet.pair x₂ y ∈ xs f → x₁ = x₂ := by
  simp only [isInjF, BoundedFormula.realize_inf, zfSet_realize_isFuncF, realize_ballF,
    BoundedFormula.realize_imp, zfSet_realize_memOpairF, realize_eqF, zfSet_mem_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hf, hinj⟩
    exact ⟨hf, fun x₁ hx₁ x₂ hx₂ y hy h₁ h₂ => hinj x₁ hx₁ x₂ hx₂ y hy ⟨h₁, h₂⟩⟩
  · rintro ⟨hf, hinj⟩
    exact ⟨hf, fun x₁ hx₁ x₂ hx₂ y hy ⟨h₁, h₂⟩ => hinj x₁ hx₁ x₂ hx₂ y hy h₁ h₂⟩

@[simp]
lemma zfSet_realize_isBijF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isBijF f X Y).Realize v xs ↔
      ZFSet.IsFunc (xs X) (xs Y) (xs f) ∧
      (∀ x₁ ∈ xs X, ∀ x₂ ∈ xs X, ∀ y ∈ xs Y,
        ZFSet.pair x₁ y ∈ xs f → ZFSet.pair x₂ y ∈ xs f → x₁ = x₂) ∧
      (∀ y ∈ xs Y, ∃ x ∈ xs X, ZFSet.pair x y ∈ xs f) := by
  simp only [isBijF, BoundedFormula.realize_inf, zfSet_realize_isInjF, realize_ballF,
    realize_bexF, zfSet_realize_memOpairF, zfSet_mem_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  tauto

@[simp]
lemma zfSet_realize_cardLeF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardLeF X Y).Realize v xs ↔ (xs X).card ≤ (xs Y).card := by
  simp only [cardLeF, BoundedFormula.realize_ex, zfSet_realize_isInjF, z0,
    Fin.snoc_last, Fin.snoc_castSucc, card_le_iff_exists_inj]
  constructor
  · rintro ⟨f, hfn, hinj⟩
    refine ⟨zfToFun hfn, fun x₁ x₂ heq => Subtype.ext ?_⟩
    have h₁ : ZFSet.pair x₁.val (zfToFun hfn x₁).val ∈ f :=
      (pair_mem_iff_zfToFun hfn x₁ _).mpr rfl
    have h₂ : ZFSet.pair x₂.val (zfToFun hfn x₁).val ∈ f := by
      rw [heq]; exact (pair_mem_iff_zfToFun hfn x₂ _).mpr rfl
    exact hinj x₁.val x₁.property x₂.val x₂.property
      (zfToFun hfn x₁).val (zfToFun hfn x₁).property h₁ h₂
  · rintro ⟨g, hg⟩
    refine ⟨zfGraph g, zfGraph_isFunc g, fun x₁ hx₁ x₂ hx₂ y _ h₁ h₂ => ?_⟩
    rcases (mem_zfGraph_iff g _).mp h₁ with ⟨a₁, ha₁⟩
    rcases (mem_zfGraph_iff g _).mp h₂ with ⟨a₂, ha₂⟩
    have hx₁_eq : x₁ = a₁.val := (ZFSet.pair_inj.mp ha₁).1
    have hy₁_eq : y = (g a₁).val := (ZFSet.pair_inj.mp ha₁).2
    have hx₂_eq : x₂ = a₂.val := (ZFSet.pair_inj.mp ha₂).1
    have hy₂_eq : y = (g a₂).val := (ZFSet.pair_inj.mp ha₂).2
    have hga : g a₁ = g a₂ := Subtype.ext (hy₁_eq.symm.trans hy₂_eq)
    rw [hx₁_eq, hx₂_eq, hg hga]

@[simp]
lemma zfSet_realize_cardEqF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardEqF X Y).Realize v xs ↔ (xs X).card = (xs Y).card := by
  simp only [cardEqF, BoundedFormula.realize_ex, zfSet_realize_isBijF, z0,
    Fin.snoc_last, Fin.snoc_castSucc, card_eq_iff_exists_bij]
  constructor
  · rintro ⟨f, hfn, hinj, hsurj⟩
    refine ⟨zfToFun hfn, fun x₁ x₂ heq => Subtype.ext ?_, fun y => ?_⟩
    · have h₁ : ZFSet.pair x₁.val (zfToFun hfn x₁).val ∈ f :=
        (pair_mem_iff_zfToFun hfn x₁ _).mpr rfl
      have h₂ : ZFSet.pair x₂.val (zfToFun hfn x₁).val ∈ f := by
        rw [heq]; exact (pair_mem_iff_zfToFun hfn x₂ _).mpr rfl
      exact hinj x₁.val x₁.property x₂.val x₂.property
        (zfToFun hfn x₁).val (zfToFun hfn x₁).property h₁ h₂
    · obtain ⟨x, hxX, hxy⟩ := hsurj y.val y.property
      exact ⟨⟨x, hxX⟩, Subtype.ext ((pair_mem_iff_zfToFun hfn ⟨x, hxX⟩ y.val).mp hxy).symm⟩
  · rintro ⟨g, hinj, hsurj⟩
    refine ⟨zfGraph g, zfGraph_isFunc g, fun x₁ _ x₂ _ y _ h₁ h₂ => ?_, fun y hyY => ?_⟩
    · rcases (mem_zfGraph_iff g _).mp h₁ with ⟨a₁, ha₁⟩
      rcases (mem_zfGraph_iff g _).mp h₂ with ⟨a₂, ha₂⟩
      have hga : g a₁ = g a₂ :=
        Subtype.ext ((ZFSet.pair_inj.mp ha₁).2.symm.trans (ZFSet.pair_inj.mp ha₂).2)
      rw [(ZFSet.pair_inj.mp ha₁).1, (ZFSet.pair_inj.mp ha₂).1, hinj hga]
    · obtain ⟨x, hx⟩ := hsurj ⟨y, hyY⟩
      exact ⟨x.val, x.property, (mem_zfGraph_iff g _).mpr ⟨x, by rw [congrArg Subtype.val hx]⟩⟩

@[simp]
lemma zfSet_realize_cardLtF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardLtF X Y).Realize v xs ↔ (xs X).card < (xs Y).card := by
  simp [cardLtF, lt_iff_le_and_ne]

@[simp]
lemma zfSet_realize_isTransitiveF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isTransitiveF x).Realize v xs ↔ (xs x).IsTransitive := by
  simp [isTransitiveF, ZFSet.IsTransitive, ZFSet.subset_def]

@[simp]
lemma zfSet_realize_isOrdinalF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isOrdinalF x).Realize v xs ↔ (xs x).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_trichotomous]
  simp only [isOrdinalF, BoundedFormula.realize_inf, zfSet_realize_isTransitiveF,
    realize_ballF, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, realize_memF, realize_eqF, zfSet_mem_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨htrans, _⟩, _⟩, htrich⟩
    refine ⟨htrans, Std.trichotomous_of_rel_or_eq_or_rel_swap (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rcases htrich a ha b hb with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h))⟩
  · rintro ⟨htrans, htrich⟩
    have hord : (xs x).IsOrdinal := ZFSet.isOrdinal_iff_trichotomous.mpr ⟨htrans, htrich⟩
    refine ⟨⟨⟨htrans, fun a _ => ZFSet.mem_irrefl a⟩,
      fun a _ b _ c hc ⟨hab, hbc⟩ => (hord.mem hc).mem_trans hab hbc⟩, fun a ha b hb => ?_⟩
    rcases ZFSet.IsOrdinal.mem_trichotomous (hord.mem ha) (hord.mem hb) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

@[simp]
lemma zfSet_realize_isLimitOrdF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isLimitOrdF x).Realize v xs ↔ (xs x).IsOrdinal ∧ Order.IsSuccLimit (xs x).rank := by
  simp only [isLimitOrdF, BoundedFormula.realize_inf, zfSet_realize_isOrdinalF,
    BoundedFormula.realize_ex, realize_ballF, realize_bexF, realize_memF, zfSet_mem_iff,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hord, ⟨a, ha⟩⟩, hopen⟩
    refine ⟨hord, ⟨?_, ?_⟩⟩
    · rw [isMin_iff_eq_bot, Ordinal.bot_eq_zero]
      intro h0
      have hxe : xs x = ∅ := by
        rw [← hord.toZFSet_rank_eq, h0, Ordinal.toZFSet_zero]
      rw [hxe] at ha
      exact ZFSet.notMem_empty a ha
    · intro b hb
      have hb_lt : b < (xs x).rank := lt_of_le_of_ne hb.le hb.ne
      have hb_mem : b.toZFSet ∈ xs x := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb_lt
      obtain ⟨c, hc, hbc⟩ := hopen b.toZFSet hb_mem
      have hc_ord : c.IsOrdinal := hord.mem hc
      have hlt₁ : b < c.rank := by
        rw [← Ordinal.rank_toZFSet b]
        exact (ZFSet.IsOrdinal.rank_lt_iff_mem (ZFSet.isOrdinal_toZFSet b) hc_ord).mpr hbc
      have hlt₂ : c.rank < (xs x).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem hc_ord hord).mpr hc
      exact not_lt_of_ge (hb.le_of_lt hlt₂) hlt₁
  · rintro ⟨hord, hlim⟩
    have hpos : 0 < (xs x).rank := by
      have hne : (xs x).rank ≠ 0 := by
        intro h0
        exact hlim.not_isMin (h0 ▸ isMin_bot)
      exact pos_iff_ne_zero.mpr hne
    refine ⟨⟨hord, ⟨(0 : Ordinal.{u}).toZFSet, ?_⟩⟩, ?_⟩
    · rw [← hord.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hpos
    · intro a ha
      have ha_ord : a.IsOrdinal := hord.mem ha
      have ha_lt : a.rank < (xs x).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord hord).mpr ha
      have hsucc_lt : a.rank + 1 < (xs x).rank := hlim.succ_lt ha_lt
      refine ⟨(a.rank + 1).toZFSet, ?_, ?_⟩
      · rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hsucc_lt
      · have hlt_a : a.rank < a.rank + 1 := Order.lt_succ a.rank
        have hmem_a : a.rank.toZFSet ∈ (a.rank + 1).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt_a
        rwa [ha_ord.toZFSet_rank_eq] at hmem_a

@[simp]
lemma zfSet_realize_isOmegaF {n : ℕ} (w : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isOmegaF w).Realize v xs ↔ xs w = (ω : Ordinal.{u}).toZFSet := by
  simp only [isOmegaF, BoundedFormula.realize_inf, zfSet_realize_isLimitOrdF, realize_ballF,
    BoundedFormula.realize_not, zfSet_mem_iff, z0, Fin.snoc_last]
  constructor
  · rintro ⟨⟨hord, hlim⟩, hmin⟩
    rw [← hord.toZFSet_rank_eq]
    congr 1
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hmem : (ω : Ordinal.{u}).toZFSet ∈ xs w := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      exact hmin _ hmem ⟨ZFSet.isOrdinal_toZFSet ω, by
        rw [Ordinal.rank_toZFSet]; exact Ordinal.isSuccLimit_omega0⟩
    · exact Ordinal.omega0_le_of_isSuccLimit hlim
  · intro hw
    rw [hw]
    refine ⟨⟨ZFSet.isOrdinal_toZFSet ω, by
      rw [Ordinal.rank_toZFSet]; exact Ordinal.isSuccLimit_omega0⟩, ?_⟩
    intro a ha ⟨ha_ord, ha_lim⟩
    have hlt : a.rank < ω := by
      rw [← Ordinal.rank_toZFSet (ω : Ordinal.{u})]
      exact (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord (ZFSet.isOrdinal_toZFSet ω)).mpr ha
    exact not_le_of_gt hlt (Ordinal.omega0_le_of_isSuccLimit ha_lim)

@[simp]
lemma zfSet_realize_isFiniteF {n : ℕ} (A : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFiniteF A).Realize v xs ↔ (xs A).card < ℵ₀ := by
  simp only [isFiniteF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_isOmegaF, realize_bexF, zfSet_realize_cardEqF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨_, rfl, k, hk, hcard⟩
    rw [Ordinal.mem_toZFSet_iff] at hk
    rcases hk with ⟨a, ha, rfl⟩
    rw [hcard, Ordinal.card_toZFSet]
    exact Ordinal.card_lt_aleph0.mpr ha
  · intro hlt
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
    refine ⟨(ω : Ordinal.{u}).toZFSet, rfl, (m : Ordinal.{u}).toZFSet, ?_, ?_⟩
    · rw [Ordinal.toZFSet_mem_toZFSet_iff]
      exact Ordinal.natCast_lt_omega0 m
    · rw [hm, Ordinal.card_toZFSet, Ordinal.card_nat]

@[simp]
lemma zfSet_realize_isInfiniteF {n : ℕ} (Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInfiniteF Y).Realize v xs ↔ ℵ₀ ≤ (xs Y).card := by
  simp [isInfiniteF]

@[simp]
lemma zfSet_realize_isCardinalF {n : ℕ} (k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isCardinalF k).Realize v xs ↔ (xs k).IsOrdinal ∧ (xs k).rank.IsInitial := by
  simp only [isCardinalF, BoundedFormula.realize_inf, zfSet_realize_isOrdinalF,
    realize_ballF, BoundedFormula.realize_not, zfSet_realize_cardEqF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hord, hinit⟩
    refine ⟨hord, ?_⟩
    rw [Ordinal.IsInitial]
    apply le_antisymm (Cardinal.ord_card_le _)
    by_contra hlt
    push Not at hlt
    have hmem : (xs k).rank.card.ord.toZFSet ∈ xs k := by
      have h1 : (xs k).rank.card.ord.toZFSet ∈ (xs k).rank.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      rwa [hord.toZFSet_rank_eq] at h1
    apply hinit _ hmem
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
    have h2 : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    exact h2.symm
  · rintro ⟨hord, hinit⟩
    refine ⟨hord, fun a ha hcard => ?_⟩
    have ha_ord : a.IsOrdinal := hord.mem ha
    have hlt : a.rank < (xs k).rank :=
      (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord hord).mpr ha
    have hcard_a : a.card = a.rank.card := by
      conv_lhs => rw [← ha_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hcard_k : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hc_eq : a.rank.card = (xs k).rank.card := by rw [← hcard_a, hcard, hcard_k]
    have hle : (xs k).rank ≤ a.rank := by
      rw [← hinit.ord_card, ← hc_eq]
      exact Cardinal.ord_card_le a.rank
    exact not_lt_of_ge hle hlt

@[simp]
lemma zfSet_realize_isInfCardinalF {n : ℕ} (k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInfCardinalF k).Realize v xs ↔
      (xs k).IsOrdinal ∧ (xs k).rank.IsInitial ∧ ℵ₀ ≤ (xs k).card := by
  simp only [isInfCardinalF, BoundedFormula.realize_inf, zfSet_realize_isCardinalF,
    BoundedFormula.realize_ex, zfSet_realize_isOmegaF, realize_subF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hord, hinit⟩, _, rfl, hsub⟩
    refine ⟨hord, hinit, ?_⟩
    have hle : (ω : Ordinal.{u}).toZFSet.card ≤ (xs k).card := ZFSet.card_mono hsub
    simpa [Ordinal.card_toZFSet] using hle
  · rintro ⟨hord, hinit, hinf⟩
    refine ⟨⟨hord, hinit⟩, (ω : Ordinal.{u}).toZFSet, rfl, ?_⟩
    have hle : ω ≤ (xs k).rank := by
      have hcard_k : (xs k).card = (xs k).rank.card := by
        conv_lhs => rw [← hord.toZFSet_rank_eq]
        exact Ordinal.card_toZFSet _
      have hcard : ℵ₀ ≤ (xs k).rank.card := hcard_k ▸ hinf
      calc ω = (ℵ₀ : Cardinal.{u}).ord := Cardinal.ord_aleph0.symm
        _ ≤ (xs k).rank.card.ord := Cardinal.ord_le_ord.mpr hcard
        _ ≤ (xs k).rank := Cardinal.ord_card_le _
    have hsub : (ω : Ordinal.{u}).toZFSet ⊆ (xs k).rank.toZFSet :=
      Ordinal.toZFSet_subset_toZFSet_iff.mpr hle
    rw [hord.toZFSet_rank_eq] at hsub
    exact fun z hz => hsub hz

@[simp]
lemma zfSet_realize_isSuccCardF {n : ℕ} (s k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isSuccCardF s k).Realize v xs ↔
      (xs s).IsOrdinal ∧ (xs k).IsOrdinal ∧ (xs s).rank.IsInitial ∧ (xs k).rank.IsInitial ∧
      (xs s).card = Order.succ (xs k).card := by
  simp only [isSuccCardF, BoundedFormula.realize_inf, zfSet_realize_isCardinalF,
    realize_memF, realize_ballF, BoundedFormula.realize_imp, realize_subF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨⟨hs_ord, hs_init⟩, ⟨hk_ord, hk_init⟩⟩, hks⟩, hmin⟩
    refine ⟨hs_ord, hk_ord, hs_init, hk_init, ?_⟩
    have hs_card : (xs s).card = (xs s).rank.card := by
      conv_lhs => rw [← hs_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hk_card : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hk_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hlt_rk : (xs k).rank < (xs s).rank :=
      (ZFSet.IsOrdinal.rank_lt_iff_mem hk_ord hs_ord).mpr hks
    have hlt_c : (xs k).card < (xs s).card := by
      rw [hs_card, hk_card]
      exact (hs_init.card_lt_card).mpr hlt_rk
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hsucc_lt : (Order.succ (xs k).card).ord < (xs s).rank := by
        rw [← hs_init.ord_card, ← hs_card]
        exact Cardinal.ord_lt_ord.mpr hgt
      have hmem : (Order.succ (xs k).card).ord.toZFSet ∈ xs s := by
        have h1 : (Order.succ (xs k).card).ord.toZFSet ∈ (xs s).rank.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hsucc_lt
        rwa [hs_ord.toZFSet_rank_eq] at h1
      have hsub := hmin _ hmem ⟨ZFSet.isOrdinal_toZFSet _, by
        rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _⟩
      have hle_c : Order.succ (xs k).card ≤ (xs k).card := by
        have h1 := ZFSet.card_mono hsub
        simp [Ordinal.card_toZFSet] at h1
      exact not_lt_of_ge hle_c (Order.lt_succ _)
    · exact Order.succ_le_of_lt hlt_c
  · rintro ⟨hs_ord, hk_ord, hs_init, hk_init, hsucc⟩
    have hs_card : (xs s).card = (xs s).rank.card := by
      conv_lhs => rw [← hs_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hk_card : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hk_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    refine ⟨⟨⟨⟨hs_ord, hs_init⟩, ⟨hk_ord, hk_init⟩⟩, ?_⟩, ?_⟩
    · rw [← ZFSet.IsOrdinal.rank_lt_iff_mem hk_ord hs_ord]
      rw [← hs_init.card_lt_card, ← hs_card, ← hk_card, hsucc]
      exact Order.lt_succ _
    · intro c hcs ⟨hc_ord, hc_init⟩
      have hlt_rk : c.rank < (xs s).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem hc_ord hs_ord).mpr hcs
      have hlt_c : c.rank.card < (xs s).card := by
        rw [hs_card]; exact (hs_init.card_lt_card).mpr hlt_rk
      rw [hsucc] at hlt_c
      have hle_c : c.rank.card ≤ (xs k).rank.card := by
        rw [← hk_card]; exact Order.le_of_lt_succ hlt_c
      have hle_rk : c.rank ≤ (xs k).rank := by
        rw [← hc_init.ord_card, ← hk_init.ord_card]
        exact Cardinal.ord_le_ord.mpr hle_c
      exact (ZFSet.IsOrdinal.rank_le_iff_subset hc_ord hk_ord).mp hle_rk

@[simp]
lemma zfSet_realize_isFinSubF {n : ℕ} (P X : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFinSubF P X).Realize v xs ↔
      ∀ A : ZFSet.{u}, A ∈ xs P ↔ A ⊆ xs X ∧ A.card < ℵ₀ := by
  simp [isFinSubF, ZFSet.subset_def]

/-! ### 3. `ZFSet.{u}` Models All Axioms of `ZFC` -/

lemma zfSet_models_axExt : ZFSet.{u} ⊨ axExt := by
  simp only [axExt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subF, realize_eqF,
    zfSet_mem_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  intro x y ⟨hxy, hyx⟩
  ext z
  exact ⟨hxy z, hyx z⟩

lemma zfSet_models_axEmpty : ZFSet.{u} ⊨ axEmpty := by
  simp only [axEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_emptyF, zfSet_mem_iff, z0, Fin.snoc_last]
  exact ⟨∅, fun a => ZFSet.notMem_empty a⟩

lemma zfSet_models_axPair : ZFSet.{u} ⊨ axPair := by
  simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_pairF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro a b
  exact ⟨{a, b}, fun z => ZFSet.mem_pair⟩

lemma zfSet_models_axUnion : ZFSet.{u} ⊨ axUnion := by
  simp only [axUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_bexF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro x
  exact ⟨ZFSet.sUnion x, fun z => ZFSet.mem_sUnion⟩

lemma zfSet_models_axPower : ZFSet.{u} ⊨ axPower := by
  simp only [axPower, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_subF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro x
  exact ⟨ZFSet.powerset x, fun y => ZFSet.mem_powerset.trans ZFSet.subset_def⟩

lemma zfSet_models_axInf : ZFSet.{u} ⊨ axInf := by
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨ZFSet.omega, ⟨∅, fun a => ZFSet.notMem_empty a, ZFSet.omega_zero⟩, ?_⟩
  intro x hx
  refine ⟨insert x x, ?_, ZFSet.omega_succ hx⟩
  intro z
  rw [ZFSet.mem_insert_iff, or_comm]

lemma zfSet_models_axReg : ZFSet.{u} ⊨ axReg := by
  simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF,
    BoundedFormula.realize_not, realize_memF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro x ⟨y₀, hy₀⟩
  have hne : x ≠ ∅ := by
    intro h; subst h; exact ZFSet.notMem_empty y₀ hy₀
  obtain ⟨y, hyx, hdisj⟩ := ZFSet.regularity x hne
  refine ⟨y, hyx, fun z hzy hzx => ?_⟩
  have hmem : z ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨hzx, hzy⟩
  rw [hdisj] at hmem
  exact ZFSet.notMem_empty z hmem

lemma zfSet_models_axChoice : ZFSet.{u} ⊨ axChoice := by
  classical
  simp only [axChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_ballF, realize_bexF, zfSet_realize_opairF, zfSet_realize_memOpairF,
    realize_memF, realize_eqF, zfSet_mem_iff, z0, z1, z2, z3,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro F hFne
  let ch : ZFSet.{u} → ZFSet.{u} := fun A =>
    if h : ∃ y, y ∈ A then Classical.choose h else ∅
  have hch_mem : ∀ A, A ∈ F → ch A ∈ A := by
    intro A hAF
    have hex : ∃ y, y ∈ A := hFne A hAF
    dsimp only [ch]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let f : ZFSet.{u} := ZFSet.range fun i : F.out.Type =>
    ZFSet.pair (ZFSet.mk (F.out.Func i)) (ch (ZFSet.mk (F.out.Func i)))
  have hf_mem : ∀ p : ZFSet.{u}, p ∈ f ↔ ∃ A ∈ F, p = ZFSet.pair A (ch A) := by
    intro p
    simp only [f, ZFSet.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ZFSet.mk (F.out.Func i), zfSet_mk_func_mem F i, rfl⟩
    · rintro ⟨A, hAF, rfl⟩
      rw [← ZFSet.mk_out F, ← ZFSet.mk_out A, ZFSet.mk_mem_iff] at hAF
      rcases hAF with ⟨i, hi⟩
      have heq : ZFSet.mk (F.out.Func i) = A := by
        rw [← ZFSet.mk_out A]
        exact ZFSet.sound hi.symm
      exact ⟨i, by rw [heq]⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro A hAF
    refine ⟨ch A, hch_mem A hAF, (hf_mem _).mpr ⟨A, hAF, rfl⟩⟩
  · intro p hpf
    rcases (hf_mem p).mp hpf with ⟨A, hAF, rfl⟩
    exact ⟨A, hAF, ch A, hch_mem A hAF, rfl⟩
  · intro A _ y₁ y₂ ⟨h₁, h₂⟩
    rcases (hf_mem _).mp h₁ with ⟨A₁, _, heq₁⟩
    rcases (hf_mem _).mp h₂ with ⟨A₂, _, heq₂⟩
    have hA₁ : A = A₁ := (ZFSet.pair_inj.mp heq₁).1
    have hA₂ : A = A₂ := (ZFSet.pair_inj.mp heq₂).1
    have hy₁ : y₁ = ch A₁ := (ZFSet.pair_inj.mp heq₁).2
    have hy₂ : y₂ = ch A₂ := (ZFSet.pair_inj.mp heq₂).2
    rw [hy₁, hy₂, ← hA₁, ← hA₂]

lemma zfSet_models_axSep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 1))) :
    ZFSet.{u} ⊨ axSep n φ := by
  rw [axSep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_substVars, zfSet_mem_iff, z0, z1, z2]
  intro ps A
  let P : ZFSet.{u} → Prop := fun x =>
    φ.Realize (fun i : Fin (n + 1) => if h : i.val < n then ps ⟨i.val, h⟩ else x)
  refine ⟨A.sep P, fun x => ?_⟩
  have hfun : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x ∘
      fun i : Fin (n + 1) =>
        if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 3)) else ⟨n + 2, by omega⟩) =
      (fun i : Fin (n + 1) => if h : i.val < n then ps ⟨i.val, h⟩ else x) := by
    funext i
    dsimp only [Function.comp]
    split_ifs with h
    · simp only [Fin.snoc]
      have h1 : i.val < n + 2 := by omega
      have h2 : i.val < n + 1 := by omega
      simp [h1, h2, h]
      rfl
    · simp only [Fin.snoc]
      simp
  have hmemA : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z2 =
    A := by
    simp [z2]
  have hmemB : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z1 =
    A.sep P := by
    simp [z1]
  have hmemX : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z0 =
    x := by
    simp [z0]
  rw [hmemA, hmemB, hmemX, hfun]
  exact ZFSet.mem_sep

lemma zfSet_models_axRep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 2))) :
    ZFSet.{u} ⊨ axRep n φ := by
  rw [axRep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    realize_memF, realize_eqF, realize_substVars, zfSet_mem_iff, z0, z1, z2]
  intro ps A hfunc
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun x y =>
    φ.Realize (fun i : Fin (n + 2) =>
      if h : i.val < n then ps ⟨i.val, h⟩ else if i.val = n then x else y)
  have hR_eq : ∀ (B x y : ZFSet.{u}),
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y) x ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 3, by omega⟩ else ⟨n + 2, by omega⟩) ↔ R x y := by
    intro B x y
    apply Iff.of_eq
    congr 1
    funext i
    dsimp only [Function.comp]
    split_ifs with h h2
    · simp only [Fin.snoc]
      have h1 : i.val < n + 3 := by omega
      have h3 : i.val < n + 2 := by omega
      have h4 : i.val < n + 1 := by omega
      simp [h1, h3, h4, h]
      rfl
    · simp only [Fin.snoc]
      simp
    · simp only [Fin.snoc]
      have h3 : n + 2 < n + 3 := by omega
      simp [h3]
  let Dom := {i : A.out.Type // ∃ y : ZFSet.{u}, R (ZFSet.mk (A.out.Func i)) y}
  let B : ZFSet.{u} := ZFSet.range fun d : Dom => Classical.choose d.property
  refine ⟨B, fun y => ?_⟩
  have hB_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z1 = B := by
    simp [z1]
  have hy_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z0 = y := by
    simp [z0]
  have hA_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z2 = A := by
    simp [z2]
  rw [hB_eq, hy_eq, hA_eq]
  simp_rw [hR_eq]
  have hR_func : ∀ x ∈ A, ∀ y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂ := by
    intro x hx y₁ y₂ h₁ h₂
    have hstep := hfunc x (by simpa [z0] using hx) y₁ y₂
    have heq₁ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) =
        (fun i : Fin (n + 2) =>
          if h : i.val < n then ps ⟨i.val, h⟩ else if i.val = n then x else y₁) := by
      funext i
      dsimp only [Function.comp]
      split_ifs with h h2
      · simp only [Fin.snoc]
        have h1' : i.val < n + 3 := by omega
        have h2' : i.val < n + 2 := by omega
        have h3' : i.val < n + 1 := by omega
        simp [h1', h2', h3', h]
        rfl
      · simp only [Fin.snoc]
        have h1' : n + 1 < n + 3 := by omega
        have h2' : n + 1 < n + 2 := by omega
        simp [h1', h2']
      · simp only [Fin.snoc]
        have h1' : n + 2 < n + 3 := by omega
        simp [h1']
    have heq₂ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 1, by omega⟩ else ⟨n + 3, by omega⟩) =
        (fun i : Fin (n + 2) =>
          if h : i.val < n then ps ⟨i.val, h⟩ else if i.val = n then x else y₂) := by
      funext i
      dsimp only [Function.comp]
      split_ifs with h h2
      · simp only [Fin.snoc]
        have h1' : i.val < n + 3 := by omega
        have h2' : i.val < n + 2 := by omega
        have h3' : i.val < n + 1 := by omega
        simp [h1', h2', h3', h]
        rfl
      · simp only [Fin.snoc]
        have h1' : n + 1 < n + 3 := by omega
        have h2' : n + 1 < n + 2 := by omega
        simp [h1', h2']
      · simp only [Fin.snoc]
        simp
    rw [heq₁, heq₂] at hstep
    have hy1_eq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ :
        Fin (n + 4) → ZFSet.{u}) z1 = y₁ := by simp [z1]
    have hy2_eq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ :
        Fin (n + 4) → ZFSet.{u}) z0 = y₂ := by simp [z0]
    rw [hy1_eq, hy2_eq] at hstep
    exact hstep ⟨h₁, h₂⟩
  simp only [B, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i, hex⟩, rfl⟩
    exact ⟨ZFSet.mk (A.out.Func i), zfSet_mk_func_mem A i, Classical.choose_spec hex⟩
  · rintro ⟨x, hxA, hRxy⟩
    have hxA' := hxA
    rw [← ZFSet.mk_out A, ← ZFSet.mk_out x, ZFSet.mk_mem_iff] at hxA'
    rcases hxA' with ⟨i, hi⟩
    have heq : ZFSet.mk (A.out.Func i) = x := by
      rw [← ZFSet.mk_out x]
      exact ZFSet.sound hi.symm
    have hex : ∃ z, R (ZFSet.mk (A.out.Func i)) z := ⟨y, heq ▸ hRxy⟩
    refine ⟨⟨i, hex⟩, ?_⟩
    exact hR_func x hxA (Classical.choose hex) y (heq ▸ Classical.choose_spec hex) hRxy

/-- Mathlib's `ZFSet.{u}` is a model of the first-order theory `ZFC`. -/
instance zfSet_models_ZFC : ZFSet.{u} ⊨ ZFC := by
  rw [Theory.model_iff]
  intro ψ hψ
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hψ
  rcases hψ with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩
  · exact zfSet_models_axExt
  · exact zfSet_models_axEmpty
  · exact zfSet_models_axPair
  · exact zfSet_models_axUnion
  · exact zfSet_models_axPower
  · exact zfSet_models_axInf
  · exact zfSet_models_axReg
  · exact zfSet_models_axChoice
  · exact zfSet_models_axSep n φ
  · exact zfSet_models_axRep n φ

/-- Unconditional consistency of `ZFC` witnessed by `ZFSet.{0}`. -/
theorem ZFC_consistent : Consistent ZFC :=
  consistent_of_model ZFC ZFSet.{0}

/-- Existence of a countable model of `ZFC` in `Type 0`. -/
theorem exists_countable_ZFC_model :
    ∃ (M : Type 0) (_ : ZFCLanguage.Structure M), Nonempty M ∧ Countable M ∧ M ⊨ ZFC :=
  exists_countable_model_of_consistent Set.Subset.rfl ZFC_consistent

/-! ### 4. Faithfulness of `chSentence` and `erdos1127Sentence` in `ZFSet.{0}` -/

lemma zfSet_realize_isPowerSetF {n : ℕ} (P X : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isPowerSetF P X).Realize v xs ↔ xs P = ZFSet.powerset (xs X) := by
  simp only [isPowerSetF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_subF, z0, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]
  constructor
  · intro h; ext z; rw [ZFSet.mem_powerset]; exact h z
  · intro h z; rw [h, ZFSet.mem_powerset]; rfl

lemma zfSet_realize_isProdF {n : ℕ} (P X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isProdF P X Y).Realize v xs ↔ xs P = ZFSet.prod (xs X) (xs Y) := by
  simp only [isProdF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_bexF, zfSet_realize_opairF, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]
  constructor
  · intro h; ext p; rw [ZFSet.mem_prod]; exact h p
  · intro h p; rw [h, ZFSet.mem_prod]

lemma zfSet_realize_isFuncSpaceF {n : ℕ} (F X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFuncSpaceF F X Y).Realize v xs ↔
      ∀ f : ZFSet.{u}, f ∈ xs F ↔ ZFSet.IsFunc (xs X) (xs Y) f := by
  simp only [isFuncSpaceF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, zfSet_realize_isFuncF, z0, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]

lemma zfSet_realize_binOpAppF {n : ℕ} (op a b c : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (binOpAppF op a b c).Realize v xs ↔
      ZFSet.pair (ZFSet.pair (xs a) (xs b)) (xs c) ∈ xs op := by
  simp only [binOpAppF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_opairF, zfSet_realize_memOpairF, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨p, rfl, hp⟩; exact hp
  · intro h; exact ⟨ZFSet.pair (xs a) (xs b), rfl, h⟩

/-- Helper: cardinality of `𝒫((ω : Ordinal.{0}).toZFSet)` equals `𝔠`. -/
private lemma zfSet_card_powerset_omega :
    (ZFSet.powerset (ω : Ordinal.{0}).toZFSet).card = Cardinal.continuum := by
  rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0, Cardinal.two_power_aleph0]

private lemma order_succ_aleph0_eq_aleph1 :
    Order.succ (ℵ₀ : Cardinal.{0}) = Cardinal.aleph 1 :=
  le_antisymm (Order.succ_le_of_lt Cardinal.aleph0_lt_aleph_one)
    (Cardinal.aleph_one_le_iff.mpr (Order.lt_succ _))

/-- **Faithfulness of `chSentence`**: `(ZFSet.{0} ⊨ chSentence) ↔ ContinuumHypothesis`. -/
theorem CH_sentence_faithful :
    (ZFSet.{0} ⊨ chSentence) ↔ ContinuumHypothesis := by
  simp only [chSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, zfSet_realize_isOmegaF,
    zfSet_realize_isPowerSetF, zfSet_realize_isSuccCardF, zfSet_realize_cardEqF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  have hω_card : ((ω : Ordinal.{0}).toZFSet).card = ℵ₀ := by
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0]
  have hω1_card : (Cardinal.aleph (1 : Ordinal.{0})).ord.toZFSet.card = Cardinal.aleph 1 := by
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
  constructor
  · intro h
    have hres := h (ω : Ordinal.{0}).toZFSet (ZFSet.powerset (ω : Ordinal.{0}).toZFSet)
      (Cardinal.aleph (1 : Ordinal.{0})).ord.toZFSet
      ⟨⟨rfl, rfl⟩,
       ZFSet.isOrdinal_toZFSet _, ZFSet.isOrdinal_toZFSet _,
       by rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _,
       by rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_omega0,
       by rw [hω1_card, hω_card, order_succ_aleph0_eq_aleph1]⟩
    rw [zfSet_card_powerset_omega, hω1_card] at hres
    exact hres
  · intro hCH w P ω1 ⟨⟨hw, hP⟩, _, _, _, _, hsucc⟩
    subst hw; subst hP
    rw [zfSet_card_powerset_omega, hsucc, hω_card, order_succ_aleph0_eq_aleph1]
    exact hCH

/-! ### 4b. Uniqueness of Dedekind-Complete Ordered Fields & Faithfulness of `erdos1127Sentence` -/

/-- Helper lemmas for indexing into iterated `Fin.snoc` by explicit `Fin.mk` values. -/
private lemma fin_snoc_mk_lt {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) {k : ℕ}
    (h1 : k < n + 1) (h2 : k < n) :
    Fin.snoc (α := fun _ => α) f a ⟨k, h1⟩ = f ⟨k, h2⟩ := by
  simp [Fin.snoc, h2]

private lemma fin_snoc_mk_eq {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) (h1 : n < n + 1) :
    Fin.snoc (α := fun _ => α) f a ⟨n, h1⟩ = a := by
  simp [Fin.snoc]

/-- Any Dedekind-complete linearly ordered field `α` admits an order-preserving field isomorphism
`φ : α ≃ ℝ`. -/
private lemma exists_order_field_iso_real (α : Type u) [Field α] [LinearOrder α]
    [IsStrictOrderedRing α]
    (hSup : ∀ S : Set α, S.Nonempty → BddAbove S → ∃ m : α, IsLUB S m) :
    ∃ φ : α ≃ ℝ,
      φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ x y, φ (x + y) = φ x + φ y) ∧
      (∀ x y, φ (x * y) = φ x * φ y) ∧
      (∀ x y, x ≤ y ↔ φ x ≤ φ y) := by
  classical
  let sup : Set α → α := fun s =>
    if h : s.Nonempty ∧ BddAbove s then (hSup s h.1 h.2).choose else 0
  let : SupSet α := ⟨sup⟩
  let completeLattice := conditionallyCompleteLatticeOfLatticeOfsSup α
    (fun s hb hn => by
      change IsLUB s (sup s)
      simpa only [sup, dite_eq_left (And.intro hn hb)] using (hSup s hn hb).choose_spec)
    (fun ⟨a, ha⟩ => (not_isBot a ha).elim)
  let : ConditionallyCompleteLinearOrder α :=
    { ‹LinearOrder α›, completeLattice with
      csSup_of_not_bddAbove := fun s hs => by
        change sup s = sup ∅
        simp [sup, hs]
      csInf_of_not_bddBelow := fun s hs => by
        change sup (lowerBounds s) = sup (lowerBounds ∅)
        rw [Set.not_nonempty_iff_eq_empty.mp hs, lowerBounds_empty]
        simp [sup, not_bddAbove_univ] }
  let φ := ConditionallyCompleteLinearOrderedField.inducedOrderRingIso α ℝ
  exact ⟨φ.toEquiv, φ.map_zero, φ.map_one, φ.map_add, φ.map_mul,
    fun _ _ => φ.toOrderIso.le_iff_le.symm⟩

/-- Semantic Dedekind-complete ordered field predicate in `ZFSet.{u}`. -/
structure IsCompleteOrderedFieldZF (R add mul le zero one : ZFSet.{u}) : Prop where
  add_fn : ZFSet.IsFunc (ZFSet.prod R R) R add
  mul_fn : ZFSet.IsFunc (ZFSet.prod R R) R mul
  le_sub : le ⊆ ZFSet.prod R R
  zero_mem : zero ∈ R
  one_mem : one ∈ R
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∃ ab ∈ R, ∃ bc ∈ R, ∃ res ∈ R,
    ZFSet.pair (ZFSet.pair a b) ab ∈ add ∧ ZFSet.pair (ZFSet.pair ab c) res ∈ add ∧
    ZFSet.pair (ZFSet.pair b c) bc ∈ add ∧ ZFSet.pair (ZFSet.pair a bc) res ∈ add
  add_comm : ∀ a ∈ R, ∀ b ∈ R, ∃ c ∈ R,
    ZFSet.pair (ZFSet.pair a b) c ∈ add ∧ ZFSet.pair (ZFSet.pair b a) c ∈ add
  mul_assoc : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∃ ab ∈ R, ∃ bc ∈ R, ∃ res ∈ R,
    ZFSet.pair (ZFSet.pair a b) ab ∈ mul ∧ ZFSet.pair (ZFSet.pair ab c) res ∈ mul ∧
    ZFSet.pair (ZFSet.pair b c) bc ∈ mul ∧ ZFSet.pair (ZFSet.pair a bc) res ∈ mul
  mul_comm : ∀ a ∈ R, ∀ b ∈ R, ∃ c ∈ R,
    ZFSet.pair (ZFSet.pair a b) c ∈ mul ∧ ZFSet.pair (ZFSet.pair b a) c ∈ mul
  distrib : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∃ bc ∈ R, ∃ ab ∈ R, ∃ ac ∈ R, ∃ res ∈ R,
    ZFSet.pair (ZFSet.pair b c) bc ∈ add ∧ ZFSet.pair (ZFSet.pair a b) ab ∈ mul ∧
    ZFSet.pair (ZFSet.pair a c) ac ∈ mul ∧ ZFSet.pair (ZFSet.pair a bc) res ∈ mul ∧
    ZFSet.pair (ZFSet.pair ab ac) res ∈ add
  add_zero : ∀ a ∈ R, ZFSet.pair (ZFSet.pair a zero) a ∈ add
  mul_one : ∀ a ∈ R, ZFSet.pair (ZFSet.pair a one) a ∈ mul
  add_inv : ∀ a ∈ R, ∃ b ∈ R, ZFSet.pair (ZFSet.pair a b) zero ∈ add
  mul_inv : ∀ a ∈ R, a ≠ zero → ∃ b ∈ R, ZFSet.pair (ZFSet.pair a b) one ∈ mul
  le_refl : ∀ a ∈ R, ZFSet.pair a a ∈ le
  le_antisymm : ∀ a ∈ R, ∀ b ∈ R, ZFSet.pair a b ∈ le → ZFSet.pair b a ∈ le → a = b
  le_trans : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R,
    ZFSet.pair a b ∈ le → ZFSet.pair b c ∈ le → ZFSet.pair a c ∈ le
  le_total : ∀ a ∈ R, ∀ b ∈ R, ZFSet.pair a b ∈ le ∨ ZFSet.pair b a ∈ le
  le_add : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ZFSet.pair a b ∈ le →
    ∃ ac ∈ R, ∃ bc ∈ R, ZFSet.pair (ZFSet.pair a c) ac ∈ add ∧
      ZFSet.pair (ZFSet.pair b c) bc ∈ add ∧ ZFSet.pair ac bc ∈ le
  le_mul : ∀ a ∈ R, ∀ b ∈ R, ZFSet.pair zero a ∈ le → ZFSet.pair zero b ∈ le →
    ∃ ab ∈ R, ZFSet.pair (ZFSet.pair a b) ab ∈ mul ∧ ZFSet.pair zero ab ∈ le
  dedekind : ∀ S : ZFSet.{u}, S ⊆ R → (∃ x, x ∈ S) →
    (∃ u ∈ R, ∀ x ∈ S, ZFSet.pair x u ∈ le) →
    ∃ m ∈ R, (∀ x ∈ S, ZFSet.pair x m ∈ le) ∧
      ∀ u ∈ R, (∀ x ∈ S, ZFSet.pair x u ∈ le) → ZFSet.pair m u ∈ le

private lemma zfSet_realize_isAssocOpF {n : ℕ} (op R : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isAssocOpF op R).Realize v xs ↔
      ∀ a ∈ xs R, ∀ b ∈ xs R, ∀ c ∈ xs R, ∃ ab ∈ xs R, ∃ bc ∈ xs R, ∃ res ∈ xs R,
        ZFSet.pair (ZFSet.pair a b) ab ∈ xs op ∧ ZFSet.pair (ZFSet.pair ab c) res ∈ xs op ∧
        ZFSet.pair (ZFSet.pair b c) bc ∈ xs op ∧ ZFSet.pair (ZFSet.pair a bc) res ∈ xs op := by
  simp only [isAssocOpF, realize_ballF, realize_bexF, BoundedFormula.realize_inf,
    zfSet_realize_binOpAppF, z0, z1, z2, z3, z4, z5, Fin.snoc_last, Fin.snoc_castSucc,
    zfSet_mem_iff, and_assoc]

private lemma zfSet_realize_isCommOpF {n : ℕ} (op R : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isCommOpF op R).Realize v xs ↔
      ∀ a ∈ xs R, ∀ b ∈ xs R, ∃ c ∈ xs R,
        ZFSet.pair (ZFSet.pair a b) c ∈ xs op ∧ ZFSet.pair (ZFSet.pair b a) c ∈ xs op := by
  simp only [isCommOpF, realize_ballF, realize_bexF, BoundedFormula.realize_inf,
    zfSet_realize_binOpAppF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]

private lemma zfSet_realize_isDistribF {n : ℕ} (add mul R : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isDistribF add mul R).Realize v xs ↔
      ∀ a ∈ xs R, ∀ b ∈ xs R, ∀ c ∈ xs R, ∃ bc ∈ xs R, ∃ ab ∈ xs R, ∃ ac ∈ xs R, ∃ res ∈ xs R,
        ZFSet.pair (ZFSet.pair b c) bc ∈ xs add ∧ ZFSet.pair (ZFSet.pair a b) ab ∈ xs mul ∧
        ZFSet.pair (ZFSet.pair a c) ac ∈ xs mul ∧ ZFSet.pair (ZFSet.pair a bc) res ∈ xs mul ∧
        ZFSet.pair (ZFSet.pair ab ac) res ∈ xs add := by
  simp only [isDistribF, realize_ballF, realize_bexF, BoundedFormula.realize_inf,
    zfSet_realize_binOpAppF, Fin.snoc_castSucc, zfSet_mem_iff, and_assoc]
  have hsnoc : ∀ (a b c bc ab ac res : ZFSet.{u}),
      let ys : Fin (n + 7) → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) bc) ab)
          ac) res
      ys ⟨n, by omega⟩ = a ∧ ys ⟨n + 1, by omega⟩ = b ∧ ys ⟨n + 2, by omega⟩ = c ∧
      ys ⟨n + 3, by omega⟩ = bc ∧ ys ⟨n + 4, by omega⟩ = ab ∧ ys ⟨n + 5, by omega⟩ = ac ∧
      ys ⟨n + 6, by omega⟩ = res := fun a b c bc ab ac res => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_eq]
  constructor
  · intro h a ha b hb c hc
    obtain ⟨bc, hbc, ab, hab, ac, hac, res, hres, h1, h2, h3, h4, h5⟩ := h a ha b hb c hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := hsnoc a b c bc ab ac res
    exact ⟨bc, hbc, ab, hab, ac, hac, res, hres,
      by rwa [e1, e2, e3] at h1, by rwa [e0, e1, e4] at h2, by rwa [e0, e2, e5] at h3,
      by rwa [e0, e3, e6] at h4, by rwa [e4, e5, e6] at h5⟩
  · intro h a ha b hb c hc
    obtain ⟨bc, hbc, ab, hab, ac, hac, res, hres, h1, h2, h3, h4, h5⟩ := h a ha b hb c hc
    obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := hsnoc a b c bc ab ac res
    exact ⟨bc, hbc, ab, hab, ac, hac, res, hres,
      by rwa [e1, e2, e3], by rwa [e0, e1, e4], by rwa [e0, e2, e5],
      by rwa [e0, e3, e6], by rwa [e4, e5, e6]⟩

private lemma zfSet_realize_isCompleteOrderedFieldF {n : ℕ} (R add mul le zero one : Fin n)
    (v : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isCompleteOrderedFieldF R add mul le zero one).Realize v xs ↔
      IsCompleteOrderedFieldZF (xs R) (xs add) (xs mul) (xs le) (xs zero) (xs one) := by
  simp only [isCompleteOrderedFieldF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, zfSet_realize_isProdF, zfSet_realize_isFuncF,
    zfSet_realize_binOpAppF, zfSet_realize_memOpairF, zfSet_realize_isAssocOpF,
    zfSet_realize_isCommOpF, zfSet_realize_isDistribF,
    realize_subF, realize_memF, realize_eqF, realize_ballF, realize_bexF,
    z0, z1, z2, z3, z4, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨R2, ⟨⟨⟨rfl, hAdd⟩, hMul⟩, hLeSub⟩⟩, h0R⟩, h1R⟩, h01⟩,
      hAA⟩, hAC⟩, hMA⟩, hMC⟩, hD⟩, hAZ⟩, hMO⟩, hAI⟩, hMI⟩,
      hLR⟩, hLA⟩, hLT⟩, hLTot⟩, hLAdd⟩, hLMul⟩, hDed⟩
    exact
      { add_fn := hAdd, mul_fn := hMul, le_sub := fun p hp => hLeSub p hp,
        zero_mem := h0R, one_mem := h1R, zero_ne_one := h01,
        add_assoc := hAA, add_comm := hAC, mul_assoc := hMA, mul_comm := hMC, distrib := hD,
        add_zero := hAZ, mul_one := hMO, add_inv := hAI, mul_inv := hMI,
        le_refl := hLR, le_antisymm := fun a ha b hb h1 h2 => hLA a ha b hb ⟨h1, h2⟩,
        le_trans := fun a ha b hb c hc h1 h2 => hLT a ha b hb c hc ⟨h1, h2⟩,
        le_total := hLTot,
        le_add := fun a ha b hb c hc h => by
          obtain ⟨ac, hac, bc, hbc, ⟨h1, h2⟩, h3⟩ := hLAdd a ha b hb c hc h
          exact ⟨ac, hac, bc, hbc, h1, h2, h3⟩,
        le_mul := fun a ha b hb h1 h2 => hLMul a ha b hb ⟨h1, h2⟩,
        dedekind := fun S hSR hSne hSbdd => hDed S ⟨⟨fun z hz => hSR hz, hSne⟩, hSbdd⟩ }
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ZFSet.prod (xs R) (xs R),
      ⟨⟨⟨rfl, h.add_fn⟩, h.mul_fn⟩, fun p hp => h.le_sub hp⟩⟩,
      h.zero_mem⟩, h.one_mem⟩, h.zero_ne_one⟩,
      h.add_assoc⟩, h.add_comm⟩, h.mul_assoc⟩, h.mul_comm⟩, h.distrib⟩,
      h.add_zero⟩, h.mul_one⟩, h.add_inv⟩, h.mul_inv⟩,
      h.le_refl⟩, fun a ha b hb ⟨h1, h2⟩ => h.le_antisymm a ha b hb h1 h2⟩,
      fun a ha b hb c hc ⟨h1, h2⟩ => h.le_trans a ha b hb c hc h1 h2⟩,
      h.le_total⟩,
      fun a ha b hb c hc hab => by
        obtain ⟨ac, hac, bc, hbc, h1, h2, h3⟩ := h.le_add a ha b hb c hc hab
        exact ⟨ac, hac, bc, hbc, ⟨h1, h2⟩, h3⟩⟩,
      fun a ha b hb ⟨h1, h2⟩ => h.le_mul a ha b hb h1 h2⟩,
      fun S ⟨⟨hSR, hSne⟩, hSbdd⟩ => h.dedekind S (fun z hz => hSR z hz) hSne hSbdd⟩

/-- Opaque wrapper around `Shrink {x // x ∈ R}` to avoid clashing with `ZFSet`'s subset order. -/
private structure COFCarrier (R : ZFSet.{0}) : Type 0 where
  val : Shrink.{0, 1} {x : ZFSet.{0} // x ∈ R}

private theorem transport_ring_identities {R add mul le zero one : ZFSet.{0}}
    (hCOF : IsCompleteOrderedFieldZF R add mul le zero one)
    {α : Type} (eShrink : {x : ZFSet.{0} // x ∈ R} ≃ α)
    (addOp mulOp : α → α → α)
    (hAddOp_iff : ∀ a b c : α,
      ZFSet.pair (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val) (eShrink.symm c).val ∈ add ↔
        c = addOp a b)
    (hMulOp_iff : ∀ a b c : α,
      ZFSet.pair (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val) (eShrink.symm c).val ∈ mul ↔
        c = mulOp a b) :
    (∀ a b c, addOp (addOp a b) c = addOp a (addOp b c)) ∧
    (∀ a b, addOp a b = addOp b a) ∧
    (∀ a b c, mulOp (mulOp a b) c = mulOp a (mulOp b c)) ∧
    (∀ a b, mulOp a b = mulOp b a) ∧
    (∀ a b c, mulOp a (addOp b c) = addOp (mulOp a b) (mulOp a c)) := by
  have hadd_assoc : ∀ a b c : α, addOp (addOp a b) c = addOp a (addOp b c) := fun a b c => by
    obtain ⟨ab, habR, bc, hbcR, res, hresR, h1, h2, h3, h4⟩ :=
      hCOF.add_assoc (eShrink.symm a).val (eShrink.symm a).property
        (eShrink.symm b).val (eShrink.symm b).property
        (eShrink.symm c).val (eShrink.symm c).property
    have hab_eq : eShrink ⟨ab, habR⟩ = addOp a b := (hAddOp_iff a b _).mp (by simpa using h1)
    have hbc_eq : eShrink ⟨bc, hbcR⟩ = addOp b c := (hAddOp_iff b c _).mp (by simpa using h3)
    have hres1 : eShrink ⟨res, hresR⟩ = addOp (eShrink ⟨ab, habR⟩) c :=
      (hAddOp_iff _ _ _).mp (by simpa using h2)
    have hres2 : eShrink ⟨res, hresR⟩ = addOp a (eShrink ⟨bc, hbcR⟩) :=
      (hAddOp_iff _ _ _).mp (by simpa using h4)
    rw [← hab_eq, ← hbc_eq, ← hres1, hres2]
  have hadd_comm : ∀ a b : α, addOp a b = addOp b a := fun a b => by
    obtain ⟨c, hcR, h1, h2⟩ := hCOF.add_comm (eShrink.symm a).val (eShrink.symm a).property
      (eShrink.symm b).val (eShrink.symm b).property
    exact ((hAddOp_iff a b (eShrink ⟨c, hcR⟩)).mp (by simpa using h1)).symm.trans
      ((hAddOp_iff b a (eShrink ⟨c, hcR⟩)).mp (by simpa using h2))
  have hmul_assoc : ∀ a b c : α, mulOp (mulOp a b) c = mulOp a (mulOp b c) := fun a b c => by
    obtain ⟨ab, habR, bc, hbcR, res, hresR, h1, h2, h3, h4⟩ :=
      hCOF.mul_assoc (eShrink.symm a).val (eShrink.symm a).property
        (eShrink.symm b).val (eShrink.symm b).property
        (eShrink.symm c).val (eShrink.symm c).property
    have hab_eq : eShrink ⟨ab, habR⟩ = mulOp a b := (hMulOp_iff a b _).mp (by simpa using h1)
    have hbc_eq : eShrink ⟨bc, hbcR⟩ = mulOp b c := (hMulOp_iff b c _).mp (by simpa using h3)
    have hres1 : eShrink ⟨res, hresR⟩ = mulOp (eShrink ⟨ab, habR⟩) c :=
      (hMulOp_iff _ _ _).mp (by simpa using h2)
    have hres2 : eShrink ⟨res, hresR⟩ = mulOp a (eShrink ⟨bc, hbcR⟩) :=
      (hMulOp_iff _ _ _).mp (by simpa using h4)
    rw [← hab_eq, ← hbc_eq, ← hres1, hres2]
  have hmul_comm : ∀ a b : α, mulOp a b = mulOp b a := fun a b => by
    obtain ⟨c, hcR, h1, h2⟩ := hCOF.mul_comm (eShrink.symm a).val (eShrink.symm a).property
      (eShrink.symm b).val (eShrink.symm b).property
    exact ((hMulOp_iff a b (eShrink ⟨c, hcR⟩)).mp (by simpa using h1)).symm.trans
      ((hMulOp_iff b a (eShrink ⟨c, hcR⟩)).mp (by simpa using h2))
  have hleft_distrib : ∀ a b c : α, mulOp a (addOp b c) = addOp (mulOp a b) (mulOp a c) :=
    fun a b c => by
    obtain ⟨bc, hbcR, ab, habR, ac, hacR, res, hresR, h1, h2, h3, h4, h5⟩ :=
      hCOF.distrib (eShrink.symm a).val (eShrink.symm a).property
        (eShrink.symm b).val (eShrink.symm b).property
        (eShrink.symm c).val (eShrink.symm c).property
    have hbc_eq : eShrink ⟨bc, hbcR⟩ = addOp b c := (hAddOp_iff b c _).mp (by simpa using h1)
    have hab_eq : eShrink ⟨ab, habR⟩ = mulOp a b := (hMulOp_iff a b _).mp (by simpa using h2)
    have hac_eq : eShrink ⟨ac, hacR⟩ = mulOp a c := (hMulOp_iff a c _).mp (by simpa using h3)
    have hres1 : eShrink ⟨res, hresR⟩ = mulOp a (eShrink ⟨bc, hbcR⟩) :=
      (hMulOp_iff _ _ _).mp (by simpa using h4)
    have hres2 : eShrink ⟨res, hresR⟩ = addOp (eShrink ⟨ab, habR⟩) (eShrink ⟨ac, hacR⟩) :=
      (hAddOp_iff _ _ _).mp (by simpa using h5)
    rw [← hbc_eq, ← hab_eq, ← hac_eq, ← hres1, hres2]
  exact ⟨hadd_assoc, hadd_comm, hmul_assoc, hmul_comm, hleft_distrib⟩

private theorem transport_operation_total {R op : ZFSet.{0}} {α : Type}
    (eShrink : {x : ZFSet.{0} // x ∈ R} ≃ α)
    (hfn : ZFSet.IsFunc (ZFSet.prod R R) R op) :
    ∀ a b : α, ∃! c : α,
      ZFSet.pair (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val)
        (eShrink.symm c).val ∈ op := by
  intro a b
  obtain ⟨c, hcab, huniq⟩ := hfn.2 (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val)
    (ZFSet.mem_prod.mpr ⟨(eShrink.symm a).val, (eShrink.symm a).property,
      (eShrink.symm b).val, (eShrink.symm b).property, rfl⟩)
  have hcR : c ∈ R := by
    obtain ⟨_, _, c', hc'R, hEq⟩ := ZFSet.mem_prod.mp (hfn.1 hcab)
    exact (ZFSet.pair_inj.mp hEq).2 ▸ hc'R
  refine ⟨eShrink ⟨c, hcR⟩, by simpa using hcab, fun c' hc' => ?_⟩
  exact eShrink.symm.injective (Subtype.ext (by simpa using huniq (eShrink.symm c').val hc'))

private theorem transport_order_completeness {R add mul le zero one : ZFSet.{0}}
    (hCOF : IsCompleteOrderedFieldZF R add mul le zero one) {α : Type} [LE α]
    (eShrink : {x : ZFSet.{0} // x ∈ R} ≃ α)
    (hle_iff : ∀ a b : α, a ≤ b ↔ ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val ∈ le) :
    ∀ S : Set α, S.Nonempty → BddAbove S → ∃ m : α, IsLUB S m := by
  intro S ⟨x0, hx0⟩ ⟨u0, hu0⟩
  let Szf : ZFSet.{0} := ZFSet.sep (fun z => ∃ hz : z ∈ R, eShrink ⟨z, hz⟩ ∈ S) R
  have hSzf_sub : Szf ⊆ R := fun z hz => (ZFSet.mem_sep.mp hz).1
  have hSzf_ne : ∃ z, z ∈ Szf :=
    ⟨(eShrink.symm x0).val, ZFSet.mem_sep.mpr
      ⟨(eShrink.symm x0).property, (eShrink.symm x0).property, by simpa using hx0⟩⟩
  have hSzf_bdd : ∃ u ∈ R, ∀ z ∈ Szf, ZFSet.pair z u ∈ le :=
    ⟨(eShrink.symm u0).val, (eShrink.symm u0).property, fun z hz => by
      obtain ⟨hzR, hzS⟩ := (ZFSet.mem_sep.mp hz).2
      have h := (hle_iff _ _).mp (hu0 hzS)
      simpa using h⟩
  obtain ⟨m, hmR, hm_ub, hm_lub⟩ := hCOF.dedekind Szf hSzf_sub hSzf_ne hSzf_bdd
  refine ⟨eShrink ⟨m, hmR⟩, fun y hy => ?_, fun u hu => ?_⟩
  · rw [hle_iff]
    simpa using hm_ub (eShrink.symm y).val
      (ZFSet.mem_sep.mpr ⟨(eShrink.symm y).property, (eShrink.symm y).property, by simpa using hy⟩)
  · rw [hle_iff]
    simpa using hm_lub (eShrink.symm u).val (eShrink.symm u).property fun z hz => by
      obtain ⟨hzR, hzS⟩ := (ZFSet.mem_sep.mp hz).2
      have h := (hle_iff _ _).mp (hu hzS)
      simpa using h

/-- Any Dedekind-complete ordered field in `ZFSet.{0}` is order-ring isomorphic to `ℝ`. -/
private lemma zfSet_completeOrderedField_iso_real
    {R add mul le zero one : ZFSet.{0}}
    (hCOF : IsCompleteOrderedFieldZF R add mul le zero one) :
    ∃ φ : {x : ZFSet.{0} // x ∈ R} ≃ ℝ,
      φ ⟨zero, hCOF.zero_mem⟩ = 0 ∧
      φ ⟨one, hCOF.one_mem⟩ = 1 ∧
      (∀ (a b c : {x : ZFSet.{0} // x ∈ R}),
        ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ add ↔ φ c = φ a + φ b) ∧
      (∀ (a b c : {x : ZFSet.{0} // x ∈ R}),
        ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ mul ↔ φ c = φ a * φ b) ∧
      (∀ (a b : {x : ZFSet.{0} // x ∈ R}),
        ZFSet.pair a.val b.val ∈ le ↔ φ a ≤ φ b) := by
  classical
  let eShrink : {x : ZFSet.{0} // x ∈ R} ≃ COFCarrier R :=
    (equivShrink {x : ZFSet.{0} // x ∈ R}).trans
      { toFun := COFCarrier.mk, invFun := COFCarrier.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let α : Type 0 := COFCarrier R
  have hAddTot := transport_operation_total eShrink hCOF.add_fn
  have hMulTot := transport_operation_total eShrink hCOF.mul_fn
  let addOp : α → α → α := fun a b => Classical.choose (hAddTot a b)
  let mulOp : α → α → α := fun a b => Classical.choose (hMulTot a b)
  have hAddOp_mem : ∀ a b : α,
      ZFSet.pair (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val)
        (eShrink.symm (addOp a b)).val ∈ add :=
    fun a b => (Classical.choose_spec (hAddTot a b)).1
  have hAddOp_iff : ∀ a b c : α,
      ZFSet.pair (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val) (eShrink.symm c).val ∈ add ↔
      c = addOp a b :=
    fun a b c => ⟨fun h => (Classical.choose_spec (hAddTot a b)).2 c h, fun h => h ▸ hAddOp_mem a b⟩
  have hMulOp_mem : ∀ a b : α,
      ZFSet.pair (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val)
        (eShrink.symm (mulOp a b)).val ∈ mul :=
    fun a b => (Classical.choose_spec (hMulTot a b)).1
  have hMulOp_iff : ∀ a b c : α,
      ZFSet.pair (ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val) (eShrink.symm c).val ∈ mul ↔
      c = mulOp a b :=
    fun a b c => ⟨fun h => (Classical.choose_spec (hMulTot a b)).2 c h, fun h => h ▸ hMulOp_mem a b⟩
  let z0α : α := eShrink ⟨zero, hCOF.zero_mem⟩
  let z1α : α := eShrink ⟨one, hCOF.one_mem⟩
  obtain ⟨hadd_assoc, hadd_comm, hmul_assoc, hmul_comm, hleft_distrib⟩ :=
    transport_ring_identities hCOF eShrink addOp mulOp hAddOp_iff hMulOp_iff
  have hadd_zero : ∀ a : α, addOp a z0α = a := fun a =>
    ((hAddOp_iff a z0α a).mp (by simpa [z0α] using hCOF.add_zero (eShrink.symm a).val (eShrink.symm
      a).property)).symm
  have hmul_one : ∀ a : α, mulOp a z1α = a := fun a =>
    ((hMulOp_iff a z1α a).mp (by simpa [z1α] using hCOF.mul_one (eShrink.symm a).val (eShrink.symm
      a).property)).symm
  let negOp : α → α := fun a => eShrink ⟨Classical.choose (hCOF.add_inv (eShrink.symm a).val
    (eShrink.symm a).property),
    (Classical.choose_spec (hCOF.add_inv (eShrink.symm a).val (eShrink.symm a).property)).1⟩
  have hadd_neg : ∀ a : α, addOp a (negOp a) = z0α := fun a =>
    ((hAddOp_iff a (negOp a) z0α).mp
      (by simpa [negOp, z0α] using (Classical.choose_spec (hCOF.add_inv (eShrink.symm a).val
        (eShrink.symm a).property)).2)).symm
  let invOp : α → α := fun a =>
    if h : a = z0α then z0α
    else eShrink ⟨Classical.choose (hCOF.mul_inv (eShrink.symm a).val (eShrink.symm a).property
        (fun h0 => h (eShrink.symm.injective (Subtype.ext (by simpa [z0α] using h0))))),
      (Classical.choose_spec (hCOF.mul_inv (eShrink.symm a).val (eShrink.symm a).property
        (fun h0 => h (eShrink.symm.injective (Subtype.ext (by simpa [z0α] using h0)))))).1⟩
  have hmul_inv : ∀ a : α, a ≠ z0α → mulOp a (invOp a) = z1α := fun a ha => by
    have hne : (eShrink.symm a).val ≠ zero :=
      fun h0 => ha (eShrink.symm.injective (Subtype.ext (by simpa [z0α] using h0)))
    have hspec := Classical.choose_spec
      (hCOF.mul_inv (eShrink.symm a).val (eShrink.symm a).property hne)
    have hinv : invOp a = eShrink ⟨Classical.choose (hCOF.mul_inv (eShrink.symm a).val (eShrink.symm
      a).property hne), hspec.1⟩ := by
      simp [invOp, ha]
    rw [hinv]
    exact ((hMulOp_iff a _ z1α).mp (by simpa [z1α] using hspec.2)).symm
  have hmul_zero : ∀ a : α, mulOp a z0α = z0α := fun a => by
    have h1 : addOp (mulOp a z0α) (mulOp a z0α) = mulOp a z0α := by
      rw [← hleft_distrib, hadd_zero]
    have h2 : addOp (addOp (mulOp a z0α) (mulOp a z0α)) (negOp (mulOp a z0α)) =
        addOp (mulOp a z0α) (negOp (mulOp a z0α)) := by rw [h1]
    rw [hadd_assoc, hadd_neg, hadd_zero] at h2
    exact h2
  let : Zero α := ⟨z0α⟩
  let : One α := ⟨z1α⟩
  let : Add α := ⟨addOp⟩
  let : Neg α := ⟨negOp⟩
  let : Mul α := ⟨mulOp⟩
  let : Inv α := ⟨invOp⟩
  let : AddCommGroup α :=
    { add := addOp
      add_assoc := hadd_assoc
      zero := z0α
      zero_add := fun a => (hadd_comm z0α a).trans (hadd_zero a)
      add_zero := hadd_zero
      nsmul := nsmulRec
      neg := negOp
      zsmul := zsmulRec
      neg_add_cancel := fun a => (hadd_comm (negOp a) a).trans (hadd_neg a)
      add_comm := hadd_comm }
  let : Field α :=
    { (inferInstance : AddCommGroup α) with
      mul := mulOp
      left_distrib := hleft_distrib
      right_distrib := fun a b c => by
        change mulOp (addOp a b) c = addOp (mulOp a c) (mulOp b c)
        rw [hmul_comm, hleft_distrib, hmul_comm c a, hmul_comm c b]
      zero_mul := fun a => (hmul_comm z0α a).trans (hmul_zero a)
      mul_zero := hmul_zero
      mul_assoc := hmul_assoc
      one := z1α
      one_mul := fun a => (hmul_comm z1α a).trans (hmul_one a)
      mul_one := hmul_one
      mul_comm := hmul_comm
      inv := invOp
      exists_pair_ne := ⟨z0α, z1α, fun h => hCOF.zero_ne_one (congrArg Subtype.val
        (eShrink.injective h))⟩
      mul_inv_cancel := hmul_inv
      inv_zero := by change invOp z0α = z0α; simp [invOp]
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  let : LE α := ⟨fun a b => ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val ∈ le⟩
  let : LT α := ⟨fun a b => ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val ∈ le ∧
    ¬ (ZFSet.pair (eShrink.symm b).val (eShrink.symm a).val ∈ le)⟩
  let : LinearOrder α :=
    { (inferInstance : LE α), (inferInstance : LT α) with
      le_refl := fun a => hCOF.le_refl (eShrink.symm a).val (eShrink.symm a).property
      le_trans := fun a b c hab hbc =>
        hCOF.le_trans _ (eShrink.symm a).property _ (eShrink.symm b).property
          _ (eShrink.symm c).property hab hbc
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun a b hab hba =>
        eShrink.symm.injective (Subtype.ext
          (hCOF.le_antisymm _ (eShrink.symm a).property _ (eShrink.symm b).property hab hba))
      le_total := fun a b => hCOF.le_total _ (eShrink.symm a).property _ (eShrink.symm b).property
      toDecidableLE := Classical.decRel _ }
  have hle_iff : ∀ a b : α, a ≤ b ↔ ZFSet.pair (eShrink.symm a).val (eShrink.symm b).val ∈ le :=
    fun _ _ => Iff.rfl
  have hadd_le_add_left : ∀ a b : α, a ≤ b → ∀ c : α, c + a ≤ c + b := fun a b hab c => by
    obtain ⟨ac, hacR, bc, hbcR, h1, h2, hle⟩ :=
      hCOF.le_add _ (eShrink.symm a).property _ (eShrink.symm b).property
        _ (eShrink.symm c).property ((hle_iff a b).mp hab)
    have hac : eShrink ⟨ac, hacR⟩ = a + c := (hAddOp_iff a c _).mp (by simpa using h1)
    have hbc : eShrink ⟨bc, hbcR⟩ = b + c := (hAddOp_iff b c _).mp (by simpa using h2)
    rw [add_comm c a, add_comm c b, ← hac, ← hbc, hle_iff]
    simpa using hle
  have hmul_nonneg : ∀ a b : α, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := fun a b ha hb => by
    have ha' : ZFSet.pair zero (eShrink.symm a).val ∈ le := by
      have := (hle_iff 0 a).mp ha; simpa [show (0 : α) = z0α from rfl, z0α] using this
    have hb' : ZFSet.pair zero (eShrink.symm b).val ∈ le := by
      have := (hle_iff 0 b).mp hb; simpa [show (0 : α) = z0α from rfl, z0α] using this
    obtain ⟨ab, habR, h1, hle⟩ :=
      hCOF.le_mul _ (eShrink.symm a).property _ (eShrink.symm b).property ha' hb'
    have hab : eShrink ⟨ab, habR⟩ = a * b := (hMulOp_iff a b _).mp (by simpa using h1)
    rw [← hab, hle_iff]
    simpa [show (0 : α) = z0α from rfl, z0α] using hle
  have h0_lt_1 : (0 : α) < 1 := by
    rcases le_total (0 : α) 1 with h01' | h10'
    · exact lt_of_le_of_ne h01' (fun h => hCOF.zero_ne_one (congrArg Subtype.val
      (eShrink.injective h)))
    · exfalso
      have hneg1 : (0 : α) ≤ -1 := by
        have := hadd_le_add_left 1 0 h10' (-1); simpa using this
      have h1pos : (0 : α) ≤ 1 := by
        have := hmul_nonneg (-1) (-1) hneg1 hneg1; simpa using this
      exact hCOF.zero_ne_one (congrArg Subtype.val (eShrink.injective (le_antisymm h1pos h10')))
  let : IsOrderedAddMonoid α :=
    { add_le_add_left := fun a b hab c => by
        rw [add_comm a c, add_comm b c]; exact hadd_le_add_left a b hab c }
  let : ZeroLEOneClass α := ⟨le_of_lt h0_lt_1⟩
  let : IsOrderedRing α := .of_mul_nonneg hmul_nonneg
  let : IsStrictOrderedRing α := inferInstance
  have hSup := transport_order_completeness hCOF eShrink hle_iff
  obtain ⟨φ0, h0, h1, hadd, hmul, hle⟩ := exists_order_field_iso_real α hSup
  let φ : {x : ZFSet.{0} // x ∈ R} ≃ ℝ := eShrink.trans φ0
  refine ⟨φ, h0, h1, fun a b c => ?_, fun a b c => ?_, fun a b => ?_⟩
  · have h := hAddOp_iff (eShrink a) (eShrink b) (eShrink c)
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
    refine ⟨fun hc => ?_, fun hc => φ0.injective (hc.trans (hadd (eShrink a) (eShrink b)).symm)⟩
    change φ0 (eShrink c) = _
    rw [hc]
    exact hadd (eShrink a) (eShrink b)
  · have h := hMulOp_iff (eShrink a) (eShrink b) (eShrink c)
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
    refine ⟨fun hc => ?_, fun hc => φ0.injective (hc.trans (hmul (eShrink a) (eShrink b)).symm)⟩
    change φ0 (eShrink c) = _
    rw [hc]
    exact hmul (eShrink a) (eShrink b)
  · have h := (hle_iff (eShrink a) (eShrink b)).symm.trans (hle (eShrink a) (eShrink b))
    simpa [φ] using h

/-- Existence of a copy of `(ℝ, +, *, ≤, 0, 1)` inside `ZFSet.{0}` (carried on `𝒫(ω)`). -/
private lemma exists_real_copy_in_ZFSet :
    ∃ (R add mul le zero one : ZFSet.{0}),
      IsCompleteOrderedFieldZF R add mul le zero one := by
  classical
  let R : ZFSet.{0} := ZFSet.powerset (ω : Ordinal.{0}).toZFSet
  have hRcard : #(Shrink.{0, 1} {x : ZFSet.{0} // x ∈ R}) = #ℝ := by
    rw [Cardinal.mk_real]
    exact zfSet_card_powerset_omega
  obtain ⟨φ0⟩ := Cardinal.eq.mp hRcard
  let φ : {x : ZFSet.{0} // x ∈ R} ≃ ℝ := (equivShrink {x : ZFSet.{0} // x ∈ R}).trans φ0
  let add : ZFSet.{0} := ZFSet.sep
    (fun p => ∃ (a b c : {x : ZFSet.{0} // x ∈ R}),
      p = ZFSet.pair (ZFSet.pair a.val b.val) c.val ∧ φ c = φ a + φ b)
    (ZFSet.prod (ZFSet.prod R R) R)
  let mul : ZFSet.{0} := ZFSet.sep
    (fun p => ∃ (a b c : {x : ZFSet.{0} // x ∈ R}),
      p = ZFSet.pair (ZFSet.pair a.val b.val) c.val ∧ φ c = φ a * φ b)
    (ZFSet.prod (ZFSet.prod R R) R)
  let le : ZFSet.{0} := ZFSet.sep
    (fun p => ∃ (a b : {x : ZFSet.{0} // x ∈ R}), p = ZFSet.pair a.val b.val ∧ φ a ≤ φ b)
    (ZFSet.prod R R)
  let zero : ZFSet.{0} := (φ.symm 0).val
  let one : ZFSet.{0} := (φ.symm 1).val
  have hadd_mem : ∀ (a b c : {x : ZFSet.{0} // x ∈ R}),
      ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ add ↔ φ c = φ a + φ b := fun a b c => by
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_, a', b', c', hEq, hsum⟩
      have h1 := ZFSet.pair_inj.mp hEq
      have h2 := ZFSet.pair_inj.mp h1.1
      have ha : a = a' := Subtype.ext h2.1
      have hb : b = b' := Subtype.ext h2.2
      have hc : c = c' := Subtype.ext h1.2
      rw [ha, hb, hc]; exact hsum
    · intro hsum
      exact ⟨ZFSet.mem_prod.mpr ⟨ZFSet.pair a.val b.val,
        ZFSet.mem_prod.mpr ⟨a.val, a.property, b.val, b.property, rfl⟩,
        c.val, c.property, rfl⟩, a, b, c, rfl, hsum⟩
  have hmul_mem : ∀ (a b c : {x : ZFSet.{0} // x ∈ R}),
      ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ mul ↔ φ c = φ a * φ b := fun a b c => by
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_, a', b', c', hEq, hprod⟩
      have h1 := ZFSet.pair_inj.mp hEq
      have h2 := ZFSet.pair_inj.mp h1.1
      have ha : a = a' := Subtype.ext h2.1
      have hb : b = b' := Subtype.ext h2.2
      have hc : c = c' := Subtype.ext h1.2
      rw [ha, hb, hc]; exact hprod
    · intro hprod
      exact ⟨ZFSet.mem_prod.mpr ⟨ZFSet.pair a.val b.val,
        ZFSet.mem_prod.mpr ⟨a.val, a.property, b.val, b.property, rfl⟩,
        c.val, c.property, rfl⟩, a, b, c, rfl, hprod⟩
  have hle_mem : ∀ (a b : {x : ZFSet.{0} // x ∈ R}),
      ZFSet.pair a.val b.val ∈ le ↔ φ a ≤ φ b := fun a b => by
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_, a', b', hEq, hle⟩
      have h1 := ZFSet.pair_inj.mp hEq
      have ha : a = a' := Subtype.ext h1.1
      have hb : b = b' := Subtype.ext h1.2
      rw [ha, hb]; exact hle
    · intro hle
      exact ⟨ZFSet.mem_prod.mpr ⟨a.val, a.property, b.val, b.property, rfl⟩, a, b, rfl, hle⟩
  refine ⟨R, add, mul, le, zero, one, ?_⟩
  exact
    { add_fn := ⟨fun p hp => (ZFSet.mem_sep.mp hp).1, fun p hp => by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hp
        refine ⟨(φ.symm (φ ⟨a, ha⟩ + φ ⟨b, hb⟩)).val,
          (hadd_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp), fun y hy => ?_⟩
        have hyR : y ∈ R := by
          obtain ⟨_, _, c', hc'R, hEq⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hy).1
          exact (ZFSet.pair_inj.mp hEq).2 ▸ hc'R
        have h1 := (hadd_mem ⟨a, ha⟩ ⟨b, hb⟩ ⟨y, hyR⟩).mp hy
        exact congrArg Subtype.val (φ.injective (show φ ⟨y, hyR⟩ = φ (φ.symm (φ ⟨a, ha⟩ + φ ⟨b,
          hb⟩)) by
          rw [Equiv.apply_symm_apply]; exact h1))⟩
      mul_fn := ⟨fun p hp => (ZFSet.mem_sep.mp hp).1, fun p hp => by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hp
        refine ⟨(φ.symm (φ ⟨a, ha⟩ * φ ⟨b, hb⟩)).val,
          (hmul_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp), fun y hy => ?_⟩
        have hyR : y ∈ R := by
          obtain ⟨_, _, c', hc'R, hEq⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hy).1
          exact (ZFSet.pair_inj.mp hEq).2 ▸ hc'R
        have h1 := (hmul_mem ⟨a, ha⟩ ⟨b, hb⟩ ⟨y, hyR⟩).mp hy
        exact congrArg Subtype.val (φ.injective (show φ ⟨y, hyR⟩ = φ (φ.symm (φ ⟨a, ha⟩ * φ ⟨b,
          hb⟩)) by
          rw [Equiv.apply_symm_apply]; exact h1))⟩
      le_sub := fun p hp => (ZFSet.mem_sep.mp hp).1
      zero_mem := (φ.symm 0).property
      one_mem := (φ.symm 1).property
      zero_ne_one := fun hEq => zero_ne_one (φ.symm.injective (Subtype.ext hEq))
      add_assoc := fun a ha b hb c hc =>
        ⟨(φ.symm (φ ⟨a, ha⟩ + φ ⟨b, hb⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨b, hb⟩ + φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨a, ha⟩ + φ ⟨b, hb⟩ + φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (hadd_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp),
         (hadd_mem _ ⟨c, hc⟩ _).mpr (by simp),
         (hadd_mem ⟨b, hb⟩ ⟨c, hc⟩ _).mpr (by simp),
         (hadd_mem ⟨a, ha⟩ _ _).mpr (by simp [add_assoc])⟩
      add_comm := fun a ha b hb =>
        ⟨(φ.symm (φ ⟨a, ha⟩ + φ ⟨b, hb⟩)).val, (φ.symm _).property,
         (hadd_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp),
         (hadd_mem ⟨b, hb⟩ ⟨a, ha⟩ _).mpr (by simp [add_comm])⟩
      mul_assoc := fun a ha b hb c hc =>
        ⟨(φ.symm (φ ⟨a, ha⟩ * φ ⟨b, hb⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨b, hb⟩ * φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨a, ha⟩ * φ ⟨b, hb⟩ * φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (hmul_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp),
         (hmul_mem _ ⟨c, hc⟩ _).mpr (by simp),
         (hmul_mem ⟨b, hb⟩ ⟨c, hc⟩ _).mpr (by simp),
         (hmul_mem ⟨a, ha⟩ _ _).mpr (by simp [mul_assoc])⟩
      mul_comm := fun a ha b hb =>
        ⟨(φ.symm (φ ⟨a, ha⟩ * φ ⟨b, hb⟩)).val, (φ.symm _).property,
         (hmul_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp),
         (hmul_mem ⟨b, hb⟩ ⟨a, ha⟩ _).mpr (by simp [mul_comm])⟩
      distrib := fun a ha b hb c hc =>
        ⟨(φ.symm (φ ⟨b, hb⟩ + φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨a, ha⟩ * φ ⟨b, hb⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨a, ha⟩ * φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨a, ha⟩ * (φ ⟨b, hb⟩ + φ ⟨c, hc⟩))).val, (φ.symm _).property,
         (hadd_mem ⟨b, hb⟩ ⟨c, hc⟩ _).mpr (by simp),
         (hmul_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp),
         (hmul_mem ⟨a, ha⟩ ⟨c, hc⟩ _).mpr (by simp),
         (hmul_mem ⟨a, ha⟩ _ _).mpr (by simp),
         (hadd_mem _ _ _).mpr (by simp [mul_add])⟩
      add_zero := fun a ha => (hadd_mem ⟨a, ha⟩ (φ.symm 0) ⟨a, ha⟩).mpr (by simp)
      mul_one := fun a ha => (hmul_mem ⟨a, ha⟩ (φ.symm 1) ⟨a, ha⟩).mpr (by simp)
      add_inv := fun a ha =>
        ⟨(φ.symm (-φ ⟨a, ha⟩)).val, (φ.symm _).property,
         (hadd_mem ⟨a, ha⟩ _ (φ.symm 0)).mpr (by simp)⟩
      mul_inv := fun a ha hne =>
        have hφne : φ ⟨a, ha⟩ ≠ 0 := fun h0 =>
          hne (congrArg Subtype.val (φ.injective (show φ ⟨a, ha⟩ = φ (φ.symm 0) by
            rw [Equiv.apply_symm_apply]; exact h0)))
        ⟨(φ.symm (φ ⟨a, ha⟩)⁻¹).val, (φ.symm _).property,
         (hmul_mem ⟨a, ha⟩ _ (φ.symm 1)).mpr (by simp [mul_inv_cancel₀ hφne])⟩
      le_refl := fun a ha => (hle_mem ⟨a, ha⟩ ⟨a, ha⟩).mpr le_rfl
      le_antisymm := fun a ha b hb h1 h2 => congrArg Subtype.val (φ.injective
        (le_antisymm ((hle_mem ⟨a, ha⟩ ⟨b, hb⟩).mp h1) ((hle_mem ⟨b, hb⟩ ⟨a, ha⟩).mp h2)))
      le_trans := fun a ha b hb c hc h1 h2 => (hle_mem ⟨a, ha⟩ ⟨c, hc⟩).mpr
        (le_trans ((hle_mem ⟨a, ha⟩ ⟨b, hb⟩).mp h1) ((hle_mem ⟨b, hb⟩ ⟨c, hc⟩).mp h2))
      le_total := fun a ha b hb => by
        rcases le_total (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) with h | h
        · exact Or.inl ((hle_mem ⟨a, ha⟩ ⟨b, hb⟩).mpr h)
        · exact Or.inr ((hle_mem ⟨b, hb⟩ ⟨a, ha⟩).mpr h)
      le_add := fun a ha b hb c hc hab =>
        ⟨(φ.symm (φ ⟨a, ha⟩ + φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (φ.symm (φ ⟨b, hb⟩ + φ ⟨c, hc⟩)).val, (φ.symm _).property,
         (hadd_mem ⟨a, ha⟩ ⟨c, hc⟩ _).mpr (by simp),
         (hadd_mem ⟨b, hb⟩ ⟨c, hc⟩ _).mpr (by simp),
         (hle_mem _ _).mpr (by
           simp only [Equiv.apply_symm_apply]
           exact add_le_add_left ((hle_mem ⟨a, ha⟩ ⟨b, hb⟩).mp hab) _)⟩
      le_mul := fun a ha b hb ha0 hb0 =>
        ⟨(φ.symm (φ ⟨a, ha⟩ * φ ⟨b, hb⟩)).val, (φ.symm _).property,
         (hmul_mem ⟨a, ha⟩ ⟨b, hb⟩ _).mpr (by simp),
         (hle_mem (φ.symm 0) _).mpr (by
           simp only [Equiv.apply_symm_apply]
           exact mul_nonneg (by simpa using (hle_mem (φ.symm 0) ⟨a, ha⟩).mp ha0)
             (by simpa using (hle_mem (φ.symm 0) ⟨b, hb⟩).mp hb0))⟩
      dedekind := fun S hSR ⟨x0, hx0⟩ ⟨u0, hu0R, hu0⟩ => by
        let Sreal : Set ℝ := {r : ℝ | (φ.symm r).val ∈ S}
        have hSne : Sreal.Nonempty := ⟨φ ⟨x0, hSR hx0⟩, by simpa [Sreal] using hx0⟩
        have hSbdd : BddAbove Sreal := ⟨φ ⟨u0, hu0R⟩, fun r hr =>
          (hle_mem (φ.symm r) ⟨u0, hu0R⟩).mp (hu0 (φ.symm r).val hr) |> fun h => by simpa using h⟩
        refine ⟨(φ.symm (sSup Sreal)).val, (φ.symm _).property, ?_, ?_⟩
        · intro x hx
          have hle : φ ⟨x, hSR hx⟩ ≤ sSup Sreal := le_csSup hSbdd (by simpa [Sreal] using hx)
          exact (hle_mem ⟨x, hSR hx⟩ (φ.symm (sSup Sreal))).mpr (by simpa using hle)
        · intro u huR hu_ub
          have hle : sSup Sreal ≤ φ ⟨u, huR⟩ := csSup_le hSne fun r hr => by
            have := (hle_mem (φ.symm r) ⟨u, huR⟩).mp (hu_ub (φ.symm r).val hr)
            simpa using this
          exact (hle_mem (φ.symm (sSup Sreal)) ⟨u, huR⟩).mpr (by simpa using hle) }

/-- Canonical von Neumann finite ordinal `n` in `ZFSet.{0}`. -/
private noncomputable def zfNat (n : ℕ) : ZFSet.{0} := (n : Ordinal.{0}).toZFSet

private lemma zfNat_inj {a b : ℕ} (h : zfNat a = zfNat b) : a = b := by
  have h1 : (a : Ordinal.{0}) = (b : Ordinal.{0}) := by
    have := congrArg ZFSet.rank h
    rwa [zfNat, zfNat, Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at this
  exact Nat.cast_injective h1

private lemma zfNat_mem_omega (n : ℕ) : zfNat n ∈ (ω : Ordinal.{0}).toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

private lemma mem_omega_iff_zfNat {z : ZFSet.{0}} :
    z ∈ (ω : Ordinal.{0}).toZFSet ↔ ∃ n : ℕ, z = zfNat n := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

private lemma zfNat_mem_zfNat {k m : ℕ} : zfNat k ∈ zfNat m ↔ k < m := by
  simp only [zfNat, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]

private lemma mem_zfNat_iff {m : ℕ} {z : ZFSet.{0}} :
    z ∈ zfNat m ↔ ∃ k < m, z = zfNat k := by
  simp only [zfNat, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (lt_trans ha (Ordinal.natCast_lt_omega0 m))
    exact ⟨k, Nat.cast_lt.mp ha, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Nat.cast_lt.mpr hk, rfl⟩

private lemma zfNat_succ_mem {k : ℕ} (z : ZFSet.{0}) :
    z ∈ zfNat (k + 1) ↔ z ∈ zfNat k ∨ z = zfNat k := by
  rw [mem_zfNat_iff, mem_zfNat_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact Or.inl ⟨j, hlt, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩

private lemma zfNat_zero_eq_empty : zfNat 0 = ∅ := by
  ext z; rw [mem_zfNat_iff]; simp

/-- Semantic partial-sum sequence predicate in `ZFSet.{u}` corresponding to `isSqDistSeqF`. -/
private def IsSqDistSeqZF (s dim R add mul zero x y : ZFSet.{u}) : Prop :=
  (∃ sn, (∀ z, z ∈ sn ↔ z ∈ dim ∨ z = dim) ∧ ZFSet.IsFunc sn R s) ∧
  (∀ e, (∀ a, a ∉ e) → ZFSet.pair e zero ∈ s) ∧
  (∀ i ∈ dim, ∀ j, (∀ z, z ∈ j ↔ z ∈ i ∨ z = i) →
    ∃ xi ∈ R, ∃ yi ∈ R, ∃ d ∈ R, ∃ d2 ∈ R, ∃ si ∈ R, ∃ sj ∈ R,
      ZFSet.pair i xi ∈ x ∧ ZFSet.pair i yi ∈ y ∧
      ZFSet.pair (ZFSet.pair yi d) xi ∈ add ∧ ZFSet.pair (ZFSet.pair d d) d2 ∈ mul ∧
      ZFSet.pair i si ∈ s ∧ ZFSet.pair (ZFSet.pair si d2) sj ∈ add ∧ ZFSet.pair j sj ∈ s)

private lemma zfSet_realize_isSqDistSeqF {m : ℕ} (s dim R add mul zero x y : Fin m)
    (v : Empty → ZFSet.{u}) (xs : Fin m → ZFSet.{u}) :
    (isSqDistSeqF s dim R add mul zero x y).Realize v xs ↔
      IsSqDistSeqZF (xs s) (xs dim) (xs R) (xs add) (xs mul) (xs zero) (xs x) (xs y) := by
  simp only [isSqDistSeqF, IsSqDistSeqZF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_isSuccOrdF,
    zfSet_realize_isFuncF, realize_emptyF, zfSet_realize_memOpairF, realize_ballF,
    realize_bexF, zfSet_realize_binOpAppF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc,
    zfSet_mem_iff, and_assoc]
  have hsnoc : ∀ (i j xi yi d d2 si sj : ZFSet.{u}),
      let ys : Fin (m + 8) → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs i) j)
          xi) yi) d) d2) si) sj
      ys ⟨m, by omega⟩ = i ∧ ys ⟨m + 1, by omega⟩ = j ∧ ys ⟨m + 2, by omega⟩ = xi ∧
      ys ⟨m + 3, by omega⟩ = yi ∧ ys ⟨m + 4, by omega⟩ = d ∧ ys ⟨m + 5, by omega⟩ = d2 ∧
      ys ⟨m + 6, by omega⟩ = si ∧ ys ⟨m + 7, by omega⟩ = sj := fun i j xi yi d d2 si sj => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi j hj => ?_⟩
    obtain ⟨xi, hxi, yi, hyi, d, hd, d2, hd2, si, hsi, sj, hsj,
      e1, e2, e3, e4, e5, e6, e7⟩ := h3 i hi j hj
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := hsnoc i j xi yi d d2 si sj
    exact ⟨xi, hxi, yi, hyi, d, hd, d2, hd2, si, hsi, sj, hsj,
      by rwa [s0, s2] at e1, by rwa [s0, s3] at e2, by rwa [s3, s4, s2] at e3,
      by rwa [s4, s5] at e4, by rwa [s0, s6] at e5, by rwa [s6, s5, s7] at e6,
      by rwa [s1, s7] at e7⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi j hj => ?_⟩
    obtain ⟨xi, hxi, yi, hyi, d, hd, d2, hd2, si, hsi, sj, hsj,
      e1, e2, e3, e4, e5, e6, e7⟩ := h3 i hi j hj
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := hsnoc i j xi yi d d2 si sj
    exact ⟨xi, hxi, yi, hyi, d, hd, d2, hd2, si, hsi, sj, hsj,
      by rwa [s0, s2], by rwa [s0, s3], by rwa [s3, s4, s2],
      by rwa [s4, s5], by rwa [s0, s6], by rwa [s6, s5, s7], by rwa [s1, s7]⟩

/-- Semantic squared-distance equality predicate in `ZFSet.{u}`. -/
private def SqDistEqZF (dim R add mul zero x y u v : ZFSet.{u}) : Prop :=
  ∃ s1 s2, ∃ val ∈ R,
    IsSqDistSeqZF s1 dim R add mul zero x y ∧
    IsSqDistSeqZF s2 dim R add mul zero u v ∧
    ZFSet.pair dim val ∈ s1 ∧ ZFSet.pair dim val ∈ s2

private lemma zfSet_realize_sqDistEqF {m : ℕ} (dim R add mul zero x y u v : Fin m)
    (fv : Empty → ZFSet.{u}) (xs : Fin m → ZFSet.{u}) :
    (sqDistEqF dim R add mul zero x y u v).Realize fv xs ↔
      SqDistEqZF (xs dim) (xs R) (xs add) (xs mul) (xs zero) (xs x) (xs y) (xs u) (xs v) := by
  simp only [sqDistEqF, SqDistEqZF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bexF, zfSet_realize_isSqDistSeqF, zfSet_realize_memOpairF, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff, and_assoc]

/-- Semantic `E1127Dim` predicate in `ZFSet.{u}`. -/
private def E1127DimZF (dim w R add mul zero : ZFSet.{u}) : Prop :=
  ∃ Rn, (∀ f, f ∈ Rn ↔ ZFSet.IsFunc dim R f) ∧
    ∃ c, ZFSet.IsFunc Rn w c ∧
      ∀ x ∈ Rn, ∀ y ∈ Rn, ∀ u ∈ Rn, ∀ v ∈ Rn, ∀ k ∈ w,
        ZFSet.pair x k ∈ c → ZFSet.pair y k ∈ c → ZFSet.pair u k ∈ c → ZFSet.pair v k ∈ c →
        x ≠ y → u ≠ v → SqDistEqZF dim R add mul zero x y u v →
        (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private lemma zfSet_realize_E1127DimF {m : ℕ} (dim w R add mul zero : Fin m)
    (fv : Empty → ZFSet.{u}) (xs : Fin m → ZFSet.{u}) :
    (E1127DimF dim w R add mul zero).Realize fv xs ↔
      E1127DimZF (xs dim) (xs w) (xs R) (xs add) (xs mul) (xs zero) := by
  simp only [E1127DimF, E1127DimZF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_isFuncSpaceF, zfSet_realize_isFuncF, realize_ballF, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_sup, zfSet_realize_memOpairF,
    zfSet_realize_sqDistEqF, realize_eqF, z0, z1, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]
  have hsnoc : ∀ (Rn c x y u v k : ZFSet.{u}),
      let ys : Fin (m + 7) → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs Rn) c) x) y) u) v) k
      ys ⟨m, by omega⟩ = Rn ∧ ys ⟨m + 1, by omega⟩ = c ∧ ys ⟨m + 2, by omega⟩ = x ∧
      ys ⟨m + 3, by omega⟩ = y ∧ ys ⟨m + 4, by omega⟩ = u ∧ ys ⟨m + 5, by omega⟩ = v ∧
      ys ⟨m + 6, by omega⟩ = k := fun Rn c x y u v k => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
          fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
    · rw [fin_snoc_mk_eq]
  have hsnoc3 : ∀ (Rn c x : ZFSet.{u}) (h : m < m + 3),
      (Fin.snoc (Fin.snoc (Fin.snoc xs Rn) c) x : Fin (m + 3) → ZFSet.{u}) ⟨m, h⟩ = Rn :=
        fun Rn c x _ => by
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  have hsnoc4 : ∀ (Rn c x y : ZFSet.{u}) (h : m < m + 4),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs Rn) c) x) y : Fin (m + 4) → ZFSet.{u}) ⟨m, h⟩ =
        Rn := fun Rn c x y _ => by
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  have hsnoc5 : ∀ (Rn c x y u : ZFSet.{u}) (h : m < m + 5),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs Rn) c) x) y) u : Fin (m + 5) →
        ZFSet.{u}) ⟨m, h⟩ = Rn := fun Rn c x y u _ => by
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  constructor
  · rintro ⟨Rn, hRn, c, hcFn, hcol⟩
    refine ⟨Rn, hRn, c, hcFn, fun x hx y hy u hu v hv k hk hcx hcy hcu hcv hxy huv hsq => ?_⟩
    have h1 := hcol x hx y (by rwa [hsnoc3]) u (by rwa [hsnoc4]) v (by rwa [hsnoc5]) k hk
    obtain ⟨_, e1, e2, e3, e4, e5, e6⟩ := hsnoc Rn c x y u v k
    rw [e1, e2, e3, e4, e5, e6] at h1
    exact h1 ⟨⟨⟨⟨⟨⟨hcx, hcy⟩, hcu⟩, hcv⟩, hxy⟩, huv⟩, hsq⟩
  · rintro ⟨Rn, hRn, c, hcFn, hcol⟩
    refine ⟨Rn, hRn, c, hcFn, fun x hx y hy u hu v hv k hk => ?_⟩
    rw [hsnoc3] at hy; rw [hsnoc4] at hu; rw [hsnoc5] at hv
    obtain ⟨_, e1, e2, e3, e4, e5, e6⟩ := hsnoc Rn c x y u v k
    rw [e1, e2, e3, e4, e5, e6]
    rintro ⟨⟨⟨⟨⟨⟨hcx, hcy⟩, hcu⟩, hcv⟩, hxy⟩, huv⟩, hsq⟩
    exact hcol x hx y hy u hu v hv k hk hcx hcy hcu hcv hxy huv hsq

private lemma sqDistEqZF_iff_dist
    {R add mul zero Rn : ZFSet.{0}} (hzR : zero ∈ R)
    (φ : {x : ZFSet.{0} // x ∈ R} ≃ ℝ)
    (hφ0 : φ ⟨zero, hzR⟩ = 0)
    (hadd : ∀ a b c : {x : ZFSet.{0} // x ∈ R},
      ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ add ↔ φ c = φ a + φ b)
    (hmul : ∀ a b c : {x : ZFSet.{0} // x ∈ R},
      ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ mul ↔ φ c = φ a * φ b)
    {n : ℕ} (ψ : {f : ZFSet.{0} // f ∈ Rn} ≃ EuclideanSpace ℝ (Fin n))
    (hto_pair : ∀ (f : {f : ZFSet.{0} // f ∈ Rn}) (i : Fin n) (y : ZFSet.{0}) (hyR : y ∈ R),
      ZFSet.pair (zfNat i.val) y ∈ f.val ↔ φ ⟨y, hyR⟩ = (ψ f).ofLp i) :
    ∀ (x y u v : {f : ZFSet.{0} // f ∈ Rn}),
    SqDistEqZF (zfNat n) R add mul zero x.val y.val u.val v.val ↔
    dist (ψ x) (ψ y) = dist (ψ u) (ψ v) := by
  classical
  have hstep_sum : ∀ (x y : {f : ZFSet.{0} // f ∈ Rn}) (k : ℕ) (hkn : k < n),
      (∑ i : Fin n, if i.val < k then ((ψ x).ofLp i - (ψ y).ofLp i) ^ 2 else 0) +
      ((ψ x).ofLp ⟨k, hkn⟩ - (ψ y).ofLp ⟨k, hkn⟩) ^ 2 =
      ∑ i : Fin n, if i.val < k + 1 then ((ψ x).ofLp i - (ψ y).ofLp i) ^ 2 else 0 := by
    intro x y k hkn
    symm
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin n => if i.val < k + 1 then ((ψ x).ofLp i - (ψ y).ofLp i) ^ 2 else 0)
      (Finset.mem_univ (⟨k, hkn⟩ : Fin n))]
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [add_comm]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin n => if i.val < k then ((ψ x).ofLp i - (ψ y).ofLp i) ^ 2 else 0)
      (Finset.mem_univ (⟨k, hkn⟩ : Fin n))]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.val ≠ k := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    have hiff : i.val < k + 1 ↔ i.val < k := by omega
    simp [hiff]
  have hsqSeq_spec : ∀ (x y : {f : ZFSet.{0} // f ∈ Rn}) (s : ZFSet.{0}),
      IsSqDistSeqZF s (zfNat n) R add mul zero x.val y.val →
      ∀ (k : ℕ) (hk : k ≤ n), ∃ val : {r : ZFSet.{0} // r ∈ R},
        ZFSet.pair (zfNat k) val.val ∈ s ∧
        φ val = ∑ i : Fin n, if i.val < k then ((ψ x).ofLp i - (ψ y).ofLp i) ^ 2 else 0 := by
    intro x y s ⟨⟨sn, hsn, hsFn⟩, hs0, hsStep⟩ k hk
    have hsn_eq : sn = zfNat (n + 1) := by ext z; rw [hsn z, zfNat_succ_mem]
    subst hsn_eq
    induction k with
    | zero =>
      refine ⟨⟨zero, hzR⟩, ?_, by simp [hφ0]⟩
      rw [zfNat_zero_eq_empty]
      exact hs0 ∅ (fun a ha => ZFSet.notMem_empty a ha)
    | succ k ih =>
      obtain ⟨prev, hprev_mem, hprev_val⟩ := ih (Nat.le_of_succ_le hk)
      have hkn : k < n := hk
      obtain ⟨xi, hxiR, yi, hyiR, d, hdR, d2, hd2R, si, hsiR, sj, hsjR,
        hxi_m, hyi_m, hd_add, hd2_mul, hsi_m, hsj_add, hsj_m⟩ :=
        hsStep (zfNat k) (zfNat_mem_zfNat.mpr hkn) (zfNat (k + 1)) zfNat_succ_mem
      have hsi_eq : (⟨si, hsiR⟩ : {r : ZFSet.{0} // r ∈ R}) = prev := by
        obtain ⟨_, _, huniq⟩ := hsFn.2 (zfNat k) (zfNat_mem_zfNat.mpr (by omega))
        exact Subtype.ext ((huniq si hsi_m).trans (huniq prev.val hprev_mem).symm)
      have hxi_val : φ ⟨xi, hxiR⟩ = (ψ x).ofLp ⟨k, hkn⟩ := (hto_pair x ⟨k, hkn⟩ xi hxiR).mp hxi_m
      have hyi_val : φ ⟨yi, hyiR⟩ = (ψ y).ofLp ⟨k, hkn⟩ := (hto_pair y ⟨k, hkn⟩ yi hyiR).mp hyi_m
      have hd_val : φ ⟨d, hdR⟩ = (ψ x).ofLp ⟨k, hkn⟩ - (ψ y).ofLp ⟨k, hkn⟩ := by
        have h := (hadd ⟨yi, hyiR⟩ ⟨d, hdR⟩ ⟨xi, hxiR⟩).mp hd_add
        linarith
      have hd2_val : φ ⟨d2, hd2R⟩ = ((ψ x).ofLp ⟨k, hkn⟩ - (ψ y).ofLp ⟨k, hkn⟩) ^ 2 := by
        have h := (hmul ⟨d, hdR⟩ ⟨d, hdR⟩ ⟨d2, hd2R⟩).mp hd2_mul
        rw [h, hd_val, sq]
      have hsj_val : φ ⟨sj, hsjR⟩ = φ prev + ((ψ x).ofLp ⟨k, hkn⟩ - (ψ y).ofLp ⟨k, hkn⟩) ^ 2 := by
        have h := (hadd ⟨si, hsiR⟩ ⟨d2, hd2R⟩ ⟨sj, hsjR⟩).mp hsj_add
        rw [h, hsi_eq, hd2_val]
      refine ⟨⟨sj, hsjR⟩, hsj_m, ?_⟩
      rw [hsj_val, hprev_val]
      exact hstep_sum x y k hkn
  have hsqSeq_exists : ∀ (x y : {f : ZFSet.{0} // f ∈ Rn}),
      ∃ s : ZFSet.{0},
        IsSqDistSeqZF s (zfNat n) R add mul zero x.val y.val ∧
        ZFSet.pair (zfNat n) (φ.symm (sqDist (ψ x).ofLp (ψ y).ofLp)).val ∈ s := by
    intro x y
    let psum : ℕ → ℝ := fun k => ∑ i : Fin n, if i.val < k then ((ψ x).ofLp i - (ψ y).ofLp i) ^ 2
      else 0
    let s : ZFSet.{0} := ZFSet.sep
      (fun p => ∃ k < n + 1, p = ZFSet.pair (zfNat k) (φ.symm (psum k)).val)
      (ZFSet.prod (zfNat (n + 1)) R)
    have hs_mem : ∀ k < n + 1, ZFSet.pair (zfNat k) (φ.symm (psum k)).val ∈ s := fun k hk =>
      ZFSet.mem_sep.mpr
        ⟨ZFSet.mem_prod.mpr ⟨_, zfNat_mem_zfNat.mpr hk, _, (φ.symm _).property, rfl⟩, k, hk, rfl⟩
    refine ⟨s, ⟨⟨zfNat (n + 1), zfNat_succ_mem,
      ⟨fun p hp => (ZFSet.mem_sep.mp hp).1, fun z hz => by
        obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hz
        refine ⟨(φ.symm (psum k)).val, hs_mem k hk, fun w hw => ?_⟩
        obtain ⟨k', _, hEq⟩ := (ZFSet.mem_sep.mp hw).2
        have h1 := ZFSet.pair_inj.mp hEq
        have hk' : k = k' := zfNat_inj h1.1
        subst hk'; exact h1.2⟩⟩, ?_, ?_⟩, ?_⟩
    · intro e he
      have he0 : e = zfNat 0 := by rw [zfNat_zero_eq_empty]; exact ZFSet.ext fun z => by simp [he z]
      have hpsum0 : psum 0 = 0 := by simp [psum]
      have hz_eq : (φ.symm (psum 0)).val = zero :=
        congrArg Subtype.val (φ.injective (show φ (φ.symm (psum 0)) = φ ⟨zero, hzR⟩ by
          rw [Equiv.apply_symm_apply, hpsum0, hφ0]))
      rw [he0, ← hz_eq]
      exact hs_mem 0 (Nat.zero_lt_succ n)
    · intro i hi j hj
      obtain ⟨k, hkn, rfl⟩ := mem_zfNat_iff.mp hi
      have hj_eq : j = zfNat (k + 1) := by ext z; rw [hj z, zfNat_succ_mem]
      subst hj_eq
      let xi := φ.symm ((ψ x).ofLp ⟨k, hkn⟩)
      let yi := φ.symm ((ψ y).ofLp ⟨k, hkn⟩)
      let d := φ.symm ((ψ x).ofLp ⟨k, hkn⟩ - (ψ y).ofLp ⟨k, hkn⟩)
      let d2 := φ.symm (((ψ x).ofLp ⟨k, hkn⟩ - (ψ y).ofLp ⟨k, hkn⟩) ^ 2)
      let si := φ.symm (psum k)
      let sj := φ.symm (psum (k + 1))
      refine ⟨xi.val, xi.property, yi.val, yi.property, d.val, d.property, d2.val, d2.property,
        si.val, si.property, sj.val, sj.property,
        (hto_pair x ⟨k, hkn⟩ xi.val xi.property).mpr (by simp [xi]),
        (hto_pair y ⟨k, hkn⟩ yi.val yi.property).mpr (by simp [yi]),
        (hadd yi d xi).mpr (by simp [xi, yi, d]),
        (hmul d d d2).mpr (by simp [d, d2, sq]),
        hs_mem k (by omega),
        (hadd si d2 sj).mpr (by
          simp only [si, d2, sj, Equiv.apply_symm_apply, psum]
          exact (hstep_sum x y k hkn).symm),
        hs_mem (k + 1) (by omega)⟩
    · have hpn : psum n = sqDist (ψ x).ofLp (ψ y).ofLp := by
        unfold psum sqDist
        refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
      rw [← hpn]
      exact hs_mem n (Nat.lt_succ_self n)
  intro x y u v
  rw [euclidean_dist_eq_iff_sqDist_eq]
  constructor
  · rintro ⟨s1, s2, val, hvalR, hs1, hs2, h1m, h2m⟩
    obtain ⟨v1, hv1_m, hv1_val⟩ := hsqSeq_spec x y s1 hs1 n le_rfl
    obtain ⟨v2, hv2_m, hv2_val⟩ := hsqSeq_spec u v s2 hs2 n le_rfl
    have hs1_uniq : v1.val = val := by
      obtain ⟨sn, hsn, hsFn⟩ := hs1.1
      have hsn_eq : sn = zfNat (n + 1) := by ext z; rw [hsn z, zfNat_succ_mem]
      subst hsn_eq
      obtain ⟨_, _, huniq⟩ := hsFn.2 (zfNat n) (zfNat_mem_zfNat.mpr (Nat.lt_succ_self n))
      exact (huniq v1.val hv1_m).trans (huniq val h1m).symm
    have hs2_uniq : val = v2.val := by
      obtain ⟨sn, hsn, hsFn⟩ := hs2.1
      have hsn_eq : sn = zfNat (n + 1) := by ext z; rw [hsn z, zfNat_succ_mem]
      subst hsn_eq
      obtain ⟨_, _, huniq⟩ := hsFn.2 (zfNat n) (zfNat_mem_zfNat.mpr (Nat.lt_succ_self n))
      exact (huniq val h2m).trans (huniq v2.val hv2_m).symm
    have hv12 : v1 = v2 := Subtype.ext (hs1_uniq.trans hs2_uniq)
    have heq1 : φ v1 = sqDist (ψ x).ofLp (ψ y).ofLp := by
      rw [hv1_val]; unfold sqDist; refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have heq2 : φ v2 = sqDist (ψ u).ofLp (ψ v).ofLp := by
      rw [hv2_val]; unfold sqDist; refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [← heq1, ← heq2, hv12]
  · intro hsq
    obtain ⟨s1, hs1, h1m⟩ := hsqSeq_exists x y
    obtain ⟨s2, hs2, h2m⟩ := hsqSeq_exists u v
    exact ⟨s1, s2, (φ.symm (sqDist (ψ x).ofLp (ψ y).ofLp)).val, (φ.symm _).property,
      hs1, hs2, h1m, hsq ▸ h2m⟩

/-- Exact equivalence between `E1127DimZF (zfNat n) ...` and `Erdos1127Dim n`. -/
private lemma E1127DimZF_iff_erdos1127Dim
    {R add mul zero : ZFSet.{0}} (hzR : zero ∈ R)
    (φ : {x : ZFSet.{0} // x ∈ R} ≃ ℝ)
    (hφ0 : φ ⟨zero, hzR⟩ = 0)
    (hadd : ∀ a b c : {x : ZFSet.{0} // x ∈ R},
      ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ add ↔ φ c = φ a + φ b)
    (hmul : ∀ a b c : {x : ZFSet.{0} // x ∈ R},
      ZFSet.pair (ZFSet.pair a.val b.val) c.val ∈ mul ↔ φ c = φ a * φ b)
    (n : ℕ) :
    E1127DimZF (zfNat n) (ω : Ordinal.{0}).toZFSet R add mul zero ↔ Erdos1127Dim n := by
  classical
  let Rn : ZFSet.{0} := ZFSet.funs (zfNat n) R
  have hRn_spec : ∀ f : ZFSet.{0}, f ∈ Rn ↔ ZFSet.IsFunc (zfNat n) R f := fun f => ZFSet.mem_funs
  have hval_in_R : ∀ (f : ZFSet.{0}), ZFSet.IsFunc (zfNat n) R f →
      ∀ (i y : ZFSet.{0}), ZFSet.pair i y ∈ f → y ∈ R := fun f hf i y hiy => by
    obtain ⟨_, _, y', hy'R, hEq⟩ := ZFSet.mem_prod.mp (hf.1 hiy)
    exact (ZFSet.pair_inj.mp hEq).2 ▸ hy'R
  let toVec : {f : ZFSet.{0} // f ∈ Rn} → EuclideanSpace ℝ (Fin n) := fun f =>
    WithLp.toLp 2 fun i : Fin n =>
      have hf : ZFSet.IsFunc (zfNat n) R f.val := (hRn_spec f.val).mp f.property
      have hex := hf.2 (zfNat i.val) (zfNat_mem_zfNat.mpr i.isLt)
      φ ⟨Classical.choose hex, hval_in_R f.val hf _ _ (Classical.choose_spec hex).1⟩
  let fromVec : EuclideanSpace ℝ (Fin n) → {f : ZFSet.{0} // f ∈ Rn} := fun v =>
    ⟨ZFSet.sep (fun p => ∃ i : Fin n, p = ZFSet.pair (zfNat i.val) (φ.symm (v.ofLp i)).val)
      (ZFSet.prod (zfNat n) R),
     (hRn_spec _).mpr ⟨fun p hp => (ZFSet.mem_sep.mp hp).1, fun z hz => by
       obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hz
       refine ⟨(φ.symm (v.ofLp ⟨k, hk⟩)).val,
         ZFSet.mem_sep.mpr ⟨ZFSet.mem_prod.mpr ⟨_, hz, _, (φ.symm _).property, rfl⟩, ⟨k, hk⟩, rfl⟩,
         fun y hy => ?_⟩
       obtain ⟨i, hiEq⟩ := (ZFSet.mem_sep.mp hy).2
       have h1 := ZFSet.pair_inj.mp hiEq
       have hik : (⟨k, hk⟩ : Fin n) = i := Fin.ext (zfNat_inj h1.1)
       subst hik; exact h1.2⟩⟩
  have hto_pair : ∀ (f : {f : ZFSet.{0} // f ∈ Rn}) (i : Fin n) (y : ZFSet.{0}) (hyR : y ∈ R),
      ZFSet.pair (zfNat i.val) y ∈ f.val ↔ φ ⟨y, hyR⟩ = (toVec f).ofLp i := by
    intro f i y hyR
    have hf : ZFSet.IsFunc (zfNat n) R f.val := (hRn_spec f.val).mp f.property
    have hex := hf.2 (zfNat i.val) (zfNat_mem_zfNat.mpr i.isLt)
    constructor
    · intro hmem
      have hy_eq : y = Classical.choose hex := (Classical.choose_spec hex).2 y hmem
      have hsub : (⟨y, hyR⟩ : {x : ZFSet.{0} // x ∈ R}) =
          ⟨Classical.choose hex, hval_in_R f.val hf _ _ (Classical.choose_spec hex).1⟩ :=
        Subtype.ext hy_eq
      rw [hsub]
    · intro hφeq
      have hsub : (⟨y, hyR⟩ : {x : ZFSet.{0} // x ∈ R}) =
          ⟨Classical.choose hex, hval_in_R f.val hf _ _ (Classical.choose_spec hex).1⟩ :=
        φ.injective hφeq
      have hy_eq : y = Classical.choose hex := congrArg Subtype.val hsub
      rw [hy_eq]; exact (Classical.choose_spec hex).1
  have hleft : Function.LeftInverse fromVec toVec := fun f => by
    apply Subtype.ext
    ext p
    rw [ZFSet.mem_sep]
    have hf : ZFSet.IsFunc (zfNat n) R f.val := (hRn_spec f.val).mp f.property
    constructor
    · rintro ⟨_, i, rfl⟩
      exact (hto_pair f i _ (φ.symm _).property).mpr (by simp)
    · intro hp
      obtain ⟨z, hz, y, hyR, hEq⟩ := ZFSet.mem_prod.mp (hf.1 hp)
      subst hEq
      obtain ⟨k, hk, rfl⟩ := mem_zfNat_iff.mp hz
      refine ⟨ZFSet.mem_prod.mpr ⟨_, hz, y, hyR, rfl⟩, ⟨k, hk⟩, ?_⟩
      have h1 := (hto_pair f ⟨k, hk⟩ y hyR).mp hp
      have h2 : (⟨y, hyR⟩ : {x : ZFSet.{0} // x ∈ R}) = φ.symm ((toVec f).ofLp ⟨k, hk⟩) :=
        φ.injective (by simpa using h1)
      have hy_val : y = (φ.symm ((toVec f).ofLp ⟨k, hk⟩)).val := congrArg Subtype.val h2
      rw [hy_val]
  have hright : Function.RightInverse fromVec toVec := fun v => by
    ext i
    have hmem : ZFSet.pair (zfNat i.val) (φ.symm (v.ofLp i)).val ∈ (fromVec v).val := by
      dsimp only [fromVec]
      exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_prod.mpr ⟨zfNat i.val, zfNat_mem_zfNat.mpr i.isLt,
        (φ.symm (v.ofLp i)).val, (φ.symm (v.ofLp i)).property, rfl⟩, i, rfl⟩
    have h1 := (hto_pair (fromVec v) i _ (φ.symm (v.ofLp i)).property).mp hmem
    simpa using h1.symm
  let ψ : {f : ZFSet.{0} // f ∈ Rn} ≃ EuclideanSpace ℝ (Fin n) :=
    { toFun := toVec, invFun := fromVec, left_inv := hleft, right_inv := hright }
  have hsqDistEq_iff := sqDistEqZF_iff_dist hzR φ hφ0 hadd hmul ψ hto_pair
  constructor
  · rintro ⟨Rn', hRn', c, hcFn, hcol⟩
    have hRn'_eq : Rn' = Rn := ZFSet.ext fun f => (hRn' f).trans (hRn_spec f).symm
    subst hRn'_eq
    have hc_in_w : ∀ p : {f : ZFSet.{0} // f ∈ Rn}, ∀ k, ZFSet.pair p.val k ∈ c →
        k ∈ (ω : Ordinal.{0}).toZFSet := fun p k hpk => by
      obtain ⟨_, _, k', hk'w, hEq⟩ := ZFSet.mem_prod.mp (hcFn.1 hpk)
      exact (ZFSet.pair_inj.mp hEq).2 ▸ hk'w
    let cNat : EuclideanSpace ℝ (Fin n) → ℕ := fun p =>
      have hex := hcFn.2 (ψ.symm p).val (ψ.symm p).property
      Classical.choose (mem_omega_iff_zfNat.mp (hc_in_w (ψ.symm p) _ (Classical.choose_spec hex).1))
    have hcNat_mem : ∀ p : EuclideanSpace ℝ (Fin n),
        ZFSet.pair (ψ.symm p).val (zfNat (cNat p)) ∈ c := fun p => by
      have hex := hcFn.2 (ψ.symm p).val (ψ.symm p).property
      have hspec := Classical.choose_spec
        (mem_omega_iff_zfNat.mp (hc_in_w (ψ.symm p) _ (Classical.choose_spec hex).1))
      change ZFSet.pair (ψ.symm p).val (zfNat (Classical.choose _)) ∈ c
      rw [← hspec]
      exact (Classical.choose_spec hex).1
    refine ⟨cNat, fun k x hx y hy u hu v hv hxy huv hdist => ?_⟩
    have hkx : cNat x = k := hx
    have hky : cNat y = k := hy
    have hku : cNat u = k := hu
    have hkv : cNat v = k := hv
    have hsqF := (hsqDistEq_iff (ψ.symm x) (ψ.symm y) (ψ.symm u) (ψ.symm v)).mpr (by simpa
      using hdist)
    have hres := hcol (ψ.symm x).val (ψ.symm x).property (ψ.symm y).val (ψ.symm y).property
      (ψ.symm u).val (ψ.symm u).property (ψ.symm v).val (ψ.symm v).property
      (zfNat k) (zfNat_mem_omega k)
      (hkx ▸ hcNat_mem x) (hky ▸ hcNat_mem y) (hku ▸ hcNat_mem u) (hkv ▸ hcNat_mem v)
      (fun h => hxy (ψ.symm.injective (Subtype.ext h)))
      (fun h => huv (ψ.symm.injective (Subtype.ext h))) hsqF
    rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨ψ.symm.injective (Subtype.ext h1), ψ.symm.injective (Subtype.ext h2)⟩
    · exact Or.inr ⟨ψ.symm.injective (Subtype.ext h1), ψ.symm.injective (Subtype.ext h2)⟩
  · rintro ⟨cNat, hcNat⟩
    let c : ZFSet.{0} := ZFSet.sep
      (fun p => ∃ f : {x : ZFSet.{0} // x ∈ Rn}, p = ZFSet.pair f.val (zfNat (cNat (ψ f))))
      (ZFSet.prod Rn (ω : Ordinal.{0}).toZFSet)
    have hc_mem : ∀ (f : {x : ZFSet.{0} // x ∈ Rn}) (k : ZFSet.{0}),
        ZFSet.pair f.val k ∈ c ↔ k = zfNat (cNat (ψ f)) := fun f k => by
      rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨_, f', hEq⟩
        have h1 := ZFSet.pair_inj.mp hEq
        have hf : f = f' := Subtype.ext h1.1
        rw [hf]; exact h1.2
      · rintro rfl
        exact ⟨ZFSet.mem_prod.mpr ⟨f.val, f.property, _, zfNat_mem_omega _, rfl⟩, f, rfl⟩
    refine ⟨Rn, hRn_spec, c,
      ⟨fun p hp => (ZFSet.mem_sep.mp hp).1, fun f hf =>
        ⟨zfNat (cNat (ψ ⟨f, hf⟩)), (hc_mem ⟨f, hf⟩ _).mpr rfl,
         fun y hy => (hc_mem ⟨f, hf⟩ y).mp hy⟩⟩, ?_⟩
    intro x hx y hy u hu v hv k _ hcx hcy hcu hcv hxy huv hsqF
    have hkx := (hc_mem ⟨x, hx⟩ k).mp hcx
    have hky := (hc_mem ⟨y, hy⟩ k).mp hcy
    have hku := (hc_mem ⟨u, hu⟩ k).mp hcu
    have hkv := (hc_mem ⟨v, hv⟩ k).mp hcv
    have hdist : dist (ψ ⟨x, hx⟩) (ψ ⟨y, hy⟩) = dist (ψ ⟨u, hu⟩) (ψ ⟨v, hv⟩) :=
      (hsqDistEq_iff ⟨x, hx⟩ ⟨y, hy⟩ ⟨u, hu⟩ ⟨v, hv⟩).mp hsqF
    have hres := hcNat (cNat (ψ ⟨x, hx⟩)) (ψ ⟨x, hx⟩) rfl
      (ψ ⟨y, hy⟩) (zfNat_inj (hky.symm.trans hkx))
      (ψ ⟨u, hu⟩) (zfNat_inj (hku.symm.trans hkx))
      (ψ ⟨v, hv⟩) (zfNat_inj (hkv.symm.trans hkx))
      (fun h => hxy (congrArg Subtype.val (ψ.injective h)))
      (fun h => huv (congrArg Subtype.val (ψ.injective h))) hdist
    rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Subtype.val (ψ.injective h1), congrArg Subtype.val (ψ.injective h2)⟩
    · exact Or.inr ⟨congrArg Subtype.val (ψ.injective h1), congrArg Subtype.val (ψ.injective h2)⟩

/-- **Faithfulness of `erdos1127Sentence`**:
`(ZFSet.{0} ⊨ erdos1127Sentence) ↔ Erdos1127Statement`. -/
theorem erdos1127_sentence_faithful :
    (ZFSet.{0} ⊨ erdos1127Sentence) ↔ Erdos1127Statement := by
  simp only [erdos1127Sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_ballF, BoundedFormula.realize_not, realize_emptyF,
    zfSet_realize_isCompleteOrderedFieldF, zfSet_realize_isOmegaF, zfSet_realize_E1127DimF,
    z0, z1, z2, z3, z4, z5, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]
  have hsnoc0 : ∀ (xs0 : Fin 0 → ZFSet.{0}) (R add mul le zero one w dim : ZFSet.{0}) (h0 : 0 < 8),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 R) add)
        mul) le) zero) one) w) dim : Fin 8 → ZFSet.{0}) ⟨0, h0⟩ = R := by
    intro xs0 R add mul le zero one w dim _
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  have hsnoc1 : ∀ (xs0 : Fin 0 → ZFSet.{0}) (R add mul le zero one w dim : ZFSet.{0}) (h1 : 1 < 8),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 R) add)
        mul) le) zero) one) w) dim : Fin 8 → ZFSet.{0}) ⟨1, h1⟩ = add := by
    intro xs0 R add mul le zero one w dim _
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  have hsnoc2 : ∀ (xs0 : Fin 0 → ZFSet.{0}) (R add mul le zero one w dim : ZFSet.{0}) (h2 : 2 < 8),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 R) add)
        mul) le) zero) one) w) dim : Fin 8 → ZFSet.{0}) ⟨2, h2⟩ = mul := by
    intro xs0 R add mul le zero one w dim _
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  have hsnoc4 : ∀ (xs0 : Fin 0 → ZFSet.{0}) (R add mul le zero one w dim : ZFSet.{0}) (h4 : 4 < 8),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 R) add)
        mul) le) zero) one) w) dim : Fin 8 → ZFSet.{0}) ⟨4, h4⟩ = zero := by
    intro xs0 R add mul le zero one w dim _
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_lt _ _ _ (by omega),
        fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  have hsnoc6 : ∀ (xs0 : Fin 0 → ZFSet.{0}) (R add mul le zero one w dim : ZFSet.{0}) (h6 : 6 < 8),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 R) add)
        mul) le) zero) one) w) dim : Fin 8 → ZFSet.{0}) ⟨6, h6⟩ = w := by
    intro xs0 R add mul le zero one w dim _
    rw [fin_snoc_mk_lt _ _ _ (by omega), fin_snoc_mk_eq]
  have hsnoc7 : ∀ (xs0 : Fin 0 → ZFSet.{0}) (R add mul le zero one w dim : ZFSet.{0}) (h7 : 7 < 8),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs0 R) add)
        mul) le) zero) one) w) dim : Fin 8 → ZFSet.{0}) ⟨7, h7⟩ = dim := by
    intro xs0 R add mul le zero one w dim _
    rw [fin_snoc_mk_eq]
  constructor
  · intro h n hn
    obtain ⟨R, add, mul, le, zero, one, hCOF⟩ := exists_real_copy_in_ZFSet
    obtain ⟨φ, hφ0, _, hadd, hmul, _⟩ := zfSet_completeOrderedField_iso_real hCOF
    have hne : ¬ (∀ a : ZFSet.{0}, a ∉ zfNat n) := by
      intro hall
      cases n with
      | zero => omega
      | succ m => exact hall (zfNat m) (zfNat_mem_zfNat.mpr (Nat.lt_succ_self m))
    have hdim := h R add mul le zero one hCOF (ω : Ordinal.{0}).toZFSet rfl
      (zfNat n) (zfNat_mem_omega n) hne
    rw [hsnoc0, hsnoc1, hsnoc2, hsnoc4, hsnoc6, hsnoc7] at hdim
    exact (E1127DimZF_iff_erdos1127Dim hCOF.zero_mem φ hφ0 hadd hmul n).mp hdim
  · intro hE R add mul le zero one hCOF w hw dim hdim hne
    subst hw
    obtain ⟨φ, hφ0, _, hadd, hmul, _⟩ := zfSet_completeOrderedField_iso_real hCOF
    obtain ⟨n, rfl⟩ := mem_omega_iff_zfNat.mp hdim
    have hn : 1 ≤ n := by
      cases n with
      | zero =>
        exfalso
        exact hne fun a ha => ZFSet.notMem_empty a (zfNat_zero_eq_empty ▸ ha)
      | succ m => omega
    rw [hsnoc0, hsnoc1, hsnoc2, hsnoc4, hsnoc6, hsnoc7]
    exact (E1127DimZF_iff_erdos1127Dim hCOF.zero_mem φ hφ0 hadd hmul n).mpr (hE n hn)

end ZFCLanguage
end Erdos1127
