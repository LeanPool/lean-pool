/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.EulerOfficers.TruncatedTransversal
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orthogonal Latin squares of every order but 2 and 6

Cyclic starters give a pair of orthogonal squares for the orders `10, 14, …, 46`. Truncated
transversal designs and an induction give the other orders `4k + 2`; the remaining ones are products
of prime powers other than `2`.

Adapted from `PaperLib/Combinatorics/LatinSquare/MolsExistence.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

public section

namespace EulerOfficers

namespace LatinSquare

section CyclicStarters

private noncomputable def findPreimage {α β : Type*} (f : α → β) (y : β) : Option α := by
  classical
  exact if h : ∃ x : α, f x = y then some (Classical.choose h) else none

private lemma findPreimage_eq_some_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (y : β) (x : α) : findPreimage f y = some x ↔ f x = y := by
  classical
  dsimp only [findPreimage]
  split_ifs with h
  · constructor
    · intro heq
      rw [← Option.some.inj heq]
      exact Classical.choose_spec h
    · intro hfx
      congr 1
      exact hf ((Classical.choose_spec h).trans hfx.symm)
  · exact ⟨fun h' ↦ by simp at h', fun hfx ↦ (h ⟨x, hfx⟩).elim⟩

private lemma findPreimage_eq_none_iff {α β : Type*} (f : α → β) (y : β) :
    findPreimage f y = none ↔ ∀ x : α, f x ≠ y := by
  classical
  dsimp only [findPreimage]
  split_ifs with h
  · exact ⟨fun h' ↦ by simp at h', fun hne ↦ let ⟨x, hx⟩ := h; (hne x hx).elim⟩
  · exact ⟨fun _ x hx ↦ h ⟨x, hx⟩, fun _ ↦ rfl⟩

private noncomputable def cyclicStarterTable {v u : ℕ} (a : ZMod v)
    (P qD qC : Fin u → ZMod v) (M : LatinSquare (Fin u)) :
    ZMod v ⊕ Fin u → ZMod v ⊕ Fin u → ZMod v ⊕ Fin u
  | Sum.inl x, Sum.inl y =>
    match findPreimage P (y - x) with
    | some k => Sum.inr k
    | none => Sum.inl (x + a * (y - x))
  | Sum.inl x, Sum.inr l => Sum.inl (x + qD l)
  | Sum.inr k, Sum.inl y => Sum.inl (y + qC k)
  | Sum.inr k, Sum.inr l => Sum.inr (M k l)

private lemma cyclicStarter_latinSquare {v u : ℕ} [NeZero v] (a : ZMod v)
    (ha : IsUnit a) (ha1 : IsUnit (a - 1))
    (P qD qC : Fin u → ZMod v) (hP : Function.Injective P)
    (hD : ∃ σ : Equiv.Perm (Fin u), ∀ r, qD r = a * P (σ r))
    (hC : ∃ σ : Equiv.Perm (Fin u), ∀ r, qC r = (a - 1) * P (σ r))
    (M : LatinSquare (Fin u)) :
    IsLatinSquare (cyclicStarterTable a P qD qC M) := by
  rcases hD with ⟨σD, hσD⟩
  rcases hC with ⟨σC, hσC⟩
  rw [isLatinSquare_iff_isLatinRectangle]
  refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
  · rcases r with x | k
    · let aInv : ZMod v := (ha.unit⁻¹ : (ZMod v)ˣ)
      have ha_inv : ∀ b, aInv * (a * b) = b := fun b ↦ by
        dsimp only [aInv]
        rw [← mul_assoc, Units.inv_mul_of_eq ha.unit_spec, one_mul]
      let invRow : ZMod v ⊕ Fin u → ZMod v ⊕ Fin u
        | Sum.inr k => Sum.inl (x + P k)
        | Sum.inl z =>
          let d : ZMod v := aInv * (z - x)
          match findPreimage P d with
          | some k => Sum.inr (σD.symm k)
          | none => Sum.inl (x + d)
      refine Function.LeftInverse.injective (g := invRow) fun c ↦ ?_
      rcases c with y | l
      · dsimp only [cyclicStarterTable]
        cases h1 : findPreimage P (y - x) with
        | some k =>
          have hPk : P k = y - x := (findPreimage_eq_some_iff hP (y - x) k).mp h1
          dsimp only [invRow]
          rw [hPk]
          exact congrArg Sum.inl (add_sub_cancel x y)
        | none =>
          dsimp only [invRow]
          have hd : aInv * (x + a * (y - x) - x) = y - x := by
            rw [add_sub_cancel_left, ha_inv]
          rw [hd, h1]
          exact congrArg Sum.inl (add_sub_cancel x y)
      · dsimp only [cyclicStarterTable, invRow]
        have hd : aInv * (x + qD l - x) = P (σD l) := by
          rw [add_sub_cancel_left, hσD l, ha_inv]
        rw [hd, (findPreimage_eq_some_iff hP (P (σD l)) (σD l)).mpr rfl]
        exact congrArg Sum.inr (σD.symm_apply_apply l)
    · rintro (y₁ | l₁) (y₂ | l₂) heq <;> dsimp only [cyclicStarterTable] at heq
      · exact congrArg Sum.inl (add_right_cancel (Sum.inl.inj heq))
      · cases heq
      · cases heq
      · exact congrArg Sum.inr (M.row_injective k (Sum.inr.inj heq))
  · rcases c with y | l
    · let a1Inv : ZMod v := (ha1.unit⁻¹ : (ZMod v)ˣ)
      have ha1_inv : ∀ b, a1Inv * ((a - 1) * b) = b := fun b ↦ by
        dsimp only [a1Inv]
        rw [← mul_assoc, Units.inv_mul_of_eq ha1.unit_spec, one_mul]
      let invCol : ZMod v ⊕ Fin u → ZMod v ⊕ Fin u
        | Sum.inr k => Sum.inl (y - P k)
        | Sum.inl z =>
          let d : ZMod v := a1Inv * (z - y)
          match findPreimage P d with
          | some k => Sum.inr (σC.symm k)
          | none => Sum.inl (y - d)
      refine Function.LeftInverse.injective (g := invCol) fun r ↦ ?_
      rcases r with x | k
      · dsimp only [cyclicStarterTable]
        cases h1 : findPreimage P (y - x) with
        | some k =>
          have hPk : P k = y - x := (findPreimage_eq_some_iff hP (y - x) k).mp h1
          dsimp only [invCol]
          rw [hPk]
          exact congrArg Sum.inl (sub_sub_cancel y x)
        | none =>
          dsimp only [invCol]
          have hd : a1Inv * (x + a * (y - x) - y) = y - x := by
            have hlin : x + a * (y - x) - y = (a - 1) * (y - x) := by ring
            rw [hlin, ha1_inv]
          rw [hd, h1]
          exact congrArg Sum.inl (sub_sub_cancel y x)
      · dsimp only [cyclicStarterTable, invCol]
        have hd : a1Inv * (y + qC k - y) = P (σC k) := by
          rw [add_sub_cancel_left, hσC k, ha1_inv]
        rw [hd, (findPreimage_eq_some_iff hP (P (σC k)) (σC k)).mpr rfl]
        exact congrArg Sum.inr (σC.symm_apply_apply k)
    · rintro (x₁ | k₁) (x₂ | k₂) heq <;> dsimp only [cyclicStarterTable] at heq
      · exact congrArg Sum.inl (add_right_cancel (Sum.inl.inj heq))
      · cases heq
      · cases heq
      · exact congrArg Sum.inr (M.col_injective l (Sum.inr.inj heq))

/-- Cyclic linear-starter criterion: under unit conditions on `a₀, a₁ : ZMod v`, disjoint
injective hole vectors `P₀, P₁ : Fin u → ZMod v`, permuted border rows/columns `pD, pC`,
distinctness and coverage of the `2u` cross-differences, and two MOLS of order `u`, there exist
two orthogonal Latin squares of order `v + u`. -/
theorem existsMols_two_of_cyclicLinearStarter {v u : ℕ} (hv : 1 ≤ v)
    (a₀ a₁ : ZMod v) (ha₀ : IsUnit a₀) (ha₀1 : IsUnit (a₀ - 1))
    (ha₁ : IsUnit a₁) (ha₁1 : IsUnit (a₁ - 1)) (ha₁₀ : IsUnit (a₁ - a₀))
    (P₀ P₁ pD pC : Fin u → ZMod v)
    (hP₀ : Function.Injective P₀) (hP₁ : Function.Injective P₁)
    (hdisj : ∀ r s, P₀ r ≠ P₁ s)
    (hpD : ∃ σ : Equiv.Perm (Fin u), ∀ r, pD r = a₁ * P₁ (σ r))
    (hpC : ∃ σ : Equiv.Perm (Fin u), ∀ r, pC r = (a₁ - 1) * P₁ (σ r))
    (hdiff_inj : Function.Injective
      (Sum.elim (fun r ↦ pD r - a₀ * P₀ r) (fun r ↦ pC r - (a₀ - 1) * P₀ r)))
    (hdiff_range :
      Set.range (Sum.elim (fun r ↦ pD r - a₀ * P₀ r) (fun r ↦ pC r - (a₀ - 1) * P₀ r)) =
        Set.range (Sum.elim (fun r ↦ (a₁ - a₀) * P₀ r) (fun r ↦ (a₁ - a₀) * P₁ r)))
    (hu : ExistsMols 2 u) : ExistsMols 2 (v + u) := by
  have : NeZero v := ⟨by omega⟩
  obtain ⟨M, hM⟩ := hu
  let qD₀ : Fin u → ZMod v := fun r ↦ a₀ * P₀ r
  let qC₀ : Fin u → ZMod v := fun r ↦ (a₀ - 1) * P₀ r
  have hLS₀ : IsLatinSquare (cyclicStarterTable a₀ P₀ qD₀ qC₀ (M 0)) :=
    cyclicStarter_latinSquare a₀ ha₀ ha₀1 P₀ qD₀ qC₀ hP₀
      ⟨Equiv.refl _, fun _ ↦ rfl⟩ ⟨Equiv.refl _, fun _ ↦ rfl⟩ (M 0)
  have hLS₁ : IsLatinSquare (cyclicStarterTable a₁ P₁ pD pC (M 1)) :=
    cyclicStarter_latinSquare a₁ ha₁ ha₁1 P₁ pD pC hP₁ hpD hpC (M 1)
  let L₀ : LatinSquare (ZMod v ⊕ Fin u) := ⟨_, hLS₀.1, hLS₀.2⟩
  let L₁ : LatinSquare (ZMod v ⊕ Fin u) := ⟨_, hLS₁.1, hLS₁.2⟩
  have hcardV : Fintype.card (ZMod v ⊕ Fin u) = v + u := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
  have horth : L₀.Orthogonal L₁ := by
    rw [orthogonal_iff_injective]
    let diff := Sum.elim (fun r ↦ pD r - a₀ * P₀ r) (fun r ↦ pC r - (a₀ - 1) * P₀ r)
    let mEquiv : Fin u × Fin u ≃ Fin u × Fin u :=
      Equiv.ofBijective _ (hM (by decide : (0 : Fin 2) ≠ 1))
    let a10Inv : ZMod v := (ha₁₀.unit⁻¹ : (ZMod v)ˣ)
    have ha10_inv : ∀ b, a10Inv * ((a₁ - a₀) * b) = b := fun b ↦ by
      dsimp only [a10Inv]
      rw [← mul_assoc, Units.inv_mul_of_eq ha₁₀.unit_spec, one_mul]
    let decode :
        (ZMod v ⊕ Fin u) × (ZMod v ⊕ Fin u) → (ZMod v ⊕ Fin u) × (ZMod v ⊕ Fin u)
      | (Sum.inr k, Sum.inr l) =>
        let p := mEquiv.symm (k, l)
        (Sum.inr p.1, Sum.inr p.2)
      | (Sum.inr k, Sum.inl z) =>
        let x := z - a₁ * P₀ k
        (Sum.inl x, Sum.inl (x + P₀ k))
      | (Sum.inl z, Sum.inr l) =>
        let x := z - a₀ * P₁ l
        (Sum.inl x, Sum.inl (x + P₁ l))
      | (Sum.inl z₀, Sum.inl z₁) =>
        match findPreimage diff (z₁ - z₀) with
        | some (Sum.inl l) => (Sum.inl (z₀ - qD₀ l), Sum.inr l)
        | some (Sum.inr k) => (Sum.inr k, Sum.inl (z₀ - qC₀ k))
        | none =>
          let d := a10Inv * (z₁ - z₀)
          (Sum.inl (z₀ - a₀ * d), Sum.inl (z₀ - a₀ * d + d))
    refine Function.LeftInverse.injective (g := decode) ?_
    rintro ⟨p₁, p₂⟩
    rcases p₁ with x | k <;> rcases p₂ with y | l
    · dsimp only [L₀, L₁, cyclicStarterTable]
      cases hp0 : findPreimage P₀ (y - x) with
      | some k =>
        have hPk : P₀ k = y - x := (findPreimage_eq_some_iff hP₀ (y - x) k).mp hp0
        have hp1 : findPreimage P₁ (y - x) = none :=
          (findPreimage_eq_none_iff P₁ (y - x)).mpr fun s hs ↦ hdisj k s (hPk.trans hs.symm)
        rw [hp1]
        dsimp only [decode]
        rw [hPk, add_sub_cancel_right]
        exact Prod.ext rfl (congrArg Sum.inl (add_sub_cancel x y))
      | none =>
        cases hp1 : findPreimage P₁ (y - x) with
        | some l =>
          have hPl : P₁ l = y - x := (findPreimage_eq_some_iff hP₁ (y - x) l).mp hp1
          dsimp only [decode]
          rw [hPl, add_sub_cancel_right]
          exact Prod.ext rfl (congrArg Sum.inl (add_sub_cancel x y))
        | none =>
          dsimp only [decode]
          have hp0' := (findPreimage_eq_none_iff P₀ (y - x)).mp hp0
          have hp1' := (findPreimage_eq_none_iff P₁ (y - x)).mp hp1
          have hdz : (x + a₁ * (y - x)) - (x + a₀ * (y - x)) = (a₁ - a₀) * (y - x) := by ring
          have hnone : findPreimage diff ((x + a₁ * (y - x)) - (x + a₀ * (y - x))) = none := by
            rw [hdz, findPreimage_eq_none_iff]
            intro i hi
            have hmem : diff i ∈ Set.range diff := ⟨i, rfl⟩
            rw [hdiff_range] at hmem
            rcases hmem with ⟨(r | r), hr⟩
            · exact hp0' r (ha₁₀.mul_right_inj.mp (hr.trans hi))
            · exact hp1' r (ha₁₀.mul_right_inj.mp (hr.trans hi))
          rw [hnone]
          have hd : a10Inv * ((x + a₁ * (y - x)) - (x + a₀ * (y - x))) = y - x := by
            rw [hdz, ha10_inv]
          dsimp only
          rw [hd, add_sub_cancel_right]
          exact Prod.ext rfl (congrArg Sum.inl (add_sub_cancel x y))
    · dsimp only [L₀, L₁, cyclicStarterTable, decode]
      have hdz : (x + pD l) - (x + qD₀ l) = diff (Sum.inl l) := by
        change (x + pD l) - (x + a₀ * P₀ l) = pD l - a₀ * P₀ l
        ring
      rw [hdz, (findPreimage_eq_some_iff hdiff_inj _ _).mpr rfl]
      exact Prod.ext (congrArg Sum.inl (add_sub_cancel_right x (qD₀ l))) rfl
    · dsimp only [L₀, L₁, cyclicStarterTable, decode]
      have hdz : (y + pC k) - (y + qC₀ k) = diff (Sum.inr k) := by
        change (y + pC k) - (y + (a₀ - 1) * P₀ k) = pC k - (a₀ - 1) * P₀ k
        ring
      rw [hdz, (findPreimage_eq_some_iff hdiff_inj _ _).mpr rfl]
      exact Prod.ext rfl (congrArg Sum.inl (add_sub_cancel_right y (qC₀ k)))
    · dsimp only [L₀, L₁, cyclicStarterTable, decode]
      have hm : mEquiv.symm (M 0 k l, M 1 k l) = (k, l) := mEquiv.symm_apply_apply (k, l)
      rw [hm]
  exact (existsMols_iff_of_card (Fintype.card_fin 2) hcardV).mp
    ⟨![L₀, L₁], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact horth
      · exact horth.symm
      · exact (hij rfl).elim⟩

private def permFromInv {k : ℕ} (f g : Fin k → Fin k)
    (hfg : ∀ i : Fin k, f (g i) = i ∧ g (f i) = i) : Equiv.Perm (Fin k) where
  toFun := f
  invFun := g
  left_inv i := (hfg i).2
  right_inv i := (hfg i).1

private lemma injective_of_sorted_perm {k v : ℕ} (hkp : 1 ≤ k)
    (f : Fin k → ZMod v) (π πInv : Fin k → Fin k)
    (hπ : ∀ i : Fin k, π (πInv i) = i ∧ πInv (π i) = i)
    (hsort : ∀ i : Fin (k - 1),
      (f (π ⟨i.val, by omega⟩)).val < (f (π ⟨i.val + 1, by omega⟩)).val) :
    Function.Injective f := by
  let g : Fin ((k - 1) + 1) → ℕ := fun i ↦ (f (π ⟨i.val, by omega⟩)).val
  have hg_mono : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact hsort i
  let πe := permFromInv π πInv hπ
  have hfg : Function.Injective (f ∘ πe) := fun x y hxy ↦ by
    let x' : Fin ((k - 1) + 1) := ⟨x.val, by omega⟩
    let y' : Fin ((k - 1) + 1) := ⟨y.val, by omega⟩
    have hval : g x' = g y' := congrArg ZMod.val hxy
    exact Fin.ext (congrArg (Fin.val (n := (k - 1) + 1)) (hg_mono.injective hval))
  exact hfg.of_comp_right πe.surjective

private lemma existsMols_two_of_cyclicStarter_cert {v u : ℕ} (hv : 1 ≤ v) (hu_pos : 1 ≤ u)
    (a₀ a₁ : ZMod v)
    (hc0 : Nat.Coprime (ZMod.val a₀) v) (hc01 : Nat.Coprime (ZMod.val (a₀ - 1)) v)
    (hc1 : Nat.Coprime (ZMod.val a₁) v) (hc11 : Nat.Coprime (ZMod.val (a₁ - 1)) v)
    (hc10 : Nat.Coprime (ZMod.val (a₁ - a₀)) v)
    (P₀ P₁ pD pC : Fin u → ZMod v)
    (π πInv : Fin (2 * u) → Fin (2 * u))
    (hπ : ∀ i : Fin (2 * u), π (πInv i) = i ∧ πInv (π i) = i)
    (hsort : ∀ i : Fin (2 * u - 1),
      let P := fun j : Fin (2 * u) ↦
        if hj : j.val < u then P₀ ⟨j.val, hj⟩ else P₁ ⟨j.val - u, by omega⟩
      (P (π ⟨i.val, by omega⟩)).val < (P (π ⟨i.val + 1, by omega⟩)).val)
    (sD sDInv sC sCInv : Fin u → Fin u)
    (hsD : ∀ i : Fin u, sD (sDInv i) = i ∧ sDInv (sD i) = i)
    (hpD : ∀ i : Fin u, pD i = a₁ * P₁ (sD i))
    (hsC : ∀ i : Fin u, sC (sCInv i) = i ∧ sCInv (sC i) = i)
    (hpC : ∀ i : Fin u, pC i = (a₁ - 1) * P₁ (sC i))
    (τ τInv : Fin (2 * u) → Fin (2 * u))
    (hτ : ∀ i : Fin (2 * u), τ (τInv i) = i ∧ τInv (τ i) = i)
    (hdiff : ∀ i : Fin (2 * u),
      let lhs := if hi : i.val < u then pD ⟨i.val, hi⟩ - a₀ * P₀ ⟨i.val, hi⟩
        else pC ⟨i.val - u, by omega⟩ - (a₀ - 1) * P₀ ⟨i.val - u, by omega⟩
      let rhs := fun j : Fin (2 * u) ↦ (a₁ - a₀) *
        if hj : j.val < u then P₀ ⟨j.val, hj⟩ else P₁ ⟨j.val - u, by omega⟩
      lhs = rhs (τ i))
    (hu : ExistsMols 2 u) : ExistsMols 2 (v + u) := by
  have : NeZero v := ⟨by omega⟩
  have isUnit_of_coprime : ∀ x : ZMod v, Nat.Coprime (ZMod.val x) v → IsUnit x := by
    intro x hx
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime (ZMod.val x) v).mpr hx
  let P : Fin (2 * u) → ZMod v := fun j ↦
    if hj : j.val < u then P₀ ⟨j.val, hj⟩ else P₁ ⟨j.val - u, by omega⟩
  have hP_inj : Function.Injective P :=
    injective_of_sorted_perm (by omega) P π πInv hπ hsort
  have hP₀_eq : ∀ r : Fin u, P ⟨r.val, by omega⟩ = P₀ r := fun r ↦ by
    dsimp only [P]
    rw [dite_eq_left_of_eq_true (eq_true r.isLt)]
  have hP₁_eq : ∀ s : Fin u, P ⟨u + s.val, by omega⟩ = P₁ s := fun s ↦ by
    have hs : ¬ (u + s.val < u) := by omega
    dsimp only [P]
    rw [dite_eq_right_of_eq_false (eq_false hs)]
    exact congrArg P₁ (Fin.ext (by dsimp; omega))
  have hP₀ : Function.Injective P₀ := fun r₁ r₂ heq ↦ by
    have h1 := hP_inj (a₁ := ⟨r₁.val, by omega⟩) (a₂ := ⟨r₂.val, by omega⟩)
      ((hP₀_eq r₁).trans (heq.trans (hP₀_eq r₂).symm))
    exact Fin.ext (congrArg (Fin.val (n := 2 * u)) h1)
  have hP₁ : Function.Injective P₁ := fun s₁ s₂ heq ↦ by
    have h1 := hP_inj (a₁ := ⟨u + s₁.val, by omega⟩) (a₂ := ⟨u + s₂.val, by omega⟩)
      ((hP₁_eq s₁).trans (heq.trans (hP₁_eq s₂).symm))
    have hval := congrArg (Fin.val (n := 2 * u)) h1
    dsimp at hval
    exact Fin.ext (by omega)
  have hdisj : ∀ r s, P₀ r ≠ P₁ s := fun r s heq ↦ by
    have h1 := hP_inj (a₁ := ⟨r.val, by omega⟩) (a₂ := ⟨u + s.val, by omega⟩)
      ((hP₀_eq r).trans (heq.trans (hP₁_eq s).symm))
    have hval := congrArg (Fin.val (n := 2 * u)) h1
    dsimp at hval
    omega
  have ha₁₀ := isUnit_of_coprime (a₁ - a₀) hc10
  let eSum : Fin u ⊕ Fin u ≃ Fin (2 * u) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun i ↦ ⟨u + i.val, by omega⟩)
      invFun := fun j ↦ if hj : j.val < u then Sum.inl ⟨j.val, hj⟩
        else Sum.inr ⟨j.val - u, by omega⟩
      left_inv := by rintro (i | i) <;> simp [i.isLt]
      right_inv := fun j ↦ by
        dsimp only
        split_ifs with hj
        · rfl
        · exact Fin.ext (by dsimp; omega) }
  let τe : Equiv.Perm (Fin u ⊕ Fin u) :=
    eSum.trans ((permFromInv τ τInv hτ).trans eSum.symm)
  let diffSum : Fin u ⊕ Fin u → ZMod v :=
    Sum.elim (fun r ↦ pD r - a₀ * P₀ r) (fun r ↦ pC r - (a₀ - 1) * P₀ r)
  let tgtSum : Fin u ⊕ Fin u → ZMod v :=
    Sum.elim (fun r ↦ (a₁ - a₀) * P₀ r) (fun r ↦ (a₁ - a₀) * P₁ r)
  have hdiff_eq : ∀ x : Fin u ⊕ Fin u, diffSum x = tgtSum (τe x) := by
    intro x
    have hd := hdiff (eSum x)
    have hL : diffSum x =
        (if hi : (eSum x).val < u then pD ⟨(eSum x).val, hi⟩ - a₀ * P₀ ⟨(eSum x).val, hi⟩
        else pC ⟨(eSum x).val - u, by omega⟩ - (a₀ - 1) * P₀ ⟨(eSum x).val - u, by omega⟩) := by
      rcases x with r | r <;> simp [diffSum, eSum, r.isLt]
    have hR : tgtSum (τe x) = (a₁ - a₀) * P (τ (eSum x)) := by
      change tgtSum (eSum.invFun (τ (eSum x))) = (a₁ - a₀) * P (τ (eSum x))
      dsimp only [eSum, tgtSum, P]
      split_ifs with hj <;> rfl
    rw [hL, hR]
    exact hd
  have htgt_inj : Function.Injective tgtSum := by
    rintro (r₁ | r₁) (r₂ | r₂) heq
    · exact congrArg Sum.inl (hP₀ (ha₁₀.mul_right_inj.mp heq))
    · exact (hdisj r₁ r₂ (ha₁₀.mul_right_inj.mp heq)).elim
    · exact (hdisj r₂ r₁ (ha₁₀.mul_right_inj.mp heq).symm).elim
    · exact congrArg Sum.inr (hP₁ (ha₁₀.mul_right_inj.mp heq))
  have hdiff_inj : Function.Injective diffSum := fun x₁ x₂ heq ↦ by
    rw [hdiff_eq x₁, hdiff_eq x₂] at heq
    exact τe.injective (htgt_inj heq)
  have hdiff_range : Set.range diffSum = Set.range tgtSum := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τe x, (hdiff_eq x).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨τe.symm y, by simpa using hdiff_eq (τe.symm y)⟩
  exact existsMols_two_of_cyclicLinearStarter hv a₀ a₁
    (isUnit_of_coprime a₀ hc0) (isUnit_of_coprime (a₀ - 1) hc01)
    (isUnit_of_coprime a₁ hc1) (isUnit_of_coprime (a₁ - 1) hc11) ha₁₀
    P₀ P₁ pD pC hP₀ hP₁ hdisj ⟨permFromInv sD sDInv hsD, hpD⟩
    ⟨permFromInv sC sCInv hsC, hpC⟩ hdiff_inj hdiff_range hu

/-- Two orthogonal Latin squares of order `10` via cyclic linear starter `(v = 7, u = 3)`. -/
theorem existsMols_two_10 : ExistsMols 2 10 :=
  existsMols_two_of_cyclicStarter_cert (v := 7) (u := 3) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![4, 0, 3] ![6, 2, 1] ![5, 1, 6] ![2, 3, 5]
    ![1, 5, 4, 2, 0, 3] ![4, 0, 3, 5, 2, 1] (by decide) (by decide)
    ![1, 0, 2] ![1, 0, 2] ![0, 1, 2] ![0, 1, 2] (by decide) (by decide) (by decide) (by decide)
    ![5, 4, 1, 2, 3, 0] ![5, 2, 3, 4, 1, 0] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `14` via cyclic linear starter `(v = 11, u = 3)`. -/
theorem existsMols_two_14 : ExistsMols 2 14 :=
  existsMols_two_of_cyclicStarter_cert (v := 11) (u := 3) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![4, 7, 0] ![10, 8, 3] ![8, 1, 3] ![5, 6, 2]
    ![2, 5, 0, 1, 4, 3] ![2, 3, 0, 5, 4, 1] (by decide) (by decide)
    ![2, 0, 1] ![1, 2, 0] ![2, 1, 0] ![2, 1, 0] (by decide) (by decide) (by decide) (by decide)
    ![2, 4, 3, 1, 0, 5] ![4, 3, 0, 2, 1, 5] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `18` via cyclic linear starter `(v = 13, u = 5)`. -/
theorem existsMols_two_18 : ExistsMols 2 18 :=
  existsMols_two_of_cyclicStarter_cert (v := 13) (u := 5) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![10, 12, 3, 5, 6] ![8, 2, 0, 11, 9] ![11, 0, 5, 4, 2] ![10, 8, 9, 0, 4]
    ![7, 6, 2, 3, 4, 5, 9, 0, 8, 1] ![7, 9, 2, 3, 4, 5, 1, 0, 8, 6] (by decide) (by decide)
    ![1, 2, 0, 4, 3] ![2, 0, 1, 4, 3] ![0, 4, 1, 2, 3] ![0, 2, 3, 4, 1]
    (by decide) (by decide) (by decide) (by decide)
    ![2, 5, 9, 6, 1, 7, 0, 8, 4, 3] ![6, 4, 0, 9, 8, 1, 3, 5, 7, 2] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `22` via cyclic linear starter `(v = 19, u = 3)`. -/
theorem existsMols_two_22 : ExistsMols 2 22 :=
  existsMols_two_of_cyclicStarter_cert (v := 19) (u := 3) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![8, 16, 18] ![1, 6, 3] ![13, 16, 18] ![17, 7, 13]
    ![3, 5, 4, 0, 1, 2] ![3, 4, 5, 0, 2, 1] (by decide) (by decide)
    ![1, 2, 0] ![2, 0, 1] ![0, 1, 2] ![0, 1, 2] (by decide) (by decide) (by decide) (by decide)
    ![3, 2, 4, 1, 5, 0] ![5, 3, 1, 0, 2, 4] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `26` via cyclic linear starter `(v = 19, u = 7)`. -/
theorem existsMols_two_26 : ExistsMols 2 26 :=
  existsMols_two_of_cyclicStarter_cert (v := 19) (u := 7) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![10, 15, 13, 1, 17, 18, 5] ![2, 16, 11, 4, 9, 3, 0]
    ![17, 3, 15, 8, 0, 16, 10] ![0, 1, 16, 13, 11, 6, 15]
    ![13, 3, 7, 12, 10, 6, 11, 0, 9, 2, 1, 8, 4, 5]
    ![7, 10, 9, 1, 12, 13, 5, 2, 11, 8, 4, 6, 3, 0] (by decide) (by decide)
    ![0, 1, 3, 2, 6, 5, 4] ![0, 1, 3, 2, 6, 5, 4]
    ![6, 4, 2, 5, 3, 1, 0] ![6, 5, 2, 4, 1, 3, 0]
    (by decide) (by decide) (by decide) (by decide)
    ![3, 11, 0, 4, 6, 2, 13, 8, 9, 5, 1, 7, 10, 12]
    ![2, 10, 5, 0, 3, 9, 4, 11, 7, 8, 12, 1, 13, 6] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `30` via cyclic linear starter `(v = 23, u = 7)`. -/
theorem existsMols_two_30 : ExistsMols 2 30 :=
  existsMols_two_of_cyclicStarter_cert (v := 23) (u := 7) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![9, 19, 21, 4, 17, 8, 10] ![11, 0, 14, 3, 12, 5, 20]
    ![9, 3, 18, 12, 0, 11, 20] ![22, 6, 17, 13, 0, 1, 18]
    ![8, 10, 3, 12, 5, 0, 6, 7, 11, 9, 4, 1, 13, 2]
    ![5, 11, 13, 2, 10, 4, 6, 7, 0, 9, 1, 8, 3, 12] (by decide) (by decide)
    ![2, 6, 5, 0, 1, 4, 3] ![3, 4, 0, 6, 5, 2, 1]
    ![4, 6, 3, 5, 1, 0, 2] ![5, 4, 6, 2, 0, 3, 1]
    (by decide) (by decide) (by decide) (by decide)
    ![10, 3, 5, 9, 1, 4, 8, 7, 11, 0, 13, 2, 6, 12]
    ![9, 4, 11, 1, 5, 2, 12, 7, 6, 3, 0, 8, 13, 10] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `34` via cyclic linear starter `(v = 31, u = 3)`. -/
theorem existsMols_two_34 : ExistsMols 2 34 :=
  existsMols_two_of_cyclicStarter_cert (v := 31) (u := 3) (by decide) (by decide) 4 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![4, 1, 19] ![12, 28, 15] ![3, 19, 16] ![7, 1, 6]
    ![1, 0, 3, 5, 2, 4] ![1, 0, 4, 2, 5, 3] (by decide) (by decide)
    ![1, 0, 2] ![1, 0, 2] ![0, 2, 1] ![0, 2, 1] (by decide) (by decide) (by decide) (by decide)
    ![5, 4, 3, 1, 2, 0] ![5, 3, 4, 2, 1, 0] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `38` via cyclic linear starter `(v = 31, u = 7)`. -/
theorem existsMols_two_38 : ExistsMols 2 38 :=
  existsMols_two_of_cyclicStarter_cert (v := 31) (u := 7) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![29, 12, 13, 6, 7, 0, 8] ![23, 9, 24, 14, 18, 25, 30]
    ![17, 1, 13, 22, 7, 6, 8] ![2, 12, 16, 26, 14, 13, 3]
    ![5, 3, 4, 6, 8, 1, 2, 10, 11, 7, 9, 12, 0, 13]
    ![12, 5, 6, 1, 2, 0, 3, 9, 4, 10, 7, 8, 11, 13] (by decide) (by decide)
    ![3, 6, 4, 1, 2, 5, 0] ![6, 3, 4, 0, 2, 5, 1]
    ![6, 5, 0, 4, 2, 1, 3] ![2, 5, 4, 6, 3, 1, 0]
    (by decide) (by decide) (by decide) (by decide)
    ![9, 11, 12, 4, 7, 0, 2, 8, 5, 13, 10, 6, 3, 1]
    ![5, 13, 6, 12, 3, 8, 11, 4, 7, 0, 10, 1, 2, 9] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `42` via cyclic linear starter `(v = 35, u = 7)`. -/
theorem existsMols_two_42 : ExistsMols 2 42 :=
  existsMols_two_of_cyclicStarter_cert (v := 35) (u := 7) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![13, 21, 28, 14, 33, 24, 1] ![19, 15, 17, 4, 18, 9, 20]
    ![16, 15, 31, 26, 17, 20, 18] ![1, 5, 34, 27, 30, 17, 32]
    ![6, 10, 12, 0, 3, 8, 9, 11, 7, 13, 1, 5, 2, 4]
    ![3, 10, 12, 4, 13, 11, 0, 8, 5, 6, 1, 7, 2, 9] (by decide) (by decide)
    ![0, 6, 3, 5, 4, 1, 2] ![0, 5, 6, 2, 4, 3, 1]
    ![2, 1, 4, 3, 6, 5, 0] ![6, 1, 0, 3, 2, 5, 4]
    (by decide) (by decide) (by decide) (by decide)
    ![8, 12, 13, 5, 2, 1, 11, 10, 9, 4, 7, 6, 3, 0]
    ![13, 5, 4, 12, 9, 3, 11, 10, 0, 8, 7, 6, 1, 2] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

/-- Two orthogonal Latin squares of order `46` via cyclic linear starter `(v = 37, u = 9)`. -/
theorem existsMols_two_46 : ExistsMols 2 46 :=
  existsMols_two_of_cyclicStarter_cert (v := 37) (u := 9) (by decide) (by decide) 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ![28, 13, 25, 6, 14, 30, 15, 16, 33] ![1, 21, 18, 17, 26, 8, 22, 0, 34]
    ![19, 15, 11, 20, 0, 36, 29, 16, 3] ![3, 32, 21, 1, 0, 22, 35, 6, 30]
    ![16, 9, 3, 14, 1, 4, 6, 7, 12, 11, 10, 15, 2, 13, 0, 5, 8, 17]
    ![14, 4, 12, 2, 5, 15, 6, 7, 16, 1, 10, 9, 8, 13, 3, 11, 0, 17] (by decide) (by decide)
    ![2, 6, 4, 3, 7, 0, 5, 1, 8] ![5, 7, 0, 3, 2, 6, 1, 4, 8]
    ![3, 1, 5, 2, 7, 4, 0, 8, 6] ![6, 1, 3, 0, 5, 2, 8, 4, 7]
    (by decide) (by decide) (by decide) (by decide)
    ![16, 7, 1, 15, 17, 14, 2, 5, 10, 8, 3, 13, 4, 12, 6, 11, 0, 9]
    ![16, 2, 6, 10, 12, 7, 14, 1, 9, 17, 8, 15, 13, 11, 5, 3, 0, 4] (by decide) (by decide)
    (existsMols_two_of_not_two_mod_four (by decide))

end CyclicStarters

section BoseShrikhandeParker

private lemma exists_m_coprime_six_of_interval {a b : ℕ} (hab : a + 3 ≤ b) :
    ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ (m % 6 = 1 ∨ m % 6 = 5) := by
  have hmod : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · exact ⟨a + 1, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨a, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨a + 3, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨a + 2, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨a + 1, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨a, by omega, by omega, Or.inr (by omega)⟩

private lemma existsMols_two_of_four_mul_coprime_six {m u : ℕ}
    (hm : m % 6 = 1 ∨ m % 6 = 5) (hu : u ≤ m) (hu2 : ExistsMols 2 u) :
    ExistsMols 2 (4 * m + u) := by
  have hcop : Nat.Coprime m 6 := by
    rw [← ZMod.coprime_mod_iff_coprime]
    rcases hm with h1 | h5
    · rw [h1]; decide
    · rw [h5]; decide
  have hm4 : ExistsMols 4 m := existsMols_four_of_coprime_six hcop
  have hk4 : ExistsIdempotentMols 2 4 :=
    existsIdempotentMols_two_of_prime_pow
      ((isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩) (by decide)
  have hk5 : ExistsIdempotentMols 2 5 :=
    existsIdempotentMols_two_of_prime_pow Nat.prime_five.isPrimePow (by decide)
  exact existsMols_two_of_one_truncated_td (k := 4) (by decide) hu
    (hm4.mono (by decide)) (hm4.mono (by decide)) hu2 hk4 hk5

private lemma existsMols_two_two_td_prime_pow {q u w : ℕ} (hq : IsPrimePow q) (hq8 : 8 ≤ q)
    (hu : u ≤ q) (hw : w ≤ q) (hu2 : ExistsMols 2 u) (hw2 : ExistsMols 2 w) :
    ExistsMols 2 (7 * q + u + w) :=
  existsMols_two_of_two_truncated_td hu hw ((existsMols_prime_pow hq).mono (by omega))
    ((existsMols_prime_pow hq).mono (by omega)) hu2 hw2

/-- The Bose--Shrikhande--Parker theorem (disproof of Euler's conjecture): for every natural
number `n` other than `2` and `6`, there exist two orthogonal Latin squares of order `n`. -/
theorem exists_orthogonal_latinSquare_of_ne_two_ne_six {n : ℕ} (hn2 : n ≠ 2) (hn6 : n ≠ 6) :
    ExistsMols 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hmod : n % 4 ≠ 2
    · exact existsMols_two_of_not_two_mod_four hmod
    · push Not at hmod
      have h8p : IsPrimePow 8 :=
        (isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, by decide⟩
      have h9p : IsPrimePow 9 :=
        (isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, by decide⟩
      rcases (show n = 10 ∨ n = 14 ∨ n = 18 ∨ n = 22 ∨ n = 26 ∨ n = 30 ∨ n = 34 ∨ n = 38 ∨
          n = 42 ∨ n = 46 ∨ n = 50 ∨ n = 54 ∨ n = 58 ∨ n = 62 ∨ n = 66 ∨ n = 70 ∨ n = 74 ∨
          n = 78 ∨ n = 82 ∨ n = 86 ∨ n = 90 ∨ n = 94 ∨ n = 98 ∨ n = 102 ∨ n = 106 ∨ n = 110 ∨
          n = 114 ∨ n = 118 ∨ 122 ≤ n by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          hn122
      · exact existsMols_two_10
      · exact existsMols_two_14
      · exact existsMols_two_18
      · exact existsMols_two_22
      · exact existsMols_two_26
      · exact existsMols_two_30
      · exact existsMols_two_34
      · exact existsMols_two_38
      · exact existsMols_two_42
      · exact existsMols_two_46
      · exact existsMols_two_fifty
      · exact existsMols_two_of_four_mul_coprime_six (m := 11) (u := 10)
          (Or.inr rfl) (by decide) existsMols_two_10
      · exact existsMols_two_two_td_prime_pow h8p (by decide) (by decide) (by decide)
          (existsMols_one_right 2) (existsMols_one_right 2)
      · exact existsMols_two_of_four_mul_coprime_six (m := 13) (u := 10)
          (Or.inl rfl) (by decide) existsMols_two_10
      · exact existsMols_two_two_td_prime_pow h8p (by decide) (u := 3) (w := 7)
          (by decide) (by decide)
          (existsMols_two_of_not_two_mod_four (by decide))
          (existsMols_two_of_not_two_mod_four (by decide))
      · exact existsMols_two_two_td_prime_pow h8p (by decide) (u := 7) (w := 7)
          (by decide) (by decide)
          (existsMols_two_of_not_two_mod_four (by decide))
          (existsMols_two_of_not_two_mod_four (by decide))
      · exact existsMols_two_two_td_prime_pow h9p (by decide) (u := 3) (w := 8)
          (by decide) (by decide)
          (existsMols_two_of_not_two_mod_four (by decide))
          (existsMols_two_of_not_two_mod_four (by decide))
      · exact existsMols_two_of_four_mul_coprime_six (m := 17) (u := 10)
          (Or.inr rfl) (by decide) existsMols_two_10
      · exact existsMols_two_of_four_mul_coprime_six (m := 17) (u := 14)
          (Or.inr rfl) (by decide) existsMols_two_14
      · exact existsMols_two_of_four_mul_coprime_six (m := 19) (u := 10)
          (Or.inl rfl) (by decide) existsMols_two_10
      · exact existsMols_two_of_four_mul_coprime_six (m := 19) (u := 14)
          (Or.inl rfl) (by decide) existsMols_two_14
      · exact existsMols_two_of_four_mul_coprime_six (m := 19) (u := 18)
          (Or.inl rfl) (by decide) existsMols_two_18
      · exact existsMols_two_two_td_prime_pow Nat.prime_eleven.isPrimePow (by decide)
          (u := 10) (w := 11) (by decide) (by decide) existsMols_two_10
          (existsMols_two_of_not_two_mod_four (by decide))
      · exact existsMols_two_of_four_mul_coprime_six (m := 23) (u := 10)
          (Or.inr rfl) (by decide) existsMols_two_10
      · exact existsMols_two_of_four_mul_coprime_six (m := 23) (u := 14)
          (Or.inr rfl) (by decide) existsMols_two_14
      · exact existsMols_two_of_four_mul_coprime_six (m := 23) (u := 18)
          (Or.inr rfl) (by decide) existsMols_two_18
      · exact existsMols_two_of_four_mul_coprime_six (m := 23) (u := 22)
          (Or.inr rfl) (by decide) existsMols_two_22
      · exact existsMols_two_of_four_mul_coprime_six (m := 25) (u := 18)
          (Or.inl rfl) (by decide) existsMols_two_18
      · obtain ⟨m, hma, hmb, hm6⟩ :=
          exists_m_coprime_six_of_interval (a := (n + 4) / 5) (b := (n - 10) / 4) (by omega)
        let u := n - 4 * m
        have hu_le : u ≤ m := by omega
        have hu_lt : u < n := by omega
        have hu_ne2 : u ≠ 2 := by omega
        have hu_ne6 : u ≠ 6 := by omega
        have hdecomp : 4 * m + u = n := by omega
        rw [← hdecomp]
        exact existsMols_two_of_four_mul_coprime_six hm6 hu_le (ih u hu_lt hu_ne2 hu_ne6)

end BoseShrikhandeParker

end LatinSquare

end EulerOfficers
