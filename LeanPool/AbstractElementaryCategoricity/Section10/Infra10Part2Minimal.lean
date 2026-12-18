/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Nonalg
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Level
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Union
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Count

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:56-86
- step: A minimal p₀ therefore exists.
- excerpt: Suppose that no nonalgebraic singleton type at this level is minimal in the stated
  sense. ... Consequently every such type has two distinct nonalgebraic extensions over some model
  of size \(λ_{0}\) extending its base. ... This gives more than \(λ_{0}\) singleton types over $
  A_{ε},$ contrary to the type bound. A minimal $ p_{0}$ therefore exists.
- note: the splitting tree has height ω and λ₀-fold branching (`infra_10_2_level`); branches are
  `ℕ → λ₀.ord.ToType`, unions along branches by `infra_10_2_union`, and distinct branches stay
  different at the top (they differ at their first splitting level, `LamType.same_of_extends`),
  contrary
  to `infra_10_2_count`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- One level of the splitting tree: a λ₀-base with a type for every node of depth `n`. -/
structure Lvl102 (K : AbstractElementaryClass.{u}) (lam0 : Cardinal.{u}) (n : ℕ) where
  /-- The common base model at the current level of the type construction. -/
  A : Model K.τ
  mem : K.Mem A
  card : Model.card A = lam0
  /-- The bounded type attached to each finite parameter tuple at this level. -/
  q : (Fin n → TCar lam0) → LamType K lam0 A

/-- By contradiction with the splitting tree, some λ₀-model carries a minimal nonalgebraic type. -/
theorem infra_10_2_minimal (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {M0 : Model K.τ} (hM : K.Mem M0)
    (hcard : Model.card M0 = lam0) :
    ∃ (As : Model K.τ) (ps : LamType K lam0 As), K.Mem As ∧ Model.card As = lam0 ∧ ps.Minimal := by
  classical
  by_contra hcon
  have hno : ∀ (A' : Model K.τ) (p' : LamType K lam0 A'), K.Mem A' → Model.card A' = lam0 →
      ¬ p'.Minimal := fun A' p' h1 h2 h3 => hcon ⟨A', p', h1, h2, h3⟩
  have hpos : lam0 ≠ 0 := by
    have := hL.1; intro h; rw [h] at this; simp at this
  have hTne : Nonempty (TCar lam0) := by
    rw [Ordinal.nonempty_toType_iff]; simpa using hpos
  have hfin : ∀ n : ℕ, #(Fin n → TCar lam0) ≤ lam0 := by
    intro n
    have h1 : #(Fin n → TCar lam0) = #(ULift.{u} (Fin n) → TCar lam0) :=
      Cardinal.mk_congr (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _))
    have h2 : #(ULift.{u} (Fin n)) = n := by simp
    rw [h1, ← Cardinal.power_def, Cardinal.mk_toType, Cardinal.card_ord, h2,
      Cardinal.power_natCast]
    exact Cardinal.power_nat_le (le_of_lt hL.1)
  have hstep : ∀ n (L : Lvl102 K lam0 n), ∃ (L' : Lvl102 K lam0 (n + 1))
      (e : Language.Embedding K.τ L.A.carrier L'.A.carrier), K.Strong e ∧
      (∀ s, LamType.WExt e (L.q (Fin.init s)) (L'.q s)) ∧
      ∀ s s', Fin.init s = Fin.init s' → s (Fin.last n) ≠ s' (Fin.last n) →
        ¬ (L'.q s).Same (L'.q s') := by
    intro n L
    obtain ⟨B, e, Q, hB, he, hBc, hW, hD⟩ :=
      infra_10_2_level K hL hno L.mem L.card (Λ := Fin n → TCar lam0) (hfin n) L.q
    refine ⟨⟨B, hB, hBc, fun s => Q (Fin.init s) (s (Fin.last n))⟩, e, he,
      fun s => hW _ _, ?_⟩
    intro s s' hi hl
    simp only
    rw [hi]
    exact hD _ _ _ hl
  obtain ⟨p0⟩ := infra_10_2_nonalg K hL M0 hM hcard
  let next : ∀ n, Lvl102 K lam0 n → Lvl102 K lam0 (n + 1) := fun n L => Classical.choose (hstep n L)
  let L : ∀ n, Lvl102 K lam0 n := fun n =>
    Nat.rec (motive := fun n => Lvl102 K lam0 n) ⟨M0, hM, hcard, fun _ => p0⟩ next n
  have hLs : ∀ n, L (n + 1) = next n (L n) := fun n => rfl
  let e : ∀ n, Language.Embedding K.τ (L n).A.carrier (L (n + 1)).A.carrier := fun n =>
    Classical.choose (Classical.choose_spec (hstep n (L n)))
  have he : ∀ n, K.Strong (e n) ∧
      (∀ s, LamType.WExt (e n) ((L n).q (Fin.init s)) ((L (n + 1)).q s)) ∧
      ∀ s s', Fin.init s = Fin.init s' → s (Fin.last n) ≠ s' (Fin.last n) →
        ¬ ((L (n + 1)).q s).Same ((L (n + 1)).q s') := fun n =>
    Classical.choose_spec (Classical.choose_spec (hstep n (L n)))
  obtain ⟨Aw, a, hAw, hAwc, ha, hac, hrw⟩ :=
    infra_10_2_union K hL (fun n => (L n).A) (fun n => (L n).mem) (fun n => (L n).card) e
      (fun n => (he n).1)
  let r : (ℕ → TCar lam0) → ∀ n, LamType K lam0 (L n).A := fun b n => (L n).q (fun i => b i)
  have hr : ∀ b n, LamType.WExt (e n) (r b n) (r b (n + 1)) := fun b n =>
    (he n).2.1 (fun i : Fin (n + 1) => b i)
  let R : (ℕ → TCar lam0) → LamType K lam0 Aw := fun b => Classical.choose (hrw (r b) (hr b))
  have hR : ∀ b n, LamType.WExt (a n) (r b n) (R b) := fun b =>
    Classical.choose_spec (hrw (r b) (hr b))
  refine infra_10_2_count K hL hAw hAwc R ?_
  intro b b' hbb hS
  have hex : ∃ n, b n ≠ b' n := by
    by_contra h; push Not at h; exact hbb (funext h)
  let n := Nat.find hex
  have hn : b n ≠ b' n := Nat.find_spec hex
  have hlt : ∀ m < n, b m = b' m := fun m hm => not_not.1 (Nat.find_min hex hm)
  have hSn : (r b (n + 1)).Same (r b' (n + 1)) :=
    LamType.same_of_extends hL (hR b (n + 1)).toExtends (hR b' (n + 1)).toExtends hS
  refine (he n).2.2 (fun i : Fin (n + 1) => b i) (fun i : Fin (n + 1) => b' i) ?_ hn hSn
  funext i
  exact hlt i i.isLt

end
end AEC
