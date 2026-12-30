/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegCall
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Composition of register programs

Register-computable functions are closed under finite composition
(Holzer, Lemma 7). Callees run in private register blocks.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- Capacity of a tuple of values bounded by a power of the base of another tuple. -/
theorem rCap_tuple_le {r s : ℕ} (a : Fin r → ℕ) (y : Fin s → ℕ) (E df : ℕ)
    (hy : ∀ i, y i < rBase a ^ E) :
    rCap y df ≤ rCap a ((E + s + 3) * (df + 1)) := by
  have hN := rBase_ge a
  have hsum : (List.ofFn y).sum + s ≤ s * rBase a ^ E := by
    rw [List.sum_ofFn]
    calc ∑ i, y i + s = ∑ i, (y i + 1) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ _i : Fin s, rBase a ^ E := Finset.sum_le_sum (fun i _ => hy i)
      _ = s * rBase a ^ E := by simp
  have hpow : 1 ≤ rBase a ^ E := Nat.one_le_pow _ _ (by omega)
  have hs3 : s + 3 ≤ rBase a ^ (s + 3) :=
    (Nat.lt_pow_self (by omega : 1 < rBase a)).le
  have hbase : rBase y ≤ rBase a ^ (E + s + 3) := by
    have hby : rBase y = 1 + (List.ofFn y).sum + s + 2 := rfl
    rw [hby]
    calc 1 + (List.ofFn y).sum + s + 2 ≤ (s + 3) * rBase a ^ E := by nlinarith
      _ ≤ rBase a ^ (s + 3) * rBase a ^ E := Nat.mul_le_mul_right _ hs3
      _ = rBase a ^ (E + s + 3) := by
          rw [← pow_add]
          congr 1
          omega
  unfold rCap
  calc rBase y ^ (df + 1) ≤ (rBase a ^ (E + s + 3)) ^ (df + 1) :=
        Nat.pow_le_pow_left hbase _
    _ = rBase a ^ ((E + s + 3) * (df + 1)) := by rw [← pow_mul]
    _ ≤ rBase a ^ ((E + s + 3) * (df + 1) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)

/-- The index type of the register layout of a composition. -/
abbrev RCompT (r s : ℕ) (mg : Fin s → ℕ) (mf : ℕ) : Type :=
  Fin r ⊕ Fin s ⊕ Unit ⊕ (Σ i : Fin s, Fin (mg i)) ⊕ Fin mf

/-- A register layout for a composition: argument registers, result registers,
an output register and one private block for each callee. -/
theorem rCompLayout (r s : ℕ) (mg : Fin s → ℕ) (mf : ℕ) :
    ∃ (M : ℕ) (A : Fin r → Fin M) (Y : Fin s → Fin M) (D : Fin M)
      (ρ : ∀ i : Fin s, Fin (mg i) → Fin M) (F : Fin mf → Fin M),
      Function.Injective A ∧ Function.Injective Y ∧
      (∀ i, Function.Injective (ρ i)) ∧ Function.Injective F ∧
      (∀ j i l, A j ≠ ρ i l) ∧ (∀ i i' l, Y i ≠ ρ i' l) ∧
      (∀ i l, Y i ≠ F l) ∧ (∀ l, D ≠ F l) ∧ (∀ j i, A j ≠ Y i) := by
  let e : RCompT r s mg mf ≃ Fin (Fintype.card (RCompT r s mg mf)) :=
    Fintype.equivFin _
  refine ⟨Fintype.card (RCompT r s mg mf), fun j => e (.inl j), fun i => e (.inr (.inl i)),
    e (.inr (.inr (.inl ()))), fun i l => e (.inr (.inr (.inr (.inl ⟨i, l⟩)))),
    fun l => e (.inr (.inr (.inr (.inr l)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simpa using e.injective h
  · intro x y h
    simpa using e.injective h
  · intro i x y h
    simpa using e.injective h
  · intro x y h
    simpa using e.injective h
  · intro j i l h
    simpa using e.injective h
  · intro i i' l h
    simpa using e.injective h
  · intro i l h
    simpa using e.injective h
  · intro l h
    simpa using e.injective h
  · intro j i h
    simpa using e.injective h

/-- Register-computable functions are closed under composition. -/
theorem RegComp.comp {r s : ℕ} {f : (Fin s → ℕ) → ℕ}
    {g : Fin s → (Fin r → ℕ) → ℕ}
    (hf : RegComp s f) (hg : ∀ i, RegComp r (g i)) :
    RegComp r (fun a => f (fun i => g i a)) := by
  obtain ⟨Pf⟩ := hf
  let P : ∀ i, RProg r (g i) := fun i => (hg i).some
  obtain ⟨M, A, Y, D, ρ, F, hA, hY, hρ, hF, hAρ, hYρ, hYF, hDF, hAY⟩ :=
    rCompLayout r s (fun i => (P i).m) Pf.m
  let E : ℕ := ∑ i, ((P i).d + 1)
  let Dt : ℕ := (E + s + 3) * (Pf.d + 1)
  have hdi : ∀ i, (P i).d + 1 ≤ E := fun i =>
    Finset.single_le_sum (f := fun i => (P i).d + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hEDt : E + s + 3 ≤ Dt := by
    have : 1 ≤ Pf.d + 1 := by omega
    calc E + s + 3 = (E + s + 3) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ this
  refine ⟨⟨M, .seq (rSeqOfFn s (fun i => (P i).call (ρ i) A (Y i)))
    (Pf.call F Y D), A, D, Dt, hA, ?_⟩⟩
  intro a C hC st hlt hargs
  have hcap : ∀ i, rCap a (P i).d ≤ C := fun i =>
    le_trans (rCap_mono a (by have := hdi i; omega)) hC
  have step : ∀ t : Fin s, ∀ st' : Fin M → ℕ,
      ((∀ j, st' j < C) ∧ (∀ j, st' (A j) = a j) ∧
        ∀ i : Fin s, i.val < t.val → st' (Y i) = g i a) →
      ∃ s', RRun C ((P t).call (ρ t) A (Y t)) st' s' ∧
        ((∀ j, s' j < C) ∧ (∀ j, s' (A j) = a j) ∧
          ∀ i : Fin s, i.val < t.val + 1 → s' (Y i) = g i a) := by
    intro t st' ⟨h1, h2, h3⟩
    obtain ⟨s', r', v', f', l'⟩ := (P t).call_run (ρ t) (hρ t) A (Y t)
      (fun j l => hAρ j t l) (fun l => hYρ t t l) C a (hcap t) st' h1 h2
    refine ⟨s', r', l', fun j => ?_, fun i hi => ?_⟩
    · rw [f' (A j) (hAY j t) (fun l => (hAρ j t l).symm)]
      exact h2 j
    · by_cases hit : i = t
      · subst hit
        exact v'
      · have hlt' : i.val < t.val := by
          have : i.val ≠ t.val := fun e => hit (Fin.ext e)
          omega
        rw [f' (Y i) (fun h => hit (hY h)) (fun l => (hYρ i t l).symm)]
        exact h3 i hlt'
  obtain ⟨s1, r1, hinv⟩ := rSeqOfFn_run (C := C)
    (fun t st' => (∀ j, st' j < C) ∧ (∀ j, st' (A j) = a j) ∧
      ∀ i : Fin s, i.val < t → st' (Y i) = g i a) s
    (fun i => (P i).call (ρ i) A (Y i)) step st
    ⟨hlt, hargs, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · obtain ⟨h1, h2, h3⟩ := hinv
    have hy : ∀ i, (fun i => g i a) i < rBase a ^ E := fun i => by
      have h := (P i).value_lt a
      unfold rCap at h
      exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by have := rBase_ge a; omega) (hdi i))
    have hcapf : rCap (fun i => g i a) Pf.d ≤ C :=
      le_trans (rCap_tuple_le a (fun i => g i a) E Pf.d hy) hC
    obtain ⟨s2, r2, v2, _, _⟩ := Pf.call_run F hF Y D (fun i l => hYF i l)
      (fun l => hDF l) C (fun i => g i a) hcapf s1 h1 (fun i => h3 i i.isLt)
    exact ⟨s2, RRun.seq r1 r2, v2⟩

end Agafonov.Holzer
