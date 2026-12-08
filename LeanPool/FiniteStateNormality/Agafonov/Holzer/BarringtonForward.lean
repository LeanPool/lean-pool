/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.BarringtonForwardAlgebra
public import Mathlib.Tactic.Ring

/-!
# Barrington Forward
-/

@[expose] public section

namespace Agafonov.Holzer

/-- A single permutation instruction is a query or a relay
in the frozen model (Holzer, Lemma 12 and Theorem 5(2)). -/
def barringtonNode {n : ℕ} (i : BarringtonInstruction n) (s : Fin 5) :
    HolzerBranchNode n 5 :=
  match i with
  | .fixedPermutation p => .relay (p s)
  | .query j z o => .query j (z s) (o s)

theorem barringtonNode_step {n : ℕ} (x : Fin n → Bool)
    (i : BarringtonInstruction n) (s r : Fin 5) :
    HolzerBranchStep x (barringtonNode i s) r ↔
      r = barringtonInstructionValue x i s := by
  cases i with
  | fixedPermutation p => rfl
  | query j z o =>
      simp only [barringtonNode, HolzerBranchStep, barringtonInstructionValue]
      cases x j <;> rfl

/-- A permutation instruction list gives a layered program of exactly
five slots and one layer per instruction. Its sole accepting slot is
the image of slot zero under the target permutation. -/
def barringtonLayered {n : ℕ} (p : List (BarringtonInstruction n))
    (c : BarringtonPerm) : HolzerLayeredProgram n where
  width := 5
  depth := p.length
  start := 0
  final := {c 0}
  nodes := fun t s => barringtonNode (p[t.val]'t.isLt) s

theorem barringtonLayered_width {n : ℕ} (p : List (BarringtonInstruction n))
    (c : BarringtonPerm) : (barringtonLayered p c).width = 5 :=
  rfl

theorem barringtonLayered_depth {n : ℕ} (p : List (BarringtonInstruction n))
    (c : BarringtonPerm) : (barringtonLayered p c).depth = p.length :=
  rfl

theorem barringtonLayered_det {n : ℕ} (p : List (BarringtonInstruction n))
    (c : BarringtonPerm) : HolzerBPDeterministic (barringtonLayered p c) := by
  intro t s
  have hn : (barringtonLayered p c).nodes t s =
      barringtonNode (p[t.val]'t.isLt) s := rfl
  rw [hn]
  generalize (p[t.val]'t.isLt) = i
  cases i <;> trivial

/-- At layer t, the uniquely reachable slot is the value of the
prefix of length t applied to slot zero. This also covers depth zero. -/
theorem barringtonLayered_reach {n : ℕ} (p : List (BarringtonInstruction n))
    (c : BarringtonPerm) (x : Fin n → Bool)
    (t : ℕ) (ht : t ≤ p.length) (s : Fin 5) :
    HolzerBPReach (barringtonLayered p c) x t s ↔
      s = barringtonValue x (p.take t) 0 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
      have hlt : t < p.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, barringtonValue_append]
      have hv : barringtonValue x [p[t]'hlt] =
          barringtonInstructionValue x (p[t]'hlt) := by
        simp [barringtonValue]
      rw [hv, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨h, r, hr, hs⟩
        have he := (ih (by omega) r).mp hr
        have hs' : s = barringtonInstructionValue x (p[t]'hlt) r :=
          (barringtonNode_step x (p[t]'h) r s).mp hs
        exact hs'.trans
          (congrArg (fun u => barringtonInstructionValue x (p[t]'hlt) u) he)
      · intro hs
        refine ⟨hlt, barringtonValue x (p.take t) 0,
          (ih (by omega) _).mpr rfl, ?_⟩
        exact (barringtonNode_step x (p[t]'hlt) _ s).mpr hs

/-- Acceptance at depth exhaustion is equality with the designated
slot, not an intermediate visit to that slot. -/
theorem barringtonLayered_accepts {n : ℕ} (p : List (BarringtonInstruction n))
    (c : BarringtonPerm) (x : Fin n → Bool) :
    HolzerBPAccepts (barringtonLayered p c) x ↔
      barringtonValue x p 0 = c 0 := by
  constructor
  · rintro ⟨s, hs, hf⟩
    have h := (barringtonLayered_reach p c x p.length le_rfl s).mp hs
    rw [List.take_length] at h
    have he : s = c 0 := Finset.mem_singleton.mp hf
    exact h.symm.trans he
  · intro h
    refine ⟨barringtonValue x p 0, ?_, ?_⟩
    · apply (barringtonLayered_reach p c x p.length le_rfl _).mpr
      rw [List.take_length]
    · exact Finset.mem_singleton.mpr h

/-- A target-or-identity program decides the Boolean function if
the target moves slot zero (Barrington's theorem). -/
theorem barringtonLayered_correct {n : ℕ} (p : List (BarringtonInstruction n))
    (c : BarringtonPerm) (f : (Fin n → Bool) → Bool) (hc : c 0 ≠ 0)
    (hp : ∀ x, barringtonValue x p = if f x then c else 1)
    (x : Fin n → Bool) :
    HolzerBPAccepts (barringtonLayered p c) x ↔ f x = true := by
  rw [barringtonLayered_accepts, hp x]
  cases f x with
  | false =>
      change (0 : Fin 5) = c 0 ↔ false = true
      constructor
      · intro h
        exact (hc h.symm).elim
      · intro h
        cases h
  | true => simp

/-- Exponential depth overhead becomes polynomial for logarithmic
formula depth (Holzer, Theorem 5(2), via Barrington [2]). -/
theorem barringtonPow_bound (C n : ℕ) :
    (4 : ℕ) ^ (C * (Nat.log 2 (n + 1) + 1)) ≤
      4 ^ C * (n + 1) ^ (2 * C) := by
  let t := Nat.log 2 (n + 1)
  change (4 : ℕ) ^ (C * (t + 1)) ≤ 4 ^ C * (n + 1) ^ (2 * C)
  have ht : (2 : ℕ) ^ t ≤ n + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have he : (4 : ℕ) ^ (t * C) = ((2 : ℕ) ^ t) ^ (2 * C) := by
    calc
      (4 : ℕ) ^ (t * C) = ((2 : ℕ) ^ 2) ^ (t * C) := rfl
      _ = 2 ^ (2 * (t * C)) := (pow_mul _ _ _).symm
      _ = 2 ^ (t * (2 * C)) := by rw [Nat.mul_left_comm 2 t C]
      _ = (2 ^ t) ^ (2 * C) := pow_mul _ _ _
  calc
    (4 : ℕ) ^ (C * (t + 1)) = 4 ^ (C + t * C) := by
      congr 1
      ring
    _ = 4 ^ C * 4 ^ (t * C) := pow_add _ _ _
    _ = 4 ^ C * (2 ^ t) ^ (2 * C) := congrArg (fun u : ℕ => 4 ^ C * u) he
    _ ≤ 4 ^ C * (n + 1) ^ (2 * C) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

/-- Holzer, Theorem 5(2), Barrington forward half: every logarithmic
depth formula family yields a deterministic family of width exactly
five and polynomial depth. The constants are uniform in input length. -/
theorem HolzerBarringtonForwardStatement_holds : HolzerBarringtonForwardStatement := by
  intro L hL
  obtain ⟨F, C, hF, hLang⟩ := hL
  let p : (n : ℕ) → List (BarringtonInstruction n) :=
    fun n => Classical.choose (barringtonFormula_exists (F n) 1)
  have hp (n : ℕ) :
      (p n).length ≤ (4 : ℕ) ^ (F n).depth ∧
        ∀ x, barringtonValue x (p n) =
          if (F n).eval x then barringtonTarget 1 else 1 :=
    Classical.choose_spec (barringtonFormula_exists (F n) 1)
  let B : (n : ℕ) → HolzerLayeredProgram n :=
    fun n => barringtonLayered (p n) (barringtonTarget 1)
  refine ⟨B, 5, 4 ^ C, 2 * C, by decide, Nat.pow_pos (by decide), ?_, ?_⟩
  · intro n
    refine ⟨le_rfl, ?_, fun _ => barringtonLayered_det (p n) _⟩
    change (p n).length ≤ (4 : ℕ) ^ C * (n + 1) ^ (2 * C)
    exact (hp n).1.trans
      ((Nat.pow_le_pow_of_le (by decide : 1 < (4 : ℕ)) (hF n)).trans
        (barringtonPow_bound C n))
  · intro w
    rw [hLang w]
    change (F w.length).eval (HolzerBPInput w) = true ↔
      HolzerBPAccepts (barringtonLayered (p w.length) (barringtonTarget 1))
        (HolzerBPInput w)
    exact (barringtonLayered_correct (p w.length) (barringtonTarget 1)
      (fun x => (F w.length).eval x) barringtonTarget_moves (hp w.length).2
      (HolzerBPInput w)).symm


end Agafonov.Holzer
