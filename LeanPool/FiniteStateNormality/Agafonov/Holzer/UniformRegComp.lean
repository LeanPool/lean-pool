/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegLang

/-!
# Relabelling and sequencing in the register language

Injective renaming of registers, capacity monotonicity and boundedness of
big-step runs, and finite sequences of commands (Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

section Relabel

variable {m M : ℕ}

/-- Rename the registers of a condition. -/
def RCond.rmap (ρ : Fin m → Fin M) : RCond m → RCond M
  | .zero i => .zero (ρ i)
  | .lt i j => .lt (ρ i) (ρ j)
  | .eq i j => .eq (ρ i) (ρ j)

/-- Rename the registers of a command. -/
def RCmd.rmap (ρ : Fin m → Fin M) : RCmd m → RCmd M
  | .skip => .skip
  | .seq c d => .seq (c.rmap ρ) (d.rmap ρ)
  | .clear i => .clear (ρ i)
  | .inc i => .inc (ρ i)
  | .dec i => .dec (ρ i)
  | .copy i j => .copy (ρ i) (ρ j)
  | .add i j => .add (ρ i) (ρ j)
  | .sub i j => .sub (ρ i) (ρ j)
  | .ite b c d => .ite (b.rmap ρ) (c.rmap ρ) (d.rmap ρ)
  | .repeatWhile b c => .repeatWhile (b.rmap ρ) (c.rmap ρ)
  | .cases i n f => .cases (ρ i) n (fun x => (f x).rmap ρ)

theorem RCond.rmap_holds {ρ : Fin m → Fin M}
    {a' : Fin M → ℕ} {a : Fin m → ℕ} (ha' : ∀ i, a' (ρ i) = a i)
    (b : RCond m) : (b.rmap ρ).holds a' ↔ b.holds a := by
  cases b <;> simp [RCond.rmap, RCond.holds, ha']

theorem rmap_write {ρ : Fin m → Fin M} (hρ : Function.Injective ρ)
    {a' : Fin M → ℕ} {a : Fin m → ℕ} (ha' : ∀ i, a' (ρ i) = a i)
    (i : Fin m) (v : ℕ) :
    (∀ k, uniformRegWrite a' (ρ i) v (ρ k) = uniformRegWrite a i v k) ∧
      ∀ j, (∀ l, ρ l ≠ j) → uniformRegWrite a' (ρ i) v j = a' j := by
  constructor
  · intro k
    unfold uniformRegWrite
    by_cases hk : k = i
    · subst hk
      simp
    · have : ρ k ≠ ρ i := fun h => hk (hρ h)
      simp [hk, this, ha']
  · intro j hj
    unfold uniformRegWrite
    have : j ≠ ρ i := fun h => hj i h.symm
    simp [this]

/-- A run of a command lifts to a run of its renamed image, which fixes every register
outside the range of the renaming. -/
theorem RRun.rmap {C : ℕ} {ρ : Fin m → Fin M} (hρ : Function.Injective ρ)
    {c : RCmd m} {a b : Fin m → ℕ} (h : RRun C c a b) :
    ∀ a' : Fin M → ℕ, (∀ i, a' (ρ i) = a i) →
      ∃ b', RRun C (c.rmap ρ) a' b' ∧ (∀ i, b' (ρ i) = b i) ∧
        ∀ j, (∀ i, ρ i ≠ j) → b' j = a' j := by
  induction h with
  | skip a => intro a' ha'; exact ⟨a', RRun.skip _, ha', fun _ _ => rfl⟩
  | seq _ _ ih1 ih2 =>
      intro a' ha'
      obtain ⟨b1, r1, v1, f1⟩ := ih1 a' ha'
      obtain ⟨b2, r2, v2, f2⟩ := ih2 b1 v1
      exact ⟨b2, RRun.seq r1 r2, v2, fun j hj => (f2 j hj).trans (f1 j hj)⟩
  | clear i a =>
      intro a' ha'
      obtain ⟨w1, w2⟩ := rmap_write hρ ha' i 0
      exact ⟨_, RRun.clear _ _, w1, w2⟩
  | inc i a hlt =>
      intro a' ha'
      obtain ⟨w1, w2⟩ := rmap_write hρ ha' i (a i + 1)
      exact ⟨_, RRun.inc _ _ (by rw [ha']; exact hlt), by simpa [ha'] using w1, by
        simpa [ha'] using w2⟩
  | dec i a hpos =>
      intro a' ha'
      obtain ⟨w1, w2⟩ := rmap_write hρ ha' i (a i - 1)
      exact ⟨_, RRun.dec _ _ (by rw [ha']; exact hpos), by simpa [ha'] using w1,
        by simpa [ha'] using w2⟩
  | copy i j a hij =>
      intro a' ha'
      obtain ⟨w1, w2⟩ := rmap_write hρ ha' i (a j)
      exact ⟨_, RRun.copy _ _ _ (fun h => hij (hρ h)), by simpa [ha'] using w1,
        by simpa [ha'] using w2⟩
  | add i j a hij hlt =>
      intro a' ha'
      obtain ⟨w1, w2⟩ := rmap_write hρ ha' i (a i + a j)
      exact ⟨_, RRun.add _ _ _ (fun h => hij (hρ h)) (by rw [ha', ha']; exact hlt),
        by simpa [ha'] using w1, by simpa [ha'] using w2⟩
  | sub i j a hij hle =>
      intro a' ha'
      obtain ⟨w1, w2⟩ := rmap_write hρ ha' i (a i - a j)
      exact ⟨_, RRun.sub _ _ _ (fun h => hij (hρ h)) (by rw [ha', ha']; exact hle),
        by simpa [ha'] using w1, by simpa [ha'] using w2⟩
  | iteT hb _ ih =>
      intro a' ha'
      obtain ⟨b1, r1, v1, f1⟩ := ih a' ha'
      exact ⟨b1, RRun.iteT ((RCond.rmap_holds ha' _).mpr hb) r1, v1, f1⟩
  | iteF hb _ ih =>
      intro a' ha'
      obtain ⟨b1, r1, v1, f1⟩ := ih a' ha'
      exact ⟨b1, RRun.iteF (fun h => hb ((RCond.rmap_holds ha' _).mp h)) r1, v1, f1⟩
  | loopDone hb =>
      intro a' ha'
      exact ⟨a', RRun.loopDone (fun h => hb ((RCond.rmap_holds ha' _).mp h)), ha',
        fun _ _ => rfl⟩
  | loopStep hb _ _ ih1 ih2 =>
      intro a' ha'
      obtain ⟨b1, r1, v1, f1⟩ := ih1 a' ha'
      obtain ⟨b2, r2, v2, f2⟩ := ih2 b1 v1
      exact ⟨b2, RRun.loopStep ((RCond.rmap_holds ha' _).mpr hb) r1 r2, v2,
        fun j hj => (f2 j hj).trans (f1 j hj)⟩
  | @cases i n f a e hlt _ ih =>
      intro a' ha'
      have hlt' : a' (ρ i) < n := by rw [ha']; exact hlt
      have hfin : (⟨a' (ρ i), hlt'⟩ : Fin n) = ⟨a i, hlt⟩ := Fin.ext (ha' i)
      obtain ⟨b1, r1, v1, f1⟩ := ih a' ha'
      refine ⟨b1, RRun.cases hlt' ?_, v1, f1⟩
      show RRun C ((f ⟨a' (ρ i), hlt'⟩).rmap ρ) a' b1
      rw [hfin]
      exact r1

/-- Larger capacity preserves runs. -/
theorem RRun.capMono {C C' : ℕ} (hC : C ≤ C') {m : ℕ} {c : RCmd m}
    {a b : Fin m → ℕ} (h : RRun C c a b) : RRun C' c a b := by
  induction h with
  | skip a => exact RRun.skip a
  | seq _ _ ih1 ih2 => exact RRun.seq ih1 ih2
  | clear i a => exact RRun.clear i a
  | inc i a hlt => exact RRun.inc i a (lt_of_lt_of_le hlt hC)
  | dec i a hpos => exact RRun.dec i a hpos
  | copy i j a hij => exact RRun.copy i j a hij
  | add i j a hij hlt => exact RRun.add i j a hij (lt_of_lt_of_le hlt hC)
  | sub i j a hij hle => exact RRun.sub i j a hij hle
  | iteT hb _ ih => exact RRun.iteT hb ih
  | iteF hb _ ih => exact RRun.iteF hb ih
  | loopDone hb => exact RRun.loopDone hb
  | loopStep hb _ _ ih1 ih2 => exact RRun.loopStep hb ih1 ih2
  | cases hlt _ ih => exact RRun.cases hlt ih

/-- Runs preserve the bound `C` on every register. -/
theorem RRun.capBound {C : ℕ} {m : ℕ} {c : RCmd m} {a b : Fin m → ℕ}
    (h : RRun C c a b) (ha : ∀ i, a i < C) : ∀ i, b i < C := by
  induction h with
  | skip a => exact ha
  | seq _ _ ih1 ih2 => exact ih2 (ih1 ha)
  | clear i a =>
      intro j
      unfold uniformRegWrite
      by_cases hj : j = i
      · simp only [hj, ite_true]
        exact lt_of_le_of_lt (Nat.zero_le _) (ha i)
      · simpa [hj] using ha j
  | inc i a hlt =>
      intro j
      unfold uniformRegWrite
      by_cases hj : j = i
      · simpa [hj] using hlt
      · simpa [hj] using ha j
  | dec i a hpos =>
      intro j
      unfold uniformRegWrite
      by_cases hj : j = i
      · simp only [hj, ite_true]
        exact lt_of_le_of_lt (Nat.sub_le _ _) (ha i)
      · simpa [hj] using ha j
  | copy i j a hij =>
      intro l
      unfold uniformRegWrite
      by_cases hl : l = i
      · simpa [hl] using ha j
      · simpa [hl] using ha l
  | add i j a hij hlt =>
      intro l
      unfold uniformRegWrite
      by_cases hl : l = i
      · simpa [hl] using hlt
      · simpa [hl] using ha l
  | sub i j a hij hle =>
      intro l
      unfold uniformRegWrite
      by_cases hl : l = i
      · simp only [hl, ite_true]
        exact lt_of_le_of_lt (Nat.sub_le _ _) (ha i)
      · simpa [hl] using ha l
  | iteT _ _ ih => exact ih ha
  | iteF _ _ ih => exact ih ha
  | loopDone _ => exact ha
  | loopStep _ _ _ ih1 ih2 => exact ih2 (ih1 ha)
  | cases _ _ ih => exact ih ha

/-- Finite sequential composition of a family of commands. -/
def rSeqOfFn {m : ℕ} : (n : ℕ) → (Fin n → RCmd m) → RCmd m
  | 0, _ => .skip
  | n + 1, f => .seq (rSeqOfFn n (fun i => f i.castSucc)) (f (Fin.last n))

/-- A chain of runs whose intermediate states satisfy a staged invariant. -/
theorem rSeqOfFn_run {m C : ℕ} (Inv : ℕ → (Fin m → ℕ) → Prop) :
    ∀ (n : ℕ) (f : Fin n → RCmd m),
      (∀ t : Fin n, ∀ s, Inv t s → ∃ s', RRun C (f t) s s' ∧ Inv (t + 1) s') →
      ∀ s, Inv 0 s → ∃ s', RRun C (rSeqOfFn n f) s s' ∧ Inv n s'
  | 0, _, _, s, hs => ⟨s, RRun.skip s, hs⟩
  | n + 1, f, hf, s, hs => by
      obtain ⟨s1, r1, i1⟩ := rSeqOfFn_run Inv n (fun i => f i.castSucc)
        (fun t s ht => hf t.castSucc s ht) s hs
      obtain ⟨s2, r2, i2⟩ := hf (Fin.last n) s1 i1
      exact ⟨s2, RRun.seq r1 r2, i2⟩

end Relabel

end Agafonov.Holzer
