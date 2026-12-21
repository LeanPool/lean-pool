/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegSearch

/-!
# Primitive register programs

Coordinates, constants and the seven binary operations are register
computable (Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

/-- A guarded loop whose body strictly decreases a measure. -/
theorem RRun.loop_measure {m C : ℕ} (b : RCond m) (c : RCmd m)
    (P : (Fin m → ℕ) → Prop) (μ : (Fin m → ℕ) → ℕ)
    (h : ∀ s, P s → b.holds s → ∃ s', RRun C c s s' ∧ P s' ∧ μ s' < μ s) :
    ∀ s, P s → ∃ s', RRun C (.repeatWhile b c) s s' ∧ P s' ∧ ¬ b.holds s' := by
  have key : ∀ n : ℕ, ∀ s, μ s = n → P s →
      ∃ s', RRun C (.repeatWhile b c) s s' ∧ P s' ∧ ¬ b.holds s' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hn hs
      by_cases hb : b.holds s
      · obtain ⟨s', r1, hP, hlt⟩ := h s hs hb
        obtain ⟨s'', r2, hP2, hnb⟩ := ih (μ s') (hn ▸ hlt) s' rfl hP
        exact ⟨s'', RRun.loopStep hb r1 r2, hP2, hnb⟩
      · exact ⟨s, RRun.loopDone hb, hs, hb⟩
  intro s hs
  exact key _ s rfl hs

/-- Coordinate projections are register computable. -/
theorem RegComp.coord (r : ℕ) (i : Fin r) : RegComp r (fun a => a i) :=
  ⟨⟨r, .skip, id, i, 0, Function.injective_id, fun _ _ _ s _ hin =>
    ⟨s, RRun.skip s, hin i⟩⟩⟩

/-- Constants are register computable. -/
theorem RegComp.const (r c : ℕ) : RegComp r (fun _ => c) := by
  refine ⟨⟨r + 1, .seq (.clear (Fin.last r)) (rSeqOfFn c (fun _ => .inc (Fin.last r))),
    Fin.castSucc, Fin.last r, c, Fin.castSucc_injective _, ?_⟩⟩
  intro a C hC s hs hin
  have hN := rBase_ge a
  have hcC : c < C := by
    have h1 : c + 1 < rBase a ^ (c + 1) := Nat.lt_pow_self (by omega)
    have h2 : rCap a c ≤ C := hC
    unfold rCap at h2
    omega
  have step : ∀ t : Fin c, ∀ s1 : Fin (r + 1) → ℕ,
      (s1 (Fin.last r) = t.val ∧ ∀ j, s1 j < C) →
      ∃ s', RRun C (RCmd.inc (Fin.last r)) s1 s' ∧
        (s' (Fin.last r) = t.val + 1 ∧ ∀ j, s' j < C) := by
    intro t s1 ⟨h1, h2⟩
    have hlt : s1 (Fin.last r) + 1 < C := by rw [h1]; have := t.isLt; omega
    refine ⟨_, RRun.inc _ _ hlt, by simp [h1], ?_⟩
    exact uniformRegWrite_lt h2 _ hlt
  obtain ⟨s1, r1, hinv⟩ := rSeqOfFn_run (C := C)
    (fun t st => st (Fin.last r) = t ∧ ∀ j, st j < C) c
    (fun _ => RCmd.inc (Fin.last r)) step (uniformRegWrite s (Fin.last r) 0)
    ⟨by simp, uniformRegWrite_lt hs _ (by omega)⟩
  exact ⟨s1, RRun.seq (RRun.clear _ s) r1, hinv.1⟩

theorem rBase2 (a : Fin 2 → ℕ) : rBase a = a 0 + a 1 + 5 := by
  unfold rBase holzerIndexNorm
  rw [List.sum_ofFn, Fin.sum_univ_two]
  omega

theorem regComp2_of (g : (Fin 2 → ℕ) → ℕ) (c : RCmd 6) (out : Fin 6)
    (spec : ∀ (a : Fin 2 → ℕ) (C : ℕ), rBase a ^ 3 ≤ C → ∀ s : Fin 6 → ℕ,
      (∀ j, s j < C) → s 0 = a 0 → s 1 = a 1 → ∃ b, RRun C c s b ∧ b out = g a) :
    RegComp 2 g := by
  refine ⟨⟨6, c, Fin.castLE (by omega), out, 2, Fin.castLE_injective _, ?_⟩⟩
  intro a C hC s hs hin
  exact spec a C hC s hs (by simpa using hin 0) (by simpa using hin 1)

/-- Capacity facts for binary programs. -/
theorem rBase2_bounds (a : Fin 2 → ℕ) (C : ℕ) (hC : rBase a ^ 3 ≤ C) :
    a 0 + a 1 + 1 < C ∧ a 0 * a 1 + 1 < C := by
  have hN := rBase_ge a
  have h5 := rBase2 a
  have h1 : rBase a ^ 1 < rBase a ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : rBase a ^ 2 < rBase a ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h3 : a 0 * a 1 < rBase a * rBase a :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  have h4 : rBase a * rBase a = rBase a ^ 2 := (sq _).symm
  rw [pow_one] at h1
  constructor <;> omega

/-- Addition. -/
theorem RegComp.add2 : RegComp 2 (fun a => a 0 + a 1) := by
  refine regComp2_of _ (.seq (.copy 2 0) (.add 2 1)) 2 ?_
  intro a C hC s hs hx hy
  obtain ⟨hb1, _⟩ := rBase2_bounds a C hC
  refine ⟨_, RRun.seq (RRun.copy 2 0 s (by decide)) (RRun.add 2 1 _ (by decide) ?_), ?_⟩
  · simp [uniformRegWrite, hx, hy]; omega
  · simp [uniformRegWrite, hx, hy]

/-- Truncated subtraction. -/
theorem RegComp.sub2 : RegComp 2 (fun a => a 0 - a 1) := by
  refine regComp2_of _ (.seq (.copy 2 0) (.ite (.lt 0 1) (.clear 2) (.sub 2 1))) 2 ?_
  intro a C hC s hs hx hy
  by_cases h : a 0 < a 1
  · refine ⟨_, RRun.seq (RRun.copy 2 0 s (by decide))
      (RRun.iteT (by simp [RCond.holds, uniformRegWrite, hx, hy, h]) (RRun.clear 2 _)), ?_⟩
    simp [uniformRegWrite]
    omega
  · refine ⟨_, RRun.seq (RRun.copy 2 0 s (by decide))
      (RRun.iteF (by simp [RCond.holds, uniformRegWrite, hx, hy, h])
        (RRun.sub 2 1 _ (by decide) ?_)), ?_⟩
    · simp [uniformRegWrite, hx, hy]; omega
    · simp [uniformRegWrite, hx, hy]

/-- Strict comparison. -/
theorem RegComp.lt2 : RegComp 2 (fun a => if a 0 < a 1 then 1 else 0) := by
  refine regComp2_of _ (.seq (.clear 2) (.ite (.lt 0 1) (.inc 2) .skip)) 2 ?_
  intro a C hC s hs hx hy
  have hN := rBase_ge a
  have hC3 : 3 ≤ C := le_trans (le_trans hN (by
    calc rBase a = rBase a ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega))) hC
  by_cases h : a 0 < a 1
  · refine ⟨_, RRun.seq (RRun.clear 2 s)
      (RRun.iteT (by simp [RCond.holds, uniformRegWrite, hx, hy, h])
        (RRun.inc 2 _ (by simp [uniformRegWrite]; omega))), ?_⟩
    simp [uniformRegWrite, h]
  · refine ⟨_, RRun.seq (RRun.clear 2 s)
      (RRun.iteF (by simp [RCond.holds, uniformRegWrite, hx, hy, h]) (RRun.skip _)), ?_⟩
    simp [uniformRegWrite, h]

/-- Equality test. -/
theorem RegComp.eq2 : RegComp 2 (fun a => if a 0 = a 1 then 1 else 0) := by
  refine regComp2_of _ (.seq (.clear 2) (.ite (.eq 0 1) (.inc 2) .skip)) 2 ?_
  intro a C hC s hs hx hy
  have hN := rBase_ge a
  have hC3 : 3 ≤ C := le_trans (le_trans hN (by
    calc rBase a = rBase a ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega))) hC
  by_cases h : a 0 = a 1
  · refine ⟨_, RRun.seq (RRun.clear 2 s)
      (RRun.iteT (by simp [RCond.holds, uniformRegWrite, hx, hy, h])
        (RRun.inc 2 _ (by simp [uniformRegWrite]; omega))), ?_⟩
    simp [uniformRegWrite, h]
  · refine ⟨_, RRun.seq (RRun.clear 2 s)
      (RRun.iteF (by simp [RCond.holds, uniformRegWrite, hx, hy, h]) (RRun.skip _)), ?_⟩
    simp [uniformRegWrite, h]

/-- Multiplication. -/
theorem RegComp.mul2 : RegComp 2 (fun a => a 0 * a 1) := by
  refine regComp2_of _ (.seq (.clear 2) (.seq (.copy 3 1) (.seq (.clear 4)
    (.repeatWhile (.lt 4 3) (.seq (.add 2 0) (.dec 3)))))) 2 ?_
  intro a C hC s hs hx hy
  obtain ⟨_, hb2⟩ := rBase2_bounds a C hC
  let s1 : Fin 6 → ℕ := uniformRegWrite (uniformRegWrite (uniformRegWrite s 2 0) 3 (s 1)) 4 0
  have hstep : ∀ t : Fin 6 → ℕ, (t 0 = a 0 ∧ t 4 = 0 ∧ t 2 + a 0 * t 3 = a 0 * a 1) →
      (RCond.lt 4 3).holds t → ∃ s', RRun C (.seq (.add 2 0) (.dec 3)) t s' ∧
        (s' 0 = a 0 ∧ s' 4 = 0 ∧ s' 2 + a 0 * s' 3 = a 0 * a 1) ∧ s' 3 < t 3 := by
    intro t ⟨h0, h4, h2⟩ hb
    have hb' : 0 < t 3 := by simp only [RCond.holds, h4] at hb; omega
    have hle : a 0 ≤ a 0 * t 3 := Nat.le_mul_of_pos_right _ hb'
    have hle2 : t 2 + a 0 ≤ a 0 * a 1 := by omega
    refine ⟨_, RRun.seq (RRun.add 2 0 t (by decide) (by simp [h0] at *; omega))
      (RRun.dec 3 _ (by
        rw [uniformRegWrite_ne _ _ (by decide : (3 : Fin 6) ≠ 2)]
        exact hb')), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [uniformRegWrite, h0]
      · simp [uniformRegWrite, h4]
      · simp only [uniformRegWrite]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h0]
        obtain ⟨k, hk⟩ : ∃ k, t 3 = k + 1 := ⟨t 3 - 1, by omega⟩
        rw [hk] at h2 ⊢
        simp [Nat.mul_succ] at h2 ⊢
        omega
    · simp [uniformRegWrite]
      omega
  obtain ⟨s2, r2, hP, hnb⟩ := RRun.loop_measure (C := C) (.lt 4 3)
    (.seq (.add 2 0) (.dec 3))
    (fun t => t 0 = a 0 ∧ t 4 = 0 ∧ t 2 + a 0 * t 3 = a 0 * a 1) (fun t => t 3) hstep s1
    ⟨by simp [s1, uniformRegWrite, hx], by simp [s1],
      by simp [s1, uniformRegWrite, hy]⟩
  refine ⟨s2, RRun.seq (RRun.clear 2 s) (RRun.seq (RRun.copy 3 1 _ (by decide))
    (RRun.seq (RRun.clear 4 _) r2)), ?_⟩
  obtain ⟨h0, h4, h2⟩ := hP
  have h3 : s2 3 = 0 := by
    simp only [RCond.holds, h4] at hnb
    omega
  rw [h3] at h2
  simpa using h2

/-- The division-with-remainder command on six registers. -/
def divmodCmd : RCmd 6 :=
  .seq (.clear 2) (.seq (.copy 3 0) (.seq (.clear 4)
    (.seq (.ite (.zero 1) (.clear 5) (.seq (.clear 5) (.inc 5)))
      (.repeatWhile (.lt 4 5) (.seq (.clear 5) (.ite (.lt 3 1) .skip
        (.seq (.sub 3 1) (.seq (.inc 2) (.inc 5)))))))))

/-- Division and remainder with the total conventions at a zero divisor. -/
theorem divmod2_spec (a : Fin 2 → ℕ) (C : ℕ) (hC : rBase a ^ 3 ≤ C) (s : Fin 6 → ℕ)
    (_hs : ∀ j, s j < C) (hx : s 0 = a 0) (hy : s 1 = a 1) :
    ∃ b, RRun C divmodCmd s b ∧ b 2 = a 0 / a 1 ∧ b 3 = a 0 % a 1 := by
  unfold divmodCmd
  obtain ⟨hb1, hb2⟩ := rBase2_bounds a C hC
  have hN := rBase_ge a
  have hC3 : 3 ≤ C := le_trans hN (le_trans (Nat.le_self_pow (by omega) _) hC)
  by_cases hy0 : a 1 = 0
  · refine ⟨_, RRun.seq (RRun.clear 2 s) (RRun.seq (RRun.copy 3 0 _ (by decide))
      (RRun.seq (RRun.clear 4 _) (RRun.seq
        (RRun.iteT (by simp [RCond.holds, uniformRegWrite, hy, hy0]) (RRun.clear 5 _))
        (RRun.loopDone (by simp [RCond.holds, uniformRegWrite]))))), ?_, ?_⟩
    · simp [uniformRegWrite, hy0]
    · simp [uniformRegWrite, hy0, hx]
  · have hypos : 0 < a 1 := Nat.pos_of_ne_zero hy0
    let t0 : Fin 6 → ℕ := uniformRegWrite s 2 0
    let t1 : Fin 6 → ℕ := uniformRegWrite t0 3 (t0 0)
    let t2 : Fin 6 → ℕ := uniformRegWrite t1 4 0
    let t3 : Fin 6 → ℕ := uniformRegWrite t2 5 0
    let s1 : Fin 6 → ℕ := uniformRegWrite t3 5 (t3 5 + 1)
    let body : RCmd 6 := .seq (.clear 5) (.ite (.lt 3 1) .skip
          (.seq (.sub 3 1) (.seq (.inc 2) (.inc 5))))
    let Pinv : (Fin 6 → ℕ) → Prop := fun t => t 0 = a 0 ∧ t 1 = a 1 ∧ t 4 = 0 ∧
      t 2 * a 1 + t 3 = a 0 ∧ t 5 ≤ 1 ∧ (t 5 = 0 → t 3 < a 1)
    have hstep : ∀ t : Fin 6 → ℕ, Pinv t → (RCond.lt 4 5).holds t →
        ∃ s', RRun C body t s' ∧ Pinv s' ∧ s' 3 + s' 5 < t 3 + t 5 := by
      intro t ⟨h0, h1, h4, h2, h5, h6⟩ hb
      have hb' : 0 < t 5 := by simp only [RCond.holds, h4] at hb; omega
      have h51 : t 5 = 1 := by omega
      by_cases hlt : t 3 < a 1
      · refine ⟨_, RRun.seq (RRun.clear 5 t) (RRun.iteT
          (by simp [RCond.holds, uniformRegWrite, h1, hlt]) (RRun.skip _)), ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [uniformRegWrite, h0, h1, h4, h2, hlt]
        · simp [uniformRegWrite, h51]
      · have hle : a 1 ≤ t 3 := by omega
        have hq : (t 2 + 1) * a 1 ≤ a 0 := by
          rw [add_mul]; omega
        have hq2 : t 2 + 1 ≤ (t 2 + 1) * a 1 := Nat.le_mul_of_pos_right _ hypos
        refine ⟨_, RRun.seq (RRun.clear 5 t) (RRun.iteF
          (by simp [RCond.holds, uniformRegWrite, h1, hlt])
          (RRun.seq (RRun.sub 3 1 _ (by decide) (by simp [uniformRegWrite, h1, hle]))
            (RRun.seq (RRun.inc 2 _ (by simp [uniformRegWrite]; omega))
              (RRun.inc 5 _ (by simp [uniformRegWrite]; omega))))), ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [uniformRegWrite, h0]
          · simp [uniformRegWrite, h1]
          · simp [uniformRegWrite, h4]
          · simp [uniformRegWrite, h1, add_mul]
            omega
          · simp [uniformRegWrite]
          · simp [uniformRegWrite]
        · simp [uniformRegWrite, h1]
          omega
    obtain ⟨s2, r2, hP, hnb⟩ := RRun.loop_measure (C := C) (.lt 4 5) body Pinv
      (fun t => t 3 + t 5) hstep s1
      (by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s1, t3, t2, t1, t0, uniformRegWrite, hx, hy])
    obtain ⟨h0, h1, h4, h2, h5, h6⟩ := hP
    have h50 : s2 5 = 0 := by
      simp only [RCond.holds, h4] at hnb
      omega
    have h3 := h6 h50
    have : a 0 / a 1 = s2 2 ∧ a 0 % a 1 = s2 3 := (Nat.div_mod_unique hypos).2
      ⟨by rw [mul_comm] at h2; omega, h3⟩
    refine ⟨s2, RRun.seq (RRun.clear 2 s) (RRun.seq (RRun.copy 3 0 _ (by decide))
      (RRun.seq (RRun.clear 4 _) (RRun.seq
        (RRun.iteF (by simp [RCond.holds, uniformRegWrite, hy, hy0])
          (RRun.seq (RRun.clear 5 _) (RRun.inc 5 _ (by simp [uniformRegWrite]; omega))))
        r2))), this.1.symm, this.2.symm⟩

/-- Division. -/
theorem RegComp.div2 : RegComp 2 (fun a => a 0 / a 1) := by
  refine regComp2_of _ divmodCmd 2 ?_
  intro a C hC s hs hx hy
  obtain ⟨b, hb, h1, _⟩ := divmod2_spec a C hC s hs hx hy
  exact ⟨b, hb, h1⟩

/-- Remainder. -/
theorem RegComp.mod2 : RegComp 2 (fun a => a 0 % a 1) := by
  refine regComp2_of _ divmodCmd 3 ?_
  intro a C hC s hs hx hy
  obtain ⟨b, hb, _, h2⟩ := divmod2_spec a C hC s hs hx hy
  exact ⟨b, hb, h2⟩

end Agafonov.Holzer
