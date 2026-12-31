/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegComp
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformIndexEncoding

/-!
# Register programs computing numerical functions, and calls

A function of `r` natural arguments is register-computable when a command
of the guarded register language computes it from any state carrying the
arguments, within a polynomial capacity of the argument size. Calls copy
the arguments into a private block, run the callee there and copy the
result out (Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

section Size

/-- Size parameter of an argument tuple for capacity purposes. -/
def rBase {r : ℕ} (a : Fin r → ℕ) : ℕ := holzerIndexNorm a + r + 2

/-- Capacity allowed to a program of degree `d`. -/
def rCap {r : ℕ} (a : Fin r → ℕ) (d : ℕ) : ℕ := rBase a ^ (d + 1)

theorem rBase_ge {r : ℕ} (a : Fin r → ℕ) : 3 ≤ rBase a := by
  have := holzerIndexNorm_pos a
  unfold rBase
  omega

theorem lt_rBase {r : ℕ} (a : Fin r → ℕ) (i : Fin r) : a i < rBase a := by
  have := holzerIndexNorm_coordinate a i
  unfold rBase
  omega

theorem rBase_le_rCap {r : ℕ} (a : Fin r → ℕ) (d : ℕ) : rBase a ≤ rCap a d := by
  unfold rCap
  calc rBase a = rBase a ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by have := rBase_ge a; omega) (by omega)

theorem rCap_mono {r : ℕ} (a : Fin r → ℕ) {d d' : ℕ} (h : d ≤ d') :
    rCap a d ≤ rCap a d' :=
  Nat.pow_le_pow_right (by have := rBase_ge a; omega) (by omega)

theorem lt_rCap {r : ℕ} (a : Fin r → ℕ) (i : Fin r) (d : ℕ) : a i < rCap a d :=
  lt_of_lt_of_le (lt_rBase a i) (rBase_le_rCap a d)

theorem rCap_pos {r : ℕ} (a : Fin r → ℕ) (d : ℕ) : 0 < rCap a d := by
  have := rBase_ge a
  unfold rCap
  exact pow_pos (by omega) _

end Size

/-- A register program computing `g`, with its input registers, output register
and capacity degree (Holzer, Lemma 7). -/
structure RProg (r : ℕ) (g : (Fin r → ℕ) → ℕ) where
  /-- Number of registers available to the arithmetic program. -/
  m : ℕ
  /-- Register command implementing the program. -/
  c : RCmd m
  /-- Location of each argument in the register file. -/
  ι : Fin r → Fin m
  /-- Register holding the result on termination. -/
  out : Fin m
  /-- Exponent controlling the program's register capacity. -/
  d : ℕ
  inj : Function.Injective ι
  spec : ∀ (a : Fin r → ℕ) (C : ℕ), rCap a d ≤ C → ∀ s : Fin m → ℕ,
    (∀ j, s j < C) → (∀ i, s (ι i) = a i) → ∃ b, RRun C c s b ∧ b out = g a

/-- Register computability. -/
def RegComp (r : ℕ) (g : (Fin r → ℕ) → ℕ) : Prop := Nonempty (RProg r g)

/-- The initial state carrying the arguments in the input registers. -/
noncomputable def rInit {r m : ℕ} (ι : Fin r → Fin m) (a : Fin r → ℕ) : Fin m → ℕ := by
  classical exact fun j => if h : ∃ i, ι i = j then a h.choose else 0

theorem rInit_apply {r m : ℕ} {ι : Fin r → Fin m} (hι : Function.Injective ι)
    (a : Fin r → ℕ) (i : Fin r) : rInit ι a (ι i) = a i := by
  classical
  unfold rInit
  have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
  rw [dite_eq_left h]
  congr 1
  exact hι h.choose_spec

theorem rInit_lt {r m : ℕ} (ι : Fin r → Fin m) (a : Fin r → ℕ) (d : ℕ) (j : Fin m) :
    rInit ι a j < rCap a d := by
  classical
  unfold rInit
  by_cases h : ∃ i, ι i = j
  · rw [dite_eq_left h]
    exact lt_rCap a _ d
  · rw [dite_eq_right h]
    exact rCap_pos a d

/-- The value of a register-computable function is below the capacity. -/
theorem RProg.value_lt {r : ℕ} {g : (Fin r → ℕ) → ℕ} (P : RProg r g)
    (a : Fin r → ℕ) : g a < rCap a P.d := by
  obtain ⟨b, hb, hout⟩ := P.spec a (rCap a P.d) le_rfl (rInit P.ι a)
    (rInit_lt P.ι a P.d) (rInit_apply P.inj a)
  rw [← hout]
  exact RRun.capBound hb (rInit_lt P.ι a P.d) P.out

section Call

variable {M r : ℕ}

theorem rCopyArgs_run {C : ℕ} (tgt srcs : Fin r → Fin M)
    (htgt : Function.Injective tgt) (hd : ∀ i j, tgt i ≠ srcs j)
    (s : Fin M → ℕ) :
    ∃ s', RRun C (rSeqOfFn r (fun i => RCmd.copy (tgt i) (srcs i))) s s' ∧
      (∀ i, s' (tgt i) = s (srcs i)) ∧ ∀ j, (∀ i, tgt i ≠ j) → s' j = s j := by
  have step : ∀ t : Fin r, ∀ s1 : Fin M → ℕ,
      ((∀ i : Fin r, i.val < t.val → s1 (tgt i) = s (srcs i)) ∧
        ∀ j, (∀ i, tgt i ≠ j) → s1 j = s j) →
      ∃ s', RRun C (RCmd.copy (tgt t) (srcs t)) s1 s' ∧
        ((∀ i : Fin r, i.val < t.val + 1 → s' (tgt i) = s (srcs i)) ∧
          ∀ j, (∀ i, tgt i ≠ j) → s' j = s j) := by
    intro t s1 ⟨h1, h2⟩
    refine ⟨uniformRegWrite s1 (tgt t) (s1 (srcs t)), RRun.copy _ _ _ (hd t t), ?_, ?_⟩
    · intro i hi
      unfold uniformRegWrite
      by_cases hit : i = t
      · subst hit
        simp only [ite_true]
        exact h2 _ (fun l => hd l i)
      · have hne : tgt i ≠ tgt t := fun e => hit (htgt e)
        simp only [hne, ite_false]
        apply h1
        have : i.val ≠ t.val := fun e => hit (Fin.ext e)
        omega
    · intro j hj
      unfold uniformRegWrite
      have : j ≠ tgt t := fun e => hj t e.symm
      simp only [this, ite_false]
      exact h2 j hj
  obtain ⟨s', h, hinv⟩ := rSeqOfFn_run (C := C)
    (fun t s' => (∀ i : Fin r, i.val < t → s' (tgt i) = s (srcs i)) ∧
      ∀ j, (∀ i, tgt i ≠ j) → s' j = s j) r _ step s
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  exact ⟨s', h, fun i => hinv.1 i i.isLt, hinv.2⟩

/-- The command calling a register program on source registers. -/
def RProg.call {g : (Fin r → ℕ) → ℕ} (P : RProg r g) (ρ : Fin P.m → Fin M)
    (srcs : Fin r → Fin M) (dest : Fin M) : RCmd M :=
  .seq (rSeqOfFn r (fun i => RCmd.copy (ρ (P.ι i)) (srcs i)))
    (.seq (P.c.rmap ρ) (.copy dest (ρ P.out)))

/-- A call deposits the value in `dest`, and touches nothing outside the callee block
and `dest`. -/
theorem RProg.call_run {g : (Fin r → ℕ) → ℕ} (P : RProg r g)
    (ρ : Fin P.m → Fin M) (hρ : Function.Injective ρ) (srcs : Fin r → Fin M)
    (dest : Fin M) (hs : ∀ i l, srcs i ≠ ρ l) (hd : ∀ l, dest ≠ ρ l)
    (C : ℕ) (a : Fin r → ℕ) (hC : rCap a P.d ≤ C) (s : Fin M → ℕ)
    (hlt : ∀ j, s j < C) (hargs : ∀ i, s (srcs i) = a i) :
    ∃ s', RRun C (P.call ρ srcs dest) s s' ∧ s' dest = g a ∧
      (∀ j, j ≠ dest → (∀ l, ρ l ≠ j) → s' j = s j) ∧ ∀ j, s' j < C := by
  have hinj : Function.Injective (fun i => ρ (P.ι i)) :=
    fun i j h => P.inj (hρ h)
  obtain ⟨s1, r1, v1, f1⟩ := rCopyArgs_run (C := C) (fun i => ρ (P.ι i)) srcs hinj
    (fun i j => (hs j (P.ι i)).symm) s
  have hlt1 := RRun.capBound r1 hlt
  obtain ⟨b, hb, hout⟩ := P.spec a C hC (fun j => s1 (ρ j)) (fun j => hlt1 _)
    (fun i => (v1 i).trans (hargs i))
  obtain ⟨b', rb, vb, fb⟩ := RRun.rmap hρ hb s1 (fun _ => rfl)
  have hout' : b' (ρ P.out) = g a := by rw [vb]; exact hout
  have hne : dest ≠ ρ P.out := hd _
  refine ⟨uniformRegWrite b' dest (b' (ρ P.out)),
    RRun.seq r1 (RRun.seq rb (RRun.copy _ _ _ hne)), ?_, ?_, ?_⟩
  · unfold uniformRegWrite
    simp [hout']
  · intro j hjd hj
    unfold uniformRegWrite
    simp only [hjd, ite_false]
    rw [fb j hj]
    exact f1 j (fun i => hj _)
  · have hall := RRun.capBound (RRun.seq r1 (RRun.seq rb (RRun.copy _ _ _ hne))) hlt
    exact hall

end Call

end Agafonov.Holzer
