/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Tandem
import Mathlib.Tactic.Linarith

/-! # Iterated queues, the multiline process, and the intertwining identity

Seppäläinen–Sorensen (Prob. Math. Phys. 4 (2023), arXiv:2112.10729v5):

* (3.10) the iterated departure map `D⁽ⁿ⁺¹⁾(Zⁿ, …, Z⁰) = D(D⁽ⁿ⁾(Zⁿ, …, Z¹), Z⁰)`;
* (7.13) the multiline step driven by `B`: `B⁰ = B`, `Bʲ⁺¹ = R(Zʲ, Bʲ)`, output `D(Zʲ, Bʲ)`;
* (7.12) (Theorem 7.7 with `k = n - 1`): `D⁽ⁿ⁺²⁾(Zⁿ, …, Z⁰, B) = D⁽ⁿ⁺¹⁾(D(Zⁿ, Bⁿ), …, D(Z⁰, B⁰))`.

Sequences are indexed by `ℕ` with index `0` the lowest slope; every map only reads the indices
up to the one it outputs, so finite tuples are handled by extension. The slope hypotheses are
`SlopesUpTo Z λ n`: `Zⁱ` has slope `λ i` for `i ≤ n`, strictly increasing. -/

public section

namespace KPZIdentification.StationaryHorizon

/-- The shifted sequence `j ↦ Z (j + 1)`. -/
@[expose] def seqShift (Z : ℕ → C(ℝ, ℝ)) : ℕ → C(ℝ, ℝ) := fun j => Z (j + 1)

/-- The sequence `B, Z 0, Z 1, …`. -/
@[expose] def seqCons (B : C(ℝ, ℝ)) (Z : ℕ → C(ℝ, ℝ)) : ℕ → C(ℝ, ℝ)
  | 0 => B
  | j + 1 => Z j

/-- The iterated departure map: `iterD n Z = D⁽ⁿ⁺¹⁾(Zⁿ, …, Z⁰)` (SS23b (3.10)). -/
@[expose] noncomputable def iterD : ℕ → (ℕ → C(ℝ, ℝ)) → C(ℝ, ℝ)
  | 0, Z => Z 0
  | n + 1, Z => queueD (iterD n (seqShift Z)) (Z 0)

/-- The dual service sequence of the multiline step: `B⁰ = B`, `Bʲ⁺¹ = R(Zʲ, Bʲ)`. -/
@[expose] noncomputable def dualSeq (B : C(ℝ, ℝ)) (Z : ℕ → C(ℝ, ℝ)) : ℕ → C(ℝ, ℝ)
  | 0 => B
  | j + 1 => queueR (Z j) (dualSeq B Z j)

/-- The multiline step (SS23b (7.13)): line `j` becomes `D(Zʲ, Bʲ)`. -/
@[expose] noncomputable def multiline (B : C(ℝ, ℝ)) (Z : ℕ → C(ℝ, ℝ)) (j : ℕ) : C(ℝ, ℝ) :=
  queueD (Z j) (dualSeq B Z j)

/-- Slopes of the first `n + 1` lines, strictly increasing. -/
@[expose] def SlopesUpTo (Z : ℕ → C(ℝ, ℝ)) (lam : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i ≤ n, HasSlope (Z i) (lam i)) ∧ ∀ i < n, lam i < lam (i + 1)

theorem iterD_zero (Z : ℕ → C(ℝ, ℝ)) : iterD 0 Z = Z 0 := rfl

theorem iterD_succ (n : ℕ) (Z : ℕ → C(ℝ, ℝ)) :
    iterD (n + 1) Z = queueD (iterD n (seqShift Z)) (Z 0) := rfl

theorem seqShift_seqCons (B : C(ℝ, ℝ)) (Z : ℕ → C(ℝ, ℝ)) : seqShift (seqCons B Z) = Z := rfl

/-- `iterD n` only reads the indices `≤ n`. -/
theorem iterD_congr {n : ℕ} {Z Z' : ℕ → C(ℝ, ℝ)} (h : ∀ i ≤ n, Z i = Z' i) :
    iterD n Z = iterD n Z' := by
  induction n generalizing Z Z' with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [iterD_succ, iterD_succ, ih (Z := seqShift Z) (Z' := seqShift Z')
      fun i hi => h (i + 1) (by omega), h 0 (by omega)]

section Slopes

variable {Z : ℕ → C(ℝ, ℝ)} {lam : ℕ → ℝ} {n : ℕ}

theorem SlopesUpTo.mono (h : SlopesUpTo Z lam n) {m : ℕ} (hm : m ≤ n) : SlopesUpTo Z lam m :=
  ⟨fun i hi => h.1 i (hi.trans hm), fun i hi => h.2 i (by omega)⟩

theorem SlopesUpTo.shift (h : SlopesUpTo Z lam (n + 1)) :
    SlopesUpTo (seqShift Z) (fun j => lam (j + 1)) n :=
  ⟨fun i hi => h.1 (i + 1) (by omega), fun i hi => h.2 (i + 1) (by omega)⟩

theorem SlopesUpTo.lt {i j : ℕ} (h : SlopesUpTo Z lam n) (hij : i < j) (hj : j ≤ n) :
    lam i < lam j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | heq
    · exact (ih hlt (by omega)).trans (h.2 j (by omega))
    · subst heq; exact h.2 i (by omega)

theorem SlopesUpTo.le {i j : ℕ} (h : SlopesUpTo Z lam n) (hij : i ≤ j) (hj : j ≤ n) :
    lam i ≤ lam j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (h.lt hlt hj).le

/-- Iterating SS23b Lemma 7.3: `D⁽ⁿ⁺¹⁾(Zⁿ, …, Z⁰)` has the slope of `Zⁿ`. -/
theorem hasSlope_iterD (h : SlopesUpTo Z lam n) : HasSlope (iterD n Z) (lam n) := by
  induction n generalizing Z lam with
  | zero => exact h.1 0 le_rfl
  | succ n ih =>
    rw [iterD_succ]
    exact hasSlope_queueD (ih h.shift) (h.1 0 (by omega)) (h.lt (by omega) le_rfl)

end Slopes

section Multiline

theorem dualSeq_shift (B : C(ℝ, ℝ)) (Z : ℕ → C(ℝ, ℝ)) (j : ℕ) :
    dualSeq (queueR (Z 0) B) (seqShift Z) j = dualSeq B Z (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change queueR (Z (j + 1)) (dualSeq (queueR (Z 0) B) (seqShift Z) j) =
      queueR (Z (j + 1)) (dualSeq B Z (j + 1))
    rw [ih]

theorem multiline_shift (B : C(ℝ, ℝ)) (Z : ℕ → C(ℝ, ℝ)) :
    multiline (queueR (Z 0) B) (seqShift Z) = seqShift (multiline B Z) := by
  funext j
  simp only [multiline, seqShift, dualSeq_shift]

theorem multiline_zero (B : C(ℝ, ℝ)) (Z : ℕ → C(ℝ, ℝ)) : multiline B Z 0 = queueD (Z 0) B := rfl

/-- The dual lines keep the driving slope (SS23b Lemma 7.8). -/
theorem hasSlope_dualSeq {B : C(ℝ, ℝ)} {Z : ℕ → C(ℝ, ℝ)} {a : ℝ} {lam : ℕ → ℝ} {n : ℕ}
    (hB : HasSlope B a) (ha : a < lam 0) (h : SlopesUpTo Z lam n) :
    ∀ j ≤ n + 1, HasSlope (dualSeq B Z j) a := by
  intro j hj
  induction j with
  | zero => exact hB
  | succ j ih =>
    exact hasSlope_queueR (h.1 j (by omega)) (ih (by omega))
      (ha.trans_le (h.le (Nat.zero_le j) (by omega)))

theorem hasSlope_multiline {B : C(ℝ, ℝ)} {Z : ℕ → C(ℝ, ℝ)} {a : ℝ} {lam : ℕ → ℝ} {n : ℕ}
    (hB : HasSlope B a) (ha : a < lam 0) (h : SlopesUpTo Z lam n) :
    SlopesUpTo (multiline B Z) lam n :=
  ⟨fun j hj => hasSlope_queueD (h.1 j hj) (hasSlope_dualSeq hB ha h j (by omega))
    (ha.trans_le (h.le (Nat.zero_le j) hj)), h.2⟩

/-- **SS23b (7.12)** (Theorem 7.7, `k = n - 1`): feeding `B` below the lines equals applying the
iterated departure map to the multiline outputs. -/
theorem iterD_seqCons {B : C(ℝ, ℝ)} {Z : ℕ → C(ℝ, ℝ)} {a : ℝ} {lam : ℕ → ℝ} {n : ℕ}
    (hB : HasSlope B a) (ha : a < lam 0) (h : SlopesUpTo Z lam n) :
    iterD (n + 1) (seqCons B Z) = iterD n (multiline B Z) := by
  induction n generalizing B Z a lam with
  | zero => rfl
  | succ n ih =>
    have hZ0 := h.1 0 (by omega)
    have hB' : HasSlope (queueR (Z 0) B) a := hasSlope_queueR hZ0 hB ha
    have ha' : a < lam 1 := ha.trans (h.2 0 (by omega))
    have hIH := ih hB' ha' h.shift
    have htop : HasSlope (iterD n (seqShift Z)) (lam (n + 1)) := hasSlope_iterD h.shift
    rw [iterD_succ, seqShift_seqCons, iterD_succ]
    change queueD (queueD (iterD n (seqShift Z)) (Z 0)) B = _
    rw [← queueD_tandem (hZ0.futureDecay_sub hB ha)
      (htop.futureDecay_sub hZ0 (h.lt (by omega) le_rfl))]
    have hL : queueD (iterD n (seqShift Z)) (queueR (Z 0) B) =
        iterD (n + 1) (seqCons (queueR (Z 0) B) (seqShift Z)) := rfl
    rw [hL, hIH, multiline_shift, iterD_succ]
    rfl

/-- The deterministic intertwining behind SS23b Theorem 7.11: one service step applied to the
`i`-th multiclass line equals the `i`-th multiclass line of the multiline output. -/
theorem queueD_iterD {B : C(ℝ, ℝ)} {Z : ℕ → C(ℝ, ℝ)} {a : ℝ} {lam : ℕ → ℝ} {n : ℕ}
    (hB : HasSlope B a) (ha : a < lam 0) (h : SlopesUpTo Z lam n) :
    queueD (iterD n Z) B = iterD n (multiline B Z) :=
  iterD_seqCons hB ha h

end Multiline

end KPZIdentification.StationaryHorizon
