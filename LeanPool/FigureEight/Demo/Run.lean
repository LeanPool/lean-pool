/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Demo.Enclosure
public import LeanPool.FigureEight.Soundness.Step
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Soundness of `runD`: the demo-curve checks along a run

Soundness of `runD`: the demo-curve checks along a run.
-/

@[expose] public section

open ComplexConjugate

open ComplexConjugate Set Figure8

namespace Fig8C

/-- demo-curve angle at time `t` (step `h`) -/
noncomputable def φD (h t : ℝ) : ℝ := 2 * αD * t / h

/-- the three demo-curve closeness facts at time `s` -/
def GoodD (h : ℝ) (α : ℝ → PS) (s : ℝ) : Prop :=
  ‖(α s).1 0 - demoCurve (φD h s)‖ ≤ 1 / 100 ∧
  ‖conj ((α s).1 1) - demoCurve (1600 * αD - φD h s)‖ ≤ 1 / 100 ∧
  ‖-conj ((α s).1 2) - demoCurve (1600 * αD + φD h s)‖ ≤ 1 / 100

lemma αD_pos : 0 < αD := by unfold αD; positivity

lemma conj_mem {p : ℂ} {Q : P2} (h : P2.mem p Q) : P2.mem (conj p) ⟨Q.x, Q.y.neg⟩ :=
  ⟨by simpa using h.1, by simpa using IV.neg_mem h.2⟩

lemma nconj_mem {p : ℂ} {Q : P2} (h : P2.mem p Q) : P2.mem (-conj p) ⟨Q.x.neg, Q.y⟩ :=
  ⟨by simpa using IV.neg_mem h.1, by simpa using h.2⟩

lemma chkD_sound {h t s : ℝ} (hh : 0 < h) (hs : s ∈ Icc t (t + h)) {α : ℝ → PS} {Bx : St} {A B C :
    CS}
    (hc : chkD Bx A B C = true) (hm : St.mem (α s) Bx) (hA : CS.mem (φD h t + αD) A)
    (hB : CS.mem (1599 * αD - φD h t) B) (hC : CS.mem (1601 * αD + φD h t) C) : GoodD h α s := by
  unfold chkD at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have hd0 : 0 ≤ φD h s - φD h t := by
    unfold φD; rw [← sub_div]; apply div_nonneg _ hh.le; nlinarith [αD_pos, hs.1]
  have hd1 : φD h s - φD h t ≤ 2 * αD := by
    unfold φD; rw [← sub_div, div_le_iff₀ hh]; nlinarith [αD_pos, hs.2]
  refine ⟨chkPt_sound c1 hA hm.1 ?_, chkPt_sound c2 hB (conj_mem hm.2.1) ?_,
    chkPt_sound c3 hC (nconj_mem hm.2.2.1) ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

section
variable {α : ℝ → PS} {a b : ℝ} (hα : ∀ t ∈ Ioo a b, HasDerivAt α (FR (1 / 2) (α t)) t)
include hα

theorem runD_sound {h : ℝ} (hh : 0 < h) {d : HD} (hd : HDok d h) :
    ∀ (n : ℕ) {t0 : ℝ} {X Y : St} {A B C A' B' C' : CS}, Icc t0 (t0 + n * h) ⊆ Ioo a b →
      runD d n X A B C = some (Y, A', B', C') →
      St.mem (α t0) X → CS.mem (φD h t0 + αD) A → CS.mem (1599 * αD - φD h t0) B →
      CS.mem (1601 * αD + φD h t0) C →
      St.mem (α (t0 + n * h)) Y ∧ CS.mem (φD h (t0 + n * h) + αD) A' ∧
        CS.mem (1599 * αD - φD h (t0 + n * h)) B' ∧ CS.mem (1601 * αD + φD h (t0 + n * h)) C' ∧
        (0 < n → ∀ s ∈ Icc t0 (t0 + n * h), GoodD h α s) := by
  intro n
  induction n with
  | zero =>
    intro t0 X Y A B C A' B' C' _ hr hx hA hB hC
    simp only [runD, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hx, hA, hB, hC, fun h0 => absurd h0 (lt_irrefl 0)⟩
  | succ k ih =>
    intro t0 X Y A B C A' B' C' hab hr hx hA hB hC
    unfold runD at hr
    split at hr
    · simp at hr
    · rename_i Bx Y1 hstep
      split_ifs at hr with hc
      have hab1 : Icc t0 (t0 + h) ⊆ Ioo a b := fun s hs =>
        hab ⟨hs.1, by push_cast at *; nlinarith [hs.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
      obtain ⟨-, -, hin, hy⟩ := step_sound hα hh hab1 hd hstep hx
      have hab2 : Icc (t0 + h) (t0 + h + k * h) ⊆ Ioo a b := fun s hs =>
        hab ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩
      have hφ : φD h (t0 + h) = φD h t0 + 2 * αD := by unfold φD; field_simp
      have hA1 : CS.mem (φD h (t0 + h) + αD) (A.rot base2) := by
        rw [hφ, show φD h t0 + 2 * αD + αD = (φD h t0 + αD) + 2 * αD by ring]
        exact CS.rot_mem hA base2_mem
      have hB1 : CS.mem (1599 * αD - φD h (t0 + h)) (B.rot base2.cj) := by
        rw [hφ, show 1599 * αD - (φD h t0 + 2 * αD) = (1599 * αD - φD h t0) + -(2 * αD) by ring]
        exact CS.rot_mem hB (CS.cj_mem base2_mem)
      have hC1 : CS.mem (1601 * αD + φD h (t0 + h)) (C.rot base2) := by
        rw [hφ, show 1601 * αD + (φD h t0 + 2 * αD) = (1601 * αD + φD h t0) + 2 * αD by ring]
        exact CS.rot_mem hC base2_mem
      obtain ⟨hY, hA', hB', hC', hall⟩ := ih hab2 hr hy hA1 hB1 hC1
      have e : t0 + h + k * h = t0 + ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [e] at hY hA' hB' hC'
      refine ⟨hY, hA', hB', hC', fun _ s hs => ?_⟩
      have hloc : s ≤ t0 + h → GoodD h α s := fun h1 =>
        chkD_sound hh ⟨hs.1, h1⟩ hc (by simpa using hin (s - t0) ⟨by linarith [hs.1], by linarith⟩)
          hA hB hC
      rcases le_total s (t0 + h) with h1 | h1
      · exact hloc h1
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; exact hloc (by push_cast at hs; linarith [hs.2])
        · exact hall hk s ⟨h1, by rw [← e] at hs; linarith [hs.2]⟩

end

end Fig8C
