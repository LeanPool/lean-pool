/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvC

/-!
# The accesses of the island of time `s`, in the order of the integers

`notes-review/WaveBd-blueprint.md`, section 3, package E1. The two branches `h₀ = hh t P`, `h₁ =
hh t' P` of `2^{-P}` map the interval `(t, t')` into its left end and into its right end. So the
images of an interval under
the words of `s` digits are disjoint, and they are ordered as the binary numbers of the words.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Wv
open MLC.Rg
open MLC.Btt (Rb)

/-- the words of `s` digits, first digit first: `hw [d₁, …, d_s] = h_{d₁} ∘ ⋯ ∘ h_{d_s}` -/
noncomputable def hw (P : ℕ) (t t' : ℝ) : List Bool → ℝ → ℝ
  | [], θ => θ
  | d :: w, θ => hh (if d then t' else t) P (hw P t t' w θ)
/-- the number with the binary digits `w` -/
def nm (w : List Bool) : ℕ := w.foldl (fun k d => 2 * k + if d then 1 else 0) 0

/--
E1 = R1 of `W4-check.md`: the accesses of the island of time `s` in the order of the integers.
(Topological half: these rays land in the island; it is in the note.)
-/
def Words : Prop :=
  ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ),
    Nst c (N + 2) n t t' y y' K →
      1 ≤ N →
        ∀ w w' : List Bool,
          w.length = w'.length →
            nm w' = nm w + 1 →
              hw (n N) (t N) (t' N) w (hh (t N) (2 * n N) (t' (N + 1))) <
                  hw (n N) (t N) (t' N) w (hh (t' N) (2 * n N) (t (N + 1))) ∧
                hw (n N) (t N) (t' N) w (hh (t' N) (2 * n N) (t (N + 1))) <
                  hw (n N) (t N) (t' N) w' (hh (t N) (2 * n N) (t' (N + 1)))

lemma nm_foldl (w : List Bool) (k : ℕ) :
    w.foldl (fun k d => 2 * k + if d then 1 else 0) k = k * 2 ^ w.length + nm w := by
  induction w generalizing k with
  | nil => simp [nm]
  | cons d w ih =>
    rw [nm, List.foldl_cons, List.foldl_cons, ih, ih (2 * 0 + _), List.length_cons,
      pow_succ];
    ring

lemma nm_cons (d : Bool) (w : List Bool) :
    nm (d :: w) = (if d then 1 else 0) * 2 ^ w.length + nm w := by
  rw [nm, List.foldl_cons, nm_foldl]; simp

lemma nm_lt (w : List Bool) : nm w < 2 ^ w.length := by
  induction w with
  | nil => simp [nm]
  | cons d w ih => rw [nm_cons, List.length_cons, pow_succ]; cases d <;> simp <;> omega

section
variable {c y y' : ℂ} {P : ℕ} {t t' : ℝ} {K : Set ℂ}

lemma hw_lt (w : List Bool) {x x' : ℝ} (h : x < x') : hw P t t' w x < hw P t t' w x' := by
  induction w with
  | nil => exact h
  | cons d w ih => exact hh_lt P ih

lemma hw_io (L : Lv c P t t' y y' K) (w : List Bool) {x : ℝ} (hx : x ∈ Ioo t t') :
    hw P t t' w x ∈ Ioo t t' := by
  induction w with
  | nil => exact hx
  | cons d w ih =>
    have := hh_ioo L ih
    cases d
    exacts [this.1, this.2.1]

/-- the images of `(t, t')` under two words with consecutive numbers -/
theorem hw_next (L : Lv c P t t' y y' K) :
    ∀ w w' : List Bool,
      w.length = w'.length →
        nm w' = nm w + 1 → ∀ x ∈ Ioo t t', ∀ x' ∈ Ioo t t', hw P t t' w x < hw P t t' w' x'
  | [], [], _, h, _, _, _, _ => by simp [nm] at h
  | [], _ :: _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _ => by simp at h
  | d :: w, d' :: w', hl, h, x, hx, x', hx' =>
    by
    have hl' : w.length = w'.length := by simpa using hl
    have h1 := nm_lt w
    have h2 := nm_lt w'
    rw [nm_cons, nm_cons, ← hl'] at h
    rw [← hl'] at h2
    cases d <;> cases d' <;> simp only [Bool.false_eq_true, ↓reduceIte,
      zero_mul, one_mul, zero_add] at h
    · exact hh_lt P (hw_next L w w' hl' h x hx x' hx')
    · have h3 := (hh_in L (hw_io L w hx)).1.2
      have h4 := (hh_in L (hw_io L w' hx')).2.1
      have h5 := (nums L).2.2.2.2
      exact h3.trans (lt_trans (by linarith) h4)
    · omega
    · exact hh_lt P (hw_next L w w' hl' (by omega) x hx x' hx')
end

/-- **E1.** -/
theorem words : Words := fun c N n t t' y y' K S hN w w' hl h => by
  have L := S.lv N hN (by omega)
  have L₂ := S.lv (N + 1) (by omega) (by omega)
  have hD := L.isDeep L₂ (S.mono (by omega) (by omega))
  have h1 := (hh_all L 2 hD.mem').1
  have h2 := (hh_all L 2 hD.mem).2.1
  rw [mul_comm] at h1 h2
  refine ⟨hw_lt w ?_, hw_next L w w' hl h _ h2 _ h1⟩
  have h3 := (hh_in L (hh_ioo L hD.mem').1).1.2
  have h4 := (hh_in L (hh_ioo L hD.mem).2.1).2.1
  have h5 := (nums L).2.2.2.2
  rw [hh_hh, ← two_mul] at h3 h4
  linarith

end MLC.Wv
