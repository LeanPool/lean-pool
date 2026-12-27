/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvQ
public import LeanPool.MandelbrotLocalConnectivity.WvN

/-!
# Waves, E2: the rays of the island over the marks are the rays of the words

A ray `θ` that lands in the island `Il … i r`, and that `f^{r P}` maps onto one of the two marks
of the place `1` in the petal `i`, is the ray of a word of `r` digits (`Cx.word_marks` is the
converse).
So it is the mark of the place `r + 1` of the same side, or it is strictly between the two marks
of the place `r + 1`.

* `Cx.digits`: the digits of a ray that lands in the petal;
* `hw_ge`, `hw_le`: the words `0…0` and `1…1` are the ends;
* **`Cx.ray_back`**: the statement above, with the sector `Gi`; **`ray_back`**: the same in the
  notation of the levels (`e1`, `e2`, `Gs`).
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c y y' v v' : ℂ} {P m q : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ} {x : ℕ → ℂ}

/-! ## 1. The ends of the words -/

/-- the word `0…0` is the least, strictly -/
lemma hw_ge (L : Lv c P t t' y y' K) (w : List Bool) :
    (∀ θ, hw P t t' w θ = hh t (P * w.length) θ) ∨
      ∀ θ ∈ Ioo t t', ∀ θ' ∈ Ioo t t', hh t (P * w.length) θ < hw P t t' w θ' :=
  by
  induction w with
  | nil => exact .inl fun θ => by simp [hw, hh_zero]
  | cons d w
    ih =>
    have e : ∀ θ, hh t (P * (d :: w).length) θ = hh t P (hh t (P * w.length) θ) := fun θ =>
      by rw [hh_hh, List.length_cons]; congr 1; ring
    cases d
    · rcases ih with ih | ih
      · exact .inl fun θ => by rw [e, ← ih]; simp [hw]
      · exact .inr fun θ hθ θ' hθ' => by rw [e, hw]; simpa using hh_lt P (ih θ hθ θ' hθ')
    · refine .inr fun θ hθ θ' hθ' => ?_
      have h1 := (hh_in L (hh_all L w.length hθ).1).1.2
      have h2 := (hh_in L (hw_io L w hθ')).2.1
      have h3 := (nums L).2.2.2.2
      rw [e, hw]; simp only [ite_true]; linarith

/-- the word `1…1` is the greatest, strictly -/
lemma hw_le (L : Lv c P t t' y y' K) (w : List Bool) :
    (∀ θ, hw P t t' w θ = hh t' (P * w.length) θ) ∨
      ∀ θ ∈ Ioo t t', ∀ θ' ∈ Ioo t t', hw P t t' w θ' < hh t' (P * w.length) θ :=
  by
  induction w with
  | nil => exact .inl fun θ => by simp [hw, hh_zero]
  | cons d w
    ih =>
    have e : ∀ θ, hh t' (P * (d :: w).length) θ = hh t' P (hh t' (P * w.length) θ) :=
      fun θ => by rw [hh_hh, List.length_cons]; congr 1; ring
    cases d
    · refine .inr fun θ hθ θ' hθ' => ?_
      have h1 := (hh_in L (hw_io L w hθ')).1.2
      have h2 := (hh_in L (hh_all L w.length hθ).2.1).2.1
      have h3 := (nums L).2.2.2.2
      rw [e, hw]; simp only [Bool.false_eq_true, ite_false]; linarith
    · rcases ih with ih | ih
      · exact .inl fun θ => by rw [e, ← ih]; simp [hw]
      · exact .inr fun θ hθ θ' hθ' => by rw [e, hw]; simpa using hh_lt P (ih θ hθ θ' hθ')

/-! ## 2. The digits of a ray -/

/-- one digit -/
lemma digit_one (L : Lv c P t t' y y' K) {α : ℝ} {u : ℂ}
    (hα : α ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t')
    (l : Ld (Rb c) α u) :
    ∃ d : Bool,
      ∃ β ∈ Ioo t t', α = hh (if d then t' else t) P β ∧ Ld (Rb c) β ((f c)^[P] u) :=
  by
  have q : (0 : ℝ) < 2 ^ P := by positivity
  have key :
    ∀ d : Bool,
      α = hh (en t t' d) P (en t t' d + 2 ^ P * (α - en t t' d)) ∧
        Ld (Rb c) (en t t' d + 2 ^ P * (α - en t t' d)) ((f c)^[P] u) :=
    fun d => by
    obtain ⟨A, hA⟩ := en_int L d
    refine ⟨by unfold hh; field_simp; ring, ?_⟩
    have h1 := L.dyn.ld_add (-A) (L.dyn.ld_iter l P)
    have h2 := hA (en t t' d)
    rw [hh_self] at h2
    convert h1 using 1
    push_cast; linarith
  have e : 2 ^ P * ((t' - t) / 2 ^ P) = t' - t := by field_simp
  rcases hα with h | h
  · refine ⟨false, _, ?_, key false⟩
    simp only [en, Bool.false_eq_true, ite_false]
    have h1 := mul_pos q (sub_pos.2 h.1)
    have h2 := mul_lt_mul_of_pos_left (show α - t < (t' - t) / 2 ^ P by linarith [h.2]) q
    constructor <;> linarith
  · refine ⟨true, _, ?_, key true⟩
    simp only [en, ite_true]
    have h1 := mul_pos q (sub_pos.2 h.2)
    have h2 := mul_lt_mul_of_pos_left (show t' - α < (t' - t) / 2 ^ P by linarith [h.1]) q
    constructor <;> linarith

namespace Cx
variable (H : Cx c y y' v v' P m t t' s s' K K₂ x)
include H

/-- a point of the petal that does not come to the root point is in the strip -/
lemma off_S {u : ℂ} (hu : u ∈ K) (ho : ∀ k, (f c)^[k] u ≠ y) : u ∈ Sec' (Rb c) P y y' t t' := by
  refine TnI.sec'_of H.L.A (K_clos H.L hu) (H.L.I.sub hu) (ho 0) fun h => ho P ?_
  rw [h]; exact H.L.map'

/-- the digits of a ray that lands in the petal -/
lemma digits (r : ℕ) :
    ∀ {u : ℂ} {α : ℝ},
      u ∈ K →
        (∀ k, (f c)^[k] u ≠ y) →
          α ∈ Icc t t' →
            Ld (Rb c) α u →
              ∃ w : List Bool,
                w.length = r ∧
                  ∃ β ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t',
                    α = hw P t t' w β :=
  by
  induction r with
  | zero => exact fun {u α} hu ho hα l => ⟨[], rfl, α, H.ang_S hα (H.off_S hu ho) l, rfl⟩
  | succ r ih =>
    intro u α hu ho hα l
    obtain ⟨d, β, hβ, e, l'⟩ := digit_one H.L (H.ang_S hα (H.off_S hu ho) l) l
    obtain ⟨w, hw', β', hβ', e'⟩ :=
      ih (H.L.I.maps hu) (fun k => by rw [← Function.iterate_add_apply]; exact ho _)
        (Ioo_subset_Icc_self hβ) l'
    exact ⟨d :: w, by rw [List.length_cons, hw'], β', hβ', by rw [hw, ← e', e]⟩

/-- the mark `d` of the place 1 in the strip -/
lemma mark_in (d : Bool) :
    (if d then hh t' (2 * P) s else hh t (2 * P) s') ∈
      Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t' :=
  by
  have e : ∀ a θ, hh a (2 * P) θ = hh a P (hh a P θ) := fun a θ => by
    rw [hh_hh]; congr 1
    ring
  cases d
  · simp only [Bool.false_eq_true, ite_false]; rw [e];
    exact .inl (hh_in H.L (hh_ioo H.L H.hs').1).1
  · simp only [ite_true]; rw [e]; exact .inr (hh_in H.L (hh_ioo H.L H.hs).2.1).2

/-- `f^i` is injective on the angles of the strip -/
lemma ang_inj {i : ℕ} (hi : i < P) {α β : ℝ}
    (hα : α ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t')
    (hβ : β ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t') {k : ℤ}
    (h : 2 ^ i * α = 2 ^ i * β + k) : α = β :=
  by
  have q : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨κ, -, -, k1, k2, -⟩ := H.gi_ang hi 0
  have norm :
    ∀ α ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t',
      (2 ^ i * α ∈ Ioo (2 ^ i * t) (2 ^ i * (t + (t' - t) / 2 ^ P))) ∨
        2 ^ i * α - κ ∈ Ioo (2 ^ i * (t' - (t' - t) / 2 ^ P) - κ) (2 ^ i * t' - κ) :=
    by
    rintro α (h | h)
    · exact .inl ⟨mul_lt_mul_of_pos_left h.1 q, mul_lt_mul_of_pos_left h.2 q⟩
    · exact
        .inr
          ⟨by linarith [mul_lt_mul_of_pos_left h.1 q], by
            linarith [mul_lt_mul_of_pos_left h.2 q]⟩
  have fin : ∀ j : ℤ, (-1 : ℝ) < j → (j : ℝ) < 1 → j = 0 := fun j h1 h2 =>
    by
    have h1 : (-1 : ℤ) < j := by exact_mod_cast h1
    have h2 : j < (1 : ℤ) := by exact_mod_cast h2
    omega
  have m0 := mul_lt_mul_of_pos_left (nums H.L).2.1 q
  have m1 :=
    mul_lt_mul_of_pos_left (show t < t + (t' - t) / 2 ^ P by linarith [(nums H.L).2.2.2.1])
      q
  have m2 :=
    mul_lt_mul_of_pos_left
      (show t' - (t' - t) / 2 ^ P < t' by linarith [(nums H.L).2.2.2.1]) q
  refine mul_left_cancel₀ q.ne' ?_
  rcases norm α hα with a | a <;> rcases norm β hβ with b | b
  · have := fin k (by linarith [a.1, b.2]) (by linarith [a.2, b.1]); subst this;
    simpa using h
  · exfalso
    have :=
      fin (k + κ) (by push_cast; linarith [a.1, b.2]) (by push_cast; linarith [a.2, b.1])
    have : (k : ℝ) + κ = 0 := by exact_mod_cast this
    linarith [a.2, b.1]
  · exfalso
    have :=
      fin (k - κ) (by push_cast; linarith [a.1, b.2]) (by push_cast; linarith [a.2, b.1])
    have : (k : ℝ) - κ = 0 := by exact_mod_cast this
    linarith [a.1, b.2]
  · have := fin k (by linarith [a.1, b.2]) (by linarith [a.2, b.1]); subst this;
    simpa using h

/-- **The rays of the island over the marks.** -/
theorem ray_back (hq : m = P * q) {i : ℕ} (hi : i < P) (r : ℕ) {θ : ℝ} {z : ℂ} (hz : z ∈ Il c P m
    K i r) (l : Ld (Rb c) θ z) (d : Bool) {a : ℤ}
    (h : 2 ^ (r * P) * θ = 2 ^ i * (if d then hh t' (2 * P) s else hh t (2 * P) s') + a) :
    (∃ b : ℤ, θ = (if d then 2 ^ i * hh t' (P * (r + 1 + 1)) s - ⌊2 ^ i * hh t' (P * (r + 1 + 1))
        s - 2 ^ i * hh t (P * (r + 1 + 1)) s'⌋ else 2 ^ i * hh t (P * (r + 1 + 1)) s') + b) ∨
    (∃ b : ℤ, θ + b ∈ Ioo (2 ^ i * hh t (P * (r + 1 + 1)) s') (2 ^ i * hh t' (P * (r + 1 + 1))
        s - ⌊2 ^ i * hh t' (P * (r + 1 + 1)) s - 2 ^ i * hh t (P * (r + 1 + 1)) s'⌋)) ∧
      ∀ τ > 0, Rb c θ τ ∈ Gi c P t t' s s' x i (r + 1) := by
  have q0 : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have hz' := hz
  rw [H.isl_eq hq hi] at hz'
  obtain ⟨u, hu, rfl⟩ := hz'
  -- the point is not over the orbit of the root point
  have ho : ∀ k, (f c)^[k] u ≠ y := fun k e => by
    obtain ⟨j, hj, hw⟩ := mem_bsh.1 hz.2
    have h1 := lit_off H.L H.L₂ H.h (M := r * P) (u := (f c)^[i] u) (mem_iUnion₂.2 ⟨j,
        Finset.mem_range.2 hj.1, hw⟩)
    refine h1.2 k i ?_
    rw [iter_add, Nat.add_comm, ← iter_add, e]
  -- the ray at `u`
  obtain ⟨θ', k, l', e1⟩ := ld_lift H.L.hc i l rfl
  obtain ⟨τ, h1, h2⟩ := ((l'.eventually (H.op_S.mem_nhds (H.off_S hu.1 ho))).and
      self_mem_nhdsWithin).exists
  obtain ⟨k', hk'⟩ := H.L.A.angle_sec' h2 h1
  have hα : θ' + k' ∈ Icc t t' := by rcases hk' with h | h <;> exact ⟨by linarith [h.1],
      by linarith [h.2]⟩
  obtain ⟨w, hwl, β, hβ, e2⟩ := H.digits r hu.1 ho hα (H.dy.ld_add k' l')
  -- the last angle is the mark
  obtain ⟨A, hA⟩ := hw_turn H.L w
  have hβ' : β = if d then hh t' (2 * P) s else hh t (2 * P) s' := by
    refine H.ang_inj hi hβ (H.mark_in d) (k := a + 2 ^ (r * P) * (k + 2 ^ i * k') - 2 ^ i * A) ?_
    have h3 := hA β
    rw [← e2, hwl, Nat.mul_comm P r] at h3
    push_cast
    linear_combination h - 2 ^ i * h3 + 2 ^ (r * P) * e1
  subst hβ'
  set μ : ℝ := if d then hh t' (2 * P) s else hh t (2 * P) s' with hμ
  have eθ : θ = 2 ^ i * hw P t t' w μ - ((k + 2 ^ i * k' : ℤ) : ℝ) :=
      by push_cast; linear_combination 2 ^ i * e2 - e1
  -- the two ends
  have i1 : hh t (2 * P) s' ∈ Ioo t t' := by rw [Nat.mul_comm]; exact (hh_all H.L 2 H.hs').1
  have i2 : hh t' (2 * P) s ∈ Ioo t t' := by rw [Nat.mul_comm]; exact (hh_all H.L 2 H.hs).2.1
  have i3 : hh t (2 * P) s' < hh t' (2 * P) s := by
    have h1 := H.mark_in false; have h2 := H.mark_in true
    have e : ∀ a θ, hh a (2 * P) θ = hh a P (hh a P θ) := fun a θ => by rw [hh_hh]; congr 1; ring
    have h3 := (hh_in H.L (hh_ioo H.L H.hs').1).1.2
    have h4 := (hh_in H.L (hh_ioo H.L H.hs).2.1).2.1
    rw [← e] at h3 h4; linarith
  have iμ : μ ∈ Ioo t t' := by rw [hμ]; cases d; exacts [i1, i2]
  have eL : hh t (P * (r + 1 + 1)) s' = hh t (P * w.length) (hh t (2 * P) s') :=
      by rw [hh_hh, hwl]; congr 1; ring
  have eU : hh t' (P * (r + 1 + 1)) s = hh t' (P * w.length) (hh t' (2 * P) s) :=
      by rw [hh_hh, hwl]; congr 1; ring
  have lo : (d = false ∧ hw P t t' w μ = hh t (P * (r + 1 + 1)) s') ∨ hh t (P * (r + 1 + 1))
      s' < hw P t t' w μ := by
    rw [eL]
    rcases hw_ge H.L w with g | g
    · cases d
      · exact .inl ⟨rfl, by rw [g, hμ]; simp⟩
      · refine .inr ?_
        rw [g, hμ]; simpa using hh_lt _ i3
    · exact .inr (g _ i1 _ iμ)
  have up : (d = true ∧ hw P t t' w μ = hh t' (P * (r + 1 + 1)) s) ∨ hw P t t' w μ < hh t' (P * (r
      + 1 + 1)) s := by
    rw [eU]
    rcases hw_le H.L w with g | g
    · cases d
      · refine .inr ?_
        rw [g, hμ]; simpa using hh_lt _ i3
      · exact .inl ⟨rfl, by rw [g, hμ]; simp⟩
    · exact .inr (g _ i2 _ iμ)
  obtain ⟨κ, k0, -, k1, k2, k3, k4, k5, k6⟩ := H.gi_ang hi (r + 1)
  obtain ⟨g0, -, -⟩ := H.gi_ld i (r + 1)
  unfold Gi
  rw [k0]
  rcases lo with ⟨rfl, lo⟩ | lo
  · exact .inl ⟨-(k + 2 ^ i * k'), by rw [eθ, lo]; simp only
      [Bool.false_eq_true, ite_false]; push_cast; ring⟩
  rcases up with ⟨rfl, up⟩ | up
  · exact .inl ⟨κ - (k + 2 ^ i * k'), by rw [eθ, up]; simp only [ite_true]; push_cast; ring⟩
  have lo' := mul_lt_mul_of_pos_left lo q0
  have up' := mul_lt_mul_of_pos_left up q0
  have key : ∃ b : ℤ, θ + b ∈ Ioo (2 ^ i * hh t (P * (r + 1 + 1)) s') (2 ^ i * hh t' (P * (r + 1 +
      1)) s - κ) := by
    rw [← e2] at lo' up' eθ
    rcases hk' with h | h
    · have := mul_lt_mul_of_pos_left h.2 q0
      exact ⟨k + 2 ^ i * k', by rw [eθ, sub_add_cancel]; exact ⟨lo', by linarith⟩⟩
    · have := mul_lt_mul_of_pos_left h.1 q0
      exact ⟨k + 2 ^ i * k' - κ, by rw [eθ, Int.cast_sub _ κ]; constructor <;> linarith⟩
  refine .inr ⟨key, fun τ hτ => ?_⟩
  obtain ⟨b, hb⟩ := key
  rw [← H.dy.add θ b hτ]
  exact H.dy.mem_sec g0 (hb.1.trans hb.2) (by linarith) hb hτ
end Cx

/-! ## 3. The notation of the levels -/

section
variable {l : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {y y' : ℕ → ℂ} {K : ℕ → Set ℂ}

/--
**The rays of the island over the marks**, for a nest with a chain: `e1 … 1`, `e2 … 1` are the
marks of the place 1.
-/
theorem ray_back (S : Nst c (l + 2) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    {i : ℕ} (hi : i < n l) (r : ℕ) {θ : ℝ} {z : ℂ}
    (hz : z ∈ Il c (n l) (n (l + 1)) (K l) i r) (h : Ld (Rb c) θ z) (d : Bool) {a : ℤ}
    (e : 2 ^ (r * n l) * θ = (if d then e2 l n t t' i 1 else e1 l n t t' i 1) + a) :
    (∃ b : ℤ, θ = (if d then e2 l n t t' i (r + 1) else e1 l n t t' i (r + 1)) + b) ∨
      (∃ b : ℤ, θ + b ∈ Ioo (e1 l n t t' i (r + 1)) (e2 l n t t' i (r + 1))) ∧
        ∀ τ > 0, Rb c θ τ ∈ Gs c l n t t' x i (r + 1) :=
  by
  have H := cx_of S hl C
  have e0 : n l * (1 + 1) = 2 * n l := by ring
  refine
    H.ray_back (q := n (l + 1) / n l) (Nat.mul_div_cancel' (S.dvd l (by omega))).symm hi r
      hz h d (a :=
      a -
        if d then
          ⌊2 ^ i * hh (t' l) (2 * n l) (t (l + 1)) -
              2 ^ i * hh (t l) (2 * n l) (t' (l + 1))⌋
        else 0)
      ?_
  rw [e]
  cases d
  · simp only [Bool.false_eq_true, ite_false, e1, e0]; push_cast; ring
  · simp only [ite_true, e2, e0]; push_cast; ring
end

end MLC.Wv
