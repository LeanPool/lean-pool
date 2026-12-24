/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordTwin

/-!
# The first zero score along a vertex copy

For a fixed partition, both side excesses and the score are affine between
the original graph and a copy. The side excesses change by at most one.
Consequently any partition positive somewhere on the segment is positive at
the copied endpoint. Compare the crossing times by integer cross products.
-/

@[expose] public section

open Finset Fdf
noncomputable section

namespace FonDerFlaassV2

variable {ι V : Type}

open scoped Classical in
/-- The base vertex of a fibre point after copying `x` in place of the first `k` copies of `y`.
-/
def movingLabel (x y : V) (k : ℕ) (z : V × ℕ) : V :=
  if z.2 < k then coordCopy x y z.1 else z.1

open scoped Classical in
/-- The pullback orientation on fibres during the transfer of copies from `y` to `x`. -/
def movingGraph (G : V → V → Prop) (x y : V) (k : ℕ) (u v : V × ℕ) : Prop :=
  G (movingLabel x y k u) (movingLabel x y k v)

open scoped Classical in
theorem movingGraph_oriented {G : V → V → Prop} (ho : oriented G)
    (x y : V) (k : ℕ) : oriented (movingGraph G x y k) :=
  ⟨fun u => ho.1 (movingLabel x y k u), fun u v => ho.2 (movingLabel x y k u) (movingLabel x y k v)⟩

open scoped Classical in
private theorem minRatio (Q : Finset ι) (f g : ι → ℤ)
    (hQ : Q.Nonempty) (hg : ∀ i ∈ Q, 0 < g i) :
    ∃ i ∈ Q, ∀ j ∈ Q, f i * g j ≤ f j * g i := by
  induction Q using Finset.induction_on with
  | empty => simp at hQ
  | @insert x S _ ih =>
    by_cases hs : S.Nonempty
    · have hS (i : ι) (hi : i ∈ S) : 0 < g i := hg _ (mem_insert_of_mem hi)
      obtain ⟨i, hi, hmin⟩ := ih hs hS
      by_cases hx : f x * g i ≤ f i * g x
      · refine ⟨x, mem_insert_self _ _, ?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact le_rfl
        apply le_of_mul_le_mul_right _ (hS i hi)
        have h1 := mul_le_mul_of_nonneg_right hx (hS j hj).le
        have h2 := mul_le_mul_of_nonneg_right (hmin j hj) (hg x (mem_insert_self _ _)).le
        linarith only [h1, h2]
      · refine ⟨i, mem_insert_of_mem hi, ?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact le_of_not_ge hx
        · exact hmin j hj
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, by simp, by simp⟩

open scoped Classical in
/-- Endpoint values of an integer affine function, evaluated with the
common denominator left in place. -/
def segment (k d : ℕ) (u v : ℤ) : ℤ := ((d : ℤ) - k) * u + k * v

open scoped Classical in
private theorem segment_start {u v : ℤ} {k d : ℕ} (hk : k < d)
    (hstep : v ≤ u + 1) (h : 0 < segment k d u v) : 0 ≤ u := by
  by_contra! hu
  have h1 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (d : ℤ) - k by omega) hu.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (show v ≤ 0 by omega)
  unfold segment at h
  omega

open scoped Classical in
private theorem segment_end {u v : ℤ} {k d : ℕ} (hk : k < d)
    (hstep : u ≤ v + 1) (h : 0 < segment k d u v) : 0 ≤ v := by
  by_contra! hv
  have h1 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (d : ℤ) - k by omega) (show u ≤ 0 by omega)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hv.le
  unfold segment at h
  omega

open scoped Classical in
/-- The first boundary has a maximizing partition of score zero, and
no partition whose two excesses and score are all strictly positive. -/
theorem first_boundary (Q : Finset ι) (a b p a' b' p' : ι → ℤ)
    (hstep : ∀ i ∈ Q, a' i ≤ a i + 1 ∧ a i ≤ a' i + 1 ∧
      b' i ≤ b i + 1 ∧ b i ≤ b' i + 1)
    (hcap : ∀ i ∈ Q, p' i ≤ a' i * b' i)
    (hstart : ∀ i ∈ Q, 0 ≤ a i → 0 ≤ b i → p i ≤ 0)
    (hend : ∃ i ∈ Q, 0 < a' i ∧ 0 < b' i ∧ 0 < p' i) :
    ∃ i ∈ Q, ∃ k d : ℕ, (k : ℤ) = -p i ∧ (d : ℤ) = p' i - p i ∧ k < d ∧
      0 ≤ a i ∧ 0 ≤ b i ∧ 0 < a' i ∧ 0 < b' i ∧ 0 < p' i ∧
      segment k d (p i) (p' i) = 0 ∧
      ∀ j ∈ Q, 0 < segment k d (a j) (a' j) → 0 < segment k d (b j) (b' j) →
        segment k d (p j) (p' j) ≤ 0 := by
  let T := Q.filter fun i => 0 < a' i ∧ 0 < b' i ∧ 0 < p' i
  have hT : T.Nonempty := by
    obtain ⟨i, hi, h⟩ := hend
    exact ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
  have hinit (i : ι) (hi : i ∈ T) : 0 ≤ a i ∧ 0 ≤ b i ∧ p i ≤ 0 := by
    obtain ⟨hq, ha, hb, _⟩ := mem_filter.mp hi
    obtain ⟨h1, _, h2, _⟩ := hstep i hq
    exact ⟨by omega, by omega, hstart i hq (by omega) (by omega)⟩
  obtain ⟨i, hi, hm⟩ := minRatio T (fun i => -p i) (fun i => p' i - p i) hT
    (fun i hi => sub_pos.mpr (lt_of_le_of_lt (hinit i hi).2.2 (mem_filter.mp hi).2.2.2))
  obtain ⟨ha, hb, hp⟩ := hinit i hi
  obtain ⟨hq, ha', hb', hp'⟩ := mem_filter.mp hi
  let k := (-p i).toNat
  let d := (p' i - p i).toNat
  have hk : (k : ℤ) = -p i := by dsimp [k]; omega
  have hd : (d : ℤ) = p' i - p i := by dsimp [d]; omega
  have hkd : k < d := by omega
  refine ⟨i, hq, k, d, hk, hd, hkd, ha, hb, ha', hb', hp', ?_, ?_⟩
  · rw [segment, hk, hd]
    ring
  intro j hj hja hjb
  obtain ⟨sa, ta, sb, tb⟩ := hstep j hj
  have h0 := hstart j hj (segment_start hkd sa hja) (segment_start hkd sb hjb)
  by_cases hpos : 0 < p' j
  · have h1 := segment_end hkd ta hja
    have h2 := segment_end hkd tb hjb
    have hx := hpos.trans_le (hcap j hj)
    have h3 : 0 < a' j := by
      by_contra! h
      rw [show a' j = 0 by omega, zero_mul] at hx
      omega
    have h4 : 0 < b' j := by
      by_contra! h
      rw [show b' j = 0 by omega, mul_zero] at hx
      omega
    have hmj := hm j (mem_filter.mpr ⟨hj, h3, h4, hpos⟩)
    rw [segment, hk, hd]
    linarith only [hmj]
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) h0)
      (mul_nonpos_of_nonneg_of_nonpos (by omega) (le_of_not_gt hpos))

end FonDerFlaassV2
