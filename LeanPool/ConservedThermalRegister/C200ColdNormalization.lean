/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdPartitionTape

/-! # Normalize cached Gaussian cell words using real gate-charged Euclidean rounding,
including digit summation and gap placement at the actual zero lattice coordinate. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource Finset
/-- Multiply a bounded numerator by the dyadic denominator 2^b using only b low zeroes. -/
def gridShift (b : ℕ) (a : List Bool) : List Bool :=
  List.replicate b false ++ a
private theorem gridShift_value (b : ℕ) (a : List Bool) :
    value (gridShift b a) = 2 ^ b * value a := by
  induction b with
  | zero => simp [gridShift]
  | succ k ih => change value (false :: gridShift k a) = _; simp [value, ih, pow_succ]; ring
/-- One real bit quotient for the indicated physical site, using the shared partition word. -/
def preCell {b : ℕ} (c : Cells b) (U : List Bool) (i : Sites b) : QR :=
  qr U (gridShift b (c.get i).1.bits)
/-- Sufficient bit-cost bound for one positive-denominator raw rounding. -/
def divFee (w : ℕ) : ℕ :=
  w + w * (16 * (w + 2))
theorem preCell_ok {b : ℕ} {v : Sites b → ℕ × ℕ} {c : Cells b} (cv : c.Valid v)
    {U : List Bool} (hu : value U = denTicks v) (uw : U.length ≤ cacheWidth b) (i : Sites b) :
    let q := preCell c U i
    value q.q = remTicks (2 ^ b) (denTicks v) v i ∧
      q.q.length ≤ cacheWidth b ∧ q.pay ≤ divFee (cacheWidth b) :=
  by
  let t := gridShift b (c.get i).1.bits
  have up : 0 < value U := hu ▸ (cacheDenSize (fun k => (cv.size k).2)).1
  have tw : t.length ≤ cacheWidth b :=
    by
    change (List.replicate b false ++ (c.get i).1.bits).length ≤ _
    rw [List.length_append, List.length_replicate]; have z := cv.lwidth i; unfold cacheWidth;
    omega
  have tv : value t = 2 ^ b * (v i).1 :=
    (gridShift_value ..).trans (congrArg (2 ^ b * ·) (cv.left i))
  obtain ⟨q, _, qg⟩ := qr_div_mod U t up
  have ql := (qr_ok U t up).qwidth
  exact
    ⟨by change value (qr U t).q = _; rw [q, tv, hu]; rfl, ql.le.trans tw,
      qg.trans (Nat.add_le_add uw (Nat.mul_le_mul tw (Nat.mul_le_mul_left _ (by omega))))⟩
/--
A truly independent bound on the pre-fill total. It needs no probability-normalization premise
or bit attribute for the completed code. -/
theorem rawTotal_bound {b : ℕ} {v : Sites b → ℕ × ℕ} (hi : ∀ i, (v i).1 ≤ gridSize b) :
    (∑ i, remTicks (2 ^ b) (denTicks v) v i) < 2 ^ (cacheWidth b) :=
  by
  have card : Fintype.card (Sites b) = 2 * b + 1 := by simp [Sites, Nat.mul_comm]
  have one (i : Sites b) : remTicks (2 ^ b) (denTicks v) v i ≤ 2 ^ b * gridSize b :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (hi i))
  have sm := sum_le_sum (s := univ) (fun i _ => one i)
  simp only [sum_const, card_univ, card, nsmul_eq_mul, Nat.cast_id] at sm
  apply sm.trans_lt
  calc
    _ < 2 ^ (2 * b + 1) * (2 ^ b * gridSize b) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by dsimp [gridSize]; positivity)
    _ ≤ _ := by
      unfold gridSize; rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold cacheWidth; omega)
/-- Cached pre-fill digit words plus the once-computed total of their integer numerators. -/
def numeralSum {b : ℕ} (qs : SiteArray QR b) : EndpointWord :=
  sumWords (cacheWidth b) ((signedSites b).map (fun i => (qs.get i).q))
theorem numeralSum_ok {b : ℕ} {v : Sites b → ℕ × ℕ} {c : Cells b} (cv : c.Valid v)
    {U : List Bool} (hu : value U = denTicks v) (uw : U.length ≤ cacheWidth b) :
    let z := numeralSum (SiteArray.build (preCell c U));
    let w := cacheWidth b
    value z.bits = (∑ i, remTicks (2 ^ b) (denTicks v) v i) ∧
      z.bits.length ≤ w ∧ z.pay ≤ (2 * b + 1) * (8 * (w + 1)) :=
  by
  let qs := SiteArray.build (preCell c U)
  let a := (signedSites b).map (fun i => (qs.get i).q)
  have exact' (i : Sites b) : value (qs.get i).q = remTicks (2 ^ b) (denTicks v) v i := by
    rw [show qs = _ from rfl, SiteArray.get_build]; exact (preCell_ok cv hu uw i).1
  have va : (List.map value a).sum = ∑ i, remTicks (2 ^ b) (denTicks v) v i := by
    unfold a
    rw [List.map_map]; simp only [Function.comp_def, exact', signedSites_sum]
  have aw : ∀ s ∈ a, s.length ≤ cacheWidth b :=
    by
    intro s h; obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    rw [show qs = _ from rfl, SiteArray.get_build]; exact (preCell_ok cv hu uw i).2.1
  obtain ⟨a1, a2, a3⟩ := sumWords_ok a aw (va.symm ▸ rawTotal_bound (fun i => (cv.size i).1))
  have len : a.length = 2 * b + 1 := by simp [a]
  exact ⟨a1.trans va, a2, len ▸ a3⟩
end C200.Coding.InnerBits
