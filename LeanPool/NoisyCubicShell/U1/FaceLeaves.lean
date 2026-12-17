/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceLiveTree

/-! # Face Leaves -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {K : Type*} [Field K] [χ : CharP K 2]

omit χ in
theorem live_monomial_of_sum_power (ev : K →+ ZMod 2) (a b m : K) (N : ℕ)
    (h : ev (m * (a + b) ^ N) ≠ 0) : ∃ i j : ℕ, i + j = N ∧ ev (m * a ^ i * b ^ j) ≠ 0 := by
  induction N generalizing m with
  | zero => exact ⟨0, 0, rfl, by simpa using h⟩
  | succ N
    ih =>
    have hh : ev ((m * a) * (a + b) ^ N) + ev ((m * b) * (a + b) ^ N) ≠ 0 := by
      rwa [← map_add,
        show m * a * (a + b) ^ N + m * b * (a + b) ^ N = m * (a + b) ^ (N + 1) by
          rw [pow_succ]; ring]
    by_cases ha : ev ((m * a) * (a + b) ^ N) = 0
    · obtain ⟨i, j, hij, hl⟩ := ih (m := m * b) (by simpa [ha] using hh)
      refine ⟨i, j + 1, by omega, ?_⟩
      convert hl using 2
      rw [pow_succ]; ring
    · obtain ⟨i, j, hij, hl⟩ := ih (m := m * a) ha
      refine ⟨i + 1, j, by omega, ?_⟩
      convert hl using 2
      rw [pow_succ]; ring

include χ in
/-- A final live node can be discharged into an actual open-face column no more than
⌈N/2⌉ unscaled steps in either direction, without choosing a dense word. -/
theorem leaf_open_monomial (x : K) (ev : K →+ ZMod 2) (n N : ℕ) (m : K)
    (h : ev (m * (yVar x) ^ ((2 : ℕ) ^ n * N)) ≠ 0) :
    ∃ i j : ℕ,
      i ≤ (N + 1) / 2 ∧
        j ≤ (N + 1) / 2 ∧ ev (m * x ^ ((2 : ℕ) ^ n * i) * (zVar x) ^ ((2 : ℕ) ^ n * j)) ≠ 0 :=
  by
  let s : ℕ := 2 ^ n
  let a := x ^ s
  let b := (zVar x) ^ s
  let y := yVar x
  have hy : y ^ s = a + 1 :=
    by
    change (x + 1) ^ (2 ^ n : ℕ) = x ^ (2 ^ n : ℕ) + 1
    rw [add_pow_char_pow, one_pow]
  have hq : y ^ 2 = x + zVar x := by
    unfold y yVar zVar
    ring_nf
  have hsq : (y ^ s) ^ 2 = a + b :=
    by
    rw [← pow_mul, mul_comm s, pow_mul, hq]
    exact add_pow_char_pow x (zVar x) 2 n
  have hrs : N = 2 * (N / 2) + N % 2 := by omega
  have hf : y ^ (s * N) = (a + b) ^ (N / 2) * (a + 1) ^ (N % 2) := by
    calc
      _ = (y ^ s) ^ N := by rw [pow_mul]
      _ = ((y ^ s) ^ 2) ^ (N / 2) * (y ^ s) ^ (N % 2) :=
        by
        symm
        rw [← pow_mul (y ^ s) 2 (N / 2), ← pow_add, ← hrs]
      _ = _ := by rw [hsq, hy]
  change ev (m * y ^ (s * N)) ≠ 0 at h
  rw [hf] at h
  rcases (show N % 2 = 0 ∨ N % 2 = 1 by omega) with he | he
  · simp only [he, pow_zero, mul_one] at h
    obtain ⟨i, j, hij, hl⟩ := live_monomial_of_sum_power ev a b m (N / 2) h
    refine ⟨i, j, by omega, by omega, ?_⟩
    simpa only [a, b, pow_mul] using hl
  · simp only [he, pow_one, mul_add, mul_one, map_add] at h
    by_cases hn : ev (m * (a + b) ^ (N / 2)) = 0
    · have h' : ev ((m * a) * (a + b) ^ (N / 2)) ≠ 0 :=
        by
        have eq : m * a * (a + b) ^ (N / 2) = m * (a + b) ^ (N / 2) * a := by ring
        rw [eq]
        simpa [hn, mul_assoc] using h
      obtain ⟨i, j, hij, hl⟩ := live_monomial_of_sum_power ev a b (m * a) (N / 2) h'
      refine ⟨i + 1, j, by omega, by omega, ?_⟩
      have hq' : m * a * a ^ i * b ^ j = m * a ^ (i + 1) * b ^ j := by rw [pow_succ]; ring
      rw [hq'] at hl
      simpa only [a, b, pow_mul] using hl
    · obtain ⟨i, j, hij, hl⟩ := live_monomial_of_sum_power ev a b m (N / 2) hn
      exact ⟨i, j, by omega, by omega, by simpa only [a, b, pow_mul] using hl⟩

/-- Add the final nonnegative coarse offsets to both integer lattice coordinates. -/
def leafOffset (s : ℕ) (p : ℤ × ℤ) (i j : ℕ) : ℤ × ℤ :=
  (p.1 + s * i, p.2 + s * j)

theorem leafOffset_modEq (s : ℕ) (p : ℤ × ℤ) (i j : ℕ) :
    OffsetModEq s (leafOffset s p i j) p := by
  exact
    ⟨Int.add_modEq_left_iff.mpr (dvd_mul_right _ _),
      Int.add_modEq_left_iff.mpr (dvd_mul_right _ _)⟩

theorem leafBox (s N : ℕ) (p : ℤ × ℤ) (i j : ℕ) (hp : BoxBound (5 * ((s : ℤ) - 1)) p)
    (hi : i ≤ (N + 1) / 2) (hj : j ≤ (N + 1) / 2) :
    BoxBound (5 * ((s : ℤ) - 1) + (s : ℤ) * (((N + 1) / 2 : ℕ) : ℤ)) (leafOffset s p i j) :=
  by
  have hs' : 0 ≤ (s : ℤ) := Int.natCast_nonneg _
  have hi' : (i : ℤ) ≤ (((N + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hi
  have hj' : (j : ℤ) ≤ (((N + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hj
  have h₁ := mul_le_mul_of_nonneg_left hi' hs'
  have h₂ := mul_le_mul_of_nonneg_left hj' hs'
  have hi₀ : 0 ≤ (s : ℤ) * (i : ℤ) := by positivity
  have hj₀ : 0 ≤ (s : ℤ) * (j : ℤ) := by positivity
  have hb₀ : 0 ≤ (s : ℤ) * (((N + 1) / 2 : ℕ) : ℤ) := by positivity
  obtain ⟨a₁, a₂, a₃, a₄⟩ := hp
  unfold BoxBound leafOffset
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

include χ in
/-- Terminal monomials of the live tree retain all its distinct physical columns, and their
only additional displacements are the final coarse expansion shifts. -/
theorem live_leaf_set (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (ev : K →+ ZMod 2) (n N : ℕ)
    (L : LiveLevel x ev n N) :
    ∃ S : Finset (ℤ × ℤ),
      3 ^ n ≤ S.card ∧
        (∀ p ∈ S,
          BoxBound
              (5 * ((((2 : ℕ) ^ n : ℕ) : ℤ) - 1) +
                (((2 : ℕ) ^ n : ℕ) : ℤ) * (((N + 1) / 2 : ℕ) : ℤ))
              p ∧
            ev (faceLabel x p) ≠ 0) :=
  by
  classical
  let s : ℕ := 2 ^ n
  have hw (p : ↥L.reps) :
    ∃ ij : ℕ × ℕ,
      ij.1 ≤ (N + 1) / 2 ∧
        ij.2 ≤ (N + 1) / 2 ∧ ev (faceLabel x (leafOffset s p.val ij.1 ij.2)) ≠ 0 :=
    by
    obtain ⟨i, j, hi, hj, hh⟩ :=
      leaf_open_monomial x ev n N (faceLabel x p.val) (L.live p.val p.property)
    refine ⟨(i, j), hi, hj, ?_⟩
    convert hh using 2
    rw [leafOffset, faceLabel_add x hx hz p.val ((↑s) * (↑i), (↑s) * (↑j))]
    simp only [faceLabel, ← Nat.cast_mul, zpow_natCast]
    unfold s
    ring
  choose ij hij using hw
  let f (p : ↥L.reps) := leafOffset s p.val (ij p).1 (ij p).2
  have hfm (p : ↥L.reps) : OffsetModEq s (f p) p.val := leafOffset_modEq s _ _ _
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    have hp := hfm p
    have hq := hfm q
    rw [hpq] at hp
    exact
      L.separate p.val p.property q.val q.property
        ⟨hp.1.symm.trans hq.1, hp.2.symm.trans hq.2⟩
  refine ⟨L.reps.attach.map ⟨f, hinj⟩, ?_, ?_⟩
  · simpa only [card_map, card_attach] using L.many
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact
      ⟨leafBox s N q.val (ij q).1 (ij q).2 (L.boxed q.val q.property) (hij q).1 (hij q).2.1,
        (hij q).2.2⟩

end
end U1.OpenFace
