/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.NormalizedInputs

/-! The admissible exponents and the complexity are independent of the
enumeration of the extra slopes. -/

@[expose] public section

noncomputable section
open Finset

namespace Slopes.Projections
open Information Total Interpolation

variable {R T : List ℚ} {r s x : ℚ} {d h k : ℕ}

open Classical in
private lemma swap_eval (he : Eval (r :: s :: R) d h x) : Eval (s :: r :: R) d h x := by
  obtain ⟨a, ha, he⟩ := expand_eval he (Nat.lt_succ_self d)
  have hb (i : ℕ) : ∃ b : ℕ → ℚ, (∀ j < d - i + 1, Eval R (d - i - j) h (b j)) ∧
      (i < d + 1 → Strips.poly s (d - i + 1) b = a i) := by
    by_cases hi : i < d + 1
    · obtain ⟨b, hb, hc⟩ := expand_eval (ha i hi) (Nat.lt_succ_self _)
      exact ⟨b, hb, fun _ ↦ hc⟩
    · exact ⟨fun _ ↦ 0, fun _ _ ↦ zero_eval .., fun h' ↦ False.elim (hi h')⟩
  choose b hb hc using hb
  rw [Eval]
  refine ⟨d + 1, fun j ↦ ∑ i ∈ range (d - j + 1), r ^ i * b i j, le_rfl, ?_, ?_⟩
  · intro j hj
    rw [Eval]
    refine ⟨d - j + 1, fun i ↦ b i j, le_rfl, ?_, rfl⟩
    intro i hi
    rw [show d - j - i = d - i - j by omega]
    exact hb i j (by omega)
  · rw [← he]
    change _ = ∑ i ∈ range (d + 1), r ^ i * a i
    have hy : (∑ i ∈ range (d + 1), r ^ i * a i) =
        ∑ i ∈ range (d + 1), ∑ j ∈ range (d - i + 1), r ^ i * (s ^ j * b i j) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← hc i (mem_range.mp hi), ← mul_sum]
      rfl
    rw [hy]
    simp only [mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun a _ ↦ ⟨a.2, a.1⟩) (fun a _ ↦ ⟨a.2, a.1⟩)
      ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    · rintro ⟨i, j⟩ hij
      simp only [mem_sigma, mem_range] at hij ⊢
      omega
    · rintro ⟨i, j⟩ hij
      simp only [mem_sigma, mem_range] at hij ⊢
      omega
    · rintro ⟨i, j⟩ _
      exact mul_left_comm ..

open Classical in
private lemma perm_eval (hp : R.Perm T) (he : Eval R d h x) : Eval T d h x := by
  induction hp generalizing d x with
  | nil => exact he
  | cons t _ ih =>
    rw [Eval] at he ⊢
    obtain ⟨n, a, hn, ha, he⟩ := he
    exact ⟨n, a, hn, fun i hi ↦ ih (ha i hi), he⟩
  | swap => exact swap_eval he
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ he)

open Classical in
theorem perm_represents (hp : R.Perm T) :
    Represents R d h x ↔ Represents T d h x := by
  rw [← eval_iff, ← eval_iff]
  exact ⟨perm_eval hp, perm_eval hp.symm⟩

open Classical in
theorem perm_complexity (hp : R.Perm T) :
    LeastComplexity R s d ↔ LeastComplexity T s d := by
  have eq : QuotientAt R s = QuotientAt T s := by
    funext D
    apply propext
    simp only [QuotientAt, perm_represents hp]
  rw [LeastComplexity, LeastComplexity, eq]

open Classical in
theorem perm_exponent (hp : R.Perm T) : SD R s = SD T s := by
  have eq : dirs R = dirs T := by
    have hd : R.toFinset = T.toFinset := by
      ext x
      simp only [List.mem_toFinset, hp.mem_iff]
    rw [dirs, dirs, hd]
  have ee : Cardinality R s = Cardinality T s := by
    funext a
    rw [propext (set_cardinality _ _ _).symm, eq, propext (set_cardinality _ _ _)]
  have hh := (least_exponents R s).1
  rw [ee] at hh
  exact hh.unique (least_exponents T s).1

open Classical in
theorem independent_enumeration {S : Finset Dir}
    (hinf : none ∈ S) (h₀ : some 0 ∈ S) (h₁ : some 1 ∈ S) (hc : S.card = k + 3)
    (hR : R.Nodup) (he : ∀ r, r ∈ R ↔ some r ∈ S ∧ r ≠ 0 ∧ r ≠ 1) :
    (LeastComplexity R s d ↔ LeastComplexity (extra S) s d) ∧ SD R s = SD (extra S) s := by
  obtain ⟨hn, _, hm, _⟩ := directions hinf h₀ h₁ hc
  have hp := (List.perm_ext_iff_of_nodup hR hn).mpr fun r ↦ (he r).trans (hm r).symm
  exact ⟨perm_complexity hp, perm_exponent hp⟩

end Slopes.Projections
