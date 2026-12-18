/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Bucket
public import LeanPool.OrdinaryChowla.Horizontal.Approx

/-! # Retaining one subinterval and one residue of a significant test -/

@[expose] public noncomputable section

open Finset Real
open scoped TensorProduct
namespace Chowla.Horizontal

open Terminal MarkedGraph Levels Direct
open Levels.Band (F mark)

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {P U : Finset ℕ} {j h u : ℕ} {β V W : ℝ} {f : Word}

theorem score_diff {ι : Type*} (A : Finset ι) (g : ι → Word)
    (he : ∀ n ∈ Ico u (u + h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β) :
    ‖score P U j h u f‖ ≤ β * blockMass P U j h u +
      ∑ i ∈ A, ‖score P U j h u (g i)‖ := by
  have heq : score P U j h u f - ∑ i ∈ A, score P U j h u (g i) =
      ∑ n ∈ Ico u (u + h), (F P (mark U) j n : ℂ) * (f n - ∑ i ∈ A, g i n) := by
    simp only [score, mul_sub, mul_sum, sum_sub_distrib]
    rw [sum_comm (s := A)]
  apply (norm_le_norm_sub_add _ (∑ i ∈ A, score P U j h u (g i))).trans
  apply add_le_add _ (norm_sum_le _ _)
  rw [heq, blockMass, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, F, mul_assoc, mul_comm (mark U n),
    abs_mul, ← weight, abs_of_nonneg (weight_nonneg P U j n), mul_comm β]
  exact mul_le_mul (mul_le_of_le_one_left (weight_nonneg P U j n) (Law.abs_L n))
    (he n hn) (norm_nonneg _) (weight_nonneg _ _ _ _)

theorem retain {D : Scene} {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (g : ι → Word) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4 * V * β ≤ 1)
    (he : ∀ n ∈ Ico u (u + D.h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β)
    (hsize : 2 * V * A.card ≤ W)
    (hbounded : ∀ i ∈ A, UnitTest (g i))
    (hsupp : ∀ i ∈ A, Supported u D.h (g i)) :
    ∃ i ∈ A, D.Large W u (g i) := by
  obtain ⟨i, hi, hm⟩ := exists_max_image A (fun i => D.sizeAt u (g i)) hA
  refine ⟨i, hi, hsupp i hi, hbounded i hi, hl.mass, ?_⟩
  have hbound : D.sizeAt u f ≤ β * (2 * D.h) + (A.card : ℝ) * D.sizeAt u (g i) := by
    apply (score_diff (P := D.S) (U := D.U) (j := D.j) A g he).trans
    refine add_le_add (mul_le_mul_of_nonneg_left hl.mass hb) ?_
    exact (sum_le_sum hm).trans_eq (by rw [sum_const, nsmul_eq_mul])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsize (D.size_nonneg u (g i)))
  have hcorr := hl.corr.trans (mul_le_mul_of_nonneg_left hbound hV)
  linarith only [hcorr, mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg D.h)]

variable {s d t e J M l r : ℕ} {G : Geometry s d} {E : Geometry t e}
    {p q : ℝ} {ψ : Word}

/-- Weighted nilsequence restricted to one bucket and residue class. -/
def piece (u h l r J M : ℕ) (ψ : Word) (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) : Word :=
  fun n => if n ∈ Ico l r ∧ (bucket u h J n, n%M) = i then
    ψ n * (S i).eval (fun _ => n) else 0

theorem piece_native {m : ℕ} (hL : u ≤ l) (hR : l ≤ r) (hT : r ≤ u + h)
    (hM : 0 < M) (hm : 0 < m) (hc : (M : ℝ) * m ≤ exp q)
    (hψ : Function.Periodic ψ m) (hψ' : UnitTest ψ)
    (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) (hs : (S i).ComplexityLE q)
    (hu : (S i).normBound ≤ 1) :
    Native E h q u (piece u h l r J M ψ S i) (S i) := by
  obtain ⟨a, b, ha, hab, hb, he⟩ := bucket_interval hL hR hT J i.1
  let ψ' : Word := fun n => if n%M = i.2 then ψ n else 0
  refine ⟨hs, hu, a, b, M * m, ha, hab, hb, Nat.mul_pos hM hm, by exact_mod_cast hc,
    ψ', ?_, ?_, ?_⟩
  · intro n
    have he' : ψ (n + M * m) = ψ n := by simpa using hψ.nat_mul M n
    simp only [ψ', Nat.add_mul_mod_self_left, he']
  · intro n
    dsimp only [ψ']
    split
    · exact hψ' n
    · simp
  · intro n
    simp only [he]
    by_cases hn : n ∈ Ico l r <;> by_cases h₁ : bucket u h J n = i.1 <;>
      by_cases h₂ : n%M = i.2 <;> simp [piece, ψ', Prod.ext_iff, hn, h₁, h₂]

theorem native_bounds {T : Nil G} (hf : Native G h p u f T) :
    UnitTest f ∧ Supported u h f := by
  obtain ⟨a, b, m, ha, _, hb, _, _, w, _, hw, he⟩ := hf.data
  constructor
  · intro n
    rw [he]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans
        ((T.norm_eval_le _).trans (by exact_mod_cast hf.norm))
    · simp
  · intro n hn
    rw [he] at hn
    split at hn
    · next h' => exact ⟨ha.trans (mem_Ico.mp h').1, (mem_Ico.mp h').2.trans_le hb⟩
    · contradiction

theorem piece_sum {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hψ : UnitTest ψ)
    (hf : ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0)
    (S : ℕ × ℕ → Nil E)
    (hb : 0 ≤ β)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u + h), bucket u h J n = i.1 → n%M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β)
    (n : ℕ) (hn : n ∈ Ico u (u + h)) :
    ‖f n - ∑ i ∈ range J ×ˢ range M, piece u h l r J M ψ S i n‖ ≤ β := by
  let i := (bucket u h J n, n%M)
  have hi : i ∈ range J ×ˢ range M :=
    mem_product.mpr ⟨mem_range.mpr (bucket_lt hJ hn), mem_range.mpr (Nat.mod_lt _ hM)⟩
  rw [sum_eq_single_of_mem i hi, hf]
  · by_cases h' : n ∈ Ico l r
    · rw [ite_eq_left h', piece, ite_eq_left (show n ∈ Ico l r ∧ (bucket u h J n, n%M) = i
        from ⟨h', rfl⟩), ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ n)).trans (he i n hn rfl rfl)
    · simpa [piece, h'] using hb
  · intro k _ hk
    rw [piece, ite_eq_right (fun h' => hk h'.2.symm)]

theorem piece_select {D : Scene} {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hf : Native G D.h p u f T) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4 * V * β ≤ 1)
    (hperiod : (M : ℝ) * exp p ≤ exp q)
    (hsize : 2 * V * (J * M : ℕ) ≤ W)
    (S : ℕ × ℕ → Nil E)
    (hs : ∀ i, (S i).ComplexityLE q) (hu : ∀ i, (S i).normBound ≤ 1)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u + D.h), bucket u D.h J n = i.1 → n%M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β) :
    ∃ g, NativeTest E D.h q u g ∧ D.Large W u g := by
  obtain ⟨l, r, m, hL, hR, hT, hm, hc, w, hw, hw', heq⟩ := hf.data
  have hc' := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)).trans hperiod
  let g := piece u D.h l r J M w S
  have hn (i : ℕ × ℕ) : Native E D.h q u (g i) (S i) :=
    piece_native hL hR hT hM hm hc' hw hw' S i (hs i) (hu i)
  have ha : (range J ×ˢ range M).Nonempty :=
    ⟨(0, 0), mem_product.mpr ⟨mem_range.mpr hJ, mem_range.mpr hM⟩⟩
  obtain ⟨i, _, hi⟩ := retain ha g hl hV hb hβ (piece_sum hJ hM hw' heq S hb he)
    (by simpa only [card_product, card_range] using hsize)
    (fun i _ => (native_bounds (hn i)).1) (fun i _ => (native_bounds (hn i)).2)
  exact ⟨g i, ⟨S i, hn i⟩, hi⟩

end Chowla.Horizontal
