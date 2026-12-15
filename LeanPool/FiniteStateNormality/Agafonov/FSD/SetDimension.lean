/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.GaleCounting
public import LeanPool.FiniteStateNormality.Agafonov.FSD.AccountCapital

/-!
# Dimension of sets of binary streams

Dai, Lathrop, Lutz and Mayordomo (2004), Lemmas 3.8–3.10.
Success exponents are upward closed, and a finite sum combines
witnesses for a union at any common admissible exponent.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter
open scoped BigOperators

open Classical in
private theorem two_pos : (0 : ℝ) < 2 := by norm_num

open Classical in
/-- Every rational-account machine defines a nonnegative fair s-gale (DLLM 3.8). -/
theorem Gambler.isGale (G : Gambler) {s : ℝ} (hs : 0 ≤ s) : IsGale s (G.gale s) := by
  refine ⟨hs, fun w => mul_nonneg (Real.rpow_nonneg two_pos.le _) (by
    exact_mod_cast G.capital_nonneg w), fun w => ?_⟩
  have he (b : Bool) : (2 : ℝ) ^ ((s - 1) * (w ++ [b]).length) =
      (2 : ℝ) ^ ((s - 1) * w.length) * (2 : ℝ) ^ (s - 1) := by
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, Real.rpow_add two_pos]
  have hc : (G.capital (w ++ [false]) : ℝ) + (G.capital (w ++ [true]) : ℝ) =
      2 * (G.capital w : ℝ) := by exact_mod_cast G.capital_children w
  have hscale : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (s - 1) * 2 = 1 := by
    calc
      _ = (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        rw [show -s + (s - 1) + 1 = 0 by ring, Real.rpow_zero]
  simp only [Gambler.gale, he]
  calc
    _ = (2 : ℝ) ^ ((s - 1) * w.length) *
        ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ (s - 1) * 2) * (G.capital w : ℝ) := by
      rw [hscale, mul_one]
    _ = (2 : ℝ) ^ ((s - 1) * w.length) * ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ (s - 1)) *
        (2 * (G.capital w : ℝ)) := by ring
    _ = _ := by
      rw [← hc]
      ring

open Classical in
/-- Scaling the exponent changes only the length factor (DLLM 3.4 and 3.8). -/
theorem Gambler.gale_rescale (G : Gambler) (s t : ℝ) (w : Word) :
    G.gale t w = (2 : ℝ) ^ ((t - s) * w.length) * G.gale s w := by
  rw [Gambler.gale, Gambler.gale, ← mul_assoc, ← Real.rpow_add two_pos]
  congr 2
  ring

open Classical in
/-- The neutral unit-seed account succeeds on every sequence at exponent greater than one (DLLM
  3.8). -/
theorem neutral_succeeds {s : ℝ} (hs : 1 < s) (S : Sequence) :
    Succeeds ((Gambler.neutral 1 zero_le_one).gale s) S := by
  have hbase : 1 < (2 : ℝ) ^ (s - 1) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs)
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (s - 1)) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  intro M N
  obtain ⟨n, hn, hm⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop M))).exists
  refine ⟨n, hn, ?_⟩
  simp only [Gambler.gale, Gambler.neutral_capital, Rat.cast_one, mul_one, pref, List.length_ofFn]
  rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
  exact hm

open Classical in
/-- Every exponent larger than one is admissible (DLLM 3.8). -/
theorem mem_exponents_of_one_lt {s : ℝ} (hs : 1 < s) (X : Set Sequence) :
    s ∈ exponents X :=
  ⟨(zero_le_one.trans hs.le), Gambler.neutral 1 zero_le_one, fun S _ => neutral_succeeds hs S⟩

open Classical in
/-- Success exponents increase with the exponent (DLLM 3.8). -/
theorem exponents_upward {X : Set Sequence} {s t : ℝ} (hs : s ∈ exponents X) (hst : s ≤ t) :
    t ∈ exponents X := by
  obtain ⟨hs, G, hG⟩ := hs
  have ht := hs.trans hst
  refine ⟨ht, G, fun S hS => ?_⟩
  have h := (rescaleGale_holds s t (G.gale s) (G.isGale hs) ht).2 hst S (hG S hS)
  simpa only [← G.gale_rescale] using h

open Classical in
/-- Exponent zero cannot succeed on a stream (DLLM 3.8). -/
theorem not_succeeds_zero (G : Gambler) (S : Sequence) :
    ¬ Succeeds (G.gale 0) S := by
  intro h
  obtain ⟨n, _, hn⟩ := h (G.gale 0 []) 0
  have hb := extensionBound_holds 0 (G.gale 0) (G.isGale le_rfl) [] (pref S n)
  simp only [List.nil_append, zero_mul, Real.rpow_zero, one_mul] at hb
  exact hn.not_ge hb

open Classical in
/-- Basic order properties of the success exponent sets (DLLM 3.8). -/
theorem exponentOrder_holds : exponentOrderStatement := by
  intro X Y
  refine ⟨fun _ hs _ hst => exponents_upward hs hst, fun _ hs => mem_exponents_of_one_lt hs X,
    ?_, ?_, ?_⟩
  · rintro ⟨S, hS⟩ s ⟨hs, G, hG⟩
    exact lt_of_le_of_ne hs (fun he => not_succeeds_zero G S (he.symm ▸ hG S hS))
  · rintro s ⟨hs, G, hG⟩
    exact ⟨G.gale s, G.isGale hs, hG⟩
  · rintro hXY s ⟨hs, G, hG⟩
    exact ⟨hs, G, fun S hS => hG S (hXY hS)⟩

open Classical in
/-- The exponent set is nonempty (DLLM 3.8). -/
theorem exponents_nonempty (X : Set Sequence) : (exponents X).Nonempty :=
  ⟨2, mem_exponents_of_one_lt (by norm_num) X⟩

open Classical in
/-- The exponent set is bounded below (DLLM 3.8). -/
theorem exponents_bddBelow (X : Set Sequence) : BddBelow (exponents X) :=
  ⟨0, fun _ hs => hs.1⟩

open Classical in
/-- Every exponent strictly above the real infimum is admissible (DLLM 3.8–3.9). -/
theorem mem_exponents_of_dim_lt {X : Set Sequence} {s : ℝ} (hs : paperDim X < s) :
    s ∈ exponents X := by
  obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt (exponents_nonempty X) hs
  exact exponents_upward ht hts.le

open Classical in
/-- A successful exponent is an upper bound on dimension (DLLM 3.9). -/
theorem paperDim_le_of_mem {X : Set Sequence} {s : ℝ} (hs : s ∈ exponents X) :
    paperDim X ≤ s :=
  csInf_le (exponents_bddBelow X) hs

open Classical in
/-- Finite-state dimension lies in the unit interval (DLLM 3.9). -/
theorem paperDim_nonneg (X : Set Sequence) : 0 ≤ paperDim X :=
  Real.sInf_nonneg (fun _ hs => hs.1)

open Classical in
/-- Every set of binary sequences has dimension at most one (DLLM 3.9). -/
theorem paperDim_le_one (X : Set Sequence) : paperDim X ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact paperDim_le_of_mem (mem_exponents_of_one_lt (lt_add_of_pos_right _ hε) X)

open Classical in
/-- Dimension is monotone in the covered set (DLLM 3.9). -/
theorem paperDim_mono {X Y : Set Sequence} (hXY : X ⊆ Y) : paperDim X ≤ paperDim Y :=
  csInf_le_csInf (exponents_bddBelow X) (exponents_nonempty Y)
    ((exponentOrder_holds X Y).2.2.2.2 hXY)

open Classical in
/-- Finite-state dimension bounds the unrestricted gale dimension from above (DLLM 3.9). -/
theorem dimensionOrder_holds : dimensionOrderStatement := by
  intro X Y
  have hnon (s : ℝ) (hs : s ∈ galeExponents X) : 0 ≤ s := by
    obtain ⟨d, hd, _⟩ := hs
    exact hd.1
  refine ⟨Real.sInf_nonneg hnon, ?_, paperDim_le_one X, paperDim_mono⟩
  exact csInf_le_csInf ⟨0, hnon⟩ (exponents_nonempty X)
    (exponentOrder_holds X Y).2.2.2.1

open Classical in
/-- Empty classes admit exponent zero and have dimension zero (DLLM 3.9). -/
theorem paperDim_empty : paperDim ∅ = 0 := by
  apply le_antisymm _ (paperDim_nonneg _)
  refine paperDim_le_of_mem ⟨le_rfl, Gambler.neutral 1 zero_le_one, ?_⟩
  intro S hS
  exact hS.elim

open Classical in
private theorem succeeds_of_pointwise_ge {d e : Word → ℝ} {S : Sequence}
    (hle : ∀ w, d w ≤ e w) (h : Succeeds d S) : Succeeds e S := by
  intro M N
  obtain ⟨n, hn, hv⟩ := h M N
  exact ⟨n, hn, hv.trans_le (hle _)⟩

open Classical in
/-- The dimension of a union is the maximum of the two dimensions (DLLM 3.10). -/
theorem unionDimension_holds : unionDimensionStatement := by
  intro X Y
  apply le_antisymm ?_ (max_le (paperDim_mono Set.subset_union_left) (paperDim_mono
    Set.subset_union_right))
  apply le_of_forall_pos_le_add
  intro ε hε
  let s := max (paperDim X) (paperDim Y) + ε
  have hx : paperDim X < s := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ hε)
  have hy : paperDim Y < s := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨hs, G, hG⟩ := mem_exponents_of_dim_lt hx
  obtain ⟨_, H, hH⟩ := mem_exponents_of_dim_lt hy
  obtain ⟨K, _, _, hK⟩ := addAccounts_holds G H
  have he (w : Word) : K.gale s w = G.gale s w + H.gale s w := by
    simp only [Gambler.gale, hK, Rat.cast_add, mul_add]
  refine paperDim_le_of_mem ⟨hs, K, fun S hS => ?_⟩
  rcases hS with hSX | hSY
  · apply succeeds_of_pointwise_ge (fun w => ?_) (hG S hSX)
    rw [he]
    exact le_add_of_nonneg_right ((H.isGale hs).2.1 w)
  · apply succeeds_of_pointwise_ge (fun w => ?_) (hH S hSY)
    rw [he]
    exact le_add_of_nonneg_left ((G.isGale hs).2.1 w)


end Agafonov.FSD
