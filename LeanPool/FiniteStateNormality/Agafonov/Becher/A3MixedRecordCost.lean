/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3PreviewLaw
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3RecordsBound

/-!
# Conditional record costs on different alphabets

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Theorem 1. For a fixed oracle preview a finite record
stores the unread suffix of the primary preview. Its length
determines the consumed oracle prefix, which need not be stored.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open scoped BigOperators ENNReal

noncomputable section

private theorem oracle_conditioned_record_cost {a b d q : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    (C : SerialTransducer a b d (Fin q)) (hC : C.SliceCompressor)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hacc : C.Accepts x y)
    (K : Set (Fin q)) (hK : C.driver.completeTable.ClosedClass K)
    (hentry : ∃ T, ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K)
    (henabled : ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c →
      codingEnabled C.driver p c)
    (n : ℕ) (p : Fin q) (hp : p ∈ K) (V : Fin n → Fin b) :
    previewAverage (fun U : Fin n → Fin a => previewScore C.driver.completeTable
      codingPrimaryScore n p (List.ofFn U) (List.ofFn V)) ≤
      codingUnits a d * previewAverage (fun U : Fin n → Fin a =>
        previewScore C.driver.completeTable (codingOutputScore C) n p (List.ofFn U) (List.ofFn V))
        + recordHeader q n (recordBudget C) / Real.log (a : ℝ) := by
  classical
  have hex (U : Fin n → Fin a) : ∃ r w u v o U' V',
      r ∈ K ∧ RecordPath C r p w u v o ∧ w.length = n ∧
      List.ofFn U = u ++ U' ∧ List.ofFn V = v ++ V' ∧
      previewScore C.driver.completeTable codingPrimaryScore n p (List.ofFn U) (List.ofFn V)
        = (u.length : ℝ) ∧
      previewScore C.driver.completeTable (codingOutputScore C) n p (List.ofFn U) (List.ofFn V)
        = (o.length : ℝ) :=
    record_class_preview C K hK henabled n p hp (List.ofFn U) (List.ofFn V) (by simp) (by simp)
  choose r w u v o U' V' hmem hpath hw hU hV hP hW using hex
  have hq : 0 < q := Nat.zero_lt_of_lt C.driver.start.isLt
  have hUlen (U : Fin n → Fin a) : (u U).length + (U' U).length = n := by
    simpa only [List.length_ofFn, List.length_append] using (congrArg List.length (hU U)).symm
  let F (U : Fin n → Fin a) : Fin q × (ShortWords a (n+1) ×
      ShortWords d (n*recordBudget C+1)) :=
    (r U, (encodeShortOutput ⟨U' U, by have h := hUlen U; omega⟩,
      encodeShortOutput ⟨o U, by
        have h := record_output_bound (hpath U)
        rw [hw U] at h
        omega⟩))
  have hinj : Function.Injective F := by
    intro U T he
    have hr : r U = r T := congrArg Prod.fst he
    have hsuffix : U' U = U' T := by
      have h := congrArg (fun z => decodeShortOutput z.2.1) he
      simpa [F] using h
    have ho : o U = o T := by
      have h := congrArg (fun z => decodeShortOutput z.2.2) he
      simpa [F] using h
    have hlen : (u U).length = (u T).length := by
      have h := hUlen U
      have h' := hUlen T
      rw [hsuffix] at h
      omega
    have hvlen : (v U).length = (v T).length := by
      have h := record_path_length (hpath U)
      have h' := record_path_length (hpath T)
      rw [hw U, hlen] at h
      rw [hw T] at h'
      omega
    have hv : v U = v T := by
      have E := (hV U).symm.trans (hV T)
      have H := congrArg (List.take (v U).length) E
      simpa only [List.take_left, List.take_left' hvlen.symm] using H
    have hpeer := hpath T
    rw [← hr, ← hv, ← ho] at hpeer
    have hwords := (record_collision C hC x y hacc K hK hentry henabled hp (hmem U)
      (hpath U) hpeer ((hw U).trans (hw T).symm)).2
    apply List.ofFn_inj.mp
    rw [hU U, hU T, hwords, hsuffix]
  apply record_average_bound ha hd hq F hinj
  · intro U
    rw [hP U]
    change ((u U).length : ℝ) + ((U' U).length : ℝ) = n
    exact_mod_cast hUlen U
  · intro U
    exact hW U

private theorem preview_record_cost {a b d q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (C : SerialTransducer a b d (Fin q)) (hC : C.SliceCompressor)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hacc : C.Accepts x y)
    (K : Set (Fin q)) (hK : C.driver.completeTable.ClosedClass K)
    (hentry : ∃ T, ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K)
    (henabled : ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c →
      codingEnabled C.driver p c)
    (n : ℕ) (p : Fin q) (hp : p ∈ K) :
    previewExpectation C.driver.completeTable codingPrimaryScore n p ≤
      codingUnits a d * previewExpectation C.driver.completeTable (codingOutputScore C) n p +
        recordHeader q n (recordBudget C)/Real.log (a : ℝ) := by
  classical
  let W (V : Fin n → Fin b) := previewAverage (fun U : Fin n → Fin a =>
    previewScore C.driver.completeTable (codingOutputScore C) n p (List.ofFn U) (List.ofFn V))
  let H := recordHeader q n (recordBudget C)/Real.log (a : ℝ)
  let s := codingUnits a d
  have hcard : (Fintype.card (Fin n → Fin b) : ℝ) = (b : ℝ)^n := by simp
  have ht : 0 < (b : ℝ)^n := pow_pos (Nat.cast_pos.mpr (show 0 < b by omega)) _
  have h := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) (fun (V : Fin n → Fin b) _ =>
      oracle_conditioned_record_cost ha hd C hC x y hacc K hK hentry henabled n p hp V)) ht.le
  have he :
      (∑ V : Fin n → Fin b, (s * W V + H))/(b : ℝ)^n =
        s * previewAverage W + H := by
    rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard]
    unfold previewAverage
    rw [mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
  change previewAverage (fun V : Fin n → Fin b =>
    previewAverage (fun U : Fin n → Fin a => previewScore C.driver.completeTable
      codingPrimaryScore n p (List.ofFn U) (List.ofFn V))) ≤
        (∑ V : Fin n → Fin b, (s * W V + H))/(b : ℝ)^n at h
  rw [preview_average_eq_expectation (by omega) (by omega) _ _ n n n le_rfl le_rfl p,
    he, show previewAverage W =
      previewExpectation C.driver.completeTable (codingOutputScore C) n p from
      preview_average_eq_expectation (by omega) (by omega) _ _ n n n le_rfl le_rfl p] at h
  exact h

private theorem stationary_preview_cost {a b d q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (C : SerialTransducer a b d (Fin q)) (hC : C.SliceCompressor)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hacc : C.Accepts x y)
    (K : Set (Fin q)) (π : Fin q → ℝ)
    (hK : C.driver.completeTable.ClosedClass K)
    (hπ : C.driver.completeTable.ComponentLaw K π)
    (hentry : ∃ T, ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K)
    (henabled : ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c →
      codingEnabled C.driver p c) :
    codingReadMean C.driver.completeTable π ≤ codingUnits a d * codingWriteMean C π := by
  classical
  let M := C.driver.completeTable
  let A := codingReadMean M π
  let B := codingWriteMean C π
  let s := codingUnits a d
  change A ≤ s*B
  by_contra hn
  let ε := (A-s*B)/2
  have hε : 0 < ε := div_pos (sub_pos.mpr (lt_of_not_ge hn)) (by norm_num)
  obtain ⟨n, hnpos, hh⟩ := record_header_small (B := recordBudget C) ha
    (Nat.zero_lt_of_lt C.driver.start.isLt) hε
  let P := previewExpectation M codingPrimaryScore n
  let W := previewExpectation M (codingOutputScore C) n
  have hpoint (p : Fin q) : π p*P p ≤ π p*(s*W p+ε*(n : ℝ)) := by
    by_cases hp : p ∈ K
    · have h := preview_record_cost ha hb hd C hC x y hacc K hK hentry henabled n p hp
      exact mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hh)) (hπ.1.1.1 p)
    · rw [hπ.2.2 p hp,zero_mul,zero_mul]
  have hsum : (∑ p : Fin q, π p*P p) ≤ ∑ p : Fin q, π p*(s*W p+ε*(n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hpoint p)
  have hP : (∑ p, π p*P p) = (n : ℝ)*A :=
    preview_expectation_stationary M π hπ.1 codingPrimaryScore n
  have hW : (∑ p, π p*W p) = (n : ℝ)*B :=
    preview_expectation_stationary M π hπ.1 (codingOutputScore C) n
  have hR : (∑ p, π p*(s*W p+ε*(n : ℝ))) = s*(∑ p, π p*W p)+ε*(n : ℝ) := by
    calc
      _ = ∑ p, (s*(π p*W p)+π p*(ε*(n : ℝ))) :=
        Finset.sum_congr rfl (fun p _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hπ.1.1.2,one_mul]
  rw [hP,hR,hW] at hsum
  have hstrict : 0 < A-s*B-ε := by
    change 0 < A-s*B-(A-s*B)/2
    linarith
  have hmul := mul_pos (Nat.cast_pos.mpr hnpos : 0 < (n : ℝ)) hstrict
  nlinarith only [hsum,hmul]

/-- A locally balanced pair does not admit a slice compressor of
normalized ratio below one, regardless of the oracle alphabet size. -/
theorem mixed_balanced_coding {a b d q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hB : UniversalLocalBalance x y)
    (C : SerialTransducer a b d (Fin q)) (hC : C.SliceCompressor) (hacc : C.Accepts x y) :
    1 ≤ C.normalizedRatio ha hd x y := by
  let M := C.driver.completeTable
  have hbal := hB q M
  obtain ⟨K,π,T,hK,hπ,hT,hlim⟩ := coding_class_limit ha hb M x y hbal
  have henabled := coding_class_enabled ha hb C x y hacc hbal K π hπ hlim
  have hle := stationary_preview_cost ha hb hd C hC x y hacc K π hK hπ ⟨T,hT⟩ henabled
  obtain ⟨hpos,hr⟩ := coding_stationary_ratio ha hb hd C x y hacc hbal K π T hπ hT hlim
  rw [hr]
  have hreal : (1 : ℝ) ≤ codingUnits a d *
      (codingWriteMean C π / codingReadMean M π) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hle)
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hreal


end

end Agafonov.Becher.A3
