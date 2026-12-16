/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionColumns
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Combinatorial helpers for `extraction_final`

* `floor_half_diff`: the integer parts `⌊a + 1/2⌋` of two reals at distance `≤ N` differ by at most
`N`.
* `columns_abstract`: the scan of the integer wall walk (`extraction_columns`) read in `ℕ`.
* `rows_variation`: the variation of a row sequence held along a monotone selection of the tracked
rows is at most the
  total variation of the tracked rows.
* `heldIdx`: the monotone selection of the tracked rows along the selected columns.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Strict.Improvement.ExtractionFinalAux

/-- The nearest-integer parts of two reals at distance at most `N` differ by at most `N`. -/
theorem floor_half_diff {a b : ℝ} {N : ℕ} (h : |a - b| ≤ N) :
    |⌊a + 1 / 2⌋ - ⌊b + 1 / 2⌋| ≤ (N : ℤ) := by
  have h1 := Int.floor_le (a + 1 / 2)
  have h2 := Int.lt_floor_add_one (a + 1 / 2)
  have h3 := Int.floor_le (b + 1 / 2)
  have h4 := Int.lt_floor_add_one (b + 1 / 2)
  rw [abs_le] at h ⊢
  constructor
  · have h5 : ((-(N : ℤ) - 1 : ℤ) : ℝ) < ((⌊a + 1 / 2⌋ - ⌊b + 1 / 2⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [h.1]
    have h6 : -(N : ℤ) - 1 < ⌊a + 1 / 2⌋ - ⌊b + 1 / 2⌋ := by exact_mod_cast h5
    omega
  · have h5 : ((⌊a + 1 / 2⌋ - ⌊b + 1 / 2⌋ : ℤ) : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [h.2]
    have h6 : ⌊a + 1 / 2⌋ - ⌊b + 1 / 2⌋ < (N : ℤ) + 1 := by exact_mod_cast h5
    omega

/-- The increment of a sequence between `a ≤ b` is at most the sum of the absolute steps. -/
theorem abs_sub_le_sum_Ico (kf : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) :
    |kf b - kf a| ≤ ∑ t ∈ Finset.Ico a b, |kf (t + 1) - kf t| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have : kf (b + 1) - kf a = (kf (b + 1) - kf b) + (kf b - kf a) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)

/-- The variation of `kf ∘ A` for a monotone selection `A` bounded by `M` is at most the variation
of `kf` on `[0, M]`,
counted with the initial value. -/
theorem rows_variation (kf : ℕ → ℤ) (A : ℕ → ℕ) (hA : Monotone A) (M : ℕ) (hM : ∀ j, A j ≤ M) (jn :
ℕ) :
    |kf (A 0)| + ∑ j ∈ Finset.Ico 1 jn, |kf (A j) - kf (A (j - 1))| ≤
      |kf 0| + ∑ t ∈ Finset.range M, |kf (t + 1) - kf t| := by
  have key : ∀ N : ℕ, |kf (A 0)| + ∑ j ∈ Finset.Ico 1 (N + 1), |kf (A j) - kf (A (j - 1))| ≤
      |kf 0| + ∑ t ∈ Finset.range (A N), |kf (t + 1) - kf t| := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.Ico_self, Finset.sum_empty, add_zero]
      have h1 := abs_sub_le_sum_Ico kf (Nat.zero_le (A 0))
      rw [← Finset.range_eq_Ico] at h1
      have h2 : |kf (A 0)| ≤ |kf (A 0) - kf 0| + |kf 0| := by
        have := abs_add_le (kf (A 0) - kf 0) (kf 0)
        simpa using this
      linarith
    | succ N ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1)]
      have h1 := abs_sub_le_sum_Ico kf (hA (Nat.le_succ N))
      have h2 : (N + 1 - 1) = N := by omega
      rw [h2]
      have h3 := Finset.sum_range_add_sum_Ico (fun t => |kf (t + 1) - kf t|) (hA (Nat.le_succ N))
      linarith
  have hnn : ∀ s t : ℕ, s ≤ t → ∑ i ∈ Finset.range s, |kf (i + 1) - kf i| ≤
      ∑ i ∈ Finset.range t, |kf (i + 1) - kf i| := fun s t hst =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hst) (fun _ _ _ => abs_nonneg _)
  rcases Nat.eq_zero_or_pos jn with rfl | hpos
  · simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty, add_zero]
    have := key 0
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty, add_zero] at this
    exact this.trans (by linarith [hnn (A 0) M (hM 0)])
  · obtain ⟨N, rfl⟩ : ∃ N, jn = N + 1 := ⟨jn - 1, by omega⟩
    exact (key N).trans (by linarith [hnn (A N) M (hM N)])

/-- The held selection: the largest `aa` over the selected pieces that start at or before the column
`j`.
-/
noncomputable def heldIdx (G : Finset ℕ) (v aa : ℕ → ℕ) (j : ℕ) : ℕ :=
  (G.filter fun i => v i ≤ j).sup aa

theorem heldIdx_mono (G : Finset ℕ) (v aa : ℕ → ℕ) : Monotone (heldIdx G v aa) := by
  intro j j' hj
  unfold heldIdx
  apply Finset.sup_mono
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans hj⟩

theorem heldIdx_le (G : Finset ℕ) (v aa : ℕ → ℕ) (M : ℕ) (hM : ∀ i ∈ G, aa i ≤ M) (j : ℕ) :
    heldIdx G v aa j ≤ M := by
  unfold heldIdx
  exact Finset.sup_le fun i hi => hM i (Finset.mem_filter.1 hi).1

/-- On the columns of a selected piece the held selection is its own entry. -/
theorem heldIdx_eq (G : Finset ℕ) (v qq aa : ℕ → ℕ)
    (hsep : ∀ i ∈ G, ∀ i' ∈ G, i < i' → v i + qq i ≤ v i')
    (hmono : ∀ i ∈ G, ∀ i' ∈ G, i ≤ i' → aa i ≤ aa i')
    {i : ℕ} (hi : i ∈ G) {ν : ℕ} (hν : ν < qq i) : heldIdx G v aa (v i + ν) = aa i := by
  unfold heldIdx
  apply le_antisymm
  · refine Finset.sup_le fun i' hi' => ?_
    obtain ⟨hi'G, hle⟩ := Finset.mem_filter.1 hi'
    rcases lt_or_ge i i' with hlt | hge
    · have := hsep i hi i' hi'G hlt
      omega
    · exact hmono i' hi'G i hi hge
  · exact Finset.le_sup (f := aa) (Finset.mem_filter.2 ⟨hi, by omega⟩)

/-- **The scan of the integer wall walk** (`extraction_columns`) read in `ℕ`, with the jump bound
`J` on every piece and on
the two end fragments. -/
theorem columns_abstract (m : ℕ) (Irr R : Finset ℕ) (hIrr : Irr ⊆ Finset.range m) (hR : R ⊆
Finset.range m)
    (V : ℕ → ℤ) (jn : ℕ) (q J : ℕ) (hq : 1 ≤ q)
    (hv : ∀ i < m, i ∉ Irr ∪ R → 1 ≤ V (i + 1) - V i ∧ V (i + 1) - V i ≤ (q : ℤ))
    (hj : ∀ i < m, |V (i + 1) - V i| ≤ (J : ℤ)) (h0 : |V 0| ≤ (J : ℤ)) (hm : |V m - jn| ≤ (J : ℤ)) :
    ∃ I : Finset ℕ, I ⊆ Finset.range m \ R ∧ I.card ≤ Irr.card + J * ((Irr ∪ R).card + 2) ∧
      (∀ i ∈ Finset.range m \ (R ∪ I), i ∉ Irr ∧ 1 ≤ V (i + 1) - V i ∧ V (i + 1) - V i ≤ (q : ℤ) ∧
        0 ≤ V i ∧ V (i + 1) ≤ (jn : ℤ)) ∧
      (∀ i ∈ Finset.range m \ (R ∪ I), ∀ i' ∈ Finset.range m \ (R ∪ I), i < i' → V (i + 1) ≤ V i') ∧
      (Finset.range jn \ (Finset.range m \ (R ∪ I)).biUnion
          (fun i => Finset.Ico (V i).toNat ((V i).toNat + (V (i + 1) - V i).toNat))).card ≤
        q * (J * ((Irr ∪ R).card + 2)) := by
  classical
  obtain ⟨Crec, hCsub, hCcard, hCico, hCinc, hCom⟩ :=
    extraction_columns m q V (jn : ℤ) (Irr ∪ R) (Finset.union_subset hIrr hR) hv
  -- the two sums of the jumps
  have hsplit : ∀ a : ℤ, max a 0 + max (-a) 0 = |a| := fun a =>
  max_zero_add_max_neg_zero_eq_abs_self a
  set Pp : ℤ := max (V 0) 0 + ∑ i ∈ Irr ∪ R, max (V (i + 1) - V i) 0 + max ((jn : ℤ) - V m) 0 with
  hPp
  set Dd : ℤ := max (-V 0) 0 + ∑ i ∈ Irr ∪ R, max (V i - V (i + 1)) 0 + max (V m - (jn : ℤ)) 0 with
  hDd
  have hPD : Pp + Dd ≤ (J : ℤ) * (((Irr ∪ R).card : ℤ) + 2) := by
    have hsum : ∑ i ∈ Irr ∪ R, (max (V (i + 1) - V i) 0 + max (V i - V (i + 1)) 0) ≤
        ∑ i ∈ Irr ∪ R, (J : ℤ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < m := Finset.mem_range.1 (Finset.union_subset hIrr hR hi)
      have := hsplit (V (i + 1) - V i)
      rw [neg_sub] at this
      rw [this]
      exact hj i hi'
    have h1 := hsplit (V 0)
    have h2 := hsplit ((jn : ℤ) - V m)
    rw [neg_sub] at h2
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have h3 : Pp + Dd = (max (V 0) 0 + max (-V 0) 0) +
        (∑ i ∈ Irr ∪ R, max (V (i + 1) - V i) 0 + ∑ i ∈ Irr ∪ R, max (V i - V (i + 1)) 0) +
        (max ((jn : ℤ) - V m) 0 + max (V m - (jn : ℤ)) 0) := by
      rw [hPp, hDd]; ring
    rw [h3, h1, h2]
    have h0' : |V 0| ≤ (J : ℤ) := h0
    have hm' : |(jn : ℤ) - V m| ≤ (J : ℤ) := by rwa [abs_sub_comm]
    nlinarith [hsum]
  have hPnn : 0 ≤ Pp := by
    rw [hPp]
    have : 0 ≤ ∑ i ∈ Irr ∪ R, max (V (i + 1) - V i) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    have := le_max_right (V 0) 0
    have := le_max_right ((jn : ℤ) - V m) 0
    linarith
  have hDnn : 0 ≤ Dd := by
    rw [hDd]
    have : 0 ≤ ∑ i ∈ Irr ∪ R, max (V i - V (i + 1)) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    have := le_max_right (-V 0) 0
    have := le_max_right (V m - (jn : ℤ)) 0
    linarith
  have hGeq : Finset.range m \ (R ∪ ((Irr ∪ Crec) \ R)) = Finset.range m \ ((Irr ∪ R) ∪ Crec) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  refine ⟨(Irr ∪ Crec) \ R, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    refine Finset.mem_sdiff.2 ⟨?_, hi2⟩
    rcases Finset.mem_union.1 hi1 with h | h
    · exact hIrr h
    · exact (Finset.mem_sdiff.1 (hCsub h)).1
  · have h1 : ((Irr ∪ Crec) \ R).card ≤ Irr.card + Crec.card :=
      (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le _ _)
    have h2 : (Crec.card : ℤ) ≤ (J : ℤ) * (((Irr ∪ R).card : ℤ) + 2) := by
      have := hCcard
      linarith
    have h3 : Crec.card ≤ J * ((Irr ∪ R).card + 2) := by exact_mod_cast h2
    omega
  · rw [hGeq]
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    have hi' : i < m := Finset.mem_range.1 hi1
    have hnot : i ∉ Irr ∪ R := fun h => hi2 (Finset.mem_union.2 (Or.inl h))
    refine ⟨fun h => hnot (Finset.mem_union.2 (Or.inl h)), (hv i hi' hnot).1, (hv i hi' hnot).2, ?_⟩
    have hsub := hCico i hi
    have h1 := (hv i hi' hnot).1
    have hmem1 : V i ∈ Finset.Ico (V i) (V (i + 1)) := by
      rw [Finset.mem_Ico]; omega
    have hmem2 : V (i + 1) - 1 ∈ Finset.Ico (V i) (V (i + 1)) := by
      rw [Finset.mem_Ico]; omega
    have h2 := Finset.mem_Ico.1 (hsub hmem1)
    have h3 := Finset.mem_Ico.1 (hsub hmem2)
    exact ⟨h2.1, by omega⟩
  · rw [hGeq]
    exact hCinc
  · rw [hGeq]
    set U := (Finset.range m \ ((Irr ∪ R) ∪ Crec)).biUnion
      (fun i => Finset.Ico (V i).toNat ((V i).toNat + (V (i + 1) - V i).toNat)) with hU
    have hinj : (Finset.range jn \ U).card ≤
        (Finset.Ico (0 : ℤ) (jn : ℤ) \ (Finset.range m \ ((Irr ∪ R) ∪ Crec)).biUnion
          (fun i => Finset.Ico (V i) (V (i + 1)))).card := by
      refine Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ)) ?_ Nat.cast_injective.injOn
      intro j hj
      have hj' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hj)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨?_, ?_⟩)
      · change (j : ℤ) ∈ Finset.Ico (0 : ℤ) (jn : ℤ)
        rw [Finset.mem_Ico]
        exact ⟨by omega, by exact_mod_cast Finset.mem_range.1 hj'.1⟩
      · intro hmem
        have hmem : (j : ℤ) ∈ (Finset.range m \ ((Irr ∪ R) ∪ Crec)).biUnion
            (fun i => Finset.Ico (V i) (V (i + 1))) := hmem
        apply hj'.2
        obtain ⟨i, hiG, hji⟩ := Finset.mem_biUnion.1 hmem
        obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hiG
        have hi' : i < m := Finset.mem_range.1 hi1
        have hnot : i ∉ Irr ∪ R := fun h => hi2 (Finset.mem_union.2 (Or.inl h))
        have h1 := (hv i hi' hnot).1
        have h2 := (Finset.mem_Ico.1 (hCico i hiG (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))).1
        have hji' := Finset.mem_Ico.1 hji
        refine Finset.mem_biUnion.2 ⟨i, hiG, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    have hZ : ((Finset.Ico (0 : ℤ) (jn : ℤ) \ (Finset.range m \ ((Irr ∪ R) ∪ Crec)).biUnion
          (fun i => Finset.Ico (V i) (V (i + 1)))).card : ℤ) ≤ (q : ℤ) * ((J : ℤ) * (((Irr ∪ R).card
          : ℤ) + 2)) := by
      refine hCom.trans ?_
      have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith [hPD, hPnn, hDnn]
    have : (Finset.range jn \ U).card ≤ q * (J * ((Irr ∪ R).card + 2)) := by
      have h4 : ((Finset.range jn \ U).card : ℤ) ≤ (q : ℤ) * ((J : ℤ) * (((Irr ∪ R).card : ℤ) + 2))
      :=
        (Int.ofNat_le.2 hinj).trans hZ
      exact_mod_cast h4
    exact this

/-! ### The arithmetic of the error terms -/

/-- The constant `Λ = (2K + 4)(3K + 1)` absorbing the jump bound `3K` and the step bound `2K + 3`.
-/
noncomputable def lam (K : ℕ) : ℝ := (2 * (K : ℝ) + 4) * (3 * (K : ℝ) + 1)

theorem lam_ge (K : ℕ) : 1 ≤ lam K ∧ 3 * (K : ℝ) + 1 ≤ lam K ∧ (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) ≤
lam K := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  unfold lam
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The error sequence dominates the two errors. -/
theorem err_le {K : ℕ} {e₁ e₂ e₃ Nn : ℝ} (hNn : 0 < Nn)
    (he₃ : lam K * (|e₁| + |e₂|) * Nn + 2 * lam K ≤ e₃ * Nn) : |e₁| + |e₂| ≤ e₃ := by
  obtain ⟨h1, _, _⟩ := lam_ge K
  have h2 : (|e₁| + |e₂|) * Nn ≤ lam K * (|e₁| + |e₂|) * Nn := by
    have : 0 ≤ (|e₁| + |e₂|) * Nn := by positivity
    nlinarith
  have h3 : 0 ≤ lam K := by linarith
  have : (|e₁| + |e₂|) * Nn ≤ e₃ * Nn := by nlinarith
  exact le_of_mul_le_mul_right this hNn

/-- The bound for the number of irregular pieces. -/
theorem arith_I {K : ℕ} {η e₁ e₂ e₃ Nn A b : ℝ} (hη : 0 < η) (hNn : 0 < Nn)
    (hA : A ≤ (η / 8 + e₂) * Nn) (hb : b ≤ (η / 8 + e₂ + e₁) * Nn)
    (he₃ : lam K * (|e₁| + |e₂|) * Nn + 2 * lam K ≤ e₃ * Nn) :
    A + 3 * (K : ℝ) * (b + 2) ≤ (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃) * Nn :=
    by
  obtain ⟨h1, h2, h3⟩ := lam_ge K
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have habs1 : e₁ ≤ |e₁| := le_abs_self _
  have habs2 : e₂ ≤ |e₂| := le_abs_self _
  have h0 : 0 ≤ |e₁| := abs_nonneg _
  have h0' : 0 ≤ |e₂| := abs_nonneg _
  have hb' : 3 * (K : ℝ) * (b + 2) ≤ 3 * (K : ℝ) * ((η / 8 + e₂ + e₁) * Nn + 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have key : (η / 8 + e₂) * Nn + 3 * (K : ℝ) * ((η / 8 + e₂ + e₁) * Nn + 2) ≤
      (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃) * Nn := by
    have e1 : (1 + 3 * (K : ℝ)) * e₂ * Nn ≤ lam K * |e₂| * Nn := by
      have : (1 + 3 * (K : ℝ)) * e₂ ≤ lam K * |e₂| := by nlinarith
      exact mul_le_mul_of_nonneg_right this hNn.le
    have e2 : 3 * (K : ℝ) * e₁ * Nn ≤ lam K * |e₁| * Nn := by
      have : 3 * (K : ℝ) * e₁ ≤ lam K * |e₁| := by nlinarith
      exact mul_le_mul_of_nonneg_right this hNn.le
    have e3 : 6 * (K : ℝ) ≤ 2 * lam K := by nlinarith
    have e4 : (1 + 3 * (K : ℝ)) / 8 * η * Nn ≤ ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η *
    Nn := by
      have : (1 + 3 * (K : ℝ)) / 8 ≤ (2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3 := by nlinarith
      have h' := mul_le_mul_of_nonneg_right this hη.le
      exact mul_le_mul_of_nonneg_right h' hNn.le
    nlinarith
  linarith

/-- The bound for the omitted columns. -/
theorem arith_om {K : ℕ} {η e₁ e₂ e₃ Nn b : ℝ} (hη : 0 < η) (hNn : 0 < Nn)
    (hb : b ≤ (η / 8 + e₂ + e₁) * Nn)
    (he₃ : lam K * (|e₁| + |e₂|) * Nn + 2 * lam K ≤ e₃ * Nn) :
    (2 * (K : ℝ) + 3) * (3 * (K : ℝ) * (b + 2)) ≤
      (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃) * Nn := by
  obtain ⟨h1, h2, h3⟩ := lam_ge K
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have habs1 : e₁ ≤ |e₁| := le_abs_self _
  have habs2 : e₂ ≤ |e₂| := le_abs_self _
  have h0 : 0 ≤ |e₁| := abs_nonneg _
  have h0' : 0 ≤ |e₂| := abs_nonneg _
  have hq : 0 ≤ (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) := by positivity
  have hb' : (2 * (K : ℝ) + 3) * (3 * (K : ℝ) * (b + 2)) ≤
      (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) * ((η / 8 + e₂ + e₁) * Nn + 2) := by
    have : (2 * (K : ℝ) + 3) * (3 * (K : ℝ) * (b + 2)) = (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) * (b + 2)
    := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hq
    linarith
  have e1 : (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) * (e₂ + e₁) * Nn ≤ lam K * (|e₁| + |e₂|) * Nn := by
    have : (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) * (e₂ + e₁) ≤ lam K * (|e₁| + |e₂|) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hNn.le
  have e3 : (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) * 2 ≤ 2 * lam K := by nlinarith
  have e4 : (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) / 8 * η * Nn ≤
      ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η * Nn := by
    have : (2 * (K : ℝ) + 3) * (3 * (K : ℝ)) / 8 ≤ (2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3 :=
    by nlinarith
    have h' := mul_le_mul_of_nonneg_right this hη.le
    exact mul_le_mul_of_nonneg_right h' hNn.le
  nlinarith

end AhlbergHoffman.Strict.Improvement.ExtractionFinalAux
