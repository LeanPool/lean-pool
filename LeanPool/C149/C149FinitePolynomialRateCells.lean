/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialThresholdMass

/-! Exact finite rate-order cells for arbitrary threshold functions. Rates
may collide or vanish. Each cell's integral is its adjacent rate difference
times the threshold value on a fixed pair of column sets. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped BigOperators MatrixOrder ComplexOrder

namespace C149.FinitePolynomialRateCells
open C149.DRE43ThresholdSupport C149.GeneralRateProfile

variable {H : Type*} [Fintype H] [DecidableEq H] {n : ℕ}

/-- Map a natural index to `Fin (n + 1)` by clipping it at `n`. -/
def index (j : ℕ) : Fin (n+1) := ⟨min j n, Nat.lt_succ_of_le (Nat.min_le_right j n)⟩

/-- Collect the two label sets whose positions under `e` are at most `j`. -/
def prefixes (e : (H ⊕ H) ≃ Fin (n + 1)) (j : ℕ) : Finset H × Finset H :=
  (Finset.univ.filter (fun i => (e (Sum.inl i)).val≤j),
    Finset.univ.filter (fun i => (e (Sum.inr i)).val≤j))

omit [DecidableEq H] in
theorem cuts_eq_prefixes_between
    (e : (H ⊕ H) ≃ Fin (n + 1)) (g0 g1 : H → ℝ)
    (hsort : Antitone (Sum.elim g0 g1 ∘ e.symm))
    (j : ℕ) (hj : j < n) (t : ℝ)
    (hlo : (Sum.elim g0 g1 ∘ e.symm) (index (j + 1)) < t)
    (hhi : t < (Sum.elim g0 g1 ∘ e.symm) (index j)) :
    (rateCut g0 t,rateCut g1 t)=prefixes e j := by
  have hi : ∀ q : H ⊕ H, t<Sum.elim g0 g1 q ↔ (e q).val≤j := by
    intro q
    have hq : (Sum.elim g0 g1 ∘ e.symm) (e q)=Sum.elim g0 g1 q := by simp
    constructor
    · intro h
      by_contra hn
      have hstep : index (j+1)≤e q := by
        simp only [index, Fin.le_def, Nat.min_eq_left (by omega : j + 1 ≤ n)]
        omega
      have hh := hsort hstep
      rw [hq] at hh
      linarith
    · intro h
      have hstep : e q ≤ index j := by
        simpa only [index, Fin.le_def,Fin.val_mk, Nat.min_eq_left (by omega : j≤n)] using h
      have hh := hsort hstep
      rw [hq] at hh
      linarith
  apply Prod.ext <;> apply Finset.ext <;> intro i
  · simpa [rateCut,prefixes] using hi (Sum.inl i)
  · simpa [rateCut,prefixes] using hi (Sum.inr i)

omit [DecidableEq H] in
theorem finite_cut_interval_sum
    (e : (H ⊕ H) ≃ Fin (n + 1)) (g0 g1 : H → ℝ)
    (Phi : Finset H × Finset H → ℝ) (beta : ℝ)
    (hsort : Antitone (Sum.elim g0 g1 ∘ e.symm))
    (hlo0 : ∀ i, 0 ≤ g0 i) (hlo1 : ∀ i, 0 ≤ g1 i)
    (hhi0 : ∀ i, g0 i ≤ beta) (hhi1 : ∀ i, g1 i ≤ beta) :
    (∫ t in 0..beta, Phi (rateCut g0 t,rateCut g1 t))=
      (Sum.elim g0 g1 ∘ e.symm) (index n)*Phi (Finset.univ,Finset.univ)+
      (∑ j ∈ Finset.range n,
        ((Sum.elim g0 g1 ∘ e.symm) (index j)-
          (Sum.elim g0 g1 ∘ e.symm) (index (j+1)))*Phi (prefixes e j))+
      (beta-(Sum.elim g0 g1 ∘ e.symm) (index 0))*Phi (∅,∅) := by
  let rho := Sum.elim g0 g1 ∘ e.symm
  let f (t : ℝ) := Phi (rateCut g0 t,rateCut g1 t)
  have hint (a b : ℝ) : IntervalIntegrable f volume a b :=
    finite_cut_integrable g0 g1 Phi a b
  have hmin (q : H ⊕ H) : rho (index n)≤Sum.elim g0 g1 q := by
    have h := hsort (show e q ≤ index n by simp [index, Fin.le_def]; omega)
    simpa [rho] using h
  have hmax (q : H ⊕ H) : Sum.elim g0 g1 q≤rho (index 0) := by
    have h := hsort (show index 0 ≤ e q by simp [index])
    simpa [rho] using h
  have hnonneg : 0≤rho (index n) := by
    dsimp only [rho,Function.comp_def]
    cases e.symm (index n) with
    | inl i => exact hlo0 i
    | inr i => exact hlo1 i
  have hcap : rho (index 0)≤beta := by
    dsimp only [rho,Function.comp_def]
    cases e.symm (index 0) with
    | inl i => exact hhi0 i
    | inr i => exact hhi1 i
  have hbase : (∫ t in 0..rho (index n), f t)=
      rho (index n)*Phi (Finset.univ,Finset.univ) := by
    calc
      _ = ∫ t in (0:ℝ)..rho (index n), Phi (Finset.univ,Finset.univ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne (rho (index n))] with t htne ht
        rw [uIoc_of_le hnonneg] at ht
        have ht' : t<rho (index n) := lt_of_le_of_ne ht.2 htne
        have he0 : rateCut g0 t=Finset.univ := by
          ext i
          have hgi : t<g0 i := ht'.trans_le (hmin (Sum.inl i))
          simp [rateCut,hgi]
        have he1 : rateCut g1 t=Finset.univ := by
          ext i
          have hgi : t<g1 i := ht'.trans_le (hmin (Sum.inr i))
          simp [rateCut,hgi]
        simp only [f,he0,he1]
      _ = _ := by simp
  have htop : (∫ t in rho (index 0)..beta, f t)=
      (beta-rho (index 0))*Phi (∅,∅) := by
    calc
      _ = ∫ t in rho (index 0)..beta, Phi (∅,∅) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with t ht
        rw [uIoc_of_le hcap] at ht
        have he0 : rateCut g0 t=∅ := by
          ext i
          have hh : g0 i≤t := (hmax (Sum.inl i)).trans ht.1.le
          simp [rateCut,not_lt.mpr hh]
        have he1 : rateCut g1 t=∅ := by
          ext i
          have hh : g1 i≤t := (hmax (Sum.inr i)).trans ht.1.le
          simp [rateCut,not_lt.mpr hh]
        simp only [f,he0,he1]
      _ = _ := by simp
  have hcell (j : ℕ) (hj : j<n) :
      (∫ t in rho (index (j+1))..rho (index j), f t)=
        (rho (index j)-rho (index (j+1)))*Phi (prefixes e j) := by
    have hle : rho (index (j+1))≤rho (index j) := hsort (by
      simp only [index, Fin.le_def, Nat.min_eq_left (by omega : j ≤ n),
        Nat.min_eq_left (by omega : j + 1 ≤ n)]
      omega)
    calc
      _ = ∫ t in rho (index (j+1))..rho (index j), Phi (prefixes e j) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne (rho (index j))] with t htne ht
        rw [uIoc_of_le hle] at ht
        have he := cuts_eq_prefixes_between e g0 g1 hsort j hj t ht.1
          (lt_of_le_of_ne ht.2 htne)
        simp only [f,he]
      _ = _ := by simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j => rho (index j)) (n:=n) (fun j _ => hint _ _)
  have hmiddle : (∫ t in rho (index n)..rho (index 0), f t)=
      ∑ j ∈ Finset.range n,
        (rho (index j)-rho (index (j+1)))*Phi (prefixes e j) := by
    rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← intervalIntegral.integral_symm]
    exact hcell j (Finset.mem_range.mp hj)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (rho (index n))) (hint (rho (index n)) (rho (index 0)))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (rho (index 0))) (hint (rho (index 0)) beta)
  rw [← hb, ← ha, hbase, hmiddle, htop]

/-- Literal source native Y is a finite sum of actual inverse-Gram masses,
linear in adjacent ordered rates. Empty and repeated-rate cells are included. -/
theorem physicalRateOutput_eq_finite_sum
    (e : (H ⊕ H) ≃ Fin (n + 1)) (C0 C1 : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hsort : Antitone (Sum.elim g0 g1 ∘ e.symm))
    (hlo0 : ∀ i, 0 ≤ g0 i) (hlo1 : ∀ i, 0 ≤ g1 i)
    (hhi0 : ∀ i, g0 i ≤ beta) (hhi1 : ∀ i, g1 i ≤ beta) :
    physicalRateOutput C0 C1 c beta F0 F1 g0 g1=
      (Sum.elim g0 g1 ∘ e.symm) (index n)*
        comparisonMass C0 C1 c (cutFrame F0 Finset.univ) (cutFrame F1 Finset.univ)+
      ∑ j ∈ Finset.range n,
        ((Sum.elim g0 g1 ∘ e.symm) (index j)-
          (Sum.elim g0 g1 ∘ e.symm) (index (j+1)))*
        comparisonMass C0 C1 c (cutFrame F0 (prefixes e j).1)
          (cutFrame F1 (prefixes e j).2) := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  rw [finite_cut_interval_sum e g0 g1
    (fun S => comparisonMass C0 C1 c (cutFrame F0 S.1) (cutFrame F1 S.2))
    beta hsort hlo0 hlo1 hhi0 hhi1]
  have hz : comparisonMass C0 C1 c (cutFrame F0 ∅) (cutFrame F1 ∅)=0 := by
    simp [comparisonMass,comparisonWeight,C003B.BlockGap.rTr,Matrix.trace]
  simp only [hz,mul_zero,add_zero]

end C149.FinitePolynomialRateCells
