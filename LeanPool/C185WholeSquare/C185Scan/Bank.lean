/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.Critical

/-! A finite bank of literal observed short ternary shapes. One block
choice works for the whole vector, without joint-overlap independence. -/

@[expose] public section

noncomputable section
open Filter Set Finset C185Square MeasureTheory
open scoped Topology
namespace C185Scan

/-- A ternary shape of length at most eight. -/
structure Shape where
  /-- The number of edges in the shape. -/
  len : ℕ
  short : len ≤ 8
  /-- The recorded ternary letter at each edge of the shape. -/
  word : Cell len

/-- The vector of overlapping scan counts for a collection of shapes. -/
def scanBank {I : Type*} {N : ℕ} (u : I → Shape)
    (w : Edge N → Fin 3) : I→ℕ := fun i => countScan (u i).word w

/-- The vector of isolated full-block counts for a collection of shapes. -/
def isolateBank {I : Type*} {N : ℕ} (u : I → Shape) (m : ℕ)
    (w : Edge N → Fin 3) : I→ℕ := fun i => countIsolated (m:=m) (u i).word w

theorem bank_coupling_le_sum {I : Type*} [Fintype I] (u : I → Shape)
    (N m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    (grid N μ).real {x | scanBank u (squareField N s x) ≠
      isolateBank u m (squareField N s x)} ≤
      ∑ i, mismatchMass (u i).word μ m N s := by
  let E (i : I) : Set (Site N → ℝ) := {x | countScan (u i).word (squareField N s x) ≠
      countIsolated (m:=m) (u i).word (squareField N s x)}
  have hsub : {x | scanBank u (squareField N s x) ≠
      isolateBank u m (squareField N s x)} ⊆ ⋃ i,E i := by
    intro x hx
    apply Set.mem_iUnion.mpr
    by_contra! hh
    apply hx
    funext i
    by_contra h
    exact hh i h
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    (measureReal_iUnion_fintype_le E)

/-- The complete finite vector of chosen observed shapes is jointly coupled
to the independent full-block isolation vector, in the critical window.
Rates are the stated finite-shaped inputs, not assumed convergence of the
desired overlap statistic. -/
theorem finite_shape_bank_readout {I : Type*} [Finite I] (u : I → Shape)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (T : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} {B : ℝ}
    (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B))
    (d : I→ℕ→ℕ)
    (O : ∀ i k, FourOrder s (fun n => collaredMass (u i).word k k μ (s n)) (d i k))
    (β : I→ℝ)
    (rate8 : ∀ i, Tendsto (normAt s (fun n => collaredMass (u i).word 8 8 μ (s n)) 4)
      atTop (𝓝 (β i))) {ε : ℝ} (he : 0 < ε) :
    ∃ m ≥ 24, ∀ᶠ N in atTop,
      (grid N μ).real {x | scanBank u (squareField N (s N) x) ≠
        isolateBank u m (squareField N (s N) x)} < ε := by
  classical
  let _ := Fintype.ofFinite I
  have h7 (i : I) := seven_rate_of_eight (u i).word T hs h0 (d i) (O i) (rate8 i)
  choose α hα using h7
  let C (i : I) : ℝ := max (α i) 0 + 1
  have hC (i : I) : 0 ≤ C i := by dsimp [C]; linarith [le_max_right (α i) 0]
  have henv (i : I) : ∀ᶠ N in atTop, collaredMass (u i).word 7 7 μ (s N) ≤ C i*(s N)^4 := by
    have ha : α i < C i := by dsimp [C]; linarith [le_max_left (α i) 0]
    filter_upwards [(hα i).eventually_lt_const ha] with n hn
    exact ((div_lt_iff₀ (pow_pos (hs n) _)).mp hn).le
  let A : ℝ := ∑ i, C i*B^2*(winLen (u i).len : ℝ)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*A/ε)
  let M := max m 24
  let q : ℝ := (M:ℝ)+1
  let K : ℝ := Fintype.card I
  let δ : ℝ := ε/(2*(K+1))
  have hM : 24≤M := le_max_right ..
  have hK : 0≤K := Nat.cast_nonneg _
  have hd : 0<δ := by dsimp [δ]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  have hm' : 2*A/ε < q := by
    have hh : (m:ℝ) ≤ (M:ℝ) := by exact_mod_cast (le_max_left m 24)
    dsimp [q]
    linarith
  have hQA : A/q < ε/2 := by
    have hh := (div_lt_iff₀ he).mp hm'
    apply (div_lt_iff₀ hq).mpr
    nlinarith
  have hKδ : K*δ < ε/2 := by
    have hh : δ*(2*(K+1)) = ε :=
      div_mul_cancel₀ ε (by positivity : (2*(K+1):ℝ) ≠ 0)
    linarith
  have per (i : I) : ∀ᶠ N in atTop, mismatchMass (u i).word μ M N (s N) ≤
      C i*B^2*(winLen (u i).len : ℝ)/q+δ := by
    have hi := (u i).short
    have hi' : winLen (u i).len≤M := by unfold winLen; omega
    exact critical_overlap_error (u i).word M hi' T hs h0 hB (hC i) (henv i) hd
  refine ⟨M,hM,?_⟩
  filter_upwards [Filter.eventually_all.mpr per] with N hN
  have hh := (bank_coupling_le_sum u N M μ (s N)).trans
    (Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) => hN i))
  have hsum : (∑ i, (C i*B^2*(winLen (u i).len : ℝ)/q+δ)) = A/q+K*δ := by
    rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hsum] at hh
  linarith

end C185Scan
