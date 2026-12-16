/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundaryCuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RetainedCostAux

/-!
# The retained cost

Source: Part V, Section 8.3. Deterministic arithmetic, generic over the data of the coarse pieces `i
< m'`: `Q i` the raw excess of the piece,
`ψ i` the effective gauge of the cut `i` (`i ≤ m'`; `Q i - ψ (i+1) + ψ i` is `β c_i^cost`, Part V,
(8.7)), `E i` the cut excess `E_b` at the
cut `i`, `bad ⊆ R ⊆ range m'` (`R` the removed set of `orderedPieces`: only `bad ⊆ R` and `|R| ≤
C_rem |bad|` are used), `marked` the
pieces starting in a marked cell. Hypotheses: the lower estimates of `pieceExcessLower` (`Q ≥ -C_K
n` always, `≥ -e` off `marked`,
`≥ c_s n` off `marked` on `bad`), the total `∑ Q ≤ Qtot` (the long path has `Q_n ≤ N/n`, the two
terminal fragments `≥ -C_K n`,
`Qtot = N/n + 2 C_K n`), at most `Mk` marked pieces (via `marksOnPath` and the event of
`markedCells_sparse`), `|ψ i| ≤ a_n E i` (`jointCutBound`),
the tail event `∑_{i : (b_i - b_{i-1}) ≠ 0} a_n E_i 1{a_n E_i > λ n} ≤ Dt` (`b_i = 1{i < m', i ∉
R}`; the event of `cutExcess_tailSum`, with the
multiplicity of the mark cells, `orderedPieces`), and `(e + 2 λ n) C_rem ≤ c_s n` (the paper's "`2 λ
C_rem < c_*/2`" and `n` large).
Conclusion: `β ∑_{i ∉ R} c_i^cost ≤ Qtot + (c_s + C_K) n Mk + 2 λ n + Dt` (the paper: `N/n + C_K n +
J_n + 2 λ n + β D_n^*`).
Proof: Abel summation (`boundary_cuts`: `∑_{i∉R}(Q_i - ψ_{i+1} + ψ_i) = ∑_{i∉R} Q_i + ∑ (b_i -
b_{i-1}) ψ_i`, at most `2|R|+2` nonzero
coefficients); `∑_{i∉R} Q_i = ∑ Q - ∑_R Q` with `∑_R Q ≥ c_s n |bad| - (c_s + C_K) n Mk - e |R|`;
the gauge terms are `≤ λ n (2|R|+2) + Dt`; and
`(e + 2 λ n)|R| ≤ c_s n |bad|`. Uses `boundary_cuts`.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Strict.Improvement

/-- Absorption of the removed pieces and of the boundary gauges in the retained cost (Part V,
Section 8.3).
-/
theorem retainedCost (m' : ℕ) (Q ψ E : ℕ → ℝ) (bad R marked : Finset ℕ)
    (n en cs Ck lam an Crem Qtot Mk Dt : ℝ)
    (hn : 0 < n) (hen : 0 ≤ en) (hcs : 0 ≤ cs) (hCk : 0 ≤ Ck) (hlam : 0 ≤ lam) (han : 0 < an)
    (hCrem : 0 ≤ Crem)
    (hbad : bad ⊆ R) (hR : R ⊆ Finset.range m') (hRcard : (R.card : ℝ) ≤ Crem * (bad.card : ℝ))
    (hmarked : marked ⊆ Finset.range m') (hMk : (marked.card : ℝ) ≤ Mk)
    (hQ1 : ∀ i, i < m' → -(Ck * n) ≤ Q i)
    (hQ2 : ∀ i, i < m' → i ∉ marked → -en ≤ Q i)
    (hQ3 : ∀ i, i < m' → i ∉ marked → i ∈ bad → cs * n ≤ Q i)
    (hQtot : ∑ i ∈ Finset.range m', Q i ≤ Qtot)
    (hE : ∀ i, 0 ≤ E i) (hψ : ∀ i, i ≤ m' → |ψ i| ≤ an * E i)
    (b : ℕ → ℝ) (hb : ∀ i, b i = if i < m' ∧ i ∉ R then 1 else 0)
    (hD : ∑ i ∈ (Finset.range (m' + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))),
        (if lam * n < an * E i then an * E i else 0) ≤ Dt)
    (hcond : (en + 2 * lam * n) * Crem ≤ cs * n) :
    ∑ i ∈ Finset.range m' \ R, (Q i - ψ (i + 1) + ψ i) ≤
      Qtot + (cs + Ck) * n * Mk + 2 * lam * n + Dt := by
  classical
  have _ := han -- not needed by the arithmetic
  have _ := hCrem
  have _ := hmarked
  have _ := hE
  obtain ⟨hA, hcard, -⟩ := boundary_cuts m' R hR Q ψ b hb
  rw [hA]
  have hb01 : ∀ i, b i = 0 ∨ b i = 1 := fun i => by
    rw [hb i]; split_ifs <;> simp
  have hd : ∀ i ∈ (Finset.range (m' + 1)).filter
      (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))),
      |b i - (if i = 0 then 0 else b (i - 1))| ≤ 1 := by
    intro i _
    have h2 : (if i = 0 then (0 : ℝ) else b (i - 1)) = 0 ∨
        (if i = 0 then (0 : ℝ) else b (i - 1)) = 1 := by
      split_ifs
      · exact Or.inl rfl
      · exact hb01 _
    rcases hb01 i with h | h <;> rcases h2 with h' | h' <;> rw [h, h'] <;> norm_num
  have hsumT : ∑ i ∈ Finset.range (m' + 1), (b i - (if i = 0 then 0 else b (i - 1))) * ψ i =
      ∑ i ∈ (Finset.range (m' + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))),
        (b i - (if i = 0 then 0 else b (i - 1))) * ψ i := by
    symm
    apply Finset.sum_filter_of_ne
    intro i _ hne h0
    exact hne (by rw [h0, sub_self, zero_mul])
  have hgT := RetainedCostAux.gauge_le
    ((Finset.range (m' + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))))
    (fun i => b i - (if i = 0 then 0 else b (i - 1))) ψ E an lam n Dt hlam hn hd
    (fun i hi => hψ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))) hD
  have hcardR : ((((Finset.range (m' + 1)).filter
      (fun i => b i ≠ (if i = 0 then 0 else b (i - 1)))).card : ℕ) : ℝ) ≤
      2 * (R.card : ℝ) + 2 := by exact_mod_cast hcard
  have hln : 0 ≤ lam * n := by positivity
  have hgauge : ∑ i ∈ Finset.range (m' + 1), (b i - (if i = 0 then 0 else b (i - 1))) * ψ i ≤
      (2 * (R.card : ℝ) + 2) * (lam * n) + Dt := by
    rw [hsumT]
    have := mul_le_mul_of_nonneg_right hcardR hln
    linarith
  have hQS : ∑ i ∈ Finset.range m' \ R, Q i = ∑ i ∈ Finset.range m', Q i - ∑ i ∈ R, Q i := by
    rw [eq_sub_iff_add_eq]
    exact Finset.sum_sdiff hR
  have hRlow := RetainedCostAux.sum_removed_lower Q bad R marked n en cs Ck Mk hn hen hcs hCk hbad
    hMk
    (fun i hi => hQ1 i (Finset.mem_range.mp (hR hi)))
    (fun i hi => hQ2 i (Finset.mem_range.mp (hR hi)))
    (fun i hi => hQ3 i (Finset.mem_range.mp (hR hi)))
  have hRc : (en + 2 * lam * n) * (R.card : ℝ) ≤ cs * n * (bad.card : ℝ) := by
    have h1 : (en + 2 * lam * n) * (R.card : ℝ) ≤ (en + 2 * lam * n) * (Crem * (bad.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hRcard (by positivity)
    have h2 : (en + 2 * lam * n) * Crem * (bad.card : ℝ) ≤ cs * n * (bad.card : ℝ) :=
      mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg _)
    linarith
  rw [hQS]
  nlinarith

end AhlbergHoffman.Strict.Improvement
