/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.FoldingRawTaylor
public import LeanPool.Hilbert16.Proof.Analysis.C1FiniteSumPullback
public import LeanPool.Hilbert16.Proof.Analysis.OuterWeightC1Limit

/-! # C¹ approximation by the literal raw folding weight sum

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 343–355.
Node: `C07_FoldingRawOuterApproximation`.
This analytic assertion contains no choices of charts or moving legal domains.
-/

@[expose] public section

namespace Hilbert16

open Set
open scoped BigOperators

/-- The literal raw state weights converge in C¹ after pullback by the fixed coordinate.

Source: §3.3, lines 343–355, and `coord/PROOF_ROUTE.md`, Section 3, items 2–3.

Proof:
1. Apply `PositiveWord.inverse_word_charts` to each of the three supplied source/inverse
   pairs on `[lower,upper]`. Apply it also to `coordinateWord` and `inverseCoordinateWord`,
   whose legality and inverse identities follow from `FoldingBudget.coordinate_chart`.
   Package their analytic maps as the `FinitePathRegularity.ChartRepresentation` inputs.
   These charts have the literal word evaluators as their total forward and inverse maps.
2. Apply `finite_path_regularity` to the literal list `FoldingBudget.steps d N` and these
   charts. On a common open neighborhood of `J=χ(I)`, its conjugated prefixes agree with
   the raw `state` maps; for the zero prefix use the coordinate inverse identity. The
   raw first field of prefix j is
   `G_j(x)=sum ((steps.take j).map (fun s => s.2*weight m (source s.1).eval x))`.
   The transported field is `Gtilde_j(z)=χ'(coordinateInv z)*G_j(coordinateInv z)`.
   The negative sign in the exact flow gives `state_j(η)=id-η*Gtilde_j+O_C²(η²)`.
   All maps and fields are analytic on the common open neighborhood. Equality on open
   sets identifies ambient derivatives, including at both compact endpoints.
3. Choose an integer H≥1 so `1/h` is inside the common parameter radius for h≥H.
   The common Taylor bound gives
   `|iteratedDeriv k (state_j(1/h)-id+Gtilde_j/h)| ≤ A/h²` for k≤2.
   There are finitely many registered indices, each at most the length `2*N+2`.
   In the input sequence to `outer_weight_c1_limit`, replace terms h<H by identity.
   This supplies its all-h smoothness hypothesis, and leaves the actual tail unchanged.
   The image is the nondegenerate positive interval `[χ(lower),χ(upper)]`, by the
   monotonicity, image and positivity assumptions. Apply that theorem to the registered
   fields: each raw weight approaches `exp(Gtilde_j(z)/z)` in value and derivative,
   with one error K/h after taking the maximum over the finite family.
4. Multiply the bounds by the absolute outer coefficients and sum. On I, χ' is continuous,
   so compactness bounds its absolute value by M≥0. The chain rule multiplies derivative
   errors under pullback by at most M. Thus both errors are bounded by C/h, where
   `C=(1+M)*(1+sum |d.outer i|)*K` is nonnegative; vanishing coefficients cause no issue.
   The coordinate inverse identities hold on open neighborhoods of I. Consequently the
   pulled-back limit and its ambient derivative equal the displayed S and its derivative,
   since `Gtilde_j(χ(x))/χ(x)=χ'(x)/χ(x)*G_j(x)` there.
5. Given ε>0 choose h₀≥H with C/h₀<ε, enlarging h₀ if needed. For h≥h₀ take e=C/h.
   This proves the same bound for values and derivatives at every point of I. No
   source-sampling hypothesis, root hypothesis or third-block return is used.
-/
theorem folding_raw_outer_approximation
    (d : FoldingBudget.Data) (N n bBudget m : ℕ) (_hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hI : lower < upper)
    (hwords : FoldingBudget.InputWords d (Icc lower upper) n bBudget)
    (hmono : StrictMonoOn (FoldingBudget.coordinate d m L) (Icc lower upper))
    (himage : FoldingBudget.coordinate d m L '' Icc lower upper =
      Icc (FoldingBudget.coordinate d m L lower) (FoldingBudget.coordinate d m L upper))
    (hcoordinate : ∀ x ∈ Icc lower upper,
      1 < FoldingBudget.coordinate d m L x ∧
      0 < deriv (FoldingBudget.coordinate d m L) x ∧
      ContDiffAt ℝ 2 (FoldingBudget.coordinate d m L) x) :
    let I := Icc lower upper
    let χ := FoldingBudget.coordinate d m L
    let S := fun x : ℝ ↦ ∑ i ∈ Finset.range (2 * N + 2),
      d.outer i * Real.exp (deriv χ x / χ x *
        (((FoldingBudget.steps d N).take (FoldingBudget.registration N i)).map
          (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval x)).sum)
    let C := fun (h i : ℕ) ↦
      FoldingBudget.state d N m L (h : ℝ)⁻¹ (FoldingBudget.registration N i)
    let Q := fun (h : ℕ) (z : ℝ) ↦ ∑ i ∈ Finset.range (2 * N + 2),
      d.outer i * Real.rpow (C h i z) (-(h : ℝ)) /
        (Real.rpow z (-(h : ℝ)) * deriv (C h i) z)
    ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      ∃ e : ℝ, 0 ≤ e ∧ e < ε ∧ ∀ x ∈ I,
        |Q h (χ x) - S x| ≤ e ∧
        |deriv (fun y ↦ Q h (χ y)) x - deriv S x| ≤ e := by
  classical
  intro I χ S C Q
  let χinv := FoldingBudget.coordinateInv d m L
  let J := χ '' I
  let G := fun j z ↦ deriv χ (χinv z) *
    (((FoldingBudget.steps d N).take j).map
      (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval (χinv z))).sum
  obtain ⟨H, hH, A, hA, hG, hC, hR⟩ :=
    folding_raw_taylor d N n bBudget m L lower upper hL hlower hI hwords
  change (∀ j ≤ 2 * N + 2, ∀ z ∈ J, ContDiffAt ℝ 2 (G j) z) at hG
  have hJ : J = Icc (χ lower) (χ upper) := himage
  have hapos : 0 < χ lower := lt_trans zero_lt_one
    (hcoordinate lower ⟨le_rfl, hI.le⟩).1
  have hab : χ lower < χ upper := hmono ⟨le_rfl, hI.le⟩ ⟨hI.le, le_rfl⟩ hI
  have hidx (i : ℕ) (hi : i < 2 * N + 2) :
      FoldingBudget.registration N i ≤ 2 * N + 2 := by
    unfold FoldingBudget.registration
    split_ifs <;> omega
  let Cbar := fun (i : Fin (2 * N + 2)) (h : ℕ) ↦ if H ≤ h then C h i else id
  have hCbar (i : Fin (2 * N + 2)) (h : ℕ) (_hh : 1 ≤ h)
      (z : ℝ) (hz : z ∈ Icc (χ lower) (χ upper)) : ContDiffAt ℝ 2 (Cbar i h) z := by
    dsimp only [Cbar]
    split_ifs with hh
    · exact hC h hh _ (hidx i i.isLt) z (show z ∈ J from hJ.symm ▸ hz)
    · exact contDiffAt_id
  have hRbar (h : ℕ) (hh : H ≤ h) (i : Fin (2 * N + 2)) (j : ℕ) (hj : j ≤ 2)
      (z : ℝ) (hz : z ∈ Icc (χ lower) (χ upper)) :
      |iteratedDeriv j (fun y ↦ Cbar i h y - y + G (FoldingBudget.registration N i) y /
        (h : ℝ)) z| ≤ A / (h : ℝ)^2 := by
    simpa only [Cbar, ite_eq_left hh] using
      hR h hh _ (hidx i i.isLt) j hj z (show z ∈ J from hJ.symm ▸ hz)
  obtain ⟨H₁, hHH₁, hH₁, K, hK, hbound, _⟩ := outer_weight_c1_limit
    (2 * N + 2) (χ lower) (χ upper) (fun i ↦ G (FoldingBudget.registration N i))
    Cbar hapos hab (fun i z hz ↦ hG _ (hidx i i.isLt) z (show z ∈ J from hJ.symm ▸ hz))
    hCbar A hA H hH hRbar
  let W := fun h i z ↦ Real.rpow (C h i z) (-(h : ℝ)) /
    (Real.rpow z (-(h : ℝ)) * deriv (C h i) z)
  let f := fun i z ↦ Real.exp (G (FoldingBudget.registration N i) z / z)
  have htail (h : ℕ) (hh : H₁ ≤ h) (i : ℕ) (hi : i < 2 * N + 2)
      (z : ℝ) (hz : z ∈ J) :
      (0 < C h i z ∧ 0 < deriv (C h i) z) ∧
      |W h i z - f i z| ≤ K / (h : ℝ) ∧
      |deriv (W h i) z - deriv (f i) z| ≤ K / (h : ℝ) := by
    have hb := hbound h hh ⟨i, hi⟩
    have hhz : z ∈ Icc (χ lower) (χ upper) := hJ ▸ hz
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Cbar, ite_eq_left (hHH₁.trans hh)] using hb.1 z hhz
    · simpa only [Cbar, ite_eq_left (hHH₁.trans hh), W, f] using (hb.2 z hhz).2.2.1
    · simpa only [Cbar, ite_eq_left (hHH₁.trans hh), W, f] using (hb.2 z hhz).2.2.2
  have hWdiff (h : ℕ) (hh : H₁ ≤ h) (i : ℕ) (hi : i < 2 * N + 2)
      (z : ℝ) (hz : z ∈ J) : DifferentiableAt ℝ (W h i) z := by
    have hcz := hC h (hHH₁.trans hh) _ (hidx i hi) z hz
    have hp := (htail h hh i hi z hz).1
    have hzpos : 0 < z := hapos.trans_le ((show z ∈ Icc (χ lower) (χ upper) from hJ ▸ hz).1)
    exact (hcz.differentiableAt (by norm_num)).rpow_const (Or.inl hp.1.ne') |>.div
      ((differentiableAt_id.rpow_const (Or.inl hzpos.ne')).mul
        ((hcz.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)))
      (mul_ne_zero (Real.rpow_pos_of_pos hzpos _).ne' hp.2.ne')
  have hfdiff (i : ℕ) (hi : i < 2 * N + 2) (z : ℝ) (hz : z ∈ J) :
      DifferentiableAt ℝ (f i) z :=
    (((hG _ (hidx i hi) z hz).differentiableAt (by norm_num)).div
      differentiableAt_id
      (hapos.trans_le ((show z ∈ Icc (χ lower) (χ upper) from hJ ▸ hz).1)).ne').exp
  have hχcont : ContinuousOn (deriv χ) I := fun x hx ↦
    ((hcoordinate x hx).2.2.derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hχcont
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hχM (x : ℝ) (hx : x ∈ I) : |deriv χ x| ≤ M := by
    have hbound : |deriv χ x| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ x hx
    exact hbound.trans (le_max_left _ _)
  obtain ⟨e, hIe, _, _, he, hei, _⟩ :=
    FoldingBudget.coordinate_chart d n bBudget m L lower upper hL hlower hI hwords
  have hfS (x : ℝ) (hx : x ∈ I) :
      (fun y ↦ ∑ i ∈ Finset.range (2 * N + 2), d.outer i * f i (χ y)) =ᶠ[nhds x] S := by
    filter_upwards [e.open_source.mem_nhds (hIe hx)] with y hy
    have hcancel : χinv (χ y) = y := by
      change FoldingBudget.coordinateInv d m L (FoldingBudget.coordinate d m L y) = y
      rw [← he, ← hei]
      exact e.left_inv hy
    dsimp only [S, f, G]
    rw [hcancel]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    ring
  have hQ (h : ℕ) : Q h = fun z ↦ ∑ i ∈ Finset.range (2 * N + 2), d.outer i * W h i z := by
    funext z
    simp only [Q, W, mul_div_assoc]
  let B := (1 + M) * (∑ i ∈ Finset.range (2 * N + 2), |d.outer i|) * K
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (by linarith) (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))) hK
  intro ε hε
  obtain ⟨H₂, hH₂⟩ := exists_nat_gt (B / ε)
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro h hh
  have hh₁ : H₁ ≤ h := (le_max_left _ _).trans hh
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have heps : B / (h : ℝ) < ε := by
    apply (div_lt_iff₀ hhpos).mpr
    have hh₂ : (H₂ : ℝ) ≤ h := by exact_mod_cast ((le_max_right H₁ H₂).trans hh)
    have := (div_lt_iff₀ hε).mp (hH₂.trans_le hh₂)
    nlinarith
  refine ⟨B / (h : ℝ), div_nonneg hB hhpos.le, heps, ?_⟩
  intro x hx
  have hxJ : χ x ∈ J := ⟨x, hx, rfl⟩
  have hb := c1_finite_sum_pullback_bound (2 * N + 2) d.outer (W h) f χ x
    (K / (h : ℝ)) M ((hcoordinate x hx).2.2.differentiableAt (by norm_num)) hM (hχM x hx)
    (fun i hi ↦ hWdiff h hh₁ i hi _ hxJ) (fun i hi ↦ hfdiff i hi _ hxJ)
    (fun i hi ↦ (htail h hh₁ i hi _ hxJ).2) (div_nonneg hK hhpos.le)
  dsimp only at hb
  rw [(hfS x hx).eq_of_nhds, (hfS x hx).deriv_eq] at hb
  simpa only [hQ, B, mul_div_assoc] using hb

end Hilbert16
