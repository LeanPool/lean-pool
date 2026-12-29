/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowRare.Events
import LeanPool.FPPFluctuations.Lattice.PowRare.Weight
import LeanPool.FPPFluctuations.Lattice.PowRare.Erasure
import LeanPool.FPPFluctuations.Lattice.PowRare.Integrals
import LeanPool.FPPFluctuations.Lattice.PowTest
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.ThmD
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Rare contacts and large movement charges, power.tex lines 234–248, 381–387 and 427. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

open scoped Classical in
private theorem pow_rare_union_tail (P : Measure (Config 1)) {A B C : Set (Config 1)}
    {Df Dc Dw rate df M d : ℝ} (hDf : 0 ≤ Df) (hDc : 0 ≤ Dc) (hDw : 0 ≤ Dw)
    (hrate : 0 ≤ rate) (hd : d ≤ df / (2 * M))
    (hfine : P A ≤ ENNReal.ofReal (18 * Df * Real.exp (-(df / (2 * M) * rate))))
    (hcoarse : P B ≤ ENNReal.ofReal (Dc * Real.exp (-(d * rate))))
    (hweight : P C ≤ ENNReal.ofReal (Dw * Real.exp (-(d * rate)))) :
    P ((A ∪ B) ∪ C) ≤ ENNReal.ofReal ((18 * Df + Dc + Dw) * Real.exp (-(d * rate))) := by
  have hfine' := hfine.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd hrate))) (by positivity)))
  refine (measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hfine' hcoarse)) hweight) |>.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

private theorem pow_rare_mass_widen {Jc B r a : ℝ} (hJc : 0 < Jc) (hB : 1 ≤ B)
    (hr : 1 < r) (ha : 0 < a) :
    let E := max B Jc
    Jc * Real.exp (Jc * (B * r) / Real.log (2 + B * r) ^ a) ≤
      E * Real.exp (E * (E * r) / Real.log r ^ a) := by
  intro E
  have hJE : Jc ≤ E := le_max_right _ _
  have hBE : B ≤ E := le_max_left _ _
  have hrad : r ≤ B * r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (zero_le_one.trans hr.le)
  have hlog : 0 < Real.log r := Real.log_pos hr
  have hlcomp : Real.log r ≤ Real.log (2 + B * r) :=
    Real.log_le_log (by positivity) (by linarith)
  have hnum : Jc * (B * r) ≤ E * (E * r) :=
    mul_le_mul hJE (mul_le_mul_of_nonneg_right hBE (zero_le_one.trans hr.le))
      (by positivity) (by linarith)
  have hdiv := (div_le_div_of_nonneg_left (show 0 ≤ Jc * (B * r) by positivity)
    (Real.rpow_pos_of_pos hlog a) (Real.rpow_le_rpow hlog.le hlcomp ha.le)).trans
      (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hlog.le a))
  exact mul_le_mul hJE (Real.exp_le_exp.mpr hdiv) (Real.exp_nonneg _) (by linarith)

private theorem pow_rare_sum_comparison {a b d l C U prefactor : ℝ} {J : ℕ}
    (hb : b = 4 * a / 10) (hUC : U ≤ C) (f : ℕ → ℝ≥0∞)
    (hbound : ∀ i, f i ≤ ENNReal.ofReal (prefactor *
      Real.exp (-(d / 2 * powRareRate b (2 ^ (J + i) : ℕ)))))
    (hsum : (∑' i, ENNReal.ofReal
      (prefactor * Real.exp (-(d / 2 * powRareRate b (2 ^ (J + i) : ℕ))))) ≤
      ENNReal.ofReal (U * Real.exp (-(d / 2 / 2 * powRareRate b l)))) :
    (∑' i, f i) ≤ ENNReal.ofReal (C * Real.exp (-(d / 2 / 2 * l / Real.log l ^ (4 * a / 10)))) := by
  refine (tsum_le_tsum hbound).trans (hsum.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [show d / 2 / 2 * powRareRate b l = d / 2 / 2 * l / Real.log l ^ (4 * a / 10) by
    simp only [hb, powRareRate, mul_div_assoc]]
  exact mul_le_mul_of_nonneg_right hUC (Real.exp_nonneg _)

private theorem pow_rare_contact_chart (P : Measure (Config 1)) (n : ℕ)
    (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) {h : ℝ} (hh₀ : 0 ≤ h)
    (Fail : Vertex 1 → Set (Config 1))
    (hchart : ∀ᵐ ω ∂P, ∀ (h lag : ℝ), 0 ≤ h → ∀ x : Vertex 1,
      corContact 0 n I₁ I₂ g₁ g₂ f h lag ω x ↔
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag h x) :
    (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
      (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag h x ∧ ω ∈ Fail x}) =
        powRareContactMass P n I₁ I₂ g₁ g₂ f h Fail := by
  apply lintegral_congr
  intro c
  apply tsum_congr
  intro x
  apply measure_congr
  filter_upwards [hchart] with ω hh
  exact and_congr (hh _ c hh₀ x).symm Iff.rfl

open scoped Classical in
private theorem pow_rare_weight_chart (P : Measure (Config 1)) (n m : ℕ)
    (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hchart : ∀ᵐ ω ∂P, ∀ (h lag : ℝ), 0 ≤ h → ∀ x : Vertex 1,
      corContact 0 n I₁ I₂ g₁ g₂ f h lag ω x ↔
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag h x) :
    (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
      if T < powMoveCharge n m x ω ∧
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
        ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) =
    (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1, if T < powMoveCharge n m x ω ∧
      corContact 0 n I₁ I₂ g₁ g₂ f (powMoveCharge n m x ω) lag ω x then
      ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) := by
  apply lintegral_congr
  intro c
  apply lintegral_congr_ae
  filter_upwards [hchart] with ω hh
  apply tsum_congr
  intro x
  by_cases h : T < powMoveCharge n m x ω
  · have ht : 0 ≤ powMoveCharge n m x ω :=
      hT.trans h.le
    exact if_congr (and_congr Iff.rfl (hh _ c ht x).symm) rfl rfl
  · simp only [h, false_and, ite_false]

private theorem pow_rare_failing_scale (μ : PtNorm 1) {n K J Kc : ℕ}
    {A a l L₀ M ε Bc lag h : ℝ} {I₁ I₂ : Finset ℤ} {g₁ g₂ f : ℤ → ℝ}
    {ω : Config 1} {x : Vertex 1} (hM : 1 ≤ M) (hMpos : 0 < M)
    (hbase' : ((2 ^ J : ℕ) : ℝ) ≤ 2 * (L₀ * l)) (hMdef : M = 2 * L₀)
    (hallow : h ≤ (2 ^ (J + 0) : ℕ))
    (hf : {j : ℕ | ¬ corCoarse μ 0 n ε Bc Kc ω x (2 ^ j)}.Finite)
    (hcont : corContact 0 n I₁ I₂ g₁ g₂ f h lag ω x)
    (hfail : ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω) :
    let r (i : ℕ) : ℕ := 2 ^ (J + i)
    ∃ i, corContact 0 n I₁ I₂ g₁ g₂ f (r i) lag ω x ∧
      corRegularAbove μ 0 n ε Bc Kc ω x (2 * r i) ∧
        ((ω ∈ powRareFineEvent μ n K (r i) A a l M x ∨
          corInStrip 0 0 n x ∧ ¬ corCoarse μ 0 n ε Bc Kc ω x (r i)) ∨
          (r i : ℝ) / 4 < powMoveCharge n 0 x ω) := by
  intro r
  have happly {j : ℕ} (hj : J ≤ j) : r (j - J) = 2 ^ j := by
    dsimp [r]
    rw [show J + (j - J) = j by omega]
  have hpow {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ i ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by decide) h
  obtain ⟨y, hy, hybad⟩ := hfail
  simp only [PowRegularFrom, not_forall] at hybad
  obtain ⟨s, ⟨j, rfl⟩, hls, htest⟩ := hybad
  let j₀ := max J j
  have hJj₀ : J ≤ j₀ := le_max_left _ _
  obtain ⟨k, hk, hreg, hkbad⟩ := powRare_promote_scale (j := j₀) hf
  have hJk := hJj₀.trans hk
  have hkr : (r 0 : ℝ) ≤ r (k - J) := by
    dsimp [r]
    exact_mod_cast hpow (Nat.le_add_right J (k - J))
  refine ⟨k - J, powRare_corContact_mono (hallow.trans hkr) hcont, ?_, ?_⟩
  · simpa only [mem_ofPred_eq, happly hJk] using hreg
  · rcases hkbad with rfl | hkbad
    · apply Or.inl (Or.inl ?_)
      have hsle : (2 : ℕ) ^ j ≤ r (j₀ - J) := by
        rw [happly hJj₀]
        exact hpow (le_max_right _ _)
      have hcomp : (r (j₀ - J) : ℝ) ≤ M * ((2 ^ j : ℕ) : ℝ) := by
        rw [happly hJj₀]
        by_cases h : J ≤ j
        · rw [show j₀ = j from max_eq_right h]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (2 ^ j))
        · rw [show j₀ = J from max_eq_left (by omega)]
          exact hbase'.trans (by
            rw [← mul_assoc, ← hMdef]
            exact mul_le_mul_of_nonneg_left hls hMpos.le)
      exact ⟨2 ^ j, hsle, hls, hcomp, y, hy, htest⟩
    · exact Or.inl (Or.inr ⟨hcont.1, by simpa only [happly hJk] using hkbad⟩)

private theorem pow_rare_weight_scale (μ : PtNorm 1) {n m K J Kc : ℕ}
    {A a l M ε Bc lag T : ℝ} {I₁ I₂ : Finset ℤ} {g₁ g₂ f : ℤ → ℝ}
    {ω : Config 1} {x : Vertex 1} (hcut : ((2 ^ (J + 0) : ℕ) : ℝ) ≤ T)
    (hf : {j : ℕ | ¬ corCoarse μ 0 n ε Bc Kc ω x (2 ^ j)}.Finite)
    (hweight : T < powMoveCharge n m x ω)
    (hcont : corContact 0 n I₁ I₂ g₁ g₂ f (powMoveCharge n m x ω) lag ω x) :
    let r (i : ℕ) : ℕ := 2 ^ (J + i)
    ∃ i, powMoveCharge n m x ω ≤ r i ∧ corContact 0 n I₁ I₂ g₁ g₂ f (r i) lag ω x ∧
      corRegularAbove μ 0 n ε Bc Kc ω x (2 * r i) ∧
        ((ω ∈ powRareFineEvent μ n K (r i) A a l M x ∨
          corInStrip 0 0 n x ∧ ¬ corCoarse μ 0 n ε Bc Kc ω x (r i)) ∨
          (r i : ℝ) / 4 < powMoveCharge n m x ω) := by
  intro r
  have happly {j : ℕ} (hj : J ≤ j) : r (j - J) = 2 ^ j := by
    dsimp [r]
    rw [show J + (j - J) = j by omega]
  have hpow {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ i ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by decide) h
  let t := powMoveCharge n m x ω
  have hr₀ : (1 : ℝ) ≤ r 0 := by
    exact_mod_cast (show 1 ≤ r 0 from Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  have ht : 1 ≤ t := hr₀.trans (hcut.trans hweight.le)
  obtain ⟨j, hj, hj'⟩ := powRare_exists_dyadic ht
  have hJj : J ≤ j := by
    by_contra! h
    have hh : ((2 ^ j : ℕ) : ℝ) ≤ r 0 := by
      simpa only [r, Nat.add_zero] using (show ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) by
        exact_mod_cast hpow h.le)
    exact (hcut.trans_lt hweight).not_ge (hj.trans hh)
  obtain ⟨k, hk, hreg, hkbad⟩ := powRare_promote_scale (j := j) hf
  have hJk := hJj.trans hk
  have htk : t ≤ r (k - J) := hj.trans (by rw [happly hJk]; exact_mod_cast hpow hk)
  refine ⟨k - J, htk, powRare_corContact_mono htk hcont, ?_, ?_⟩
  · simpa only [mem_ofPred_eq, happly hJk] using hreg
  · rcases hkbad with heq | hkbad
    · subst k
      apply Or.inr
      change (r (j - J) : ℝ) / 4 < t
      rw [happly hJj]
      linarith
    · exact Or.inl (Or.inr ⟨hcont.1, by simpa only [happly hJk] using hkbad⟩)

private theorem pow_rare_support_bounds {L C₀ l : ℝ} {m r : ℕ} (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀)
    (hl : 2 ≤ l) (hm : (m : ℝ) ≤ C₀ * l)
    (hr : (2 * L * (C₀ + 1) + C₀ + 4) * l ≤ (r : ℝ)) :
    L * (m + 1) ≤ (r : ℝ) / 2 ∧ m + 4 ≤ r := by
  have hh : (m : ℝ) + 1 ≤ (C₀ + 1) * l := by nlinarith only [hm, hl]
  have hl₀ : 0 ≤ l := by linarith
  have hmul := mul_le_mul_of_nonneg_left hh hL
  refine ⟨by nlinarith only [hmul, hr, mul_nonneg hC₀ hl₀, hl₀], ?_⟩
  have hpos : 0 ≤ 2 * L * (C₀ + 1) * l := by positivity
  exact_mod_cast (show (m : ℝ) + 4 ≤ r by nlinarith only [hr, hpos, hm, hl])

private theorem pow_rare_rate_le {b : ℝ} {r : ℕ} (hb : 0 ≤ b) (hlog : 1 ≤ Real.log (r : ℝ)) :
    powRareRate b r ≤ r :=
  div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow hlog hb)

open scoped Classical in
/-- The statement assumed as `h_cor_lintegral_erase_le` in `powRare_contact_uniform_of_inputs`. -/
private abbrev CorLintegralEraseLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
          ∀ K₀ K : ℕ, 2 ≤ K₀ → 1 ≤ K →
          ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ 1 ≤ r₀ ∧
            ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
            ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
              corOrderedOffers S T G H (corVertical μ k - κ) →
              (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
              ∀ (j : ℕ) (h : ℝ), let r := 2 ^ j
              r₀ ≤ r → 1 ≤ h → h ≤ r →
              ∀ (A : Vertex 1 → Set (Config 1)) (δ : ℝ≥0∞),
                (∀ p, MeasurableSet (A p)) →
                (∀ p, ∀ ω ω' : Config 1,
                  (∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ω' e) →
                  (ω ∈ A p ↔ ω' ∈ A p)) →
                (∀ p, P (A p) ≤ δ) →
                (∫⁻ c : ℝ, ∑' p : Vertex 1,
                  P {ω | corContact k N S T G H f h c ω p ∧
                    corRegularAbove μ k N ε C₀ K₀ ω p (2 * r) ∧ ω ∈ A p}) ≤
                  ENNReal.ofReal C * δ *
                    ((r : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * r))

open scoped Classical in
/-- The conclusion of `powRare_contact_uniform_of_inputs`. -/
private abbrev PowRareContactUniformOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ (K : ℕ) (A : ℝ), 2 ≤ K ∧ 0 < A ∧
    ∀ κ a : ℝ, 0 < κ → 0 < a →
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))) →
    ∀ C₀ : ℝ, 0 < C₀ → ∃ l₀ c C : ℝ, 2 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f → ∀ l : ℝ, l₀ ≤ l →
      (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧
        ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ C₀ * l →
        (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
          if C * l < powMoveCharge n m x ω ∧
            (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
            ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))))

open scoped Classical in
private theorem powRare_contact_uniform_of_inputs_core_hbadprob (P : Measure (Config (1 : ℕ)))
    (μ : PtNorm (1 : ℕ)) (K Rf : ℕ) (A df Df δ₀ : ℝ) (hdf : (0 : ℝ) < df) (hDf : (0 : ℝ) < Df)
    (hf : ∀ (r : ℕ), Rf ≤ r → ∀ (δ : ℝ), (↑r : ℝ) ^ (-1 / 10 : ℝ) ≤ δ → δ ≤ δ₀ → ∀ (n : ℕ), (2 :
        ℕ) ≤ n → ∀ (x : Vertex (1 : ℕ)), MeasurableSet {ω : Config (1 : ℕ) | ¬PowLocalTest μ n x r
        K A δ ω} ∧ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ¬PowLocalTest μ n x r K
        A δ ω} ≤ ENNReal.ofReal (Df * Real.exp (-(df * δ ^ (4 : ℕ) * (↑r : ℝ))))) (a : ℝ)
    (_ha : (0 : ℝ) < a) (ε Dc dc Bc : ℝ) (Kc Rc : ℕ) (hDc : (0 : ℝ) < Dc) (_hdc : (0 : ℝ) < dc)
    (hc : ∀ (k N : ℤ), |k| ≤ (1 : ℤ) → (2 : ℤ) ≤ N → ∀ (p : Vertex (1 : ℕ)), corInStrip k (0 : ℤ)
        N p → ∀ (r : ℕ), Rc ≤ r → MeasurableSet {ω : Config (1 : ℕ) | corCoarse μ k N ε Bc Kc ω p
        r} ∧ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ¬corCoarse μ k N ε Bc Kc ω p
        r} ≤ ENNReal.ofReal (Dc * Real.exp (-(dc * (↑r : ℝ))))) (L Dw dw : ℝ) (_hL : (1 : ℝ) ≤ L)
    (hDw : (0 : ℝ) < Dw) (_hdw : (0 : ℝ) < dw)
    (hw : ∀ (n m : ℕ) (x : Vertex (1 : ℕ)) (r : ℝ), L * ((↑m : ℝ) + (1 : ℝ)) ≤ r → (P : Set
        (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | r / (2 : ℝ) < powMoveCharge n m x ω} ≤
        ENNReal.ofReal (Dw * Real.exp (-(dw * r)))) (Re : ℕ) :
    let b : ℝ := (4 : ℝ) * a / (10 : ℝ)
    ∀ (_hb : (0 : ℝ) < b) (C₀ : ℝ) (_hC₀ : (0 : ℝ) < C₀),
    let L₀ : ℝ := (2 : ℝ) * L * (C₀ + (1 : ℝ)) + C₀ + (4 : ℝ)
    let M : ℝ := (2 : ℝ) * L₀
    ∀ (_hL₀ : (1 : ℝ) ≤ L₀) (_hMpos : (0 : ℝ) < M),
    let d : ℝ := min (df / ((2 : ℝ) * M)) (min dc (dw / (2 : ℝ)))
    ∀ (_hd : (0 : ℝ) < d),
    let D : ℝ := (18 : ℝ) * Df + Dc + Dw
    ∀ (Rδ : ℝ)
      (_hRδ : ∀ (b : ℝ), Rδ ≤ b → b ^ (-1 / 10 : ℝ) ≤ Real.log b ^ (-a / (10 : ℝ)) ∧ Real.log b ^
          (-a / (10 : ℝ)) ≤ δ₀) (Rp : ℝ)
      (_hRp : ∀ (b_1 : ℝ), Rp ≤ b_1 → b_1 ^ (1 : ℝ) ≤ Real.exp (df / ((2 : ℝ) * M) * powRareRate b
          b_1)) (Rl : ℝ) (_hRl : ∀ (b : ℝ), Rl ≤ b → (1 : ℝ) ≤ Real.log b) (Rb : ℕ) (Rs : ℝ),
    let Rn : ℕ := max (max Rf Rc) (max Re Rb)
    let l₀ : ℝ := max (2 : ℝ) (max (↑Rn : ℝ) (max Rδ (max Rp (max Rl Rs))))
    ∀ (n : ℕ) (_hn : (2 : ℕ) ≤ n) (l : ℝ) (_hl : l₀ ≤ l) (_hN : (2 : ℤ) ≤ (↑n : ℤ))
      (_hl₂ : (2 : ℝ) ≤ l) (_hlpos : (0 : ℝ) < l)
      (_hl' : max (↑Rn : ℝ) (max Rδ (max Rp (max Rl Rs))) ≤ l) (_hRn : (↑Rn : ℝ) ≤ l)
      (_hRδl : Rδ ≤ l) (_hRpl : Rp ≤ l) (_hRlRs : max Rl Rs ≤ l) (J : ℕ)
      (_hbase : L₀ * l ≤ (↑((2 : ℕ) ^ J) : ℝ)),
    let r : ℕ → ℕ := fun (i : ℕ) ↦ (2 : ℕ) ^ (J + i)
    ∀ (_hrbase : ∀ (i : ℕ), (↑((2 : ℕ) ^ J) : ℝ) ≤ (↑(r i) : ℝ))
      (_hrL : ∀ (i : ℕ), L₀ * l ≤ (↑(r i) : ℝ)) (_hrl : ∀ (i : ℕ), l ≤ (↑(r i) : ℝ))
      (_hnr : ∀ (i : ℕ), Rn ≤ r i)
      (_hsupport : ∀ (m i : ℕ), (↑m : ℝ) ≤ C₀ * l → L * ((↑m : ℝ) + (1 : ℝ)) ≤ (↑(r i) : ℝ) / (2 :
          ℝ) ∧ m + (4 : ℕ) ≤ r i) (_hrate : ∀ (i : ℕ), powRareRate b (↑(r i) : ℝ) ≤ (↑(r i) : ℝ)),
    let Fine : ℕ → Vertex (1 : ℕ) → Set (Config (1 : ℕ)) := fun (i : ℕ) ↦ powRareFineEvent μ n K
        (r i) A a l M
    let Bad : ℕ → ℕ → Vertex (1 : ℕ) → Set (Config (1 : ℕ)) := fun (m i : ℕ) (x : Vertex (1 : ℕ))
        ↦ Fine i x ∪ {ω : Config (1 : ℕ) | corInStrip (0 : ℤ) (0 : ℤ) (↑n : ℤ) x ∧ ¬corCoarse μ (0
        : ℤ) (↑n : ℤ) ε Bc Kc ω x (r i)} ∪ {ω : Config (1 : ℕ) | (↑(r i) : ℝ) / (4 : ℝ) <
        powMoveCharge n m x ω}
    ∀
      (_hrescale : ∀ (i : ℕ) {e : ℝ}, d ≤ e → Real.exp (-(e * (↑(r i) : ℝ))) ≤ Real.exp (-(d *
          powRareRate b (↑(r i) : ℝ)))) (m : ℕ) (_hm : (↑m : ℝ) ≤ C₀ * l) (i : ℕ)
      (x : Vertex (1 : ℕ)),
    (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (Bad m i x) ≤ ENNReal.ofReal (D * Real.exp (-(d *
        powRareRate b (↑(r i) : ℝ)))) := by
  intro b hb C₀ hC₀ L₀ M hL₀ hMpos d hd D Rδ hRδ Rp hRp Rl hRl Rb Rs Rn l₀ n hn l hl hN hl₂ hlpos
    hl' hRn hRδl hRpl hRlRs J hbase r hrbase hrL hrl hnr hsupport hrate Fine Bad hrescale m hm i x
  have hpoly : (r i : ℝ) ≤ Real.exp (df / (2 * M) * powRareRate b (r i)) := by
    simpa only [Real.rpow_one] using hRp (r i) (hRpl.trans (hrl i))
  have hfine := powRareFineEvent_measure (P := P) (μ := μ) (n := n) (K := K) (A := A) (a := a)
    hl₂ (hrl i) hMpos hb.le hdf hDf hpoly (fun s hs y => by
      have hδ := hRδ s (hRδl.trans hs)
      have hRf : Rf ≤ s := by
        exact_mod_cast ((show (Rf : ℝ) ≤ (Rn : ℝ) by
          exact_mod_cast ((le_max_left Rf Rc).trans (le_max_left _ _))).trans (hRn.trans hs))
      have hh := (hf s hRf (powDelta a s) hδ.1 hδ.2 n hn y).2
      rw [show df * powDelta a s ^ 4 * (s : ℝ) = df * powRareRate b s by
        rw [mul_assoc, powDelta, powRare_delta_four (show 1 < (s : ℝ) by linarith)]] at hh
      simpa only [mul_assoc] using hh) x
  have hcoarse : P {ω | corInStrip 0 0 n x ∧ ¬corCoarse μ 0 n ε Bc Kc ω x (r i)} ≤
      ENNReal.ofReal (Dc * Real.exp (-(d * powRareRate b (r i)))) := by
    by_cases hx : corInStrip 0 0 n x
    · simp only [hx, true_and]
      exact ((hc 0 n (by norm_num) hN x hx (r i)
        (((le_max_right Rf Rc).trans (le_max_left _ _)).trans (hnr i))).2).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (hrescale i ((min_le_right _ _).trans (min_le_left _ _))) hDc.le))
    · simp [hx]
  have hweight : P {ω | (r i : ℝ) / 4 < powMoveCharge n m x ω} ≤
      ENNReal.ofReal (Dw * Real.exp (-(d * powRareRate b (r i)))) := by
    have hh := hw n m x ((r i : ℝ) / 2) (hsupport m i hm).1
    rw [show (r i : ℝ) / 2 / 2 = (r i : ℝ) / 4 by ring,
      show dw * ((r i : ℝ) / 2) = dw / 2 * (r i : ℝ) by ring] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hrescale i ((min_le_right _ _).trans (min_le_right _ _))) hDw.le))
  exact pow_rare_union_tail P hDf.le hDc.le hDw.le
    (powRareRate_nonneg _ (by have := hrl i; linarith)) (min_le_left _ _) hfine hcoarse hweight

open scoped Classical in
/-- The proof of `powRare_contact_uniform_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem powRare_contact_uniform_of_inputs_core
    (h_cor_lintegral_erase_le : CorLintegralEraseLeInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    PowRareContactUniformOfInputsConclusion P μ := by
  unfold PowRareContactUniformOfInputsConclusion
  obtain ⟨K, Rf, A, df, Df, δ₀, hK, _, hA, hdf, hDf, hδ₀, _, hf, _⟩ :=
    pow_measure_localTest_fail_of_exp F hexp ⟨hexp, hzero⟩ P hP μ hμ
  refine ⟨K, A, hK, hA, ?_⟩
  intro κ a hκ ha hcontact
  obtain ⟨ε, hε, herase⟩ := h_cor_lintegral_erase_le F hexp hzero P hP μ hμ κ hκ
  obtain ⟨Dc, dc, Bc, Kc, Rc, hDc, hdc, hBc, hKc, _, hc⟩ :=
    corCoarse_measure_compl_le F hexp hzero P hP μ hμ ε hε
  obtain ⟨L, Dw, dw, hL, hDw, hdw, hw⟩ := powRare_measure_moveCharge F hexp P hP
  obtain ⟨Jc, hJc, hcontact⟩ := hcontact
  let W := max Kc (K + 1)
  have hW : 1 ≤ W := (show 1 ≤ K + 1 by omega).trans (le_max_right _ _)
  obtain ⟨B, Re, hB, _, herase⟩ := herase ε Bc hε le_rfl hBc Kc W hKc hW
  let b := 4 * a / 10
  have hb : 0 < b := by dsimp [b]; positivity
  have hba : b < a := by dsimp [b]; linarith
  let E := max B Jc
  have hE : 1 ≤ E := hB.trans (le_max_left _ _)
  intro C₀ hC₀
  let L₀ := 2 * L * (C₀ + 1) + C₀ + 4
  let M := 2 * L₀
  have hL₀ : 1 ≤ L₀ := by
    dsimp [L₀]
    have hL' : 0 ≤ L := by linarith
    nlinarith only [hL, hC₀, mul_nonneg hL' hC₀.le]
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMpos : 0 < M := by linarith
  let d := min (df / (2 * M)) (min dc (dw / 2))
  have hd : 0 < d := lt_min (by positivity) (lt_min hdc (by positivity))
  let D := 18 * Df + Dc + Dw
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨Rδ, hRδ⟩ := eventually_atTop.mp (powRare_eventually_delta a δ₀ ha hδ₀)
  obtain ⟨Rp, hRp⟩ := eventually_atTop.mp
    (powRare_eventually_poly_le_exp b (df / (2 * M)) 1 (by positivity))
  obtain ⟨Rl, hRl⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  obtain ⟨Rb, hRb⟩ := eventually_atTop.mp
    (powRare_eventually_erasure_bound hba hd hD hE hB)
  obtain ⟨U, Rs, hU, hsum⟩ := powRare_dyadic_sum hb (show 0 < d / 2 by positivity)
    (show 0 < B * D * (1 + E) by positivity)
  let Rn := max (max Rf Rc) (max Re Rb)
  let l₀ := max 2 (max (Rn : ℝ) (max Rδ (max Rp (max Rl Rs))))
  let C := max U M
  refine ⟨l₀, d / 2 / 2, C, le_max_left .., by positivity, hU.trans_le (le_max_left ..), ?_⟩
  intro n hn I₁ I₂ g₁ g₂ f ho l hl
  have hN : 2 ≤ (n : ℤ) := by exact_mod_cast hn
  obtain ⟨hI₁, hI₂, hord, hterm⟩ := powRare_orderedOffers ho
  have hchart := ae_corContact_zero_chart_iff F hexp hzero P hP μ hμ κ hκ
    (powCompetition n I₁ I₂ g₁ g₂ f) hN hI₁ hI₂ hterm
  change ∀ᵐ ω ∂P, ∀ h c : ℝ, 0 ≤ h → ∀ x : Vertex 1,
    corContact 0 n I₁ I₂ g₁ g₂ f h c ω x ↔
      (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω c h x at hchart
  have hl₂ : 2 ≤ l := (le_max_left ..).trans hl
  have hlpos : 0 < l := by linarith
  have hl' : max (Rn : ℝ) (max Rδ (max Rp (max Rl Rs))) ≤ l :=
    (le_max_right ..).trans hl
  have hRn : (Rn : ℝ) ≤ l := (le_max_left ..).trans hl'
  have hRδl : Rδ ≤ l := (le_max_left ..).trans ((le_max_right ..).trans hl')
  have hRpl : Rp ≤ l := (le_max_left ..).trans (le_max_right _ _ |>.trans
    (le_max_right _ _ |>.trans hl'))
  have hRlRs : max Rl Rs ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hl'))
  have hL₀l : 1 ≤ L₀ * l := by nlinarith only [hL₀, hl₂, mul_nonneg (sub_nonneg.mpr hL₀) hlpos.le]
  obtain ⟨J, hbase, hbase'⟩ := powRare_exists_dyadic hL₀l
  let r (i : ℕ) : ℕ := 2 ^ (J + i)
  have hrbase (i : ℕ) : ((2 ^ J : ℕ) : ℝ) ≤ r i := by
    dsimp [r]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_right J i))
  have hrL (i : ℕ) : L₀ * l ≤ r i := hbase.trans (hrbase i)
  have hrl (i : ℕ) : l ≤ r i :=
    (by nlinarith only [hL₀, hlpos, mul_nonneg (sub_nonneg.mpr hL₀) hlpos.le] : l ≤ L₀ * l).trans
      (hrL i)
  have hr₂ (i : ℕ) : 2 ≤ r i := by exact_mod_cast (hl₂.trans (hrl i))
  have hnr (i : ℕ) : Rn ≤ r i := by exact_mod_cast (hRn.trans (hrl i))
  have hsupport (m i : ℕ) (hm : (m : ℝ) ≤ C₀ * l) :=
    pow_rare_support_bounds (show 0 ≤ L by linarith) hC₀.le hl₂ hm (hrL i)
  have hrate (i : ℕ) : powRareRate b (r i) ≤ r i :=
    pow_rare_rate_le hb.le (hRl (r i) (((le_max_left _ _).trans hRlRs).trans (hrl i)))
  have hfinite := powRare_ae_coarse_finite hDc hdc
    (fun x hx r hr => (hc 0 n (by norm_num) hN x hx r hr).2)
  let Fine (i : ℕ) := powRareFineEvent μ n K (r i) A a l M
  let Bad (m i : ℕ) (x : Vertex 1) : Set (Config 1) :=
    (Fine i x ∪ {ω | corInStrip 0 0 n x ∧ ¬corCoarse μ 0 n ε Bc Kc ω x (r i)}) ∪
      {ω | (r i : ℝ) / 4 < powMoveCharge n m x ω}
  let Good (m i : ℕ) (x : Vertex 1) : Set (Config 1) :=
    {ω | corRegularAbove μ 0 n ε Bc Kc ω x (2 * r i)} ∩ Bad m i x
  have hbadmeas (m i : ℕ) (x : Vertex 1) : MeasurableSet (Bad m i x) :=
    ((powRareFineEvent_measurable ..).union (measurable_const.setOf.inter
      (measurableSet_corCoarse μ 0 n ε Bc Kc x (r i)).compl)).union
        (measurableSet_lt measurable_const (powRare_measurable_moveCharge n m x))
  have hgoodmeas (m i : ℕ) (x : Vertex 1) : MeasurableSet (Good m i x) :=
    (measurableSet_corRegularAbove ..).inter (hbadmeas m i x)
  have hbadcongr (m : ℕ) (hm : (m : ℝ) ≤ C₀ * l) (i : ℕ) (x : Vertex 1) (ω ξ : Config 1)
      (he : ∀ e ∈ corInternalEdges (corBox 0 x (W * r i)), ω e = ξ e) :
      ω ∈ Bad m i x ↔ ξ ∈ Bad m i x := by
    have restrict {s : ℕ} (hs : s ≤ W * r i) (e : Edge 1)
        (he' : e ∈ corInternalEdges (corBox 0 x s)) : ω e = ξ e :=
      he e fun z hz => corCoarse_box_mono hs (he' z hz)
    have hF := powRareFineEvent_congr (μ := μ) (n := n) (K := K) (A := A) (a := a)
      (l := l) (M := M) (hr₂ i) (restrict (Nat.mul_le_mul_right _ (le_max_right _ _)))
    have hC := corCoarse_congr (μ := μ) (ε := ε) (C := Bc) (N := (n : ℤ))
      (restrict (Nat.mul_le_mul_right _ (le_max_left _ _)))
    have hWr : r i ≤ W * r i := by
      simpa only [one_mul] using Nat.mul_le_mul_right (r i) hW
    have hweight := powRare_moveCharge_congr (n := n) (restrict ((hsupport m i hm).2.trans hWr))
    simp only [Bad, Fine, mem_union, mem_ofPred_eq, hF, hC, hweight]
  have hrescale (i : ℕ) {e : ℝ} (he : d ≤ e) :
      Real.exp (-(e * (r i : ℝ))) ≤ Real.exp (-(d * powRareRate b (r i))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul he (hrate i)
      (powRareRate_nonneg _ (by have := hrl i; linarith)) (by linarith))
  have hbadprob (m : ℕ) (hm : (m : ℝ) ≤ C₀ * l) (i : ℕ) (x : Vertex 1) :
      P (Bad m i x) ≤ ENNReal.ofReal (D * Real.exp (-(d * powRareRate b (r i)))) := by
    exact powRare_contact_uniform_of_inputs_core_hbadprob P μ K Rf A df Df δ₀ hdf hDf hf a ha ε Dc
      dc Bc Kc Rc hDc hdc hc L Dw dw hL hDw hdw hw Re hb C₀ hC₀ hL₀ hMpos hd Rδ hRδ Rp hRp Rl hRl
      Rb Rs n hn l hl hN hl₂ hlpos hl' hRn hRδl hRpl hRlRs J hbase hrbase hrL hrl hnr hsupport
      hrate hrescale m hm i x
  have hm₀ (i : ℕ) : 1 ≤ B * (r i : ℝ) := by
    have hi : (1 : ℝ) ≤ r i := by have := hrl i; linarith
    nlinarith only [hB, hi, mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hi)]
  have hmass (i : ℕ) :
      corContactMass P 0 n I₁ I₂ g₁ g₂ f (B * r i) ≤
        ENNReal.ofReal (E * Real.exp (E * (E * (r i : ℝ)) / Real.log (r i : ℝ) ^ a)) := by
    have heq := corContactMass_zero_chart_eq F hexp hzero P hP μ hμ κ hκ
      (powCompetition n I₁ I₂ g₁ g₂ f) hN hI₁ hI₂ hterm (B * r i) (by linarith only [hm₀ i])
    change corContactMass P 0 n I₁ I₂ g₁ g₂ f (B * r i) =
      (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P (B * r i) at heq
    rw [heq]
    refine (hcontact n hn I₁ I₂ g₁ g₂ f ho _ (hm₀ i)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact pow_rare_mass_widen hJc hB (by have := hrl i; linarith) ha
  have hseries (m : ℕ) (hm : (m : ℝ) ≤ C₀ * l) :
      (∑' i, (r i : ℝ≥0∞) * powRareContactMass P n I₁ I₂ g₁ g₂ f (r i) (Good m i)) ≤
        ENNReal.ofReal (C * Real.exp (-(d / 2 / 2 * l / Real.log l ^ (4 * a / 10)))) := by
    refine pow_rare_sum_comparison (J := J) rfl (le_max_left U M) _ ?_
      (hsum l ((le_max_right _ _).trans hRlRs) hl₂ J
        (hrl 0 |>.trans_eq (by simp only [r, Nat.add_zero])))
    intro i
    have h := herase 0 n (by norm_num) hN I₁ I₂ g₁ g₂ f hord hterm (J + i) (r i)
      (((le_max_left Re Rb).trans (le_max_right _ _)).trans (hnr i))
      (by have := hrl i; linarith) le_rfl (Bad m i)
      (ENNReal.ofReal (D * Real.exp (-(d * powRareRate b (r i)))))
      (hbadmeas m i) (hbadcongr m hm i) (hbadprob m hm i)
    exact (mul_le_mul_right h _).trans
      (hRb (r i) (((le_max_right Re Rb).trans (le_max_right _ _)).trans (hnr i)) _ (hmass i))
  constructor
  · have hh₀ : 0 ≤ C₀ * l := by positivity
    have hallow : C₀ * l ≤ (r 0 : ℝ) := by
      have hh := hrL 0
      have hpos : 0 ≤ 2 * L * (C₀ + 1) * l := by positivity
      dsimp [L₀] at hh
      nlinarith only [hh, hpos, hlpos]
    let Fail (x : Vertex 1) : Set (Config 1) :=
      {ω | ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}
    have hrewrite := pow_rare_contact_chart P n I₁ I₂ g₁ g₂ f hh₀ Fail hchart
    change (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
      (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧ ω ∈ Fail x}) ≤ _
    rw [hrewrite]
    refine (powRare_contact_le_series P n I₁ I₂ g₁ g₂ f (C₀ * l) Fail r (Good 0)
      (hgoodmeas 0) (fun i => (by decide : 1 ≤ 2).trans (hr₂ i)) ?_).trans (hseries 0 (by simpa
        using hh₀))
    filter_upwards [hfinite] with ω hw c x hcont hfail
    exact pow_rare_failing_scale μ hM hMpos hbase' rfl hallow (hw x hcont.1) hcont hfail
  · intro m _hm₁ hm
    have hcut : (r 0 : ℝ) ≤ C * l := by
      have hbase'' : (r 0 : ℝ) ≤ M * l := by
        simpa only [r, Nat.add_zero, M, mul_assoc] using hbase'
      exact hbase''.trans (mul_le_mul_of_nonneg_right (le_max_right U M) hlpos.le)
    have hrewrite := pow_rare_weight_chart P n m I₁ I₂ g₁ g₂ f
      (show 0 ≤ C * l by positivity) hchart
    rw [hrewrite]
    refine (powRare_weight_le_series P n I₁ I₂ g₁ g₂ f (C * l) (powMoveCharge n m) r
      (Good m) (hgoodmeas m) ?_).trans (hseries m hm)
    filter_upwards [hfinite] with ω hw c x hweight hcont
    exact pow_rare_weight_scale μ hcut (hw x hcont.1) hweight hcont

open scoped Classical in
/-- The rare-contact localization parameters are uniform in the curvature and contact bounds. -/
theorem powRare_contact_uniform_of_inputs
    (h_cor_lintegral_erase_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
          ∀ K₀ K : ℕ, 2 ≤ K₀ → 1 ≤ K →
          ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ 1 ≤ r₀ ∧
            ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
            ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
              corOrderedOffers S T G H (corVertical μ k - κ) →
              (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
              ∀ (j : ℕ) (h : ℝ), let r := 2 ^ j
              r₀ ≤ r → 1 ≤ h → h ≤ r →
              ∀ (A : Vertex 1 → Set (Config 1)) (δ : ℝ≥0∞),
                (∀ p, MeasurableSet (A p)) →
                (∀ p, ∀ ω ω' : Config 1,
                  (∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ω' e) →
                  (ω ∈ A p ↔ ω' ∈ A p)) →
                (∀ p, P (A p) ≤ δ) →
                (∫⁻ c : ℝ, ∑' p : Vertex 1,
                  P {ω | corContact k N S T G H f h c ω p ∧
                    corRegularAbove μ k N ε C₀ K₀ ω p (2 * r) ∧ ω ∈ A p}) ≤
                  ENNReal.ofReal C * δ *
                    ((r : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * r)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (K : ℕ) (A : ℝ), 2 ≤ K ∧ 0 < A ∧
    ∀ κ a : ℝ, 0 < κ → 0 < a →
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))) →
    ∀ C₀ : ℝ, 0 < C₀ → ∃ l₀ c C : ℝ, 2 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f → ∀ l : ℝ, l₀ ≤ l →
      (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧
        ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ C₀ * l →
        (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
          if C * l < powMoveCharge n m x ω ∧
            (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
            ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10))))) :=
  powRare_contact_uniform_of_inputs_core h_cor_lintegral_erase_le F hexp hzero P hP μ hμ

open scoped Classical in
/-- The rare-contact bounds conditional on the published corridor erasure estimate. -/
theorem pow_rare_contact_of_contactBound_of_inputs
    (h_cor_lintegral_erase_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
          ∀ K₀ K : ℕ, 2 ≤ K₀ → 1 ≤ K →
          ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ 1 ≤ r₀ ∧
            ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
            ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
              corOrderedOffers S T G H (corVertical μ k - κ) →
              (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
              ∀ (j : ℕ) (h : ℝ), let r := 2 ^ j
              r₀ ≤ r → 1 ≤ h → h ≤ r →
              ∀ (A : Vertex 1 → Set (Config 1)) (δ : ℝ≥0∞),
                (∀ p, MeasurableSet (A p)) →
                (∀ p, ∀ ω ω' : Config 1,
                  (∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ω' e) →
                  (ω ∈ A p ↔ ω' ∈ A p)) →
                (∀ p, P (A p) ≤ δ) →
                (∫⁻ c : ℝ, ∑' p : Vertex 1,
                  P {ω | corContact k N S T G H f h c ω p ∧
                    corRegularAbove μ k N ε C₀ K₀ ω p (2 * r) ∧ ω ∈ A p}) ≤
                  ENNReal.ofReal C * δ *
                    ((r : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * r)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))) :
    ∃ (K : ℕ) (A : ℝ), 2 ≤ K ∧ 0 < A ∧
    ∀ C₀ : ℝ, 0 < C₀ → ∃ l₀ c C : ℝ, 2 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f → ∀ l : ℝ, l₀ ≤ l →
      (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧
        ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ C₀ * l →
        (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
          if C * l < powMoveCharge n m x ω ∧
            (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
            ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10))))) := by
  obtain ⟨K, A, hK, hA, hmain⟩ :=
    powRare_contact_uniform_of_inputs h_cor_lintegral_erase_le F hexp hzero P hP μ hμ
  exact ⟨K, A, hK, hA, hmain κ a hκ ha hcontact⟩

end FPPLattice
