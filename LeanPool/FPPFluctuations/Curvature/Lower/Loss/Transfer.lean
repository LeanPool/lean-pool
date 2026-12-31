/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Rare
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Constant
import LeanPool.FPPFluctuations.Curvature.Lower.Loss.Pointwise
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Cutoffs
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Integral
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Measurable
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Moment
import LeanPool.FPPFluctuations.Lattice.Crude.ContactIntegral
import LeanPool.FPPFluctuations.Lattice.Crude.ContactRoute
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Integrated transfer expense for the growing and constant movement schedules (pl:1399–1419). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem loss_start_card_le {I : Finset ℤ} {n : ℕ}
    (hI : ∀ i ∈ I, |(i : ℝ)| ≤ n) : I.card ≤ 2 * n + 1 := by
  classical
  have hsub : I ⊆ Finset.Icc (-(n : ℤ)) n := by
    intro i hi
    have hh : |i| ≤ (n : ℤ) := by exact_mod_cast hI i hi
    exact Finset.mem_Icc.mpr (abs_le.mp hh)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  omega

private theorem loss_exceptional_arithmetic (R D S : ℝ) (hS : 0 ≤ S) (hR : 0 < R) (hD : 0 < D)
    {r h : ℝ} (hr : 2 ≤ r) (hh : 1 ≤ h) (hhD : h ≤ D * r) :
    (2 * R * (r + 4) + 3) ^ 2 * (1 + h) ^ 2 * (6 * h) * (2 * S * r + 1) ≤
      ((6 * R + 3) ^ 2 * (1 + D) ^ 2 * (6 * D * (2 * S + 1))) * r ^ 6 := by
  have h₁ : 2 * R * (r + 4) + 3 ≤ (6 * R + 3) * r := by
    nlinarith only [hr, mul_le_mul_of_nonneg_left (show r + 4 ≤ 3 * r by linarith) hR.le]
  have h₂ : 1 + h ≤ (1 + D) * r := by nlinarith only [hr, hhD]
  have h₃ : 2 * S * r + 1 ≤ (2 * S + 1) * r := by linarith only [hr]
  calc
    _ ≤ ((6 * R + 3) * r) ^ 2 * ((1 + D) * r) ^ 2 * (6 * (D * r)) * ((2 * S + 1) * r) := by gcongr
    _ = _ := by ring

/-- The lag band and the fourth moment of the radius in pl:1367–1370 and pl:1417–1418
control the restricted contact mass. The first-family start set has at most `2 * S * n + 1`
elements when the starting heights are bounded by `S * n`. -/
private theorem loss_exists_exceptional_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ D : ℝ) (S : ℕ) (hκ : 0 < κ) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ), PowOrderedOffers μ κ I J g₁ g₂ f →
      (∀ i ∈ I, |(i : ℝ)| ≤ S * n) →
      ∀ h : ℝ, 1 ≤ h → h ≤ D * n →
      ∀ E : Set (Config 1), MeasurableSet E → P E ≤ ENNReal.ofReal ((n : ℝ) ^ (-20 : ℝ)) →
      powTransferRestrictedMass P (powCompetition n I J g₁ g₂ f) h (fun _ => E) ≤
        ENNReal.ofReal (B * (n : ℝ) ^ (-4 : ℝ)) := by
  classical
  have hS : 0 ≤ (S : ℝ) := Nat.cast_nonneg _
  obtain ⟨R, c, hR, hc, hrad⟩ := crude_exists_radius F hexp hzero P hP μ hμ κ hκ
  obtain ⟨M, hM, hmom⟩ := powTransfer_exists_restricted_second_moment R c hR hc
  let B := ((6 * R + 3) ^ 2 * (1 + D) ^ 2 * (6 * D * (2 * S + 1))) * M
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro n hn I J g₁ g₂ f hord hbounded h hh hhD E hE hPE
  let K := powCompetition n I J g₁ g₂ f
  have hKN : 2 ≤ K.N := by
    change (2 : ℤ) ≤ n
    exact_mod_cast hn
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith only [hn₂]
  have hh₀ := zero_le_one.trans hh
  have hIJ : I.Nonempty ∧ J.Nonempty := by
    rcases hord.2 with ⟨i, j, _, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, _, _, _⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩
    · exact ⟨⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩, ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩⟩
  let A := (2 * R * ((n : ℝ) + 4) + 3) ^ 2 * (1 + h) ^ 2 * (6 * h)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  choose Y hYm hYone hYtail _ hYae using
    fun i : ℤ => hrad K.N hKN (vtx 0 i) (crude_inStrip_vtx_left (by omega) i)
  have hAll := ae_all_iff.mpr hYae
  have hg := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    hzero P hP
  have ht := ae_exists_termCost_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ
  have hfw := ae_exists_famMin_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ
  have hlags : ∀ᵐ ω ∂P, (∑' p, volume {lag : ℝ | K.IsContact ω lag h p}) ≤
      ∑ i ∈ I, ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2) := by
    filter_upwards [hAll, hg, ht, hfw] with ω hrω hgω htω hfwω
    obtain ⟨_, _, _, _, _, _, h₁⟩ := hfwω K.N hKN I hIJ.1 g₁ f hord.1
    obtain ⟨_, _, _, _, _, _, h₂⟩ := hfwω K.N hKN J hIJ.2 g₂ f hord.1
    let B₀ (i : ℤ) := stripCompareBox (vtx 0 i) ⌈R * ((n : ℝ) + 3 * h + Y i ω)⌉₊
    have hcover (lag : ℝ) (p : Vertex 1) (hp : K.IsContact ω lag h p) : p ∈ I.biUnion B₀ := by
      obtain ⟨i, hi, j, γ, hs, hpγ, hnear⟩ := K.crude_contact_route hKN ω hh₀ hp
        (fun u v hu hv => hgω 0 K.N (by simpa using hKN) u v hu hv)
        (htω K.N hKN f hord.1)
      have hbound := ((hrω i f hord.1).2.2 (3 * h) (by linarith) j γ hs hnear).2 p hpγ
      have hhbound : ‖point p - point (vtx 0 i)‖ ≤ R * ((n : ℝ) + 3 * h + Y i ω) := by
        simpa only [K, powCompetition, Int.cast_natCast] using hbound
      exact Finset.mem_biUnion.mpr ⟨i, hi, stripCompare_mem_box (hhbound.trans (Nat.le_ceil _))⟩
    refine (K.crude_lag_count_le ω hh₀ h₁ h₂ _ hcover).trans ?_
    have hcards : ((I.biUnion B₀).card : ℝ≥0∞) ≤ ∑ i ∈ I, ((B₀ i).card : ℝ≥0∞) := by
      exact_mod_cast (Finset.card_biUnion_le : (I.biUnion B₀).card ≤ ∑ i ∈ I, (B₀ i).card)
    refine (mul_le_mul_left hcards _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcard := crude_card_radius_box_le (vtx 0 i) hR.le hn₀.le hh₀ (hYone i ω)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((2 * R * ((n : ℝ) + 4) + 3) ^ 2 * (1 + h) ^ 2 * Y i ω ^ 2) * (6 * h) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by dsimp [A]; ring
  rw [powTransfer_restrictedMass_eq P _ h E hE]
  refine (lintegral_mono_ae (ae_mono (Measure.restrict_le_self) hlags)).trans ?_
  have hmeas (i : ℤ) : Measurable (fun ω => ENNReal.ofReal (Y i ω ^ 2)) :=
    (hYm i |>.pow_const 2).ennreal_ofReal
  rw [lintegral_finsetSum (f := fun i ω => ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2))
    _ (fun i _ => measurable_const.mul (hmeas i))]
  simp_rw [lintegral_const_mul _ (hmeas _)]
  have hEpow : (P E) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((n : ℝ) ^ (-10 : ℝ)) := by
    have hh' := ENNReal.rpow_le_rpow hPE (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hn₀.le _) (by norm_num),
      ← Real.rpow_mul hn₀.le, show (-20 : ℝ) * (1 / 2) = -10 by norm_num] at hh'
    exact hh'
  refine (Finset.sum_le_sum fun i (_ : i ∈ I) => mul_le_mul_right
    ((hmom P (hYm i) (fun ω => zero_le_one.trans (hYone i ω)) (hYtail i) E hE).trans
      (mul_le_mul_right hEpow _)) _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hbounded' (i : ℤ) (hi : i ∈ I) : |(i : ℝ)| ≤ ((S * n : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul] using hbounded i hi
  have hcard : (I.card : ℝ) ≤ 2 * (S : ℝ) * (n : ℝ) + 1 := by
    have hc' : (I.card : ℝ) ≤ 2 * ((S * n : ℕ) : ℝ) + 1 := by
      exact_mod_cast loss_start_card_le hbounded'
    simpa only [Nat.cast_mul, mul_assoc] using hc'
  calc
    _ ≤ (2 * (S : ℝ) * (n : ℝ) + 1) * (A * (M * (n : ℝ) ^ (-10 : ℝ))) := by gcongr
    _ = (A * (2 * (S : ℝ) * (n : ℝ) + 1)) * M * (n : ℝ) ^ (-10 : ℝ) := by ring
    _ ≤ (((6 * R + 3) ^ 2 * (1 + D) ^ 2 * (6 * D * (2 * S + 1))) * (n : ℝ) ^ 6) *
        M * (n : ℝ) ^ (-10 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (loss_exceptional_arithmetic R D S hS hR hD hn₂ hh hhD) hM.le)
        (Real.rpow_nonneg hn₀.le _)
    _ = B * (n : ℝ) ^ (-4 : ℝ) := by
      dsimp [B]
      rw [mul_right_comm _ ((n : ℝ) ^ 6) M, mul_assoc, ← Real.rpow_natCast (n : ℝ) 6,
        ← Real.rpow_add hn₀, show ((6 : ℕ) : ℝ) + -10 = -4 by norm_num]

open scoped Classical in
/-- Integrate the charges for the large allowances, irregular vertices, and the exceptional event
(pl:1412–1418). The allowance cutoff is `E * (m / 100)`. -/
private theorem loss_integrate (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    (κ a : ℝ) (K : ℕ) (A : ℝ)
    (hrare :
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
            ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10))))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ E : ℝ, 1 ≤ E ∧
      ∃ R : ℝ, 2 ≤ R ∧ ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → R ≤ (m : ℝ) / 100 →
      ∀ (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ), PowOrderedOffers μ κ I J g₁ g₂ f →
      ∀ (G : Set (Config 1)), MeasurableSet G → ∀ V : ℝ, 0 ≤ V →
      powTransferRestrictedMass P (powCompetition n I J g₁ g₂ f) (E * ((m : ℝ) / 100))
        (fun _ => Gᶜ) ≤ ENNReal.ofReal V →
      2 * (E * ((m : ℝ) / 100)) * V ≤ ε / 2 →
      (∫⁻ lag : ℝ, ∫⁻ ω, powLossCharge μ n m K A a I J g₁ g₂ f G lag ω ∂P) ≤
        ENNReal.ofReal ε := by
  obtain ⟨l₁, c₁, D₁, hl₁, hc₁, hD₁, hr₁⟩ := hrare 100 (by norm_num)
  let E := max 1 D₁
  have hE₁ : 1 ≤ E := le_max_left _ _
  have hE : 0 < E := zero_lt_one.trans_le hE₁
  obtain ⟨l₂, c₂, D₂, _, hc₂, hD₂, hr₂⟩ := hrare E hE
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (powTransfer_eventually_rare_charge a c₁ c₂ D₁ D₂ E (ε / 2) hc₁ hc₂ hD₁ hD₂ hE (by positivity))
  refine ⟨E, hE₁, max l₁ (max l₂ L), hl₁.trans (le_max_left _ _), ?_⟩
  intro n hn m hm hml I J g₁ g₂ f hord G hG V hV hMass hVsmall
  let l := (m : ℝ) / 100
  have hl₁' : l₁ ≤ l := (le_max_left _ _).trans hml
  have hl₂' : l₂ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hml
  have hL' : L ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hml
  let u := D₁ * Real.exp (-(c₁ * l / (Real.log l) ^ (4 * a / 10)))
  let v := D₂ * Real.exp (-(c₂ * l / (Real.log l) ^ (4 * a / 10)))
  have hInt := powTransfer_lintegral_lossCharge_le P μ n m K A a I J g₁ g₂ f G hG
    (D₁ * l) (E * l) u v (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    ((hr₁ n hn I J g₁ g₂ f hord l hl₁').2 m hm (by dsimp only [l]; linarith))
    (hr₂ n hn I J g₁ g₂ f hord l hl₂').1
  have hcoef : 2 * ENNReal.ofReal (D₁ * l) ≤ 2 * ENNReal.ofReal (E * l) :=
    mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
    positivity))) _
  refine hInt.trans ((add_le_add le_rfl (mul_le_mul' hcoef (add_le_add le_rfl hMass))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ v) hV, ← ENNReal.ofReal_ofNat 2, ←
  ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤
    2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (E * l)),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * u) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsmall : 4 * u + 2 * (E * l) * v ≤ ε / 2 := hL l hL'
  change 2 * (E * l) * V ≤ ε / 2 at hVsmall
  rw [mul_add]
  linarith only [hsmall, hVsmall]

/-- `s:losslem` (pl:1399–1419), growing choice `m = firstMove n`: `L_m(c)` charges contacts at
irregular vertices and outside `G_n`; starts within `C₀ n`. -/
theorem transfer_loss_growing_of_useful_of_inputs
    (h_exists_forwardAt_goodEvent_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K : ℕ) (A : ℝ) (_hA : 0 < A) (κ C₀ : ℝ) (_hκ : 0 < κ) (_hC₀ : 0 < C₀),
      ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ ∀ a : ℝ, 0 < a →
        ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
        ∀ p : ℝ, |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
        ∀ ω ∈ G, ∀ (k y : ℤ), |(k : ℝ)| ≤ C₀ * n →
        ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
          PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
          ∀ j : ℕ, j ≤ γ.length →
            PowRegularFrom μ n (γ.getVert j) K A a ((firstMove n : ℝ) / 100) ω →
            ForwardAt γ j (firstMove n) β)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ C₀ : ℝ) (hκ : 0 < κ) (hC₀ : 0 < C₀) :
    ∃ (K₀ : ℕ) (A : ℝ), 2 ≤ K₀ ∧ 0 < A ∧ ∃ η : ℝ, 0 < η ∧
    ∀ a : ℝ, 0 < a → ContactBound P μ a →
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let m := firstMove n
      ∃ G : Set (Config 1), MeasurableSet G ∧
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p : ℝ) (ψ : ℤ → ℝ),
      (∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ C₀ * n) →
      |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      let L : ℝ × Config 1 → ℝ≥0∞ :=
        fun z => powLossCharge μ n m K₀ A a I₁ I₂ g₁ g₂ f G z.1 z.2
      Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal ε ∧
        (∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
            (∀ᵐ ω ∂P, ∀ ξ : Config 1,
              ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
                i ∈ (if move then I₁ else I₂) → IsStripWalk 0 n γ →
                (∀ x : Vertex 1, γ.support.count x ≤ 2) →
                (∀ x ∈ γ.support, if move then PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x
                  else PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) →
                (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
                (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
                  (γ.getVert j) (γ.getVert (j + 1))) ≤ L (lag, ω))) := by
  classical
  obtain ⟨K, A, hK, hA, hrare⟩ := rare_contact_of_useful F hU P hP μ hμ
  obtain ⟨β, η₀, hβ, hη₀, hdir⟩ :=
    h_exists_forwardAt_goodEvent_of_useful F hU P hP μ hμ K A hA κ C₀ hκ hC₀
  let η := min η₀ κ
  refine ⟨K, A, hK, hA, η, lt_min hη₀ hκ, ?_⟩
  intro a ha hcb ε hε
  obtain ⟨E, hE₁, R, hRpos, hInt⟩ :=
    loss_integrate P μ κ a K A (hrare κ a hκ ha hcb) ε hε
  have hE : 0 < E := zero_lt_one.trans_le hE₁
  let S := ⌈C₀⌉₊
  obtain ⟨B, hB, hExc⟩ :=
    loss_exists_exceptional_bound F hU.exp_moment hU.assumptionW.2 P hP μ hμ κ E S hκ hE
  obtain ⟨N, hN, hGn⟩ := hdir a ha 20 (by norm_num)
  have hfirst : ∀ᶠ n : ℕ in atTop, 8 ≤ firstMove n ∧
      R ≤ (firstMove n : ℝ) / 100 ∧ 1 < β * ((firstMove n : ℝ) - 1) ∧
      (firstMove n : ℝ) / 100 ≤ n := by
    have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [firstMove_asymptotics.1.eventually_ge_atTop 8,
      firstMove_asymptotics.1.eventually_ge_atTop (100 * R),
      firstMove_asymptotics.1.eventually_ge_atTop (1 + 2 / β),
      firstMove_asymptotics.2, hloglog.eventually_ge_atTop 1] with n hm hR hcut hmove hlog
    have hβm : 2 ≤ β * ((firstMove n : ℝ) - 1) := by
      have h := (div_le_iff₀ hβ).mp (show 2 / β ≤ (firstMove n : ℝ) - 1 by linarith only [hcut])
      simpa only [mul_comm] using h
    have hden : 1 ≤ Real.log (Real.log n) ^ 4 := one_le_pow₀ hlog
    have hlogn := Real.log_le_self (Nat.cast_nonneg n)
    have hupper : (firstMove n : ℝ) ≤ 2 * n := hmove.1.trans
      ((div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (by
        nlinarith only [hlogn, mul_le_mul_of_nonneg_left hden (show 0 ≤ (2 : ℝ) * n by
        positivity)]))
    exact ⟨by exact_mod_cast hm, by linarith only [hR], by linarith only [hβm],
      by linarith only [hupper, Nat.cast_nonneg (α := ℝ) n]⟩
  obtain ⟨N₁, hfirst⟩ := eventually_atTop.mp hfirst
  have hlim : Tendsto (fun n : ℕ => (2 * E * B) * (n : ℝ) ^ (-3 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * E * B)
  obtain ⟨N₂, hdec⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_le_nhds (by positivity : 0 < ε / 2)))
  refine ⟨max N (max N₁ N₂), hN.trans (le_max_left _ _), ?_⟩
  intro n hn
  have hNn := (le_max_left N (max N₁ N₂)).trans hn
  have hn₂ := hN.trans hNn
  obtain ⟨hm, hR, hβm, hupper⟩ := hfirst n ((le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn))
  obtain ⟨G, hG, hGtail, hGdir⟩ := hGn n hNn
  intro m
  refine ⟨G, hG, ?_⟩
  intro I J g₁ g₂ p ψ hstarts hp hψ f hord L
  let l := (m : ℝ) / 100
  let V := B * (n : ℝ) ^ (-4 : ℝ)
  have hm' : 8 ≤ m := hm
  have hm₀ : 1 ≤ m := by omega
  have hR₂ : 2 ≤ l := hRpos.trans hR
  have hW : 1 ≤ E * l := by
    nlinarith only [mul_le_mul_of_nonneg_right hE₁ (show 0 ≤ l by linarith), hR₂]
  have hbounded (i : ℤ) (hi : i ∈ I) : |(i : ℝ)| ≤ S * (n : ℝ) :=
    (hstarts i (Finset.mem_union_left _ hi)).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil C₀) (Nat.cast_nonneg n))
  have hMass := hExc n hn₂ I J g₁ g₂ f hord hbounded (E * l) hW
    (mul_le_mul_of_nonneg_left hupper hE.le) Gᶜ hG.compl hGtail
  have hx : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : 2 * (E * l) * V ≤ ε / 2 := by
    calc
      _ ≤ 2 * (E * n) * V := by gcongr
      _ = (2 * E * B) * (n : ℝ) ^ (-3 : ℝ) := by
        dsimp [V]
        rw [show (2 * (E * n) * (B * (n : ℝ) ^ (-4 : ℝ))) =
            (2 * E * B) * ((n : ℝ) * (n : ℝ) ^ (-4 : ℝ)) by ring]
        conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hx, show (1 : ℝ) + -4 = -3 by norm_num]
      _ ≤ _ := hdec n ((le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn))
  have hψ₀ (u v : ℤ) : |ψ u - ψ v| ≤ η₀ * |(u : ℝ) - v| :=
    (hψ u v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  refine ⟨powTransfer_measurable_lossCharge μ n m K A a I J g₁ g₂ f G hG,
    hInt n hn₂ m hm₀ hR I J g₁ g₂ f hord G hG V (by positivity) hMass hsmall, ?_⟩
  exact planarLoss_assemble F hU P hP hβ n m hn₂ hm' hβm I J g₁ g₂ f hord G
    (fun ω hω k hk y q hq j hj hjreg =>
      hGdir p hp ψ hψ₀ ω hω k y (hstarts k hk) q hq j hj hjreg)

/-- `s:losslem` (pl:1399–1419), constant choice of `m` under `cts_200`: `L_m(c)` charges contacts
at vertices failing `L_x(m/100)` only (`G = univ`), every start; the integral is at most `ε`
for every fixed `m ≥ m₀(ε)` and all large `n` (pl:1404). -/
theorem transfer_loss_constant_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F], UsefulLaw F →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ (μ : PtNorm 1), IsTimeConstant P μ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ (K₀ : ℕ) (A : ℝ), 2 ≤ K₀ ∧ 0 < A ∧ ∃ η : ℝ, 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ContactBound P μ 200 →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p : ℝ) (ψ : ℤ → ℝ),
      |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      let L : ℝ × Config 1 → ℝ≥0∞ :=
        fun z => powLossCharge μ n m K₀ A 200 I₁ I₂ g₁ g₂ f Set.univ z.1 z.2
      Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal ε ∧
        (∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
            (∀ᵐ ω ∂P, ∀ ξ : Config 1,
              ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
                i ∈ (if move then I₁ else I₂) → IsStripWalk 0 n γ →
                (∀ x : Vertex 1, γ.support.count x ≤ 2) →
                (∀ x ∈ γ.support, if move then PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x
                  else PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) →
                (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
                (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
                  (γ.getVert j) (γ.getVert (j + 1))) ≤ L (lag, ω))) := by
  classical
  obtain ⟨K, A, hK, hA, hrare⟩ := rare_contact_of_useful F hU P hP μ hμ
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
        (by norm_num) (by norm_num)).2.1
  obtain ⟨β, η₀, hβ, hη₀, mmin, _, hfixed⟩ :=
    forwardAt_of_regularFrom μ hC1 (timeConstant_refl F P hP μ hμ) K A hA κ hκ
  let η := min η₀ κ
  refine ⟨K, A, hK, hA, η, lt_min hη₀ hκ, ?_⟩
  intro ε hε
  by_cases hcb : ContactBound P μ 200
  · obtain ⟨E, _, R, _, hInt⟩ :=
      loss_integrate P μ κ 200 K A (hrare κ 200 hκ (by norm_num) hcb) ε hε
    let T := max (100 * R) (1 + 2 / β)
    let M := max 8 (max mmin ⌈T⌉₊)
    refine ⟨M, (by norm_num : 1 ≤ 8).trans (le_max_left _ _), ?_⟩
    intro m hMm _hcb
    have hm : 8 ≤ m := (le_max_left _ _).trans hMm
    have hmmin : mmin ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hMm)
    have hTm : T ≤ (m : ℝ) := (Nat.le_ceil T).trans (by
      exact_mod_cast (le_max_right mmin ⌈T⌉₊).trans ((le_max_right 8 _).trans hMm))
    have hRm : R ≤ (m : ℝ) / 100 := by linarith only [(le_max_left _ _).trans hTm]
    have hβm : 1 < β * ((m : ℝ) - 1) := by
      have hcut : 1 + 2 / β ≤ (m : ℝ) := (le_max_right _ _).trans hTm
      have h := (div_le_iff₀ hβ).mp (show 2 / β ≤ (m : ℝ) - 1 by linarith only [hcut])
      linarith only [h, mul_comm ((m : ℝ) - 1) β]
    obtain ⟨N, hN, hf⟩ := hfixed m hmmin
    refine ⟨N, hN, ?_⟩
    intro n hn I J g₁ g₂ p ψ hp hψ f hord L
    have hn₂ := hN.trans hn
    have hMass (C : StripCompetition) (h : ℝ) :
        powTransferRestrictedMass P C h (fun _ => (univ : Set (Config 1))ᶜ) ≤ ENNReal.ofReal 0 := by
      simp only [powTransferRestrictedMass, compl_univ, mem_empty_iff_false, and_false,
      ofPred_false,
        measure_empty, tsum_zero, lintegral_zero, ENNReal.ofReal_zero, le_rfl]
    have hψ₀ (u v : ℤ) : |ψ u - ψ v| ≤ η₀ * |(u : ℝ) - v| :=
      (hψ u v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    refine ⟨powTransfer_measurable_lossCharge μ n m K A 200 I J g₁ g₂ f univ MeasurableSet.univ,
      hInt n hn₂ m (by omega) hRm I J g₁ g₂ f hord univ MeasurableSet.univ 0 le_rfl
        (hMass _ (E * ((m : ℝ) / 100))) (by simp only [mul_zero]; positivity), ?_⟩
    exact planarLoss_assemble F hU P hP hβ n m hn₂ hm hβm I J g₁ g₂ f hord univ
      (fun ω _ k _ y q hq j hj hjreg => hf n hn p hp ψ hψ₀ ω k y q hq j hj hjreg)
  · exact ⟨1, le_rfl, fun _ _ h => (hcb h).elim⟩

end FPPCurvature
