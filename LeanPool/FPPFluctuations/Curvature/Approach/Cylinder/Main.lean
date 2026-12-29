/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Good
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Schedule
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Finw08
import Mathlib.Tactic.Linarith

/-! The cylinder comparison and common-edge estimate (pl:4100–4134). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem cylinder_measure_fin_union {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (E : I → Set Ω) (p : ℝ) (hp : ∀ i, P (E i) ≤ ENNReal.ofReal p) :
    P (⋃ i, E i) ≤ ENNReal.ofReal ((Fintype.card I : ℝ) * p) := by
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _ : I, ENNReal.ofReal p := tsum_le_tsum hp
    _ = _ := by classical simp [tsum_fintype, nsmul_eq_mul]

private theorem cylinder_height_room {H J W : ℝ} (hH : 0 < H) (hHJ : H ≤ J)
    (hW : 0 ≤ W) : 21 * (W / (100 * J)) ≤ H⁻¹ * W := calc
  _ = (21 / 100) * (W / J) := by ring
  _ ≤ 1 * (W / J) := mul_le_mul_of_nonneg_right (by norm_num)
    (div_nonneg hW (hH.le.trans hHJ))
  _ = W / J := one_mul _
  _ ≤ W / H := div_le_div_of_nonneg_left hW hH hHJ
  _ = _ := div_eq_inv_mul _ _

private theorem cylinder_grid_bounds {H J W : ℝ} (hH : 1 ≤ H) (hJ : 1 ≤ J) (hW : 0 < W) :
    let δ := W / (100 * J)
    let K := ⌈100 * H * J⌉₊ + 1
    H * W < (K : ℝ) * δ ∧ (K : ℝ) ≤ 201 * (H * J) := by
  intro δ K
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨?_, ?_⟩
  · have hh : 100 * H * J < K := by
      have hh := Nat.le_ceil (100 * H * J)
      dsimp only [K]
      push_cast
      linarith only [hh]
    have he : (100 * H * J) * δ = H * W := by dsimp only [δ]; field_simp
    rw [← he]
    exact mul_lt_mul_of_pos_right hh hδ
  · have hHJ := one_le_mul_of_one_le_of_one_le hH hJ
    have hh := (cylinder_ceil_bounds (x := 100 * H * J) (by nlinarith only [hHJ])).2
    dsimp only [K]
    push_cast
    linarith only [hh, hHJ]

private theorem cylinder_exp_fin_union_le {P : Measure (Config 1)} {m : ℕ}
    (E : Fin (2 * m + 1) → Set (Config 1)) {H C c : ℝ}
    (hH : 1 ≤ H) (hm : (m : ℝ) ≤ 9 * H) (hC : 0 ≤ C)
    (hE : ∀ i, P (E i) ≤ ENNReal.ofReal (C * Real.exp (-(c * H))))
    (herror : (19 * C) * (H ^ (2 : ℕ) * Real.exp (-(c * H))) ≤ 1) :
    P (⋃ i, E i) ≤ ENNReal.ofReal (1 / H) := by
  apply (cylinder_measure_fin_union P E _ hE).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Fintype.card_fin]
  have hh : ((2 * m + 1 : ℕ) : ℝ) ≤ 19 * H := by
    push_cast
    linarith only [hm, hH]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  apply (le_div_iff₀ (zero_lt_one.trans_le hH)).mpr
  calc
    _ = (19 * C) * (H ^ (2 : ℕ) * Real.exp (-(c * H))) := by ring
    _ ≤ _ := herror

private theorem cylinder_union_bound {P : Measure (Config 1)} {A B C : Set (Config 1)}
    {H a : ℝ} (hH : 0 < H) (ha : 0 ≤ a)
    (hA : P A ≤ ENNReal.ofReal (a / H)) (hB : P B ≤ ENNReal.ofReal (1 / H))
    (hC : P C ≤ ENNReal.ofReal (1 / H)) :
    P (A ∪ (B ∪ C)) ≤ ENNReal.ofReal ((a + 2) / H) := by
  calc
    _ ≤ P A + P (B ∪ C) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (a / H) + (ENNReal.ofReal (1 / H) + ENNReal.ofReal (1 / H)) :=
      add_le_add hA ((measure_union_le _ _).trans (add_le_add hB hC))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The statement assumed as `h_twinEvent_le_of_useful` in `cylinderTight_of_useful_of_inputs`. -/
private abbrev TwinEventLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ γ c C κ : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ, C * (m : ℝ) ^ 2 ≤ n → ∀ (a : ℤ) (h : ℝ),
          P (twinEvent μ t h a n m γ) ≤ ENNReal.ofReal (C * Real.exp (-(c * (m : ℝ) ^ κ)))

/-- The conclusion of `cylinderTight_of_useful_of_inputs`. -/
private abbrev CylinderTightOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ Γ C H₀ : ℝ, 0 < Γ ∧ 0 < C ∧ 0 < H₀ ∧ ∃ k₀ : ℕ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, k₀ ≤ k →
      ∀ m : ℕ, H ^ Γ ≤ (m : ℝ) → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ v : ℝ, 0 ≤ v → v ≤ H ^ (-Γ) → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (κ : ℤ) (h : ℝ) (D : EReal)
      (φ : ℤ → ℤ → EReal),
      (∀ y₀ y₁ : ℤ, φ y₀ y₁ ≠ ⊥) →
      (∀ᵐ ω ∂P, (∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤) →
        ∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤ ∧
          φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) =
            cylinderValue μ t (k ^ 19) m κ h D φ ω) →
      P {ω | ¬ CylinderTight μ t (k ^ 19) m κ h D φ H v ω} ≤ ENNReal.ofReal (C / H)

private theorem cylinderTight_of_useful_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (_N _n₀ k₀ : ℕ)
    (_hk₀ : (1 : ℕ) ≤ k₀) (γt : ℝ) (_nt₀ : ℕ) (Cc g : ℝ) (_hg : (0 : ℝ) < g)
    (_hgrowth : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → g * (s / r) ^ (1
        / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ g * s ^
        (1 / 4 : ℝ) ≤ scaleR μ s t) (G E : ℕ) (H : ℝ) (k : ℕ) (_hk : k₀ ≤ k) (m : ℕ) (v t : ℝ)
    (_ht : |t| ≤ (5 / 4 : ℝ)) (κ : ℤ) (h : ℝ) (D : EReal) (φ : ℤ → ℤ → EReal)
    (hφ : ∀ (y₀ y₁ : ℤ), φ y₀ y₁ ≠ ⊥) (h100 : (100 : ℝ) ≤ H) (_hH₁ : (1 : ℝ) ≤ H)
    (hH : (0 : ℝ) < H) :
    let L : ℕ := k ^ (19 : ℕ)
    let s : ℕ := m * L
    let a : ℤ := κ * (↑L : ℤ)
    ∀ (_hL : (1 : ℕ) ≤ L),
    let J : ℝ := H ^ ((2 : ℕ) * G + (3 : ℕ))
    let M : ℕ := ⌈J ^ (40 : ℕ)⌉₊
    let n : ℕ := ⌈J ^ E⌉₊
    let Mt : ℕ := ⌈(8 : ℝ) * H⌉₊
    let nt : ℕ := ⌈H ^ G⌉₊
    let q : ℕ := m / M
    let qt : ℕ := m / Mt
    let l : ℕ := q * L
    let ltwin : ℕ := qt * L
    ∀ (_hHJ : H ≤ H ^ ((2 : ℕ) * G + (3 : ℕ))) (_hM : (2 : ℕ) ≤ M) (_hmM : (2 : ℕ) * M ≤ m)
      (_hMt : (0 : ℕ) < Mt) (_hmMt : (2 : ℕ) * Mt ≤ m) (_hJ : (0 : ℝ) < J) (_hMp : (0 : ℕ) < M)
      (_hl : (1 : ℕ) ≤ m / M * L) (_hls : m / M * L ≤ m * L)
      (_hlU : (↑(m / M * L) : ℝ) ≤ (↑(m * L) : ℝ) / (↑M : ℝ)) (_hspos : (0 : ℕ) < s)
      (_hsR : (0 : ℝ) < (↑s : ℝ)) (_hlR : (1 : ℝ) ≤ (↑l : ℝ)) (_hlsR : (↑l : ℝ) ≤ (↑s : ℝ)),
    let Q : ℝ := scaleR μ (↑s : ℝ) t
    let Ql : ℝ := scaleR μ (↑l : ℝ) t
    let Qt : ℝ := scaleR μ (↑ltwin : ℝ) t
    let W : ℝ := scaleW μ (↑s : ℝ) t
    ∀ (_hpositive : ∀ {r : ℝ}, (1 : ℝ) ≤ r → (0 : ℝ) < scaleR μ r t) (_hQ : (0 : ℝ) < Q)
      (_hQl : (0 : ℝ) < Ql) (_hW : (0 : ℝ) < W)
      (_hsW : scaleW μ (↑(m * L) : ℝ) t = scaleW μ ((↑m : ℝ) * (↑L : ℝ)) t)
      (_hsQ : scaleR μ (↑(m * L) : ℝ) t = scaleR μ ((↑m : ℝ) * (↑L : ℝ)) t),
    let R : ℝ := Q ^ (2 : ℕ) / ((10 : ℝ) * J * Ql ^ (2 : ℕ))
    let d : ℝ := Ql / ((20 : ℝ) * √(↑n : ℝ))
    let δ : ℝ := W / ((100 : ℝ) * J)
    let K : ℕ := ⌈(100 : ℝ) * H * J⌉₊ + (1 : ℕ)
    ∀
      (_hcost : Cc * H * Q ≤ Q ^ (2 : ℕ) / ((10 : ℝ) * H ^ ((2 : ℕ) * G + (3 : ℕ)) * Ql ^ (2 : ℕ))
          * Ql) (_hvd : v * Q ≤ Ql / ((20 : ℝ) * √(↑n : ℝ)))
      (_hmod : Cc * H * (↑M : ℝ) ^ (-(1 / 10 : ℝ)) * Q ^ (2 : ℕ) ≤ Q ^ (2 : ℕ) / ((100 : ℝ) * H ^
          ((2 : ℕ) * G + (3 : ℕ)))) (_hδ : (0 : ℝ) < δ) (_hδeq : (100 : ℝ) * δ = W / J)
      (_hroom : (21 : ℝ) * δ ≤ H⁻¹ * W) (_hReq : R * scaleW μ (↑l : ℝ) t = (10 : ℝ) * δ)
      (_hgrid : H * W < (↑K : ℝ) * δ) (_htpos : H * Q ^ (2 : ℕ) ≤ (↑nt : ℝ) ^ γt * Qt ^ (2 : ℕ))
      (_htcost : Cc * H * Q ≤ (↑nt : ℝ) ^ γt * Qt)
      (_htclose : Q ^ (2 : ℕ) / H ^ ((2 : ℕ) * G + (3 : ℕ)) ≤ Qt ^ (2 : ℕ) / (↑nt : ℝ) ^ (2 : ℕ)),
    let EF : Fin ((2 : ℕ) * M + (1 : ℕ)) × Fin ((2 : ℕ) * K + (1 : ℕ)) → Set (Config (1 : ℕ)) :=
        fun (ij : Fin ((2 : ℕ) * M + (1 : ℕ)) × Fin ((2 : ℕ) * K + (1 : ℕ))) ↦
        cylinderComparisonBad μ t L m κ h D φ (cylinderBandStart κ m q (↑ij.1 : ℕ) * (↑L : ℤ)) l
        (h + ((↑(↑ij.2 : ℕ) : ℝ) - (↑K : ℝ)) * δ) R d
    let ET : Fin ((2 : ℕ) * Mt + (1 : ℕ)) → Set (Config (1 : ℕ)) := fun (i : Fin ((2 : ℕ) * Mt +
        (1 : ℕ))) ↦ twinEvent μ t h (cylinderBandStart κ m qt (↑i : ℕ) * (↑L : ℤ)) ltwin (↑nt : ℝ)
        γt
    let EC : Set (Config (1 : ℕ)) := (visitControlEvent μ t h a s M H Cc)ᶜ
    ∀ (ω : Config (1 : ℕ))
      (_hminω : (∀ (w : CylinderCandidate μ t L m κ h D φ), (cylinderValue μ t L m κ h D φ
          ω).toReal ≤ cylinderCandidateCost w ω) ∧ (∃ (w : CylinderCandidate μ t L m κ h D φ),
          cylinderCandidateCost w ω = (cylinderValue μ t L m κ h D φ ω).toReal) ∧ ∃ (w :
          CylinderCandidate μ t L m κ h D φ), (↑(cylinderCandidateCost w ω) : EReal) =
          cylinderValue μ t L m κ h D φ ω) (_hbad : ¬CylinderTight μ t L m κ h D φ H v ω)
      (_hgood : ω ∉ (⋃ (ij : Fin ((2 : ℕ) * M + (1 : ℕ)) × Fin ((2 : ℕ) * K + (1 : ℕ))), EF ij) ∪
          ((⋃ (i : Fin ((2 : ℕ) * Mt + (1 : ℕ))), ET i) ∪ EC)),
    False := by
  intro L s a hL J M n Mt nt q qt l ltwin hHJ hM hmM hMt hmMt hJ hMp hl hls hlU hspos hsR hlR hlsR
    Q Ql Qt W hpositive hQ hQl hW hsW hsQ R d δ K hcost hvd hmod hδ hδeq hroom hReq hgrid htpos
      htcost htclose EF ET EC ω hminω hbad hgood
  have hgoodF : ∀ i j, ω ∉ EF (i, j) :=
    fun i j hij => hgood (Or.inl (mem_iUnion.mpr ⟨(i, j), hij⟩))
  have hgoodT : ∀ i, ω ∉ ET i :=
    fun i hi => hgood (Or.inr (Or.inl (mem_iUnion.mpr ⟨i, hi⟩)))
  have hgoodC : ω ∈ visitControlEvent μ t h a s M H Cc := by
    by_contra hno
    exact hgood (Or.inr (Or.inr hno))
  have hlen : (l : ℝ) ≤ 2 * (s : ℝ) / M := hlU.trans (by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  have hcdiam := cylinder_close_of_good hL hMp hmM
    (by simpa only [W, s, Nat.cast_mul] using hW) hδ
    (by simpa only [W, s, Nat.cast_mul] using hgrid)
    (by rw [← hsW]; exact hmod)
    hlen hReq (by simpa only [W, s, Nat.cast_mul] using hroom)
    (by rw [← hsQ]; exact hcost)
    (by simpa only [Q, d, s, Nat.cast_mul] using hvd)
    hφ hgoodC hminω.1 hminω.2.2 hgoodF
  have hδH : 100 * δ ≤ scaleW μ (m * L) t / H := by
    rw [hδeq, ← hsW]
    exact div_le_div_of_nonneg_left hW.le hH hHJ
  have htM : 2 * H ≤ (Mt : ℝ) := (by linarith only [hH] : 2 * H ≤ 8 * H).trans (Nat.le_ceil _)
  exact hbad (cylinder_tight_from_bands hL hmMt hMt hH htM hgoodC hδH
    (by rw [hδeq]; exact htclose)
    (by rw [← hsW]; exact htpos) (by rw [← hsQ]; exact htcost)
    (fun w w' hw hw' _ hz _ hz' he => hcdiam w w' hw hw' hz hz' he) hgoodT)

/-- The proof of `cylinderTight_of_useful_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem cylinderTight_of_useful_of_inputs_core
    (h_twinEvent_le_of_useful : TwinEventLeOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CylinderTightOfUsefulOfInputsConclusion P μ := by
  unfold CylinderTightOfUsefulOfInputsConclusion
  obtain ⟨γ, A, hγ, hA, N, n₀, k₀, hN, _, hk₀, hcompare⟩ :=
    cylinder_bandEvent_le_of_useful F hU P hP μ hμ
  obtain ⟨γt, ct, Ct, kt, hγt, hct, hCt, hkt, nt₀, htwin⟩ := h_twinEvent_le_of_useful F hU P hP μ hμ
  obtain ⟨Cc, cc, hCc, hcc, hcontrol⟩ := visitControl_of_useful F hU P hP μ hμ
  obtain ⟨g, hg, hgrowth⟩ := scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨G, hG⟩ := exists_nat_gt (max 1 (max (3 / γt) (1 / kt)))
  have hG₁ : 1 ≤ G := by exact_mod_cast ((le_max_left _ _).trans hG.le : (1 : ℝ) ≤ G)
  have hGγ : 3 ≤ (G : ℝ) * γt := (div_le_iff₀ hγt).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hG.le))
  have hGk : 1 ≤ (G : ℝ) * kt := (div_le_iff₀ hkt).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hG.le))
  obtain ⟨E, hE⟩ := exists_nat_gt (max 1 (43 / γ))
  have hE₁ : 1 ≤ E := by exact_mod_cast ((le_max_left _ _).trans hE.le : (1 : ℝ) ≤ E)
  have hEγ : 43 ≤ (E : ℝ) * γ := (div_le_iff₀ hγ).mp ((le_max_right _ _).trans hE.le)
  let Γ : ℕ := (2 * G + 3) * (40 + E) + (2 * G + 1) + 1
  obtain ⟨Hc, hHc⟩ := eventually_atTop.mp (cylinder_exp_error (A := Cc) hcc 1)
  obtain ⟨Ht, hHt⟩ := eventually_atTop.mp (cylinder_exp_error (A := 19 * Ct) hct 2)
  let H₀ : ℝ := max 100 (max (8 * (N : ℝ)) (max (72 * Ct) (max (n₀ : ℝ) (max (nt₀ : ℝ)
    (max (10 / g) (max (10 * Cc / g) (max (100 * Cc) (max (5 * Cc) (max Hc Ht)))))))))
  refine ⟨Γ, 2200 * A + 2, H₀, by exact_mod_cast (show 0 < Γ by dsimp only [Γ]; omega),
    by positivity, (by norm_num : (0 : ℝ) < 100).trans_le (le_max_left _ _), k₀, ?_⟩
  intro H hH₀ k hk m hm hs v hv hv' t ht κ h D φ hφ hatt
  have hh : H₀ ≤ H := hH₀
  dsimp only [H₀] at hh
  simp only [max_le_iff] at hh
  obtain ⟨h100, hNH, hCtH, hn₀, hnt₀, hgH, hCgH, hC100, hC5, hHc', hHt'⟩ := hh
  have hH₁ : 1 ≤ H := by linarith only [h100]
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  let L := k ^ 19
  let s := m * L
  let a : ℤ := κ * L
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (hk₀.trans hk)
  by_cases havail : ∃ w : CylinderCandidate μ t L m κ h D φ, True
  swap
  · have he : {ω | ¬ CylinderTight μ t L m κ h D φ H v ω} = ∅ := by
      ext ω
      refine iff_false_intro ?_
      intro hbad
      apply hbad
      intro y₀ y₁ y₀' y₁' p p' hp _
      obtain ⟨w, _, _, _⟩ := cylinder_erase_test hL p hp
      exact (havail ⟨w, trivial⟩).elim
    rw [he, measure_empty]
    exact zero_le
  obtain ⟨w₀, _⟩ := havail
  have hmin : ∀ᵐ ω ∂P, (∀ w : CylinderCandidate μ t L m κ h D φ,
      (cylinderValue μ t L m κ h D φ ω).toReal ≤ cylinderCandidateCost w ω) ∧
      (∃ w : CylinderCandidate μ t L m κ h D φ,
        cylinderCandidateCost w ω = (cylinderValue μ t L m κ h D φ ω).toReal) ∧
      ∃ w : CylinderCandidate μ t L m κ h D φ,
        (cylinderCandidateCost w ω : EReal) = cylinderValue μ t L m κ h D φ ω := by
    filter_upwards [hatt] with ω hw
    obtain ⟨a, b, p, hl, hr, htop, hp⟩ := hw ⟨_, _, w₀.val.2.2, w₀.property.1, w₀.property.2.2.1,
        w₀.property.2.2.2⟩
    obtain ⟨hb, w, hw⟩ := cylinder_candidate_minimum p hl hr htop hφ ω hp
    refine ⟨hb, ⟨w, hw⟩, w, ?_⟩
    rw [← hp, ← EReal.coe_toReal htop (hφ a b), ← EReal.coe_add] at hw ⊢
    rw [EReal.toReal_coe] at hw
    exact congrArg (fun x : ℝ => (x : EReal)) hw
  let J := H ^ (2 * G + 3 : ℕ)
  let M := ⌈J ^ (40 : ℕ)⌉₊
  let n := ⌈J ^ E⌉₊
  let Mt := ⌈8 * H⌉₊
  let nt := ⌈H ^ G⌉₊
  let q := m / M
  let qt := m / Mt
  let l := q * L
  let ltwin := qt * L
  have hsch := cylinder_schedule (Γ := Γ) (L := L) h100 hN hNH hCt hCtH hn₀ hnt₀ hG₁ hE₁ hL
    (by dsimp only [Γ]; omega) (by dsimp only [Γ]; omega) (by simpa only [Real.rpow_natCast] using
    hm) hv hv'
  obtain ⟨hHJ, hM, hmM, hMt, hmMt, hn₁, hnt₁, hn, hnt, hq, hltwin, hMtu, hclose, hvn⟩ := hsch
  change 2 ≤ M at hM
  change 2 * M ≤ m at hmM
  change 0 < Mt at hMt
  change 2 * Mt ≤ m at hmMt
  have hJ₁ := hH₁.trans hHJ
  have hJ : 0 < J := hH.trans_le hHJ
  have hMp : 0 < M := by omega
  have hMf : (M : ℝ) ≤ 2 * J ^ (40 : ℕ) := (cylinder_ceil_bounds (one_le_pow₀ hJ₁)).2
  obtain ⟨hqpos, hl, hls, hMl, hlM, hlU⟩ := cylinder_bandLengths hMp hmM hL
  obtain ⟨_, hlt, hlts, _, hltM, hltU⟩ := cylinder_bandLengths hMt hmMt hL
  have hspos : 0 < s := hl.trans hls
  have hsR : (0 : ℝ) < s := by exact_mod_cast hspos
  have hMle : M ≤ s := (by omega : M ≤ m).trans (Nat.le_mul_of_pos_right _ hL)
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hltR : (1 : ℝ) ≤ ltwin := by exact_mod_cast hlt
  have hlsR : (l : ℝ) ≤ s := by exact_mod_cast hls
  have hltsR : (ltwin : ℝ) ≤ s := by exact_mod_cast hlts
  let Q := scaleR μ (s : ℝ) t
  let Ql := scaleR μ (l : ℝ) t
  let Qt := scaleR μ (ltwin : ℝ) t
  let W := scaleW μ (s : ℝ) t
  have hpositive {r : ℝ} (hr : 1 ≤ r) : 0 < scaleR μ r t :=
    (mul_pos hg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _)).trans_le
      (hgrowth t ht r r hr le_rfl).2.2
  have hQ : 0 < Q := hpositive (hlR.trans hlsR)
  have hQl : 0 < Ql := hpositive hlR
  have hQt : 0 < Qt := hpositive hltR
  have hW : 0 < W := scaleW_pos μ hsR t
  have hsW : scaleW μ ((m * L : ℕ) : ℝ) t = scaleW μ (m * L : ℝ) t := by rw [Nat.cast_mul]
  have hsQ : scaleR μ ((m * L : ℕ) : ℝ) t = scaleR μ (m * L : ℝ) t := by rw [Nat.cast_mul]
  let R := Q ^ 2 / (10 * J * Ql ^ 2)
  let d := Ql / (20 * Real.sqrt n)
  let δ := W / (100 * J)
  let K := ⌈100 * H * J⌉₊ + 1
  obtain ⟨hRl, hRu, hcost, hd, hvd, hmod⟩ := cylinder_fine_scales (M := M) (n := n) hH₁ hHJ hCc hg
    (hgH.trans hHJ) (hCgH.trans hHJ) (hC100.trans hHJ) hQ hQl (Nat.le_ceil _) hMl
    (hlM.trans (by linarith only [hMf])) (hgrowth t ht l s hlR hlsR).1
    (hgrowth t ht l s hlR hlsR).2.1 hn hv hvn
  have hγn : J ^ (43 : ℕ) ≤ (n : ℝ) ^ γ := by
    rw [← Real.rpow_natCast]
    exact cylinder_power_ceil hJ₁ E hγ.le hEγ
  have hRγ : R ≤ (n : ℝ) ^ γ := hRu.trans ((pow_le_pow_right₀ hJ₁ (by decide : 40 ≤ 43)).trans hγn)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδeq : 100 * δ = W / J := by dsimp only [δ]; ring
  have hroom : 21 * δ ≤ H⁻¹ * W := cylinder_height_room hH hHJ hW.le
  have hReq : R * scaleW μ (l : ℝ) t = 10 * δ := by
    change (Q ^ 2 / (10 * J * Ql ^ 2)) * Ql ^ 2 = 10 * (Q ^ 2 / (100 * J))
    field_simp
    ring
  obtain ⟨hgrid, hK⟩ : H * W < (K : ℝ) * δ ∧ (K : ℝ) ≤ 201 * (H * J) :=
    cylinder_grid_bounds hH₁ hJ₁ hW
  have hγnt : H ^ (3 : ℕ) ≤ (nt : ℝ) ^ γt := by
    rw [← Real.rpow_natCast]
    exact cylinder_power_ceil hH₁ G hγt.le hGγ
  have hQtBound : Q ≤ Real.sqrt (18 * H) * Qt :=
    (hgrowth t ht ltwin s hltR hltsR).2.1.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hltM.trans (by linarith only [hMtu]))) hQt.le)
  obtain ⟨htpos, htcost, htclose⟩ := cylinder_coarse_scales (n := nt) (by linarith only [h100])
    hnt hCc hC5 hQ hQt hQtBound hγnt hclose
  let EF (ij : Fin (2 * M + 1) × Fin (2 * K + 1)) :=
    cylinderComparisonBad μ t L m κ h D φ (cylinderBandStart κ m q ij.1.val * L) l
      (h + ((ij.2.val : ℝ) - K) * δ) R d
  let ET (i : Fin (2 * Mt + 1)) :=
    twinEvent μ t h (cylinderBandStart κ m qt i.val * L) ltwin nt γt
  let EC := (visitControlEvent μ t h a s M H Cc)ᶜ
  have hEF (ij) : P (EF ij) ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-γ)) := by
    classical
    unfold EF cylinderComparisonBad
    split_ifs with hfit
    · obtain ⟨hb, hb'⟩ := cylinder_bandStart_bounds κ (Nat.div_le_self m M) ij.1.val
      exact hcompare k hk t ht m κ h D φ _ q n R d _ hb hb' hn₁ hq (hlsR.trans hs)
        hRl hRγ hd le_rfl hfit (hmin.mono fun _ hw => ⟨hw.1, hw.2.1⟩)
    · rw [measure_empty]; exact zero_le
  have boundF : P (⋃ ij, EF ij) ≤ ENNReal.ofReal (2200 * A / H) := by
    apply (cylinder_measure_fin_union P EF _ hEF).trans
    apply ENNReal.ofReal_le_ofReal
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      cylinder_fine_count_bound hH₁ hHJ hA.le hMf hK hn hγn
  have boundT : P (⋃ i, ET i) ≤ ENNReal.ofReal (1 / H) := by
    have hHnt : H ≤ (nt : ℝ) ^ kt := by
      rw [← Real.rpow_one H]
      exact cylinder_power_ceil hH₁ G hkt.le hGk
    have hET (i) : P (ET i) ≤ ENNReal.ofReal (Ct * Real.exp (-(ct * H))) :=
      (htwin t ht nt hnt₁ ltwin hltwin _ h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hHnt
        hct.le))) hCt.le))
    exact cylinder_exp_fin_union_le ET hH₁ hMtu hCt.le hET (hHt H hHt')
  have boundC : P EC ≤ ENNReal.ofReal (1 / H) := by
    apply (hcontrol t ht a h s M hM hMle H hH₁).trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hH).mpr
    calc
      _ = Cc * (H ^ (1 : ℕ) * Real.exp (-(cc * H))) := by rw [pow_one]; ring
      _ ≤ _ := hHc H hHc'
  have hCover : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ CylinderTight μ t L m κ h D φ H v ω} →
      ω ∈ (⋃ ij, EF ij) ∪ ((⋃ i, ET i) ∪ EC) := by
    filter_upwards [hmin] with ω hminω hbad
    by_contra hgood
    exact cylinderTight_of_useful_of_inputs_core_part1 μ N n₀ k₀ hk₀ γt nt₀ Cc g hg hgrowth G E H
      k hk m v t ht κ h D φ hφ h100 hH₁ hH hL hHJ hM hmM hMt hmMt hJ hMp hl hls hlU hspos hsR hlR
      hlsR hpositive hQ hQl hW hsW hsQ hcost hvd hmod hδ hδeq hroom hReq hgrid htpos htcost
      htclose ω hminω hbad hgood
  exact (measure_mono_ae hCover).trans
    (cylinder_union_bound hH (by positivity) boundF boundT boundC)

/-- o:cylinder (pl:4100–4110): there is `Γ` such that for large `H` and `k ≥ k₀`, `s/L = m ≥ H^Γ`
and
`0 ≤ v ≤ H^{−Γ}`, the conclusions `CylinderTight` hold with probability at least `1 − C/H`,
uniformly over the prices (and hence conditionally on any exterior that determines them; the
cylinder problem reads only the weights of the cylinder). Prices are real or `+∞` (never `⊥`); the
attainment premise ("a finite attained minimum almost surely when crossings are available",
pl:4101) is stated on the configurations with an available crossing (one inside the cylinder with a
finite price on its end pair). -/
theorem cylinderTight_of_useful_of_inputs
    (h_twinEvent_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ γ c C κ : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ, C * (m : ℝ) ^ 2 ≤ n → ∀ (a : ℤ) (h : ℝ),
          P (twinEvent μ t h a n m γ) ≤ ENNReal.ofReal (C * Real.exp (-(c * (m : ℝ) ^ κ))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Γ C H₀ : ℝ, 0 < Γ ∧ 0 < C ∧ 0 < H₀ ∧ ∃ k₀ : ℕ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, k₀ ≤ k →
      ∀ m : ℕ, H ^ Γ ≤ (m : ℝ) → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ v : ℝ, 0 ≤ v → v ≤ H ^ (-Γ) → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (κ : ℤ) (h : ℝ) (D : EReal)
      (φ : ℤ → ℤ → EReal),
      (∀ y₀ y₁ : ℤ, φ y₀ y₁ ≠ ⊥) →
      (∀ᵐ ω ∂P, (∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤) →
        ∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤ ∧
          φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) =
            cylinderValue μ t (k ^ 19) m κ h D φ ω) →
      P {ω | ¬ CylinderTight μ t (k ^ 19) m κ h D φ H v ω} ≤ ENNReal.ofReal (C / H) :=
  cylinderTight_of_useful_of_inputs_core h_twinEvent_le_of_useful F hU P hP μ hμ

end FPPCurvature
