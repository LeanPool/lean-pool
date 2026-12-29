/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Extraction
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TailLoss
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTop
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PhasesLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJIidAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxProb
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxPath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxRows
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxArith

/-!
# Proof of `oneCap` ( Proposition 8.4)

Source: Part V, Proposition 8.4 and Section 8.4. Theorem `oneCap_main` proves `oneCap`, with the
quantifier order of the paper.

Order of the choices. `δ₀` is the minimum of the initial neighborhoods of the dependencies. For the
cycle `q_s`, the preliminary
extraction at the geometric threshold `r₀₀` of `tailLoss` fixes the structural constants `r₀, S,
rObs, K, …, c, C_j,
C_K, δ₁, η₁`; `Q₀ = ⌈2K⌉ + 4` and `C_X` is the constant of `link_negPart_mean`. Given `ζ`, put `κ =
c ζ`; `tailLoss` fixes
`F'` with `C/F' ≤ κ/12`, then `C_F` and `T_min` with `2 C_F/√T ≤ κ/12` for `T ≥ T_min`. For `T`, `J`
the bound is
`B₀ = Q 2^{J-1} T` (`abs_capWeight_le`), `row_concentration` (through `rowConc_world`) gives `δ₀',
η₀', N₀` at the
tolerance `ε' = κ/(12(C_j+1))`; then `η` with `C_K η` below `c δ₀'/2, c η₀'/2` and `T C_K η ≤ κ/24`,
the thin width
`δ = min(δ₁, F'⁻²)`, and `extraction` gives the final direction tolerance. For a geometry and an
initialization bound the size
threshold makes the errors `ε_n, π_n` small.

At one size `n`: on the extraction event the cap sum over the regular pieces is at most `ε_n N + T
|𝓘| + H` (`pathwise`, using
`pieceClip`) and, with the row discrepancy `D` (`rowConc_world`), `mBar c N ≤ ε_n N + T |𝓘| + H + D`
(`pointwise`); the
expectation (`integral_combine`) gives `mBar c N / 2 ≤ K + a + b`, hence `mBar ≤ ζ`. The second
bound is
`min(x⁺, T) ≤ w(x) + x⁻` (`min_max_le_capWeight_add`) with `link_negPart_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.OneCapAux


/-- The tail field `J_z = Y_z + c_S + 2 ∑_{|b - z|_∞ ≤ 3K} E_b` of `tailLoss`, as a function of the
world.
-/
noncomputable abbrev Jfield {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f :
  FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (S rObs K Hw : ℕ) (cS : ℝ) :
    ℤ × ℤ → World π.U (Bool × ℤ) → ℝ≥0∞ :=
  AccessJIidAux.field π ⟨S, rObs, K, Hw, 24, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ cS

private theorem exists_thinWidth {η₁ δ₀' η₀' c ζ CK T : ℝ}
    (hη₁ : 0 < η₁) (hδ₀' : 0 < δ₀') (hη₀' : 0 < η₀') (hc : 0 < c)
    (hκ : 0 < c * ζ) (hCK : 0 ≤ CK) (hT0 : 0 ≤ T) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ CK * η ≤ δ₀' * c / 2 ∧
      CK * η ≤ η₀' * c / 2 ∧ T * CK * η ≤ c * ζ / 24 := by
  refine ⟨min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
    (c * ζ / (24 * (T * CK + 1))))), by positivity, min_le_left _ _, ?_, ?_, ?_⟩
  · have h1 : min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
        (c * ζ / (24 * (T * CK + 1))))) ≤ δ₀' * c / (2 * (CK + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left h1 hCK).trans
      (mul_div_succ_le hCK (mul_pos hδ₀' hc).le two_pos)
  · have h1 : min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
        (c * ζ / (24 * (T * CK + 1))))) ≤ η₀' * c / (2 * (CK + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left h1 hCK).trans
      (mul_div_succ_le hCK (mul_pos hη₀' hc).le two_pos)
  · have h1 : min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
        (c * ζ / (24 * (T * CK + 1))))) ≤ c * ζ / (24 * (T * CK + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hT0 hCK)).trans
      (mul_div_succ_le (mul_nonneg hT0 hCK) hκ.le (by norm_num))

private theorem ae_link_finite {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → EReal} (hX : Measurable X) (hUpper : ∀ᵐ x ∂ν, X x < ⊤)
    (hNegative : (∫⁻ x, (-X x).toENNReal ∂ν) ≠ ⊤) :
    ∀ᵐ x ∂ν, X x ≠ ⊤ ∧ X x ≠ ⊥ := by
  have hAction : Measurable (fun e : EReal => (-e).toENNReal) :=
    (show Antitone (fun e : EReal => (-e).toENNReal) from
      fun _ _ h => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)).measurable
  filter_upwards [hUpper, ae_lt_top (hAction.comp hX) hNegative] with x hUpperX hLowerX
  refine ⟨hUpperX.ne, fun hBottom => ?_⟩
  change (-X x).toENNReal < ⊤ at hLowerX
  rw [hBottom] at hLowerX
  simp at hLowerX

private theorem row_coordinates {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    {q : ℕ} (hs : (g.s : ℝ) = 8000 / (q : ℝ)) :
    rowSpacing g = 1 / (q : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 - (g.s : ℝ) ^ 2 ∧
      1 - (g.s : ℝ) ^ 2 ≤ 1 := by
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    simpa using this
  refine ⟨?_, by nlinarith only [hs0, hs1], by nlinarith only [hs0, hs1]⟩
  unfold rowSpacing
  rw [hs]
  field_simp

private theorem row_error_le {δ N c j geometric statistical : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    (hj : c * N ≤ j) (hGeometric : geometric ≤ δ * c / 2) (hStatistical : statistical ≤ δ * c / 2) :
    (geometric + statistical) * N ≤ δ * j := calc
  (geometric + statistical) * N ≤ (δ * c) * N :=
    mul_le_mul_of_nonneg_right (by linarith only [hGeometric, hStatistical]) hN
  _ = δ * (c * N) := by ring
  _ ≤ δ * j := mul_le_mul_of_nonneg_left hj hδ

private theorem capIntegrability_and_positiveMean {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {q J : ℕ} {Q T C ζ : ℝ} {X : ℕ → Ω → ℝ}
    (hq : 0 < q) (hJ : 1 ≤ J) (hQ : 1 ≤ Q) (hT : 0 ≤ T)
    (hX : ∀ h, Measurable (X h))
    (hNeg : ∀ h, Integrable (fun x => max (-X h x) 0) ν ∧ ∫ x, max (-X h x) 0 ∂ν ≤ C)
    (hMean : (1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ∫ x, capWeight Q T J (X h x) ∂ν ≤ ζ) :
    (∀ h, Integrable (fun x => capWeight Q T J (X h x)) ν ∧
      Integrable (fun x => min (max (X h x) 0) T) ν) ∧
      (1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ∫ x, min (max (X h x) 0) T ∂ν ≤ C + ζ := by
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hCap h : Integrable (fun x => capWeight Q T J (X h x)) ν := by
    have hm := (capWeight_mono J hQ0 hT).measurable.comp (hX h)
    refine Integrable.of_bound hm.aestronglyMeasurable (Q * 2 ^ (J - 1) * T)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_capWeight_le hJ hQ hT _
  have hClipped h : Integrable (fun x => min (max (X h x) 0) T) ν := by
    have hm : Measurable (fun x => min (max (X h x) 0) T) :=
      ((hX h).max measurable_const).min measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable T (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) hT)]
    exact min_le_right _ _
  refine ⟨fun h => ⟨hCap h, hClipped h⟩, ?_⟩
  have hIntegral h : (∫ x, min (max (X h x) 0) T ∂ν) ≤ (∫ x, capWeight Q T J (X h x) ∂ν) + C := by
    obtain ⟨hI, hle⟩ := hNeg h
    calc (∫ x, min (max (X h x) 0) T ∂ν) ≤
        ∫ x, capWeight Q T J (X h x) + max (-X h x) 0 ∂ν :=
          integral_mono (hClipped h) ((hCap h).add hI)
            (fun x => min_max_le_capWeight_add hJ hQ0 hT _)
      _ = (∫ x, capWeight Q T J (X h x) ∂ν) + ∫ x, max (-X h x) 0 ∂ν := integral_add (hCap h) hI
      _ ≤ _ := add_le_add_right hle _
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  calc (1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ∫ x, min (max (X h x) 0) T ∂ν
      ≤ (1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ((∫ x, capWeight Q T J (X h x) ∂ν) + C) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hIntegral h) (by positivity)
    _ = (1 / (q : ℝ)) * ∑ h ∈ Finset.range q, (∫ x, capWeight Q T J (X h x) ∂ν) + C := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
        field_simp
    _ ≤ C + ζ := by linarith only [hMean]

private theorem cap_row_observations {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {q J : ℕ} {Q T β : ℝ} {X : ℤ → ℤ → Ω → EReal} {merge : ℤ → ℤ → Ω → Ω → Ω}
    (hCycle : q % 8000 = 1) (hq : 0 < q) (hJ : 1 ≤ J) (hQ : 1 ≤ Q) (hT : 0 ≤ T)
    (hX : ∀ i k, Measurable (X i k))
    (hLocal : ∀ i k, ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, X i k (merge i k x y) = X i k x)
    (hLaw : ∀ i k, ν.map (X i k) = ν.map (X 0 ((k - 8000 * i) % (q : ℤ)))) :
    let G := fun i k x => capWeight Q T J ((X i k x).toReal / β)
    let mean := (1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ∫ x, G 0 (h : ℤ) x ∂ν
    (∀ i k, Measurable (G i k)) ∧ (∀ i k x, |G i k x| ≤ Q * 2 ^ (J - 1) * T) ∧
      (∀ i k, ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, G i k (merge i k x y) = G i k x) ∧
      ∀ k start : ℤ,
        (∑ i ∈ Finset.Ico start (start + (q : ℤ)), ∫ x, G i k x ∂ν) = (q : ℝ) * mean := by
  dsimp only
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  refine ⟨fun i k => measurable_cap _ (hX i k) Q T J hQ0 hT β,
    fun _ _ _ => abs_capWeight_le hJ hQ hT _, ?_, ?_⟩
  · intro i k
    filter_upwards [hLocal i k] with x hx
    filter_upwards [hx] with y hy
    rw [hy]
  · intro k start
    let weight := fun (e : EReal) => capWeight Q T J (e.toReal / β)
    have hWeight : Measurable weight :=
      (capWeight_mono J hQ0 hT).measurable.comp (measurable_ereal_toReal.div_const β)
    have hResidue (i : ℤ) := integral_eq_of_map_eq ν _ _ (hX i k) (hX 0 _) weight hWeight (hLaw i k)
    change (∑ i ∈ Finset.Ico start (start + (q : ℤ)), ∫ x, weight (X i k x) ∂ν) =
      (q : ℝ) * ((1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ∫ x, weight (X 0 (h : ℤ) x) ∂ν)
    rw [Finset.sum_congr rfl (fun i _ => hResidue i),
      sum_residues q hCycle (fun h => ∫ x, weight (X 0 h x) ∂ν) start k]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp

private theorem discrepancy_budget {κ C N j : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hN : 0 ≤ N)
    (hj : j ≤ C * N) : κ / (12 * (C + 1)) * j ≤ κ * N / 12 := calc
  κ / (12 * (C + 1)) * j ≤ κ / (12 * (C + 1)) * (C * N) :=
    mul_le_mul_of_nonneg_left hj (by positivity)
  _ = C * (κ / (12 * (C + 1))) * N := by ring
  _ ≤ κ / 12 * N := mul_le_mul_of_nonneg_right (mul_div_succ_le hC hκ (by norm_num)) hN
  _ = κ * N / 12 := by ring

private theorem oneCap_main_part1 (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : (1 : ℝ) < p)
    (_hMoment : ∫⁻ (t : ℝ≥0), (↑t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : (F : Set ℝ≥0 → ℝ≥0∞) {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (μ : PlaneNorm)
    (_hμ : IsShapeNorm P μ) (f : FlatFace μ) (q_s : ℕ) (_hqs : q_s % (8000 : ℕ) = (1 : ℕ))
    (hqpos : (0 : ℕ) < q_s) (_r₀₀ _r₀ S rObs K Hw : ℕ) (cS a Hord c Cj CK δ₁ : ℝ) (m₀ : ℕ)
    (hc : (0 : ℝ) < c) (hCj : (0 : ℝ) < Cj) (hCK : (0 : ℝ) ≤ CK) (C : ℝ) (hC : (0 : ℝ) < C)
    (Cneg : ℝ) (hCneg : (0 : ℝ) < Cneg) (Q : ℝ)
    (_hQ : (↑(⌈(2 : ℝ) * (↑K : ℝ)⌉₊ + (4 : ℕ)) : ℝ) ≤ Q) (ζ : ℝ) (hζ : (0 : ℝ) < ζ)
    (hQ1 : (1 : ℝ) ≤ Q) (hQq : (↑(⌈(2 : ℝ) * (↑K : ℝ)⌉₊ + (3 : ℕ)) : ℝ) + (1 : ℝ) ≤ Q)
    (hκ : (0 : ℝ) < c * ζ) (F' : ℕ) (hF'1 : (1 : ℕ) ≤ F')
    (hF' : (12 : ℝ) * C / (c * ζ) ≤ (↑F' : ℝ)) (CF : ℝ) (hCF : (0 : ℝ) < CF) (T : ℝ)
    (_hT : max (1 : ℝ) (((24 : ℝ) * CF / (c * ζ)) ^ (2 : ℕ)) ≤ T) (J : ℕ) (hJ : (1 : ℕ) ≤ J)
    (hT1 : (1 : ℝ) ≤ T) (hT0 : (0 : ℝ) ≤ T) (hsqrtT : (24 : ℝ) * CF / (c * ζ) ≤ √T) (δ₀' η₀' : ℝ)
    (hδ₀' : (0 : ℝ) < δ₀') (hη₀' : (0 : ℝ) < η₀') (N₀ : ℕ) (η : ℝ) (hηpos : (0 : ℝ) < η)
    (hη2 : CK * η ≤ δ₀' * c / (2 : ℝ)) (hη3 : CK * η ≤ η₀' * c / (2 : ℝ))
    (hη4 : T * CK * η ≤ c * ζ / (24 : ℝ)) (g : RoadGeometry f)
    (E : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ) (εs πs : ℕ+ → ℝ) (_q'x _qT Nn' qn : ℕ+)
    (_hn' : ∀ (n : ℕ+), Nn' ≤ n → (↑qn : ℕ) ∣ (↑n : ℕ) → ∀ (π : RoadPair P g n), ∀ a < q_s, ∀ (j k
        : ℤ), ∫⁻ (x : World π.U (Bool × ℤ)), (-link π ((↑a : ℝ) * rowSpacing g) j k x).toENNReal
        ∂worldLaw P π.U (Bool × ℤ) ≤ ENNReal.ofReal (Cneg * π.value)) (_ql _qp Nt : ℕ+)
    (_ht' : ∀ (n : ℕ+), Nt ≤ n → ∀ (π : RoadPair P g n) (φ : ℝ) (j k : ℤ), ∀ᵐ (x : World π.U (Bool
        × ℤ)) ∂worldLaw P π.U (Bool × ℤ), link π φ j k x < ⊤) (Ne : ℕ+)
    (_hNe : ∀ (n : ℕ+), Ne ≤ n → εs n ≤ min (δ₀' * c / (2 : ℝ)) (min (η₀' * c / (2 : ℝ)) (c * ζ /
        ((24 : ℝ) * (T + (1 : ℝ)))))) (Nπ : ℕ+) (hNπ : ∀ (n : ℕ+), Nπ ≤ n → πs n ≤ (1 / 2 : ℝ))
    (Msz : ℕ) (_hMsz : max ((12 : ℝ) * CF / (c * ζ)) (max ((↑N₀ : ℝ) / c) (1 : ℝ)) ≤ (↑Msz : ℝ))
    (n : ℕ+) (π : RoadPair P g n) (_hq3 : (↑qn : ℕ) ∣ (↑n : ℕ)) (hn_π : Nπ ≤ n) (_hn_e : Ne ≤ n)
    (_hn_n : Nn' ≤ n) (_hn_S : (⟨Msz + (1 : ℕ), Nat.succ_pos Msz⟩ : { n : ℕ // (0 : ℕ) < n }) ≤ n)
    (_hn_t : Nt ≤ n) (_hnM : Msz + (1 : ℕ) ≤ (↑n : ℕ)) :
    let _aux3 : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ [_hPm : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ))] (_hβ1 : (1 : ℝ) ≤ π.value)
      (_hβ0 : (0 : ℝ) < π.value) (_hmeas : ∀ (φ : ℝ) (j k : ℤ), Measurable (link π φ j k))
      (_hnegint : ∀ a < q_s, ∀ (j k : ℤ), ∫⁻ (x : World π.U (Bool × ℤ)), (-link π ((↑a : ℝ) *
          rowSpacing g) j k x).toENNReal ∂worldLaw P π.U (Bool × ℤ) ≤ ENNReal.ofReal (Cneg *
          π.value))
      (_hltTop : ∀ (φ : ℝ) (j k : ℤ), ∀ᵐ (x : World π.U (Bool × ℤ)) ∂worldLaw P π.U (Bool × ℤ),
          link π φ j k x < ⊤)
      (_hfinAll : ∀ (j k : ℤ), ∀ᵐ (x : World π.U (Bool × ℤ)) ∂worldLaw P π.U (Bool × ℤ), link π (0
          : ℝ) j k x ≠ ⊤ ∧ link π (0 : ℝ) j k x ≠ ⊥),
    let Gf : ℤ → ℤ → World π.U (Bool × ℤ) → ℝ := fun (i k : ℤ) (x : World π.U (Bool × ℤ)) ↦
        capWeight Q T J ((link π (0 : ℝ) i k x).toReal / π.value)
    let mbar : ℝ := (1 : ℝ) / (↑q_s : ℝ) * ∑ h ∈ Finset.range q_s, ∫ (x : World π.U (Bool × ℤ)),
        Gf (0 : ℤ) (↑h : ℤ) x ∂worldLaw P π.U (Bool × ℤ)
    ∀ (W : ℤ → ℤ → World π.U (Bool × ℤ) → ℝ)
      (_hWae : ∀ (i k : ℤ), W i k =ᵐ[worldLaw P π.U (Bool × ℤ)] Gf i k)
      (_hGood : ∀ᵐ (x : World π.U (Bool × ℤ)) ∂worldLaw P π.U (Bool × ℤ), (∀ (j k : ℤ), link π (0
          : ℝ) j k x ≠ ⊤ ∧ link π (0 : ℝ) j k x ≠ ⊥) ∧ ∀ (i k : ℤ), W i k x = Gf i k x) (Nn : ℕ)
      (jn : ℕ) (_hNn : (↑n : ℕ) ^ (2 : ℕ) ≤ Nn) (_hj1 : c * (↑Nn : ℝ) ≤ (↑jn : ℝ))
      (_hj2 : (↑jn : ℝ) ≤ Cj * (↑Nn : ℝ)) (Ω : Set (World π.U (Bool × ℤ)))
      (_hΩm : MeasurableSet Ω)
      (_hΩπ : (worldLaw P π.U (Bool × ℤ) : Set (World π.U (Bool × ℤ)) → ℝ≥0∞) Ωᶜ ≤ ENNReal.ofReal
          (πs n))
      (_hΩx : ∀ x ∈ Ω, ∃ (m' : ℕ) (R : Finset ℕ) (I : Finset ℕ) (v : ℕ → ℕ) (qq : ℕ → ℕ) (kk : ℕ →
          ℤ) (rows : ℕ → ℤ) (z : ℕ → ℤ × ℤ) (cost : ℕ → ℝ), R ⊆ Finset.range m' ∧ I ⊆ Finset.range
          m' \ R ∧ ∑ i ∈ Finset.range m' \ R, cost i ≤ εs n * (↑Nn : ℝ) ∧ (∃ (l : List (ℤ × ℤ)), l
          = List.map z (List.filter (fun (i : ℕ) ↦ decide (i ∉ R)) (List.range m')) ∧ (∀ (k : ℤ ×
          ℤ), List.count k l ≤ m₀) ∧ List.Pairwise (fun (u w : ℤ × ℤ) ↦ ∀ (i : Fin (2 : ℕ)), -Hord
          ≤ (E⁻¹ *ᵥ (cellCoord w - cellCoord u)) i) l ∧ ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) (0 :
          Fin (2 : ℕ)) ∧ (E⁻¹ *ᵥ cellCoord k) (0 : Fin (2 : ℕ)) ≤ a * (↑Nn : ℝ) + Hord ∧ -Hord ≤
          (E⁻¹ *ᵥ cellCoord k) (1 : Fin (2 : ℕ)) ∧ (E⁻¹ *ᵥ cellCoord k) (1 : Fin (2 : ℕ)) ≤ min δ₁
          ((1 : ℝ) / (↑F' : ℝ) ^ (2 : ℕ)) * (↑Nn : ℝ) + Hord) ∧ (↑I.card : ℝ) ≤ (CK * η + εs n) *
          (↑Nn : ℝ) ∧ (∀ i ∈ Finset.range m' \ (R ∪ I), qq i ≤ ⌈(2 : ℝ) * (↑K : ℝ)⌉₊ + (3 : ℕ) ∧ ∑
          ν ∈ Finset.range (qq i), link π (0 : ℝ) (↑(v i + ν) : ℤ) (kk i) x ≤ (↑(π.value * cost i)
          : EReal) ∧ ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i) ∧ (∀ i ∈ Finset.range m' \
          (R ∪ I), ∀ i' ∈ Finset.range m' \ (R ∪ I), i < i' → v i + qq i ≤ v i') ∧ c * (↑Nn : ℝ) ≤
          (↑(∑ i ∈ Finset.range m' \ (R ∪ I), qq i) : ℝ) ∧ (↑(Finset.range jn \ (Finset.range m' \
          (R ∪ I)).biUnion fun (i : ℕ) ↦ Finset.Ico (v i) (v i + qq i)).card : ℝ) ≤ (CK * η + εs
          n) * (↑Nn : ℝ) ∧ (↑(|rows (0 : ℕ)| + ∑ i ∈ Finset.Ico (1 : ℕ) jn, |rows i - rows (i - (1
          : ℕ))|) : ℝ) ≤ (CK * η + εs n) * (↑Nn : ℝ) ∧ ∀ i ∈ Finset.range m' \ R, ENNReal.ofReal
          (max (-cost i) (0 : ℝ)) ≤ ENNReal.ofReal (accessField π S rObs (z i) x) + ENNReal.ofReal
          cS + (2 : ℝ≥0∞) * ∑ b ∈ Finset.Icc ((z i).1 - (3 : ℤ) * (↑K : ℤ)) ((z i).1 + (3 : ℤ) *
          (↑K : ℤ)) ×ˢ Finset.Icc ((z i).2 - (3 : ℤ) * (↑K : ℤ)) ((z i).2 + (3 : ℤ) * (↑K : ℤ)),
          cutExcess π { S := S, rObs := rObs, K := K, H := Hw, m := (24 : ℕ), aₙ := π.value +
          (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ) : AccessParams } b x) (_hNn1 : (1 : ℕ) ≤ Nn)
      (_hNnM : Msz + (1 : ℕ) ≤ Nn) (_hNnR1 : (1 : ℝ) ≤ (↑Nn : ℝ))
      (_hNnR : max ((12 : ℝ) * CF / (c * ζ)) (max ((↑N₀ : ℝ) / c) (1 : ℝ)) ≤ (↑Nn : ℝ))
      (H : World π.U (Bool × ℤ) → ℝ≥0∞) (_hHm : Measurable H)
      (_hHint : ∫⁻ (x : World π.U (Bool × ℤ)), H x ∂worldLaw P π.U (Bool × ℤ) ≤ ENNReal.ofReal (C
          * (↑Nn : ℝ) / (↑F' : ℝ) + CF + CF * ((↑Nn : ℝ) + (1 : ℝ)) / √T))
      (_hHle : ∀ (x : World π.U (Bool × ℤ)) (l : List (ℤ × ℤ)), ((∀ (k : ℤ × ℤ), List.count k l ≤
          m₀) ∧ List.Pairwise (fun (u v : ℤ × ℤ) ↦ ∀ (i : Fin (2 : ℕ)), -Hord ≤ (E⁻¹ *ᵥ (cellCoord
          v - cellCoord u)) i) l ∧ ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) (0 : Fin (2 : ℕ)) ∧ (E⁻¹
          *ᵥ cellCoord k) (0 : Fin (2 : ℕ)) ≤ a * (↑Nn : ℝ) + Hord ∧ -Hord ≤ (E⁻¹ *ᵥ cellCoord k)
          (1 : Fin (2 : ℕ)) ∧ (E⁻¹ *ᵥ cellCoord k) (1 : Fin (2 : ℕ)) ≤ min δ₁ ((1 : ℝ) / (↑F' : ℝ)
          ^ (2 : ℕ)) * (↑Nn : ℝ) + Hord) → tailSum (fun (z : ℤ × ℤ) ↦ Jfield π S rObs K Hw cS z x)
          T l ≤ H x) (D : World π.U (Bool × ℤ) → ℝ≥0∞)
      (_hDint : ∫⁻ (x : World π.U (Bool × ℤ)), D x ∂worldLaw P π.U (Bool × ℤ) ≤ ENNReal.ofReal (c
          * ζ / ((12 : ℝ) * (Cj + (1 : ℝ))) * (↑jn : ℝ)))
      (_hDle : ∀ (x : World π.U (Bool × ℤ)) (k : ℕ → ℤ) (O : Finset ℕ), O ⊆ Finset.range jn ∧
          (↑(|k (0 : ℕ)| + ∑ i ∈ Finset.Ico (1 : ℕ) jn, |k i - k (i - (1 : ℕ))|) : ℝ) ≤ δ₀' * (↑jn
          : ℝ) ∧ (↑O.card : ℝ) ≤ η₀' * (↑jn : ℝ) → ENNReal.ofReal |∑ i ∈ Finset.range jn \ O, (W
          (↑i : ℤ) (k i) x - mbar)| ≤ D x)
      (_hεn : εs n ≤ min (δ₀' * c / (2 : ℝ)) (min (η₀' * c / (2 : ℝ)) (c * ζ / ((24 : ℝ) * (T + (1
          : ℝ)))))),
    (∀ h < q_s, ∀ᵐ (x : World π.U (Bool × ℤ)) ∂worldLaw P π.U (Bool × ℤ), link π (0 : ℝ) (0 : ℤ)
        (↑h : ℤ) x ≠ ⊤ ∧ link π (0 : ℝ) (0 : ℤ) (↑h : ℤ) x ≠ ⊥) ∧ (∀ h < q_s, Integrable (fun (x :
        World π.U (Bool × ℤ)) ↦ capWeight Q T J ((link π (0 : ℝ) (0 : ℤ) (↑h : ℤ) x).toReal /
        π.value)) (worldLaw P π.U (Bool × ℤ)) ∧ Integrable (fun (x : World π.U (Bool × ℤ)) ↦ min
        (max ((link π (0 : ℝ) (0 : ℤ) (↑h : ℤ) x).toReal / π.value) (0 : ℝ)) T) (worldLaw P π.U
        (Bool × ℤ))) ∧ (1 : ℝ) / (↑q_s : ℝ) * ∑ h ∈ Finset.range q_s, ∫ (x : World π.U (Bool ×
        ℤ)), capWeight Q T J ((link π (0 : ℝ) (0 : ℤ) (↑h : ℤ) x).toReal / π.value) ∂worldLaw P
        π.U (Bool × ℤ) ≤ ζ ∧ (1 : ℝ) / (↑q_s : ℝ) * ∑ h ∈ Finset.range q_s, ∫ (x : World π.U (Bool
        × ℤ)), min (max ((link π (0 : ℝ) (0 : ℤ) (↑h : ℤ) x).toReal / π.value) (0 : ℝ)) T
        ∂worldLaw P π.U (Bool × ℤ) ≤ Cneg + ζ := by
  intro _ hPm hβ1 hβ0 hmeas hnegint hltTop hfinAll Gf mbar W hWae hGood Nn jn hNn hj1 hj2 Ω hΩm
    hΩπ hΩx hNn1 hNnM hNnR1 hNnR H hHm hHint hHle D hDint hDle hεn
  have hep : max (εs n) 0 ≤ c * ζ / (24 * (T + 1)) :=
    max_le (hεn.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
  have hNn0 : (0 : ℝ) ≤ Nn := by linarith only [hNnR1]
  have hvarb := row_error_le hδ₀'.le hNn0 hj1 hη2 (hεn.trans (min_le_left _ _))
  have hombd := row_error_le hη₀'.le hNn0 hj1 hη3
    (hεn.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hepn : 0 ≤ max (εs n) 0 := le_max_right _ _
  have hCKη : 0 ≤ CK * η := mul_nonneg hCK hηpos.le
  -- the pointwise inequality on the extraction event
  have hmain : 0 < mbar → mbar ≤ ζ := by
    intro hmb
    have hpt : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), x ∈ Ω →
        ENNReal.ofReal (mbar * (c * Nn)) ≤
          ENNReal.ofReal (max (εs n) 0 * Nn + T * ((CK * η + max (εs n) 0) * Nn)) + H x + D x := by
      filter_upwards [hGood] with x hx hxΩ
      obtain ⟨hfinx, hWx⟩ := hx
      obtain ⟨m', R, I, v, qq, kk, rows, z, cost, hR, hI, hcost, ⟨l, hl, hcount, hpair, hmem⟩,
        hcard, hq,
        hdisj, hSq, hOm, hVar, hJz⟩ := hΩx x hxΩ
      have hH : tailSum (fun w => Jfield π S rObs K Hw cS w x) T
          (((List.range m').filter (fun i => decide (i ∉ R))).map z) ≤ H x := by
        rw [← hl]; exact hHle x l ⟨hcount, hpair, hmem⟩
      exact pointwise Q T J (⌈2 * (K : ℝ)⌉₊ + 3) hJ hT0 hQq π.value hβ0 (fun c r => link π 0 c r x)
        hfinx
        (fun c r => W c r x) (fun c r => hWx c r) m' jn R I hI v qq kk rows z
          cost
        (fun w => Jfield π S rObs K Hw cS w x) (max (εs n) 0 * Nn) ((CK * η + max (εs n) 0) * Nn)
        (mul_nonneg hepn hNn0) (mul_nonneg (add_nonneg hCKη hepn) hNn0)
        (hcost.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNn0))
        (hcard.trans (mul_le_mul_of_nonneg_right (by linarith only [le_max_left (εs n) 0]) hNn0))
        hq hdisj hJz mbar (c * Nn) hmb hSq (H x) (D x) hH
        (hDle x rows _ ⟨Finset.sdiff_subset, hVar.trans hvarb, hOm.trans hombd⟩)
    have hcomb := integral_combine (worldLaw P π.U (Bool × ℤ)) Ω hΩm (max (πs n) 0)
      (hΩπ.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (le_max_right _ _)
      (max_le (hNπ n hn_π) (by norm_num)) H D hHm (C * Nn / F' + CF + CF * (Nn + 1) / Real.sqrt T)
      (c * ζ / (12 * (Cj + 1)) * jn) (max (εs n) 0 * Nn + T * ((CK * η + max (εs n) 0) * Nn))
      (mbar * (c * Nn)) (by positivity) (by positivity)
      (add_nonneg (mul_nonneg hepn hNn0) (mul_nonneg hT0 (mul_nonneg (add_nonneg hCKη hepn) hNn0)))
      hHint hDint hpt
    exact bound_final hc hζ (by linarith only [hNnR1]) (bound_K hT0 hep hη4 hNn0)
      (bound_tail hCF (by exact_mod_cast hF'1) hκ hNnR1 hF' ((le_max_left _ _).trans hNnR) hsqrtT)
      (discrepancy_budget hCj.le hκ.le hNn0 hj2) hcomb
  have hmbζ : mbar ≤ ζ := by
    by_cases hmb : 0 < mbar
    · exact hmain hmb
    · linarith only [hmb, hζ]
  have hneg : ∀ h : ℕ, Integrable (fun x => max (-((link π 0 0 (h : ℤ) x).toReal / π.value)) 0)
      (worldLaw P π.U (Bool × ℤ)) ∧ ∫ x, max (-((link π 0 0 (h : ℤ) x).toReal / π.value)) 0
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ Cneg := by
    intro h
    have h1 := hnegint 0 hqpos 0 h
    simp only [Nat.cast_zero, zero_mul] at h1
    exact negPart_bound _ (link π 0 0 (h : ℤ)) (hmeas 0 0 _) (hfinAll 0 h) π.value hβ0 Cneg
      hCneg.le h1
  have hMeanBound : (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
      ∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value)
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ ζ := hmbζ
  have hMeasure : ∀ h : ℕ, Measurable (fun x => (link π 0 0 (h : ℤ) x).toReal / π.value) :=
    fun h => (measurable_ereal_toReal.comp (hmeas 0 0 h)).div_const _
  obtain ⟨hIntegrable, hClipped⟩ := capIntegrability_and_positiveMean (worldLaw P π.U (Bool × ℤ))
    hqpos hJ hQ1 hT0 hMeasure hneg hMeanBound
  exact ⟨fun h _ => hfinAll 0 h, fun h _ => hIntegrable h, hMeanBound, hClipped⟩

theorem oneCap_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ Q₀ C_X : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C_X ∧ ∀ Q : ℝ, Q₀ ≤
      Q → ∀ ζ : ℝ, 0 < ζ →
      ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, T_min ≤ T → ∀ J : ℕ, 1 ≤ J →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          NearFaceEndpoints δ g →
          ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
            ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤ B n →
              letI := worldMeasurableSpace π.U (Bool × ℤ)
              (∀ h : ℕ, h < q_s → ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
                link π 0 0 (h : ℤ) x ≠ ⊤ ∧ link π 0 0 (h : ℤ) x ≠ ⊥) ∧
              (∀ h : ℕ, h < q_s →
                Integrable (fun x => capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value))
                    (worldLaw P π.U (Bool × ℤ)) ∧
                  Integrable (fun x => min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T)
                    (worldLaw P π.U (Bool × ℤ))) ∧
              (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
                  ∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value)
                    ∂(worldLaw P π.U (Bool × ℤ)) ≤ ζ ∧
              (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
                  ∫ x, min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T
                    ∂(worldLaw P π.U (Bool × ℤ)) ≤ C_X + ζ := by
  classical
  obtain ⟨δE, hδE, hext⟩ := extraction P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δT, hδT, htail⟩ := tailLoss P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δN, hδN, hneg⟩ := link_negPart_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δL, hδL, R₀, hR₀, hloc⟩ := link_locality P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨S₀, hph⟩ := phasesLocality P F hPF p hp hMoment hAtom μ hμ f
  have hδ₀pos : 0 < min δE (min δT (min δN δL)) := lt_min hδE (lt_min hδT (lt_min hδN hδL))
  refine ⟨min δE (min δT (min δN δL)), hδ₀pos, fun q_s hqs => ?_⟩
  have hqpos : 0 < q_s := by omega
  have hqR : (0 : ℝ) < (q_s : ℝ) := by exact_mod_cast hqpos
  -- the structural constants of the extraction, at the geometric threshold of `tailLoss`
  obtain ⟨r₀₀, htail₁⟩ := htail q_s hqs
  obtain ⟨r₀, S, rObs, K, Hw, m, hr₀, hm, hHw, hK, hrObs, hEven, hS, cS, hcS, 𝓔, h𝓔c, h𝓔d, a, Hord,
    c, Cj, CK,
    δ₁, η₁, m₀, ha, hHord, hm₀, hc, hCj, hCK, hδ₁, hη₁, hgeo⟩ := hext q_s hqs r₀₀
  subst hm
  obtain ⟨C, hC, htail₂⟩ := htail₁ r₀ hr₀ S rObs K Hw 24 (by norm_num) hHw hK hrObs hEven hS cS hcS
    𝓔 h𝓔c h𝓔d
    a Hord ha hHord m₀ hm₀
  obtain ⟨Cneg, hCneg, hneg₁⟩ := hneg q_s hqs
  refine ⟨((⌈2 * (K : ℝ)⌉₊ + 4 : ℕ) : ℝ), Cneg, by exact_mod_cast (by omega : 1 ≤ ⌈2 * (K : ℝ)⌉₊ +
    4),
    hCneg.le, fun Q hQ ζ hζ => ?_⟩
  have hQ1 : 1 ≤ Q := le_trans (by exact_mod_cast (by omega : 1 ≤ ⌈2 * (K : ℝ)⌉₊ + 4)) hQ
  have hQ0 : 0 ≤ Q := by linarith
  have hQq : (((⌈2 * (K : ℝ)⌉₊ + 3 : ℕ) : ℝ)) + 1 ≤ Q := by push_cast at hQ ⊢; linarith
  -- the constants of the tail loss
  have hκ : 0 < c * ζ := mul_pos hc hζ
  obtain ⟨F', hF'1, hF'⟩ : ∃ F' : ℕ, 1 ≤ F' ∧ 12 * C / (c * ζ) ≤ (F' : ℝ) :=
    ⟨⌈12 * C / (c * ζ)⌉₊ + 1, by omega, by
      have := Nat.le_ceil (12 * C / (c * ζ)); push_cast; linarith⟩
  obtain ⟨CF, hCF, htail₃⟩ := htail₂ F' hF'1
  refine ⟨max 1 ((24 * CF / (c * ζ)) ^ 2), lt_of_lt_of_le one_pos (le_max_left _ _), fun T hT J hJ
    => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 ≤ T := by linarith
  have hsqrtT : 24 * CF / (c * ζ) ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hT)
  -- the observation bound, the tolerance of Lemma 6.4 and the row tolerances
  have hB₀ : 0 ≤ Q * 2 ^ (J - 1) * T := by positivity
  have hCj1 : 0 < Cj + 1 := by linarith
  have hε' : 0 < c * ζ / (12 * (Cj + 1)) := by positivity
  have hσpos : 0 < 1 / (q_s : ℝ) := by positivity
  obtain ⟨δ₀', η₀', hδ₀', hη₀', N₀, hRC⟩ := rowConc_world (f := f) P hPF.1 ⟨q_s, hqpos⟩ (Q * 2 ^ (J
    - 1) * T) R₀
    (1 / (q_s : ℝ)) (1 / 2) 1 hB₀ hR₀ hσpos (by norm_num) (by norm_num) _ hε'
  obtain ⟨η, hηpos, hη1, hη2, hη3, hη4⟩ :=
    exists_thinWidth hη₁ hδ₀' hη₀' hc hκ hCK hT0
  have hδth : 0 < min δ₁ (1 / (F' : ℝ) ^ 2) := lt_min hδ₁ (by
    have : (0 : ℝ) < F' := by exact_mod_cast hF'1
    positivity)
  obtain ⟨δ_dir, hδdir, hδdir₀, hgeo'⟩ := hgeo (min δ₁ (1 / (F' : ℝ) ^ 2)) hδth (min_le_left _ _) η
    hηpos hη1
  refine ⟨min δ_dir (min δE (min δT (min δN δL))), lt_min hδdir hδ₀pos, min_le_right _ _,
    fun g hgs hnear B hB => ?_⟩
  have hnearD : NearFaceEndpoints δ_dir g := hnear.mono (min_le_left _ _)
  have hnearE : ∀ δ' : ℝ, min δE (min δT (min δN δL)) ≤ δ' → NearFaceEndpoints δ' g := fun δ' h =>
    hnear.mono ((min_le_right _ _).trans h)
  obtain ⟨E, hE𝓔, hgeoB⟩ := hgeo' g hgs hnearD
  obtain ⟨εs, πs, hεs, hπs, N₀x, q'x, hx⟩ := hgeoB B hB
  obtain ⟨qT, NT, hT'⟩ := htail₃ g hgs (hnearE _ ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Nn', qn, hn'⟩ := hneg₁ g hgs
    (hnearE _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨Nl, ql, hl'⟩ := hloc q_s hqs g hgs
    (hnearE _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨Np, qp, hp'⟩ := hph g q_s hqs hgs
  obtain ⟨Nt, ht'⟩ := link_lt_top P F hPF p hp hMoment hAtom μ hμ f g
  -- thresholds for the sequences `ε_n`, `π_n` and for the size `N`
  have hε₁ : 0 < min (δ₀' * c / 2) (min (η₀' * c / 2) (c * ζ / (24 * (T + 1)))) := by positivity
  obtain ⟨Ne, hNe⟩ := eventually_le_pnat εs hεs hε₁
  obtain ⟨Nπ, hNπ⟩ := eventually_le_pnat πs hπs (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Msz, hMsz⟩ : ∃ M : ℕ, max (12 * CF / (c * ζ)) (max ((N₀ : ℝ) / c) 1) ≤ (M : ℝ) :=
    exists_nat_ge _
  refine ⟨max (max (max N₀x Nπ) (max Ne NT)) (max (max Nn' Nl) (max (max Np Nt) ⟨Msz + 1,
    Nat.succ_pos _⟩)),
    q'x * qT * qn * ql * qp, fun n hn hq π hπ => ?_⟩
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := pnat_dvd5 _ _ _ _ _ n hq
  obtain ⟨early, late⟩ := max_le_iff.mp hn
  obtain ⟨earlyPairs, timePair⟩ := max_le_iff.mp early
  obtain ⟨hn_x, hn_π⟩ := max_le_iff.mp earlyPairs
  obtain ⟨hn_e, hn_T⟩ := max_le_iff.mp timePair
  obtain ⟨linksPair, last⟩ := max_le_iff.mp late
  obtain ⟨hn_n, hn_l⟩ := max_le_iff.mp linksPair
  obtain ⟨phasePair, hn_S⟩ := max_le_iff.mp last
  obtain ⟨hn_p, hn_t⟩ := max_le_iff.mp phasePair
  have hnM : Msz + 1 ≤ (n : ℕ) := hn_S
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have hPm : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) :=
    WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hβ1 : 1 ≤ π.value := ExtractionCoarseAux.value_ge_one P F hPF p hp hMoment hAtom μ hμ f π
  have hβ0 : 0 < π.value := by linarith
  obtain ⟨hmeas, hlaw, -⟩ := hp' n hn_p hq5 π
  -- all links are almost surely finite
  have hnegint := hn' n hn_n hq3 π
  have hltTop := ht' n hn_t π
  have hfinAll : ∀ j k : ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      link π 0 j k x ≠ ⊤ ∧ link π 0 j k x ≠ ⊥ := by
    intro j k
    have hmoment := hnegint 0 hqpos j k
    simp only [Nat.cast_zero, zero_mul] at hmoment
    exact ae_link_finite (hmeas 0 j k) (hltTop 0 j k)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmoment)
  let Gf := fun i k x => capWeight Q T J ((link π 0 i k x).toReal / π.value)
  let mbar := (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
    ∫ x, Gf 0 (h : ℤ) x ∂(worldLaw P π.U (Bool × ℤ))
  have hlocZero (i k : ℤ) := hl' n hn_l hq4 π 0 hqpos i k
  simp only [Nat.cast_zero, zero_mul] at hlocZero
  have hlawZero (i k : ℤ) := hlaw 0 i k le_rfl (by exact_mod_cast hqpos)
  simp only [Int.cast_zero, zero_mul, sub_zero] at hlawZero
  obtain ⟨hGm, hGb, hGloc, hmean⟩ := cap_row_observations (worldLaw P π.U (Bool × ℤ))
    (X := link π 0) (merge := fun i k => mergeWorld (linkRegion g n R₀ i k)) (β := π.value)
    hqs hqpos hJ hQ1 hT0 (hmeas 0) hlocZero hlawZero
  obtain ⟨hσg, hd1, hd2⟩ := row_coordinates g hgs
  obtain ⟨W, hWae, hWbd⟩ := hRC g n π hσg hd1 hd2 Gf hGm hGb hGloc mbar hmean
  have hGood : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), (∀ j k : ℤ, link π 0 j k x ≠ ⊤ ∧ link π 0 j k x ≠
    ⊥) ∧
      ∀ i k : ℤ, W i k x = Gf i k x :=
    (ae_all_iff.2 fun j => ae_all_iff.2 fun k => hfinAll j k).and
      (ae_all_iff.2 fun i => ae_all_iff.2 fun k => hWae i k)
  -- the extraction event and the tail field
  obtain ⟨Nn, jn, hNn, hj1, hj2, Ω, hΩm, hΩπ, hΩx⟩ := hx n hn_x hq1 π hπ
  have hNn1 : 1 ≤ Nn := (Nat.one_le_pow _ _ n.pos).trans hNn
  have hNnM : Msz + 1 ≤ Nn := hnM.trans ((Nat.le_self_pow two_ne_zero _).trans hNn)
  have hNnR1 : (1 : ℝ) ≤ Nn := by exact_mod_cast hNn1
  have hNnR : max (12 * CF / (c * ζ)) (max ((N₀ : ℝ) / c) 1) ≤ (Nn : ℝ) :=
    hMsz.trans (by exact_mod_cast (by omega : Msz ≤ Nn))
  have hN₀jn : N₀ ≤ jn := by
    have h1 : (N₀ : ℝ) / c ≤ Nn := (le_max_left _ _).trans ((le_max_right _ _).trans hNnR)
    have h2 : (N₀ : ℝ) ≤ jn := by
      rw [div_le_iff₀ hc] at h1
      linarith only [h1, hj1]
    exact_mod_cast h2
  have htailn := hT' n hq2 hn_T π E hE𝓔 Nn hNn1 (min δ₁ (1 / (F' : ℝ) ^ 2)) hδth.le (min_le_right _
    _) T hT1
  obtain ⟨H, hHm, hHint, hHle⟩ := tail_package (worldLaw P π.U (Bool × ℤ)) (Jfield π S rObs K Hw cS)
    (fun z => AccessJIidAux.measurable_field π _ cS z) T _ _ htailn
  have hRCapp := hWbd jn hN₀jn
  obtain ⟨D, hDint, hDle⟩ := disc_package (worldLaw P π.U (Bool × ℤ)) _ _ _ hRCapp
  -- the sizes of the error terms
  have hεn : εs n ≤ min (δ₀' * c / 2) (min (η₀' * c / 2) (c * ζ / (24 * (T + 1)))) := hNe n hn_e
  exact oneCap_main_part1 P F hPF p hp hMoment hAtom μ hμ f q_s hqs hqpos r₀₀ r₀ S rObs K Hw cS a
    Hord c Cj CK δ₁ m₀ hc hCj hCK C hC Cneg hCneg Q hQ ζ hζ hQ1 hQq hκ F' hF'1 hF' CF hCF T hT J
    hJ hT1 hT0 hsqrtT δ₀' η₀' hδ₀' hη₀' N₀ η hηpos hη2 hη3 hη4 g E εs πs q'x qT Nn' qn hn' ql qp
    Nt ht' Ne hNe Nπ hNπ Msz hMsz n π hq3 hn_π hn_e hn_n hn_S hn_t hnM hβ1 hβ0 hmeas hnegint
    hltTop hfinAll W hWae hGood Nn jn hNn hj1 hj2 Ω hΩm hΩπ hΩx hNn1 hNnM hNnR1 hNnR H hHm hHint
    hHle D hDint hDle hεn

end AhlbergHoffman.Strict.Improvement.OneCapAux
