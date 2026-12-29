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
public import Mathlib.Probability.IdentDistrib
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJIidAux

/-!
# The tail field `J_z = Y_z + E'_z` is iid on each translate

Source: Part V, Section 8.3: "On each translate of `S ℤ²`, the `J_z` are iid because both summands
use inputs within
`7K + r_obs + H_m + r_0 + 12 < S/2 - 1` of `z` and their rules commute with integer cell
translations. There may be dependence
between the summands at the same site." Here `J_z = Y_z + E'_z` with `Y_z = accessField` (Part V,
(7.1)) and
`E'_z = c_S + 2 ∑_{|b - z|_∞ ≤ 3K} E_b` (`links:piece-lower-bound`, Part V, Section 8.3: "`E'_z` is
a constant plus a fixed finite sum of the
wall bounds `(access:cut-tail)`"; the proof gives `E'_z = C_S + 2 ∑_{|b-z|_∞ ≤ 3K} E_b`), `E_b =
cutExcess` with the access
parameters `⟨S, r_obs, K, H, m, β + n^{9/10}⟩` (Part V, Section 7.3). The constant `c_S` is an
arbitrary nonnegative real (quantified after the access parameters, since the constant of
`accounting`
depends on them, and so that `r₀₀` does not depend on it) (the proof of
`links:piece-lower-bound` uses the constant `C_S` of `accounting`), and `J` is `ℝ≥0∞`-valued (the
cut excess is `ℝ≥0∞`-valued);
it is almost surely finite. Conclusions: every `J_z` is measurable, they are almost surely all
finite, on each translate
`Λ_c = {z : S ∣ z - c}` they are independent, and any two have the same law.
Proof: the `Y` part is `accessField_iid`; the cut-excess part needs the locality of the cut control:
`E_b` reads only inputs
within `4K + r_obs + H_m + r_0 + 12` of `b` (Part V, Section 7.3 and (7.6): the cut control
`V_{b,W}` is a function of the wall bounds `U_{z,W}`,
`|z - b|_∞ ≤ 4K`, and of the gauge and raw suprema over the occurrence window of the candidate
walls), together with integer
translation covariance of the world law (`markedGauge_translate`, and the translation of the private
arrays) and
`prepare_law`; finiteness is `cutTail`. Measurability includes that of the suprema over the
(continuous)
occurrence windows, which are suprema of continuous piecewise affine functions of the occurrence
coordinate.
Constants as in `collection`, uniform over the geometries with `NearFaceEndpoints δ₀ g` (the two
orientations, see
`oneCap`): `r₀₀` and `δ₀` do not depend on `g` (Part V, Section 7 and (8.11), convention U).
Uses `accessField_iid`, `cutExcess_local` (locality of `E_b` and of the selected wall),
`cutExcess_stationary`
(translation covariance and identical distribution of the process `(Y, E, selected indices)`),
`cutTail` (finiteness).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- On each translate of `S ℤ²` the tail field `J_z = Y_z + c_S + 2 ∑_{|b-z|_∞ ≤ 3K} E_b` is iid
(Part V, Section 8.3).
-/
theorem accessJ_iid
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs K Hw m
      : ℕ, 4 < m → Hw = 4 * (m + 2) →
      20 * (Hw + r₀ + 10) < K → rObs = 4 * K + 2 * r₀ + 10 → Even S → 100 * (rObs + r₀) < S →
      ∀ cS : ℝ, 0 ≤ cS → ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
        NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
        let J : ℤ × ℤ → World π.U (Bool × ℤ) → ℝ≥0∞ := fun z x =>
          ENNReal.ofReal (accessField π S rObs z x) + ENNReal.ofReal cS +
            2 * ∑ b ∈ Finset.Icc (z.1 - 3 * (K : ℤ)) (z.1 + 3 * (K : ℤ)) ×ˢ
                Finset.Icc (z.2 - 3 * (K : ℤ)) (z.2 + 3 * (K : ℤ)),
              cutExcess π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b x
        (∀ z : ℤ × ℤ, Measurable (J z)) ∧
        (∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ z : ℤ × ℤ, J z x < ⊤) ∧
        (∀ c : ℤ × ℤ,
          iIndepFun (fun z : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} => J z.val)
            (worldLaw P π.U (Bool × ℤ))) ∧
        ∀ c z z' : ℤ × ℤ, (S : ℤ) ∣ z.1 - c.1 → (S : ℤ) ∣ z.2 - c.2 →
          (S : ℤ) ∣ z'.1 - c.1 → (S : ℤ) ∣ z'.2 - c.2 →
          IdentDistrib (J z) (J z') (worldLaw P π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) := by
  classical
  obtain ⟨δ₀, hδ₀, htail⟩ := cutTail P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, fun q_s _hqs => ?_⟩
  obtain ⟨r₀₀, hr₀₀⟩ := htail ((8000 : ℚ) / q_s)
  refine ⟨r₀₀, fun r₀ hr₀ S rObs K Hw m hm hHw hK hrObs hEven hS cS _hcS g hgs hNear => ?_⟩
  have hgs' : g.s = (8000 : ℚ) / q_s := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hgs
  obtain ⟨C, _hC, hC⟩ := hr₀₀ r₀ hr₀ S rObs K Hw m hm hHw hK hrObs hEven hS
  obtain ⟨qt, Nt, ht⟩ := hC g hgs' hNear
  obtain ⟨ql, hl⟩ := GridCornerPotentialMeanAux.exists_lattice_period g
  let Ng : ℕ+ := ⟨⌈2 * latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩
  refine ⟨qt * ql, max Nt Ng, fun n hqn hn π => ?_⟩
  have hqt : (qt : ℕ) ∣ (n : ℕ) :=
    dvd_trans (dvd_mul_right (qt : ℕ) (ql : ℕ)) hqn
  have hql : (ql : ℕ) ∣ (n : ℕ) :=
    dvd_trans (dvd_mul_left (ql : ℕ) (qt : ℕ)) hqn
  have hNt : Nt ≤ n := le_trans (le_max_left _ _) hn
  have hNg : Ng ≤ n := le_trans (le_max_right _ _) hn
  have hn' : 2 * latticeConstant g ≤ (n : ℝ) := by
    have h1 : ((⌈2 * latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNg
    have h2 := Nat.le_ceil (2 * latticeConstant g)
    push_cast at h1
    linarith only [h1, h2]
  obtain ⟨a, b, ha, hb⟩ := hl n hql
  let ap : AccessParams := ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩
  let := worldMeasurableSpace π.U (Bool × ℤ)
  refine ⟨fun z => AccessJIidAux.measurable_field π ap cS z, ?_, ?_, ?_⟩
  · have hmean : ∀ b ℓ, ∫⁻ x, cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b ℓ x
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C := fun b ℓ => (ht n hqt hNt π b).1 ℓ
    filter_upwards [AccessJIidAux.ae_cutExcess_finite π ap C hmean] with x hx z
    exact AccessJIidAux.field_finite π ap cS x hx z
  · intro c
    let R := 7 * K + rObs + Hw + r₀ + 12
    have hR : 2 * R < S := by dsimp only [R]; omega
    exact worldLaw_indep_disjoint P F hPF π.U
      (fun z : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} =>
        observationRegion g n R z.val)
      (fun z z' hne => AccessJIidAux.disjoint_regions S R hR c z.property z'.property
        (fun h => hne (Subtype.ext h)))
      (fun z => AccessJIidAux.field π ap cS z.val)
      (fun z => AccessJIidAux.measurable_field π ap cS z.val)
      (fun z => AccessJIidAux.ae_field_local F hPF p hp hMoment hAtom hμ π hn'
        ap r₀ hm hHw hK cS z.val)
  · intro c z z' _ _ _ _
    exact AccessJIidAux.identDistrib_field F hPF p hp hMoment hAtom hμ π ha hb ap cS z z'

end AhlbergHoffman.Strict.Improvement
