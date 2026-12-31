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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTail
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessTailSumAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessTailSumAuxLocal

/-!
# The expected tail sum `D_n^*` of the cut excess along a lattice walk (Part V, Section 8.3)

Source: Part V, Section 8.3: "In units of `β` the total remaining absolute cost is at most `D_n^* =
(C_K a_n/β) max_{π ∈ 𝒫_{⌈AN⌉}} ∑_{z ∈ π} E_z 1{E_z > λ n/a_n}`. Write `u = λ n/a_n`. It tends
uniformly to infinity because `β ≤ C_s f(n) = o(n)`. By Part V, (6.3), `E D_n^*/N ≤ C_K (a_n/β) u^{1
- m_*/2} = o(1)`." The cut excess `E_b = cutExcess` (access parameters
`⟨S, r_obs, K, H, m, β + n^{9/10}⟩`, Part V, Section 7.3) has the tail `P(E_b > t) ≤ 4 min(1,
(C/t)^m)` (`cutTail`), is local (`cutExcess_local`) and stationary (`cutExcess_stationary`) and
independent for cells at distance `> 2 R_E` (`worldLaw_indep_disjoint`). The lattice walks of at
most `L` steps from the origin of the cell lattice are the lists of
`integrated_tails` with budget `L` (sites counted once, `support.toFinset`). So for `u ≥ 1`: `E
max_π ∑_{z∈π} E_z 1{E_z > u} ≤ C (L+1) [u √p(u) + ∫_u^∞ √p]` with
`p(t) = 4 min(1, (C_t/t)^m)`, which is `≤ C' (L+1) u^{1 - m/2}` for all `u ≥ 1` (the constants
absorb `max(1, C_t)^{m/2}` and `1/(m/2 - 1)`). Statement: the lower integral of the Core quantity
`maxCutExcessTail π ap x u L` (`Core/Marks.lean`) in the form `≤ ofReal (C (L+1) u^{1-m/2})`, with
the constant `C` uniform over the geometries with `NearFaceEndpoints δ₀ g`, over the scale and the
pair, in the
Section 7 parameters (`r₀₀`, the size constraints of Part V, Section 7.1, `m > 4`). Uniform over the
initial direction neighborhoods (Part V, Sections 7.1, 7.3 and 8.3).
Uses `integrated_tails`, `cutTail`, `cutExcess_local`, `cutExcess_stationary`,
`worldLaw_indep_disjoint`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The expected largest tail sum of the cut excess along a walk of `L` steps is `O((L+1) u^{1 -
m/2})` (Part V, Section 8.3).
-/
theorem cutExcess_tailSum
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ →
      ∀ S rObs K Hw m : ℕ, 4 < m → Hw = 4 * (m + 2) → 20 * (Hw + r₀ + 10) < K → rObs =
        4 * K + 2 * r₀ + 10 →
      Even S → 100 * (rObs + r₀) < S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ u : ℝ, 1 ≤ u →
          ∀ L : ℕ,
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          ∫⁻ x, maxCutExcessTail π ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ x u L
              ∂(worldLaw P π.U (Bool × ℤ)) ≤
            ENNReal.ofReal (C * ((L : ℝ) + 1) * u ^ (1 - (m : ℝ) / 2)) := by
  classical
  obtain ⟨δ₀, hδ₀, htail⟩ := cutTail P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, fun q_s _hqs => ?_⟩
  let s : ℚ := 8000 / (q_s : ℚ)
  obtain ⟨r₀₀, hr₀₀⟩ := htail s
  refine ⟨r₀₀, fun r₀ hr₀ S rObs K Hw m hm hH hK hrObs hEven hS => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hr₀₀ r₀ hr₀ S rObs K Hw m hm hH hK hrObs hEven hS
  let ρ := 4 * K + rObs + Hw + r₀ + 12
  let colors : ℕ+ := ⟨(2 * ρ + 2) ^ 2, by positivity⟩
  obtain ⟨C₀, hC₀, hlist⟩ := CutExcessTailSumAux.polynomial_lists colors
  let a : ℝ := -(m : ℝ) / 2
  let B : ℝ := 2 * (C ^ m + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : a < -1 := by
    have hm' : (4 : ℝ) < m := by exact_mod_cast hm
    dsimp [a]
    linarith only [hm']
  have hcoef : 0 ≤ 1 - 1 / (a + 1) := by
    have hh : 1 / (a + 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    linarith only [hh]
  refine ⟨C₀ * (B * (1 - 1 / (a + 1))),
    mul_nonneg hC₀.le (mul_nonneg hB hcoef), fun g hgs hnear => ?_⟩
  have hgs' : g.s = s := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [s, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hgs
  obtain ⟨q, N, hN⟩ := hbound g hgs' hnear
  let N' : ℕ+ := ⟨⌈2 * latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩
  refine ⟨q, max N N', fun n hqn hn π T hT R => ?_⟩
  have hn₁ : N ≤ n := (le_max_left _ _).trans hn
  have hn₂ : 2 * latticeConstant g ≤ (n : ℝ) := by
    have hnn : N' ≤ n := (le_max_right _ _).trans hn
    have hcast : ((⌈2 * latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hnn
    push_cast at hcast
    linarith only [hcast, Nat.le_ceil (2 * latticeConstant g)]
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  let ap : AccessParams := ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩
  let U : ℤ × ℤ → World π.U (Bool × ℤ) → ℝ≥0 :=
    fun z x => (cutExcess π ap z x).toNNReal
  have hUm : ∀ z, Measurable (U z) := fun z =>
    (CutExcessStationaryAux.measurable_cutExcess π ap z).ennreal_toNNReal
  obtain ⟨col, hcol⟩ := CutExcessTailSumAux.locality_coloring (g := g) (n := n) ρ
  have hind : ∀ r : Fin colors,
      iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) (worldLaw P π.U (Bool × ℤ)) := by
    intro r
    apply worldLaw_indep_disjoint P F hPF π.U
      (fun z : {z : ℤ × ℤ // col z = r} => observationRegion g n ρ z.val)
      (fun z z' hne => hcol (z.property.trans z'.property.symm) (fun he => hne (Subtype.ext he)))
      (fun z : {z : ℤ × ℤ // col z = r} => U z.val)
    · exact fun z => hUm z.val
    · intro z
      filter_upwards [CutExcessTailSumAux.ae_local F hPF p hp hMoment hAtom hμ
        π ap r₀ hm hH hK hn₂ z.val] with x hx
      filter_upwards [hx] with y hy
      exact congrArg ENNReal.toNNReal hy
  have hUt : ∀ z t, 1 ≤ t → worldLaw P π.U (Bool × ℤ) {x | t < (U z x : ℝ)} ≤
      ENNReal.ofReal ((B * t ^ a) ^ 2) := by
    intro z t ht
    have ht₀ : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hsub : {x | t < (U z x : ℝ)} ⊆
        {x | ENNReal.ofReal t < cutExcess π ap z x} := by
      intro x hx
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_coe_iff ht₀.le).2 hx)
        ENNReal.coe_toNNReal_le_self
    exact (measure_mono hsub).trans (((hN n hqn hn₁ π z).2 t ht₀).trans
      (CutExcessTailSumAux.cut_tail_power hC ht₀ m))
  have hfinite : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ z, cutExcess π ap z x ≠ ⊤ :=
    ae_all_iff.mpr fun z => CutExcessTailSumAux.ae_finite π ap z C (hN n hqn hn₁ π z).1
  have hwalk := lintegral_mono_ae (hfinite.mono fun x hx =>
    CutExcessTailSumAux.walk_le_lists π ap x hx T (zero_le_one.trans hT) R)
  have hresult := hwalk.trans (hlist (worldLaw P π.U (Bool × ℤ)) U hUm col hind
    B a hB ha hUt T hT R)
  have he : a + 1 = 1 - (m : ℝ) / 2 := by dsimp [a]; ring
  simpa only [he] using hresult

end AhlbergHoffman.Strict.Improvement
