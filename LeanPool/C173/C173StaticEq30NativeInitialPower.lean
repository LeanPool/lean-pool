/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30OccurrenceCore
public import LeanPool.C173.C173Call41K4Table
public import LeanPool.C173.C173Call43ConditionalLabelsCandidate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Native time-zero powers under the actual shifted harmonic conditional
kernel. No replacement Gaussian law or scalar denominator is used. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal BigOperators

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open Pathwise
open Call29 (occurrenceProduct)
open Call35 (quarticCenters nativeSites selectedCov staticWickNative sumRows)

/-- Native graph test in the original Call 41 encoded site order. -/
def adjacency : PairGraph → Nat → Nat → Bool
  | .rook => Call05.rookAdj
  | .shrikhande => Call05.shrikhandeAdj

/-- The untransformed identity coefficient from the two optical rates. -/
def initialCovI (α κ T : ℝ) : ℝ := (T/(α + 4 * κ) + T/(α + 8 * κ))/2

/-- The untransformed adjacency coefficient from the two optical rates. -/
def initialCovA (α κ T : ℝ) : ℝ := (T/(α + 4 * κ)-T/(α + 8 * κ))/4

/-- The untransformed constant coefficient from the two optical rates. -/
def initialCovJ (α κ T : ℝ) : ℝ := (T/(α + 8 * κ)-2 * (T/(α + 4 * κ)))/16

/-- The beginning of the positive native comparison window. -/
def zeroDate (H : ℝ≥0) : Horizon (H : ℝ) :=
  ⟨0, le_rfl, NNReal.coe_nonneg H⟩

/-- A natural-label coordinate, agreeing with the original Fin 16 site on
the full support of every native ordered assignment. -/
def natSite (i : ℕ) : Site := ⟨i % 16, Nat.mod_lt _ (by decide)⟩

private theorem natSite_val_of_lt {i : ℕ} (hi : i < 16) : (natSite i).val = i :=
  Nat.mod_eq_of_lt hi

private theorem natSite_fin (i : Site) : natSite i.val = i :=
  Fin.ext (natSite_val_of_lt i.isLt)

private theorem adjacency_native (G : PairGraph) (i j : Site) :
    Call38.adj G i j = adjacency G i.val j.val := by cases G <;> rfl

private theorem initial_cov_entry (G : PairGraph) (α κ T : ℝ)
    {n : ℕ} (f : Fin n → Nat) (hf : f ∈ nativeSites n) (i j : Fin n) :
    Call38.darkCovEntry G α κ T 0 0 0 0 (natSite (f i)) (natSite (f j)) =
      selectedCov (adjacency G) f (initialCovI α κ T) (initialCovA α κ T)
        (initialCovJ α κ T) .identity i j +
      selectedCov (adjacency G) f (initialCovI α κ T) (initialCovA α κ T)
        (initialCovJ α κ T) .adjacency i j +
      selectedCov (adjacency G) f (initialCovI α κ T) (initialCovA α κ T)
        (initialCovJ α κ T) .free i j := by
  have hfi := natSite_val_of_lt (native_site_mem hf i)
  have hfj := natSite_val_of_lt (native_site_mem hf j)
  have he : natSite (f i) = natSite (f j) ↔ f i = f j := by
    constructor
    · intro h
      simpa only [hfi, hfj] using congrArg (fun q : Site ↦ q.val) h
    · exact congrArg natSite
  rw [Call43.real_static_covariance_IAJ]
  dsimp only
  by_cases hI : f i = f j <;> cases hA : adjacency G (f i) (f j) <;>
    simp [Call38.diag, Call38.A, he, adjacency_native, hfi, hfj, selectedCov,
      initialCovI, initialCovA, initialCovJ, hI, hA]

private theorem initial_pairLabels_readback (G : PairGraph) (α κ : ℝ)
    (H : ℝ≥0) {n : ℕ} (f : Fin n → ℕ) (x : StatePath Site H) :
    Call43.pairLabels G α κ (fun _ : Fin n ↦ 0) (natSite ∘ f) (fun _ ↦ zeroDate H) x =
      fun i ↦ x (zeroDate H) (natSite (f i)) := by
  funext i
  change (((pairStiffness G α κ) ^ ((0 : Fin 2).val)) *ᵥ x (zeroDate H)) (natSite (f i)) = _
  simp

private theorem initial_native_sum (x : Site → ℝ) :
    quarticSiteSum (x ∘ natSite) = ∑ i : Site, (x i) ^ 4 := by
  have hs : (List.ofFn fun i : Site ↦ i.val) = Call05.verts := rfl
  rw [quarticSiteSum, sumRows, ← hs, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, natSite_fin]

private theorem occurrence_norm_le {L : Type} [Fintype L] (v : L → ℝ) (xs : List L) :
    ‖occurrenceProduct v xs‖ ≤ ‖v‖ ^ xs.length := by
  induction xs with
  | nil => simp [occurrenceProduct]
  | cons j js ih =>
    rw [occurrenceProduct, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (norm_le_pi_norm v j) ih (norm_nonneg _) (norm_nonneg _)

private theorem occurrence_measurable {L : Type} {E : Type*} [MeasurableSpace E]
    {V : E → L → ℝ} {ν : Measure E} (hV : AEMeasurable V ν) (xs : List L) :
    AEMeasurable (fun x ↦ occurrenceProduct (V x) xs) ν := by
  induction xs with
  | nil => exact aemeasurable_const
  | cons j js ih => exact ((measurable_pi_apply j).comp_aemeasurable hV).mul ih

private theorem gaussian_occurrence_integrable {L : Type} [Finite L]
    {E : Type*} [MeasurableSpace E] {V : E → L → ℝ} {ν : Measure E}
    (hV : HasGaussianLaw V ν) (xs : List L) :
    Integrable (fun x ↦ occurrenceProduct (V x) xs) ν := by
  let : Fintype L := Fintype.ofFinite L
  let : IsProbabilityMeasure ν := hV.isProbabilityMeasure
  have hm : MemLp V (xs.length : ℝ≥0∞) ν := hV.memLp (by simp)
  apply hm.integrable_norm_pow'.mono' (occurrence_measurable hV.aemeasurable
    xs).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x ↦ occurrence_norm_le (V x) xs)

private theorem integrate_sumRows {J : Type} {E : Type*} [MeasurableSpace E] {ν : Measure E}
    (F : J → E → ℝ) (js : List J) (hf : ∀ j ∈ js, Integrable (F j) ν) :
    Integrable (fun x ↦ sumRows (fun j ↦ F j x) js) ν ∧
    (∫ x, sumRows (fun j ↦ F j x) js ∂ν) = sumRows (fun j ↦ ∫ x, F j x ∂ν) js := by
  induction js with
  | nil => simp [sumRows]
  | cons j js ih =>
    obtain ⟨ht, he⟩ := ih (fun k hk ↦ hf k (List.mem_cons_of_mem _ hk))
    have hj := hf j List.mem_cons_self
    refine ⟨?_, ?_⟩
    · change Integrable (F j + fun x ↦ sumRows (fun k ↦ F k x) js) ν
      exact hj.add ht
    · change (∫ x, F j x + sumRows (fun k ↦ F k x) js ∂ν) =
        (∫ x, F j x ∂ν) + sumRows (fun k ↦ ∫ x, F k x ∂ν) js
      rw [integral_add hj ht, he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exact unscaled native initial quartic powers under the path's actual
shifted-dark conditional kernel. Every label is at date zero with flag
zero; the finite assignment sum includes all repeated physical sites. -/
theorem native_initial_quartic_power_eq_wick
    (G : PairGraph) {α κ T : ℝ} (hK : (pairStiffness G α κ).PosDef)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (n : ℕ) :
    let μ := Call34.shiftedDarkKernel
      (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    (∫ x, (∑ i : Site, (x (zeroDate H) i) ^ 4) ^ n ∂μ) =
      staticWickNative (adjacency G) n (y (zeroDate H)/16)
        (initialCovI α κ T) (initialCovA α κ T) (initialCovJ α κ T) := by
  classical
  dsimp only
  let μ := Call34.shiftedDarkKernel
    (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let times := fun _ : Fin n ↦ zeroDate H
  let flags := fun _ : Fin n ↦ (0 : Fin 2)
  let F (f : Fin n → ℕ) (x : StatePath Site H) : ℝ :=
    occurrenceProduct (fun j ↦ x (zeroDate H) (natSite (f j))) (quarticCenters n)
  have hF (f : Fin n → ℕ) : Integrable (F f) μ := by
    have hGaussian := native_harmonic_conditional_legs_gaussian _
      hK hT path hind hH y (fun j ↦ Call43.pairLegRow G α κ (flags j) (natSite (f j))) times
    have h := gaussian_occurrence_integrable hGaussian (quarticCenters n)
    have hV (x : StatePath Site H) : nativePathLegs
        (fun j ↦ Call43.pairLegRow G α κ (flags j) (natSite (f j))) times x =
          fun j ↦ x (zeroDate H) (natSite (f j)) :=
      initial_pairLabels_readback G α κ H f x
    simpa only [hV] using h
  change (∫ x, (∑ i : Site, (x (zeroDate H) i) ^ 4) ^ n ∂μ) = _
  calc
    _ = ∫ x, sumRows (fun f ↦ F f x) (nativeSites n) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        change (∑ i : Site, (x (zeroDate H) i) ^ 4) ^ n = sumRows (fun f ↦ F f x) (nativeSites n)
        rw [← initial_native_sum (x (zeroDate H))]
        exact quarticSiteSum_power_eq_occurrences (x (zeroDate H) ∘ natSite) n
    _ = sumRows (fun f ↦ ∫ x, F f x ∂μ) (nativeSites n) :=
      (integrate_sumRows F (nativeSites n) fun f _ ↦ hF f).2
    _ = _ := by
      apply sum_occurrence_moments_eq_staticWickNative
      intro f hf
      have hh := Call43.native_pair_conditional_occurrence G hK hα hκ hT path hind hH y
        flags (natSite ∘ f) times (quarticCenters n)
      have hProduct :
          (fun x : StatePath Site H ↦ occurrenceProduct
            (Call43.pairLabels G α κ flags (natSite ∘ f) times x) (quarticCenters n)) =
            F f := by
        funext x
        exact congrArg (fun v ↦ occurrenceProduct v (quarticCenters n))
          (initial_pairLabels_readback G α κ H f x)
      have hMean :
          (fun i : Fin n ↦ α ^ (flags i).val * (y (times i)/16)) =
            fun _ ↦ y (zeroDate H)/16 := by
        funext i
        simp [flags, times]
      have hCov :
          (fun i j : Fin n ↦ Call38.darkCovEntry G α κ T
            (times i).val (times j).val (flags i) (flags j) ((natSite ∘ f) i) ((natSite ∘ f) j)) =
          (fun i j ↦
            selectedCov (adjacency G) f (initialCovI α κ T) (initialCovA α κ T)
              (initialCovJ α κ T) .identity i j +
            selectedCov (adjacency G) f (initialCovI α κ T) (initialCovA α κ T)
              (initialCovJ α κ T) .adjacency i j +
            selectedCov (adjacency G) f (initialCovI α κ T) (initialCovA α κ T)
              (initialCovJ α κ T) .free i j) := by
        funext i j
        exact initial_cov_entry G α κ T f hf i j
      change (∫ x, occurrenceProduct
          (Call43.pairLabels G α κ flags (natSite ∘ f) times x) (quarticCenters n) ∂μ) =
        Call17.wickFuel _ _ (quarticCenters n).length (quarticCenters n) at hh
      rw [hProduct, hMean, hCov] at hh
      exact hh

/-- Physical factor (4T)⁻ⁿ for the nth power of the initial quartic action,
before its alternating exponential Taylor / n! factor. -/
theorem native_initial_action_power_eq_wick
    (G : PairGraph) {α κ T : ℝ} (hK : (pairStiffness G α κ).PosDef)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (n : ℕ) :
    let μ := Call34.shiftedDarkKernel
      (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    (∫ x, ((∑ i : Site, (x (zeroDate H) i) ^ 4)/(4 * T)) ^ n ∂μ) =
      staticWickNative (adjacency G) n (y (zeroDate H)/16)
        (initialCovI α κ T) (initialCovA α κ T) (initialCovJ α κ T) / (4 * T) ^ n := by
  let μ := Call34.shiftedDarkKernel
    (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let F := fun x : StatePath Site H ↦ ∑ i : Site, (x (zeroDate H) i) ^ 4
  change (∫ x, (F x/(4 * T)) ^ n ∂μ) = _
  have hpower : (fun x ↦ (F x/(4 * T)) ^ n) = (fun x ↦ (F x) ^ n/(4 * T) ^ n) :=
    funext fun x ↦ div_pow (F x) (4 * T) n
  have h : (∫ x, (F x) ^ n ∂μ) = staticWickNative (adjacency G) n (y (zeroDate H)/16)
      (initialCovI α κ T) (initialCovA α κ T) (initialCovJ α κ T) :=
    native_initial_quartic_power_eq_wick G hK hα hκ hT path hind hH y n
  rw [hpower, integral_div, h]

end C173.StaticEq30
