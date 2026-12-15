/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30NativeInitialPower
public import LeanPool.C173.C173StaticObservedTilt
public import LeanPool.C173.C173Call36StaticDonor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Read the native shifted path law at date zero and identify the same
scalar conditional kernel that appears in the verified donor. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open Pathwise
open RootDensity (initialBright initialDark initialMerge harmonicGraphMatrix)

/-- The Fintype simple graph on the same encoded sites as Call 43. -/
def pairSimpleGraph (G : PairGraph) : SimpleGraph Site where
  Adj := fun i j ↦ Call38.adj G i j = true
  symm := ⟨by
    have h : ∀ (G : PairGraph) (i j : Site), Call38.adj G i j = Call38.adj G j i := by
      intro G
      cases G <;> decide +kernel
    intro i j hij
    rw [h G j i]
    exact hij⟩
  loopless := ⟨by
    have h : ∀ (G : PairGraph) (i : Site), Call38.adj G i i = false := by
      intro G
      cases G <;> decide +kernel
    intro i hi
    rw [h G i] at hi
    cases hi⟩

instance instDecidablePairAdj (G : PairGraph) : DecidableRel (pairSimpleGraph G).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (Call38.adj G i j = true))

private theorem pair_degree (G : PairGraph) (i : Site) : (pairSimpleGraph G).degree i = 6 := by
  have hd : ∀ i : Site, (pairSimpleGraph .rook).degree i = 6 := by decide +kernel
  have hs : ∀ i : Site, (pairSimpleGraph .shrikhande).degree i = 6 := by decide +kernel
  cases G
  · exact hd i
  · exact hs i

/-- Match the typed initial-tilt graph to the actual Call 43 stiffness,
not to an independently chosen regular graph. -/
theorem pairStiffness_eq_harmonicGraphMatrix (G : PairGraph) (α κ : ℝ) :
    pairStiffness G α κ = harmonicGraphMatrix (pairSimpleGraph G) α κ := by
  ext i j
  have hadj (a b : Site) : (pairSimpleGraph G).Adj a b ↔ Call38.adj G a b = true := Iff.rfl
  by_cases h : i = j
  · subst j
    have hloop : ∀ i : Site, Call38.adj G i i = false := by
      cases G <;> decide +kernel
    simp [pairStiffness, harmonicGraphMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix, Call38.diag, Call38.A, hadj, pair_degree, hloop]
    ring
  · cases ha : Call38.adj G i j <;>
      simp [pairStiffness, harmonicGraphMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, Call38.diag, Call38.A, hadj, h, ha]

/-- Positive trap and nonnegative coupling give positive-definite pair stiffness. -/
theorem pairStiffness_posDef (G : PairGraph) {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

private theorem initial_meas_bright : Measurable (initialBright : (Site → ℝ) → ℝ) := by
  unfold initialBright
  fun_prop

private theorem initial_meas_dark : Measurable (initialDark : (Site → ℝ) → Site → ℝ) := by
  unfold initialDark initialBright
  fun_prop

private theorem initial_meas_merge : Measurable (fun p : ℝ × (Site → ℝ) ↦ initialMerge p.1
  p.2) := by
  unfold initialMerge
  fun_prop

/-- Actual scalar disintegration of the unweighted harmonic Gibbs state:
translate its centered residual by the observed scalar divided by 16. -/
def initialShiftedKernel (ν : Measure (Site → ℝ)) : Kernel ℝ (Site → ℝ) :=
  (Kernel.id ×ₖ Kernel.const ℝ ν).map (fun p : ℝ × (Site → ℝ) ↦ initialMerge p.1 p.2)

/-- Pointwise translation formula, before canonical a.e. disintegration. -/
theorem initialShiftedKernel_apply (ν : Measure (Site → ℝ)) [IsFiniteMeasure ν] (y : ℝ) :
    initialShiftedKernel ν y = ν.map (initialMerge y) := by
  rw [initialShiftedKernel, Kernel.map_apply _ initial_meas_merge,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map initial_meas_merge measurable_prodMk_left]
  rfl

/-- Read back the precise condDistrib used in the checked time-zero donor,
under the verified harmonic independence of the physical bright and dark
coordinates. This establishes only the requisite observed-a.e. equality. -/
theorem initial_condDistrib_eq_shifted (Q : Measure (Site → ℝ)) [IsProbabilityMeasure Q]
    (hi : IndepFun initialBright initialDark Q) :
    condDistrib id initialBright Q =ᵐ[Q.map initialBright] initialShiftedKernel (Q.map
      initialDark) := by
  let ν := Q.map initialDark
  let F : ℝ × (Site → ℝ) → ℝ × (Site → ℝ) :=
    fun p ↦ (p.1, initialMerge p.1 p.2)
  have hF : Measurable F := measurable_fst.prodMk initial_meas_merge
  let : IsFiniteKernel (initialShiftedKernel ν) := by
    unfold initialShiftedKernel
    infer_instance
  apply condDistrib_ae_eq_of_measure_eq_compProd initial_meas_bright.aemeasurable
    (measurable_id.aemeasurable)
  calc
    Q.map (fun x ↦ (initialBright x, id x)) =
        (Q.map (fun x ↦ (initialBright x, initialDark x))).map F := by
      rw [Measure.map_map hF (initial_meas_bright.prodMk initial_meas_dark)]
      apply Measure.map_congr
      exact Filter.Eventually.of_forall fun x ↦ Prod.ext rfl (by
        ext i
        simp [id, F, initialBright, initialDark, initialMerge])
    _ = ((Q.map initialBright).prod ν).map F := by
      rw [hi.map_prod_eq_prod_map_map initial_meas_bright.aemeasurable
        initial_meas_dark.aemeasurable]
    _ = (Q.map initialBright) ⊗ₘ initialShiftedKernel ν := by
      ext s hs
      rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.compProd_apply hs]
      apply lintegral_congr
      intro y
      rw [initialShiftedKernel_apply, Measure.map_apply (f := initialMerge y)
        (initial_meas_merge.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
      rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Actual evaluation at date zero sends the native path conditional law to
the precise scalar-shifted initial Gibbs kernel at the value y(0). -/
theorem initial_path_pushforward_eq_scalarShift (G : PairGraph) {α κ T : ℝ}
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) :
    (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y).map
        (fun x ↦ x (zeroDate H)) =
      initialShiftedKernel ((gibbsMeasure 0 0 (pairStiffness G α κ) T).map initialDark)
        (y (zeroDate H)) := by
  let X := path.stateSegment H
  let D := Call34.darkProject (ι := Site) (H := (H : ℝ)) ∘ X
  let E : StatePath Site H → Site → ℝ := fun x ↦ x (zeroDate H)
  let L := Call34.brightLift (ι := Site) y
  let Q := gibbsMeasure 0 0 (pairStiffness G α κ) T
  let : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T)
    rw [← path.state_initial.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff path.state_initial.aemeasurable).2 inferInstance
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hD : AEMeasurable D P := by
    have hB : Continuous (Call34.brightLift (ι := Site) (H := (H : ℝ))) :=
      ContinuousMap.continuous_postcomp _
    have hO : Continuous (Call34.observe (ι := Site) (H := (H : ℝ))) :=
      ContinuousMap.continuous_postcomp _
    exact (continuous_id.sub (hB.comp hO)).measurable.comp_aemeasurable
      (path.stateSegment_aemeasurable hHp)
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hAdd : Measurable (fun x : StatePath Site H ↦ x + L) := measurable_id.add_const _
  have hM : Measurable (initialMerge (ι := Site) (y (zeroDate H))) :=
    initial_meas_merge.comp measurable_prodMk_left
  change (Call34.shiftedDarkKernel (P.map D) y).map E =
    initialShiftedKernel (Q.map initialDark) (y (zeroDate H))
  rw [Call34.shiftedDarkKernel_apply, initialShiftedKernel_apply, Measure.map_map hE hAdd]
  have hs : (P.map D).map E = Q.map initialDark := by
    have hQ : P.map (path.state 0) = Q := path.state_initial.map_eq
    rw [AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hD,
      ← hQ,
      AEMeasurable.map_map_of_aemeasurable initial_meas_dark.aemeasurable
        path.state_initial.aemeasurable]
    apply Measure.map_congr
    filter_upwards [path.stateSegment_ae_extend hHp] with w hw
    have hzero : (0 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨le_rfl, hHp.le⟩
    have he := hw 0 hzero
    simp only [extendPath, projIcc_of_mem hHp.le hzero] at he
    change E (D w) = initialDark (path.state 0 w)
    ext i
    change X w (zeroDate H) i - (∑ j, X w (zeroDate H) j)/(Fintype.card Site : ℝ) = _
    rw [show X w (zeroDate H) = path.state 0 w from he]
    simp [initialDark, initialBright, div_eq_inv_mul]
  rw [← hs, Measure.map_map hM hE]
  apply congrArg (fun f : StatePath Site H → Site → ℝ ↦ (P.map D).map f)
  funext x i
  change x (zeroDate H) i + y (zeroDate H)/(Fintype.card Site : ℝ) =
    x (zeroDate H) i + (Fintype.card Site : ℝ)⁻¹ * y (zeroDate H)
  ring

end C173.StaticEq30
