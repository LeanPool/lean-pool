/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxMeasBasic

/-! # Pointwise measurability of candidate cut controls and selected cuts -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A supremum over a random proposition is a measurable zero extension. -/
theorem measurable_prop_iSup {p : Ω → Prop} (hp : MeasurableSet {x | p x})
    {F : Ω → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x => ⨆ (_ : p x), F x) := by
  classical
  have he : (fun x => ⨆ (_ : p x), F x) = fun x => if p x then F x else 0 := by
    funext x
    by_cases hx : p x <;> simp only [hx, iSup_pos, iSup_false, ite_true, ite_false, bot_eq_zero]
  rw [he]
  exact Measurable.ite hp hF measurable_const

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem measurable_copyForward (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) :
    let := worldMeasurableSpace π.U Λ
    Measurable (fun x => copyForward π c x i j) := by
  let := worldMeasurableSpace π.U Λ
  exact copyMeasurable_forward f.h n measurable_fst (copyMeasurable_walk π c)
    (Roads.measurable_cutParameter (copyMeasurable_walk π c) _)
    (Roads.measurable_cutParameter (copyMeasurable_walk π c) _)

theorem measurable_periodSlope (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    let := worldMeasurableSpace π.U Λ
    Measurable (fun x => periodSlope π c x i) := by
  let := worldMeasurableSpace π.U Λ
  have hm (k : ℤ) : Measurable (fun x : World π.U Λ => markedGauge π c x k) :=
    measurable_const.sub (copyMeasurable_centered π _ (measurable_copyForward π c k 100))
  exact ((measurable_copyForward π c i 1).sub (hm (i + 1))).add (hm i)

theorem measurable_condMean (π : RoadPair P g n) (I : Set Plane)
    {F : World π.U Λ → ℝ} (hF : Measurable[worldMeasurableSpace π.U Λ, inferInstance] F) :
    Measurable[worldMeasurableSpace π.U Λ, inferInstance] (condMean P I F) := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  let : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  have : IsProbabilityMeasure (worldLaw P π.U Λ) := by
    unfold worldLaw
    infer_instance
  exact (hF.comp (copyMeasurable_merge π.U I)).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_wallBound (π : RoadPair P g n) (S rObs : ℕ) (z : ℤ × ℤ)
    (ℓ : Bool × ℤ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (wallBound π S rObs z ℓ) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  apply Measurable.const_mul
  apply measurable_condMean π
  apply Finset.measurable_sum
  intro j _
  exact continuous_abs.measurable.comp (measurable_periodSlope π _ j)

theorem measurable_window_mem (π : RoadPair P g n) (H : ℕ) (b : ℤ × ℤ) (ℓ : Bool × ℤ)
    (u : ℝ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    MeasurableSet {x | u ∈ occurrenceWindow π H b ℓ x} := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  exact (measurableSet_Icc).preimage
    ((continuous_eval_const u).measurable.comp (measurable_snd.comp (copyMeasurable_walk π _)))

theorem measurable_gaugeSup (π : RoadPair P g n) (H : ℕ) (b : ℤ × ℤ) (ℓ : Bool × ℤ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (fun x => ⨆ u ∈ occurrenceWindow π H b ℓ x,
      ENNReal.ofReal |gaugeAt π (gridRoad g n 0 ℓ) x u|) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have he (x : World π.U (Bool × ℤ)) := window_iSup_eq_rat
    (copyWalk π (gridRoad g n 0 ℓ) x)
    (show (longitudinal ℓ.1 b : ℝ) - H - 6 < (longitudinal ℓ.1 b : ℝ) + H + 6 by
      have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
      linarith only [hH])
    (fun u => ENNReal.ofReal |gaugeAt π (gridRoad g n 0 ℓ) x u|)
    (ENNReal.continuous_ofReal.comp (continuous_gauge π _ x).abs)
  have hm : Measurable (fun x : World π.U (Bool × ℤ) =>
      ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ occurrenceWindow π H b ℓ x),
        ENNReal.ofReal |gaugeAt π (gridRoad g n 0 ℓ) x q|) :=
    Measurable.iSup fun q : ℚ => measurable_prop_iSup (measurable_window_mem π H b ℓ q)
      (continuous_abs.measurable.comp (LinkMeasurableAux.gauge π (gridRoad g n 0 ℓ)
        (measurable_const (a := (q : ℝ))))).ennreal_ofReal
  convert hm using 1
  exact funext he

theorem measurable_signed (π : RoadPair P g n) (c : RoadCopy Λ) (u v : ℝ) :
    let := worldMeasurableSpace π.U Λ
    Measurable (fun x => signedExcess f.h n x.1 (copyWalk π c x) u v) := by
  let := worldMeasurableSpace π.U Λ
  unfold signedExcess
  split_ifs
  · exact copyMeasurable_forward f.h n measurable_fst (copyMeasurable_walk π c)
      measurable_const measurable_const
  · exact (copyMeasurable_forward f.h n measurable_fst (copyMeasurable_walk π c)
      measurable_const measurable_const).neg

theorem measurable_rawSup (π : RoadPair P g n) (H : ℕ) (b : ℤ × ℤ) (ℓ : Bool × ℤ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (fun x => ⨆ u ∈ occurrenceWindow π H b ℓ x,
      ⨆ v ∈ occurrenceWindow π H b ℓ x,
        ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 ℓ) x) u v|) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have he (x : World π.U (Bool × ℤ)) := window_iSup₂_eq_rat
    (copyWalk π (gridRoad g n 0 ℓ) x)
    (show (longitudinal ℓ.1 b : ℝ) - H - 6 < (longitudinal ℓ.1 b : ℝ) + H + 6 by
      have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
      linarith only [hH])
    (fun u v => ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 ℓ) x) u v|)
    (ENNReal.continuous_ofReal.comp (continuous_raw f.h n x.1 _).abs)
  have hm : Measurable (fun x : World π.U (Bool × ℤ) =>
      ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ occurrenceWindow π H b ℓ x),
        ⨆ r : ℚ, ⨆ (_ : (r : ℝ) ∈ occurrenceWindow π H b ℓ x),
          ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 ℓ) x) q r|) :=
    Measurable.iSup fun q : ℚ => measurable_prop_iSup (measurable_window_mem π H b ℓ q)
    (Measurable.iSup fun r : ℚ => measurable_prop_iSup (measurable_window_mem π H b ℓ r)
      (continuous_abs.measurable.comp (measurable_signed π (gridRoad g n 0 ℓ) q r)).ennreal_ofReal)
  convert hm using 1
  exact funext he

theorem measurable_cutControl (π : RoadPair P g n) (S rObs K H : ℕ) (aₙ : ℝ)
    (b : ℤ × ℤ) (ℓ : Bool × ℤ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (cutControl π S rObs K H aₙ b ℓ) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hw (z : ℤ × ℤ) : Measurable (fun x => ENNReal.ofReal (wallBound π S rObs z ℓ x)) :=
    (measurable_wallBound π S rObs z ℓ).ennreal_ofReal
  exact (Measurable.iSup fun z => Measurable.iSup fun _ => hw z).add
    (measurable_const.mul ((measurable_gaugeSup π H b ℓ).add (measurable_rawSup π H b ℓ)))

theorem measurable_candidateControl (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ)
    (face : Face) (j : ℕ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (fun x => candidateControl π ap b face x j) :=
  measurable_cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b (candidateWall b face j)

theorem measurable_cutExcess (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (cutExcess π ap b) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  let : Fintype Face := ⟨{.plusXi₁, .minusXi₁, .plusXi₂, .minusXi₂}, by
    intro face; cases face <;> simp⟩
  exact Measurable.iSup fun face => Measurable.iInf fun j => Measurable.iInf fun _ =>
    measurable_candidateControl π ap b face j

theorem measurable_selectedIndex (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ)
    (face : Face) :
    let := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (selectedIndex π ap b face) := by
  classical
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have he (x : World π.U (Bool × ℤ)) := exists_least_candidate π ap b face x
  change Measurable (fun x => sInf {j | j ∈ candidateIndices ap.m ∧
    ∀ j' ∈ candidateIndices ap.m, candidateControl π ap b face x j ≤ candidateControl π ap b face x
      j'})
  simp_rw [Nat.sInf_def (he _)]
  apply @measurable_find _ _ (fun x j =>
    j ∈ {j | j ∈ candidateIndices ap.m ∧
      ∀ j' ∈ candidateIndices ap.m, candidateControl π ap b face x j ≤ candidateControl π ap b face
        x j'})
    (fun _ _ => Classical.propDecidable _) he
  intro j
  change MeasurableSet {x : World π.U (Bool × ℤ) | j ∈ candidateIndices ap.m ∧
    ∀ j' ∈ candidateIndices ap.m,
      candidateControl π ap b face x j ≤ candidateControl π ap b face x j'}
  rw [Set.ofPred_and]
  apply MeasurableSet.inter (MeasurableSet.const _)
  change MeasurableSet {x : World π.U (Bool × ℤ) | ∀ j' ∈ candidateIndices ap.m,
    candidateControl π ap b face x j ≤ candidateControl π ap b face x j'}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j' => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_candidateControl π ap b face j)
      (measurable_candidateControl π ap b face j')

end AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux
