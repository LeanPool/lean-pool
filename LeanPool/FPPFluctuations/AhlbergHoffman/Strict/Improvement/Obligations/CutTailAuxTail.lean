/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxLocal

/-!
# The tail of the cut excess (helpers for `cutTail`)

Given measurable majorants of the cut controls `V_{b,W}` with mean at most `C`, the conditional
means of the
majorants given the inputs of each road are independent for the parallel candidate walls of a face
(disjoint
strips, separate private arrays; Part V, (7.5)).  Markov's inequality bounds each factor and the
union over the
four faces gives `P(E_b > t) ≤ 4 min(1, (C/t)^m)` (Part V, Section 7.3 and (7.6)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutTailAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem agree_mixLab_grid (π : RoadPair P g n) (ℓ : Bool × ℤ) (x y : World π.U (Bool × ℤ)) :
    Agree π (gridRoad g n 0 ℓ) x (mixLab (copyStrip g n (gridRoad g n 0 ℓ)) ℓ x y) := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp [mixLab, mixConfig, he]
  · simp [mixLab, gridRoad_label]

/-- The cut control is bounded by the conditional mean of any measurable almost sure majorant, given
the inputs
read by the road. -/
theorem cutControl_le_condLab {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (S rObs K H : ℕ) (aₙ : ℝ) (b : ℤ × ℤ) (ℓ : Bool × ℤ)
    {T : World π.U (Bool × ℤ) → ℝ≥0∞}
    (hle : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), cutControl π S rObs K H aₙ b ℓ x ≤ T x)
    (hgood : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), GoodTot P π (gridRoad g n 0 ℓ) rObs x) :
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      cutControl π S rObs K H aₙ b ℓ x ≤ condLab P (copyStrip g n (gridRoad g n 0 ℓ)) ℓ T x := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hmp := measurePreserving_mixLab P F hPF π.U (copyStrip g n (gridRoad g n 0 ℓ)) ℓ
  have h1 := hmp.quasiMeasurePreserving.ae hle
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2, hgood] with x hx hxg
  have hy : ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      cutControl π S rObs K H aₙ b ℓ x ≤ T (mixLab (copyStrip g n (gridRoad g n 0 ℓ)) ℓ x y) :=
    hx.mono fun y hy => by
      rw [← cutControl_eq hxg (agree_mixLab_grid π ℓ x y)]
      exact hy
  calc cutControl π S rObs K H aₙ b ℓ x
      = ∫⁻ _y, cutControl π S rObs K H aₙ b ℓ x ∂(worldLaw P π.U (Bool × ℤ)) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono_ae hy

theorem candidateWall_spec (b : ℤ × ℤ) (face : Face) {j j' : ℕ} (h : j ≠ j') :
    (candidateWall b face j).1 = (candidateWall b face j').1 ∧
      (4 : ℝ) ≤ |((candidateWall b face j).2 : ℝ) - (candidateWall b face j').2| := by
  have hj : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have key : ∀ (c : ℤ) (σ : ℝ), |σ| = 1 →
      (4 : ℝ) ≤ |((c + σ * 4 * j : ℝ)) - (c + σ * 4 * j' : ℝ)| := by
    intro c σ hσ
    have : ((c + σ * 4 * j : ℝ)) - (c + σ * 4 * j' : ℝ) = σ * 4 * ((j : ℝ) - j') := by ring
    rw [this, abs_mul, abs_mul, hσ]
    norm_num
    linarith
  refine ⟨by cases face <;> rfl, ?_⟩
  cases face <;> simp only [candidateWall]
  · have := key b.1 (-1) (by simp)
    push_cast
    convert this using 3 <;> ring
  · have := key b.1 1 (by simp)
    push_cast
    convert this using 3 <;> ring
  · have := key b.2 (-1) (by simp)
    push_cast
    convert this using 3 <;> ring
  · have := key b.2 1 (by simp)
    push_cast
    convert this using 3 <;> ring

theorem candidateWall_injective (b : ℤ × ℤ) (face : Face) : Function.Injective (candidateWall b
face) := by
  intro j j' h
  by_contra hne
  have := (candidateWall_spec b face hne).2
  rw [h, sub_self, abs_zero] at this
  linarith

/-- The intersection over the candidate walls of a face of the events that the cut control exceeds
`t`.
-/
theorem face_bound {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (hn : 3 * latticeConstant g ≤ (n : ℝ)) (S rObs K H m : ℕ) (aₙ : ℝ)
    (b : ℤ × ℤ) {C : ℝ}
    (hgood : ∀ ℓ : Bool × ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), GoodTot P π (gridRoad g n 0 ℓ) rObs
    x)
    (hmajor : ∀ ℓ : Bool × ℤ, ∃ T : World π.U (Bool × ℤ) → ℝ≥0∞,
      (letI := worldMeasurableSpace π.U (Bool × ℤ); Measurable T) ∧
      (∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), cutControl π S rObs K H aₙ b ℓ x ≤ T x) ∧
      (letI := worldMeasurableSpace π.U (Bool × ℤ);
        ∫⁻ x, T x ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C))
    (hm : 4 < m) (face : Face) {t : ℝ} (ht : 0 < t) :
    worldLaw P π.U (Bool × ℤ)
        (⋂ j ∈ candidateIndices m, {x | ENNReal.ofReal t < cutControl π S rObs K H aₙ b
        (candidateWall b face j) x}) ≤
      min 1 (ENNReal.ofReal (C / t) ^ m) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  choose T hTm hTle hTmean using hmajor
  -- the conditional means of the majorants
  set ℓ : ℕ → Bool × ℤ := candidateWall b face with hℓ
  set E : ℕ → Set Edge := fun j => copyStrip g n (gridRoad g n 0 (ℓ j)) with hE
  set Θ : ℕ → World π.U (Bool × ℤ) → ℝ≥0∞ := fun j => condLab P (E j) (ℓ j) (T (ℓ j)) with hΘ
  have hΘle : ∀ j, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      cutControl π S rObs K H aₙ b (ℓ j) x ≤ Θ j x := fun j =>
    cutControl_le_condLab hPF π S rObs K H aₙ b (ℓ j) (hTle (ℓ j)) (hgood (ℓ j))
  have hdisj : Pairwise fun j j' => Disjoint (E j) (E j') := by
    intro j j' hjj
    obtain ⟨h1, h2⟩ := candidateWall_spec b face hjj
    exact strip_disjoint g n hn h1 h2
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure (worldLaw P π.U (Bool × ℤ))
  have hind := iIndep_labField P hPF.1 π.U E ℓ hdisj (candidateWall_injective b face)
  have hmeas : ∀ j, MeasurableSet[labField π.U (Bool × ℤ) (E j) (ℓ j)] (Θ j ⁻¹' Ioi (ENNReal.ofReal
  t)) :=
    fun j => measurableSet_condLab P π.U (E j) (ℓ j) (hTm (ℓ j)) y₀ _ measurableSet_Ioi
  have hprod := hind.meas_biInter (S := candidateIndices m)
    (s := fun j => Θ j ⁻¹' Ioi (ENNReal.ofReal t)) fun j _ => hmeas j
  have hmarkov : ∀ j, worldLaw P π.U (Bool × ℤ) (Θ j ⁻¹' Ioi (ENNReal.ofReal t)) ≤
      ENNReal.ofReal (C / t) := by
    intro j
    have hΘm : Measurable (Θ j) := measurable_condLab P π.U (E j) (ℓ j) (hTm (ℓ j))
    have h1 : worldLaw P π.U (Bool × ℤ) {x | ENNReal.ofReal t ≤ Θ j x} ≤
        (∫⁻ x, Θ j x ∂(worldLaw P π.U (Bool × ℤ))) / ENNReal.ofReal t :=
      meas_ge_le_lintegral_div hΘm.aemeasurable (by simpa using ht) ENNReal.ofReal_ne_top
    have h2 : ∫⁻ x, Θ j x ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C := by
      rw [hΘ]
      dsimp only
      rw [lintegral_condLab P F hPF π.U (E j) (ℓ j) (hTm (ℓ j))]
      exact hTmean (ℓ j)
    calc worldLaw P π.U (Bool × ℤ) (Θ j ⁻¹' Ioi (ENNReal.ofReal t))
        ≤ worldLaw P π.U (Bool × ℤ) {x | ENNReal.ofReal t ≤ Θ j x} :=
          measure_mono fun x (hx : ENNReal.ofReal t < Θ j x) => (hx.le : ENNReal.ofReal t ≤ Θ j x)
      _ ≤ _ := h1
      _ ≤ ENNReal.ofReal C / ENNReal.ofReal t := ENNReal.div_le_div_right h2 _
      _ = ENNReal.ofReal (C / t) := (ENNReal.ofReal_div_of_pos ht).symm
  have hcard : (candidateIndices m).card = m := by
    simp only [candidateIndices, Nat.card_Icc]
    omega
  refine le_min prob_le_one ?_
  calc worldLaw P π.U (Bool × ℤ)
        (⋂ j ∈ candidateIndices m, {x | ENNReal.ofReal t < cutControl π S rObs K H aₙ b (ℓ j) x})
      ≤ worldLaw P π.U (Bool × ℤ) (⋂ j ∈ candidateIndices m, Θ j ⁻¹' Ioi (ENNReal.ofReal t)) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_all_iff.2 hΘle] with x hx hxmem
        simp only [mem_iInter, mem_ofPred_eq, mem_preimage, mem_Ioi] at hxmem ⊢
        exact fun j hj => lt_of_lt_of_le (hxmem j hj) (hx j)
    _ = ∏ j ∈ candidateIndices m, worldLaw P π.U (Bool × ℤ) (Θ j ⁻¹' Ioi (ENNReal.ofReal t)) :=
    hprod
    _ ≤ ∏ _j ∈ candidateIndices m, ENNReal.ofReal (C / t) :=
        Finset.prod_le_prod fun j _ => hmarkov j
    _ = ENNReal.ofReal (C / t) ^ m := by rw [Finset.prod_const, hcard]

/-- The tail of the cut excess: a union over the four faces. -/
theorem cutExcess_tail {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (hn : 3 * latticeConstant g ≤ (n : ℝ)) (S rObs K H m : ℕ) (aₙ : ℝ)
    (b : ℤ × ℤ) {C : ℝ}
    (hgood : ∀ ℓ : Bool × ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), GoodTot P π (gridRoad g n 0 ℓ) rObs
    x)
    (hmajor : ∀ ℓ : Bool × ℤ, ∃ T : World π.U (Bool × ℤ) → ℝ≥0∞,
      (letI := worldMeasurableSpace π.U (Bool × ℤ); Measurable T) ∧
      (∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), cutControl π S rObs K H aₙ b ℓ x ≤ T x) ∧
      (letI := worldMeasurableSpace π.U (Bool × ℤ);
        ∫⁻ x, T x ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C))
    (hm : 4 < m) {t : ℝ} (ht : 0 < t) :
    worldLaw P π.U (Bool × ℤ)
        {x | ENNReal.ofReal t < cutExcess π ⟨S, rObs, K, H, m, aₙ⟩ b x} ≤
      4 * min 1 (ENNReal.ofReal (C / t) ^ m) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hsub : {x | ENNReal.ofReal t < cutExcess π ⟨S, rObs, K, H, m, aₙ⟩ b x} ⊆
      ⋃ face : Face, ⋂ j ∈ candidateIndices m,
        {x | ENNReal.ofReal t < cutControl π S rObs K H aₙ b (candidateWall b face j) x} := by
    intro x hx
    simp only [mem_ofPred_eq, cutExcess] at hx
    obtain ⟨face, hface⟩ := lt_iSup_iff.1 hx
    refine mem_iUnion.2 ⟨face, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    exact fun j hj => lt_of_lt_of_le hface (iInf₂_le j hj)
  have hfaces : (⋃ face : Face, ⋂ j ∈ candidateIndices m,
        {x : World π.U (Bool × ℤ) | ENNReal.ofReal t <
          cutControl π S rObs K H aₙ b (candidateWall b face j) x}) =
      (⋂ j ∈ candidateIndices m, {x | ENNReal.ofReal t <
          cutControl π S rObs K H aₙ b (candidateWall b Face.plusXi₁ j) x}) ∪
      (⋂ j ∈ candidateIndices m, {x | ENNReal.ofReal t <
          cutControl π S rObs K H aₙ b (candidateWall b Face.minusXi₁ j) x}) ∪
      (⋂ j ∈ candidateIndices m, {x | ENNReal.ofReal t <
          cutControl π S rObs K H aₙ b (candidateWall b Face.plusXi₂ j) x}) ∪
      (⋂ j ∈ candidateIndices m, {x | ENNReal.ofReal t <
          cutControl π S rObs K H aₙ b (candidateWall b Face.minusXi₂ j) x}) := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨face, hx⟩
      cases face
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · rintro (((hx | hx) | hx) | hx)
      · exact ⟨_, hx⟩
      · exact ⟨_, hx⟩
      · exact ⟨_, hx⟩
      · exact ⟨_, hx⟩
  have hb := fun face => face_bound hPF π hn S rObs K H m aₙ b hgood hmajor hm face ht
  calc _ ≤ worldLaw P π.U (Bool × ℤ) (⋃ face : Face, ⋂ j ∈ candidateIndices m,
        {x | ENNReal.ofReal t < cutControl π S rObs K H aₙ b (candidateWall b face j) x}) :=
        measure_mono hsub
    _ ≤ _ := by
        rw [hfaces]
        have hunion : ∀ A B C D : Set (World π.U (Bool × ℤ)),
            worldLaw P π.U (Bool × ℤ) (A ∪ B ∪ C ∪ D) ≤ worldLaw P π.U (Bool × ℤ) A +
              worldLaw P π.U (Bool × ℤ) B + worldLaw P π.U (Bool × ℤ) C + worldLaw P π.U (Bool × ℤ)
              D :=
          fun A B C D => (measure_union_le _ _).trans (add_le_add_left
            ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _)
        refine (hunion _ _ _ _).trans ?_
        refine (add_le_add (add_le_add (add_le_add (hb Face.plusXi₁) (hb Face.minusXi₁))
          (hb Face.plusXi₂)) (hb Face.minusXi₂)).trans (le_of_eq ?_)
        ring

end AhlbergHoffman.Strict.Improvement.CutTailAux
