/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux

/-! # Measurability of the canonical crossings and of the grid journey excess -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The least element of a set of integers that depends measurably on `x` (with the convention
`sInf = 0` of `ℤ` for sets that are empty or unbounded below) is a measurable function of `x`. -/
theorem measurable_sInf_int {ψ : Ω → ℤ → Prop} (hψ : ∀ k, MeasurableSet {x | ψ x k}) :
    Measurable (fun x => sInf {k : ℤ | ψ x k}) := by
  refine measurable_to_countable' fun m => ?_
  have hbdd : MeasurableSet {x | (∃ k, ψ x k) ∧ ∃ b : ℤ, ∀ k, ψ x k → b ≤ k} := by
    have h1 : MeasurableSet {x | ∃ k, ψ x k} := by
      have : {x | ∃ k, ψ x k} = ⋃ k : ℤ, {x | ψ x k} := by ext x; simp
      rw [this]
      exact MeasurableSet.iUnion hψ
    have h2 : MeasurableSet {x | ∃ b : ℤ, ∀ k, ψ x k → b ≤ k} := by
      have : {x | ∃ b : ℤ, ∀ k, ψ x k → b ≤ k} = ⋃ b : ℤ, ⋂ k : ℤ, {x | ψ x k → b ≤ k} := by
        ext x; simp
      rw [this]
      refine MeasurableSet.iUnion fun b => MeasurableSet.iInter fun k => ?_
      by_cases hk : b ≤ k
      · have : {x | ψ x k → b ≤ k} = univ := by ext x; simp [hk]
        rw [this]
        exact MeasurableSet.univ
      · have : {x | ψ x k → b ≤ k} = {x | ψ x k}ᶜ := by ext x; simp [hk]
        rw [this]
        exact (hψ k).compl
    exact h1.inter h2
  have hset : (fun x => sInf {k : ℤ | ψ x k}) ⁻¹' {m} =
      ({x | ψ x m} ∩ ⋂ k ∈ {k : ℤ | k < m}, {x | ψ x k}ᶜ) ∪
        ({x | (∃ k, ψ x k) ∧ ∃ b : ℤ, ∀ k, ψ x k → b ≤ k}ᶜ ∩ {_x | m = 0}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff]
    by_cases h : (∃ k, ψ x k) ∧ ∃ b : ℤ, ∀ k, ψ x k → b ≤ k
    · obtain ⟨⟨k₀, hk₀⟩, b, hb⟩ := h
      have hne : ({k : ℤ | ψ x k}).Nonempty := ⟨k₀, hk₀⟩
      have hbb : BddBelow {k : ℤ | ψ x k} := ⟨b, fun k hk => hb k hk⟩
      have hmem := Int.csInf_mem hne hbb
      have hle : ∀ k, ψ x k → sInf {k : ℤ | ψ x k} ≤ k := fun k hk => csInf_le hbb hk
      constructor
      · intro hm
        left
        subst hm
        refine ⟨hmem, fun k hk hψk => ?_⟩
        exact absurd (hle k hψk) (not_le.mpr hk)
      · rintro (⟨hm, hlt⟩ | ⟨hn, _⟩)
        · apply le_antisymm (hle m hm)
          by_contra hlt'
          exact hlt _ (not_le.mp hlt') hmem
        · exact absurd ⟨⟨k₀, hk₀⟩, b, hb⟩ hn
    · have hnb : sInf {k : ℤ | ψ x k} = 0 := by
        by_cases hne : ({k : ℤ | ψ x k}).Nonempty
        · have hnbb : ¬ BddBelow {k : ℤ | ψ x k} := by
            rintro ⟨b, hb⟩
            exact h ⟨hne, b, fun k hk => hb hk⟩
          exact Int.csInf_of_not_bddBelow hnbb
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          exact Int.csInf_empty
      constructor
      · intro hm
        right
        exact ⟨h, by rw [← hm, hnb]⟩
      · rintro (⟨hm, hlt⟩ | ⟨_, hm⟩)
        · exact absurd ⟨⟨m, hm⟩, m, fun k hk => by
            by_contra hkm
            exact hlt k (not_le.mp hkm) hk⟩ h
        · rw [hnb, hm]
  rw [hset]
  exact (( hψ m).inter (MeasurableSet.biInter (to_countable _) fun k _ => (hψ k).compl)).union
    (hbdd.compl.inter (MeasurableSet.const _))

open Classical in
/-- Abstract form of the canonical choice in `crossingVertex`: least index among countably many
measurable
conditions, then the least companion index. The fibres of the resulting `Option (ℤ × ℤ)` are
  measurable. -/
theorem measurableSet_leastPair_eq {okA : Ω → ℤ → Prop} {okB : Ω → ℤ → ℤ → Prop}
    (hA : ∀ k, MeasurableSet {x | okA x k}) (hB : ∀ k l, MeasurableSet {x | okB x k l})
    (v : Option (ℤ × ℤ)) :
    MeasurableSet {x | (if ∃ k, okA x k then
      some (sInf {k | okA x k}, sInf {l | okB x (sInf {k | okA x k}) l}) else none) = v} := by
  have hE : MeasurableSet {x | ∃ k, okA x k} := by
    have : {x | ∃ k, okA x k} = ⋃ k : ℤ, {x | okA x k} := by ext x; simp
    rw [this]
    exact MeasurableSet.iUnion hA
  have hkA : Measurable (fun x => sInf {k : ℤ | okA x k}) := measurable_sInf_int hA
  have hkB : Measurable (fun x => sInf {l : ℤ | okB x (sInf {k | okA x k}) l}) :=
    copyMeasurable_select hkA (F := fun k x => sInf {l : ℤ | okB x k l})
      (fun k => measurable_sInf_int (hB k))
  rcases v with _ | ⟨a, b⟩
  · have : {x | (if ∃ k, okA x k then
        some (sInf {k | okA x k}, sInf {l | okB x (sInf {k | okA x k}) l}) else none) = none} =
        {x | ∃ k, okA x k}ᶜ := by
      ext x
      by_cases h : ∃ k, okA x k
      · simp [h]
      · simp [not_exists.mp h]
    rw [this]
    exact hE.compl
  · have : {x | (if ∃ k, okA x k then
        some (sInf {k | okA x k}, sInf {l | okB x (sInf {k | okA x k}) l}) else none) =
          some (a, b)} =
        {x | ∃ k, okA x k} ∩ ({x | sInf {k | okA x k} = a} ∩
          {x | sInf {l | okB x (sInf {k | okA x k}) l} = b}) := by
      ext x
      by_cases h : ∃ k, okA x k <;> simp [h]
    rw [this]
    exact hE.inter ((hkA (measurableSet_singleton a)).inter (hkB (measurableSet_singleton b)))

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Every fibre of the canonical crossing of two copies is a measurable set of worlds. -/
theorem measurableSet_crossingVertex_eq (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    (v : Option (ℤ × ℤ)) :
    letI := worldMeasurableSpace π.U Λ
    MeasurableSet {x : World π.U Λ | crossingVertex π cA cB o x = v} := by
  let _ := worldMeasurableSpace π.U Λ
  have hRA := copyMeasurable_walk π cA
  have hRB := copyMeasurable_walk π cB
  have hAt (k : ℤ) : Measurable (fun x : World π.U Λ => (copyWalk π cA x).val.2 k) :=
    (continuous_eval_const (k : ℝ)).measurable.comp (measurable_snd.comp hRA)
  have hBt (k : ℤ) : Measurable (fun x : World π.U Λ => (copyWalk π cB x).val.2 k) :=
    (continuous_eval_const (k : ℝ)).measurable.comp (measurable_snd.comp hRB)
  have hAv (k : ℤ) : Measurable (fun x : World π.U Λ => (copyWalk π cA x).val.1 k) :=
    Roads.measurable_walkVertex hRA (measurable_const (a := k))
  have hBv (k : ℤ) : Measurable (fun x : World π.U Λ => (copyWalk π cB x).val.1 k) :=
    Roads.measurable_walkVertex hRB (measurable_const (a := k))
  have hokB (kA kB : ℤ) : MeasurableSet {x : World π.U Λ |
      (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
        |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)} :=
    (measurableSet_eq_fun (hBv kB) (hAv kA)).inter
      (measurableSet_le (continuous_abs.measurable.comp ((hBt kB).sub_const _)) measurable_const)
  have hokA (kA : ℤ) : MeasurableSet {x : World π.U Λ |
      |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
        ∃ kB, (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
          |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)} := by
    have hex : MeasurableSet {x : World π.U Λ | ∃ kB, (copyWalk π cB x).val.1 kB = (copyWalk π cA
    x).val.1 kA ∧
        |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)} := by
      have : {x : World π.U Λ | ∃ kB, (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
          |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)} =
          ⋃ kB : ℤ, {x : World π.U Λ | (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
            |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000)} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iUnion (hokB kA)
    exact (measurableSet_le (continuous_abs.measurable.comp ((hAt kA).sub_const _))
      measurable_const).inter hex
  exact measurableSet_leastPair_eq hokA (fun k l => hokB k l) v

/-- The value of the grid journey excess once the three canonical crossings are fixed (`0` if one is
missing).
-/
noncomputable def journeyValue (π : RoadPair P g n) (j i' : ℤ)
    (b : Option (ℤ × ℤ) × Option (ℤ × ℤ) × Option (ℤ × ℤ)) (x : World π.U (Bool × ℤ)) : ℝ :=
  match b with
  | (some (a₁, _), some (a₂, b₂), some (_, b₃)) =>
      forwardExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (false, j)) x) a₁ a₂ +
        forwardExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (true, i')) x) b₂ b₃
  | _ => 0

/-- The grid journey excess is a measurable function of the world, with no hypothesis on the pair.
-/
theorem gridJourneyExcess_getD_measurable (π : RoadPair P g n) (i j i' j' : ℤ) :
    letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (fun x => (gridJourneyExcess π i j i' j' x).getD 0) := by
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hV (cA cB : RoadCopy (Bool × ℤ)) (o : Plane) :
      Measurable (fun x : World π.U (Bool × ℤ) => crossingVertex π cA cB o x) :=
    measurable_to_countable' fun v => measurableSet_crossingVertex_eq π cA cB o v
  have hk := (hV (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g)).prodMk
    ((hV (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i'))
      ((i' : ℝ) • directionA g + (j : ℝ) • directionB g)).prodMk
    (hV (gridRoad g n 0 (false, j')) (gridRoad g n 0 (true, i'))
      ((i' : ℝ) • directionA g + (j' : ℝ) • directionB g)))
  have hsel := copyMeasurable_select hk (F := fun b x => journeyValue π j i' b x) (fun b => by
    rcases b with ⟨_ | ⟨a₁, c₁⟩, _ | ⟨a₂, b₂⟩, _ | ⟨a₃, b₃⟩⟩ <;> simp only [journeyValue] <;>
      first
      | exact measurable_const
      | exact (copyMeasurable_forward f.h n measurable_fst (copyMeasurable_walk π _)
          measurable_const measurable_const).add
          (copyMeasurable_forward f.h n measurable_fst (copyMeasurable_walk π _)
          measurable_const measurable_const))
  have heq : (fun x : World π.U (Bool × ℤ) => (gridJourneyExcess π i j i' j' x).getD 0) =
      fun x => journeyValue π j i' (crossingVertex π (gridRoad g n 0 (false, j))
          (gridRoad g n 0 (true, i)) ((i : ℝ) • directionA g + (j : ℝ) • directionB g) x,
        crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i'))
          ((i' : ℝ) • directionA g + (j : ℝ) • directionB g) x,
        crossingVertex π (gridRoad g n 0 (false, j')) (gridRoad g n 0 (true, i'))
          ((i' : ℝ) • directionA g + (j' : ℝ) • directionB g) x) x := by
    funext x
    unfold gridJourneyExcess
    generalize crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) x = v₁
    generalize crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i'))
      ((i' : ℝ) • directionA g + (j : ℝ) • directionB g) x = v₂
    generalize crossingVertex π (gridRoad g n 0 (false, j')) (gridRoad g n 0 (true, i'))
      ((i' : ℝ) • directionA g + (j' : ℝ) • directionB g) x = v₃
    rcases v₁ with _ | ⟨a₁, c₁⟩ <;> rcases v₂ with _ | ⟨a₂, b₂⟩ <;>
      rcases v₃ with _ | ⟨a₃, b₃⟩ <;> rfl
  rw [heq]
  exact hsel

end AhlbergHoffman.Strict.Improvement
