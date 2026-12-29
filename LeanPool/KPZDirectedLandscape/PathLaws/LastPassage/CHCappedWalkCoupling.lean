/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkCoupling
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Capped finite walk couplings for Corwin–Hammond §6. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.AvoidingWalk

private theorem map_uniform_mass {A D W : Type*} [Fintype A] [Fintype D] [DecidableEq A] [Countable
  W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (E : Set W) (hE : E.Finite) (e : A ≃ E) (q : PMF D) (f : D → A)
    (hf : ∀ a, ∑ d with f d = a, q d = ENNReal.ofReal (Fintype.card A : ℝ)⁻¹) :
    Measure.map (fun d => (e (f d)).val) q.toMeasure = uniformOn E := by
  -- This singleton-mass argument allows a countable ambient type with a finite carrier;
  -- the older singleton lemma has a finite-ambient-type restriction.
  classical
  let : Finite E := hE.to_subtype
  let : Fintype E := Fintype.ofFinite E
  -- Compare singleton masses using the unique feasible point over each state.
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w),
    PMF.toMeasure_apply_fintype, uniformOn, cond_apply hE.measurableSet]
  have hcard : Measure.count E = (Fintype.card A : ENNReal) := by
    rw [Measure.count_apply hE.measurableSet, ← Set.coe_fintypeCard,
      ← Fintype.card_congr e]
    simp
  by_cases hw : w ∈ E
  · let a := e.symm ⟨w, hw⟩
    have hpre (d : D) : (e (f d)).val = w ↔ f d = a := by
      rw [← e.apply_eq_iff_eq, Equiv.apply_symm_apply, Subtype.ext_iff]
    have hinter : E ∩ {w} = {w} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hw)
    have ha : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
    rw [hinter, Measure.count_singleton, mul_one, hcard,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos ha, ← hf a, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hpre]
  · have hinter : E ∩ {w} = ∅ := by
      exact Set.inter_comm _ _ |>.trans (Set.singleton_inter_eq_empty.mpr hw)
    rw [hinter, measure_empty, mul_zero]
    apply Finset.sum_eq_zero
    intro d _
    apply Set.indicator_of_notMem
    intro hd
    have hew : (e (f d)).val = w := hd
    exact hw (hew ▸ (e (f d)).property)

/-- Finite helper for the first wall-removal comparison in Corwin–Hammond
Lemma 5.2: with endpoints and the common ceiling fixed, ordered lower walls
give an ordered coupling of the two one-row ensembles. The reused one-wall
coupling argument is the synchronous corner-flip construction of §6,
Lemmas 2.6–2.7. -/
theorem exists_uniform_ordered_coupling_under_ceiling {m : ℕ}
    (b c g p : Fin (m + 2) → ℤ) (l r : Fin 1 → ℤ)
    (hbc : ∀ t, b t ≤ c t) :
    let A := {z : Heights 1 m |
      Admissible Set.univ b l r p z ∧ ∀ t, z 0 t < g t}
    let B := {z : Heights 1 m |
      Admissible Set.univ c l r p z ∧ ∀ t, z 0 t < g t}
    B.Nonempty →
      ∃ Q : ProbabilityMeasure (Heights 1 m × Heights 1 m),
        (Q.map Prod.fst : Measure _) = uniformOn A ∧
        (Q.map Prod.snd : Measure _) = uniformOn B ∧
        (Q : Measure (Heights 1 m × Heights 1 m)) {z | ∀ t, z.1 0 t ≤ z.2 0 t} = 1 := by
  classical
  dsimp only
  intro hB
  let A : Set (Heights 1 m) := {z | Admissible Set.univ b l r p z ∧ ∀ t, z 0 t < g t}
  let B : Set (Heights 1 m) := {z | Admissible Set.univ c l r p z ∧ ∀ t, z 0 t < g t}
  let : Finite {z : Heights 1 m // Admissible Set.univ b l r p z} :=
    finite_admissible Set.univ b l r p
  let : Finite {z : Heights 1 m // Admissible Set.univ c l r p z} :=
    finite_admissible Set.univ c l r p
  let : Finite A := Finite.of_injective
    (fun z : A => (⟨z.val, z.property.1⟩ : {z : Heights 1 m // Admissible Set.univ b l r p z}))
    (fun x y h => Subtype.ext (congrArg (fun z : {z : Heights 1 m //
      Admissible Set.univ b l r p z} => z.val) h))
  let : Finite B := Finite.of_injective
    (fun z : B => (⟨z.val, z.property.1⟩ : {z : Heights 1 m // Admissible Set.univ c l r p z}))
    (fun x y h => Subtype.ext (congrArg (fun z : {z : Heights 1 m //
      Admissible Set.univ c l r p z} => z.val) h))
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let T : Set (A × B) := {z | ∀ t, z.1.val 0 t ≤ z.2.val 0 t}
  let : Fintype T := Fintype.ofFinite T
  let : MeasurableSpace T := ⊤
  let : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  let : Finite {z : Heights 1 m // Admissible Set.univ b l r p z ∧ ∀ t, z 0 t < g t} :=
    finite_capped_state b g p l r
  let : Finite {z : Heights 1 m // Admissible Set.univ c l r p z ∧ ∀ t, z 0 t < g t} :=
    finite_capped_state c g p l r
  -- Turn the finite stationary weights into a probability mass function.
  obtain ⟨mass, hm, hsum, hfirst, hsecond⟩ :
      ∃ mass : T → ℝ, (∀ z, 0 ≤ mass z) ∧ (∑ z, mass z = 1) ∧
        (∀ x : A, ∑ z with z.val.1 = x, mass z = (Fintype.card A : ℝ)⁻¹) ∧
        (∀ y : B, ∑ z with z.val.2 = y, mass z = (Fintype.card B : ℝ)⁻¹) := by
    exact exists_uniform_ordered_capped_mass b c g p l r hbc hB.to_subtype
  have hnorm : ∑ z, ENNReal.ofReal (mass z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z), hsum, ENNReal.ofReal_one]
  let q : PMF T := PMF.ofFintype (fun z => ENNReal.ofReal (mass z)) hnorm
  have hfirst' (a : A) : ∑ z with z.val.1 = a, q z =
      ENNReal.ofReal (Fintype.card A : ℝ)⁻¹ := by
    simp only [q, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z), hfirst]
  have hsecond' (a : B) : ∑ z with z.val.2 = a, q z =
      ENNReal.ofReal (Fintype.card B : ℝ)⁻¹ := by
    simp only [q, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z), hsecond]
  let J (z : T) : Heights 1 m × Heights 1 m := (z.val.1.val, z.val.2.val)
  have hJ : Measurable J := measurable_of_countable _
  let Q : ProbabilityMeasure (Heights 1 m × Heights 1 m) :=
    ⟨Measure.map J q.toMeasure, (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr
      inferInstance⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · -- The first projection has the uniform law on the literal lower feasible set.
    change Measure.map Prod.fst (Measure.map J q.toMeasure) = uniformOn A
    rw [Measure.map_map measurable_fst hJ]
    exact map_uniform_mass A (Set.toFinite A) (Equiv.refl A) q (fun z => z.val.1) hfirst'
  · -- The second projection has the corresponding upper feasible law.
    change Measure.map Prod.snd (Measure.map J q.toMeasure) = uniformOn B
    rw [Measure.map_map measurable_snd hJ]
    exact map_uniform_mass B (Set.toFinite B) (Equiv.refl B) q (fun z => z.val.2) hsecond'
  · -- Every point of the ordered pair subtype belongs to the order event.
    change Measure.map J q.toMeasure {z | ∀ t, z.1 0 t ≤ z.2 0 t} = 1
    rw [Measure.map_apply hJ ((Set.to_countable _).measurableSet)]
    apply (PMF.toMeasure_apply_eq_one_iff q ((Set.to_countable _).measurableSet)).mpr
    intro z _
    exact z.property

end PathLaws.AvoidingWalk
