/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.CoverAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Mass.Feasible
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Measurability and deterministic bounds for the supremum of crossing cover masses. -/

@[expose] public section

open MeasureTheory CurvatureVariance FPPLattice Set
open scoped ENNReal BigOperators

namespace FPPCurvature

/-- The integer heights in the closed interval starting at `h` with width `W`. -/
def coverHeightInterval (h W : ℝ) : Set ℤ := {y | h ≤ y ∧ (y : ℝ) ≤ h + W}

/-- The supremum over finite vertex sets in pl:2697. -/
noncomputable def crossingCoverMassSup (ℓ : Vertex 1 → ℝ) (a : ℤ) (s : ℕ) (I : Set ℤ)
    (L : ℝ) (ω : Config 1) : ℝ≥0∞ :=
  ⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V (crossingSupports ℓ ω a s I V L))

private theorem measurableSet_mem_crossingSupports (ℓ : Vertex 1 → ℝ) (a : ℤ) (s : ℕ)
    (I : Set ℤ) (V U : Finset (Vertex 1)) (L : ℝ) :
    MeasurableSet {ω | U ∈ crossingSupports ℓ ω a s I V L} := by
  let Walk := Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y
  let Valid (π : Walk) : Prop :=
    π.2.2.IsPath ∧ IsStripWalk a (a + s) π.2.2 ∧ π.1.1 = a ∧ π.1.2 0 ∈ I ∧
      π.2.1.1 = a + s ∧ π.2.2.support.toFinset ⊆ V ∧ U = π.2.2.support.toFinset
  let E (π : Walk) : Set (Config 1) := {ω | (walkCost ω π.2.2 : ℝ) - ℓ (π.2.1 - π.1) ≤ L}
  have heq : {ω | U ∈ crossingSupports ℓ ω a s I V L} = ⋃ π : {π : Walk // Valid π}, E π := by
    ext ω
    constructor
    · rintro ⟨x, y, π, hp, hs, hx, hi, hy, hv, hl, hu⟩
      exact mem_iUnion.mpr ⟨⟨⟨x, y, π⟩, hp, hs, hx, hi, hy, hv, hu⟩, hl⟩
    · intro hw
      obtain ⟨⟨⟨x, y, π⟩, hp, hs, hx, hi, hy, hv, hu⟩, hl⟩ := mem_iUnion.mp hw
      exact ⟨x, y, π, hp, hs, hx, hi, hy, hv, hl, hu⟩
  rw [heq]
  exact MeasurableSet.iUnion fun π =>
    measurableSet_le ((CurvatureVariance.Infra.FPP.measurable_walkCost_real π.val.2.2).sub_const _)
      measurable_const

private theorem measurableSet_crossingSupports_eq (ℓ : Vertex 1 → ℝ) (a : ℤ) (s : ℕ)
    (I : Set ℤ) (V : Finset (Vertex 1)) (L : ℝ) (S : Finset (Finset (Vertex 1))) :
    MeasurableSet {ω | crossingSupports ℓ ω a s I V L = (S : Set (Finset (Vertex 1)))} := by
  classical
  let E (U : Finset (Vertex 1)) := {ω | U ∈ crossingSupports ℓ ω a s I V L}
  have heq : {ω | crossingSupports ℓ ω a s I V L = (S : Set (Finset (Vertex 1)))} =
      ⋂ U : Finset (Vertex 1), if U ∈ S then E U else (E U)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.ext_iff, Finset.mem_coe]
    apply forall_congr'
    intro U
    by_cases h : U ∈ S <;> simp [h, E]
  rw [heq]
  apply MeasurableSet.iInter
  intro U
  have hE := measurableSet_mem_crossingSupports ℓ a s I V U L
  by_cases h : U ∈ S
  · simpa only [ite_eq_left h] using hE
  · simpa only [ite_eq_right h] using hE.compl

/-- Countable walks detect support membership, and each finite support family is a measurable fiber.
-/
theorem measurable_crossingCoverMassSup (ℓ : Vertex 1 → ℝ) (a : ℤ) (s : ℕ) (I : Set ℤ) (L : ℝ) :
    Measurable (crossingCoverMassSup ℓ a s I L) := by
  classical
  unfold crossingCoverMassSup
  apply Measurable.iSup
  intro V B _
  let index := {S : Finset (Finset (Vertex 1)) // ENNReal.ofReal (fracCoverMass V S) ∈ B}
  have heq : (fun ω => ENNReal.ofReal (fracCoverMass V (crossingSupports ℓ ω a s I V L))) ⁻¹' B =
      ⋃ S : index, {ω | crossingSupports ℓ ω a s I V L = (S.val : Set (Finset (Vertex 1)))} := by
    ext ω
    constructor
    · intro hw
      let S := (crossingSupports_finite ℓ ω a s I V L).toFinset
      have hS : (S : Set (Finset (Vertex 1))) = crossingSupports ℓ ω a s I V L :=
        Set.Finite.coe_toFinset _
      exact mem_iUnion.mpr ⟨⟨S, hS.symm ▸ hw⟩, hS.symm⟩
    · intro hw
      obtain ⟨⟨S, hS⟩, he⟩ := mem_iUnion.mp hw
      change crossingSupports ℓ ω a s I V L = (S : Set (Finset (Vertex 1))) at he
      change ENNReal.ofReal (fracCoverMass V (crossingSupports ℓ ω a s I V L)) ∈ B
      rwa [he]
  rw [heq]
  exact MeasurableSet.iUnion fun S => measurableSet_crossingSupports_eq ℓ a s I V L S.val

private theorem crossing_start_count_le (V : Finset (Vertex 1)) (a : ℤ) (h W : ℝ) (hW : 0 ≤ W) :
    (({x : Vertex 1 | x ∈ V ∧ x.1 = a ∧ x.2 0 ∈ coverHeightInterval h W}.ncard : ℕ) : ℝ)
      ≤ W + 1 := by
  classical
  let S := V.filter (fun x => x.1 = a ∧ x.2 0 ∈ coverHeightInterval h W)
  have he : (S : Set (Vertex 1)) = {x | x ∈ V ∧ x.1 = a ∧ x.2 0 ∈ coverHeightInterval h W} := by
    ext x
    simp [S]
  rw [← he, Set.ncard_coe_finset]
  have hc : S.card ≤ (Finset.Icc ⌈h⌉ ⌊h + W⌋).card := by
    apply Finset.card_le_card_of_injOn (fun x : Vertex 1 => x.2 0)
    · intro x hx
      obtain ⟨hl, hu⟩ := (Finset.mem_filter.mp (show x ∈ S from hx)).2.2
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hl, Int.le_floor.mpr hu⟩
    · intro x hx y hy hxy
      refine Prod.ext ?_ (funext fun i => ?_)
      · exact ((Finset.mem_filter.mp (show x ∈ S from hx)).2.1).trans
          ((Finset.mem_filter.mp (show y ∈ S from hy)).2.1).symm
      · simpa only [Fin.eq_zero i] using hxy
  apply (Nat.cast_le.mpr hc).trans
  rw [Int.card_Icc]
  by_cases hp : 0 ≤ ⌊h + W⌋ + 1 - ⌈h⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]
    push_cast
    linarith only [Int.floor_le (h + W), Int.le_ceil h]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hp), Nat.cast_zero]
    linarith only [hW]

/-- Covering just the starts gives a bound uniform in the finite graph. -/
theorem crossingCoverMassSup_le_width_add_one (ℓ : Vertex 1 → ℝ) (a : ℤ) (s : ℕ)
    (h W L : ℝ) (hW : 0 ≤ W) (ω : Config 1) :
    crossingCoverMassSup ℓ a s (coverHeightInterval h W) L ω ≤ ENNReal.ofReal (W + 1) :=
  iSup_le fun V => ENNReal.ofReal_le_ofReal
    ((fracCoverMass_crossingSupports_le_card ℓ ω a s _ V L).trans (crossing_start_count_le V a h W
      hW))

/-- If all intervals in a finite cover have mass at most `B`, their masses bound the mass
on the union by summing near-optimal fractional covers. -/
theorem crossingCoverMassSup_le_of_windows {N : ℕ} (hN : 0 < N) (ℓ : Vertex 1 → ℝ) (ω : Config 1)
    (a : ℤ) (s : ℕ) (I : Set ℤ) (J : Fin N → Set ℤ) (L B : ℝ) (hB : 0 ≤ B)
    (hI : ∀ y ∈ I, ∃ i, y ∈ J i)
    (hJ : ∀ i, crossingCoverMassSup ℓ a s (J i) L ω ≤ ENNReal.ofReal B) :
    crossingCoverMassSup ℓ a s I L ω ≤ ENNReal.ofReal (N * B) := by
  classical
  refine iSup_le fun V => ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  let m := fracCoverMass V (crossingSupports ℓ ω a s I V L)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm : B < m / N := (lt_div_iff₀ hn).2 (by simpa only [mul_comm B] using hlt)
  have hc (i : Fin N) := (le_iSup (fun V => ENNReal.ofReal (fracCoverMass V
      (crossingSupports ℓ ω a s (J i) V L))) V).trans (hJ i)
  have hex (i : Fin N) := exists_isFracVertexCover_crossingSupports_sum_lt ℓ ω a s (J i) V L
    (((ENNReal.ofReal_le_ofReal_iff hB).mp (hc i)).trans_lt hm)
  choose A hA using hex
  have hsum : IsFracVertexCover V (crossingSupports ℓ ω a s I V L) (fun x => ∑ i, A i x) := by
    refine ⟨fun x => Finset.sum_nonneg fun i _ => (hA i).1.1 x, fun x hx => ?_, ?_⟩
    · exact Finset.sum_eq_zero fun i _ => (hA i).1.2.1 x hx
    · intro U hU
      obtain ⟨x, y, π, hp, hs, hx, hi, hy, hv, hl, hu⟩ := hU
      obtain ⟨i, hi⟩ := hI _ hi
      have hmem : U ∈ crossingSupports ℓ ω a s (J i) V L := ⟨x, y, π, hp, hs, hx, hi, hy, hv, hl,
      hu⟩
      calc
        1 ≤ ∑ x ∈ U, A i x := (hA i).1.2.2 U hmem
        _ ≤ ∑ x ∈ U, ∑ j, A j x :=
          Finset.sum_le_sum fun x _ => Finset.single_le_sum (fun j _ => (hA j).1.1 x)
          (Finset.mem_univ i)
  have hmass := fracCoverMass_le V _ hsum
  rw [Finset.sum_comm] at hmass
  have hlt : (∑ i : Fin N, ∑ x ∈ V, A i x) < ∑ _i : Fin N, m / N :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i _ => (hA i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [mul_div_cancel₀ _ hn.ne'] at hlt
  exact hlt.not_ge hmass

end FPPCurvature
