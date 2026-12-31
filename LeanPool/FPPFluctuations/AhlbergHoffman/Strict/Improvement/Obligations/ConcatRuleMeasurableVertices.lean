/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleMeasurableClockAux

/-!
# Patch concatenation: measurability of the vertex sequence

Source: Part V, Definition 3.2 and Section 3.3. Field `measurable_rule` of `AdmissibleRoad` (first
half: the vertex sequence of the coded walk). If the patch selection `γ`
has measurable level sets, the vertex sequence of the concatenated rule is a measurable function of
the configuration.
Proof: by `measurable_pi_iff` it suffices to treat the vertex at one label `i`; since each patch has
length at least one,
the vertex at label `i` is read from the patches `k` with `|k| ≤ |i| + 1`, whose walks `ω ↦ γ (ω ∘
edgeShift (k z))` are
measurable maps into a countable discrete type (`ω ↦ ω ∘ edgeShift v` is measurable); the vertex is
a function of this
finite tuple.

Description of the concatenated rule (`hrule`, common to all the pieces `concatRule_*`). `γ ω` is
the patch from `0` to
`z ≠ 0` read in the configuration `ω`; the patch `k ∈ ℤ` of the road in `ω` is the walk `γ (ω ∘
edgeShift (k z))`,
translated by `k z`, so that it runs from `k z` to `(k+1) z` and pays the weights of `ω`. Writing
`L_k` for its (positive)
length, the road has occurrence labels `S k` (`S 0 = 0`, `S (k+1) = S k + L_k`) at the start of
patch `k`, visits
`k z + (γ …).getVert j` at label `S k + j`, and gives each edge occurrence an equal share of the
nominal interval
`[k/m, (k+1)/m]` (nominal level `(k + (u - S k)/L_k)/m` at the occurrence coordinate `u`). These
conditions determine the
rule uniquely, so a piece quantified over every `rule` satisfying `hrule` is not vacuous
(`concatRule_exists`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The vertex sequence of the concatenated rule is measurable (field `measurable_rule`, first
half).
-/
theorem concatRule_measurable_vertices (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    (hγ : ∀ w : grid.Walk 0 z, MeasurableSet {ω : Config | γ ω = w})
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m)) :
    Measurable (fun ω : Config => (rule ω).val.1) := by
  classical
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  choose S hzero hstep hvertices _hclock using hrule
  let L : ℤ → Config → ℕ := fun k ω => (γ (ω ∘ Bridge.edgeShift (k • z))).length
  have hL (k : ℤ) : Measurable (L k) :=
    ConcatRuleMeasurableClockAux.measurable_length γ hγ (k • z)
  have hS (k : ℤ) : Measurable (fun ω => S ω k) :=
    ConcatRuleMeasurableClockAux.measurable_labels S L hL hzero hstep k
  have hV (k : ℤ) (j : ℕ) : Measurable (fun ω : Config =>
      k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) := by
    let : Countable (grid.Walk 0 z) := SimpleGraph.Walk.support_injective.countable
    let : MeasurableSpace (grid.Walk 0 z) := ⊤
    have hg : Measurable γ := measurable_to_countable' hγ
    have hs : Measurable (fun ω : Config => ω ∘ Bridge.edgeShift (k • z)) :=
      Measurable.of_eval fun e => measurable_pi_apply (Bridge.edgeShift (k • z) e)
    exact (measurable_of_countable (fun w : grid.Walk 0 z =>
      k • z + w.getVert j)).comp (hg.comp hs)
  apply measurable_pi_iff.mpr
  intro i t ht
  have he : (fun ω : Config => (rule ω).val.1 i) ⁻¹' t =
      ⋃ k : ℤ, ⋃ j : ℕ,
        {ω | S ω k + (j : ℤ) = i} ∩ {ω | j ≤ L k ω} ∩
          (fun ω => k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ⁻¹' t := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      have hgrow (k : ℤ) : S ω k + 1 ≤ S ω (k + 1) := by
        rw [hstep ω k]
        have := ConcatRuleClockAux.one_le_length hz (γ (ω ∘ Bridge.edgeShift (k • z)))
        omega
      obtain ⟨k, ha, hb⟩ := ConcatRuleClockAux.exists_label_Ico (S ω) hgrow (i : ℝ)
      have ha' : S ω k ≤ i := by exact_mod_cast ha
      have hb' : i < S ω (k + 1) := by exact_mod_cast hb
      have hlen := hstep ω k
      have hj : (i - S ω k).toNat ≤ L k ω := by
        dsimp only [L]
        omega
      have hi : S ω k + ((i - S ω k).toNat : ℤ) = i := by omega
      refine ⟨k, (i - S ω k).toNat, ⟨hi, hj⟩, ?_⟩
      rw [← hvertices ω k _ hj, hi]
      exact h
    · rintro ⟨k, j, ⟨hi, hj⟩, h⟩
      rw [← hi, hvertices ω k j hj]
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j =>
    ((measurableSet_eq_fun ((hS k).add_const (j : ℤ)) measurable_const).inter
      (measurableSet_le measurable_const (hL k))).inter (hV k j ht)

end AhlbergHoffman.Strict.Improvement
