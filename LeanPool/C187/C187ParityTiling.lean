/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SectorTiling
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-! The final component count once positive permutations preserve one component. -/

@[expose] public section

open Set

namespace C187.PassB

variable {N M : ℕ}

@[simp] theorem permutationSign_one : permutationSign (1 : SpeciesPermutations N M) = 1 := by
  simp [permutationSign]

theorem permutationSign_mul (p q : SpeciesPermutations N M) :
    permutationSign (p * q) = permutationSign p * permutationSign q := by
  simp only [permutationSign, Prod.fst_mul, Prod.snd_mul, Equiv.Perm.sign_mul,
    Units.val_mul, Int.cast_mul]
  ring

theorem permutationSign_cases (p : SpeciesPermutations N M) :
    permutationSign p = 1 ∨ permutationSign p = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2) with hp | hp
  · left
    simp [permutationSign, hp]
  · right
    simp [permutationSign, hp]

theorem exists_odd_speciesPermutation (hN : 2 ≤ N) :
    ∃ p : SpeciesPermutations N M, permutationSign p = -1 := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨(Equiv.swap i j, 1), ?_⟩
  simp [permutationSign, Equiv.Perm.sign_swap hij]

theorem odd_relabel_component_ne {f : Configuration N M → ℝ} (hf : Continuous f)
    (ha : SeparatelyAntisymmetric f) (base : {x : Configuration N M // f x ≠ 0})
    {odd : SpeciesPermutations N M} (hodd : permutationSign odd = -1) :
    (relabelNonzero ha odd base : NodalDomains f) ≠ base := by
  intro heq
  let y := relabelNonzero ha odd base
  have hy : y ∈ connectedComponent base := ConnectedComponents.coe_eq_coe'.mp heq
  have hneg : f y.val = -f base.val := by
    change f (relabel odd base.val) = _
    rw [ha odd, hodd, neg_one_mul]
  have hcont : ContinuousOn (fun x : {x : Configuration N M // f x ≠ 0} ↦ f x.val)
      (connectedComponent base) :=
    (hf.comp continuous_subtype_val).continuousOn
  have hpre := isPreconnected_connectedComponent (x := base)
  have hzero : (0 : ℝ) ∈ (fun x : {x : Configuration N M // f x ≠ 0} ↦ f x.val) ''
      connectedComponent base := by
    rcases lt_or_gt_of_ne base.property with hbase | hbase
    · exact hpre.intermediate_value mem_connectedComponent hy hcont
        ⟨hbase.le, by rw [hneg]; linarith⟩
    · exact hpre.intermediate_value hy mem_connectedComponent hcont
        ⟨by rw [hneg]; linarith, hbase.le⟩
  obtain ⟨z, _, hz⟩ := hzero
  exact z.property hz

/-- Positive-parity stabilization and exhaustion leave exactly two actual nodal domains. -/
theorem two_nodalDomains_of_positive_stabilizer {f : Configuration N M → ℝ}
    (hf : Continuous f) (ha : SeparatelyAntisymmetric f) (hN : 2 ≤ N)
    (base : {x : Configuration N M // f x ≠ 0})
    (horbit : permutationNodalOrbit ha base = univ)
    (hstable : ∀ p : SpeciesPermutations N M, permutationSign p = 1 →
      (relabelNonzero ha p base : NodalDomains f) = base) :
    Nonempty (NodalDomains f ≃ Fin 2) := by
  classical
  obtain ⟨odd, hodd⟩ := exists_odd_speciesPermutation (M := M) hN
  let d₀ : NodalDomains f := base
  let d₁ : NodalDomains f := relabelNonzero ha odd base
  have hdistinct : d₁ ≠ d₀ := odd_relabel_component_ne hf ha base hodd
  have hall (d : NodalDomains f) : d = d₀ ∨ d = d₁ := by
    have hd : d ∈ permutationNodalOrbit ha base := horbit.symm ▸ mem_univ d
    obtain ⟨p, rfl⟩ := hd
    rcases permutationSign_cases p with hp | hp
    · exact Or.inl (hstable p hp)
    · have hinv : permutationSign odd⁻¹ = -1 := by
        have h := permutationSign_mul odd odd⁻¹
        rw [mul_inv_cancel, permutationSign_one, hodd] at h
        linarith
      have hpos : permutationSign (odd⁻¹ * p) = 1 := by
        rw [permutationSign_mul, hinv, hp]
        norm_num
      have h := relabelNonzero_component ha odd (hstable (odd⁻¹ * p) hpos)
      rw [← relabelNonzero_mul, ← mul_assoc, mul_inv_cancel, one_mul] at h
      exact Or.inr h
  let e : Fin 2 → NodalDomains f := fun i ↦ if i = 0 then d₀ else d₁
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [e]
    · intro d
      rcases hall d with rfl | rfl
      · exact ⟨0, by simp [e]⟩
      · exact ⟨1, by simp [e]⟩
  exact ⟨(Equiv.ofBijective e he).symm⟩

end C187.PassB

end
