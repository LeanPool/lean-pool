/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SectorFilling

/-! Pointwise Slater wavefunctions in the exact native separately antisymmetric sector. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

/-- The signed Slater sum expressed using the physical configuration permutation. -/
def signedOccupationWavefunction (f : Fin 2 → ℕ → ℝ → ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) (x : Configuration N M) : ℝ :=
  ∑ p : SpeciesPermutations N M, permutationSign p * occupationTensor f a (relabel p x)

theorem signedOccupationWavefunction_eq_sum (f : Fin 2 → ℕ → ℝ → ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) (x : Configuration N M) :
    signedOccupationWavefunction f a x =
      ∑ p : SpeciesPermutations N M, permutationSign p *
        occupationTensor f (a ∘ particleRelabel p) x := by
  simp only [signedOccupationWavefunction, occupationTensor_relabel]

private theorem sign_mul_right (p q : SpeciesPermutations N M) :
    permutationSign p = permutationSign q * permutationSign (p * q) := by
  have hmul : permutationSign (p * q) = permutationSign p * permutationSign q := by
    unfold permutationSign
    change (((Equiv.Perm.sign (p.1 * q.1) * Equiv.Perm.sign (p.2 * q.2) : ℤˣ) : ℤ) : ℝ) = _
    rw [map_mul, map_mul]
    push_cast
    ring
  have hsq : permutationSign q ^ 2 = 1 := by
    unfold permutationSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign q.1 * Equiv.Perm.sign q.2) with h | h <;>
      rw [h] <;> norm_num
  calc
    _ = permutationSign p * (permutationSign q ^ 2) := by rw [hsq, mul_one]
    _ = _ := by rw [hmul]; ring

theorem separatelyAntisymmetric_signedOccupationWavefunction (f : Fin 2 → ℕ → ℝ → ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) :
    SeparatelyAntisymmetric (signedOccupationWavefunction (N := N) (M := M) f a) := by
  intro q x
  unfold signedOccupationWavefunction
  rw [Finset.mul_sum]
  calc
    _ = ∑ p : SpeciesPermutations N M, permutationSign q *
        (permutationSign (p * q) * occupationTensor f a (relabel (p * q) x)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← relabel_mul, ← mul_assoc, ← sign_mul_right]
    _ = _ := Fintype.sum_equiv (Equiv.mulRight q) _ _ fun p ↦ rfl

theorem signedOccupationSum_ae {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (a : Fin (N + M) → C187.Occupation.Orbital) :
    ⇑(signedOccupationSum (N := N) (M := M) hc hf a) =ᵐ[volume]
      signedOccupationWavefunction f a := by
  let T := fun p : SpeciesPermutations N M ↦ occupationTensorL2 hc hf (a ∘ particleRelabel p)
  let B := fun p : SpeciesPermutations N M ↦ permutationSign p • T p
  have hB (p : SpeciesPermutations N M) :
      ⇑(B p) =ᵐ[volume] fun x ↦ permutationSign p * occupationTensor f (a ∘ particleRelabel p)
          x := by
    filter_upwards [Lp.coeFn_smul (permutationSign p) (T p),
      (memLp_occupationTensor hc hf (a ∘ particleRelabel p)).coeFn_toLp] with x hx htx
    change B p x = permutationSign p * T p x at hx
    change T p x = occupationTensor f (a ∘ particleRelabel p) x at htx
    rw [hx, htx]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ B, ae_all_iff.2 hB] with x hx hb
  change ((∑ p, B p : ConfigurationL2 N M) x) = signedOccupationWavefunction f a x
  rw [hx, Finset.sum_apply, signedOccupationWavefunction_eq_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hb p

theorem signedOccupationSum_mem_sector {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (a : Fin (N + M) → C187.Occupation.Orbital) (p : SpeciesPermutations N M) :
    (fun x ↦ signedOccupationSum hc hf a (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * signedOccupationSum hc hf a x) :=
  separatelyAntisymmetric_congr (separatelyAntisymmetric_signedOccupationWavefunction f a)
    (signedOccupationSum_ae hc hf a) p

theorem labeledOccupationEnergy_relabel (ωx ωy : ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) (p : SpeciesPermutations N M) :
    labeledOccupationEnergy ωx ωy (a ∘ particleRelabel p) = labeledOccupationEnergy ωx ωy a := by
  exact Equiv.sum_comp (particleRelabel p) (fun i ↦ C187.Occupation.orbitalEnergy ωx ωy (a i))


end C187.PassB
