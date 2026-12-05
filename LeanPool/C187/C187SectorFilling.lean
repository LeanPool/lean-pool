/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SectorTensor

/-! The exact finite occupation arithmetic applies to the surviving configuration coefficients. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

/-- The orbital labels of the particles in the first population. -/
def firstOccupation (a : Fin (N + M) → C187.Occupation.Orbital) (i : Fin N) :
    C187.Occupation.Orbital :=
  a (Fin.castAdd M i)

/-- The orbital labels of the particles in the second population. -/
def secondOccupation (a : Fin (N + M) → C187.Occupation.Orbital) (i : Fin M) :
    C187.Occupation.Orbital :=
  a (Fin.natAdd N i)

/-- The set of orbitals occupied by the first population. -/
def firstFilling (a : Fin (N + M) → C187.Occupation.Orbital) :
    Finset C187.Occupation.Orbital :=
  Finset.univ.image (firstOccupation a)

/-- The set of orbitals occupied by the second population. -/
def secondFilling (a : Fin (N + M) → C187.Occupation.Orbital) :
    Finset C187.Occupation.Orbital :=
  Finset.univ.image (secondOccupation a)

theorem card_firstFilling {a : Fin (N + M) → C187.Occupation.Orbital}
    (ha : Function.Injective (firstOccupation a)) : (firstFilling a).card = N := by
  simp [firstFilling, Finset.card_image_of_injective _ ha]

theorem card_secondFilling {a : Fin (N + M) → C187.Occupation.Orbital}
    (ha : Function.Injective (secondOccupation a)) : (secondFilling a).card = M := by
  simp [secondFilling, Finset.card_image_of_injective _ ha]

private theorem particleRelabel_first (p : SpeciesPermutations N M) (i : Fin N) :
    particleRelabel p (Fin.castAdd M i) = Fin.castAdd M (p.1 i) := by
  simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]

private theorem particleRelabel_second (p : SpeciesPermutations N M) (i : Fin M) :
    particleRelabel p (Fin.natAdd N i) = Fin.natAdd N (p.2 i) := by
  simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]

private theorem comp_swap_eq {ι α : Type*} [DecidableEq ι] {f : ι → α} {i j : ι}
    (h : f i = f j) : f ∘ Equiv.swap i j = f := by
  funext z
  by_cases hi : z = i
  · simp [hi, h]
  by_cases hj : z = j
  · simp [hj, h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Any repeated orbital in either species is eliminated by its within-species transposition. -/
theorem occupationTensorL2_coefficient_zero_of_repeated {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (u : ConfigurationL2 N M)
    (hu : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x))
    (a : Fin (N + M) → C187.Occupation.Orbital)
    (ha : ¬ Function.Injective (firstOccupation a) ∨ ¬ Function.Injective (secondOccupation a)) :
    ⟪u, occupationTensorL2 hc hf a⟫_ℝ = 0 := by
  rcases ha with ha | ha
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ha
    let p : SpeciesPermutations N M := (Equiv.swap i j, 1)
    apply occupationTensorL2_coefficient_zero_of_odd_stabilizer hc hf u hu a p
    · norm_num [p, permutationSign, Equiv.Perm.sign_swap hne]
    · funext z
      refine Fin.addCases (fun z ↦ ?_) (fun z ↦ ?_) z
      · change a (particleRelabel p (Fin.castAdd M z)) = a (Fin.castAdd M z)
        rw [particleRelabel_first]
        exact congrFun (comp_swap_eq hij) z
      · simp [Function.comp_apply, particleRelabel_second, p, Equiv.Perm.one_apply]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ha
    let p : SpeciesPermutations N M := (1, Equiv.swap i j)
    apply occupationTensorL2_coefficient_zero_of_odd_stabilizer hc hf u hu a p
    · norm_num [p, permutationSign, Equiv.Perm.sign_swap hne]
    · funext z
      refine Fin.addCases (fun z ↦ ?_) (fun z ↦ ?_) z
      · simp [Function.comp_apply, particleRelabel_first, p, Equiv.Perm.one_apply]
      · change a (particleRelabel p (Fin.natAdd N z)) = a (Fin.natAdd N z)
        rw [particleRelabel_second]
        exact congrFun (comp_swap_eq hij) z

private theorem exists_perm_of_image_eq {n : ℕ} {a b : Fin n → C187.Occupation.Orbital}
    (hb : Function.Injective b) (h : Finset.univ.image a = Finset.univ.image b) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, a (p i) = b i := by
  have hmatch (i : Fin n) : ∃ j, a j = b i := by
    have hm : b i ∈ Finset.univ.image a := by
      rw [h]
      exact Finset.mem_image_of_mem b (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact ⟨j, hj⟩
  choose q hq using hmatch
  have hqi : Function.Injective q := by
    intro i j hij
    apply hb
    rw [← hq i, ← hq j, hij]
  exact ⟨Equiv.ofBijective q hqi.bijective_of_finite, hq⟩

/-- Two injective orderings of the same two fillings differ by a physical block relabeling. -/
theorem exists_particleRelabel_of_fillings_eq
    {a b : Fin (N + M) → C187.Occupation.Orbital}
    (h₁b : Function.Injective (firstOccupation b)) (h₂b : Function.Injective (secondOccupation b))
    (h₁ : firstFilling a = firstFilling b) (h₂ : secondFilling a = secondFilling b) :
    ∃ p : SpeciesPermutations N M, a ∘ particleRelabel p = b := by
  obtain ⟨p, hp⟩ := exists_perm_of_image_eq h₁b h₁
  obtain ⟨q, hq⟩ := exists_perm_of_image_eq h₂b h₂
  refine ⟨(p, q), ?_⟩
  funext z
  refine Fin.addCases (fun z ↦ ?_) (fun z ↦ ?_) z
  · change a (particleRelabel (p, q) (Fin.castAdd M z)) = b (Fin.castAdd M z)
    rw [particleRelabel_first]
    exact hp z
  · change a (particleRelabel (p, q) (Fin.natAdd N z)) = b (Fin.natAdd N z)
    rw [particleRelabel_second]
    exact hq z

/-- The finite signed tensor sum over the two native permutation groups. -/
def signedOccupationSum {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (a : Fin (N + M) → C187.Occupation.Orbital) : ConfigurationL2 N M :=
  ∑ p : SpeciesPermutations N M, permutationSign p •
    occupationTensorL2 hc hf (a ∘ particleRelabel p)

/-- In the native sector, pairing with a Slater sum reads its single orbit coefficient. -/
theorem inner_signedOccupationSum_of_sector {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (u : ConfigurationL2 N M)
    (hu : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x))
    (a : Fin (N + M) → C187.Occupation.Orbital) :
    ⟪u, signedOccupationSum hc hf a⟫_ℝ =
      (Fintype.card (SpeciesPermutations N M) : ℝ) * ⟪u, occupationTensorL2 hc hf a⟫_ℝ := by
  rw [signedOccupationSum, inner_sum]
  simp only [inner_smul_right]
  calc
    _ = ∑ _p : SpeciesPermutations N M, ⟪u, occupationTensorL2 hc hf a⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro p _
      exact (inner_occupationTensorL2_relabel_of_sector hc hf u hu a p).symm
    _ = _ := by simp

/-- A vector orthogonal to one Slater sum has zero coefficients throughout its filling orbit. -/
theorem occupationTensorL2_coefficient_zero_of_same_fillings {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (u : ConfigurationL2 N M)
    (hu : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x))
    {a b : Fin (N + M) → C187.Occupation.Orbital}
    (ha : ⟪u, signedOccupationSum hc hf a⟫_ℝ = 0)
    (h₁ : firstFilling a = firstFilling b) (h₂ : secondFilling a = secondFilling b) :
    ⟪u, occupationTensorL2 hc hf b⟫_ℝ = 0 := by
  by_cases hb : Function.Injective (firstOccupation b) ∧ Function.Injective (secondOccupation b)
  · obtain ⟨p, hp⟩ := exists_particleRelabel_of_fillings_eq hb.1 hb.2 h₁ h₂
    have hc₀ : (Fintype.card (SpeciesPermutations N M) : ℝ) ≠ 0 := by positivity
    have ha₀ := (mul_eq_zero.mp
      ((inner_signedOccupationSum_of_sector hc hf u hu a).symm.trans ha)).resolve_left hc₀
    have hh := inner_occupationTensorL2_relabel_of_sector hc hf u hu a p
    rw [hp, ha₀] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (permutationSign_ne_zero p)
  · push Not at hb
    have hb' : ¬Function.Injective (firstOccupation b) ∨ ¬Function.Injective (secondOccupation
        b) := by
      by_cases h : Function.Injective (firstOccupation b)
      · exact Or.inr (hb h)
      · exact Or.inl h
    exact occupationTensorL2_coefficient_zero_of_repeated hc hf u hu b hb'

/-- Sum of single-particle energies on the labeled configuration tensor. -/
def labeledOccupationEnergy (ωx ωy : ℝ) (a : Fin (N + M) → C187.Occupation.Orbital) : ℝ :=
  ∑ i, C187.Occupation.orbitalEnergy ωx ωy (a i)

theorem labeledOccupationEnergy_eq_fillingEnergy (ωx ωy : ℝ)
    {a : Fin (N + M) → C187.Occupation.Orbital}
    (h₁ : Function.Injective (firstOccupation a)) (h₂ : Function.Injective (secondOccupation a)) :
    labeledOccupationEnergy ωx ωy a =
      C187.Occupation.sectorFillingEnergy ωx ωy (firstFilling a) (secondFilling a) := by
  unfold labeledOccupationEnergy C187.Occupation.sectorFillingEnergy
      C187.Occupation.fillingEnergy firstFilling secondFilling
  rw [Finset.sum_image h₁.injOn, Finset.sum_image h₂.injOn]
  exact Fin.sum_univ_add (fun i ↦ C187.Occupation.orbitalEnergy ωx ωy (a i))

private theorem particleRelabel_occupation_injective
    {a : Fin (N + M) → C187.Occupation.Orbital}
    (h₁ : Function.Injective (firstOccupation a)) (h₂ : Function.Injective (secondOccupation a)) :
    Function.Injective (fun p : SpeciesPermutations N M ↦ a ∘ particleRelabel p) := by
  intro p q hpq
  apply Prod.ext <;> apply Equiv.ext
  · intro x
    apply h₁
    have hx := congrFun hpq (Fin.castAdd M x)
    simpa only [Function.comp_apply, particleRelabel_first, firstOccupation] using hx
  · intro x
    apply h₂
    have hx := congrFun hpq (Fin.natAdd N x)
    simpa only [Function.comp_apply, particleRelabel_second, secondOccupation] using hx

/-- The square of the normalization factor is the number of block permutations. -/
theorem norm_sq_signedOccupationSum {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (ho : ∀ j, Orthonormal ℝ (fun a ↦ (hf j a).toLp (f j a)))
    {a : Fin (N + M) → C187.Occupation.Orbital}
    (h₁ : Function.Injective (firstOccupation a)) (h₂ : Function.Injective (secondOccupation a)) :
    ‖signedOccupationSum hc hf a‖ ^ 2 = (Fintype.card (SpeciesPermutations N M) : ℝ) := by
  let g := fun p : SpeciesPermutations N M ↦ a ∘ particleRelabel p
  have hg : Orthonormal ℝ (occupationTensorL2 hc hf ∘ g) :=
    (orthonormal_occupationTensorL2 hc hf ho).comp g (particleRelabel_occupation_injective h₁ h₂)
  rw [← real_inner_self_eq_norm_sq, signedOccupationSum]
  change ⟪∑ p, permutationSign p • (occupationTensorL2 hc hf ∘ g) p,
      ∑ p, permutationSign p • (occupationTensorL2 hc hf ∘ g) p⟫_ℝ = _
  rw [hg.inner_sum permutationSign permutationSign Finset.univ]
  have hsign (p : SpeciesPermutations N M) :
      (starRingEnd ℝ) (permutationSign p) * permutationSign p = 1 := by
    unfold permutationSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2) with h | h <;>
      rw [h] <;> norm_num
  simp only [hsign]
  simp

/-- The lowest longitudinal orbitals are filled in each population independently. -/
def groundOccupation (N M : ℕ) : Fin (N + M) → C187.Occupation.Orbital :=
  fun i ↦ Fin.addCases (fun j : Fin N ↦ (j, 0)) (fun j : Fin M ↦ (j, 0)) i

theorem firstOccupation_ground (N M : ℕ) (i : Fin N) :
    firstOccupation (N := N) (M := M) (groundOccupation N M) i = ((i : ℕ), 0) := by
  simp [firstOccupation, groundOccupation]

theorem secondOccupation_ground (N M : ℕ) (i : Fin M) :
    secondOccupation (N := N) (M := M) (groundOccupation N M) i = ((i : ℕ), 0) := by
  simp [secondOccupation, groundOccupation]

theorem firstFilling_ground (N M : ℕ) :
    firstFilling (N := N) (M := M) (groundOccupation N M) = C187.Occupation.groundFilling N := by
  ext ⟨n, k⟩
  simp only [firstFilling, Finset.mem_image, Finset.mem_univ, true_and, firstOccupation_ground,
    C187.Occupation.mem_groundFilling, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨hj ▸ j.isLt, hk.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨n, h⟩, rfl, rfl⟩

theorem secondFilling_ground (N M : ℕ) :
    secondFilling (N := N) (M := M) (groundOccupation N M) = C187.Occupation.groundFilling M := by
  ext ⟨n, k⟩
  simp only [secondFilling, Finset.mem_image, Finset.mem_univ, true_and, secondOccupation_ground,
    C187.Occupation.mem_groundFilling, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨hj ▸ j.isLt, hk.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨n, h⟩, rfl, rfl⟩

/-- Checked gap inequality on each nonzero coefficient orthogonal to the ground Slater sum. -/
theorem labeledOccupationEnergy_add_gap_le_of_coefficient_ne_zero
    {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    {ωx ωy : ℝ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy)
    (u : ConfigurationL2 N M)
    (hu : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x))
    {a b : Fin (N + M) → C187.Occupation.Orbital}
    (ha : ⟪u, signedOccupationSum hc hf a⟫_ℝ = 0)
    (ha₁ : firstFilling a = C187.Occupation.groundFilling N)
    (ha₂ : secondFilling a = C187.Occupation.groundFilling M)
    (hB : ⟪u, occupationTensorL2 hc hf b⟫_ℝ ≠ 0) :
    C187.Occupation.sectorFillingEnergy ωx ωy (C187.Occupation.groundFilling N)
        (C187.Occupation.groundFilling M) +
      C187.Occupation.fillingGap ωx ωy (max N M) ≤ labeledOccupationEnergy ωx ωy b := by
  have hb₁ : Function.Injective (firstOccupation b) := by
    by_contra H
    exact hB (occupationTensorL2_coefficient_zero_of_repeated hc hf u hu b (Or.inl H))
  have hb₂ : Function.Injective (secondOccupation b) := by
    by_contra H
    exact hB (occupationTensorL2_coefficient_zero_of_repeated hc hf u hu b (Or.inr H))
  have hne : firstFilling b ≠ C187.Occupation.groundFilling N ∨
      secondFilling b ≠ C187.Occupation.groundFilling M := by
    by_contra! hg
    exact hB (occupationTensorL2_coefficient_zero_of_same_fillings hc hf u hu ha
      (ha₁.trans hg.1.symm) (ha₂.trans hg.2.symm))
  rw [labeledOccupationEnergy_eq_fillingEnergy ωx ωy hb₁ hb₂]
  exact C187.Occupation.sector_filling_energy_add_gap_le hN hM hx hy
    (card_firstFilling hb₁) (card_secondFilling hb₂) hne


end C187.PassB
