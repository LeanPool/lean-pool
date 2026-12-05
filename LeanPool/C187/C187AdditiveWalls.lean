/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187LongitudinalRelabel
public import LeanPool.C187.C187WallTilingCount

/-! # Additive walls -/

@[expose] public section

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "G" => SpeciesPermutations N M

theorem longitudinalFirst_relabelLongitudinal (p : G) (x : X) (i : Fin N) :
    longitudinalFirst (relabelLongitudinal p x) i = longitudinalFirst x (p.1.symm i) := by
  rw [← longitudinalFirst_relabel_perm p x i]
  simp [longitudinalFirst, trapAxis]

theorem longitudinalSecond_relabelLongitudinal (p : G) (x : X) (i : Fin M) :
    longitudinalSecond (relabelLongitudinal p x) i = longitudinalSecond x (p.2.symm i) := by
  rw [← longitudinalSecond_relabel_perm p x i]
  simp [longitudinalSecond, trapAxis]

private theorem oscillatorSlater_transverse_relabel {n : ℕ} (ωx ωy : ℝ)
    (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    oscillatorSlater ωx ωy x (y ∘ e) = oscillatorSlater ωx ωy x y := by
  unfold oscillatorSlater
  congr 1
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

theorem zeroCouplingWavefunction_longitudinal_sign (ωx ωy : ℝ) (p : G) (x : X) :
    zeroCouplingWavefunction ωx ωy (relabelLongitudinal p x) =
      permutationSign p * zeroCouplingWavefunction ωx ωy x := by
  refine (show zeroCouplingWavefunction ωx ωy (relabelLongitudinal p x) =
      zeroCouplingWavefunction ωx ωy (relabel p x) from ?_).trans
    (zeroCouplingWavefunction_separatelyAntisymmetric ωx ωy p x)
  have hx₁ : longitudinalFirst (relabelLongitudinal p x) = longitudinalFirst (relabel p x) := by
    funext i
    rw [longitudinalFirst_relabelLongitudinal, longitudinalFirst_relabel_perm]
  have hx₂ : longitudinalSecond (relabelLongitudinal p x) = longitudinalSecond (relabel p x) := by
    funext i
    rw [longitudinalSecond_relabelLongitudinal, longitudinalSecond_relabel_perm]
  have hy₁ :
      (fun i : Fin N ↦ trapAxis 1 (relabel p x) (Fin.castAdd M i)) =
        (fun i : Fin N ↦ trapAxis 1 x (Fin.castAdd M i)) ∘ p.1.symm := by
    funext i
    have h : (particleRelabel p).symm (Fin.castAdd M i) = Fin.castAdd M (p.1.symm i) := by
      apply (particleRelabel p).injective
      simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
    simp [trapAxis, h]
  have hy₂ :
      (fun i : Fin M ↦ trapAxis 1 (relabel p x) (Fin.natAdd N i)) =
        (fun i : Fin M ↦ trapAxis 1 x (Fin.natAdd N i)) ∘ p.2.symm := by
    funext i
    have h : (particleRelabel p).symm (Fin.natAdd N i) = Fin.natAdd N (p.2.symm i) := by
      apply (particleRelabel p).injective
      simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
    simp [trapAxis, h]
  unfold zeroCouplingWavefunction
  rw [hx₁, hx₂, hy₁, hy₂, oscillatorSlater_transverse_relabel, oscillatorSlater_transverse_relabel]
  simp [trapAxis]

private theorem swap_fixes_of_coordinate_eq {n : ℕ} {a : Fin n → ℝ} {i j : Fin n}
    (h : a i = a j) (k : Fin n) : a (Equiv.swap i j k) = a k := by
  by_cases hi : k = i
  · subst k
    simpa only [Equiv.swap_apply_left] using h.symm
  by_cases hj : k = j
  · subst k
    simpa only [Equiv.swap_apply_right] using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem eq_zero_on_longitudinal_walls_of_longitudinal_sign {f : X → ℝ}
    (hf : ∀ (p : G) x, f (relabelLongitudinal p x) = permutationSign p * f x)
    {x : X} (hx : ¬ OffLongitudinalWalls x) : f x = 0 := by
  classical
  have wall (p : G) (hp : permutationSign p = -1)
      (h₁ : ∀ i, longitudinalFirst (relabelLongitudinal p x) i = longitudinalFirst x i)
      (h₂ : ∀ i, longitudinalSecond (relabelLongitudinal p x) i = longitudinalSecond x i) :
      f x = 0 := by
    have heq : relabelLongitudinal p x = x := by
      ext ⟨i, a⟩
      fin_cases a
      · change relabelLongitudinal p x (i, 0) = x (i, 0)
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
        · exact h₁ j
        · exact h₂ j
      · simp
    have h := hf p x
    rw [heq, hp] at h
    linarith
  by_cases hfirst : Function.Injective (longitudinalFirst x)
  · have hsecond : ¬ Function.Injective (longitudinalSecond x) := fun h ↦ hx ⟨hfirst, h⟩
    simp only [Function.Injective, not_forall] at hsecond
    obtain ⟨i, j, heq, hne⟩ := hsecond
    apply wall (1, Equiv.swap i j) (by simp [permutationSign, Equiv.Perm.sign_swap hne])
    · simp [longitudinalFirst_relabelLongitudinal, Equiv.Perm.one_def]
    · simpa [longitudinalSecond_relabelLongitudinal] using swap_fixes_of_coordinate_eq heq
  · simp only [Function.Injective, not_forall] at hfirst
    obtain ⟨i, j, heq, hne⟩ := hfirst
    apply wall (Equiv.swap i j, 1) (by simp [permutationSign, Equiv.Perm.sign_swap hne])
    · simpa [longitudinalFirst_relabelLongitudinal] using swap_fixes_of_coordinate_eq heq
    · simp [longitudinalSecond_relabelLongitudinal, Equiv.Perm.one_def]

end
end C187.PassB
