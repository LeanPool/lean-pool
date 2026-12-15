/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187OccupationGap
public import LeanPool.C187.C187SectorTiling
public import LeanPool.C187.C187TensorCompleteness
public import Mathlib.Tactic.FinCases

/-! Occupation coordinates and separate particle permutations on the native Pass B L² space. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

/-- The occupation number along the chosen oscillator axis. -/
def levelOnAxis (a : C187.Occupation.Orbital) (axis : Fin 2) : ℕ :=
  if axis = 0 then a.1 else a.2

/-- One longitudinal and one transverse occupation number per labeled particle. -/
def occupationLevels :
    (Fin (N + M) → C187.Occupation.Orbital) ≃ (Fin (N + M) × Fin 2 → ℕ) where
  toFun a i := levelOnAxis (a i.1) i.2
  invFun f i := (f (i, 0), f (i, 1))
  left_inv a := by
    funext i
    simp [levelOnAxis]
  right_inv f := by
    funext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp [levelOnAxis]

theorem occupationLevels_apply (a : Fin (N + M) → C187.Occupation.Orbital)
    (i : Fin (N + M)) (axis : Fin 2) :
    occupationLevels a (i, axis) = levelOnAxis (a i) axis := rfl

/-- The unsymmetrized wavefunction in the actual labeled configuration. -/
def occupationTensor (f : Fin 2 → ℕ → ℝ → ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) : Configuration N M → ℝ :=
  coordinateProduct (fun i ↦ f i.2 (occupationLevels a i))

theorem memLp_occupationTensor {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (a : Fin (N + M) → C187.Occupation.Orbital) : MemLp (occupationTensor f a) 2 volume :=
  memLp_coordinateProduct (fun i ↦ hc i.2 (occupationLevels a i))
    (fun i ↦ hf i.2 (occupationLevels a i))

/-- The raw configuration eigenmode in L², before population antisymmetrization. -/
def occupationTensorL2 {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (a : Fin (N + M) → C187.Occupation.Orbital) : ConfigurationL2 N M :=
  (memLp_occupationTensor hc hf a).toLp (occupationTensor f a)

theorem orthonormal_occupationTensorL2 {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (ho : ∀ j, Orthonormal ℝ (fun a ↦ (hf j a).toLp (f j a))) :
    Orthonormal ℝ (occupationTensorL2 (N := N) (M := M) hc hf) := by
  exact (orthonormal_coordinateProduct (fun (i : Fin (N + M) × Fin 2) ↦ f i.2)
    (fun i ↦ hc i.2) (fun i ↦ hf i.2) (fun i ↦ ho i.2)).comp
        occupationLevels occupationLevels.injective

theorem occupationTensor_total_of_total {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (ht : ∀ j (u : Lp ℝ 2 (volume : Measure ℝ)),
      (∀ k, ⟪u, (hf j k).toLp (f j k)⟫_ℝ = 0) → u = 0)
    (u : ConfigurationL2 N M) (hu : ∀ a, ⟪u, occupationTensorL2 hc hf a⟫_ℝ = 0) : u = 0 := by
  refine coordinateProduct_total_of_total (J := Fin (N + M) × Fin 2)
    (fun i ↦ f i.2) (fun i ↦ hc i.2) (fun i ↦ hf i.2) (fun i ↦ ht i.2) u ?_
  intro b
  simpa only [occupationTensorL2, occupationTensor, Equiv.apply_symm_apply] using
    hu (occupationLevels.symm b)

theorem occupationTensor_relabel (f : Fin 2 → ℕ → ℝ → ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital)
    (p : SpeciesPermutations N M) (x : Configuration N M) :
    occupationTensor f a (relabel p x) = occupationTensor f (a ∘ particleRelabel p) x := by
  unfold occupationTensor coordinateProduct
  apply Fintype.prod_equiv ((particleRelabel p).symm.prodCongr (Equiv.refl (Fin 2)))
  rintro ⟨i, j⟩
  simp [occupationLevels_apply, relabel_apply, Function.comp_apply]

theorem compMeasurePreserving_occupationTensorL2 {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (a : Fin (N + M) → C187.Occupation.Orbital) (p : SpeciesPermutations N M) :
    Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving (occupationTensorL2 hc
        hf a) =
      occupationTensorL2 hc hf (a ∘ particleRelabel p) := by
  unfold occupationTensorL2
  rw [Lp.toLp_compMeasurePreserving]
  apply MemLp.toLp_congr
  exact Eventually.of_forall (fun x ↦ occupationTensor_relabel f a p x)

private theorem compMeasurePreserving_sector {u : ConfigurationL2 N M}
    (hu : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x)) (p : SpeciesPermutations N M) :
    Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u =
      permutationSign p • u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (relabel p).measurePreserving, hu p,
    Lp.coeFn_smul (permutationSign p) u] with x hcomp hp hsmul
  exact hcomp.trans (hp.trans hsmul.symm)

theorem inner_occupationTensorL2_relabel_of_sector {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (u : ConfigurationL2 N M)
    (hu : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x))
    (a : Fin (N + M) → C187.Occupation.Orbital) (p : SpeciesPermutations N M) :
    ⟪u, occupationTensorL2 hc hf a⟫_ℝ =
      permutationSign p * ⟪u, occupationTensorL2 hc hf (a ∘ particleRelabel p)⟫_ℝ := by
  let A : ConfigurationL2 N M →ₗᵢ[ℝ] ConfigurationL2 N M :=
    Lp.compMeasurePreservingₗᵢ ℝ (relabel p) (relabel p).measurePreserving
  calc
    _ = ⟪A u, A (occupationTensorL2 hc hf a)⟫_ℝ := (A.inner_map_map _ _).symm
    _ = _ := by
      change ⟪Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u,
        Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving
          (occupationTensorL2 hc hf a)⟫_ℝ = _
      rw [compMeasurePreserving_sector hu, compMeasurePreserving_occupationTensorL2,
        real_inner_smul_left]

/-- An odd stabilizer forces the corresponding tensor coefficient to vanish. -/
theorem occupationTensorL2_coefficient_zero_of_odd_stabilizer {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (u : ConfigurationL2 N M)
    (hu : ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x))
    (a : Fin (N + M) → C187.Occupation.Orbital) (p : SpeciesPermutations N M)
    (hs : permutationSign p = -1) (ha : a ∘ particleRelabel p = a) :
    ⟪u, occupationTensorL2 hc hf a⟫_ℝ = 0 := by
  have hsign := inner_occupationTensorL2_relabel_of_sector hc hf u hu a p
  rw [hs, ha, neg_one_mul] at hsign
  linarith


end C187.PassB
