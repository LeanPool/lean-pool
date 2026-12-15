/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AmbientFormReindex
public import LeanPool.C187.C187AdditiveAxisEnergy
public import LeanPool.C187.C187AdditiveNodalCount

/-! # Longitudinal relabel -/

@[expose] public section

open Filter MeasureTheory

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "L" => (N + M)
local notation "Coord" => (Fin L × Fin 2)
local notation "X" => Configuration N M

/-- A population relabeling on only the longitudinal coordinate. -/
def longitudinalIndex (p : SpeciesPermutations N M) : Equiv.Perm Coord :=
  let e := particleAxisIndexEquiv L
  e.trans (((particleRelabel p).sumCongr (Equiv.refl (Fin L))).trans e.symm)

@[simp] theorem longitudinalIndex_zero (p : SpeciesPermutations N M) (i : Fin L) :
    longitudinalIndex p (i, 0) = (particleRelabel p i, 0) := by
  simp [longitudinalIndex, particleAxisIndexEquiv]

@[simp] theorem longitudinalIndex_one (p : SpeciesPermutations N M) (i : Fin L) :
    longitudinalIndex p (i, 1) = (i, 1) := by
  simp [longitudinalIndex, particleAxisIndexEquiv]

@[simp] theorem longitudinalIndex_symm_zero (p : SpeciesPermutations N M) (i : Fin L) :
    (longitudinalIndex p).symm (i, 0) = ((particleRelabel p).symm i, 0) := by
  apply (longitudinalIndex p).injective
  simp

@[simp] theorem longitudinalIndex_symm_one (p : SpeciesPermutations N M) (i : Fin L) :
    (longitudinalIndex p).symm (i, 1) = (i, 1) := by
  apply (longitudinalIndex p).injective
  simp

theorem longitudinalIndex_inv (p : SpeciesPermutations N M) :
    longitudinalIndex p⁻¹ = (longitudinalIndex p).symm := by
  have h : particleRelabel p⁻¹ = (particleRelabel p).symm := by
    apply (mul_right_cancel (b := particleRelabel p))
    rw [← particleRelabel_mul, inv_mul_cancel, particleRelabel_one]
    change 1 = (particleRelabel p)⁻¹ * particleRelabel p
    rw [inv_mul_cancel]
  apply Equiv.ext
  rintro ⟨i, a⟩
  fin_cases a <;> simp [h]

/-- The configuration isometry that permutes only longitudinal coordinates. -/
def relabelLongitudinal (p : SpeciesPermutations N M) : X ≃ₗᵢ[ℝ] X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (longitudinalIndex p)

@[simp] theorem relabelLongitudinal_zero (p : SpeciesPermutations N M) (x : X) (i : Fin L) :
    relabelLongitudinal p x (i, 0) = x ((particleRelabel p).symm i, 0) := by
  change x ((longitudinalIndex p).symm (i, 0)) = _
  simp

@[simp] theorem relabelLongitudinal_one (p : SpeciesPermutations N M) (x : X) (i : Fin L) :
    relabelLongitudinal p x (i, 1) = x (i, 1) := by
  change x ((longitudinalIndex p).symm (i, 1)) = _
  simp

theorem relabelLongitudinal_inv (p : SpeciesPermutations N M) :
    relabelLongitudinal p⁻¹ = (relabelLongitudinal p).symm := by
  unfold relabelLongitudinal
  rw [longitudinalIndex_inv, LinearIsometryEquiv.piLpCongrLeft_symm]

theorem relabelLongitudinal_mul (p q : SpeciesPermutations N M) (x : X) :
    relabelLongitudinal (p * q) x = relabelLongitudinal p (relabelLongitudinal q x) := by
  ext ⟨i, a⟩
  fin_cases a
  · change relabelLongitudinal (p * q) x (i, 0) =
      relabelLongitudinal p (relabelLongitudinal q x) (i, 0)
    simp only [relabelLongitudinal_zero, particleRelabel_mul]
    change x (((particleRelabel p * particleRelabel q)⁻¹) i, 0) = _
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    rfl
  · simp

theorem relabel_relabelLongitudinal (p q : SpeciesPermutations N M) (x : X) :
    relabel p (relabelLongitudinal q x) =
      relabelLongitudinal (p * q * p⁻¹) (relabel p x) := by
  ext ⟨i, a⟩
  fin_cases a
  · change relabel p (relabelLongitudinal q x) (i, 0) =
      relabelLongitudinal (p * q * p⁻¹) (relabel p x) (i, 0)
    simp only [relabel_apply, relabelLongitudinal_zero, particleRelabel_mul]
    have hinv : particleRelabel p⁻¹ = (particleRelabel p)⁻¹ := by
      apply (mul_right_cancel (b := particleRelabel p))
      rw [← particleRelabel_mul, inv_mul_cancel, particleRelabel_one, inv_mul_cancel]
    rw [hinv]
    change x ((particleRelabel q)⁻¹ ((particleRelabel p)⁻¹ i), 0) =
      x ((particleRelabel p)⁻¹ ((particleRelabel p * particleRelabel q *
        (particleRelabel p)⁻¹)⁻¹ i), 0)
    rw [mul_inv_rev, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · simp

theorem oscillatorWeight_relabelLongitudinal (ωx ωy : ℝ) (p : SpeciesPermutations N M)
    (x : X) : oscillatorWeight ωx ωy (relabelLongitudinal p x) = oscillatorWeight ωx ωy x := by
  rw [oscillatorWeight_axis_sum, oscillatorWeight_axis_sum]
  have hs : physicalAxisOscillatorWeight (N := N) (M := M) 0 ωx (relabelLongitudinal p x) =
      physicalAxisOscillatorWeight 0 ωx x := by
    unfold physicalAxisOscillatorWeight trapAxis
    exact Fintype.sum_equiv (particleRelabel p).symm _ _ fun i ↦ by simp
  rw [hs]
  simp [physicalAxisOscillatorWeight, trapAxis]

private theorem sum_pairs_eq_offDiag {n : ℕ} (K : Fin n × Fin n → ℝ)
    (hsymm : ∀ q, K q.swap = K q) :
    (∑ q ∈ labeledPairs n, K q) = (∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag, K q) / 2 := by
  let off := (Finset.univ : Finset (Fin n)).offDiag
  have hlt : off.filter (fun q ↦ q.1 < q.2) = labeledPairs n := by
    ext q
    simpa [off, labeledPairs, Finset.mem_offDiag] using (ne_of_lt : q.1 < q.2 → q.1 ≠ q.2)
  have hs : (∑ q ∈ labeledPairs n, K q) = ∑ q ∈ off.filter (fun q ↦ ¬ q.1 < q.2), K q := by
    apply Finset.sum_equiv (Equiv.prodComm (Fin n) (Fin n))
    · intro q
      simp only [off, labeledPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag, Equiv.prodComm_apply]
      exact ⟨fun h ↦ ⟨h.ne.symm, not_lt.mpr h.le⟩, fun h ↦ lt_of_le_of_ne (not_lt.mp h.2) h.1.symm⟩
    · intro q _
      exact (hsymm q).symm
  have hsum := Finset.sum_filter_add_sum_filter_not off (fun q ↦ q.1 < q.2) K
  rw [hlt, ← hs] at hsum
  linarith

theorem additivePairWeight_relabelLongitudinal {F H : ℝ → ℝ} (hF : ∀ z, F (-z) = F z)
    (p : SpeciesPermutations N M) (x : X) :
    configurationPairWeight (fun z : KatoPlane ↦ F z.1 + H z.2) (relabelLongitudinal p x) =
      configurationPairWeight (fun z : KatoPlane ↦ F z.1 + H z.2) x := by
  let e := (particleRelabel p).symm
  let f (i : Fin L) := x (i, 0)
  have hs (a : Fin L → ℝ) (q : Fin L × Fin L) : F (a q.2 - a q.1) = F (a q.1 - a q.2) := by
    rw [← neg_sub, hF]
  have hsum : (∑ q ∈ labeledPairs L, F ((f ∘ e) q.1 - (f ∘ e) q.2)) =
      ∑ q ∈ labeledPairs L, F (f q.1 - f q.2) := by
    rw [sum_pairs_eq_offDiag _ (hs (f ∘ e)), sum_pairs_eq_offDiag _ (hs f)]
    congr 1
    apply Finset.sum_equiv (e.prodCongr e)
    · intro q
      simp only [Equiv.prodCongr_apply, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Prod.map_fst, Prod.map_snd]
      exact e.injective.ne_iff.symm
    · intro q _
      rfl
  unfold configurationPairWeight pairPotential labeledPositions
  simp only [Prod.fst_sub, Prod.snd_sub, relabelLongitudinal_zero, relabelLongitudinal_one,
    Finset.sum_add_distrib]
  exact congrArg (· + ∑ q ∈ labeledPairs L, H (x (q.1, 1) - x (q.2, 1))) hsum

end
end C187.PassB
