/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Kernel
public import LeanPool.EffectiveBGT.Sylvester
public import LeanPool.EffectiveBGT.Commutator

/-! # Cutoff in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
open Spectral Matrix
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

open Classical in
/-- The uniform spectral budget used in converting approximate-group covering estimates into
operator bounds. -/
def H (K : Budget) : ℕ := param K ^ 5 * branch K ^ 18
open Classical in
theorem H_pos (K : Budget) : 0 < H K := Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos
    K) _)

open Classical in
/-- The cost parameter used in the eigenvalue cutoff and path normalization. -/
def unitCost (K : Budget) := param K ^ 4 * branch K
open Classical in
/-- The uniform spread parameter for the estimates on repeated shifts. -/
def spread (K : Budget) := param K ^ 3 * branch K ^ 9
open Classical in
/-- The denominator of the lower bound on retained eigenvalues. -/
def cutoffD (K : Budget) := 2048 * unitCost K
open Classical in
/-- The extension factor for a monitored run of shifts. -/
def extra (K : Budget) := 8 * cutoffD K * spread K

open Classical in
theorem unit_pos (K : Budget) : 0 < unitCost K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (branch_pos K)
open Classical in
theorem spread_pos (K : Budget) : 0 < spread K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)
open Classical in
theorem cutoffD_pos (K : Budget) : 0 < cutoffD K := Nat.mul_pos (by decide) (unit_pos K)
open Classical in
theorem extra_pos (K : Budget) : 0 < extra K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (cutoffD_pos K)) (spread_pos K)

open Finset

open Classical in
/-- The points of the ambient window that lie in the `(i + 1)`st local power. -/
def patch (L : Local G) (A : Finset G) [Fintype (Window L A)] (i : ℕ) :=
  univ.filter fun x : Window L A => x.val ∈ L.power A (i + 1)

open Classical in
theorem patch_size [Fintype (Window L A)] (h : L.Covered K A) (_hK : 1 ≤ K.base)
    {i : ℕ} (hi : i + 3 ≤ 200) :
    ((patch L A i).card : ℝ) ≤ (multiplier (param K) (branch K) i : ℝ) * A.card := by
  obtain ⟨B, hB, b⟩ := growth h i hi
  have sub : (patch L A i).image Subtype.val ⊆ B :=
    fun _ hx => by
      obtain ⟨x, hm, rfl⟩ := mem_image.mp hx
      exact hB (mem_filter.mp hm).2
  have le := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at le
  exact (Nat.cast_le.mpr le).trans b

open Classical in
theorem patch_energy [Fintype (Window L A)] (h : L.Covered K A) (hK : 1 ≤ K.base)
    {i : ℕ} (hi : i + 3 ≤ 200) (u : Window L A → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A (i + 1)) :
    mass (weighted u) ≤ (multiplier (param K) (branch K) i : ℝ) := by
  have pos := card_pos h
  unfold mass
  rw [← sum_subset (subset_univ (patch L A i)) (by
    intro x _ hx
    have z : u x = 0 := Classical.byContradiction fun e => hx (mem_filter.mpr ⟨mem_univ _, supp x
        e⟩)
    simp [weighted, z])]
  apply (sum_le_sum (s := patch L A i) (fun x _ => row_energy h u hu x)).trans
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (patch_size h hK hi)
    (by positivity : 0 ≤ (A.card : ℝ)⁻¹)).trans_eq (by field_simp)

open Classical in
/-- From the original local hypothesis, for each diagonal weight and
each reciprocal cutoff, construct the actual spectral projection.
The final inequality is the squared Frobenius form, before the
commutator is estimated by the translation of the weight. -/
theorem cutoff (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have T := weighted u
    have v := (hermitian h u).eigenvalues
    have d := (2 * (H K : ℝ) * (D : ℝ) ^ 3)⁻¹
    ∃ t : ℝ, (D : ℝ)⁻¹ ≤ t ∧ t + d ≤ 2 * (D : ℝ)⁻¹ ∧
      (∀ i, |v i| ≤ t ∨ t + d ≤ |v i|) ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ U : Matrix (Window L A) (Window L A) ℝ,
        d ^ 2 * mass ((1 - P) * U * P) ≤ mass (U * T - T * U) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have ht := hermitian h u
  have bound : ∑ i, ht.eigenvalues i ^ 2 ≤ (H K : ℝ) := (spectral_mass ht).le.trans ((patch_energy
      h hK (i := 23) (by decide) u hu supp).trans_eq rfl)
  obtain ⟨t, lo, hi, sep⟩ := gap ht.eigenvalues (H K) D (H_pos K) hD bound
  have hp := projection_laws ht t
  exact ⟨t, lo, hi, sep, hp.1, hp.2, fun U => sylvester ht t _ (by positivity) sep U⟩

end BGT.Local

namespace BGT.Local
open Spectral Matrix
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

open Classical in
/-- Every allowed local shift has a permutation extension. For any one
of them the squared commutator bound uses only the weight displacement. -/
theorem comm_bound [Fintype (Window L A)] (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    {g : G} (hg : g ∈ L.power A 12) {σ : Equiv.Perm (Window L A)}
    (ext : Extends g σ) :
    mass (shift σ * weighted u - weighted u * shift σ) ≤
      4 * ((∑ i, (u i - u (σ i)) ^ 2) * (A.card : ℝ)⁻¹) := by
  apply Spectral.commutator (L.kernel A) σ u hu
  · intro i j
    have e : L.Edge A i j ↔ L.Edge A j i :=
      ⟨fun p => reverse_edge h (x := i) (y := j) p, fun p => reverse_edge h (x := j) (y := i) p⟩
    simp only [kernel, of_apply, e]
  · intro i j a b
    simp only [kernel, of_apply, edge_shift h hg ext i j (pad h (supp _ a) (by decide) (by decide))
      (pad h (supp _ b) (by decide) (by decide))]
  · intro i
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i

open Classical in
/-- The same projection works for all g in A¹². No abstract spectral,
commutator, gap or local extension assumptions. -/
theorem leakage (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    ∃ t : ℝ, (D : ℝ)⁻¹ ≤ t ∧ t ≤ 2 * (D : ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        mass ((1 - P) * shift σ * P) ≤ (4 * (H K : ℝ) * (D : ℝ) ^ 3) ^ 2 *
          ((∑ i, (u i - u (σ i)) ^ 2) * (A.card : ℝ)⁻¹) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨t, lo, hi, _, p, s, b⟩ := cutoff hK h u hu supp D hD
  have hp : 0 < (H K : ℝ) := Nat.cast_pos.mpr (H_pos K)
  refine ⟨t, lo, (le_add_of_nonneg_right (by positivity)).trans hi, p, s,?_⟩
  intro g hg
  obtain ⟨σ, ex⟩ := extend_shift h hg
  refine ⟨σ, ex,?_⟩
  have r := (b (shift σ)).trans (comm_bound h u hu supp hg ex)
  apply le_of_mul_le_mul_left _ (show 0 < ((2 * (H K : ℝ) * (D : ℝ) ^ 3)⁻¹) ^ 2 by positivity)
  apply r.trans_eq
  field_simp
  ring
end BGT.Local
