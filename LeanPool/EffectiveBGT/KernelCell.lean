/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Stages

/-! # Kernel cell in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

open Classical in
theorem triangle {x y z : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (x - y) ≤ a ^ 2 * c) (q : normSq (y - z) ≤ b ^ 2 * c) :
    normSq (x - z) ≤ (a + b) ^ 2 * c := by
  simpa only [sub_add_sub_cancel] using normSq_add ha hb hc p q

open Classical in
theorem normSq_comm (x y : ι → ℝ) : normSq (x - y) = normSq (y - x) := by
  unfold normSq
  exact sum_congr rfl fun i _ => sub_sq_comm _ _

variable [DecidableEq ι]

open Classical in
theorem shift_norm (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (shift σ *ᵥ x) = normSq x := by
  simp only [normSq, shift_apply]
  exact Equiv.sum_comp σ.symm (fun i => x i ^ 2)

open Classical in
theorem shift_mass (σ : Equiv.Perm ι) (J : Matrix ι ι ℝ) :
    mass (shift σ * J) = mass J := by
  have e (i j : ι) : (shift σ * J) i j = J (σ.symm i) j :=
    shift_apply σ (fun k => J k j) i
  simp only [mass, e]
  exact Equiv.sum_comp σ.symm (fun i => ∑ j, J i j ^ 2)

open Classical in
/-- Use the column and row spaces of the same low-rank approximation.
Only the left-hand residual requires commutation on the input. -/
theorem truncate_shift {J N : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (res : OpSq (J - N) (t ^ 2)) (σ : Equiv.Perm ι) (x : ι → ℝ)
    (comm : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x) :
    let P := projection (isHermitian_mul_conjTranspose_self N) 0
    let Q := projection (isHermitian_conjTranspose_mul_self N) 0
    let M := shift σ * J
    normSq (M *ᵥ x - (P * M * Q) *ᵥ x) ≤ (t + t) ^ 2 * normSq x := by
  have h := isHermitian_mul_conjTranspose_self N
  have g := isHermitian_conjTranspose_mul_self N
  let P := projection h 0
  let Q := projection g 0
  let M := shift σ * J
  apply triangle (y := P *ᵥ M *ᵥ x) ht ht (normSq_nonneg x)
  · have e := ((complement_contract h 0).mul res (sq_nonneg _)) (shift σ *ᵥ x)
    rw [shift_norm, Matrix.mul_sub, gram_left, sub_zero, ← mulVec_mulVec, ← comm,
      sub_mulVec, one_mulVec, mulVec_mulVec x, one_pow, one_mul] at e
    exact e
  · have e := res.mul (complement_contract g 0) (sq_nonneg _)
    rw [sub_mul, gram_right N g rfl, sub_zero, one_pow, mul_one] at e
    have eq : P *ᵥ M *ᵥ x - (P * M * Q) *ᵥ x =
        P *ᵥ shift σ *ᵥ (J * (1 - Q)) *ᵥ x := by
      simp only [M, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]
    rw [eq]
    have b := projection_contract h 0 (shift σ *ᵥ (J * (1 - Q)) *ᵥ x)
    rw [one_pow, one_mul, shift_norm] at b
    exact b.trans (e x)

open Classical in
theorem close_shifts {J N : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (res : OpSq (J - N) (t ^ 2)) (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (cs : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x)
    (ct : shift τ *ᵥ J *ᵥ x = J *ᵥ shift τ *ᵥ x)
    (bd : let P := projection (isHermitian_mul_conjTranspose_self N) 0
          let Q := projection (isHermitian_conjTranspose_mul_self N) 0
          OpSq (P * (shift σ * J) * Q - P * (shift τ * J) * Q) (t ^ 2)) :
    normSq (shift σ *ᵥ J *ᵥ x - shift τ *ᵥ J *ᵥ x) ≤ (5 * t) ^ 2 * normSq x := by
  have a := truncate_shift ht res σ x cs
  have b := truncate_shift ht res τ x ct
  have m := bd x
  rw [sub_mulVec] at m
  have p := triangle (by positivity) ht (normSq_nonneg x) a m
  dsimp only at b
  rw [normSq_comm] at b
  rw [mulVec_mulVec, mulVec_mulVec, show 5 * t = t + t + t + (t + t) by ring]
  exact triangle (by positivity) (by positivity) (normSq_nonneg x) p b

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

open Classical in
theorem stages_commute {s : G} (hs : s ∈ A) (ext : Extends s σ)
    (x : Window L A → ℝ) (sx : Supported 25 x) :
    shift σ *ᵥ stages L A 16 *ᵥ x =
      stages L A 16 *ᵥ shift σ *ᵥ x := by
  have sy : Supported 26 (shift σ *ᵥ x) := by
    intro i nz
    rw [shift_apply] at nz
    have q := sx _ nz
    have a := ext _ (pad h q (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at a
    exact joined h (letter hs h) q (by decide) a
  have q : Supported 26 x := fun i nz => pad h (sx i nz) (by decide) (by decide)
  rw [stages_exact h (by decide) q, stages_exact h (by decide) sy]
  exact power_commute h ext (by decide) sx

open Classical in
theorem translated_cell {s t : G} {τ π : Equiv.Perm (Window L A)}
    (et : Extends t τ) (es : Extends s σ) (ht : t ∈ A)
    (m : L.mul s (L.inv t) g) (eg : Extends g π)
    {c : ℝ} (close : ∀ y, Supported 25 y →
      normSq (shift σ *ᵥ L.kernel A ^ 32 *ᵥ y - shift τ *ᵥ L.kernel A ^ 32 *ᵥ y) ≤ c * normSq y)
    (x : Window L A → ℝ) (sx : Supported 24 x) :
    normSq (delta π (L.kernel A ^ 32 *ᵥ x)) ≤ c * normSq x := by
  let y := shift τ.symm *ᵥ x
  have ty : shift τ *ᵥ y = x := by funext i; simp [y, shift_apply]
  have sy : Supported 25 y := by
    intro i nz
    have b := sx (τ i) (by simpa [y, shift_apply] using nz)
    have t12 := pad h (letter ht h) (n := 12) (by decide) (by decide)
    have q := cancel_shift h t12 (τ i).property (et i (back_active h t12 et (pad h b (by decide)
        (by decide))))
    exact pad h (joined h (letter (h.1.2 t ht) h) b (by decide) q) (by decide) (by decide)
  have kt : shift τ *ᵥ L.kernel A ^ 32 *ᵥ y = L.kernel A ^ 32 *ᵥ x := by
    rw [power_commute h et (by decide) sy, ty]
  have ks : shift σ *ᵥ L.kernel A ^ 32 *ᵥ y = shift π *ᵥ L.kernel A ^ 32 *ᵥ x := by
    have e : delta σ (L.kernel A ^ 32 *ᵥ y) = delta (π * τ) (L.kernel A ^ 32 *ᵥ y) := by
      apply delta_congr
      intro i nz
      have hi := power_supported h (m := 32) (by decide) sy i nz
      have t1 := letter ht h
      have ti := et i (pad h hi (by decide) (by decide))
      have pti := joined h t1 hi (by decide) ti
      have sgi := es i (pad h hi (by decide) (by decide))
      have undo := cancel_shift h (pad h t1 (by decide) (by decide)) (τ i).property ti
      exact Subtype.ext (L.assoc m undo (eg (τ i) (pad h pti (by decide) (by decide))) sgi).symm
    rw [← delta_apply, ← delta_apply, sub_mulVec, sub_mulVec] at e
    rw [sub_right_inj.mp e, ← kt]
    funext i
    simp only [shift_apply]
    rfl
  have b := close y sy
  rw [ks, kt, normSq_comm] at b
  rw [← delta_apply, sub_mulVec, one_mulVec]
  simpa only [y, shift_norm] using b

open Classical in
/-- All the ratios in a single large cell have small displacement on
J³² applied to inputs supported on A²⁴, including both cutoff weights. -/
theorem kernel_cell (hK : 1 ≤ K.base) {D : ℕ} (hd : 0 < D) :
    ∃ F ⊆ A, A.card ≤ cellCount (stageMass K) (branch K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        ∀ π : Equiv.Perm (Window L A), Extends g π →
        ∀ x, Supported 24 x →
          normSq (delta π (L.kernel A ^ 32 *ᵥ x)) ≤ (5 * (precision (branch K) D : ℝ)⁻¹) ^ 2 *
              normSq x := by
  have ex (s : G) (hs : s ∈ A) := extend_shift h
    (pad h (letter hs h) (n := 12) (by decide) (by decide))
  choose! σ ext using ex
  let J := stages L A 16
  obtain ⟨N, r, a⟩ := stages_rank h hK hd (le_refl 16)
  obtain ⟨F, sub, size, close⟩ := spectral_cell (stageMass_pos K) (branch_pos K) hd N r A ⟨_, h.1.1⟩
    (fun s => shift (σ s) * J) (fun s => (shift_mass _ _).le.trans (stages_mass h hK 15))
  refine ⟨F, sub, size,?_⟩
  intro s hs t ht v m π ep
  apply translated_cell h (ext t (sub ht)) (ext s (sub hs)) (sub ht) m ep
  intro y sy
  have q : Supported 26 y := fun i nz => pad h (sy i nz) (by decide) (by decide)
  rw [show 32 = 2 * 16 from rfl, ← stages_exact h (le_refl 16) q]
  exact close_shifts (by positivity) a _ _ y (stages_commute h (sub hs) (ext s (sub hs)) y sy)
    (stages_commute h (sub ht) (ext t (sub ht)) y sy) (close s hs t ht)

end BGT.Local.Paths
