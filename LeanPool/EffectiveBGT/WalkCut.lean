/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Cells
public import LeanPool.EffectiveBGT.WalkAverage

/-! Spectral cuts with a two-sided commutation estimate. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem cut_comm_scalar {x y t d : ℝ} (hd : 0 ≤ d)
    (hx : |x| ≤ t ∨ t + d ≤ |x|) (hy : |y| ≤ t ∨ t + d ≤ |y|) (u : ℝ) :
    d ^ 2 * (u * (if t < |y| then 1 else 0) - (if t < |x| then 1 else 0) * u) ^ 2 ≤
      (u * y - x * u) ^ 2 := by
  by_cases a : t < |x| <;> by_cases b : t < |y|
  · simp [a, b, sq_nonneg]
  · have z : d ≤ |y - x| := by
      rw [abs_sub_comm]
      linarith only [hx.resolve_left (not_le.mpr a), le_of_not_gt b, abs_sub_abs_le_abs_sub x y]
    simpa only [a, b, ite_true, ite_false, mul_zero, one_mul, zero_sub, neg_sq] using
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd z 2) (sq_nonneg u)).trans_eq (by
        rw [sq_abs]; ring : (|y - x|) ^ 2 * u ^ 2 = (u * y - x * u) ^ 2)
  · have z : d ≤ |y - x| := by
      linarith only [hy.resolve_left (not_le.mpr b), le_of_not_gt a, abs_sub_abs_le_abs_sub y x]
    simpa only [a, b, ite_true, ite_false, mul_one, zero_mul, sub_zero] using
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd z 2) (sq_nonneg u)).trans_eq (by
        rw [sq_abs]; ring : (|y - x|) ^ 2 * u ^ 2 = (u * y - x * u) ^ 2)
  · simp [a, b, sq_nonneg]

open Classical in
theorem cut_comm {M : Matrix ι ι ℝ} (h : M.IsHermitian) {t d : ℝ} (hd : 0 ≤ d)
    (sep : ∀ i, |h.eigenvalues i| ≤ t ∨ t + d ≤ |h.eigenvalues i|) (U : Matrix ι ι ℝ) :
    d ^ 2 * mass (U * projection h t - projection h t * U) ≤ mass (U * M - M * U) := by
  let W := h.eigenvectorUnitary
  rw [← mass_change W (U * projection h t - projection h t * U), ← mass_change W (U * M - M * U)]
  simp only [W, projection, change_sub, change_mul, change_back, diag_change h]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  simp only [cut, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  exact cut_comm_scalar hd (sep i) (sep j) _

open Classical in
theorem cut_rank {M : Matrix ι ι ℝ} (h : M.IsHermitian) {t : ℝ} {D : ℕ}
    (hd : 0 < D) (lo : (D : ℝ)⁻¹ ≤ t) (b : mass M ≤ 1) :
    (projection h t).rank ≤ D ^ 2 := by
  have sm : (retained h D).card ≤ D ^ 2 := by
    simpa only [one_mul] using retained_card h (H := 1) (by simpa using b) hd
  refine le_trans ?_ sm
  apply (rank_mul_le_left _ _).trans
  apply (rank_mul_le_right _ _).trans
  rw [cut, rank_diagonal]
  have sub : (univ.filter fun i => t < |h.eigenvalues i|) ⊆ retained h D := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lo.trans_lt (mem_filter.mp hi).2⟩
  simpa [Fintype.card_subtype] using card_le_card sub

open Classical in
/-- A weighted Young inequality lets the discarded part of the spectrum
be charged to the energy of the original increments. -/
theorem cut_charge {M : Matrix ι ι ℝ} (h : M.IsHermitian) {t a : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hi : t ≤ 2 * a⁻¹) (mass_bd : mass M ≤ 1) (v : ι → ℝ) :
    a * (v ⬝ᵥ M *ᵥ v) ≤ a ^ 2 * len (projection h t *ᵥ v) ^ 2 + 3 * len v ^ 2 := by
  let Q := projection h t
  have b : len (M *ᵥ v) ≤ len v := by
    simpa using op_len (M := M) (by norm_num : (0 : ℝ) ≤ 1)
      (op_of_mass (by simpa using mass_bd)) v
  have tr : Qᵀ = Q := by
    simpa [Matrix.star_eq_conjTranspose] using (projection_laws h t).2
  have c : v ⬝ᵥ Q *ᵥ (M *ᵥ v) ≤ len (Q *ᵥ v) * len v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, tr]
    exact (le_abs_self _).trans ((dot_le _ _).trans (mul_le_mul_of_nonneg_left b (len_nn _)))
  have d : v ⬝ᵥ ((1 - Q) * M) *ᵥ v ≤ len v * (t * len v) :=
    (le_abs_self _).trans ((dot_le _ _).trans (mul_le_mul_of_nonneg_left
      (op_len ht (projection_residual h ht) v) (len_nn _)))
  rw [← mulVec_mulVec, sub_mulVec, one_mulVec, dotProduct_sub] at d
  have e : t * a ≤ 2 := (le_div_iff₀ ha).mp (by rwa [div_eq_mul_inv])
  change _ ≤ a ^ 2 * len (Q *ᵥ v) ^ 2 + _
  linarith only [mul_le_mul_of_nonneg_left c ha.le, mul_le_mul_of_nonneg_left d ha.le,
    mul_le_mul_of_nonneg_right e (sq_nonneg (len v)),
    sq_nonneg (a * len (Q *ᵥ v) - len v), sq_nonneg (a * len (Q *ᵥ v)), sq_nonneg (len v)]

variable {G : Type} [Group G] [DecidableEq G] {P : Law G} {N : ℕ} {A δ : ℝ}
namespace Orbit
variable (O : Orbit P ι N A δ)

open Classical in
/-- The partial multiplication law needed on an input vector. -/
def Valid (v : ι → ℝ) : Prop :=
  O.U 1 *ᵥ v = v ∧ ∀ x ∈ P.dom ^ N, ∀ y ∈ P.dom ^ N,
    O.U (x * y) *ᵥ v = O.U x *ᵥ O.U y *ᵥ v

open Classical in
theorem valid_b {z : G} (hz : z ∈ P.dom ^ (2 * N)) : O.Valid (O.b z) :=
  ⟨O.at_one (O.pad hz (by omega)), fun _ hx _ hy =>
    O.act_act (O.pad hx (by omega)) (O.pad hy (by omega)) hz⟩

open Classical in
theorem valid_edge {i : ℕ} (hi : i ≤ N) {w : ι → ℝ} (hw : w ∈ (O.edge i).dom) :
    O.Valid w := by
  obtain ⟨x, hx, hs⟩ := mem_biUnion.mp hw
  obtain ⟨s, hs, eq⟩ := mem_biUnion.mp hs
  rw [Law.walk_dom] at hx
  change w ∈ ({O.U x *ᵥ O.b s} : Finset (ι → ℝ)) at eq
  rw [mem_singleton] at eq
  rw [eq, ← O.diff (O.pad hx (by omega)) (O.base hs)]
  have pos := O.pos
  have a := O.valid_b (mem_power_le O.unit hx (show s ∈ P.dom ^ 1 by simpa) (n := 2 * N) (by omega))
  have b := O.valid_b (O.pad hx (j := 2 * N) (by omega))
  constructor
  · rw [mulVec_sub, a.1, b.1]
  · intro y hy z hz
    rw [mulVec_sub, mulVec_sub, mulVec_sub, a.2 y hy z hz, b.2 y hy z hz]

open Classical in
theorem valid_sample {l : ℕ} (hl : l ≤ N) {w : ι → ℝ} (hw : w ∈ (O.sample l).dom) :
    O.Valid w := by
  rw [sample] at hw
  split at hw
  · obtain ⟨i, hi, hw⟩ := mem_biUnion.mp hw
    change i ∈ range l at hi
    exact O.valid_edge ((mem_range.mp hi).le.trans hl) hw
  exact O.valid_edge (Nat.zero_le _) hw

open Classical in
theorem valid_M {l : ℕ} (hl : l ≤ N) (v : ι → ℝ) : O.Valid (O.M l *ᵥ v) := by
  rw [M, Law.cov_vec]
  constructor
  · rw [← Law.mean_mulVec]
    funext j
    apply Law.congr
    intro w hw
    simp only [mulVec_smul, (O.valid_sample hl hw).1]
  · intro x hx y hy
    rw [← Law.mean_mulVec, ← Law.mean_mulVec, ← Law.mean_mulVec]
    funext j
    apply Law.congr
    intro w hw
    simp only [mulVec_smul, (O.valid_sample hl hw).2 x hx y hy]

end Orbit
end BGT.Walks
