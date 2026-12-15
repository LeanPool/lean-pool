/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113FactorialLocality
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Actual thermal restriction transfer for DRE11 §§4–5. The primitive transfer
is explicitly an integral inequality for the already accepted spectral
completion. The chain theorems below invoke the proved factorial locality
estimate for actual exponential trajectories.
-/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator Topology
namespace C113.ThermalRestriction
noncomputable section
open C113.ThermalSpectral C113.FactorialLocality C113.SpatialDuhamel
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma completion_add {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) (A B : Matrix n n ℂ) :
    completion hH β (A + B) = completion hH β A + completion hH β B := by
  simp only [completion, conjugate_add, C113.thermalCompletion_add]

lemma completion_smul {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) (z : ℂ) (A : Matrix n n ℂ) :
    completion hH β (z • A) = z • completion hH β A := by
  simp only [completion, conjugate_smul, C113.thermalCompletion_smul]

lemma completion_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    completion hH β (0 : Matrix n n ℂ) = 0 := by
  simp [completion, conjugate]

lemma completion_sum {ι : Type*} {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) (s : Finset ι) (Q : ι → Matrix n n ℂ) :
    completion hH β (∑ i ∈ s, Q i) = ∑ i ∈ s, completion hH β (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [completion_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, completion_add, ih, Finset.sum_insert hi]

/-- The subtraction is taken inside a genuine Bochner integral. In particular,
neither of the singular individual positive-time orbit integrals is used. -/
lemma completion_sub_eq_integral {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (Q : Matrix n n ℂ) :
    completion hH β Q - completion hK β Q =
      (1 / β : ℝ) • ∫ t : ℝ in Ioi 0,
        (integrand β H Q t - integrand β K Q t) := by
  rw [completion_eq_actual_integral hH hβ, completion_eq_actual_integral hK hβ,
    integral_sub (integrableOn_integrand hH hβ Q) (integrableOn_integrand hK hβ Q),
    smul_sub]

/-- Transparent primitive transfer: the factor two is exactly the sum of the
positive-time and negative-time restriction differences in the odd kernel. -/
theorem completion_difference_integral_bound {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (Q : Matrix n n ℂ) (e : ℝ → ℝ)
    (he : IntegrableOn (fun t ↦ e t / Real.sinh (2 * Real.pi * t / β)) (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), ‖tau H t Q - tau K t Q‖ ≤ ‖Q‖ * e t)
    (hneg : ∀ t ∈ Ioi (0 : ℝ), ‖tau H (-t) Q - tau K (-t) Q‖ ≤ ‖Q‖ * e t) :
    ‖completion hH β Q - completion hK β Q‖ ≤
      ‖Q‖ * ((2 / β) * ∫ t : ℝ in Ioi 0,
        e t / Real.sinh (2 * Real.pi * t / β)) := by
  have hi := (integrableOn_integrand hH hβ Q).sub (integrableOn_integrand hK hβ Q)
  have hmaj : IntegrableOn (fun t : ℝ ↦
      (2 * ‖Q‖) * (e t / Real.sinh (2 * Real.pi * t / β))) (Ioi 0) :=
    he.const_mul _
  have hp : ∀ t ∈ Ioi (0 : ℝ), ‖integrand β H Q t - integrand β K Q t‖ ≤
      (2 * ‖Q‖) * (e t / Real.sinh (2 * Real.pi * t / β)) := by
    intro t ht
    have htpos : 0 < t := ht
    have hs : 0 < Real.sinh (2 * Real.pi * t / β) := by
      apply Real.sinh_pos_iff.mpr
      positivity
    have hid : integrand β H Q t - integrand β K Q t =
        (Real.sinh (2 * Real.pi * t / β))⁻¹ •
          ((tau H t Q - tau K t Q) - (tau H (-t) Q - tau K (-t) Q)) := by
      unfold integrand
      rw [← smul_sub]
      congr 1
      abel
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    calc
      _ ≤ (Real.sinh (2 * Real.pi * t / β))⁻¹ *
          (‖tau H t Q - tau K t Q‖ + ‖tau H (-t) Q - tau K (-t) Q‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hs.le)
      _ ≤ (Real.sinh (2 * Real.pi * t / β))⁻¹ * (‖Q‖ * e t + ‖Q‖ * e t) :=
        mul_le_mul_of_nonneg_left (add_le_add (hpos t ht) (hneg t ht))
          (inv_nonneg.mpr hs.le)
      _ = _ := by ring
  have hint : (∫ t : ℝ in Ioi 0, ‖integrand β H Q t - integrand β K Q t‖) ≤
      ∫ t : ℝ in Ioi 0,
        (2 * ‖Q‖) * (e t / Real.sinh (2 * Real.pi * t / β)) :=
    integral_mono_ae hi.norm hmaj (ae_restrict_of_forall_mem measurableSet_Ioi hp)
  rw [completion_sub_eq_integral hH hK hβ, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / β)]
  calc
    _ ≤ (1 / β) * ∫ t : ℝ in Ioi 0, ‖integrand β H Q t - integrand β K Q t‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / β) * ∫ t : ℝ in Ioi 0,
        (2 * ‖Q‖) * (e t / Real.sinh (2 * Real.pi * t / β)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by rw [integral_const_mul]; ring

section Naturality
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Actual exponential evolution commutes with any finite-matrix algebra
embedding, including tensoring with an identity and basis reindexing. -/
lemma tau_naturality (φ : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ)
    (H Q : Matrix n n ℂ) (t : ℝ) : φ (tau H t Q) = tau (φ H) t (φ Q) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hc : Continuous φ := φ.toLinearMap.toContinuousLinearMap.continuous
  have ht (s : ℝ) : φ (timeExp H s) = timeExp (φ H) s := by
    rw [timeExp, NormedSpace.map_exp φ hc, map_smul]
    rfl
  simp only [tau, map_mul, ht]

/-- Source completion is natural under actual matrix algebra embeddings. This
derives support from tensor identity extension without choosing eigenvectors
compatibly between the two dimensions. -/
theorem completion_naturality (φ : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (hφH : (φ H).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (Q : Matrix n n ℂ) :
    φ (completion hH β Q) = completion hφH β (φ Q) := by
  let L : Matrix n n ℂ →L[ℝ] Matrix m m ℂ :=
    φ.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  have hL (A : Matrix n n ℂ) : L A = φ A := rfl
  have ht (t : ℝ) : L (integrand β H Q t) = integrand β (φ H) (φ Q) t := by
    change L ((Real.sinh (2 * Real.pi * t / β))⁻¹ •
      (tau H t Q - tau H (-t) Q)) = _
    rw [map_smul, map_sub]
    simp only [hL, tau_naturality, integrand]
  rw [completion_eq_actual_integral hH hβ,
    completion_eq_actual_integral hφH hβ]
  change L ((1 / β : ℝ) • ∫ t : ℝ in Ioi 0, integrand β H Q t) = _
  rw [map_smul, ← L.integral_comp_comm (integrableOn_integrand hH hβ Q)]
  simp_rw [ht]

/-- A Hermitian matrix in the range of a star-preserving algebra embedding has
a Hermitian representative, even without an injectivity/nonempty hypothesis. -/
lemma hermitian_range_representative
    (φ : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ)
    (hstar : ∀ A, φ (star A) = star (φ A))
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (hrange : H ∈ Set.range φ) :
    ∃ A : Matrix n n ℂ, A.IsHermitian ∧ φ A = H := by
  obtain ⟨A, rfl⟩ := hrange
  let A' : Matrix n n ℂ := (1 / 2 : ℂ) • (A + star A)
  have ha : A'.IsHermitian := by
    exact (Matrix.isHermitian_add_transpose_self A).smul
      (by simp [IsSelfAdjoint])
  refine ⟨A', ha, ?_⟩
  have hs : star (φ A) = φ A := by
    simpa only [Matrix.star_eq_conjTranspose] using hH.eq
  dsimp only [A']
  rw [map_smul, map_add, hstar, hs]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Completion preserves an actual tensor/reindex algebra range. This is the
support bridge for a restricted Hamiltonian and a local input. -/
theorem completion_mem_range
    (φ : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ)
    (hstar : ∀ A, φ (star A) = star (φ A))
    {H Q : Matrix m m ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hHrange : H ∈ Set.range φ) (hQrange : Q ∈ Set.range φ) :
    completion hH β Q ∈ Set.range φ := by
  obtain ⟨A, ha, hmap⟩ := hermitian_range_representative φ hstar hH hHrange
  obtain ⟨B, rfl⟩ := hQrange
  have hm : (φ A).IsHermitian := hmap.symm ▸ hH
  refine ⟨completion ha β B, ?_⟩
  rw [completion_naturality φ ha hm hβ B]
  subst H
  rfl

end Naturality

/-- An actual growth sequence with exactly the static hypotheses discharged by
the accepted factorial-locality theorem. Onsite terms have no norm bound. -/
structure Chain (Q : Matrix n n ℂ) (J : ℝ) where
  /-- The initial Hamiltonian in the restriction sequence. -/
  initial : Matrix n n ℂ
  /-- The onsite contribution at each step of the restriction sequence. -/
  onsite : ℕ → Matrix n n ℂ
  /-- The bond contribution at each step of the restriction sequence. -/
  bond : ℕ → Matrix n n ℂ
  initial_hermitian : initial.IsHermitian
  onsite_hermitian : ∀ r, (onsite r).IsHermitian
  bond_hermitian : ∀ r, (bond r).IsHermitian
  bond_bound : ∀ r, ‖bond r‖ ≤ J
  onsite_commute_previous : ∀ r, Commute (onsite r) (hamiltonian initial onsite bond r)
  onsite_commute_input : ∀ r, Commute (onsite r) Q
  bond_commute_previous : ∀ r, Commute (bond (r + 1)) (hamiltonian initial onsite bond r)
  bond_commute_input : ∀ r, Commute (bond (r + 1)) Q

namespace Chain
variable {Q : Matrix n n ℂ} {J : ℝ}

/-- The Hamiltonian at the given step of the restriction sequence. -/
def H (c : Chain Q J) (r : ℕ) : Matrix n n ℂ :=
  hamiltonian c.initial c.onsite c.bond r

lemma hermitian (c : Chain Q J) (r : ℕ) : (c.H r).IsHermitian :=
  hamiltonian_hermitian c.initial_hermitian c.onsite_hermitian c.bond_hermitian r

/-- This calls the actual proved factorial theorem, rather than adding the
desired real-time restriction bound as a hypothesis. -/
theorem real_time_tail (c : Chain Q J) (hJ : 0 ≤ J)
    {R M : ℕ} (hR : 1 ≤ R) (hRM : R - 1 ≤ M) (t : ℝ) :
    ‖tau (c.H M) t Q - tau (c.H (R - 1)) t Q‖ ≤
      ‖Q‖ * min 2 (∑ m ∈ Ico R (M + 1), (2 * J * |t|) ^ m / (m.factorial : ℝ)) :=
  finite_chain_tail hJ c.initial_hermitian c.onsite_hermitian c.bond_hermitian
    c.bond_bound c.onsite_commute_previous c.onsite_commute_input
    c.bond_commute_previous c.bond_commute_input hR hRM t

end Chain

/-- J=0 is an exact equality; it does not evaluate the singular f_R formula. -/
theorem chain_tau_restriction_eq_of_zero {Q : Matrix n n ℂ}
    (c : Chain Q 0) {R M : ℕ} (hR : 1 ≤ R) (hRM : R - 1 ≤ M) (t : ℝ) :
    tau (c.H M) t Q = tau (c.H (R - 1)) t Q := by
  have hs : (∑ m ∈ Ico R (M + 1), (2 * (0 : ℝ) * |t|) ^ m / (m.factorial : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Ico.mp hm).1
      omega
    simp [hm0]
  have hb := c.real_time_tail (by norm_num) hR hRM t
  rw [hs] at hb
  simpa only [min_eq_right (by norm_num : (0 : ℝ) ≤ 2), mul_zero,
    norm_le_zero_iff, sub_eq_zero] using hb

theorem chain_completion_restriction_eq_of_zero {Q : Matrix n n ℂ} {β : ℝ}
    (hβ : 0 < β) (c : Chain Q 0) {R M : ℕ} (hR : 1 ≤ R) (hRM : R - 1 ≤ M) :
    completion (c.hermitian M) β Q = completion (c.hermitian (R - 1)) β Q := by
  rw [completion_eq_actual_integral (c.hermitian M) hβ,
    completion_eq_actual_integral (c.hermitian (R - 1)) hβ]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [integrand, chain_tau_restriction_eq_of_zero c hR hRM]

/-- The exact finite one-cut thermal integral bound, already for two actual
Hermitian restrictions of one chain and with no real-time estimate supplied. -/
theorem chain_restriction_integral_bound {Q : Matrix n n ℂ} {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 ≤ J) (c : Chain Q J) {R M : ℕ}
    (hR : 1 ≤ R) (hRM : R - 1 ≤ M)
    (he : IntegrableOn (fun t : ℝ ↦
      min 2 (∑ m ∈ Ico R (M + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) /
        Real.sinh (2 * Real.pi * t / β)) (Ioi 0)) :
    ‖completion (c.hermitian M) β Q - completion (c.hermitian (R - 1)) β Q‖ ≤
      ‖Q‖ * ((2 / β) * ∫ t : ℝ in Ioi 0,
        min 2 (∑ m ∈ Ico R (M + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) /
          Real.sinh (2 * Real.pi * t / β)) := by
  apply completion_difference_integral_bound (c.hermitian M) (c.hermitian (R - 1))
    hβ Q _ he
  · intro t ht
    simpa only [abs_of_pos (show 0 < t from ht)] using c.real_time_tail hJ hR hRM t
  · intro t ht
    simpa only [abs_neg, abs_of_pos (show 0 < t from ht)] using
      c.real_time_tail hJ hR hRM (-t)

/-- Joining the right and left restriction telescopes. The join is an equality
of their actual intermediate Hamiltonians; both factorial tails are proved.
The `min 2` is reapplied globally, so two cuts do not double the large-time cap. -/
theorem paired_chains_real_time_tail {Q : Matrix n n ℂ} {J : ℝ}
    (hJ : 0 ≤ J) (right left : Chain Q J) {R M₁ M₂ : ℕ}
    (hR : 1 ≤ R) (hRM₁ : R - 1 ≤ M₁) (hRM₂ : R - 1 ≤ M₂)
    (hjoin : right.H (R - 1) = left.H M₂) (t : ℝ) :
    ‖tau (right.H M₁) t Q - tau (left.H (R - 1)) t Q‖ ≤
      ‖Q‖ * min 2 (2 * ∑ m ∈ Ico R (max M₁ M₂ + 1),
        (2 * J * |t|) ^ m / (m.factorial : ℝ)) := by
  let S : ℝ := ∑ m ∈ Ico R (max M₁ M₂ + 1),
    (2 * J * |t|) ^ m / (m.factorial : ℝ)
  have hsum (M : ℕ) (hM : M ≤ max M₁ M₂) :
      (∑ m ∈ Ico R (M + 1), (2 * J * |t|) ^ m / (m.factorial : ℝ)) ≤ S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (Nat.succ_le_succ hM))
    intro i _ _
    positivity
  have hr : ‖tau (right.H M₁) t Q - tau (right.H (R - 1)) t Q‖ ≤ ‖Q‖ * S := by
    exact (right.real_time_tail hJ hR hRM₁ t).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hsum M₁ (le_max_left _ _)))
        (norm_nonneg Q))
  have hl : ‖tau (left.H M₂) t Q - tau (left.H (R - 1)) t Q‖ ≤ ‖Q‖ * S := by
    exact (left.real_time_tail hJ hR hRM₂ t).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hsum M₂ (le_max_right _ _)))
        (norm_nonneg Q))
  have hsmall : ‖tau (right.H M₁) t Q - tau (left.H (R - 1)) t Q‖ ≤ ‖Q‖ * (2 * S) := by
    calc
      _ = ‖(tau (right.H M₁) t Q - tau (right.H (R - 1)) t Q) +
          (tau (left.H M₂) t Q - tau (left.H (R - 1)) t Q)‖ := by rw [hjoin]; congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖Q‖ * S + ‖Q‖ * S := add_le_add hr hl
      _ = _ := by ring
  have hlarge : ‖tau (right.H M₁) t Q - tau (left.H (R - 1)) t Q‖ ≤ ‖Q‖ * 2 := by
    calc
      _ ≤ ‖tau (right.H M₁) t Q‖ + ‖tau (left.H (R - 1)) t Q‖ := norm_sub_le _ _
      _ = _ := by rw [norm_tau (right.hermitian M₁), norm_tau (left.hermitian (R - 1))]; ring
  rw [mul_min_of_nonneg _ _ (norm_nonneg Q)]
  exact le_min hlarge hsmall

/-- The exact two-cut finite thermal integral bound for joined actual chains. -/
theorem paired_chains_restriction_integral_bound {Q : Matrix n n ℂ} {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 ≤ J) (right left : Chain Q J) {R M₁ M₂ : ℕ}
    (hR : 1 ≤ R) (hRM₁ : R - 1 ≤ M₁) (hRM₂ : R - 1 ≤ M₂)
    (hjoin : right.H (R - 1) = left.H M₂)
    (he : IntegrableOn (fun t : ℝ ↦
      min 2 (2 * ∑ m ∈ Ico R (max M₁ M₂ + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) /
        Real.sinh (2 * Real.pi * t / β)) (Ioi 0)) :
    ‖completion (right.hermitian M₁) β Q - completion (left.hermitian (R - 1)) β Q‖ ≤
      ‖Q‖ * ((2 / β) * ∫ t : ℝ in Ioi 0,
        min 2 (2 * ∑ m ∈ Ico R (max M₁ M₂ + 1), (2 * J * t) ^ m / (m.factorial : ℝ)) /
          Real.sinh (2 * Real.pi * t / β)) := by
  apply completion_difference_integral_bound (right.hermitian M₁) (left.hermitian (R - 1))
    hβ Q _ he
  · intro t ht
    simpa only [abs_of_pos (show 0 < t from ht)] using
      paired_chains_real_time_tail hJ right left hR hRM₁ hRM₂ hjoin t
  · intro t ht
    simpa only [abs_neg, abs_of_pos (show 0 < t from ht)] using
      paired_chains_real_time_tail hJ right left hR hRM₁ hRM₂ hjoin (-t)

end
end C113.ThermalRestriction
