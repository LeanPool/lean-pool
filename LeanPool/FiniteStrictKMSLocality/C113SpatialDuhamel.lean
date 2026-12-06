/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ThermalSpectral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Actual finite-Hermitian real-time Duhamel comparison, in the Hilbert-space
operator norm, for the exponential evolution already used by thermal completion.
This module is an analytic bridge for DRE11 §§4–5. Tensor support commutations
are separate geometric inputs; the comparison itself assumes no locality bound.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology
namespace C113.SpatialDuhamel
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
open C113.ThermalSpectral

/-- The difference of left and right multiplication by the Hamiltonian. -/
def commutator (H A : Matrix n n ℂ) : Matrix n n ℂ := H * A - A * H

lemma timeExp_real_smul (H : Matrix n n ℂ) (t : ℝ) :
    timeExp H t = NormedSpace.exp (t • (Complex.I • H)) := by
  rw [timeExp]
  congr 1
  ext i j
  simp [Complex.real_smul]
  ring

lemma hasDerivAt_timeExp_right (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (timeExp H) (Complex.I • (timeExp H t * H)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t
  simp_rw [← timeExp_real_smul] at h
  simpa only [Matrix.mul_smul] using h

lemma hasDerivAt_timeExp_left (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (timeExp H) (Complex.I • (H * timeExp H t)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) t
  simp_rw [← timeExp_real_smul] at h
  simpa only [Matrix.smul_mul] using h

lemma continuous_timeExp (H : Matrix n n ℂ) : Continuous (timeExp H) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_timeExp_right H t).continuousAt

lemma continuous_tau (H Q : Matrix n n ℂ) : Continuous (fun t : ℝ ↦ tau H t Q) := by
  unfold tau
  exact ((continuous_timeExp H).mul continuous_const).mul
    ((continuous_timeExp H).comp continuous_neg)

/-- The real-time exponential for any finite Hermitian H is genuinely unitary. -/
lemma timeExp_mem_unitary {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeExp H t ∈ unitary (Matrix n n ℂ) := by
  let X : Matrix n n ℂ := ((t : ℂ) * Complex.I) • H
  have hx : Xᴴ = -X := by
    dsimp [X]
    simp [Matrix.conjTranspose_smul, hH.eq]
  change NormedSpace.exp X ∈ unitary (Matrix n n ℂ)
  rw [Unitary.mem_iff]
  change (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 ∧
    NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hx,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]
  simp

lemma norm_tau {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (t : ℝ) (Q : Matrix n n ℂ) : ‖tau H t Q‖ = ‖Q‖ := by
  rw [tau, CStarRing.norm_mul_mem_unitary _ (timeExp_mem_unitary hH (-t)),
    CStarRing.norm_mem_unitary_mul _ (timeExp_mem_unitary hH t)]

lemma tau_zero (H Q : Matrix n n ℂ) : tau H 0 Q = Q := by
  simp [tau, timeExp]

/-- The exact derivative of the actual two-sided exponential. -/
lemma hasDerivAt_tau (H Q : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tau H s Q)
      (Complex.I • commutator H (tau H t Q)) t := by
  have h₁ := (hasDerivAt_timeExp_left H t).mul_const Q
  have h₂ := (hasDerivAt_timeExp_right H (-t)).scomp t ((hasDerivAt_id t).neg)
  have h := h₁.mul h₂
  change HasDerivAt (fun s : ℝ ↦ tau H s Q) _ t at h
  convert h using 1
  simp only [commutator, tau, Function.comp_apply, neg_smul, one_smul, mul_neg,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← smul_add]
  congr 1
  noncomm_ring

/-- The interpolation is actual real-time unitary transport, not an abstract
trajectory assumed to satisfy the desired estimate. -/
def path (H K Q : Matrix n n ℂ) (t s : ℝ) : Matrix n n ℂ :=
  tau H (t - s) (tau K s Q)

/-- The derivative along interpolation between Hamiltonians for the conjugation path. -/
def pathDerivative (H K Q : Matrix n n ℂ) (t s : ℝ) : Matrix n n ℂ :=
  Complex.I • tau H (t - s) (commutator (K - H) (tau K s Q))

lemma hasDerivAt_path (H K Q : Matrix n n ℂ) (t s : ℝ) :
    HasDerivAt (path H K Q t) (pathDerivative H K Q t s) s := by
  have h₁ := (hasDerivAt_timeExp_right H (t - s)).scomp s
    ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have h₂ := hasDerivAt_tau K Q s
  have h₃ := (hasDerivAt_timeExp_left H (-(t - s))).scomp s
    (((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg)
  have h := (h₁.mul h₂).mul h₃
  change HasDerivAt (path H K Q t) _ s at h
  convert h using 1
  simp only [pathDerivative, commutator, tau, Function.comp_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, id_eq,
    zero_sub, neg_neg, neg_smul, one_smul,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← smul_add]
  congr 1
  noncomm_ring

lemma continuous_pathDerivative (H K Q : Matrix n n ℂ) (t : ℝ) :
    Continuous (pathDerivative H K Q t) := by
  have h₁ : Continuous (fun s : ℝ ↦ timeExp H (t - s)) :=
    (continuous_timeExp H).comp (continuous_const.sub continuous_id)
  have h₂ := continuous_tau K Q
  have h₃ : Continuous (fun s : ℝ ↦ timeExp H (-(t - s))) :=
    (continuous_timeExp H).comp (continuous_const.sub continuous_id).neg
  have hc : Continuous (fun s : ℝ ↦ commutator (K - H) (tau K s Q)) :=
    (continuous_const.mul h₂).sub (h₂.mul continuous_const)
  exact ((h₁.mul hc).mul h₃).const_smul Complex.I

lemma norm_pathDerivative {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (K Q : Matrix n n ℂ) (t s : ℝ) :
    ‖pathDerivative H K Q t s‖ = ‖commutator (H - K) (tau K s Q)‖ := by
  rw [pathDerivative, norm_smul, Complex.norm_I, one_mul, norm_tau hH]
  have he : commutator (K - H) (tau K s Q) = -commutator (H - K) (tau K s Q) := by
    unfold commutator
    noncomm_ring
  rw [he, norm_neg]

/-- Exact Bochner Duhamel identity on any real interval from the actual derivative. -/
theorem duhamel_identity (H K Q : Matrix n n ℂ) (t : ℝ) :
    (∫ s : ℝ in 0..t, pathDerivative H K Q t s) = tau K t Q - tau H t Q := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (f := path H K Q t)
    (fun s _ ↦ hasDerivAt_path H K Q t s)
    ((continuous_pathDerivative H K Q t).intervalIntegrable 0 t)
  simpa [path, tau_zero] using h

/-- Nonnegative-time source Duhamel estimate in the genuine operator norm.
No desired comparison, Lipschitz bound or spatial estimate is supplied as a hypothesis. -/
theorem norm_tau_sub_le_integral {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (_hK : K.IsHermitian) (Q : Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖tau H t Q - tau K t Q‖ ≤
      ∫ s : ℝ in 0..t, ‖commutator (H - K) (tau K s Q)‖ := by
  rw [norm_sub_rev, ← duhamel_identity]
  calc
    ‖∫ s : ℝ in 0..t, pathDerivative H K Q t s‖ ≤
        ∫ s : ℝ in 0..t, ‖pathDerivative H K Q t s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ = _ := by simp_rw [norm_pathDerivative hH]

/-- The usual operator-norm commutator estimate, with no dimension factor. -/
lemma norm_commutator_le (V A : Matrix n n ℂ) :
    ‖commutator V A‖ ≤ 2 * ‖V‖ * ‖A‖ := by
  calc
    ‖commutator V A‖ ≤ ‖V * A‖ + ‖A * V‖ := norm_sub_le _ _
    _ ≤ ‖V‖ * ‖A‖ + ‖A‖ * ‖V‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖V‖ * ‖A‖ := by ring

/-- A simple consequence of genuine Duhamel, not an extensive-Hamiltonian
estimate used in the spatial recursion. -/
theorem norm_tau_sub_le_perturbation {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (Q : Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖tau H t Q - tau K t Q‖ ≤ 2 * t * ‖H - K‖ * ‖Q‖ := by
  have hc : Continuous (fun s : ℝ ↦ ‖commutator (H - K) (tau K s Q)‖) :=
    ((continuous_const.mul (continuous_tau K Q)).sub
      ((continuous_tau K Q).mul continuous_const)).norm
  calc
    ‖tau H t Q - tau K t Q‖ ≤
        ∫ s : ℝ in 0..t, ‖commutator (H - K) (tau K s Q)‖ :=
      norm_tau_sub_le_integral hH hK Q ht
    _ ≤ ∫ _s : ℝ in 0..t, 2 * ‖H - K‖ * ‖Q‖ :=
      intervalIntegral.integral_mono ht (hc.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun s ↦ by
          simpa only [norm_tau hK] using norm_commutator_le (H - K) (tau K s Q))
    _ = 2 * t * ‖H - K‖ * ‖Q‖ := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring

lemma commute_timeExp {V H : Matrix n n ℂ} (h : Commute V H) (t : ℝ) :
    Commute V (timeExp H t) := by
  unfold timeExp
  exact (h.smul_right ((t : ℂ) * Complex.I)).exp_right

/-- Static commutations suffice to preserve commutation during actual evolution.
Tensor support is one way to establish these static hypotheses; it is not
encoded or inferred by this analytic lemma. -/
lemma commute_tau {V H Q : Matrix n n ℂ} (hVH : Commute V H)
    (hVQ : Commute V Q) (t : ℝ) : Commute V (tau H t Q) :=
  ((commute_timeExp hVH t).mul_right hVQ).mul_right (commute_timeExp hVH (-t))

/-- An extra commuting onsite term makes exactly zero change to the observable.
The equality is derived from actual exponential dynamics for every real time. -/
theorem tau_add_eq_of_commuting {H V Q : Matrix n n ℂ}
    (hVH : Commute V H) (hVQ : Commute V Q) (t : ℝ) :
    tau (H + V) t Q = tau H t Q := by
  have he (s : ℝ) : pathDerivative (H + V) H Q t s = 0 := by
    have hc : commutator V (tau H s Q) = 0 :=
      sub_eq_zero.mpr (commute_tau hVH hVQ s).eq
    have ha : commutator (H - (H + V)) (tau H s Q) =
        -commutator V (tau H s Q) := by
      unfold commutator
      noncomm_ring
    unfold pathDerivative
    rw [ha, hc]
    simp [tau]
  have hz : (∫ s : ℝ in 0..t, pathDerivative (H + V) H Q t s) = 0 := by
    simp_rw [he]
    simp
  have hd := (duhamel_identity (H + V) H Q t).symm.trans hz
  exact (sub_eq_zero.mp hd).symm

/-- The analytic recursion step. The supplied earlier-trajectory commutation is
explicit: a separate tensor-support proof must establish it in a chain. -/
theorem norm_tau_sub_le_recursion {H K L : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (Q : Matrix n n ℂ)
    {t J : ℝ} (ht : 0 ≤ t) (_hJ : 0 ≤ J) (hV : ‖H - K‖ ≤ J)
    (hcomm : ∀ s ∈ Icc 0 t, Commute (H - K) (tau L s Q)) :
    ‖tau H t Q - tau K t Q‖ ≤
      2 * J * ∫ s : ℝ in 0..t, ‖tau K s Q - tau L s Q‖ := by
  have hc : Continuous (fun s : ℝ ↦ ‖commutator (H - K) (tau K s Q)‖) :=
    ((continuous_const.mul (continuous_tau K Q)).sub
      ((continuous_tau K Q).mul continuous_const)).norm
  have hd : Continuous (fun s : ℝ ↦ 2 * J * ‖tau K s Q - tau L s Q‖) :=
    continuous_const.mul ((continuous_tau K Q).sub (continuous_tau L Q)).norm
  calc
    ‖tau H t Q - tau K t Q‖ ≤
        ∫ s : ℝ in 0..t, ‖commutator (H - K) (tau K s Q)‖ :=
      norm_tau_sub_le_integral hH hK Q ht
    _ ≤ ∫ s : ℝ in 0..t, 2 * J * ‖tau K s Q - tau L s Q‖ := by
      apply intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
        (hd.intervalIntegrable 0 t)
      intro s hs
      have hz : commutator (H - K) (tau L s Q) = 0 :=
        sub_eq_zero.mpr (hcomm s hs).eq
      have he : commutator (H - K) (tau K s Q) =
          commutator (H - K) (tau K s Q - tau L s Q) := by
        have ha : commutator (H - K) (tau K s Q - tau L s Q) =
            commutator (H - K) (tau K s Q) - commutator (H - K) (tau L s Q) := by
          unfold commutator
          noncomm_ring
        rw [ha, hz, sub_zero]
      rw [he]
      exact (norm_commutator_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num))
          (norm_nonneg _))
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Source DRE11's first boundary-extension estimate, still with unrestricted
onsite norm and explicit static onsite commutations. -/
theorem restricted_base {H h V : Matrix n n ℂ}
    (hH : H.IsHermitian) (hh : h.IsHermitian) (hVherm : V.IsHermitian)
    (Q : Matrix n n ℂ) {t J : ℝ} (ht : 0 ≤ t) (_hJ : 0 ≤ J) (hV : ‖V‖ ≤ J)
    (hhH : Commute h H) (hhQ : Commute h Q) :
    ‖tau (H + h + V) t Q - tau H t Q‖ ≤ 2 * J * t * ‖Q‖ := by
  have hdiff : (H + h + V) - (H + h) = V := by abel
  have hc := norm_tau_sub_le_perturbation ((hH.add hh).add hVherm) (hH.add hh) Q ht
  simp only [hdiff, tau_add_eq_of_commuting hhH hhQ] at hc
  calc
    ‖tau (H + h + V) t Q - tau H t Q‖ ≤ 2 * t * ‖V‖ * ‖Q‖ := hc
    _ ≤ 2 * t * J * ‖Q‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num) ht)) (norm_nonneg _)
    _ = 2 * J * t * ‖Q‖ := by ring

/-- Source DRE11's single right-extension recursion, after specifying the
actual earlier Hamiltonians. Onsite norm is unrestricted. The static onsite
and boundary-bond commutations are honest geometric premises, not conclusions
of this module; no tensor-support labels are introduced. -/
theorem restricted_step {H H₀ h V : Matrix n n ℂ}
    (hH : H.IsHermitian) (hh : h.IsHermitian) (hVherm : V.IsHermitian)
    (Q : Matrix n n ℂ) {t J : ℝ} (ht : 0 ≤ t) (hJ : 0 ≤ J) (hV : ‖V‖ ≤ J)
    (hhH : Commute h H) (hhQ : Commute h Q)
    (hVH₀ : Commute V H₀) (hVQ : Commute V Q) :
    ‖tau (H + h + V) t Q - tau H t Q‖ ≤
      2 * J * ∫ s : ℝ in 0..t, ‖tau H s Q - tau H₀ s Q‖ := by
  have hdiff : (H + h + V) - (H + h) = V := by abel
  have hc := norm_tau_sub_le_recursion ((hH.add hh).add hVherm) (hH.add hh) Q ht hJ
    (by simpa only [hdiff] using hV)
    (L := H₀) (fun s _ ↦ by simpa only [hdiff] using commute_tau hVH₀ hVQ s)
  simpa only [tau_add_eq_of_commuting hhH hhQ] using hc

end
end C113.SpatialDuhamel
