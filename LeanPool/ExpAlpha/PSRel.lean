/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.PSOrder
public import LeanPool.ExpAlpha.WronskianGen
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Relations among the functions <-> vanishing of the power series; exponentials are independent.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

omit [CharZero K] in
theorem gps_zero_eq (ω : ι → K) (P : ι → K[X]) (lam : ι → K) :
    gps ω P lam 0 = ∑ a, lam a • ((P a : PowerSeries K) * E (ω a)) := rfl

theorem gps_eq_zero_of_mem_relSub (ω : ι → K) (P : ι → K[X]) (κ : ι → K)
    (hκ : κ ∈ relSub ω P) : gps ω P κ 0 = 0 := by
  classical
  ext n
  have h := (mem_vanishG_iff_dvd ω P κ (n + 1)).mp (relSub_le_vanishG ω P 0 (n + 1) hκ)
  have h1 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [h1, map_zero]

/-- a combination whose power series is zero is a relation among the functions -/
theorem mem_relSub_of_gps_eq_zero (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (H : ℕ)
    (hdeg : ∀ a, (P a).natDegree ≤ H) (h : gps ω P lam 0 = 0) : lam ∈ relSub ω P := by
  classical
  have hNle := Submodule.finrank_le (relSub ω P)
  rw [Module.finrank_fintype_fun_eq_card] at hNle
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card ι - finrank K (relSub ω P) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = d * H + d + 1 := ⟨_, rfl⟩
  have hall : lam ∈ vanishG ω P 0 T := by
    rw [mem_vanishG_iff_dvd, h]
    exact dvd_zero _
  have hle := relSub_le_vanishG ω P 0 T
  have hfin := Submodule.finrank_mono hle
  have hgen := (wronskian_lemma_gen ω P H hdeg T d
    (finrank K (vanishG ω P 0 T) - finrank K (relSub ω P)) (by omega) (by omega)).1
  have he0 : finrank K (vanishG ω P 0 T) - finrank K (relSub ω P) = 0 := by
    by_contra hne
    have h1 : 1 ≤ finrank K (vanishG ω P 0 T) - finrank K (relSub ω P) :=
      Nat.one_le_iff_ne_zero.mpr hne
    have h2 := Nat.mul_le_mul_right (T - (d - 1)) h1
    omega
  have heq : relSub ω P = vanishG ω P 0 T :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [heq]
  exact hall

/-- `lam ↦ gps ω P lam 0` as a linear map -/
noncomputable def gpsL (ω : ι → K) (P : ι → K[X]) : (ι → K) →ₗ[K] PowerSeries K :=
  ∑ a, (LinearMap.proj a : (ι → K) →ₗ[K] K).smulRight ((P a : PowerSeries K) * E (ω a))

omit [CharZero K] in
theorem gpsL_apply (ω : ι → K) (P : ι → K[X]) (lam : ι → K) :
    gpsL ω P lam = gps ω P lam 0 := by
  classical
  rw [gps_zero_eq]
  simp [gpsL, LinearMap.sum_apply]

/-- the formal exponentials `exp (s x)`, `s` in a finite set, are linearly independent -/
theorem eq_zero_of_sum_smul_E (S : Finset K) (t : S → K)
    (h : ∑ s : S, t s • E (s : K) = 0) : t = 0 := by
  classical
  have hmem : t ∈ relSub (fun s : S => (s : K)) (fun _ => (1 : K[X])) := by
    apply mem_relSub_of_gps_eq_zero _ _ t 0 (fun _ => by simp)
    rw [gps_zero_eq]
    simpa using h
  funext s0
  have h1 := hmem (s0 : K)
  rw [Finset.sum_eq_single s0] at h1
  · simpa using h1
  · intro s _ hne
    rw [ite_eq_right (fun h => hne (Subtype.ext h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ExpAlpha
