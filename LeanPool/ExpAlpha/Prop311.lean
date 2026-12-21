/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.PSRel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Paper, Proposition 3.11: the counting inequality behind the independence of the Q_i.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

/-- `v ↦ ∑ v_i Q_i` -/
noncomputable def QL (Qp : Fin n → K[X]) : (Fin n → K) →ₗ[K] K[X] :=
  ∑ i, (LinearMap.proj i : (Fin n → K) →ₗ[K] K).smulRight (Qp i)

omit [CharZero K] in
theorem QL_apply (Qp : Fin n → K[X]) (v : Fin n → K) : QL Qp v = ∑ i, v i • Qp i := by
  classical
  simp [QL, LinearMap.sum_apply]

/-- family 1: the functions `Q_i exp(b_β x)` (so `R = ∑ c_{iβ} Q_i exp(b_β x)`) -/
def om1 (n : ℕ) (b : 𝔅 → K) : Fin n × 𝔅 → K := fun p => b p.2
/-- The polynomial attached to each pair in the original family of exponential polynomials. -/
def P1 (𝔅 : Type*) (Qp : Fin n → K[X]) : Fin n × 𝔅 → K[X] := fun p => Qp p.1
/-- The coefficient array for the original family, indexed by pairs. -/
def c1 (c : Fin n → 𝔅 → K) : Fin n × 𝔅 → K := fun p => c p.1 p.2

/-- family 2: the functions `Q_i exp(s x)`, `s ∈ S2` -/
def om2 (n : ℕ) (S2 : Finset K) : Fin n × S2 → K := fun p => (p.2 : K)
/-- The polynomial attached to each pair in the family indexed by the sumset. -/
def P2 (Qp : Fin n → K[X]) (S2 : Finset K) : Fin n × S2 → K[X] := P1 S2 Qp

open Classical in
/-- the coefficients of `R exp(s x)` in family 2 -/
noncomputable def lamS (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (S2 : Finset K) (s : K) :
    Fin n × S2 → K :=
  fun p => ∑ β, if b β + s = (p.2 : K) then c p.1 β else 0

theorem gps_lamS (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Qp : Fin n → K[X]) (S2 : Finset K) (s : K)
    (hs : ∀ β, b β + s ∈ S2) :
    gps (om2 n S2) (P2 Qp S2) (lamS b c S2 s) 0 = gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 * E s := by
  classical
  have hL : gps (om2 n S2) (P2 Qp S2) (lamS b c S2 s) 0
      = ∑ i, ∑ β, c i β • ((Qp i : PowerSeries K) * E (b β + s)) := by
    rw [gps_zero_eq, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : ∀ s2 : S2, lamS b c S2 s (i, s2) •
          ((P2 Qp S2 (i, s2) : PowerSeries K) * E (om2 n S2 (i, s2)))
        = ∑ β, (if b β + s = (s2 : K) then c i β else 0) •
            ((Qp i : PowerSeries K) * E (s2 : K)) := by
      intro s2
      change (∑ β, if b β + s = (s2 : K) then c i β else 0) •
          ((Qp i : PowerSeries K) * E (s2 : K)) = _
      rw [Finset.sum_smul]
    rw [Finset.sum_congr rfl (fun s2 _ => h1 s2), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_eq_single (⟨b β + s, hs β⟩ : S2)]
    · rw [ite_eq_left (show b β + s = ((⟨b β + s, hs β⟩ : S2) : K) from rfl)]
    · intro s2 _ hne
      rw [ite_eq_right (fun h => hne (Subtype.ext h.symm)), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hRr : gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 * E s
      = ∑ i, ∑ β, c i β • ((Qp i : PowerSeries K) * E (b β + s)) := by
    rw [gps_zero_eq, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro β _
    change c i β • ((Qp i : PowerSeries K) * E (b β)) * E s = _
    rw [E_add, smul_mul_assoc, mul_assoc]
  rw [hL, hRr]

theorem gps_c1_ne_zero (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0)
    (Qp : Fin n → K[X]) (H : ℕ) (hdeg : ∀ i, (Qp i).natDegree ≤ H) (hQ : Qp ≠ 0) :
    gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 ≠ 0 := by
  classical
  intro h0
  have hmem := mem_relSub_of_gps_eq_zero (om1 n b) (P1 𝔅 Qp) (c1 c) H (fun p => hdeg p.1) h0
  apply hQ
  have h1 : ∀ β0, ∑ i, C (c i β0) * Qp i = 0 := by
    intro β0
    have h2 := hmem (b β0)
    rw [Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    apply Finset.sum_congr rfl
    intro i _
    symm
    rw [Finset.sum_eq_single β0]
    · exact ite_eq_left rfl
    · intro β _ hne
      exact ite_eq_right (fun h => hne (hb h))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h3 : ∀ j : ℕ, (fun i => (Qp i).coeff j) = 0 := by
    intro j
    apply hc
    intro β
    have h4 := congrArg (fun p : K[X] => p.coeff j) (h1 β)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h4
    refine Eq.trans ?_ h4
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext i
  ext j
  have h5 := congrFun (h3 j) i
  simpa using h5

/-- **Proposition 3.11, counting form.**  `R = ∑_{i,β} c_{iβ} Q_i exp(b_β x)` vanishes to order `T`
at `0`, the `Q_i` have degree `≤ H` and span a space of dimension `l`, and `b_β + S1 ⊂ S2`.
Then `|S1| (T - (l |S2| - 1)) ≤ l |S2| H`. -/
theorem prop311_ineq (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0)
    (Qp : Fin n → K[X]) (H : ℕ) (hdeg : ∀ i, (Qp i).natDegree ≤ H) (hQ : Qp ≠ 0) (T : ℕ)
    (hR : c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T)
    (S1 S2 : Finset K) (hS : ∀ s ∈ S1, ∀ β, b β + s ∈ S2) :
    S1.card * (T - (finrank K (LinearMap.range (QL Qp)) * S2.card - 1))
      ≤ finrank K (LinearMap.range (QL Qp)) * S2.card * H := by
  classical
  have hdeg2 : ∀ p : Fin n × S2, (P2 Qp S2 p).natDegree ≤ H := fun p => hdeg p.1
  have hRps := gps_c1_ne_zero b hb c hc Qp H hdeg hQ
  have hRdvd : PowerSeries.X ^ T ∣ gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 :=
    (mem_vanishG_iff_dvd _ _ _ _).mp hR
  have hlamV : ∀ s ∈ S1, lamS b c S2 s ∈ vanishG (om2 n S2) (P2 Qp S2) 0 T := by
    intro s hs
    rw [mem_vanishG_iff_dvd, gps_lamS b c Qp S2 s (hS s hs)]
    exact Dvd.dvd.mul_right hRdvd _
  let θ : (S1 → K) →ₗ[K] (Fin n × S2 → K) :=
    ∑ s : S1, (LinearMap.proj s : (S1 → K) →ₗ[K] K).smulRight (lamS b c S2 (s : K))
  have hθ : ∀ t, θ t = ∑ s : S1, t s • lamS b c S2 (s : K) := by
    intro t
    simp [θ, LinearMap.sum_apply]
  have hθV : ∀ t, θ t ∈ vanishG (om2 n S2) (P2 Qp S2) 0 T := by
    intro t
    rw [hθ]
    exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (hlamV s s.property))
  have hθgps : ∀ t, gps (om2 n S2) (P2 Qp S2) (θ t) 0
      = gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 * ∑ s : S1, t s • E (s : K) := by
    intro t
    rw [← gpsL_apply, hθ, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_smul, gpsL_apply, gps_lamS b c Qp S2 s (hS s s.property), mul_smul_comm]
  have hθN : ∀ t, θ t ∈ relSub (om2 n S2) (P2 Qp S2) → t = 0 := by
    intro t ht
    have h1 := gps_eq_zero_of_mem_relSub _ _ _ ht
    rw [hθgps] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hRps
    · exact eq_zero_of_sum_smul_E S1 t h2
  have hθinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    apply hθN
    rw [ht]
    exact Submodule.zero_mem _
  have hinf : relSub (om2 n S2) (P2 Qp S2) ⊓ LinearMap.range θ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxN, ⟨t, rfl⟩⟩
    rw [hθN t hxN, map_zero]
  have hsup : relSub (om2 n S2) (P2 Qp S2) ⊔ LinearMap.range θ
      ≤ vanishG (om2 n S2) (P2 Qp S2) 0 T :=
    sup_le (relSub_le_vanishG _ _ 0 T) (by
      rintro x ⟨t, rfl⟩
      exact hθV t)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (relSub (om2 n S2) (P2 Qp S2))
    (LinearMap.range θ)
  have hbot : finrank K ↥(⊥ : Submodule K (Fin n × S2 → K)) = 0 := by simp
  rw [hinf, hbot, add_zero, LinearMap.finrank_range_of_inj hθinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 := Submodule.finrank_mono hsup
  -- lower bound for the dimension of the relations
  have hrank := LinearMap.finrank_range_add_finrank_ker (QL Qp)
  rw [Module.finrank_fin_fun] at hrank
  let Φ : (S2 → LinearMap.ker (QL Qp)) →ₗ[K] (Fin n × S2 → K) :=
    { toFun := fun ρ p => (ρ p.2 : Fin n → K) p.1
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have hΦN : ∀ ρ, Φ ρ ∈ relSub (om2 n S2) (P2 Qp S2) := by
    intro ρ u
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s2 _
    by_cases hu : (s2 : K) = u
    · have h3 : QL Qp (ρ s2 : Fin n → K) = 0 := LinearMap.mem_ker.mp (ρ s2).property
      rw [QL_apply] at h3
      refine Eq.trans ?_ h3
      apply Finset.sum_congr rfl
      intro i _
      change (if (s2 : K) = u then C ((ρ s2 : Fin n → K) i) * Qp i else 0) = _
      rw [ite_eq_left hu, Polynomial.smul_eq_C_mul]
    · apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right hu
  have hΦinj : Function.Injective
      (LinearMap.codRestrict (relSub (om2 n S2) (P2 Qp S2)) Φ hΦN) := by
    intro x y hxy
    have h3 : Φ x = Φ y := congrArg Subtype.val hxy
    funext s2
    apply Subtype.ext
    funext i
    exact congrFun h3 (i, s2)
  have h4 := LinearMap.finrank_le_finrank_of_injective hΦinj
  rw [Module.finrank_pi_fintype] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h4
  have hcard : Fintype.card (Fin n × S2) = n * S2.card := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have hNle := Submodule.finrank_le (relSub (om2 n S2) (P2 Qp S2))
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hNle
  have hgen := (wronskian_lemma_gen (om2 n S2) (P2 Qp S2) H hdeg2 T
    (n * S2.card - finrank K (relSub (om2 n S2) (P2 Qp S2)))
    (finrank K (vanishG (om2 n S2) (P2 Qp S2) 0 T) - finrank K (relSub (om2 n S2) (P2 Qp S2)))
    (by rw [hcard]; omega) (by omega)).1
  have e0 : (finrank K (LinearMap.range (QL Qp)) + finrank K (LinearMap.ker (QL Qp))) * S2.card
      = n * S2.card := by
    rw [hrank]
  have e1 : n * S2.card = finrank K (LinearMap.range (QL Qp)) * S2.card
      + S2.card * finrank K (LinearMap.ker (QL Qp)) := by
    rw [← e0]
    ring
  calc S1.card * (T - (finrank K (LinearMap.range (QL Qp)) * S2.card - 1))
      ≤ (finrank K (vanishG (om2 n S2) (P2 Qp S2) 0 T)
          - finrank K (relSub (om2 n S2) (P2 Qp S2)))
        * (T - (n * S2.card - finrank K (relSub (om2 n S2) (P2 Qp S2)) - 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (n * S2.card - finrank K (relSub (om2 n S2) (P2 Qp S2))) * H := hgen
    _ ≤ finrank K (LinearMap.range (QL Qp)) * S2.card * H :=
        Nat.mul_le_mul_right H (by omega)

end ExpAlpha
