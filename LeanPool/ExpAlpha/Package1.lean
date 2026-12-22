/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.FormsId
public import LeanPool.ExpAlpha.QBound
public import LeanPool.ExpAlpha.IntData

/-!
# The integral approximating coefficients for the graded system.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha

section generic
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {n : ℕ} {Ω : Finset K}

/-- `q_{m,i} = ∑_w ∑_k (H!/k!) GI_m((i,w),k)`, so that `φ(q_{m,i}) = H! D^m p_{m,i}` -/
noncomputable def qI (D' : R) (ωI : Fin n × Ω → R) (g : Fin n × Ω → ℕ → R) (H m : ℕ)
    (i : Fin n) : R :=
  ∑ w : Ω, ∑ k ∈ Finset.range (H + 1),
    ((H.factorial / k.factorial : ℕ) : R) * GI D' ωI g m (i, w) k

theorem map_qI (D' : R) (ωI : Fin n × Ω → R) (hωI : ∀ a, φ (ωI a) = φ D' * omG n Ω a)
    (g : Fin n × Ω → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (m : ℕ) (i : Fin n) :
    φ (qI D' ωI g H m i) = (H.factorial : K) * φ D' ^ m * pm Ω (polyOf φ g H) m i := by
  classical
  unfold qI pm
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (eval_one_Q_integral φ (omG n Ω) D' ωI hωI g H hg m (i, w)).symm

/-- the vectors `q_m`, `m < M0`, span `K^n` as soon as the zero estimate holds at `x0 = 1` -/
theorem span_qI (D' : R) (hD' : φ D' ≠ 0) (ωI : Fin n × Ω → R)
    (hωI : ∀ a, φ (ωI a) = φ D' * omG n Ω a)
    (g : Fin n × Ω → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (M0 : ℕ)
    (hsp : ∀ u : Fin n → K,
      (fun p : Fin n × Ω => u p.1) ∈ vanishG (omG n Ω) (polyOf φ g H) 1 M0 → u = 0)
    (u : Fin n → K) (hu : ∀ m : Fin M0, ∑ i, u i * φ (qI D' ωI g H (m : ℕ) i) = 0) : u = 0 := by
  classical
  apply hsp
  intro m hm
  have h : ∑ i, u i * φ (qI D' ωI g H m i) = 0 := hu ⟨m, hm⟩
  have h' : (H.factorial : K) * φ D' ^ m * ∑ i, u i * pm Ω (polyOf φ g H) m i = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    rw [map_qI φ D' ωI hωI g H hg m i]
    ring
  have hne : (H.factorial : K) * φ D' ^ m ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero H)) (pow_ne_zero m hD')
  have h2 := (mul_eq_zero.mp h').resolve_left hne
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ h2
  apply Finset.sum_congr rfl
  intro i _
  change ∑ w : Ω, u i * (Q (omG n Ω) (polyOf φ g H) m (i, w)).eval 1
    = u i * ∑ w : Ω, (Q (omG n Ω) (polyOf φ g H) m (i, w)).eval 1
  rw [Finset.mul_sum]

end generic

section numberfield
open NumberField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "φ" => algebraMap (𝓞 K) K

theorem house_neg_le (x : K) : house (-x) ≤ house x := by
  classical
  have e : -x = ((-1 : ℤ) : K) * x := by simp
  rw [e]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast]
  simp

theorem house_qI_le {Ω : Finset K} (D' : 𝓞 K) (ωI : Fin n × Ω → 𝓞 K)
    (g : Fin n × Ω → ℕ → 𝓞 K) (H : ℕ) (hD Rh Bh : ℝ) (hD0 : 0 ≤ hD) (hRh0 : 0 ≤ Rh)
    (hDb : house (φ D') ≤ hD) (hRb : ∀ a, house (φ (ωI a)) ≤ Rh)
    (hgb : ∀ a k, house (φ (g a k)) ≤ Bh) (m : ℕ) (i : Fin n) :
    house (φ (qI D' ωI g H m i))
      ≤ (Ω.card : ℝ) * (((H : ℝ) + 1) * ((H.factorial : ℝ) * ((hD + Rh) ^ m * Bh))) := by
  classical
  unfold qI
  rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_sum (fun w _ =>
    house_numer_le φ D' ωI g H hD Rh Bh hD0 hRh0 hDb hRb hgb m (i, w))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

theorem house_gOf_le {ι : Type*} {d : ℕ} (s : Fin d → ι → 𝓞 K) (H : ℕ)
    (ξ : Fin d × Fin (H + 1) → 𝓞 K) (Cs ξB : ℝ) (hCs0 : 0 ≤ Cs) (hξB0 : 0 ≤ ξB)
    (hs : ∀ j a, house (φ (s j a)) ≤ Cs) (hξ : ∀ l, house (φ (ξ l)) ≤ ξB) (a : ι) (k : ℕ) :
    house (φ (gOf s H ξ a k)) ≤ (d : ℝ) * (Cs * ξB) := by
  classical
  by_cases h : k < H + 1
  · have e : gOf s H ξ a k = ∑ j, s j a * ξ (j, ⟨k, h⟩) := gOf_fin s H ξ a ⟨k, h⟩
    rw [e, map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        house (φ (s j a * ξ (j, ⟨k, h⟩))) ≤ Cs * ξB := by
      intro j _
      rw [map_mul]
      exact (house_mul_le _ _).trans (mul_le_mul (hs j a) (hξ _) (house_nonneg _) hCs0)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [gOf_zero s H ξ a k (by omega), map_zero, house_zero']
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCs0 hξB0)

variable {𝔅 : Type*} [Fintype 𝔅]

/-- integral exponents and integral matrix of the graded system `Ω = (N-1)B`, `Γ = NB` -/
theorem exists_system_data (bI : 𝔅 → 𝓞 K) (D : ℕ) (b : 𝔅 → K)
    (hbI : ∀ β, (D : K) * b β = φ (bI β)) (cI : Fin n → 𝔅 → 𝓞 K) (N : ℕ) :
    ∃ (ωI : Fin n × (sumB b (N - 1)) → 𝓞 K)
      (CI : Matrix (sumB b N) (Fin n × (sumB b (N - 1))) (𝓞 K)),
      (∀ a, φ (ωI a) = φ ((D : ℕ) : 𝓞 K) * omG n (sumB b (N - 1)) a) ∧
      (∀ A a, φ (CI A a)
        = CmG b (fun i β => φ (cI i β)) (sumB b (N - 1)) (sumB b N) A a) ∧
      (∀ a, house (φ (ωI a)) ≤ (N : ℝ) * ∑ β, house (φ (bI β))) ∧
      (∀ A a, house (φ (CI A a)) ≤ ∑ i, ∑ β, house (φ (cI i β))) := by
  classical
  have hz := fun w : (sumB b (N - 1)) => sumB_integral bI D b hbI (N - 1) (w : K) w.property
  choose z hz1 hz2 using hz
  refine ⟨fun a => - z a.2,
    fun A a => ∑ β, if b β + (a.2 : K) = (A : K) then cI a.1 β else 0, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [map_neg, hz1, map_natCast]
    change -((D : K) * (a.2 : K)) = (D : K) * -(a.2 : K)
    ring
  · intro A a
    rw [map_sum]
    change _ = ∑ β, if b β + (a.2 : K) = (A : K) then φ (cI a.1 β) else 0
    apply Finset.sum_congr rfl
    intro β _
    split_ifs <;> simp
  · intro a
    rw [map_neg]
    refine (house_neg_le _).trans ((hz2 a.2).trans ?_)
    have hsum : 0 ≤ ∑ β, house (φ (bI β)) := Finset.sum_nonneg (fun β _ => house_nonneg _)
    have hN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    exact mul_le_mul_of_nonneg_right hN hsum
  · intro A a
    rw [map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    have h1 : ∀ β ∈ (Finset.univ : Finset 𝔅),
        house (φ (if b β + (a.2 : K) = (A : K) then cI a.1 β else 0))
          ≤ house (φ (cI a.1 β)) := by
      intro β _
      split_ifs
      · exact le_refl _
      · rw [map_zero, house_zero']
        exact house_nonneg _
    refine (Finset.sum_le_sum h1).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ β, house (φ (cI i β)))
      (fun i _ => Finset.sum_nonneg (fun β _ => house_nonneg _)) (Finset.mem_univ a.1)

end numberfield

end ExpAlpha
