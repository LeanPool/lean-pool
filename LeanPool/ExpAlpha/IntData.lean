/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Prop311Final
public import LeanPool.ExpAlpha.HouseAux

/-!
# Integral data: an integral basis of a subspace of K^ι, and integrality of the sumset elements.
-/

@[expose] public section

open Module NumberField

namespace ExpAlpha

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

local notation "φ" => algebraMap (𝓞 K) K

/-- every subspace of `K^ι` has a basis with entries in the ring of integers -/
theorem exists_integral_basis (Sg : Submodule K (ι → K)) :
    ∃ s : Fin (finrank K Sg) → ι → 𝓞 K, (∀ j, (fun a => φ (s j a)) ∈ Sg) ∧
      (∀ t : Fin (finrank K Sg) → K, (∀ a, ∑ j, t j * φ (s j a) = 0) → t = 0) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image (fun p : Fin (finrank K Sg) × ι => ((Module.finBasis K Sg) p.1 : ι → K) p.2))
  have hex : ∀ (j : Fin (finrank K Sg)) (a : ι),
      ∃ z : 𝓞 K, φ z = y • ((Module.finBasis K Sg) j : ι → K) a := fun j a =>
    (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp
      (hy _ (Finset.mem_image.mpr ⟨(j, a), Finset.mem_univ _, rfl⟩))
  choose s hs using hex
  have hs' : ∀ j a, φ (s j a) = (y : K) * ((Module.finBasis K Sg) j : ι → K) a := by
    intro j a
    rw [hs, zsmul_eq_mul]
  refine ⟨s, ?_, ?_⟩
  · intro j
    have e : (fun a => φ (s j a)) = (y : K) • ((Module.finBasis K Sg) j : ι → K) := by
      funext a
      rw [hs', Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ ((Module.finBasis K Sg) j).property
  · intro t ht
    have hli := (Module.finBasis K Sg).linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have h0 : ∑ j, (t j * (y : K)) • (Module.finBasis K Sg) j = 0 := by
      apply Subtype.ext
      funext a
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine Eq.trans ?_ (ht a)
      apply Finset.sum_congr rfl
      intro j _
      rw [hs', Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    funext j
    have h1 := hli _ h0 j
    have hyK : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy0
    exact (mul_eq_zero.mp h1).resolve_right hyK

variable {𝔅 : Type*} [Fintype 𝔅]

/-- `D w` is integral for `w` in the sumset `J B`, with house at most `J ∑_β house(D b_β)` -/
theorem sumB_integral (bI : 𝔅 → 𝓞 K) (D : ℕ) (b : 𝔅 → K) (hb : ∀ β, (D : K) * b β = φ (bI β))
    (J : ℕ) : ∀ w ∈ sumB b J, ∃ z : 𝓞 K, φ z = (D : K) * w ∧
      house (φ z) ≤ (J : ℝ) * ∑ β, house (φ (bI β)) := by
  classical
  intro w hw
  obtain ⟨m, hm, hms⟩ := sumB_repr b J w hw
  refine ⟨∑ β, ((m β : ℕ) : 𝓞 K) * bI β, ?_, ?_⟩
  · rw [map_sum, hms, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [map_mul, map_natCast, ← hb]
    ring
  · rw [map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro β _
    rw [map_mul, map_natCast]
    refine (house_natCast_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm β) (house_nonneg _)

end ExpAlpha
