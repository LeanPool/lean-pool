/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Primes.FrobAPI
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.RingOfIntegers
public import Mathlib.RingTheory.Frobenius
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Frobenius and restriction

If `v` is unramified, its Frobenius fixes an embedded subfield iff
the restricted place has absolute inertia degree one.
-/

open Filter NumberField OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]

variable (K) in
public lemma eventually_unramified :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ pPlaces K p.val, v.e = 1 := by
  -- Cf. OAI.NumberTheory.Transcendence.Arith.Local.Frob (`eventually_inertia_le`).
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (discr K).natAbs)] with p hp v hv
  have hnd : ¬ (p.val : ℤ) ∣ discr K := by
    rw [Int.natCast_dvd]
    exact fun he => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) he)
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.property)).mp hnd
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, mem_pPlaces_iff.mp hv]⟩

variable [IsGalois ℚ K] {v : FinPlace K} {g h : Gal(K/ℚ)}

public lemma exists_isFrob (hv : v.e = 1) :
    ∃ g, IsFrob v g := by
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  refine ⟨g, hv, fun x => ?_⟩
  have hc : Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = v.resPrime.val := by
    rw [v.under_int, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      Ideal.absNorm_span_natCast]
    simp
  rw [← hc]
  exact hg x

public lemma IsFrob.unique (hg : IsFrob v g) (hh : IsFrob v h) :
    g = h := by
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := Ideal.ramificationIdx_eq_one_iff.mp hg.1
  have hc : Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = v.resPrime.val := by
    rw [v.under_int, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      Ideal.absNorm_span_natCast]
    simp
  have toFrob (a : Gal(K/ℚ)) (ha : IsFrob v a) : IsArithFrobAt ℤ a v.asIdeal := by
    intro x
    change a • x - x ^ Nat.card (ℤ ⧸ v.asIdeal.under ℤ) ∈ v.asIdeal
    rw [hc]
    exact ha.2 x
  have hg' := toFrob g hg
  have hh' := toFrob h hh
  have he := hg'.eq_of_isUnramifiedAt hh' (v.asIdeal.primeCompl_le_nonZeroDivisors)
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  exact FaithfulSMul.eq_of_smul_eq_smul fun x : 𝓞 K => DFunLike.congr_fun he x

public lemma IsFrob.eq_relative [Algebra k K] (hg : IsFrob v g)
    (hf : (v.comap (algebraMap k K)).f = 1)
    (x : Gal(K/k)) (hx : IsArithFrobAt (𝓞 k) x v.asIdeal) :
    g = x.restrictScalars ℚ := by
  have hc : Nat.card (𝓞 k ⧸ v.asIdeal.under (𝓞 k)) = v.resPrime.val := by
    have hn : Ideal.absNorm (v.comap (algebraMap k K)).asIdeal = v.resPrime.val := by
      rw [FinPlace.absNorm_eq, hf, FinPlace.resPrime_comap, pow_one]
    have hcomap : (v.comap (algebraMap k K)).asIdeal = v.asIdeal.under (𝓞 k) := by
      rw [FinPlace.comap_asIdeal]
      rfl
    rw [hcomap] at hn
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hn
  refine hg.unique ⟨hg.1, fun y => ?_⟩
  rw [← hc]
  exact hx y

public lemma IsFrob.fixes_iff (hg : IsFrob v g) (i : k →+* K) :
    (∀ x, g (i x) = i x) ↔ (v.comap i).f = 1 := by
  constructor
  · intro h
    rw [← pow_fixed_iff]
    intro x
    rw [FinPlace.resPrime_comap, FinPlace.mem_comap_asIdeal, map_sub, map_pow]
    let y := RingOfIntegers.mapRingHom i x
    have he : g • y = y := Subtype.ext (h _)
    simpa only [he] using hg.2 y
  · intro hf
    let := i.toAlgebra
    have : IsGalois k K := IsGalois.tower_top_of_isGalois ℚ k K
    have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    obtain ⟨g', hg'⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(K/k) v.asIdeal
    rw [hg.eq_relative hf g' hg']
    exact fun x => g'.commutes x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
