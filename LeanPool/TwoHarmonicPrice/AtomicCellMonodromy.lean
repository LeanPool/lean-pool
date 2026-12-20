/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.RingTheory.Finiteness.Prod

public import LeanPool.TwoHarmonicPrice.AtomicCellBVPReadback
public import LeanPool.TwoHarmonicPrice.GlobalComplexEvolution
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Kernel-zero for the actual atomic free evolution and literal momentum kick -/

@[expose] public section

noncomputable section

open Set

namespace C201.AppendixB.Cell

/-- Kernel-zero for arbitrary free-ODE branches, not just a chosen profile family. -/
theorem arbitrary_atomic_homogeneous_zero (n : ℕ) {m ell u : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hu : 0 ≤ u) {Fp Pp Fm Pm : ℝ → ℂ} {z : ℂ}
    (hFp : ∀ t ∈ Icc 0 ell, HasDerivWithinAt Fp (Pp t) (Icc 0 ell) t)
    (hPp :
      ∀ t ∈ Icc 0 ell, HasDerivWithinAt Pp (-((2 * u / ell : ℝ) : ℂ) * Pp t) (Icc 0 ell) t)
    (hFm : ∀ t ∈ Icc (-ell) 0, HasDerivWithinAt Fm (Pm t) (Icc (-ell) 0) t)
    (hPm :
      ∀ t ∈ Icc (-ell) 0,
        HasDerivWithinAt Pm (-((2 * u / ell : ℝ) : ℂ) * Pm t) (Icc (-ell) 0) t)
    (hFp0 : Fp 0 = z) (hFm0 : Fm 0 = z) (hFpell : Fp ell = phase n ell * z)
    (hFmell : Fm (-ell) = (phase n ell)⁻¹ * z)
    (hjump : -((m : ℂ) * Pp 0 - (m : ℂ) * Pm 0) + (ell : ℂ) * z = 0) :
    z = 0 ∧
      (∀ t ∈ Icc 0 ell, Fp t = 0 ∧ Pp t = 0) ∧ (∀ t ∈ Icc (-ell) 0, Fm t = 0 ∧ Pm t = 0) := by
  have hplus := arbitrary_rightProfile n hell hu hFp hPp hFp0 hFpell
  have hminus := arbitrary_leftProfile n hell hu hFm hPm hFm0 hFmell
  have hp := (hplus 0 (by constructor <;> linarith)).2
  have hn := (hminus 0 (by constructor <;> linarith)).2
  have hJ : -(rightMomentum n m ell u z - leftMomentum n m ell u z) + (ell : ℂ) * z = 0 := by
    unfold rightMomentum leftMomentum
    rw [← hp, ← hn]
    exact hjump
  rw [momentum_jump_denominator n hell hu z] at hJ
  have hD := responseDenominator_ne_zero n (ell := ell) hm.le hu
  have hellC : (ell : ℂ) ≠ 0 := by exact_mod_cast hell.ne'
  have hprod : ((ell : ℂ) * responseDenominator n m ell u) * z = 0 := by linear_combination hJ
  have hz : z = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hellC hD)
  refine ⟨hz, ?_, ?_⟩
  · intro t ht
    by_cases hu0 : u = 0
    · simpa [hz, rightProfile, rightDerivative, hu0, linearInterpolant] using hplus t ht
    · simpa [hz, rightProfile, rightDerivative, hu0, expInterpolant, expInterpolantSlope,
        rightAmplitude] using hplus t ht
  · intro t ht
    by_cases hu0 : u = 0
    · simpa [hz, leftProfile, leftDerivative, hu0, linearInterpolant] using hminus t ht
    · simpa [hz, leftProfile, leftDerivative, hu0, expInterpolant, expInterpolantSlope,
        leftAmplitude] using hminus t ht

/-- Stores the complex scalar and momentum of the atomic free equation. -/
abbrev AtomicState :=
  ℂ × ℂ

/-- The actual free-interval scalar/momentum ODE, with b/m=2u/ell. -/
def atomicFreeOperator (m ell u : ℝ) : AtomicState →L[ℂ] AtomicState :=
  (((m : ℂ)⁻¹) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (-((2 * u / ell : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

@[simp]
theorem atomicFreeOperator_apply (m ell u : ℝ) (x : AtomicState) :
    atomicFreeOperator m ell u x = ((m : ℂ)⁻¹ * x.2, -((2 * u / ell : ℝ) : ℂ) * x.2) :=
  rfl

/-- The literal homogeneous atom kick p_after=p_before+ell*f. -/
def atomicKick (ell : ℝ) : AtomicState →ₗ[ℂ] AtomicState :=
  (LinearMap.fst ℂ ℂ ℂ).prod (LinearMap.snd ℂ ℂ ℂ + (ell : ℂ) • LinearMap.fst ℂ ℂ ℂ)

@[simp]
theorem atomicKick_apply (ell : ℝ) (x : AtomicState) :
    atomicKick ell x = (x.1, x.2 + (ell : ℂ) * x.1) :=
  rfl

/-- Every actual free IVP with zero atomic twist mismatch has zero initial state. -/
theorem atomic_return_kernel_zero (n : ℕ) {m ell u : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hu : 0 ≤ u) {x : AtomicState} {U : ℝ → AtomicState}
    (hU :
      GlobalIVP.Solves (fun _ => (atomicFreeOperator m ell u).restrictScalars ℝ) (fun _ => 0)
        ell x U)
    (htwist : atomicKick ell (U ell) = phase n ell • U 0) : U 0 = 0 := by
  let k := phase n ell
  let F : ℝ → ℂ := fun t => (U t).1
  let P : ℝ → ℂ := fun t => (m : ℂ)⁻¹ * (U t).2
  let Fm : ℝ → ℂ := fun t => k⁻¹ * F (t + ell)
  let Pm : ℝ → ℂ := fun t => k⁻¹ * P (t + ell)
  have hk : k ≠ 0 := Complex.exp_ne_zero _
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hF : ∀ t ∈ Icc 0 ell, HasDerivWithinAt F (P t) (Icc 0 ell) t := by
    intro t ht
    have hd := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t (hU.2 t ht)
    simpa [F, P, Function.comp_def, atomicFreeOperator_apply] using hd
  have hP :
    ∀ t ∈ Icc 0 ell, HasDerivWithinAt P (-((2 * u / ell : ℝ) : ℂ) * P t) (Icc 0 ell) t := by
    intro t ht
    have hd :=
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t
            (hU.2 t ht)).const_mul
        (m : ℂ)⁻¹
    convert! hd using 1
    simp [P, atomicFreeOperator_apply]
    ring
  have hmaps : MapsTo (fun t : ℝ => t + ell) (Icc (-ell) 0) (Icc 0 ell) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hFm : ∀ t ∈ Icc (-ell) 0, HasDerivWithinAt Fm (Pm t) (Icc (-ell) 0) t := by
    intro t ht
    have hd :=
      ((hF (t + ell) (hmaps ht)).scomp t (((hasDerivAt_id t).add_const ell).hasDerivWithinAt)
            hmaps).const_mul
        k⁻¹
    simpa only [Fm, Pm, Function.comp_def, id_eq, one_smul] using hd
  have hPm :
    ∀ t ∈ Icc (-ell) 0,
      HasDerivWithinAt Pm (-((2 * u / ell : ℝ) : ℂ) * Pm t) (Icc (-ell) 0) t := by
    intro t ht
    have hd :=
      ((hP (t + ell) (hmaps ht)).scomp t (((hasDerivAt_id t).add_const ell).hasDerivWithinAt)
            hmaps).const_mul
        k⁻¹
    convert! hd using 1
    simp only [Pm, one_smul]
    ring
  have hfTw : F ell = k * F 0 := congrArg Prod.fst htwist
  have hpTw : (U ell).2 + (ell : ℂ) * F ell = k * (U 0).2 := congrArg Prod.snd htwist
  have hFm0 : Fm 0 = F 0 := by simp [Fm, hfTw, hk]
  have hFmell : Fm (-ell) = k⁻¹ * F 0 := by simp [Fm]
  have hJ : -((m : ℂ) * P 0 - (m : ℂ) * Pm 0) + (ell : ℂ) * F 0 = 0 := by
    rw [hfTw] at hpTw
    dsimp [Pm, P]
    simp only [zero_add]
    field_simp [hmC, hk]
    linear_combination hpTw
  have hz :=
    arbitrary_atomic_homogeneous_zero n hm hell hu hF hP hFm hPm rfl hFm0 hfTw hFmell hJ
  have hp0 := (hz.2.1 0 (by constructor <;> linarith)).2
  have hU20 : (U 0).2 = 0 := by
    dsimp [P] at hp0
    exact (mul_eq_zero.mp hp0).resolve_left (inv_ne_zero hmC)
  exact Prod.ext hz.1 hU20

/-- The atomic monodromy is actual free IVP evaluation followed by the literal kick.
Its full two-coordinate twist mismatch is bijective. -/
theorem exists_bijective_atomic_monodromy (n : ℕ) {m ell u : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hu : 0 ≤ u) :
    ∃ P : AtomicState →ₗ[ℂ] AtomicState,
      (∀ x (U : ℝ → AtomicState),
          GlobalIVP.Solves (fun _ => (atomicFreeOperator m ell u).restrictScalars ℝ)
              (fun _ => 0) ell x U →
            P x = U ell) ∧
        Function.Bijective
          ((atomicKick ell).comp P - phase n ell • LinearMap.id :
            AtomicState →ₗ[ℂ] AtomicState) := by
  let A : ℝ → AtomicState →L[ℂ] AtomicState := fun _ => atomicFreeOperator m ell u
  let R := fun t => (A t).restrictScalars ℝ
  have hA : ∀ x, ContinuousOn (fun t => A t x) (Icc 0 ell) := fun _ => continuousOn_const
  have hR : ∀ x, ContinuousOn (fun t => R t x) (Icc 0 ell) := hA
  obtain ⟨P, hP⟩ :=
    GlobalIVP.exists_complex_linear_evolution hell.le A hA (t := ell) ⟨hell.le, le_rfl⟩
  let M : AtomicState →ₗ[ℂ] AtomicState :=
    (atomicKick ell).comp P - phase n ell • LinearMap.id
  have hker : ∀ x, M x = 0 → x = 0 := by
    intro x hx
    obtain ⟨U, hU, _⟩ :=
      GlobalIVP.exists_global_linear_ivp R (fun _ => 0) hell.le hR continuousOn_const x
    have ht : atomicKick ell (U ell) = phase n ell • U 0 := by
      rw [← hP x U hU, hU.1]
      exact sub_eq_zero.mp hx
    rw [← hU.1]
    exact atomic_return_kernel_zero n hm hell hu hU ht
  have hi : Function.Injective M := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]
  exact ⟨P, hP, hi, LinearMap.injective_iff_surjective.mp hi⟩

end C201.AppendixB.Cell
