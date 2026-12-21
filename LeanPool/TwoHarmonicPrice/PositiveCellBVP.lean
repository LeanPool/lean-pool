/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.RingTheory.Finiteness.Prod

public import LeanPool.TwoHarmonicPrice.GlobalComplexEvolution
public import LeanPool.TwoHarmonicPrice.TwistedCellEnergy
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The two-coordinate twisted boundary problem on the positive-density cell -/

@[expose] public section

noncomputable section

open Set

namespace C201.AppendixB.TwistedCell

/-- Pairs the complex scalar solution with its complex momentum. -/
abbrev State :=
  ℂ × ℂ

/-- The homogeneous coefficient acts on the literal scalar and momentum. -/
def operator (m b : ℝ) (c : ℝ → ℝ) (t : ℝ) : State →L[ℂ] State :=
  ((1 / m : ℝ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((-b / m : ℝ) • ContinuousLinearMap.snd ℂ ℂ ℂ + c t • ContinuousLinearMap.fst ℂ ℂ ℂ)

@[simp]
theorem operator_apply (m b : ℝ) (c : ℝ → ℝ) (t : ℝ) (x : State) :
    operator m b c t x = ((1 / m : ℝ) • x.2, (-b / m : ℝ) • x.2 + c t • x.1) :=
  rfl

private theorem components {m b L : ℝ} {c : ℝ → ℝ} {g : ℝ → ℂ} {x : State} {u : ℝ → State}
    (hu :
      GlobalIVP.Solves (fun s ↦ (operator m b c s).restrictScalars ℝ) (fun s ↦ (0, -g s)) L x
        u) :
    CellEnergy.Solves m b c g L (fun t ↦ (u t).1) (fun t ↦ (u t).2) := by
  constructor
  · intro t ht
    have hd := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t (hu.2 t ht)
    simpa [Function.comp_def] using hd
  · intro t ht
    have hd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t (hu.2 t ht)
    simpa [Function.comp_def, sub_eq_add_neg] using hd

private theorem homogeneous_components {m b L : ℝ} {c : ℝ → ℝ} {x : State} {u : ℝ → State}
    (hu : GlobalIVP.Solves (fun s ↦ (operator m b c s).restrictScalars ℝ) (fun _ ↦ 0) L x u) :
    CellEnergy.Solves m b c (fun _ ↦ 0) L (fun t ↦ (u t).1) (fun t ↦ (u t).2) := by
  apply components (x := x)
  simpa only [neg_zero, show ((0 : ℂ), (0 : ℂ)) = (0 : State) from rfl] using hu

/-- The endpoint mismatch is invertible for the actual positive-potential
homogeneous ODE. The map P is characterized by native IVP evaluations. -/
theorem exists_bijective_twist_mismatch {m b L : ℝ} {c : ℝ → ℝ} {k : ℂ} (hm : 0 < m)
    (hL : 0 < L) (hc : ContinuousOn c (Icc 0 L)) (hcpos : ∀ t ∈ Icc 0 L, 0 < c t)
    (hk : Complex.normSq k = 1) :
    ∃ P : State →ₗ[ℂ] State,
      (∀ x (u : ℝ → State),
          GlobalIVP.Solves (fun t ↦ (operator m b c t).restrictScalars ℝ) (fun _ ↦ 0) L x u →
            P x = u L) ∧
        Function.Bijective (P - k • LinearMap.id : State →ₗ[ℂ] State) := by
  let A := operator m b c
  let R := fun t ↦ (A t).restrictScalars ℝ
  have hA (x : State) : ContinuousOn (fun t ↦ A t x) (Icc 0 L) := by
    change ContinuousOn (fun t ↦ ((1 / m : ℝ) • x.2, (-b / m : ℝ) • x.2 + c t • x.1)) _
    fun_prop
  have hR (x : State) : ContinuousOn (fun t ↦ R t x) (Icc 0 L) := hA x
  obtain ⟨P, hP⟩ :=
    GlobalIVP.exists_complex_linear_evolution hL.le A hA (t := L) ⟨hL.le, le_rfl⟩
  let M : State →ₗ[ℂ] State := P - k • LinearMap.id
  have hker (x : State) (hx : M x = 0) : x = 0 := by
    obtain ⟨u, hu, _⟩ :=
      GlobalIVP.exists_global_linear_ivp R (fun _ ↦ 0) hL.le hR continuousOn_const x
    change P x - k • x = 0 at hx
    have htw : u L = k • u 0 := by rw [← hP x u hu, hu.1]; exact sub_eq_zero.mp hx
    have hf : (u L).1 = k * (u 0).1 := congrArg Prod.fst htw
    have hp : (u L).2 = k * (u 0).2 := congrArg Prod.snd htw
    have hz :=
      CellEnergy.homogeneous_eq_zero hm hL hcpos (homogeneous_components hu) hk hf hp 0
        ⟨le_rfl, hL.le⟩
    rw [← hu.1]
    exact Prod.ext hz.1 hz.2
  have hM : Function.Injective M := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]
  exact ⟨P, hP, hM, LinearMap.injective_iff_surjective.mp hM⟩

/-- Every continuous forcing has a solution satisfying both literal twisted
endpoint equations. The initial state is found by finite-dimensional inversion. -/
theorem exists_twisted_solution {m b L : ℝ} {c : ℝ → ℝ} {g : ℝ → ℂ} {k : ℂ} (hm : 0 < m)
    (hL : 0 < L) (hc : ContinuousOn c (Icc 0 L)) (hcpos : ∀ t ∈ Icc 0 L, 0 < c t)
    (hg : ContinuousOn g (Icc 0 L)) (hk : Complex.normSq k = 1) :
    ∃ f p : ℝ → ℂ, CellEnergy.Solves m b c g L f p ∧ f L = k * f 0 ∧ p L = k * p 0 := by
  let R := fun t ↦ (operator m b c t).restrictScalars ℝ
  let B := fun t ↦ ((0, -g t) : State)
  have hR (x : State) : ContinuousOn (fun t ↦ R t x) (Icc 0 L) := by
    change ContinuousOn (fun t ↦ ((1 / m : ℝ) • x.2, (-b / m : ℝ) • x.2 + c t • x.1)) _
    fun_prop
  have hB : ContinuousOn B (Icc 0 L) := continuousOn_const.prodMk hg.neg
  obtain ⟨P, hP, hM⟩ := exists_bijective_twist_mismatch (b := b) hm hL hc hcpos hk
  obtain ⟨w, hw, _⟩ := GlobalIVP.exists_global_linear_ivp R B hL.le hR hB 0
  obtain ⟨x, hx⟩ := hM.2 (-(w L))
  change P x - k • x = -(w L) at hx
  obtain ⟨u, hu, _⟩ := GlobalIVP.exists_global_linear_ivp R B hL.le hR hB x
  obtain ⟨v, hv, _⟩ :=
    GlobalIVP.exists_global_linear_ivp R (fun _ ↦ 0) hL.le hR continuousOn_const x
  have ha :=
    GlobalIVP.global_linear_ivp_affine R B hR hu hw hv (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩)
  change u L = w L + v L at ha
  have htw : u L = k • u 0 := by
    rw [ha, ← hP x v hv, hu.1, sub_eq_iff_eq_add.mp hx]
    abel
  exact
    ⟨fun t ↦ (u t).1, fun t ↦ (u t).2, components hu, congrArg Prod.fst htw,
      congrArg Prod.snd htw⟩

/-- Uniqueness covers every solution of the same forced twisted momentum system. -/
theorem twisted_solution_unique {m b L : ℝ} {c : ℝ → ℝ} {g f p f' p' : ℝ → ℂ} {k : ℂ}
    (hm : 0 < m) (hL : 0 < L) (hcpos : ∀ t ∈ Icc 0 L, 0 < c t) (hk : Complex.normSq k = 1)
    (h : CellEnergy.Solves m b c g L f p) (h' : CellEnergy.Solves m b c g L f' p')
    (hf : f L = k * f 0) (hp : p L = k * p 0) (hf' : f' L = k * f' 0)
    (hp' : p' L = k * p' 0) : EqOn f f' (Icc 0 L) ∧ EqOn p p' (Icc 0 L) := by
  have hd : CellEnergy.Solves m b c (fun _ ↦ 0) L (fun t ↦ f t - f' t) (fun t ↦ p t - p' t) := by
    constructor
    · intro t ht
      simpa only [smul_sub] using (h.1 t ht).fun_sub (h'.1 t ht)
    · intro t ht
      have he := (h.2 t ht).fun_sub (h'.2 t ht)
      rw [show
          ((-b / m : ℝ) • p t + c t • f t - g t) - ((-b / m : ℝ) • p' t + c t • f' t - g t) =
            (-b / m : ℝ) • (p t - p' t) + c t • (f t - f' t) - 0
          by simp only [smul_sub]; abel] at he
      exact he
  have hft : f L - f' L = k * (f 0 - f' 0) := by rw [hf, hf', mul_sub]
  have hpt : p L - p' L = k * (p 0 - p' 0) := by rw [hp, hp', mul_sub]
  have hz := CellEnergy.homogeneous_eq_zero hm hL hcpos hd hk hft hpt
  exact ⟨fun t ht ↦ sub_eq_zero.mp (hz t ht).1, fun t ht ↦ sub_eq_zero.mp (hz t ht).2⟩

/-- The positive-density mode equation with its actual harmonic forcing and unit
phase. Both endpoint equations and uniqueness hold for every solution. -/
theorem exists_unique_physical_twisted_cell {m b L eps : ℝ} (n : ℤ) (rho : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (heps : 0 ≤ eps) (hρ : ContinuousOn rho (Icc 0 L))
    (hρpos : ∀ t ∈ Icc 0 L, 0 < rho t) :
    ∃ f p : ℝ → ℂ,
      CellEnergy.Solves m b (fun t ↦ rho t + eps * (n : ℝ) ^ 2)
          (fun t ↦ rho t • CellEnergy.phase n t) L f p ∧
        f L = CellEnergy.phase n L * f 0 ∧
          p L = CellEnergy.phase n L * p 0 ∧
            ∀ f' p' : ℝ → ℂ,
              CellEnergy.Solves m b (fun t ↦ rho t + eps * (n : ℝ) ^ 2)
                  (fun t ↦ rho t • CellEnergy.phase n t) L f' p' →
                f' L = CellEnergy.phase n L * f' 0 →
                  p' L = CellEnergy.phase n L * p' 0 →
                    EqOn f' f (Icc 0 L) ∧ EqOn p' p (Icc 0 L) := by
  let c := fun t ↦ rho t + eps * (n : ℝ) ^ 2
  let g := fun t ↦ rho t • CellEnergy.phase n t
  have hc : ContinuousOn c (Icc 0 L) := hρ.add continuousOn_const
  have hcpos (t : ℝ) (ht : t ∈ Icc 0 L) : 0 < c t :=
    add_pos_of_pos_of_nonneg (hρpos t ht) (mul_nonneg heps (sq_nonneg _))
  have hg : ContinuousOn g (Icc 0 L) := by
    apply hρ.smul
    unfold CellEnergy.phase
    fun_prop
  obtain ⟨f, p, h, hf, hp⟩ :=
    exists_twisted_solution (b := b) hm hL hc hcpos hg (CellEnergy.phase_normSq n L)
  exact
    ⟨f, p, h, hf, hp, fun _ _ h' hf' hp' ↦
      twisted_solution_unique hm hL hcpos (CellEnergy.phase_normSq n L) h' h hf' hp' hf hp⟩

end C201.AppendixB.TwistedCell
