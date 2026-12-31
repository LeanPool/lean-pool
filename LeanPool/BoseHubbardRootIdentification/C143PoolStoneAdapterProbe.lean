/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars

/-! Stock TauCeti interfaces for the C143 Schrödinger group and the shifted inverse. -/

@[expose] public section

noncomputable section

open scoped LinearPMap
open TauCeti.Semigroups

namespace AbPhLean.C143Pool

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A stock strongly continuous unitary group with the prescribed Hamiltonian and domain. -/
structure StoneAdapter (A : H →ₗ.[ℂ] H) where
  /-- The group with the mathematical sign `e^(itA)`. -/
  group : StronglyContinuousGroup H
  /-- Every group element is unitary. -/
  isUnitary : group.IsUnitary
  /-- The natural generator has the literal domain and action of `i • A`. -/
  generator_eq : group.complexGenerator isUnitary = Complex.I • A

namespace StoneAdapter

variable {A : H →ₗ.[ℂ] H}

/-- Apply the stock unbounded Stone theorem to the given operator. -/
def ofSelfAdjoint [CompleteSpace H] (hA : IsSelfAdjoint A) : StoneAdapter A :=
  Classical.choice (by
    obtain ⟨U, hU, hgen⟩ := hA.exists_isUnitary_complexGenerator_eq_I_smul
    exact ⟨⟨U, hU, hgen⟩⟩)

/-- The physical group uses time `-t` in the stock Stone convention. -/
def schrodinger (s : StoneAdapter A) (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := s.group (-t)
  invFun := s.group t
  left_inv := s.group.map_apply_map_neg_apply t
  right_inv := s.group.map_neg_apply_map_apply t
  map_add' := (s.group (-t)).map_add
  map_smul' := s.isUnitary.map_smul (-t)
  norm_map' := s.isUnitary.norm_map (-t)

@[simp] theorem schrodinger_apply (s : StoneAdapter A) (t : ℝ) (x : H) :
    s.schrodinger t x = s.group (-t) x := rfl

theorem schrodinger_zero (s : StoneAdapter A) (x : H) : s.schrodinger 0 x = x := by
  simpa only [schrodinger_apply, neg_zero] using s.group.map_zero_apply x

theorem schrodinger_add (s : StoneAdapter A) (t u : ℝ) (x : H) :
    s.schrodinger (t + u) x = s.schrodinger t (s.schrodinger u x) := by
  simpa only [schrodinger_apply, neg_add] using s.group.map_add_apply (-t) (-u) x

theorem continuous_schrodinger_orbit (s : StoneAdapter A) (x : H) :
    Continuous (fun t : ℝ => s.schrodinger t x) := by
  simpa only [schrodinger_apply, Function.comp_def] using
    (s.group.continuous_orbit x).comp continuous_neg

private theorem realGenerator_eq (s : StoneAdapter A) :
    s.group.generator = (Complex.I • A).restrictScalars ℝ := by
  rw [← s.group.complexGenerator_restrictScalars s.isUnitary, s.generator_eq]

private theorem mem_group_domain (s : StoneAdapter A) (x : H) :
    x ∈ s.group.domain ↔ x ∈ A.domain := by
  rw [← s.group.generator_domain, s.realGenerator_eq,
    LinearPMap.mem_restrictScalars_domain, LinearPMap.smul_domain]

private theorem realGenerator_apply (s : StoneAdapter A) (x : A.domain)
    (hx : (x : H) ∈ s.group.generator.domain) :
    s.group.generator ⟨x, hx⟩ = Complex.I • A x := by
  have hxA : (x : H) ∈ (Complex.I • A).domain := x.property
  exact (LinearPMap.congr_fun_restrictScalars ℝ s.realGenerator_eq hx hxA).trans
    (LinearPMap.smul_apply Complex.I A _)

/-- The stock group is differentiable at every real time on the natural domain. -/
theorem hasDerivAt_group [CompleteSpace H] (s : StoneAdapter A) (x : A.domain) (t : ℝ) :
    HasDerivAt (fun u : ℝ => s.group u (x : H))
      (Complex.I • s.group t (A x)) t := by
  have hx := (s.mem_group_domain x).2 x.property
  have hxgen : (x : H) ∈ s.group.generator.domain := by
    rw [s.group.generator_domain]
    exact hx
  have h := s.group.hasDerivAt ⟨x, hx⟩ t
  change HasDerivAt (fun u : ℝ => s.group u (x : H))
    (s.group t (s.group.generator ⟨x, hxgen⟩)) t at h
  rwa [s.realGenerator_apply x hxgen, s.isUnitary.map_smul] at h

/-- Time reversal gives the physical sign without changing the domain. -/
theorem hasDerivAt_schrodinger [CompleteSpace H] (s : StoneAdapter A) (x : A.domain) (t : ℝ) :
    HasDerivAt (fun u : ℝ => s.schrodinger u (x : H))
      ((-Complex.I) • s.schrodinger t (A x)) t := by
  have h := s.hasDerivAt_group x (0 - t)
  simpa only [schrodinger_apply, zero_sub, neg_smul] using h.comp_const_sub 0 t

/-- The literal Hamiltonian domain is invariant under the stock group. -/
theorem group_mem_domain (s : StoneAdapter A) (x : A.domain) (t : ℝ) :
    s.group t (x : H) ∈ A.domain :=
  (s.mem_group_domain _).1 (s.group.map_mem_domain ⟨x, (s.mem_group_domain x).2 x.property⟩ t)

/-- The literal Hamiltonian commutes with the stock group on its own domain. -/
theorem group_commutes (s : StoneAdapter A) (x : A.domain) (t : ℝ) :
    A ⟨s.group t (x : H), s.group_mem_domain x t⟩ = s.group t (A x) := by
  let y : A.domain := ⟨s.group t (x : H), s.group_mem_domain x t⟩
  have hx := (s.mem_group_domain x).2 x.property
  have hxgen : (x : H) ∈ s.group.generator.domain := by
    rw [s.group.generator_domain]
    exact hx
  have hygen : (y : H) ∈ s.group.generator.domain := by
    rw [s.group.generator_domain]
    exact (s.mem_group_domain y).2 y.property
  have h := s.group.generator_map ⟨x, hx⟩ t
  change s.group.generator ⟨y, hygen⟩ = s.group t (s.group.generator ⟨x, hxgen⟩) at h
  rw [s.realGenerator_apply y hygen, s.realGenerator_apply x hxgen, s.isUnitary.map_smul] at h
  exact (smul_right_injective H Complex.I_ne_zero) h

end StoneAdapter

variable [CompleteSpace H] {A : H →ₗ.[ℂ] H}

/-- C143's sign convention for the bounded inverse of `A - i`. -/
def resolventI (A : H →ₗ.[ℂ] H) : H →L[ℂ] H := -A.resolvent Complex.I

theorem resolventI_mem_domain (hA : IsSelfAdjoint A) (y : H) : resolventI A y ∈ A.domain :=
  A.domain.neg_mem (LinearPMap.resolvent_mem_domain hA.I_mem_continuousResolventSet y)

theorem resolventI_norm_le_one (hA : IsSelfAdjoint A) : ‖resolventI A‖ ≤ 1 := by
  simpa only [resolventI, norm_neg, RCLike.im_eq_complex_im, Complex.I_im, abs_one, inv_one] using
    (hA.norm_resolvent_le (z := Complex.I) (by simp))

theorem resolventI_leftInverse (hA : IsSelfAdjoint A) (x : A.domain) :
    resolventI A (A x - Complex.I • (x : H)) = (x : H) := by
  have harg : A x - Complex.I • (x : H) = -(Complex.I • (x : H) - A x) := by abel
  change -A.resolvent Complex.I (A x - Complex.I • (x : H)) = (x : H)
  rw [harg, map_neg, neg_neg]
  exact LinearPMap.resolvent_smul_sub_apply hA.I_mem_continuousResolventSet x

theorem resolventI_rightInverse (hA : IsSelfAdjoint A) (y : H) :
    A ⟨resolventI A y, resolventI_mem_domain hA y⟩ - Complex.I • resolventI A y = y := by
  let z : A.domain :=
    ⟨A.resolvent Complex.I y, LinearPMap.resolvent_mem_domain hA.I_mem_continuousResolventSet y⟩
  change A (-z) - Complex.I • (-(z : H)) = y
  calc
    A (-z) - Complex.I • (-(z : H)) = Complex.I • (z : H) - A z := by
      rw [LinearPMap.map_neg A z, smul_neg]
      abel
    _ = y := LinearPMap.smul_sub_apply_resolvent hA.I_mem_continuousResolventSet y

end AbPhLean.C143Pool
