/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.EuclideanIntegralLattices
public import Mathlib.Algebra.Ring.Int.Parity

/-! # Integral Conformal Decomposition -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie

open scoped BigOperators Matrix

section ConformalVectors

variable {E : Type*}

/-- Coordinatewise sign compatibility, allowing zero coordinates. -/
def Conformal (y x : E → ℤ) : Prop :=
  ∀ e, (0 < y e → 0 < x e) ∧ (y e < 0 → x e < 0)

/-- Each nonzero coefficient lies in the set of signed units. -/
def UnitCoefficients (y : E → ℤ) : Prop :=
  ∀ e, y e = -1 ∨ y e = 0 ∨ y e = 1

theorem conformal_sub (x y : E → ℤ) (hy : UnitCoefficients y)
    (hc : Conformal y x) : Conformal (x - y) x := by
  intro e
  obtain ⟨hp, hn⟩ := hc e
  change (0 < x e - y e → 0 < x e) ∧ (x e - y e < 0 → x e < 0)
  rcases hy e with h | h | h <;> omega

theorem conformal_trans {x y z : E → ℤ}
    (hzy : Conformal z y) (hyx : Conformal y x) : Conformal z x := by
  intro e
  exact ⟨fun h => (hyx e).1 ((hzy e).1 h), fun h => (hyx e).2 ((hzy e).2 h)⟩

theorem conformal_natAbs_sub (x y : E → ℤ) (hy : UnitCoefficients y)
    (hc : Conformal y x) (e : E) :
    (x e - y e).natAbs + (y e).natAbs = (x e).natAbs := by
  obtain ⟨hp, hn⟩ := hc e
  rcases hy e with h | h | h <;> omega

end ConformalVectors
section ConformalDecomposition

variable {E : Type*} [Fintype E]

private def l1Mass (x : E → ℤ) : ℕ := ∑ e, (x e).natAbs

private theorem l1Mass_pos (x : E → ℤ) (hx : x ≠ 0) : 0 < l1Mass x := by
  classical
  have hex : ∃ e, x e ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨e, he⟩ := hex
  have hp : 0 < (x e).natAbs := by omega
  have hle : (x e).natAbs ≤ l1Mass x := by
    unfold l1Mass
    exact Finset.single_le_sum (fun b _ => Nat.zero_le (x b).natAbs) (Finset.mem_univ e)
  omega

private theorem l1Mass_sub_lt (x y : E → ℤ) (hy : UnitCoefficients y)
    (hc : Conformal y x) (hn : y ≠ 0) : l1Mass (x - y) < l1Mass x := by
  have hp := l1Mass_pos y hn
  have he : l1Mass (x - y) + l1Mass y = l1Mass x := by
    unfold l1Mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact conformal_natAbs_sub x y hy hc e
  omega

omit [Fintype E] in
theorem conformal_decomposition [Finite E] (L : Submodule ℤ (E → ℤ))
    (P : (E → ℤ) → Prop)
    (hex : ∀ x ∈ L, x ≠ 0 → ∃ y ∈ L, P y ∧ y ≠ 0 ∧
      UnitCoefficients y ∧ Conformal y x)
    (x : E → ℤ) (hx : x ∈ L) :
    ∃ ys : List (E → ℤ), ys.sum = x ∧
      ∀ y ∈ ys, y ∈ L ∧ P y ∧ Conformal y x := by
  classical
  let := Fintype.ofFinite E
  let Q := fun n : ℕ => ∀ z ∈ L, l1Mass z = n →
    ∃ ys : List (E → ℤ), ys.sum = z ∧
      ∀ y ∈ ys, y ∈ L ∧ P y ∧ Conformal y z
  have hall : ∀ n, Q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hz hn
      by_cases hzero : z = 0
      · subst z
        exact ⟨[], rfl, by simp⟩
      obtain ⟨y, hy, hP, hny, hu, hc⟩ := hex z hz hzero
      have hlt := l1Mass_sub_lt z y hu hc hny
      rw [hn] at hlt
      obtain ⟨ys, hs, hys⟩ := ih _ hlt (z - y) (L.sub_mem hz hy) rfl
      refine ⟨y :: ys, ?_, ?_⟩
      · rw [List.sum_cons, hs]
        abel
      · intro w hw
        rcases List.mem_cons.mp hw with he | he
        · subst w
          exact ⟨hy, hP, hc⟩
        · obtain ⟨hwL, hwP, hwc⟩ := hys w he
          exact ⟨hwL, hwP, conformal_trans hwc (conformal_sub z y hu hc)⟩
  exact hall _ x hx rfl

end ConformalDecomposition
section ConformalCircuitReduction

variable {E : Type*}

theorem conformal_support_subset {x y : E → ℤ}
    (hc : Conformal y x) (e : E) (he : y e ≠ 0) : x e ≠ 0 := by
  obtain ⟨hp, hn⟩ := hc e
  intro hz
  rcases lt_or_gt_of_ne he with h | h
  · have := hn h
    omega
  · have := hp h
    omega

theorem unit_sub_multiple_conformal (x y : E → ℤ) (k : ℤ)
    (hk : 0 ≤ k) (hu : UnitCoefficients y)
    (hb : ∀ e, y e ≠ 0 → k ≤ |x e|) :
    Conformal (x - k • y) x := by
  intro e
  change (0 < x e - k * y e → 0 < x e) ∧
    (x e - k * y e < 0 → x e < 0)
  by_cases hz : y e = 0
  · simp [hz]
  have h := hb e hz
  rcases hu e with hy | hy | hy
  · rw [hy, mul_neg_one]
    by_cases hx : 0 ≤ x e
    · rw [abs_of_nonneg hx] at h
      omega
    · rw [abs_of_neg (lt_of_not_ge hx)] at h
      omega
  · exact (hz hy).elim
  · rw [hy, mul_one]
    by_cases hx : 0 ≤ x e
    · rw [abs_of_nonneg hx] at h
      omega
    · rw [abs_of_neg (lt_of_not_ge hx)] at h
      omega

theorem unitCoefficients_neg (y : E → ℤ)
    (hy : UnitCoefficients y) : UnitCoefficients (-y) := by
  intro e
  change -y e = -1 ∨ -y e = 0 ∨ -y e = 1
  rcases hy e with h | h | h <;> omega

end ConformalCircuitReduction

section FiniteSupport

variable {E : Type*} [Fintype E]

/-- The finite set of coordinates where an integral vector is nonzero. -/
def integralSupport (x : E → ℤ) : Finset E :=
  Finset.univ.filter (fun e => x e ≠ 0)

theorem mem_integralSupport (x : E → ℤ) (e : E) :
    e ∈ integralSupport x ↔ x e ≠ 0 := by
  simp [integralSupport]

/-- The finite integral support represents the ordinary function support. -/
theorem coe_integralSupport (x : E → ℤ) :
    (↑(integralSupport x) : Set E) = Function.support x := by
  ext e
  simp [integralSupport, Function.mem_support]

theorem conformal_integralSupport_subset {x y : E → ℤ}
    (h : Conformal y x) : integralSupport y ⊆ integralSupport x := by
  intro e he
  exact (mem_integralSupport x e).mpr
    (conformal_support_subset h e ((mem_integralSupport y e).mp he))

end FiniteSupport

end Theorie
