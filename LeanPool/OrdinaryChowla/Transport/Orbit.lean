/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Flag

/-! # Graded subgroups of one-variable polynomial trajectories -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

/-- One-variable vector polynomial over the rationals. -/
abbrev Poly (L : Type*) [LieRing L] [LieAlgebra ℚ L] := VectorPolynomial Unit ℚ L
/-- Exponent vector for the monomial of degree `n`. -/
def monoIndex (n : ℕ) : Unit →₀ ℕ := Finsupp.single () n
/-- Ordinary degree of a monomial in the single variable. -/
def deg (a : Unit →₀ ℕ) : ℕ := Finsupp.weight (fun _ : Unit => (1 : ℕ)) a

@[simp] theorem deg_monoIndex (n : ℕ) : deg (monoIndex n) = n := by
  simp [deg, monoIndex, Finsupp.weight_single]

@[simp] theorem monoIndex_deg (a : Unit →₀ ℕ) : monoIndex (deg a) = a := by
  apply Finsupp.ext
  intro i
  cases i
  simp [monoIndex, deg, Finsupp.weight_eq_sum]

/-- Polynomials whose coefficients lie in the specified submodules for their degrees. -/
def polySpace (W : ℕ → Submodule ℚ L) : Submodule ℚ (Poly L) where
  carrier := {p | ∀ α, coefficients p α ∈ W (deg α)}
  zero_mem' := by intro α; simp
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (W _).add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (W _).smul_mem c (hp α)

theorem polySpace_mono {U V : ℕ → Submodule ℚ L} (h : ∀ j, U j ≤ V j) :
    polySpace U ≤ polySpace V := fun _ hp a => h _ (hp a)

theorem mono_mem {W : ℕ → Submodule ℚ L} (a : Unit →₀ ℕ) {x : L}
    (hx : x ∈ W (deg a)) : monomial (R := ℚ) a x ∈ polySpace W := by
  intro b
  by_cases he : a = b
  · subst b
    simpa using hx
  · simp [he]

theorem poly_bracket {U V : ℕ → Submodule ℚ L}
    (h : ∀ i j : ℕ, ∀ x ∈ U i, ∀ y ∈ U j, ⁅x, y⁆ ∈ V (i + j))
    {p q : Poly L} (hp : p ∈ polySpace U) (hq : q ∈ polySpace U) :
    ⁅p, q⁆ ∈ polySpace V := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun α => monomial (R := ℚ) α (coefficients p α))
    (fun β => monomial (R := ℚ) β (coefficients q β))]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  rw [lie_monomial]
  apply mono_mem
  rw [show deg (a + b) = deg a + deg b from map_add _ _ _]
  exact h _ _ _ (hp a) _ (hq b)

namespace Target

variable (A : Target F)

/-- Subgroup of orbits whose logarithms satisfy the current flag constraints. -/
def flag (t k : ℕ) : Subgroup (Orbit F) where
  carrier := {g | g.log ∈ polySpace (A.cut t k)}
  one_mem' := (polySpace _).zero_mem
  inv_mem' := fun hg => (polySpace _).neg_mem hg
  mul_mem' := by
    intro a b ha hb
    let K : LieSubalgebra ℚ (Poly L) :=
      { polySpace (A.cut t k) with
          lie_mem' := fun hx hy => poly_bracket (U := A.cut t k) (V := A.cut t k)
            (fun _ _ _ hx _ hy => A.lie_next hx hy k) hx hy }
    exact lieBCH_mem K s (a := a.log) (b := b.log) ha hb

theorem mem_flag {g : Orbit F} {t k : ℕ} :
    g ∈ A.flag t k ↔ ∀ a, coefficients g.log a ∈ A.cut t k (deg a) := Iff.rfl

theorem flag_start : A.flag 1 2 = ⊤ := by
  refine top_unique fun g _ => ?_
  rw [A.mem_flag, A.start]
  exact (F.adapted_iff_coefficients _ _).mp g.adapted

theorem flag_transition (t : ℕ) : A.flag t 0 = A.flag (t + 1) (t + 2) := by
  ext g
  rw [A.mem_flag, A.mem_flag, A.transition]

/-- Orbit subgroup at the terminal flag. -/
def group : Subgroup (Orbit F) := A.flag s 0

theorem mem_group {g : Orbit F} : g ∈ A.group ↔ ∀ a, coefficients g.log a ∈ A.space (deg a) := by
  rw [group, A.mem_flag, A.finish]

theorem group_le (t k : ℕ) : A.group ≤ A.flag t k :=
  fun _ h => A.mem_flag.mpr fun a => A.sub _ _ _ (A.mem_group.mp h a)

theorem flag_down (t k : ℕ) : A.flag t k ≤ A.flag t (k + 1) :=
  fun _ h => A.mem_flag.mpr fun a => A.down _ _ _ (A.mem_flag.mp h a)

theorem flag_bch (hs : 1 ≤ s) {t k : ℕ} {g h : Orbit F}
    (hg : g ∈ A.flag t (k + 1)) (hh : h ∈ A.flag t (k + 1)) :
    (g * h).log - (g.log + h.log) ∈ polySpace (A.cut t k) :=
  lieBCH_sub_add_mem_submodule hs (polySpace (A.cut t (k + 1))) _
    (polySpace_mono (A.down t k))
    (fun _ hp _ hq => poly_bracket (fun _ _ _ hx _ hy => A.lie_next hx hy k) hp hq)
    g.log h.log hg hh

theorem flag_kernel {t k : ℕ} {g : Orbit F} (hg : g ∈ A.flag t (k + 1)) :
    g ∈ A.flag t k ↔ coefficients g.log (monoIndex k) ∈ A.cut t k k := by
  constructor
  · exact fun h => by simpa using A.mem_flag.mp h (monoIndex k)
  intro h
  apply A.mem_flag.mpr
  intro a
  by_cases he : deg a = k
  · have haa : monoIndex k = a := by rw [← he, monoIndex_deg]
    rw [haa] at h
    rw [he]
    exact h
  rw [A.same he t]
  exact A.mem_flag.mp hg a

end Target
end Chowla.Transport
