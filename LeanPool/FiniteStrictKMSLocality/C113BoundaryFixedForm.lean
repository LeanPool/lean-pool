/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Analysis.Complex.Basic

/-! Fixed vectors of the thermal reversal at a boundary. -/

@[expose] public section

namespace C113

/-- A conjugate-linear involution that preserves a complex subspace admits a fixed
vector with all its specified modal coordinates nonzero if no modal coordinate
vanishes identically on the subspace. -/
theorem exists_fixed_all_modes {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [Finite ι] (W : Submodule ℂ V) (J : V →ₗ[ℝ] V)
    (J_sq : Function.Involutive J) (J_I : ∀ x, J (Complex.I • x) = -Complex.I • J x)
    (J_preserves : ∀ x ∈ W, J x ∈ W) (mode : ι → V →ₗ[ℂ] ℂ)
    (witness : ∀ i, ∃ x ∈ W, mode i x ≠ 0) :
    ∃ x ∈ W, J x = x ∧ ∀ i, mode i x ≠ 0 := by
  let F : Submodule ℝ V := (W.restrictScalars ℝ) ⊓ LinearMap.ker (J - LinearMap.id)
  have hF (x : V) : x ∈ F ↔ x ∈ W ∧ J x = x := by
    simp [F, LinearMap.sub_apply, sub_eq_zero]
  have individual (i : ι) : ∃ x : F, mode i x ≠ 0 := by
    obtain ⟨a, ha, hmode⟩ := witness i
    have hJa := J_preserves a ha
    let u := a + J a
    let v := Complex.I • (a - J a)
    have hu : u ∈ F := (hF _).mpr ⟨W.add_mem ha hJa, by simp [u, J_sq a, add_comm]⟩
    have hv : v ∈ F := (hF _).mpr ⟨W.smul_mem _ (W.sub_mem ha hJa), by
      dsimp [v]
      rw [J_I, map_sub, J_sq a, neg_smul, ← smul_neg, neg_sub]⟩
    by_cases hzero : mode i u = 0
    · refine ⟨⟨v, hv⟩, fun hvz => hmode ?_⟩
      have hvz' : Complex.I * (mode i a - mode i (J a)) = 0 := by
        simpa [v] using hvz
      have hsub := (mul_eq_zero.mp hvz').resolve_left Complex.I_ne_zero
      have hadd : mode i a + mode i (J a) = 0 := by simpa [u] using hzero
      linear_combination (hadd + hsub) / 2
    · exact ⟨⟨u, hu⟩, hzero⟩
  let p (i : ι) : Submodule ℝ F :=
    LinearMap.ker (((mode i).restrictScalars ℝ).domRestrict F)
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i heq
    obtain ⟨x, hx⟩ := individual i
    have hxp : x ∈ p i := heq ▸ Submodule.mem_top
    have hzero : mode i x = 0 := hxp
    exact hx hzero
  obtain ⟨⟨x, hx⟩, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨x, (hF x).mp hx |>.1, (hF x).mp hx |>.2, h⟩

end C113
