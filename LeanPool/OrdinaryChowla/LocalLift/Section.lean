/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Data
public import LeanPool.OrdinaryChowla.LocalLift.Target
public import LeanPool.OrdinaryChowla.Transport.CoefficientMaps
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedReconstruction
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
import Mathlib.Tactic.Linarith

/-! # Lifting through the actual image of each layer

Each coefficient is lifted by a rational linear map chosen for its
own degree. These maps need not agree on intersections. Requiring a
homomorphic section, or surjectivity onto the entire ambient target,
would be unnecessarily strong.
-/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- Height bound for constructing sections of the projected layers. -/
def sectionHeight (p : ℝ) : ℝ := (((p + 2) ^ 4 + 3) ^ 7 + 2) ^ 4

/-- A section on the image with an extension to all coordinates. -/
theorem layer_section (a : Data D B π k p) (hp : 0 ≤ p) (i : Fin (s + 1)) :
    ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer (i.val + 1)) ∧
      (∀ x ∈ D.filtration.layer (i.val + 1), π (S (π x)) = π x) ∧
      ∀ j l, rationalLogHeight (D.basis.repr (S (B.basis j)) l) ≤ sectionHeight p := by
  let U := (D.filtration.layerIdeal (i.val + 1)).toLieSubalgebra
  let f := π.toLinearMap.comp U.incl.toLinearMap
  let b : Basis (Fin (finrank ℚ U)) ℚ U := D.layerBasis i
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa using a.source.1
  have hm : (Fintype.card (Fin e) : ℝ) ≤ p := by simpa using a.target.1
  have hn : (Fintype.card (Fin (finrank ℚ U)) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis U)).trans hd
  let q := (p + 2) ^ 4
  have hq : 0 ≤ q := by unfold q; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 4)
  have hcoord (j l) : rationalLogHeight (B.basis.repr (f (b l)) j) ≤ q :=
    linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp hd
      (fun i j => a.height j i) _ (a.source.2.2.2 i l) j
  obtain ⟨σ, hσ, hvals⟩ := exists_bounded_linear_image_section b B.basis f
    (one_le_ceil_exp q) (fun j l => rationalHeightLE_ceil_exp (hcoord j l))
  have hbound : (rationalKernelHeight (Fintype.card (Fin e)) ⌈Real.exp q⌉₊ : ℝ)
      ≤ Real.exp ((q + 3) ^ 7) := by
    rw [show q + 3 = q + 1 + 2 by ring]
    exact rationalKernelHeight_le_budget _ _ (by positivity)
      ((hm.trans hpq).trans (le_add_of_nonneg_right zero_le_one)) (ceil_exp_le_exp_add_one hq)
  have hr : p ≤ (q + 3) ^ 7 := by
    rw [show q + 3 = q + 1 + 2 by ring]
    exact (hpq.trans (le_add_of_nonneg_right zero_le_one)).trans
      (le_power_budget (by positivity) (by decide : 1 ≤ 7))
  refine ⟨U.incl.toLinearMap.comp σ, fun y => (σ y).property, ?_, ?_⟩
  · intro x hx
    exact DFunLike.congr_fun hσ (⟨x, hx⟩ : U)
  · intro j l
    exact linearMap_coordinate_logHeight b D.basis U.incl.toLinearMap (hp.trans hr) (hn.trans hr)
      (fun w z => (a.source.2.2.2 i w z).trans hr) (σ (B.basis j))
      (fun w => rationalLogHeight_le_of_height (hvals w j) hbound) l

/-- Sections landing in each filtration layer with controlled rational coordinates. -/
def Sections (D : RationalFilteredNilmanifold L s d) (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (S : ℕ → M →ₗ[ℚ] L) (p : ℝ) : Prop :=
  ∀ j,
    (∀ y, S j y ∈ D.filtration.layer j) ∧
    (∀ x ∈ D.filtration.layer j, π (S j (π x)) = π x) ∧
    ∀ i l, rationalLogHeight (D.basis.repr (S j (B.basis i)) l) ≤ p

theorem Data.sections (a : Data D B π k p) (hp : 0 ≤ p) :
    ∃ S : ℕ → M →ₗ[ℚ] L, Sections D B π S (sectionHeight p) := by
  classical
  suffices h : ∀ j, ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer j) ∧
      (∀ x ∈ D.filtration.layer j, π (S (π x)) = π x) ∧
      ∀ i l, rationalLogHeight (D.basis.repr (S (B.basis i)) l) ≤ sectionHeight p by
    choose S hS using h
    exact ⟨S, hS⟩
  intro j
  rcases j with _|j
  · have hzero : D.filtration.layer 0 = D.filtration.layer 1 := by
      have h := D.filtration.antitone (Nat.zero_le 1)
      rw [D.filtration.one_eq_top] at h ⊢
      exact top_unique h
    rw [hzero]
    exact layer_section a hp ⟨0, Nat.succ_pos _⟩
  by_cases hj : j ≤ s
  · exact layer_section a hp ⟨j, Nat.lt_succ_of_le hj⟩
  · refine ⟨0, fun y => Submodule.zero_mem _, ?_, ?_⟩
    · intro x hx
      have hm := D.filtration.antitone (show s + 1 ≤ j + 1 by omega) hx
      rw [D.filtration.terminal, Submodule.mem_bot] at hm
      rw [hm]; rfl
    · intro i l
      have hq : 0 ≤ sectionHeight p := by unfold sectionHeight; positivity
      have ht : ((1 : ℕ) : ℝ) ≤ Real.exp (sectionHeight p) := by
        rw [Nat.cast_one]
        exact Real.one_le_exp_iff.mpr hq
      simpa using rationalLogHeight_le_of_height (rationalHeightLE_zero
        (by decide : 1 ≤ 1)) ht

namespace Sections

open Transport (deg ByDegree Quality mapCap)
variable {S : ℕ → M →ₗ[ℚ] L} {q : ℝ}

theorem real (hs : Sections D B π S q) {j : ℕ}
    {x : ℝ ⊗[ℚ] L} (hx : x ∈ D.filtration.realification.layer j) :
    (S j).baseChange ℝ (realificationLieHom π x) ∈ D.filtration.realification.layer j ∧
      realificationLieHom π ((S j).baseChange ℝ (realificationLieHom π x)) =
        realificationLieHom π x := by
  obtain ⟨hy, hx', _⟩ := hs j
  let U := D.filtration.layer j
  let f := π.toLinearMap
  have hm : (⊤ : Submodule ℚ M) ≤ U.comap (S j) := fun y _ => hy y
  have h₁ := Submodule.baseChange_mono ℝ hm
  rw [Submodule.baseChange_top, realification_comap] at h₁
  refine ⟨h₁ (Submodule.mem_top : realificationLieHom π x ∈ ⊤), ?_⟩
  have he : U ≤ LinearMap.ker ((f.comp (S j)).comp f - f) :=
    fun y h => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx' y h))
  have he' := Submodule.baseChange_mono ℝ he
  rw [real_baseChange_ker, LinearMap.baseChange_sub,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp] at he'
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he' hx))

theorem lift (hs : Sections D B π S q) (a : Data D B π k p)
    {y : Transport.Orbit B.filtration.realification}
    (hy : y ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range) :
    ∃ x, Direct.projectOrbit D.filtration B.filtration π a.layers x = y ∧ ByDegree S y x := by
  rw [projection_range, mem_target] at hy
  let P := fun α (v : ℝ ⊗[ℚ] L) =>
    v = (S (deg α)).baseChange ℝ (coefficients y.log α)
  have haux (α) : ∃ v ∈ D.filtration.realification.layer (deg α),
      realificationLieHom π v = coefficients y.log α ∧ P α v := by
    obtain ⟨x, hx, hx'⟩ := hy α
    obtain ⟨hm, he⟩ := hs.real hx
    exact ⟨_, hm, he.trans hx', by unfold P; rw [hx']⟩
  obtain ⟨x, hx, hx'⟩ := lift_coefficients _ _ _ a.layers y
    (fun α v => realificationLieHom π v = coefficients y.log α → P α v)
    (fun α h => by unfold P; rw [← h, map_zero, map_zero])
    (fun α => by obtain ⟨v, hv, hv', hP⟩ := haux α; exact ⟨v, hv, hv', fun _ => hP⟩)
  refine ⟨x, hx, fun α => hx' α ?_⟩
  rw [← hx, Direct.projectOrbit_log, coefficients_map]
  rfl

theorem lift_pair (hs : Sections D B π S q) (a : Data D B π k p)
    {N : ℝ} (hN : 0 ≤ N) {A : ℕ}
    {u v : Transport.Orbit B.filtration.realification}
    (hu : u ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (hv : v ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (h : Quality B.filtration B.basis N A u v) :
    ∃ x y, Direct.projectOrbit D.filtration B.filtration π a.layers x = u ∧
      Direct.projectOrbit D.filtration B.filtration π a.layers y = v ∧
      Quality D.filtration D.basis N (mapCap s e d ⌈Real.exp q⌉₊ A) x y := by
  obtain ⟨x, hx, hx'⟩ := hs.lift a hu
  obtain ⟨y, hy, hy'⟩ := hs.lift a hv
  refine ⟨x, y, hx, hy, ?_⟩
  simpa only [Fintype.card_fin] using h.by_degree (f := D.basis) hN S
    (fun j _ i l => rationalHeightLE_ceil_exp ((hs j).2.2 i l)) hx' hy'

end Sections

end Chowla.LocalLift
