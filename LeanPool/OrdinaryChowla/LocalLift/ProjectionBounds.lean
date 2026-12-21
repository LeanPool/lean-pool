/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Section
public import LeanPool.OrdinaryChowla.LocalLift.Adjustment
public import LeanPool.OrdinaryChowla.LocalLift.Changes
public import LeanPool.OrdinaryChowla.Transport.UniformMaps

/-! # Bounds on the two corrections to a local factorization

We lift each discrepancy into the subgroup using a section for each
degree. Only the actual images of the layers are used. The factors
do not have to lie in any chosen coordinate complement.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)
open Transport (Quality ByDegree cap cap_upper)

/-- Polynomial growth bound with the same shift and exponent. -/
def power (C : ℕ) (u : ℝ) := (u + C) ^ C

lemma power_ge {C : ℕ} (hC : 2 ≤ C) {u : ℝ} (hu : 0 ≤ u) : u ≤ power C u := by
  have ht : (2 : ℝ) ≤ C := by exact_mod_cast hC
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u + C) (by omega : C ≠ 0))

lemma cap_ge {C : ℕ} (hC : 2 ≤ C) {u : ℝ} (hu : 0 ≤ u) {X : ℕ}
    (hx : (X : ℝ) ≤ Real.exp u) : X ≤ cap C u :=
  Nat.cast_le.mp (hx.trans ((Real.exp_le_exp.mpr (power_ge hC hu)).trans (Nat.le_ceil _)))

/-- Exponent in the uniform bound for maps of bounded degree. -/
def mapExponent (s : ℕ) : ℕ := Classical.choose (Quality.by_degree_uniform.{0, 0, 0, 0} s)
/-- Exponent in the uniform product bound. -/
def productExponent (s : ℕ) : ℕ := Classical.choose (Quality.product_uniform.{0} s)

lemma mapExponent_two (s : ℕ) : 2 ≤ mapExponent s :=
  (Classical.choose_spec (Quality.by_degree_uniform.{0, 0, 0, 0} s)).1

lemma productExponent_two (s : ℕ) : 2 ≤ productExponent s :=
  (Classical.choose_spec (Quality.product_uniform.{0} s)).1

/-- Height budget for applying a map. -/
def mapHeight (s : ℕ) (u : ℝ) := power (mapExponent s) u + 1

lemma mapHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ mapHeight s u :=
  (power_ge (mapExponent_two s) hu).trans (le_add_of_nonneg_right zero_le_one)

lemma sectionHeight_ge {u : ℝ} (hu : 0 ≤ u) : u ≤ sectionHeight u := by
  have h := le_power_budget hu (by decide : 1 ≤ 4)
  have h' := le_power_budget (by positivity : 0 ≤ (u + 2) ^ 4 + 1) (by decide : 1 ≤ 7)
  rw [show (u + 2) ^ 4 + 1 + 2=(u + 2) ^ 4 + 3 by ring] at h'
  exact ((h.trans (le_add_of_nonneg_right zero_le_one)).trans h').trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 4))

/-- Height budget for lifting along a section. -/
def liftHeight (s : ℕ) (u : ℝ) := mapHeight s (sectionHeight u)
/-- Bound after projecting the lift back to the target. -/
def pushedHeight (s : ℕ) (u : ℝ) := mapHeight s (liftHeight s u)
/-- Height allowance for multiplying by a correcting element. -/
def adjustHeight (s : ℕ) (u : ℝ) := power (productExponent s) (pushedHeight s u) + 1

lemma liftHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ liftHeight s u :=
  (sectionHeight_ge hu).trans (mapHeight_ge s (hu.trans (sectionHeight_ge hu)))

lemma pushedHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ pushedHeight s u :=
  (liftHeight_ge s hu).trans (mapHeight_ge s (hu.trans (liftHeight_ge s hu)))

lemma adjustHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ adjustHeight s u :=
  ((pushedHeight_ge s hu).trans (power_ge (productExponent_two s)
    (hu.trans (pushedHeight_ge s hu)))).trans (le_add_of_nonneg_right zero_le_one)

variable {L M V : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing V] [LieAlgebra ℚ V]
  {s d e n k X Y : ℕ} {u N : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {E : RationalFilteredNilmanifold V s n} {π : L →ₗ⁅ℚ⁆ M} {ι : V →ₗ⁅ℚ⁆ L}

theorem quality_project (hD : D.GeometryComplexityLE u) (hB : B.GeometryComplexityLE u)
    (he : ∀ i j, rationalLogHeight (B.basis.repr (π (D.basis i)) j) ≤ u)
    (hf : ∀ j, ∀ x ∈ D.filtration.layer j, π x ∈ B.filtration.layer j)
    (hN : 0 ≤ N) (hx : (X : ℝ) ≤ Real.exp u)
    {a r} (h : Quality D.filtration D.basis N X a r) :
    let f := projectOrbit D.filtration B.filtration π hf
    Quality B.filtration B.basis N (cap (mapExponent s) u) (f a) (f r) := by
  have hu := (Nat.cast_nonneg d).trans hD.1
  refine (Classical.choose_spec (Quality.by_degree_uniform.{0, 0, 0, 0} s)).2
    (F := D.filtration) (B := B.filtration) (e := D.basis) (f := B.basis) hN hu
      (by rw [Fintype.card_fin]; exact hD.1)
    (by rw [Fintype.card_fin]; exact hB.1) hx h (fun _ => π.toLinearMap)
    (fun _ _ => he) ?_ ?_
  all_goals
    intro α
    rw [Direct.projectOrbit_log, coefficients_map]
    rfl

theorem Data.quality_lift (A : Data D B π k u)
    (hN : 0 ≤ N) (hx : (X : ℝ) ≤ Real.exp u)
    {x y} (ha : x ∈ (projectOrbit D.filtration B.filtration π A.layers).range)
    (hb : y ∈ (projectOrbit D.filtration B.filtration π A.layers).range)
    (h : Quality B.filtration B.basis N X x y) :
    ∃ a r, projectOrbit D.filtration B.filtration π A.layers a = x ∧
      projectOrbit D.filtration B.filtration π A.layers r = y ∧
      Quality D.filtration D.basis N (cap (mapExponent s) (sectionHeight u)) a r := by
  have hu := (Nat.cast_nonneg d).trans A.source.1
  have he := sectionHeight_ge hu
  obtain ⟨S, hS⟩ := A.sections hu
  obtain ⟨a, h₁, h₁'⟩ := hS.lift A ha
  obtain ⟨r, h₂, h₂'⟩ := hS.lift A hb
  refine ⟨a, r, h₁, h₂, (Classical.choose_spec (Quality.by_degree_uniform.{0, 0, 0, 0} s)).2
    (F := B.filtration) (B := D.filtration) (e := B.basis) (f := D.basis)
    hN (hu.trans he) (by rw [Fintype.card_fin]; exact A.target.1.trans he)
    (by rw [Fintype.card_fin]; exact A.source.1.trans he)
    (hx.trans (Real.exp_le_exp.mpr he)) h S (fun j _ => (hS j).2.2) h₁' h₂'⟩

theorem quality_combine (hD : D.GeometryComplexityLE u) (hN : 0 < N)
    (hx : (X : ℝ) ≤ Real.exp u)
    {a r x y} (h : Quality D.filtration D.basis N X a r)
    (h' : Quality D.filtration D.basis N X x y) :
    Quality D.filtration D.basis N (cap (productExponent s) u) (a * x) (y⁻¹ * r) := by
  obtain ⟨hs, q, hq, hq', hr⟩ := h'
  exact (Classical.choose_spec (Quality.product_uniform.{0} s)).2 D hN hD hx
    ⟨h.1, q, hq, hq', hr.inv⟩ ⟨hs, h.2⟩

theorem Data.adjusts (A : Data D B π (k + 1) u) (A' : Data E B (π.comp ι) k u)
    (he : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ u)
    (hf : ∀ j, ∀ x ∈ E.filtration.layer j, ι x ∈ D.filtration.layer j)
    (hN : 0 < N) (hx : (X : ℝ) ≤ Real.exp u) (hy : (Y : ℝ) ≤ Real.exp u) :
    Adjusts (projectOrbit D.filtration B.filtration π A.layers)
      (projectOrbit E.filtration D.filtration ι hf)
      (Quality D.filtration D.basis N X) (Quality B.filtration B.basis N Y)
      (Quality D.filtration D.basis N (cap (productExponent s) (pushedHeight s u))) := by
  have hu := (Nat.cast_nonneg d).trans A.source.1
  have hl := liftHeight_ge s hu
  have hm := mapHeight_ge s (hu.trans hl)
  have hcomp := projection_comp E.filtration D.filtration B.filtration ι π hf
    A.layers A'.layers (fun _ => rfl)
  intro a r har x hx₀ y hy₀ hxy
  rw [hcomp] at hx₀ hy₀
  obtain ⟨b, c, hb, hc, hbc⟩ := A'.quality_lift hN.le hy hx₀ hy₀ hxy
  have h₁ := quality_project (A'.source.mono _ hl) (A.source.mono _ hl)
    (fun i j => (he i j).trans hl) hf hN.le
    (cap_upper (mapExponent s) (hu.trans (sectionHeight_ge hu))) hbc
  refine ⟨b, c, (DFunLike.congr_fun hcomp b).trans hb, (DFunLike.congr_fun hcomp c).trans hc, ?_⟩
  exact quality_combine (A.source.mono _ (hl.trans hm)) hN
    (cap_upper (mapExponent s) (hu.trans hl))
    (har.mono (cap_ge (mapExponent_two s) (hu.trans hl)
      (hx.trans (Real.exp_le_exp.mpr hl)))) h₁

end Chowla.LocalLift
