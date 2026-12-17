/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.QuotientModel
public import LeanPool.OrdinaryChowla.LocalLift.Target
import Mathlib.Tactic.Linarith

/-! # Geometry of the two smaller projections

Both children keep the same ambient target. Their projections need only
preserve the layers. For the quotient we also use surjectivity of the
map from the original source onto the quotient source.
-/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)

variable {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing V] [LieAlgebra ℚ V]
  {s d e n k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem native_t2 (E : RationalFilteredNilmanifold V s n) :
    let := moduleTopology ℝ (ℝ ⊗[ℚ] V)
    T2Space (ℝ ⊗[ℚ] V) := by
  intro _
  let f := (E.basis.baseChange ℝ).equivFun
  exact T2Space.of_injective_continuous f.injective
    (IsModuleTopology.continuous_of_linearMap f.toLinearMap)

theorem projection_comp (F : NilpotentLieFiltration L s)
    (A : NilpotentLieFiltration V s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ V) (ψ : V →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ A.layer j)
    (hψ : ∀ j, ∀ x ∈ A.layer j, ψ x ∈ G.layer j)
    (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ G.layer j)
    (he : ∀ x, ψ (φ x) = π x) :
    (projectOrbit A G ψ hψ).comp (projectOrbit F A φ hφ) = projectOrbit F G π hπ := by
  have h : ψ.toLinearMap.comp φ.toLinearMap = π.toLinearMap := LinearMap.ext he
  ext g : 1
  rw [MonoidHom.comp_apply]
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit A G ψ hψ (projectOrbit F A φ hφ g)).log = (projectOrbit F G π hπ g).log
  apply coefficients.injective
  ext i
  rw [Direct.projectOrbit_log, Direct.projectOrbit_log, Direct.projectOrbit_log,
    coefficients_map, coefficients_map, coefficients_map]
  change (ψ.toLinearMap.baseChange ℝ).comp (φ.toLinearMap.baseChange ℝ) (coefficients g.log i) =
    π.toLinearMap.baseChange ℝ (coefficients g.log i)
  rw [← LinearMap.baseChange_comp, h]

theorem restrict_layers (K : LieSubalgebra ℚ L) {E : RationalFilteredNilmanifold K s n}
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K) :
    ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j := by
  rw [hf]
  exact fun _ _ hx => hx

/-- Height bound after a change of coordinates. -/
def changeHeight (p : ℝ) : ℝ := ((p + 3) ^ 5 + 2) ^ 4

theorem changeHeight_ge (hp : 0 ≤ p) : p ≤ changeHeight p := by
  have ha := le_power_budget (by positivity : 0 ≤ p + 1) (by decide : 1 ≤ 5)
  rw [show p + 1 + 2=p + 3 by ring] at ha
  exact ((le_add_of_nonneg_right zero_le_one).trans ha).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 4))

theorem Data.restrict (h : Data D B π (k + 1) p)
    (hp : 0 ≤ p) (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0)
    (E : RationalFilteredNilmanifold K s n)
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ p) :
    Data E B (π.comp K.incl) k ((p + 2) ^ 4) := by
  have hp' := le_power_budget hp (by decide : 1 ≤ 4)
  refine ⟨hE.mono _ hp', h.target.mono _ hp', ?_, ?_, h.restrict_drop K hv hπ⟩
  · intro i j
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp
      (by rw [Fintype.card_fin]; exact h.source.1) (fun l t => h.height t l)
      (K.incl (E.basis j)) (he j) i
  · exact fun j x hx => h.layers j _ (restrict_layers K hf j x hx)

theorem quotient_layers (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    ∀ j, ∀ x ∈ D.filtration.layer j, lieQuotientMap I x ∈ E.filtration.layer j := by
  rw [hf]
  exact fun _ x hx => ⟨x, hx, rfl⟩

theorem quotient_surjective (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    Function.Surjective (projectOrbit D.filtration E.filtration (lieQuotientMap I)
      (quotient_layers I hf)) := by
  apply projection_surjective
  intro j
  rw [hf]
  rfl

theorem Data.quotient (h : Data D B π (k + 1) p)
    (hp : 0 ≤ p) (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0)
    {v : L} (hv : v ∈ I) (hne : v ≠ 0)
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p) :
    Data E B (lieQuotientDescend I π hI) k (changeHeight p) := by
  have hp' := changeHeight_ge hp
  refine ⟨hE.mono _ hp', h.target.mono _ hp', ?_, ?_, h.quotient_drop I hI hv hne⟩
  · obtain ⟨σ, hσ, hvals⟩ := exists_bounded_linear_section D.basis E.basis
      (lieQuotientMap I).toLinearMap (lieQuotientMap_surjective I) (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (he j i))
    have hb : (rationalSolveHeight (Fintype.card (Fin n)) ⌈Real.exp p⌉₊ : ℝ) ≤
        Real.exp ((p + 3) ^ 5) := by
      rw [show p + 3=p + 1 + 2 by ring]
      exact rationalSolveHeight_le_budget _ _ (by positivity)
        (by rw [Fintype.card_fin]; exact hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    have hq : p ≤ (p + 3) ^ 5 := by
      rw [show p + 3=p + 1 + 2 by ring]
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_power_budget (by positivity) (by decide : 1 ≤ 5))
    intro i j
    have eq : lieQuotientDescend I π hI (E.basis j) = π (σ (E.basis j)) :=
      congrArg (lieQuotientDescend I π hI) (hσ _).symm
    rw [eq]
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap (hp.trans hq)
      (by rw [Fintype.card_fin]; exact h.source.1.trans hq)
      (fun l t => (h.height t l).trans hq) (σ (E.basis j))
      (fun l => rationalLogHeight_le_of_height (hvals l j) hb) i
  · intro j x hx
    rw [hf] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact h.layers j y hy

end Chowla.LocalLift
