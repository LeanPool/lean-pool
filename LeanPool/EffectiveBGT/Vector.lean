/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Coeff
public import LeanPool.EffectiveBGT.PowerTests

/-! # Vector in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable (h : L.Covered K A)

open Classical in
/-- An extending permutation for a local shift, defaulting to the identity outside its domain. -/
def action (g : G) : Equiv.Perm (Window L A) :=
  if hg : g ∈ L.power A 12 then (extend_shift h hg).choose else 1

open Classical in
theorem action_ext {g : G} (hg : g ∈ L.power A 12) : Extends g (action h g) := by
  rw [action, dite_eq_left hg]
  exact (extend_shift h hg).choose_spec

open Classical in
theorem action_mul {x y z : G} (hx : x ∈ L.power A 12)
    (hy : y ∈ L.power A 12) (hz : z ∈ L.power A 12) (m : L.mul x y z)
    {v : Window L A → ℝ} (sv : Supported 36 v) :
    shift (action h z) *ᵥ v = shift (action h x) *ᵥ shift (action h y) *ᵥ v := by
  rw [shift_compose]
  apply shift_agree
  intro i hi
  have si := sv i hi
  have p := pad h si (n := 60) (by decide) (by decide)
  have a := action_ext h hy i p
  exact Subtype.ext (L.assoc m a (action_ext h hz i p)
    (action_ext h hx _ (pad h (joined h hy si (by decide) a) (by decide) (by decide))))

open Classical in
theorem action_zero {v : Window L A → ℝ} (sv : Supported 36 v) :
    shift (action h L.e) *ᵥ v = v := by
  have e := action_ext h (identity_mem h 12 (by decide) (by decide))
  have a : shift (action h L.e) *ᵥ v = shift 1 *ᵥ v := by
    apply shift_agree
    intro i hi
    exact Subtype.ext (L.unique (e i (pad h (sv i hi) (by decide) (by decide))) (L.left _))
  rw [a]
  funext i
  simp [shift_apply, pull_end]

open Classical in
theorem wide_delta {g : G} (hg : g ∈ L.power A 4) {v : Window L A → ℝ} (sv : Supported 36 v) :
    Supported 40 (delta (action h g) v) := by
  intro i nz
  by_cases z : v i = 0
  · have a := sv ((action h g).symm i) (fun e => nz (by simp [delta, z, e]))
    have m := action_ext h (pad h hg (by decide) (by decide)) _ (pad h a (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at m
    exact joined h hg a (by decide) m
  exact pad h (sv i z) (by decide) (by decide)

open Classical in
/-- Transport the left difference across a probe. The right input
can already have been differenced once, hence the 40-fold domain. -/
theorem move_probe {g y : G} (hg : g ∈ L.power A 4) (hy : y ∈ L.power A 4)
    {v : Window L A → ℝ} (sv : Supported 40 v) :
    shift (action h y) *ᵥ shift (action h g) *ᵥ v =
      shift (action h (conjugate L y g)) *ᵥ shift (action h y) *ᵥ v := by
  have m := total_mul h hy hg (by decide)
  have p := joined h hy hg (by decide) m
  have a := total_mul h p (inverse_power h hy (by decide)) (by decide)
  have b : conjugate L y g ∈ L.power A 12 :=
    joined h p (inverse_power h hy (by decide)) (by decide) a
  have undo : L.mul (conjugate L y g) y (L.total y g) := by
    have r := total_mul h b hy (by decide)
    rwa [L.assoc a (L.leftInv y) r (L.right _)] at r
  rw [shift_compose, shift_compose]
  apply shift_agree
  intro i hi
  have si := sv i hi
  have e := action_ext h (pad h hg (by decide) (by decide))
  have f := action_ext h (pad h hy (by decide) (by decide))
  have si' := pad h si (n := 60) (by decide) (by decide)
  have u := e i si'
  have r := f i si'
  have q := total_mul h p si (by decide)
  have s := f _ (pad h (joined h hg si (by decide) u) (by decide) (by decide))
  have t := action_ext h b _ (pad h (joined h hy si (by decide) r) (by decide) (by decide))
  exact Subtype.ext ((L.assoc m u q s).symm.trans (L.assoc undo r q t))

namespace Model
variable (M : Model L A K)
open Classical in
/-- The pair of a test shift and a vector used to index a coefficient. -/
abbrev Index := ↥(M.toTests.ball 1) × (Window L A → ℝ)

open Classical in
/-- The normalized matrix coefficient of the displacement tested against a shifted projected
vector. -/
def coeff (g : G) (i : M.Index) : ℝ :=
  let v := M.P *ᵥ i.2
  (v ⬝ᵥ (shift (action h i.1.val) *ᵥ delta (action h g) v)) / normSq i.2

open Classical in
/-- The coefficients for both the original element and its inverse. -/
def vector (g : G) (i : Bool × M.Index) : ℝ :=
  M.coeff h (if i.1 then g else L.inv g) i.2

open Classical in
/-- The supremum of the absolute test coefficients, with zero included. -/
def length (g : G) : ℝ :=
  sSup (Set.range (fun i => |M.vector h g i|) ∪ {0})

open Classical in
theorem delta_bound {g : G} (hg : g ∈ L.power A 12) (x : Window L A → ℝ) :
    normSq (delta (action h g) (M.P *ᵥ x)) ≤ (M.q g * scale K) ^ 2 * normSq x := by
  rw [← M.formula]
  exact op_delta.mp (gauge_bound (action_ext h hg)) x

open Classical in
theorem coeff_bound {g : G} (hg : g ∈ L.power A 12) (i : M.Index) :
    |M.coeff h g i| ≤ M.q g * scale K := by
  let v := M.P *ᵥ i.2
  let w := shift (action h i.1.val) *ᵥ delta (action h g) v
  have bd : normSq w ≤ (M.q g * scale K) ^ 2 * normSq i.2 :=
    (shift_norm _ _).le.trans (M.delta_bound h hg i.2)
  have p := normalized_dot zero_le_one (mul_nonneg (M.nonneg g) (scale_pos K).le)
    (normSq_nonneg i.2) (normSq_nonneg i.2) (M.contract i.2) bd
  rwa [one_mul, show (normSq i.2 + normSq i.2) / 2 = normSq i.2 by ring] at p

open Classical in
theorem length_le {g : G} {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ i, |M.vector h g i| ≤ c) : M.length h g ≤ c := by
  refine csSup_le ⟨0, Or.inr rfl⟩ ?_
  rintro _ (⟨i, rfl⟩|rfl)
  · exact bd i
  exact hc

open Classical in
theorem coord_bound {g : G} (hg : g ∈ L.power A 12) (i : Bool × M.Index) :
    |M.vector h g i| ≤ M.q g * scale K := by
  unfold vector
  split
  · exact M.coeff_bound h hg _
  simpa only [M.inv hg] using M.coeff_bound h (inverse_power h hg (by decide)) i.2

open Classical in
theorem length_bound {g : G} (hg : g ∈ L.power A 12) :
    M.length h g ≤ M.q g * scale K :=
  M.length_le h (mul_nonneg (M.nonneg _) (scale_pos K).le) (M.coord_bound h hg)

open Classical in
theorem length_bdd {g : G} (hg : g ∈ L.power A 12) :
    BddAbove (Set.range (fun i => |M.vector h g i|) ∪ {0}) := by
  refine ⟨M.q g * scale K,?_⟩
  rintro _ (⟨i, rfl⟩|rfl)
  · exact M.coord_bound h hg _
  exact mul_nonneg (M.nonneg _) (scale_pos K).le

open Classical in
theorem length_nn {g : G} (hg : g ∈ L.power A 12) : 0 ≤ M.length h g :=
  le_csSup (M.length_bdd h hg) (.inr rfl)

open Classical in
theorem coord_le {g : G} (hg : g ∈ L.power A 12) (i : Bool × M.Index) :
    |M.vector h g i| ≤ M.length h g :=
  le_csSup (M.length_bdd h hg) (.inl ⟨i, rfl⟩)

open Classical in
theorem coeff_le {g : G} (hg : g ∈ L.power A 12) (i : M.Index) :
    |M.coeff h g i| ≤ M.length h g := M.coord_le h hg (true, i)

open Classical in
theorem length_inv {g : G} (hg : g ∈ L.power A 12) :
    M.length h (L.inv g) = M.length h g := by
  have le (x : G) (hx : x ∈ L.power A 12) : M.length h (L.inv x) ≤ M.length h x := by
    apply M.length_le h (M.length_nn h hx)
    rintro ⟨b, i⟩
    have a := M.coord_le h hx (!b, i)
    cases b <;> simpa [vector, inverse_of_left (L.rightInv x)] using a
  have a := le (L.inv g) (inverse_power h hg (by decide))
  rw [inverse_of_left (L.rightInv _)] at a
  exact le_antisymm (le g hg) a

end Model
end BGT.Local.Paths
