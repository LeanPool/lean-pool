/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Rigidity.BarCount
public import LeanPool.KalaiD5.Rigidity.DehnCount
public import LeanPool.KalaiD5.Rigidity.LocalSignVertex
public import LeanPool.KalaiD5.Rigidity.VertexDeletion

/-!
# Triangulated three-polytopes carry no stress

* `dehn_alexandrov`: for a polytope `X` of dimension `3` and any apex choice, `S(B_X) = 0`.
* `PolytopeSet.ncard_twoSkeleton_of_finrank_eq_three`: `|B_X| + 6 = 3 f₀(X)`.
* `PolytopeSet.rowspace_twoSkeleton_of_finrank_eq_three`: the row form
  `Row(B_X) = Eq(V(X))`.

Proof of `dehn_alexandrov`: strong induction on `f₀(X)`, over all polytopes `X ⊆ E` of
dimension `3` and all apex choices. Given a stress `ω ≠ 0`, a vertex flat for `ω` yields a
counterexample with one vertex fewer (`PolytopeSet.exists_apexChoice_stressSpace_ne_bot_of_flat`,
the vertex-deletion lemma). Otherwise, with the labelling `c e = [0 < ω e]`, every vertex has at
least four changing corners (`PolytopeSet.four_le_ncard_changingCorners`, the local sign lemma), so
`∑ₓ κ(x) ≥ 4 f₀`, against `∑ₓ κ(x) + 8 ≤ 4 f₀`
(`PolytopeSet.finsum_changingCorners_add_eight_le`, the Dehn count lemma).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The triangulated two-skeleton of a 3-dimensional polytope, with any
apex choice, carries no nonzero stress. -/
theorem dehn_alexandrov {X : Set E} (hX : PolytopeSet X)
    (h3 : finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X) :
    stressSpace (twoSkeleton X a) = ⊥ := by
  classical
  -- Strong induction on the number of vertices, over all polytopes and apex choices.
  suffices H : ∀ n : ℕ, ∀ (X : Set E), PolytopeSet X → finrank ℝ (vectorSpan ℝ X) = 3 →
      (Set.extremePoints ℝ X).ncard = n → ∀ a : ApexChoice X, stressSpace (twoSkeleton X a) = ⊥ from
    H _ X hX h3 rfl a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX h3 hn a
  by_contra hne
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- (1) No vertex is flat for `ω`.
  have hnf : ∀ x ∈ Set.extremePoints ℝ X, ¬ ∃ C : Face X, C.rank = 3 ∧ x ∈ (C : Set E) ∧
      ∀ e : ↥(twoSkeleton X a), ω e ≠ 0 → x ∈ (e : Sym2 E) →
        ∀ z ∈ (e : Sym2 E), z ∈ (C : Set E) := by
    intro x hx hflat
    obtain ⟨h3', hcard, a', ha'⟩ :=
      hX.exists_apexChoice_stressSpace_ne_bot_of_flat h3 a hω hω0 hx hflat
    exact ha' (ih _ (by omega) _ (hX.polytopeSet_convexHull_diff_singleton x) h3' rfl a')
  -- (2) The labelling `c e = [0 < ω e]` on the bars.
  let c : Sym2 E → Bool := fun e ↦
    if he : e ∈ twoSkeleton X a then decide (0 < ω ⟨e, he⟩) else false
  have hc : ∀ e : ↥(twoSkeleton X a), ω e ≠ 0 → c e = decide (0 < ω e) := fun e _ ↦ by
    simp [c]
  let κ : E → ℕ := fun x ↦ {t : Finset E | t ∈ fanTriangles X a ∧ ∃ y z, y ≠ x ∧ z ≠ x ∧
    t = {x, y, z} ∧ c s(x, y) ≠ c s(x, z)}.ncard
  have h4 : ∀ x ∈ Set.extremePoints ℝ X, 4 ≤ κ x := fun x hx ↦
    hX.four_le_ncard_changingCorners h3 a hω hx (hnf x hx) c hc
  have hV := hX.extremePoints_finite
  have hlow : 4 * (Set.extremePoints ℝ X).ncard ≤ ∑ᶠ x ∈ Set.extremePoints ℝ X, κ x := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hV, Set.ncard_eq_toFinset_card _ hV, mul_comm,
      ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx ↦ h4 x (hV.mem_toFinset.1 hx)
  -- (3) The global count.
  have hup : (∑ᶠ x ∈ Set.extremePoints ℝ X, κ x) + 8 ≤ 4 * (Set.extremePoints ℝ X).ncard :=
    hX.finsum_changingCorners_add_eight_le h3 a c
  omega

namespace PolytopeSet

/-- **The bar count of a three-polytope**:
`|B_X| = 3 f₀(X) - 6`, stated as `|B_X| + 6 = 3 f₀(X)` to avoid natural-number subtraction. -/
theorem ncard_twoSkeleton_of_finrank_eq_three {X : Set E} (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X) :
    (twoSkeleton X a).ncard + 6 = 3 * (Set.extremePoints ℝ X).ncard := by
  have h1 := hX.ncard_twoSkeleton a
  have h2 := hX.edges_add_finsum_excess_twoFaces h3
  omega

/-- The vector span of the vertices of a polytope is its vector span. -/
private theorem vectorSpan_extremePoints {X : Set E} (hX : PolytopeSet X) :
    vectorSpan ℝ (Set.extremePoints ℝ X) = vectorSpan ℝ X := by
  conv_rhs => rw [← hX.convexHull_extremePoints]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

/-- **The row form of the Dehn–Alexandrov theorem**: for a polytope `X` of dimension `3` and any
apex choice, `Row(B_X) = Eq(V(X))`. The rows are equilibrium loads (`rowspace_le_eqLoads`), and the
dimensions agree: `dim Row(B_X) = |B_X| = 3 f₀ - 6 = dim Eq(V(X))` by `dehn_alexandrov`,
`finrank_stressSpace_add_finrank_rowspace`, `ncard_twoSkeleton_of_finrank_eq_three` and
`finrank_eqLoads_add_choose` with `k = 3`. -/
theorem rowspace_twoSkeleton_of_finrank_eq_three {X : Set E} (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X) :
    rowspace (twoSkeleton X a) = eqLoads (Set.extremePoints ℝ X) := by
  have hle : rowspace (twoSkeleton X a) ≤ eqLoads (Set.extremePoints ℝ X) :=
    rowspace_le_eqLoads fun e he z hz => mem_extremePoints_of_mem_twoSkeleton he hz
  have hnull := finrank_stressSpace_add_finrank_rowspace (hX.finite_twoSkeleton a)
  rw [dehn_alexandrov hX h3 a, finrank_bot] at hnull
  have hcount := hX.ncard_twoSkeleton_of_finrank_eq_three h3 a
  have heq := finrank_eqLoads_add_choose hX.extremePoints_finite
  rw [vectorSpan_extremePoints hX, h3] at heq
  have hchoose : (3 + 1).choose 2 = 6 := by decide
  rw [hchoose] at heq
  have hrank : finrank ℝ (eqLoads (Set.extremePoints ℝ X)) =
      finrank ℝ (rowspace (twoSkeleton X a)) := by
    omega
  have hne : X.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    rw [h, vectorSpan_empty, finrank_bot] at h3
    omega
  have h4 := hX.finrank_vectorSpan_add_one_le_ncard hne
  have : Module.Finite ℝ (eqLoads (Set.extremePoints ℝ X)) :=
    Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq hle hrank.symm

end PolytopeSet

end KalaiD5
