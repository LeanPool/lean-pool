/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FacetNormals
public import LeanPool.KalaiD5.Rigidity.FacetStar
public import LeanPool.KalaiD5.Rigidity.Velocity
public import LeanPool.KalaiD5.Rigidity.VertexStarRigid

/-!
# The induction step of Whiteley's rigidity theorem

`PolytopeSet.rowspace_twoSkeleton_of_vectorSpan_eq_top`: let `R` be a polytope that affinely
spans `E`, with `dim E = d + 1` and `d ≥ 3`, and `a` any apex choice on `R`. If
`Row(B_Q) = Eq(V(Q))` for every polytope `Q ⊆ E` of dimension `d` and every apex choice on `Q`,
then `Row(B_R) = Eq(V(R))`. The dimension is written `d + 1` here, to avoid natural subtraction.

Proof:
1. `Row(B_R) ≤ Eq(V(R))` is `rowspace_le_eqLoads`. For `≥`, by
   `eqLoads_le_rowspace_of_forall_velocity` it suffices that every velocity `u` annihilating the
   rows of `B_R` agrees on `V(R)` with a trivial motion.
2. *Vertex stars.* For a vertex `v`, `Eq(N[v]) ≤ Row(B_R)`
   (`PolytopeSet.eqLoads_vertexStar_le_rowspace`), so `exists_trivialMotion_of_velocity` gives a
   trivial motion `T_v` with `u = T_v + n` on `N[v]`. Here `n = 0`, because `N[v]` affinely spans
   `aff R = E` (`PolytopeSet.affineSpan_insert_setOf_isEdge`).
3. *Facets.* For a facet `F` with `W_F = ker ν`, the induction hypothesis with the induced apex
   choice and `B_F ⊆ B_R` (`twoSkeleton_restrict`) give a trivial motion `T_F` with
   `u - T_F ∈ ℝ ν` on `V(F)`, since `W_F^0 = ℝ ν`.
4. *Gluing.* Along an edge `[v, w]`, three facets through the edge with independent normals
   (`PolytopeSet.exists_three_facets_linearIndependent`) and
   `IsFaceOf.trivialMotion_sub_mem_span_of_vertexStar` show that `T_v - T_w` maps the affine span
   of each into its normal line, so `T_v = T_w` (`trivialMotion_eq_zero_of_three_hyperplanes`).
   The edge graph is connected (`PolytopeSet.reflTransGen_isEdge`), so one trivial motion `T`
   serves every vertex, and `u = T` on `V(R)`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A velocity annihilating the rows of `B` annihilates every load of `Row(B)`. -/
private theorem pairing_eq_zero_of_mem_rowspace {B : Set (Sym2 E)} {u : E → Dual ℝ E}
    (hu : ∀ e ∈ B, (barRow e).sum (fun y v => u y v) = 0) {f : E →₀ E} (hf : f ∈ rowspace B) :
    f.sum (fun y v => u y v) = 0 := by
  have hle : rowspace B ≤ LinearMap.ker (Finsupp.lsum ℝ u) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    simpa [Finsupp.lsum_apply] using hu e he
  simpa [Finsupp.lsum_apply] using hle hf

/-- The vertices of a polytope have the same vector span as the polytope. -/
private theorem vectorSpan_extremePoints_eq {X : Set E} (hX : PolytopeSet X) :
    vectorSpan ℝ (Set.extremePoints ℝ X) = vectorSpan ℝ X := by
  conv_rhs => rw [← hX.convexHull_extremePoints]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

namespace PolytopeSet

variable [FiniteDimensional ℝ E]

/-- Step (2) of the Whiteley induction-step lemma: if `R` affinely spans `E` and `u` annihilates
`Row(B_R)`, then on each vertex `v` and its neighbours `u` is a trivial motion `y ↦ β y + b`. The
induction hypothesis enters through `PolytopeSet.eqLoads_vertexStar_le_rowspace`. -/
private theorem exists_trivialMotion_vertexStar {R : Set E} (hR : PolytopeSet R) {d : ℕ}
    (hd : 3 ≤ d) (htop : vectorSpan ℝ R = ⊤) (hdim : finrank ℝ E = d + 1)
    (ih : ∀ Q : Set E, PolytopeSet Q → finrank ℝ (vectorSpan ℝ Q) = d →
      ∀ a : ApexChoice Q, rowspace (twoSkeleton Q a) = eqLoads (Set.extremePoints ℝ Q))
    (a : ApexChoice R) {u : E → Dual ℝ E}
    (hu : ∀ e ∈ twoSkeleton R a, (barRow e).sum (fun y v => u y v) = 0)
    {v : E} (hv : v ∈ Set.extremePoints ℝ R) :
    ∃ β : E →ₗ[ℝ] Dual ℝ E, (∀ y, β y y = 0) ∧ ∃ b : Dual ℝ E,
      ∀ y ∈ insert v {w | IsEdge R v w}, u y = β y + b := by
  have hRdim : finrank ℝ (vectorSpan ℝ R) = d + 1 := by rw [htop, finrank_top, hdim]
  have hle := hR.eqLoads_vertexStar_le_rowspace hd hRdim ih a hv
  have hfin : (insert v {w | IsEdge R v w}).Finite :=
    hR.extremePoints_finite.subset (insert_subset hv fun w hw => hw.mem_extremePoints_right)
  obtain ⟨β, hβ, b, n, hn, e⟩ := exists_trivialMotion_of_velocity hfin u
    fun f hf => pairing_eq_zero_of_mem_rowspace hu (hle hf)
  -- `N[v]` affinely spans `aff R = E`, so `n = 0`.
  have hspan : vectorSpan ℝ (insert v {w | IsEdge R v w}) = ⊤ := by
    rw [← direction_affineSpan, hR.affineSpan_insert_setOf_isEdge hv, direction_affineSpan, htop]
  refine ⟨β, hβ, b, fun y hy => ?_⟩
  have hny := hn y hy
  rw [hspan, Submodule.dualAnnihilator_top, Submodule.mem_bot] at hny
  rw [e y hy, hny, add_zero]

/-- Step (3) of the Whiteley induction-step lemma: for a facet `F` of `R` (a face of rank `d + 1`)
with `W_F = ker ν`, a velocity `u` annihilating `Row(B_R)` agrees modulo `ℝ ν` on `V(F)` with a
trivial motion. The induction hypothesis is applied to `F` with the induced apex choice. -/
private theorem exists_trivialMotion_facet {R : Set E} (hR : PolytopeSet R) {d : ℕ}
    (ih : ∀ Q : Set E, PolytopeSet Q → finrank ℝ (vectorSpan ℝ Q) = d →
      ∀ a : ApexChoice Q, rowspace (twoSkeleton Q a) = eqLoads (Set.extremePoints ℝ Q))
    (a : ApexChoice R) {u : E → Dual ℝ E}
    (hu : ∀ e ∈ twoSkeleton R a, (barRow e).sum (fun y v => u y v) = 0)
    (F : Face R) (hF : F.rank = d + 1) (hFne : (F : Set E).Nonempty) {ν : Dual ℝ E}
    (hν : vectorSpan ℝ (F : Set E) = LinearMap.ker ν) :
    ∃ β : E →ₗ[ℝ] Dual ℝ E, (∀ y, β y y = 0) ∧ ∃ b : Dual ℝ E,
      ∀ y ∈ Set.extremePoints ℝ (F : Set E), u y - (β y + b) ∈ Submodule.span ℝ {ν} := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hR
  have hFdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = d := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    omega
  -- `Eq(V(F)) = Row(B_F) ≤ Row(B_R)`.
  have hle : eqLoads (Set.extremePoints ℝ (F : Set E)) ≤ rowspace (twoSkeleton R a) := by
    rw [← ih _ hFp hFdim (a.restrict F), twoSkeleton_restrict hR a F]
    exact rowspace_mono inter_subset_left
  obtain ⟨β, hβ, b, n, hn, e⟩ := exists_trivialMotion_of_velocity hFp.extremePoints_finite u
    fun f hf => pairing_eq_zero_of_mem_rowspace hu (hle hf)
  -- `W_F^0 = (ker ν)^0 = ℝ ν`.
  have hann : (vectorSpan ℝ (Set.extremePoints ℝ (F : Set E))).dualAnnihilator =
      Submodule.span ℝ {ν} := by
    rw [vectorSpan_extremePoints_eq hFp, hν, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.range_dualMap_dual_eq_span_singleton]
  refine ⟨β, hβ, b, fun y hy => ?_⟩
  rw [e y hy, add_sub_cancel_left, ← hann]
  exact hn y hy

/-- Step (4) of the Whiteley induction-step lemma, for one edge: if `R` affinely spans `E` with
`dim E = d + 1 ≥ 4`, `u` annihilates `Row(B_R)`, and `u` is the trivial motion `(β v, b v)` on the
star of each vertex `v`, then the trivial motions at the two ends of an edge agree. -/
private theorem trivialMotion_eq_of_isEdge {R : Set E} (hR : PolytopeSet R) {d : ℕ}
    (hd : 3 ≤ d) (htop : vectorSpan ℝ R = ⊤) (hdim : finrank ℝ E = d + 1)
    (ih : ∀ Q : Set E, PolytopeSet Q → finrank ℝ (vectorSpan ℝ Q) = d →
      ∀ a : ApexChoice Q, rowspace (twoSkeleton Q a) = eqLoads (Set.extremePoints ℝ Q))
    (a : ApexChoice R) {u : E → Dual ℝ E}
    (hu : ∀ e ∈ twoSkeleton R a, (barRow e).sum (fun y v => u y v) = 0)
    {β : E → E →ₗ[ℝ] Dual ℝ E} (hβ : ∀ v y, β v y y = 0) {b : E → Dual ℝ E}
    (hstar : ∀ v ∈ Set.extremePoints ℝ R, ∀ y ∈ insert v {w | IsEdge R v w}, u y = β v y + b v)
    {v w : E} (hvw : IsEdge R v w) : β v = β w ∧ b v = b w := by
  have hv : v ∈ Set.extremePoints ℝ R := hvw.symm.mem_extremePoints_right
  have hw : w ∈ Set.extremePoints ℝ R := hvw.mem_extremePoints_right
  obtain ⟨F, ν, hind, hF⟩ := hR.exists_three_facets_linearIndependent htop (by omega) hvw
  -- For each facet `F j ⊇ [v, w]`, `T_v - T_w` maps `aff (F j)` into `ℝ ν j`.
  have hglue : ∀ j, ∀ z ∈ affineSpan ℝ (F j : Set E),
      (β v - β w) z + (b v - b w) ∈ Submodule.span ℝ {ν j} := by
    intro j z hz
    obtain ⟨hr, hvF, hwF, hν⟩ := hF j
    obtain ⟨βF, -, bF, hfacet⟩ := exists_trivialMotion_facet hR ih a hu (F j)
      (hr.trans hdim) ⟨v, hvF⟩ hν
    have h₁ := (F j).isFaceOf.trivialMotion_sub_mem_span_of_vertexStar hR hv hvF u (β v) βF
      (b v) bF (ν j) (hstar v hv) hfacet z hz
    have h₂ := (F j).isFaceOf.trivialMotion_sub_mem_span_of_vertexStar hR hw hwF u (β w) βF
      (b w) bF (ν j) (hstar w hw) hfacet z hz
    convert sub_mem h₁ h₂ using 1
    simp only [LinearMap.sub_apply]
    abel
  obtain ⟨h0, h1⟩ := trivialMotion_eq_zero_of_three_hyperplanes (β := β v - β w)
    (fun y => by simp only [LinearMap.sub_apply, hβ, sub_self])
    (A := fun j => affineSpan ℝ (F j : Set E)) (p := v)
    (fun j => subset_affineSpan ℝ _ (hF j).2.1) hind
    (fun j => by rw [direction_affineSpan]; exact (hF j).2.2.2) hglue
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩

/-- **The induction step of Whiteley's rigidity theorem.** Let `R` be a polytope
that affinely spans `E`, with `dim E = d + 1` and `d ≥ 3` (that is, `dim E ≥ 4`), and `a` any
apex choice on `R`. Assume `Row(B_Q) = Eq(V(Q))` for every polytope `Q ⊆ E` of dimension `d` and
every apex choice on `Q`. Then `Row(B_R) = Eq(V(R))`. -/
theorem rowspace_twoSkeleton_of_vectorSpan_eq_top {R : Set E} (hR : PolytopeSet R) {d : ℕ}
    (hd : 3 ≤ d) (htop : vectorSpan ℝ R = ⊤) (hdim : Module.finrank ℝ E = d + 1)
    (ih : ∀ Q : Set E, PolytopeSet Q → Module.finrank ℝ (vectorSpan ℝ Q) = d →
      ∀ a : ApexChoice Q, rowspace (twoSkeleton Q a) = eqLoads (Set.extremePoints ℝ Q))
    (a : ApexChoice R) : rowspace (twoSkeleton R a) = eqLoads (Set.extremePoints ℝ R) := by
  -- (1) `Row(B_R) ≤ Eq(V(R))`; the converse by velocities.
  refine le_antisymm (rowspace_le_eqLoads fun e he z hz =>
    mem_extremePoints_of_mem_twoSkeleton he hz) ?_
  refine eqLoads_le_rowspace_of_forall_velocity fun u hu => ?_
  -- (2) A trivial motion `T_v = (β v, b v)` on the star of each vertex `v`.
  have hT : ∀ v, ∃ β : E →ₗ[ℝ] Dual ℝ E, (∀ y, β y y = 0) ∧ ∃ b : Dual ℝ E,
      v ∈ Set.extremePoints ℝ R → ∀ y ∈ insert v {w | IsEdge R v w}, u y = β y + b := by
    intro v
    by_cases hv : v ∈ Set.extremePoints ℝ R
    · obtain ⟨β, hβ, b, h⟩ := exists_trivialMotion_vertexStar hR hd htop hdim ih a hu hv
      exact ⟨β, hβ, b, fun _ => h⟩
    · exact ⟨0, fun _ => rfl, 0, fun h => absurd h hv⟩
  choose β hβ b hstar using hT
  -- (3)-(4) The trivial motions at the ends of each edge agree.
  have hedge : ∀ {v w}, IsEdge R v w → β v = β w ∧ b v = b w := fun hvw =>
    trivialMotion_eq_of_isEdge hR hd htop hdim ih a hu hβ hstar hvw
  rcases (Set.extremePoints ℝ R).eq_empty_or_nonempty with h | ⟨v₀, hv₀⟩
  · exact ⟨0, fun _ => rfl, 0, 0, fun y hy => by simp_all, fun y hy => by simp_all⟩
  -- The edge graph is connected, so `T_{v₀}` serves every vertex.
  have hpath : ∀ y, Relation.ReflTransGen (IsEdge R) v₀ y → β v₀ = β y ∧ b v₀ = b y := by
    intro y hy
    induction hy with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ hxy ih' =>
      obtain ⟨h₁, h₂⟩ := hedge hxy
      exact ⟨ih'.1.trans h₁, ih'.2.trans h₂⟩
  refine ⟨β v₀, hβ v₀, b v₀, 0, fun _ _ => zero_mem _, fun y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := hpath y (hR.reflTransGen_isEdge hv₀ hy)
  rw [h₁, h₂, hstar y hy y (mem_insert y _), Pi.zero_apply, add_zero]

end PolytopeSet

end KalaiD5
