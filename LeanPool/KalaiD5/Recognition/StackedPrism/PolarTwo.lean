/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.PlanarMissing
public import LeanPool.KalaiD5.LocalGeometry.SpanningCircuits
public import LeanPool.KalaiD5.Recognition.StackedPrism.PolarLabels

/-!
# Polar strict pairs after stacking: the planar case `h = 2`

* `PolytopeSet.twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism_two`: the polar
  `F°` of a realization `F` of `F_2` with core point `0` has at least `28` ordered strictly
  antipodal pairs, that is `a(F°) ≥ 14`.

Labels (`exists_polar_stackedPrism_labels` at `p = 1`, `h = 2`, so `m = p + 1 = 2`): the vertices
of `F°` are `none = T̂`, `some (false, t) = R̂_{t+1}`, `some (true, t) = Ŝ_{t+1}`; its facets are
`none = w`, `some (inl s) = g_{s+1}`, `some (inr s) = b_{s+1}`; the vertex `k` lies in the facet `u`
iff `stackedPrismInc 1 u k`. So the missing sets are `Z°_T = {w, g_1, g_2}`,
`Z°_{R_t} = {w, g_t, b_t}` (`t ≤ 2`), `Z°_{R_t} = {w, g_t}` (`t > 2`) and
`Z°_{S_t} = {g_t, b_1, b_2}`.

Proof. `F°` is a polytope with core point `0` in `W*` (`polytopeSet_polar`, `core_polar`), with
`dim W* = 4` and `q° = 7 = 4 + 3` facets. By `minimal_isPosCircuit_depCoord_iff`, every missing set
is a minimal positive circuit of the coordinate normals `γ_u`. We apply
`add_min_le_natCard_isStrictlyAntipodal` with `i = b_1`, `j = b_2`, `k = w`:
* `γ_{b_1}, γ_{b_2}` are independent, as a proper subfamily of the circuit `Z°_{S_3}`
  (`linearIndepOn_of_minimal_isPosCircuit`);
* `γ_w = a γ_{b_1} + b γ_{b_2}` with `a, b > 0`, from the circuits `Z°_{R_3} = {w, g_3}` and
  `Z°_{S_3} = {g_3, b_1, b_2}`;
* every other label is some `g_t`, and `γ_{g_t} = -(a_t γ_{b_1} + b_t γ_{b_2})` with `a_t, b_t > 0`
  by the circuit `Z°_{S_t}`.
The counts `N ∅ ≥ 16`, `N {w} ≥ 16`, `N {b_s} ≥ 6` inject the ordered label pairs of
the polar labels through the vertex labels (`polarPairsOn`, counted by
`decide`), so `28 = 16 + min 16 12 ≤ 2 a(F°)`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-! ### Positive circuits with two or three elements -/

section Circuits

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {γ : ι → V}

/-- A positive circuit `{x, y}`: `γ x = -(c γ y)` with `c > 0`. -/
private theorem exists_eq_neg_smul_of_isPosCircuit_pair {x y : ι} (hxy : x ≠ y)
    (h : IsPosCircuit γ {x, y}) : ∃ c : ℝ, 0 < c ∧ γ x = -(c • γ y) := by
  classical
  obtain ⟨μ, hμ0, hμS, -, hμ⟩ := h
  have hne : ∀ l, μ l ≠ 0 ↔ l = x ∨ l = y := fun l ↦ by
    rw [← mem_ofPred_eq (p := fun l ↦ μ l ≠ 0), hμS]
    rfl
  have hx : 0 < μ x := (hμ0 x).lt_of_ne' ((hne x).2 (Or.inl rfl))
  have hy : 0 < μ y := (hμ0 y).lt_of_ne' ((hne y).2 (Or.inr rfl))
  rw [← Finset.sum_subset (Finset.subset_univ {x, y}) fun l _ hl ↦ by
    rw [not_not.1 (mt (hne l).1 (by simpa using hl)), zero_smul], Finset.sum_pair hxy] at hμ
  refine ⟨(μ x)⁻¹ * μ y, mul_pos (inv_pos.2 hx) hy, eq_neg_iff_add_eq_zero.2 ?_⟩
  have := congrArg ((μ x)⁻¹ • ·) hμ
  simpa only [smul_add, smul_smul, inv_mul_cancel₀ hx.ne', one_smul, smul_zero] using this

/-- A positive circuit `{x, y, z}`: `γ x = -(a γ y + b γ z)` with `a, b > 0`. -/
private theorem exists_eq_neg_add_of_isPosCircuit_triple {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h : IsPosCircuit γ {x, y, z}) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ γ x = -(a • γ y + b • γ z) := by
  classical
  obtain ⟨μ, hμ0, hμS, -, hμ⟩ := h
  have hne : ∀ l, μ l ≠ 0 ↔ l = x ∨ l = y ∨ l = z := fun l ↦ by
    rw [← mem_ofPred_eq (p := fun l ↦ μ l ≠ 0), hμS]
    rfl
  have hx : 0 < μ x := (hμ0 x).lt_of_ne' ((hne x).2 (Or.inl rfl))
  have hy : 0 < μ y := (hμ0 y).lt_of_ne' ((hne y).2 (Or.inr (Or.inl rfl)))
  have hz : 0 < μ z := (hμ0 z).lt_of_ne' ((hne z).2 (Or.inr (Or.inr rfl)))
  rw [← Finset.sum_subset (Finset.subset_univ {x, y, z}) fun l _ hl ↦ by
    rw [not_not.1 (mt (hne l).1 (by simpa using hl)), zero_smul],
    Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hμ
  refine ⟨(μ x)⁻¹ * μ y, (μ x)⁻¹ * μ z, mul_pos (inv_pos.2 hx) hy, mul_pos (inv_pos.2 hx) hz,
    eq_neg_iff_add_eq_zero.2 ?_⟩
  have := congrArg ((μ x)⁻¹ • ·) hμ
  simpa only [smul_add, smul_smul, inv_mul_cancel₀ hx.ne', one_smul, smul_zero] using this

end Circuits

/-! ### Finite facts about the table at `p = 1` -/

/-- The missing set of `Ŝ_{t+1}` is `{g_{t+1}, b_1, b_2}`. -/
private theorem not_stackedPrismInc_S_iff : ∀ (t : Fin 4) (u : Option (Fin 4 ⊕ Fin (1 + 1))),
    ¬ stackedPrismInc 1 u (some (true, t)) ↔
      u = some (.inl t) ∨ u = some (.inr 0) ∨ u = some (.inr 1) := by
  decide

/-- The missing set of `R̂_3` is `{w, g_3}`. -/
private theorem not_stackedPrismInc_R_two_iff : ∀ u : Option (Fin 4 ⊕ Fin (1 + 1)),
    ¬ stackedPrismInc 1 u (some (false, 2)) ↔ u = none ∨ u = some (.inl 2) := by
  decide

/-- The ordered pairs of distinct vertex labels of `F°` whose missing sets
`{u | ¬ stackedPrismInc 1 u k}` meet exactly in `J`. -/
private def polarPairsOn (J : Finset (Option (Fin 4 ⊕ Fin (1 + 1)))) :
    Finset (Option (Bool × Fin 4) × Option (Bool × Fin 4)) :=
  Finset.univ.filter fun q ↦ q.1 ≠ q.2 ∧
    ∀ u, (¬ stackedPrismInc 1 u q.1 ∧ ¬ stackedPrismInc 1 u q.2 ↔ u ∈ J)

/-- `16 = 2 · 4h` ordered pairs with disjoint
missing sets. -/
private theorem card_polarPairsOn_empty : (polarPairsOn ∅).card = 16 := by decide

/-- `16 = 2 (6 + h)` ordered pairs whose missing
sets meet in `{w}`. -/
private theorem card_polarPairsOn_none : (polarPairsOn {none}).card = 16 := by decide

/-- `6 = 2 · 3` ordered pairs whose missing sets
meet in `{b_s}`. -/
private theorem card_polarPairsOn_inr : ∀ s : Fin (1 + 1),
    (polarPairsOn {some (.inr s)}).card = 6 := by decide

/-! ### The count -/

namespace PolytopeSet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : Set V}

/-- The ordered label pairs of `polarPairsOn J` give, through the vertex labels `ev`, distinct
ordered pairs of distinct vertices of `Q` whose missing sets meet exactly in `J`. -/
private theorem card_polarPairsOn_le (hQ : PolytopeSet Q)
    (ev : Option (Bool × Fin 4) ≃ extremePoints ℝ Q) (G : Option (Fin 4 ⊕ Fin (1 + 1)) → Set V)
    (hinc : ∀ k u, (ev k : V) ∈ G u ↔ stackedPrismInc 1 u k)
    (J : Finset (Option (Fin 4 ⊕ Fin (1 + 1)))) :
    (polarPairsOn J).card ≤ Nat.card {p : V × V // p.1 ∈ extremePoints ℝ Q ∧
      p.2 ∈ extremePoints ℝ Q ∧ p.1 ≠ p.2 ∧ {l | p.1 ∉ G l} ∩ {l | p.2 ∉ G l} = ↑J} := by
  have hV : Finite (extremePoints ℝ Q) := hQ.extremePoints_finite.to_subtype
  have hfin : Finite {p : V × V // p.1 ∈ extremePoints ℝ Q ∧ p.2 ∈ extremePoints ℝ Q ∧
      p.1 ≠ p.2 ∧ {l | p.1 ∉ G l} ∩ {l | p.2 ∉ G l} = ↑J} :=
    Finite.of_injective (fun p ↦ ((⟨p.val.1, p.property.1⟩ : extremePoints ℝ Q),
        (⟨p.val.2, p.property.2.1⟩ : extremePoints ℝ Q)))
      fun p p' h ↦ Subtype.ext (Prod.ext (congrArg (fun x ↦ (x.1 : V)) h)
        (congrArg (fun x ↦ (x.2 : V)) h))
  have hs : ∀ q ∈ polarPairsOn J, q.1 ≠ q.2 ∧
      ∀ u, (¬ stackedPrismInc 1 u q.1 ∧ ¬ stackedPrismInc 1 u q.2 ↔ u ∈ J) := fun q hq ↦ by
    simpa [polarPairsOn] using hq
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun q ↦ ⟨((ev q.val.1 : V), (ev q.val.2 : V)), (ev q.val.1).property, (ev q.val.2).property,
      fun h ↦ (hs q.val q.property).1 (ev.injective (Subtype.ext h)), Set.ext fun u ↦ by
        simp only [mem_inter_iff, mem_ofPred_eq, hinc, Finset.mem_coe]
        exact (hs q.val q.property).2 u⟩) ?_
  intro q q' h
  have h1 : (ev q.val.1 : V) = ev q'.val.1 := congrArg (fun x ↦ x.val.1) h
  have h2 : (ev q.val.2 : V) = ev q'.val.2 := congrArg (fun x ↦ x.val.2) h
  exact Subtype.ext (Prod.ext (ev.injective (Subtype.ext h1)) (ev.injective (Subtype.ext h2)))

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- Let `F` be a realization of `F_2` with core
point `0`, obtained from `Y` of type `M_2 = pyr²(Δ_1 × Δ_1)` by stacking. Then the polar `F°` has
at least `28` ordered strictly antipodal pairs, that is `a(F°) ≥ 14`. By the planar missing-set
bound (`add_min_le_natCard_isStrictlyAntipodal`) with `i = b_1`, `j = b_2`, `k = w`, whose
hypotheses come from the minimal positive circuits `Z°_{R_3} = {w, g_3}` and
`Z°_{S_t} = {g_t, b_1, b_2}` of the coordinate normals of `F°`,
`2 a(F°) ≥ N ∅ + min (N {w}) (N {b_1} + N {b_2}) ≥ 16 + min 16 12`. -/
theorem twenty_eight_le_natCard_isStrictlyAntipodal_polar_of_stackedPrism_two {F : Set W}
    (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel 2 (simplexModel (3 - 2) ×ˢ simplexModel 1))) :
    28 ≤ Nat.card
      {p : Module.Dual ℝ W × Module.Dual ℝ W // IsStrictlyAntipodal (polar F) p.1 p.2} := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  have h4 : finrank ℝ (Module.Dual ℝ W) = 4 := by
    rw [Subspace.dual_finrank_eq, ← finrank_top ℝ W, ← vectorSpan_eq_top_of_core h0]
    exact hs.finrank_vectorSpan_of_stackedPrism (by omega) hM
  obtain ⟨ev, ef, hinc⟩ := hF.exists_polar_stackedPrism_labels h0 (p := 1) (h := 2) le_rfl rfl hs hM
  have hQ := hF.polytopeSet_polar h0
  have h0Q := hF.core_polar
  let e : Option (Fin 4 ⊕ Fin (1 + 1)) ≃
      {K : Face (polar F) // K.rank = finrank ℝ (Module.Dual ℝ W)} :=
    ef.trans (Equiv.subtypeEquivRight fun K ↦ by rw [h4])
  have hinc' : ∀ k u, (ev k : Module.Dual ℝ W) ∈ ((e u : Face (polar F)) : Set _) ↔
      stackedPrismInc 1 u k := hinc
  set γ := depCoord fun i ↦ facetNormal (polar F) ((e i : Face (polar F)) : Set _) with hγ
  -- every missing set is a minimal positive circuit of the coordinate normals
  have hmin : ∀ k, Minimal (IsPosCircuit γ) {u | ¬ stackedPrismInc 1 u k} := fun k ↦
    (minimal_isPosCircuit_depCoord_iff e hQ h0Q _).2
      ⟨ev k, (ev k).property, Set.ext fun u ↦ (hinc' k u).not.symm⟩
  have hS : ∀ t : Fin 4, IsPosCircuit γ {some (.inl t), some (.inr 0), some (.inr 1)} :=
    fun t ↦ by
      have := (hmin (some (true, t))).prop
      have hs : {u | ¬stackedPrismInc 1 u (some (true, t))} =
          {some (.inl t), some (.inr 0), some (.inr 1)} :=
        Set.ext fun u ↦ not_stackedPrismInc_S_iff t u
      rwa [hs] at this
  have hR : IsPosCircuit γ {none, some (.inl 2)} := by
    have := (hmin (some (false, 2))).prop
    have hs : {u | ¬stackedPrismInc 1 u (some (false, 2))} = {none, some (.inl 2)} :=
      Set.ext not_stackedPrismInc_R_two_iff
    rwa [hs] at this
  -- `γ_{b_1}, γ_{b_2}` are independent: a proper subfamily of `Z°_{S_3}`
  have hind : LinearIndependent ℝ ![γ (some (.inr 0)), γ (some (.inr 1))] := by
    have hsub : ({some (.inr 0), some (.inr 1)} : Set (Option (Fin 4 ⊕ Fin (1 + 1)))) ⊂
        {u | ¬ stackedPrismInc 1 u (some (true, 2))} := by
      refine ⟨fun u hu ↦ ?_, fun h ↦ ?_⟩
      · rcases hu with rfl | rfl <;> decide
      · have := h (show some (.inl 2) ∈ {u | ¬ stackedPrismInc 1 u (some (true, 2))} by decide)
        simp at this
    have := linearIndepOn_of_minimal_isPosCircuit (hmin _) hsub
    rw [LinearIndepOn.pair_iff _ (by decide)] at this
    exact LinearIndependent.pair_iff.2 this
  -- `γ_w = a γ_{b_1} + b γ_{b_2}`, `a, b > 0`
  have hk : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      γ none = a • γ (some (.inr 0)) + b • γ (some (.inr 1)) := by
    obtain ⟨c, hc, hwc⟩ := exists_eq_neg_smul_of_isPosCircuit_pair (by decide) hR
    obtain ⟨a, b, ha, hb, hg⟩ :=
      exists_eq_neg_add_of_isPosCircuit_triple (by decide) (by decide) (by decide) (hS 2)
    refine ⟨c * a, c * b, mul_pos hc ha, mul_pos hc hb, ?_⟩
    rw [hwc, hg, smul_neg, neg_neg, smul_add, smul_smul, smul_smul]
  -- every other label is some `g_t`, with `γ_{g_t} = -(a γ_{b_1} + b γ_{b_2})`
  have hl : ∀ l, l ≠ some (.inr 0) → l ≠ some (.inr 1) → l ≠ none → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      γ l = -(a • γ (some (.inr 0)) + b • γ (some (.inr 1))) := by
    rintro (_ | t | s) h1 h2 h3
    · exact absurd rfl h3
    · obtain ⟨a, b, ha, hb, hg⟩ :=
        exists_eq_neg_add_of_isPosCircuit_triple (by simp) (by simp) (by decide) (hS t)
      exact ⟨a, b, ha.le, hb.le, hg⟩
    · fin_cases s
      · exact absurd rfl h1
      · exact absurd rfl h2
  have hq : Fintype.card (Option (Fin 4 ⊕ Fin (1 + 1))) = finrank ℝ (Module.Dual ℝ W) + 3 := by
    simp [h4]
  have key := add_min_le_natCard_isStrictlyAntipodal e hQ h0Q hq (i := some (.inr 0))
    (j := some (.inr 1)) (k := none) (by decide) (by decide) (by decide) hind hk hl
  have c0 := card_polarPairsOn_le hQ ev _ hinc' ∅
  have cw := card_polarPairsOn_le hQ ev _ hinc' {none}
  have cb0 := card_polarPairsOn_le hQ ev _ hinc' {some (.inr 0)}
  have cb1 := card_polarPairsOn_le hQ ev _ hinc' {some (.inr 1)}
  rw [card_polarPairsOn_empty, Finset.coe_empty] at c0
  rw [card_polarPairsOn_none, Finset.coe_singleton] at cw
  rw [card_polarPairsOn_inr, Finset.coe_singleton] at cb0 cb1
  simp only at key
  omega

end PolytopeSet

end KalaiD5
