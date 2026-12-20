/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.PathMoments
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Real.Sqrt

/-! The degree split at the two positions used in Section 6. -/

@[expose] public section

/- EN.Stability.PathDegree -/
section


namespace EN.Stability

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

private theorem sum_signatures (i : Fin 4) (f : (Fin 4 → Bool) → ℝ) :
    (∑ sig with sig i = true, f sig) =
      ∑ m : Fin 16 with pathSignature m i = true, f (pathSignature m) := by
  simp only [Finset.sum_filter]
  symm
  exact Fintype.sum_equiv
    (Equiv.ofBijective pathSignature (by decide)) _ _ (fun _ => rfl)

/-- Section 6, closing paths. Coordinates are b,c,a,d. Extensions adjacent
to both a and c cancel from the two degree sums. Of the four signatures
adjacent to a but not c, only {a,d} closes the induced five-cycle. -/
omit [DecidableEq V] in
theorem close_paths (hD : 0 < D) (hmax : H.maxDegree ≤ D)
    (hw : ∀ e, 0 ≤ w e) :
    pathExtensionDensity H w D (pathSignature 2) +
    pathExtensionDensity H w D (pathSignature 10) ≤ tK cyclePattern H w D +
      4 * badPatternMass H w D := by
  let f (m : Fin 16) := pathExtensionDensity H w D (pathSignature m)
  let p := doubleMarkedDensity H w D pathFourAdj pathMark (fun _ => 0)
  let ε := badPatternMass H w D
  let both : Finset (Fin 16) := {6, 7, 14, 15}
  let bad : Finset (Fin 16) := {4, 5, 13}
  have hf (m : Fin 16) : 0 ≤ f m :=
    doubleMarkedDensity_nonneg H w D _ _ _ hmax
  have hc : f 2 + (f 10 + ∑ m ∈ both, f m) ≤ p := by
    have hs := doubleMarkedDensity_degreeSplit H w D pathFourAdj pathMark 1 (by decide) hD
    change p = (∑ sig with sig (1 : Fin 4) = true, pathExtensionDensity H w D sig) + _ at hs
    rw [sum_signatures] at hs
    change p = (∑ m : Fin 16 with pathSignature m 1 = true, f m) + _ at hs
    have hsub : insert 2 (insert 10 both) ⊆ Finset.univ.filter
        (fun m : Fin 16 => pathSignature m 1 = true) := by decide
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun m _ _ => hf m)
    rw [Finset.sum_insert (by decide : (2 : Fin 16) ∉ insert 10 both),
      Finset.sum_insert (by decide : (10 : Fin 16) ∉ both)] at hsum
    exact hsum.trans (hs.symm ▸ le_add_of_nonneg_right
      (doubleMarkedDensity_nonneg H w D pathFourAdj pathMark (fun i => if i = 1 then 1 else 0)
        hmax))
  have ha : p ≤ (∑ m ∈ both, f m) + f 12 + 4 * ε := by
    have hs := doubleMarkedDensity_degreeSplit H w D pathFourAdj pathMark 2 (by decide) hD
    change p = (∑ sig with sig (2 : Fin 4) = true, pathExtensionDensity H w D sig) + _ at hs
    rw [sum_signatures] at hs
    change p = (∑ m : Fin 16 with pathSignature m 2 = true, f m) + _ at hs
    have split : Finset.univ.filter (fun m : Fin 16 => pathSignature m 2 = true) =
        both ∪ insert 12 bad := by decide
    rw [split, Finset.sum_union (by decide : Disjoint both (insert 12 bad)),
      Finset.sum_insert (by decide : (12 : Fin 16) ∉ bad)] at hs
    have hb : (∑ m ∈ bad, f m) ≤ 3 * ε := by
      have sub : bad ⊆ exceptionalSignatures := by decide
      have hsum := Finset.sum_le_sum (s := bad)
        (fun i hi => pathExtensionDensity_le_bad H w D i (sub hi) hmax hw)
      have hcard : bad.card = 3 := by decide
      simpa only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] using hsum
    have hl : doubleMarkedDensity H w D pathFourAdj pathMark
        (fun i => if i = 2 then 1 else 0) ≤ ε := by
      rw [pathLeafDensity_eq]
      exact tK_le_badPatternMass pathLeaf pathLeaf_outside hmax hw
    linarith only [hs, hb, hl]
  rw [← cycleDensity_eq]
  change f 2 + f 10 ≤ f 12 + 4 * ε
  linarith only [ha, hc]

end EN.Stability
end

/- EN.Stability.Path -/
section
/- Section 6 of the manuscript. -/

namespace EN.Stability

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- Section 6. The squared density of the marked path is bounded by the
density of the marked five-cycle plus four times the exceptional mass. -/
omit [DecidableEq V] in
theorem pathDensity_sq_le_cycle (hD : 0 < D) (hmax : H.maxDegree ≤ D)
    (hw : ∀ e, 0 ≤ w e) (hne : w ≠ 0) :
    tK pathPattern H w D ^ 2 ≤ tK cyclePattern H w D + 4 * badPatternMass H w D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hw2 := W₂_pos hne
  have hP : markedMapSum H w pathFourAdj pathMark =
      (2 * (D : ℝ) ^ 2 * W₂ H w) * tK pathPattern H w D := by
    rw [← pathDensity_eq, doubleMarkedDensity_noLeaves]
    norm_num
    field_simp [hd.ne', hw2.ne']
  have hE (sig : Fin 4 → Bool) :
      markedMapSum H w (extendAdj pathFourAdj sig) (pathMark.1.castSucc, pathMark.2.castSucc) =
        (2 * (D : ℝ) ^ 3 * W₂ H w) * pathExtensionDensity H w D sig := by
    rw [pathExtensionDensity, doubleMarkedDensity_noLeaves]
    norm_num
    field_simp [hd.ne', hw2.ne']
  have hbound := markedMapSum_pathFour_sq_le H w D hmax
  rw [hP, hE, hE] at hbound
  have hfactor : 0 < (2 * (D : ℝ) ^ 2 * W₂ H w) ^ 2 := by positivity
  have hcs : tK pathPattern H w D ^ 2 ≤
      pathExtensionDensity H w D (pathSignature 2) + pathExtensionDensity H w D (pathSignature 10)
        := by
    apply le_of_mul_le_mul_left _ hfactor
    convert hbound using 1 <;> ring
  exact hcs.trans (close_paths H w D hD hmax hw)

end EN.Stability
end

/- EN.Stability.Loss -/
section
/- Comparing the potential before and after deletion in Section 6. -/

namespace EN

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The slack of an unordered edge is determined by its two endpoint degrees. -/
theorem edgeSlack_mk (D : ℕ) {x y : V} (hxy : H.Adj x y) :
    edgeSlack H D ⟨s(x, y), H.mem_edgeSet.mpr hxy⟩ =
      2 - ((H.degree x : ℝ) + (H.degree y : ℝ)) / D := by
  simp [edgeSlack, Sym2.toFinset_mk_eq, Finset.sum_insert, hxy.ne]

/-- The slack lies in the interval on which the potential is increasing. -/
theorem edgeSlack_bounds {D : ℕ} (hD : H.maxDegree ≤ D) (e : Edge H) :
    0 ≤ edgeSlack H D e ∧ edgeSlack H D e ≤ 2 := by
  obtain ⟨⟨x, y⟩, he⟩ := e
  have hh := H.mem_edgeSet.mp he
  rw [edgeSlack_mk D hh]
  have hdeg (v : V) : 0 ≤ 1 - (H.degree v : ℝ) / D := degreeDeficit_nonneg hD v
  have hnonneg : 0 ≤ ((H.degree x : ℝ) + (H.degree y : ℝ)) / D := by positivity
  rw [add_div] at *
  constructor <;> linarith [hdeg x, hdeg y]

/-- The polynomial in Section 2 is increasing on the nonnegative reals. -/
theorem Φ_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Φ x ≤ Φ y := by
  unfold Φ
  have hs : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy _
  linarith

/-- The excess of the potential above 2 is at most five times the slack. -/
theorem Φ_sub_two_le {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 2) : Φ s - 2 ≤ 5 * s := by
  have h := mul_nonneg hs (sub_nonneg.mpr ht)
  unfold Φ
  nlinarith

omit [DecidableEq V] in
/-- Degree can only decrease when passing from a graph to an induced subgraph. -/
theorem degree_le_of_embedding {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (ι : G ↪g H) (v : W) : G.degree v ≤ H.degree (ι v) := by
  rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective _ (ι.mapNeighborSet v).injective

/-- At a surviving edge the slack can only increase after vertex deletion. -/
theorem edgeSlack_le_of_embedding {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (ι : G ↪g H) (D : ℕ) (e : Edge G) :
    edgeSlack H D (ι.mapEdgeSet e) ≤ edgeSlack G D e := by
  obtain ⟨⟨x, y⟩, he⟩ := e
  have ha := G.mem_edgeSet.mp he
  have hb : H.Adj (ι x) (ι y) := ι.map_adj_iff.mpr ha
  change edgeSlack H D ⟨s(ι x, ι y), H.mem_edgeSet.mpr hb⟩ ≤
    edgeSlack G D ⟨s(x, y), G.mem_edgeSet.mpr ha⟩
  rw [edgeSlack_mk D ha, edgeSlack_mk D hb]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (G.degree x : ℝ) + G.degree y ≤ (H.degree (ι x) : ℝ) + H.degree (ι y)
  exact_mod_cast add_le_add (degree_le_of_embedding ι x) (degree_le_of_embedding ι y)

/-- An edge is in the closed conflict neighbourhood if an endpoint is deleted. -/
def closedConflictSet (H : SimpleGraph V) [DecidableRel H.Adj] (e : Edge H) : Finset (Edge H) :=
  Finset.univ.filter fun f => (f.val.toFinset ∩ deletionSet H e).Nonempty

/-- An edge is deleted exactly when some endpoint is adjacent to an endpoint
of the chosen edge. Endpoints of the chosen edge themselves are deleted. -/
theorem mem_closedConflictSet (e f : Edge H) :
    f ∈ closedConflictSet H e ↔ ∃ x ∈ e.val, ∃ y ∈ f.val, H.Adj x y := by
  simp only [closedConflictSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.Nonempty, Finset.mem_inter, deletionSet, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset, Sym2.mem_toFinset]
  constructor
  · rintro ⟨y, hy, x, hx, hxy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨y, hy, x, hx, hxy⟩

/-- The closed conflict relation is symmetric. -/
theorem mem_closedConflictSet_comm (e f : Edge H) :
    f ∈ closedConflictSet H e ↔ e ∈ closedConflictSet H f := by
  simp only [mem_closedConflictSet]
  constructor <;> rintro ⟨x, hx, y, hy, hxy⟩ <;> exact ⟨y, hy, x, hx, hxy.symm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem mem_image_surviving {S : Set V} [Fintype S]
    [DecidableRel (H.induce S).Adj] (f : Edge H) :
    f ∈ Finset.univ.map (SimpleGraph.Embedding.induce (G := H) S).mapEdgeSet ↔
      ∀ x ∈ f.val, x ∈ S := by
  constructor
  · intro h x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨⟨u, v⟩, he⟩ := e
    change x ∈ s(u.val, v.val) at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact u.property
    · exact v.property
  · intro h
    obtain ⟨⟨u, v⟩, he⟩ := f
    let u' : S := ⟨u, h u (Sym2.mem_mk_left _ _)⟩
    let v' : S := ⟨v, h v (Sym2.mem_mk_right _ _)⟩
    have ha : (H.induce S).Adj u' v' := H.mem_edgeSet.mp he
    let e : Edge (H.induce S) := ⟨s(u', v'), (H.induce S).mem_edgeSet.mpr ha⟩
    exact Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩

omit [DecidableEq V] [DecidableRel H.Adj] [Fintype V] in
/-- Images of induced edges are exactly the edges with both endpoints in the set. -/
theorem mem_inducedEdgeImage {S : Set V} [Fintype S]
    [DecidableRel (H.induce S).Adj] (f : Edge H) :
    f ∈ Finset.univ.map (SimpleGraph.Embedding.induce (G := H) S).mapEdgeSet ↔
      ∀ x ∈ f.val, x ∈ S :=
  mem_image_surviving f

/-- The contribution of the surviving edges to the potential drop is nonpositive. -/
theorem loss_le_deletedPotential {D : ℕ} (hD : H.maxDegree ≤ D)
    {w : Edge H → ℝ} (hw : ∀ e, 0 ≤ w e) (e : Edge H) :
    loss H D w e ≤ ∑ f ∈ closedConflictSet H e, w f * Φ (edgeSlack H D f) := by
  classical
  let S : Set V := {v | v ∉ deletionSet H e}
  let inclusion := SimpleGraph.Embedding.induce (G := H) S
  let val (f : Edge H) := w f * Φ (edgeSlack H D f)
  have hspace :
      Finset.univ.map inclusion.mapEdgeSet =
        Finset.univ.filter (fun f => f ∉ closedConflictSet H e) := by
    ext f
    rw [mem_image_surviving, Finset.mem_filter]
    simp [S, closedConflictSet, Finset.Nonempty, Sym2.mem_toFinset]
  have hle :
      (∑ f ∈ Finset.univ.filter (fun f => f ∉ closedConflictSet H e), val f) ≤
        potential (H.induce S) D (fun f => w (inclusion.mapEdgeSet f)) := by
    rw [← hspace, Finset.sum_map, potential]
    exact Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_left
        (Φ_mono_nonneg (edgeSlack_bounds hD (inclusion.mapEdgeSet f)).1
          (edgeSlack_le_of_embedding inclusion D f)) (hw _)
  have hsplit :
      potential H D w =
        (∑ f ∈ closedConflictSet H e, val f) +
          (∑ f ∈ Finset.univ.filter fun f => f ∉ closedConflictSet H e, val f) := by
    unfold potential
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun f => f ∈ closedConflictSet H e) (f := val)]
    simp
  change potential H D w - potential (H.induce S) D
    (fun f => w (inclusion.mapEdgeSet f)) ≤ _
  rw [hsplit]
  linarith

/-- The closed conflict neighbourhood of an edge meets at most two degree-sized
sets of vertices. -/
theorem card_deletionSet_le {D : ℕ} (hD : H.maxDegree ≤ D) (e : Edge H) :
    (deletionSet H e).card ≤ 2 * D := by
  unfold deletionSet
  apply Finset.card_biUnion_le.trans
  have hcard := Sym2.card_toFinset_of_not_isDiag e.val (H.not_isDiag_of_mem_edgeSet e.property)
  have hsum := Finset.sum_le_sum (s := e.val.toFinset)
    (fun v _ => show (H.neighborFinset v).card ≤ D from (H.degree_le_maxDegree v).trans hD)
  simpa [hcard] using hsum

/-- The number of edges of the host incident to a vertex is its degree. -/
theorem card_incident_edges (v : V) :
    ((Finset.univ : Finset (Edge H)).filter fun f => v ∈ f.val).card = H.degree v := by
  let toIncidence : {f : Edge H // v ∈ f.val} ≃ H.incidenceSet v :=
    { toFun := fun f => ⟨f.val.val, f.val.property, f.property⟩
      invFun := fun f => ⟨⟨f.val, f.property.1⟩, f.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr toIncidence, H.card_incidenceSet_eq_degree]

/-- The coarse closed conflict degree bound used in the second sum of Section 6. -/
theorem card_closedConflictSet_le {D : ℕ} (hD : H.maxDegree ≤ D) (e : Edge H) :
    (closedConflictSet H e).card ≤ 2 * D ^ 2 := by
  have hset : closedConflictSet H e = (deletionSet H e).biUnion
      (fun v => Finset.univ.filter fun f : Edge H => v ∈ f.val) := by
    ext f
    simp only [closedConflictSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty,
      Finset.mem_inter, Sym2.mem_toFinset, Finset.mem_biUnion]
    exact exists_congr fun _ => and_comm
  rw [hset]
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _v ∈ deletionSet H e, D := Finset.sum_le_sum fun v _ => by
      rw [card_incident_edges]
      exact (H.degree_le_maxDegree v).trans hD
    _ = (deletionSet H e).card * D := by simp
    _ ≤ (2 * D) * D := Nat.mul_le_mul_right D (card_deletionSet_le hD e)
    _ = _ := by ring

end EN
end

/- EN.Stability.LossAverage -/
section
/- The two weighted sums in the proof of Section 6. -/

namespace EN

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

private theorem sum_mem_as_ite (s : Finset (Edge H)) (f : Edge H → ℝ) :
    (∑ d ∈ s, f d) = ∑ d, if d ∈ s then f d else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- One may exchange the chosen edge and the edge it deletes in a double sum. -/
theorem sum_closedConflict_comm (f : Edge H → Edge H → ℝ) :
    (∑ e, ∑ d ∈ closedConflictSet H e, f e d) =
      ∑ e, ∑ d ∈ closedConflictSet H e, f d e := by
  calc
    _ = ∑ e, ∑ d, if d ∈ closedConflictSet H e then f e d else 0 :=
      Finset.sum_congr rfl fun e _ => sum_mem_as_ite _ _
    _ = ∑ e, ∑ d, if d ∈ closedConflictSet H e then f d e else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
      exact if_congr (mem_closedConflictSet_comm d e) rfl rfl
    _ = _ := Finset.sum_congr rfl fun e _ => (sum_mem_as_ite _ _).symm

private theorem sum_closedConflict_self (f : Edge H → ℝ) :
    (∑ e, ∑ _d ∈ closedConflictSet H e, f e) =
      ∑ e, f e * ((closedConflictSet H e).card : ℝ) := by
  simp [nsmul_eq_mul, mul_comm]

/-- Section 6. Bound the quadratic potential directly before summing. -/
theorem potential_factor {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 2) :
    1 + Φ s ^ 2 / 4 ≤ 2 + 35 * s / 2 := by
  have hp := Φ_sub_two_le h h'
  have h₀ : 0 ≤ Φ s - 2 := by unfold Φ; nlinarith only [h, sq_nonneg s]
  have hb : Φ s + 2 ≤ 14 := by linarith only [hp, h']
  nlinarith only [hp, mul_le_mul_of_nonneg_left hb h₀]

/-- Separate the constant term (which uses the sharp conflict count) from
the slack term (for which the bound by 2D² suffices). -/
theorem sum_loss_le_conflict_and_slack {D : ℕ} (hm : H.maxDegree ≤ D)
    {w : Edge H → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (∑ e, w e * loss H D w e) ≤
      2 * (∑ e, w e ^ 2 * ((closedConflictSet H e).card : ℝ)) +
      35 * (D : ℝ)^2 * ∑ e, w e ^ 2 * edgeSlack H D e := by
  let f (e : Edge H) := w e ^ 2 * Φ (edgeSlack H D e) ^ 2 / 4
  calc
    _ ≤ ∑ e, ∑ d ∈ closedConflictSet H e, (w e ^ 2 + f d) := by
      refine Finset.sum_le_sum fun e _ => ?_
      apply (mul_le_mul_of_nonneg_left (loss_le_deletedPotential hm hw e) (hw e)).trans
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      unfold f
      nlinarith only [sq_nonneg (w e - w d * Φ (edgeSlack H D d) / 2)]
    _ = ∑ e, w e ^ 2 * (1 + Φ (edgeSlack H D e) ^ 2 / 4) *
          ((closedConflictSet H e).card : ℝ) := by
      simp_rw [Finset.sum_add_distrib]
      rw [← sum_closedConflict_comm (fun e _ => f e), sum_closedConflict_self,
        sum_closedConflict_self, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold f
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hs := edgeSlack_bounds hm e
      have hc : ((closedConflictSet H e).card : ℝ) ≤ 2 * (D : ℝ)^2 := by
        exact_mod_cast card_closedConflictSet_le hm e
      have hw₂ := sq_nonneg (w e)
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (potential_factor hs.1 hs.2) hw₂)
        (Nat.cast_nonneg (α := ℝ) (closedConflictSet H e).card)
      have h2 := mul_le_mul_of_nonneg_left hc (mul_nonneg hw₂ hs.1)
      linarith only [h1, h2]

end EN
end

/- EN.Stability.LossCount -/
section
/- Counting the edges incident to a deletion set in Section 6. -/

namespace EN

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The edges whose two endpoints are in the vertex set B. -/
def internalEdges (B : Finset V) : Finset (Edge H) :=
  Finset.univ.filter fun e => e.val.toFinset ⊆ B

/-- Each edge with two endpoints in the deletion set is counted twice in the
degree sum. Each boundary edge is counted once. -/
theorem closedConflict_card_add_internal (e : Edge H) :
    (closedConflictSet H e).card + (internalEdges H (deletionSet H e)).card =
      ∑ v ∈ deletionSet H e, H.degree v := by
  let B := deletionSet H e
  rw [closedConflictSet, internalEdges, Finset.card_filter, Finset.card_filter]
  simp_rw [← card_incident_edges (H := H), Finset.card_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨f, hf⟩ _ => ?_
  obtain ⟨x, y⟩ := f
  have hxy := (H.mem_edgeSet.mp hf).ne
  have hsum (v : V) : (if v = x ∨ v = y then 1 else 0 : ℕ) =
      (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
    by_cases hx : v = x <;> by_cases hy : v = y
    · exact (hxy (hx.symm.trans hy)).elim
    all_goals simp [hx, hy, hxy, hxy.symm]
  simp only [Sym2.mem_iff, Sym2.toFinset_mk_eq, hsum, Finset.sum_add_distrib]
  have hNonempty : (({x, y} : Finset V) ∩ deletionSet H e).Nonempty ↔
      x ∈ B ∨ y ∈ B := by
    simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl | rfl, hu⟩
      · exact Or.inl hu
      · exact Or.inr hu
    · rintro (hx | hy)
      · exact ⟨x, Or.inl rfl, hx⟩
      · exact ⟨y, Or.inr rfl, hy⟩
  have hBoth : ({x, y} : Finset V) ⊆ deletionSet H e ↔ x ∈ B ∧ y ∈ B := by
    simp [B, Finset.insert_subset_iff]
  simp only [hNonempty, hBoth, Finset.sum_ite_eq']
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;>
    simp [hx, hy, B] at ⊢

/-- The internal edges consume part of the deletion set's degree budget. -/
theorem closedConflict_card_add_internal_le (e : Edge H) {D : ℕ}
    (hD : H.maxDegree ≤ D) :
    (closedConflictSet H e).card + (internalEdges H (deletionSet H e)).card ≤
      (deletionSet H e).card * D := by
  rw [closedConflict_card_add_internal]
  exact (Finset.sum_le_sum (fun v _ => (H.degree_le_maxDegree v).trans hD)).trans (by simp)

/-- The number of common neighbours of the two endpoints in Section 6. -/
def commonCount (x y : V) : ℕ := (H.neighborFinset x ∩ H.neighborFinset y).card

/-- The exclusive neighbours of x other than the opposite endpoint y. -/
def exclusiveNeighbors (x y : V) : Finset V :=
  H.neighborFinset x \ insert y (H.neighborFinset x ∩ H.neighborFinset y)

/-- The pairs of exclusive neighbours that complete the marked edge to an
induced path. -/
def pathCount (x y : V) : ℕ :=
  ((exclusiveNeighbors H x y ×ˢ exclusiveNeighbors H y x).filter
    (fun p => ¬H.Adj p.1 p.2)).card

private theorem adjacentPairs_card_le {B X Y : Finset V} (hX : X ⊆ B) (hY : Y ⊆ B)
    (hdisj : Disjoint X Y) :
    ((X ×ˢ Y).filter fun p => H.Adj p.1 p.2).card ≤ (internalEdges H B).card := by
  let P := (X ×ˢ Y).filter fun p => H.Adj p.1 p.2
  let mapPair (p : P) : internalEdges H B := by
    have hp := Finset.mem_filter.mp p.property
    have hm := Finset.mem_product.mp hp.1
    refine ⟨⟨s(p.val.1, p.val.2), H.mem_edgeSet.mpr hp.2⟩, ?_⟩
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.toFinset_mk_eq]
    exact Finset.insert_subset_iff.mpr ⟨hX hm.1, Finset.singleton_subset_iff.mpr (hY hm.2)⟩
  apply Finset.card_le_card_of_injective (f := mapPair)
  intro a b hab
  have hab' : s(a.val.1, a.val.2) = s(b.val.1, b.val.2) :=
    congrArg (fun e : internalEdges H B => e.val.val) hab
  rcases Sym2.eq_iff.mp hab' with h | h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have ha := Finset.mem_product.mp (Finset.mem_filter.mp a.property).1
    have hb := Finset.mem_product.mp (Finset.mem_filter.mp b.property).1
    exact (Finset.disjoint_left.mp hdisj ha.1 (h.1.symm ▸ hb.2)).elim

private theorem deletionSet_mk {x y : V} (hxy : H.Adj x y) :
    deletionSet H ⟨s(x, y), H.mem_edgeSet.mpr hxy⟩ = H.neighborFinset x ∪ H.neighborFinset y := by
  ext v
  simp [deletionSet, Sym2.toFinset_mk_eq]

/-- In Section 6 the two exclusive sets include the endpoints. A missing
cross pair automatically avoids both endpoints and gives an induced path. -/
theorem card_closedConflict_refined {x y : V} (hxy : H.Adj x y) {D : ℕ}
    (hD : H.maxDegree ≤ D) :
    (closedConflictSet H ⟨s(x, y), H.mem_edgeSet.mpr hxy⟩).card ≤
      D ^ 2 + pathCount H x y + D * commonCount H x y := by
  let e : Edge H := ⟨s(x, y), H.mem_edgeSet.mpr hxy⟩
  let B := deletionSet H e
  let X := H.neighborFinset x \ H.neighborFinset y
  let Y := H.neighborFinset y \ H.neighborFinset x
  have hx : X.card ≤ D := (Finset.card_le_card Finset.sdiff_subset).trans
    (by simpa using (H.degree_le_maxDegree x).trans hD)
  have hy : Y.card ≤ D := (Finset.card_le_card Finset.sdiff_subset).trans
    (by simpa using (H.degree_le_maxDegree y).trans hD)
  have hB : B = H.neighborFinset x ∪ H.neighborFinset y := deletionSet_mk H hxy
  have hSize : B.card = X.card + Y.card + commonCount H x y := by
    rw [hB]
    have ha := Finset.card_sdiff_add_card_inter (H.neighborFinset x) (H.neighborFinset y)
    have hb := Finset.card_sdiff_add_card_inter (H.neighborFinset y) (H.neighborFinset x)
    have hu := Finset.card_union_add_card_inter (H.neighborFinset x) (H.neighborFinset y)
    rw [Finset.inter_comm] at hb
    unfold X Y commonCount
    omega
  have hCross := adjacentPairs_card_le H
    (show X ⊆ B by rw [hB]; exact Finset.sdiff_subset.trans Finset.subset_union_left)
    (show Y ⊆ B by rw [hB]; exact Finset.sdiff_subset.trans Finset.subset_union_right)
    (by
      rw [Finset.disjoint_left]
      exact fun v ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)
  have hmiss : ((X ×ˢ Y).filter fun p => ¬ H.Adj p.1 p.2).card = pathCount H x y := by
    unfold pathCount
    congr 1
    ext p
    simp only [X, Y, exclusiveNeighbors, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, H.mem_neighborFinset]
    constructor
    · rintro ⟨⟨⟨ha, ha'⟩, hb, hb'⟩, hn⟩
      exact ⟨⟨⟨ha, not_or.mpr ⟨fun eq => hn (eq.symm ▸ hb), fun h => ha' h.2⟩⟩,
        hb, not_or.mpr ⟨fun eq => hn (eq.symm ▸ ha.symm), fun h => hb' h.2⟩⟩, hn⟩
    · rintro ⟨⟨⟨ha, ha'⟩, hb, hb'⟩, hn⟩
      exact ⟨⟨⟨ha, fun h => ha' (Or.inr ⟨ha, h⟩)⟩,
        hb, fun h => hb' (Or.inr ⟨hb, h⟩)⟩, hn⟩
  have hpair : ((X ×ˢ Y).filter fun p => H.Adj p.1 p.2).card + pathCount H x y =
      X.card * Y.card := by
    rw [← hmiss, ← Finset.card_product]
    exact Finset.card_filter_add_card_filter_not _
  have hprod : (X.card + Y.card) * D ≤ D^2 + X.card * Y.card := by
    have hprod' := Nat.mul_le_mul_left (D - X.card) hy
    have hc : X.card + (D - X.card) = D := Nat.add_sub_of_le hx
    calc
      _ = X.card * D + (X.card + (D - X.card)) * Y.card := by rw [hc]; ring
      _ = X.card * D + X.card * Y.card + (D - X.card) * Y.card := by ring
      _ ≤ X.card * D + X.card * Y.card + (D - X.card) * D := Nat.add_le_add_left hprod' _
      _ = (X.card + (D - X.card)) * D + X.card * Y.card := by ring
      _ = _ := by rw [hc]; ring
  have hbudget : (closedConflictSet H e).card + (internalEdges H B).card ≤ B.card * D :=
    closedConflict_card_add_internal_le H e hD
  rw [hSize, Nat.add_mul, Nat.mul_comm (commonCount H x y)] at hbudget
  change (closedConflictSet H e).card ≤ _
  omega

end EN
end
