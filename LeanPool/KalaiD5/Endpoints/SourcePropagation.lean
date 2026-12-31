/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.KalaiD5.Endpoints.SourceNeighbours

/-!
# Support propagation along prism paths of sources

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`,
`mk = Quotient.mk (antipodalSetoid X 5)`. The node `mk H` *omits* the vertex pair `±w` when `w ∉ H`
for every facet `H` of the node; both members `H` and `-H` are quantified, so this says
`w, -w ∉ H`.

* `prismGraph X`: the graph on antipodal facet pairs with edge relation `IsPrismAdjacent`.
* (a) `CentralAt.exists_omittedPair_of_isPrismAdjacent`: if `π, π', π''` are source pairs with
  `π ≠ π''` and `π'` is prism-adjacent to `π` and to `π''`, then the three omit a common pair.
* (b) `CentralAt.exists_omittedPair_of_connected`: all members of a connected set of source pairs
  with at least three members omit a common pair.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### The prism graph -/

/-- **Source squares (e)**: the *prism graph* on the antipodal facet pairs of `X`, whose edges
join prism-adjacent pairs (`IsPrismAdjacent`). The source graph `Γ(𝒜)` of a selection `𝒜` is the
induced graph `(prismGraph X).induce 𝒜`. No hypothesis on `X` is needed: symmetry is
`IsPrismAdjacent.symm`, and the first conjunct of `IsPrismAdjacent` excludes loops. -/
def prismGraph (X : Set E) : SimpleGraph (AntipodalPairs X 5) where
  Adj := IsPrismAdjacent
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Source squares (e)**: the edges of the prism graph are the prism-adjacent pairs. -/
@[simp]
theorem prismGraph_adj (π π' : AntipodalPairs X 5) :
    (prismGraph X).Adj π π' ↔ IsPrismAdjacent π π' :=
  Iff.rfl

/-! ### Private helpers -/

/-- The antipodal face `-G` of a face `G` of a set centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- The antipode of a facet, as a facet. -/
private def negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    {G : Face X // G.rank = 5} :=
  ⟨negFace hc G.val, (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

private theorem mk_negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    (Quotient.mk (antipodalSetoid X 5) (negRk hc G)) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two members of the same antipodal pair are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {G H : {G : Face X // G.rank = 5}}
    (h : Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- If `w, -w ∉ G`, then `w` lies in no facet of the node of `G`. -/
private theorem notMem_of_mk_eq {G H : {G : Face X // G.rank = 5}}
    (h : Quotient.mk (antipodalSetoid X 5) H = Quotient.mk _ G) {w : E}
    (hw : w ∉ (G.val : Set E)) (hw' : -w ∉ (G.val : Set E)) : w ∉ (H.val : Set E) := by
  rcases coe_eq_or_eq_neg h with h | h <;> rw [h]
  · exact hw
  · exact fun hx ↦ hw' (Set.mem_neg.1 hx)

/-- The node `π` omits `w`: `w` lies in no facet of `π`. -/
private def Omits (w : E) (π : AntipodalPairs X 5) : Prop :=
  ∀ H : {H : Face X // H.rank = 5}, Quotient.mk _ H = π → w ∉ (H.val : Set E)

/-- A node omitting `w` omits `-w`, since it contains the antipode of each of its facets. -/
private theorem Omits.neg (hc : CentralAt 0 X) {w : E} {π : AntipodalPairs X 5}
    (h : Omits w π) : Omits (-w) π := fun H hH hw ↦
  h (negRk hc H) ((mk_negRk hc H).trans hH) (show w ∈ -(H.val : Set E) from Set.mem_neg.2 hw)

/-- **Nine pair source (a)**, node form: a source pair omits some vertex of `X`. -/
private theorem exists_omits (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (h18 : (extremePoints ℝ X).ncard = 18) {π : AntipodalPairs X 5} (hπ : IsSourcePair π) :
    ∃ w ∈ extremePoints ℝ X, Omits w π := by
  obtain ⟨F, rfl, hA⟩ := hπ
  obtain ⟨-, w, hw, hwF, hwF', -⟩ := hc.exists_omittedPair_of_source hX h18 hA
  exact ⟨w, hw, fun H hH ↦ notMem_of_mk_eq hH hwF hwF'⟩

/-- A source pair omits only one vertex pair: two vertices of `X` omitted by a source pair are
equal or opposite (last clause of `CentralAt.exists_omittedPair_of_source`). -/
private theorem Omits.eq_or_eq_neg (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (h18 : (extremePoints ℝ X).ncard = 18) {π : AntipodalPairs X 5} (hπ : IsSourcePair π)
    {w w' : E} (hw : w ∈ extremePoints ℝ X) (hw' : w' ∈ extremePoints ℝ X) (h : Omits w π)
    (h' : Omits w' π) : w' = w ∨ w' = -w := by
  obtain ⟨F, rfl, hA⟩ := hπ
  obtain ⟨-, w₀, -, -, -, hcov⟩ := hc.exists_omittedPair_of_source hX h18 hA
  have key : ∀ v ∈ extremePoints ℝ X, Omits v (Quotient.mk _ F) → v = w₀ ∨ v = -w₀ :=
    fun v hv hv' ↦ by
      rcases hcov v hv with h | h | h | h
      · exact absurd h (hv' F rfl)
      · exact absurd h (hv'.neg hc F rfl)
      · exact Or.inl h
      · exact Or.inr h
  rcases key w hw h with rfl | rfl <;> rcases key w' hw' h' with rfl | rfl <;> simp

/-- `(*)` of source propagation (a): if `G'' ∩ G` and `G'' ∩ -G` are squares `C, C'` and
`G''` has eight vertices, then every vertex of `G''` lies in `G` or in `-G`. The two squares are
disjoint because `G ∩ -G = ∅` (`CentralAt.inter_neg_eq_empty`), so their `4 + 4` vertices are all
the vertices of `G''`. -/
private theorem mem_or_neg_mem_of_squares (hX : PolytopeSet X) (hc : CentralAt 0 X)
    {G G'' C C' : Face X} (hGX : (G : Set E) ≠ X)
    (h8 : (extremePoints ℝ (G'' : Set E)).ncard = 8)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4) (hC : (G'' : Set E) ∩ G = C)
    (hC' : (C' : Set E) = (G'' : Set E) ∩ -(G : Set E)) :
    ∀ x ∈ extremePoints ℝ X, x ∈ (G'' : Set E) → x ∈ (G : Set E) ∨ -x ∈ (G : Set E) := by
  intro x hx hxG
  have hmem : ∀ (K : Face X) (y : E),
      y ∈ extremePoints ℝ (K : Set E) ↔ y ∈ (K : Set E) ∧ y ∈ extremePoints ℝ X :=
    fun K y ↦ Set.ext_iff.1 K.isFaceOf.extremePoints_eq y
  have hCG : ∀ y ∈ extremePoints ℝ (C : Set E), y ∈ (G'' : Set E) ∧ y ∈ (G : Set E) :=
    fun y hy ↦ by
      have := extremePoints_subset hy
      rwa [← hC] at this
  have hC'G : ∀ y ∈ extremePoints ℝ (C' : Set E), y ∈ (G'' : Set E) ∧ y ∈ -(G : Set E) :=
    fun y hy ↦ by
      have := extremePoints_subset hy
      rwa [hC'] at this
  have hsub : extremePoints ℝ (C : Set E) ∪ extremePoints ℝ (C' : Set E) ⊆
      extremePoints ℝ (G'' : Set E) := by
    rintro y (hy | hy)
    · exact (hmem G'' y).2 ⟨(hCG y hy).1, ((hmem C y).1 hy).2⟩
    · exact (hmem G'' y).2 ⟨(hC'G y hy).1, ((hmem C' y).1 hy).2⟩
  have hdisj : Disjoint (extremePoints ℝ (C : Set E)) (extremePoints ℝ (C' : Set E)) := by
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    have h : y ∈ (G : Set E) ∩ -(G : Set E) := ⟨(hCG y hy).2, (hC'G y hy').2⟩
    exact Set.eq_empty_iff_forall_notMem.1 (hc.inter_neg_eq_empty G.isFaceOf hGX) y h
  have hfin := (G''.isFaceOf.polytopeSet hX).extremePoints_finite
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [ncard_union_eq hdisj (hfin.subset (subset_union_left.trans hsub))
      (hfin.subset (subset_union_right.trans hsub)), hC4, hC'4, h8]) hfin
  have hxV : x ∈ extremePoints ℝ (G'' : Set E) := (hmem G'' x).2 ⟨hxG, hx⟩
  rw [← heq] at hxV
  rcases hxV with hy | hy
  · exact Or.inl (hCG x hy).2
  · exact Or.inr (Set.mem_neg.1 (hC'G x hy).2)

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-! ### (a): three source pairs along a prism path -/

omit [FiniteDimensional ℝ E] in
/-- **Source propagation (a)**: let `π, π', π''` be source pairs with `π ≠ π''` such that
`π'` is prism-adjacent to `π` and to `π''`. Then some vertex pair `±w` of `X` is omitted by all
three: `w` lies in no facet of `π`, `π'` or `π''`.

With `π' = {F, -F}`, the neighbours are `π = {G, -G}` and `π'' = {G'', -G''}` across ridges
`R ≠ R''` of `F` with six vertices (`isPrismAdjacent_mk_iff`, `existsUnique_ridge_neighbour`);
`R ∩ R''` is a square `C` and `V(F) = V(R) ∪ V(R'')`
(`PolytopeSet.exists_square_eq_inter_of_typeA`). As `π` and `π''` are not prism-adjacent
(`not_isPrismAdjacent_of_isSourcePair`), `G'' ∩ G = C` and `G'' ∩ -G` is a square
(`inter_eq_square_of_not_prism`), so every vertex of `G''` lies in `G` or `-G`. The omitted pair
`±w` of `G` (`exists_omittedPair_of_source`) therefore avoids `G''`, and it avoids `F` because
`V(F) ⊆ G ∪ G''`. `G ≠ G''` follows from
`π ≠ π''`, and `inter_eq_square_of_not_prism` does not ask for `G ≠ -G''`. -/
theorem exists_omittedPair_of_isPrismAdjacent (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' π'' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π')
    (hπ'' : IsSourcePair π'') (hne : π ≠ π'') (h : IsPrismAdjacent π' π)
    (h' : IsPrismAdjacent π' π'') :
    ∃ w ∈ extremePoints ℝ X, ∀ H : {H : Face X // H.rank = 5},
      (Quotient.mk _ H = π ∨ Quotient.mk _ H = π' ∨ Quotient.mk _ H = π'') →
        w ∉ (H.val : Set E) := by
  have hnot := not_isPrismAdjacent_of_isSourcePair hX hfull hc h5 h18 hπ' h' h
  obtain ⟨F, rfl⟩ := Quotient.exists_rep π'
  obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩ :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 F.property _).1 h
  obtain ⟨R'', G'', hR'', hR''F, hR''6, hR''G'', hG''F, rfl⟩ :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 F.property _).1 h'
  have hFA := (isSourcePair_mk_iff F).1 hπ'
  have hGA := (isSourcePair_mk_iff G).1 hπ
  have hG''A := (isSourcePair_mk_iff G'').1 hπ''
  have hGG'' : G.val ≠ G''.val := fun e ↦ hne (congrArg (Quotient.mk _) (Subtype.ext e))
  -- the two ridges differ, since the neighbour across a ridge is unique
  have hRR'' : R ≠ R'' := by
    rintro rfl
    exact hGG'' ((existsUnique_ridge_neighbour hX hfull (by omega) (F := F.val) (R := R)
      (F.property.trans h5.symm) (by rw [h5]; omega) hRF).unique
          ⟨G.property.trans h5.symm, hRG, hGF⟩
      ⟨G''.property.trans h5.symm, hR''G'', hG''F⟩)
  -- the square `C = R ∩ R''` and `V(F) = V(R) ∪ V(R'')`
  obtain ⟨C, hC, hC4, hCRR, hVF⟩ :=
    hX.exists_square_eq_inter_of_typeA F.property hFA hR hR'' hRF hR''F hR6 hR''6 hRR''
  have hmemC : ∀ x ∈ (C : Set E), x ∈ (R : Set E) ∧ x ∈ (R'' : Set E) := fun x hx ↦ by
    rwa [hCRR] at hx
  -- `G'' ∩ G = C` and `G'' ∩ -G` is a square
  obtain ⟨hI₁, C', -, hC'4,
      hI₂⟩ := inter_eq_square_of_not_prism hX hfull hc h5 h18 G''.property G.property
    hG''A hGA hGG''
    (fun R₁ hR₁ hR₁6 ↦ ⟨fun e ↦ hnot ⟨hne.symm, G'', G, rfl, rfl, R₁, hR₁, hR₁6, e⟩,
      fun e ↦ hnot ⟨hne.symm, G'', negRk hc G, rfl, mk_negRk hc G, R₁, hR₁, hR₁6, e⟩⟩)
    hC hC4 (fun x hx ↦ hR''G'' (hmemC x hx).2) (fun x hx ↦ hRG (hmemC x hx).1)
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hGX := G.val.coe_ne_of_rank_eq_finrank (G.property.trans hd.symm) (by omega)
  have hcov := mem_or_neg_mem_of_squares hX hc hGX (exists_omittedPair_of_source hX hc h18 hG''A).1
    hC4 hC'4 hI₁ hI₂
  -- the omitted pair `±w` of `G` avoids `G''` and `F`
  obtain ⟨-, w, hw, hwG, hwG', -⟩ := exists_omittedPair_of_source hX hc h18 hGA
  have hnw : -w ∈ extremePoints ℝ X := by
    rw [← hc.neg_extremePoints]
    exact Set.neg_mem_neg.2 hw
  have hwG'' : w ∉ (G''.val : Set E) := fun hx ↦ (hcov w hw hx).elim hwG hwG'
  have hnwG'' : -w ∉ (G''.val : Set E) := fun hx ↦
    (hcov (-w) hnw hx).elim hwG' fun h ↦ hwG (by rwa [neg_neg] at h)
  have hFcov : ∀ x ∈ extremePoints ℝ X, x ∈ (F.val : Set E) →
      x ∈ (G.val : Set E) ∨ x ∈ (G''.val : Set E) := fun x hx hxF ↦ by
    have hxV : x ∈ extremePoints ℝ (F.val : Set E) :=
      (Set.ext_iff.1 F.val.isFaceOf.extremePoints_eq x).2 ⟨hxF, hx⟩
    rw [hVF] at hxV
    rcases hxV with hxV | hxV
    · exact Or.inl (hRG (extremePoints_subset hxV))
    · exact Or.inr (hR''G'' (extremePoints_subset hxV))
  refine ⟨w, hw, fun H hH ↦ ?_⟩
  rcases hH with hH | hH | hH
  · exact notMem_of_mk_eq hH hwG hwG'
  · exact notMem_of_mk_eq hH (fun hx ↦ (hFcov w hw hx).elim hwG hwG'')
      (fun hx ↦ (hFcov (-w) hnw hx).elim hwG' hnwG'')
  · exact notMem_of_mk_eq hH hwG'' hnwG''

/-! ### (b): connected sets of source pairs -/

omit [FiniteDimensional ℝ E] in
/-- **Source propagation (b)**: all members of a connected set `K` of source pairs with at
least three members omit a common vertex pair `±w`: `w` lies in no facet of a member of `K`.

Two prism-adjacent members `π, π'` of `K` omit a common pair: the first step out of `{π, π'}` of a
walk to a third member gives a member `ν ∉ {π, π'}` prism-adjacent to `π` or `π'`, and (a) applies
to `(ν, π, π')` or to `(π, π', ν)` (`SimpleGraph.Walk.exists_boundary_dart`). A source pair omits
only one vertex pair (`exists_omittedPair_of_source`), so the omitted pair of a fixed member
propagates along walks of the induced graph. The component clause is the case of a component of the
source graph. -/
theorem exists_omittedPair_of_connected (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {K : Set (AntipodalPairs X 5)} (hK : ∀ π ∈ K, IsSourcePair π) (h3 : 3 ≤ K.ncard)
    (hconn : ((prismGraph X).induce K).Connected) :
    ∃ w ∈ extremePoints ℝ X, ∀ H : {H : Face X // H.rank = 5},
      Quotient.mk _ H ∈ K → w ∉ (H.val : Set E) := by
  -- two prism-adjacent members of `K` omit a common pair
  have hedge : ∀ u v : K, ((prismGraph X).induce K).Adj u v →
      ∃ w ∈ extremePoints ℝ X, Omits w u.val ∧ Omits w v.val := by
    intro u v huv
    have huv' : IsPrismAdjacent u.val v.val := huv
    obtain ⟨ρ, hρK, hρu, hρv⟩ : ∃ ρ ∈ K, ρ ≠ u.val ∧ ρ ≠ v.val := by
      by_contra! hcon
      have hsub : K ⊆ {u.val, v.val} := fun ρ hρ ↦ by
        by_cases hρu : ρ = u.val
        · exact Or.inl hρu
        · exact Or.inr (hcon ρ hρ hρu)
      have := (ncard_le_ncard hsub).trans (ncard_insert_le _ _)
      rw [ncard_singleton] at this
      omega
    obtain ⟨p⟩ := hconn.preconnected u ⟨ρ, hρK⟩
    obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart {u, v} (Or.inl rfl) fun hρ ↦ by
      rcases hρ with hρ | hρ
      exacts [hρu (congrArg Subtype.val hρ), hρv (congrArg Subtype.val hρ)]
    have hadj : IsPrismAdjacent d.fst.val d.snd.val := d.adj
    have hνu : d.snd.val ≠ u.val := fun e ↦ hd' (Or.inl (Subtype.ext e))
    have hνv : d.snd.val ≠ v.val := fun e ↦ hd' (Or.inr (Subtype.ext e))
    rcases hd with hd | hd
    · -- the step leaves `u`: apply (a) to `(ν, u, v)`
      rw [hd] at hadj
      obtain ⟨w, hw, hw'⟩ := exists_omittedPair_of_isPrismAdjacent hX hfull hc h5 h18
        (hK _ d.snd.property) (hK _ u.property) (hK _ v.property) hνv hadj huv'
      exact ⟨w, hw, fun H hH ↦ hw' H (Or.inr (Or.inl hH)), fun H hH ↦ hw' H (Or.inr (Or.inr hH))⟩
    · -- the step leaves `v`: apply (a) to `(u, v, ν)`
      rw [hd] at hadj
      obtain ⟨w, hw, hw'⟩ := exists_omittedPair_of_isPrismAdjacent hX hfull hc h5 h18
        (hK _ u.property) (hK _ v.property) (hK _ d.snd.property) hνu.symm huv'.symm hadj
      exact ⟨w, hw, fun H hH ↦ hw' H (Or.inl hH), fun H hH ↦ hw' H (Or.inr (Or.inl hH))⟩
  -- the omitted pair of a fixed member propagates along walks
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀, hu₀⟩ := exists_omits hX hc h18 (hK _ u₀.property)
  have hprop : ∀ {u v : K}, ((prismGraph X).induce K).Walk u v → Omits w₀ u.val →
      Omits w₀ v.val := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      obtain ⟨w, hw, hwa, hwb⟩ := hedge a b hab
      apply ih
      rcases Omits.eq_or_eq_neg hX hc h18 (hK _ a.property) hw₀ hw ha hwa with rfl | rfl
      · exact hwb
      · have := hwb.neg hc
        rwa [neg_neg] at this
  refine ⟨w₀, hw₀, fun H hH ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected u₀ ⟨_, hH⟩
  exact hprop p hu₀ H rfl

end CentralAt

end KalaiD5
