/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/SurfaceTriangulation/Orientability.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.SimplicialComplexOrientability
public import LeanPool.SteffenPolyhedron.PaperLib.SurfaceTriangulationBasic

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Order-Free Combinatorial Orientability, Surface Types, and the Euler Bound

Order-free combinatorial orientability for abstract simplicial complexes, its equivalence with
`IsOrientablePseudomanifold 2` on linearly ordered surface triangulations, combinatorial
surface-type predicates (sphere, disk, projective plane, Möbius band, torus), and the (Lean with
standard axioms) spanning-tree/dual-graph proof that every closed surface triangulation satisfies
$\chi(K) \le 2$.

## Main declarations

- `AbstractSimplicialComplex.IsCombinatoriallyOrientable`,
  `AbstractSimplicialComplex.isCombinatoriallyOrientable_iff_isOrientablePseudomanifold`.
- `AbstractSimplicialComplex.IsSphereTriangulation`,
  `AbstractSimplicialComplex.IsDiskTriangulation`,
  `AbstractSimplicialComplex.IsProjectivePlaneTriangulation`,
  `AbstractSimplicialComplex.IsMobiusBandTriangulation`,
  `AbstractSimplicialComplex.IsTorusTriangulation`.
- `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.eulerChar_le_two`.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Order-free combinatorial orientability -/

section CombinatorialOrientability

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_third_of_card_three [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] : (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  exact ⟨hsub.1, hsub.2, hcσ⟩

private lemma pair_eq_pair_iff [DecidableEq ι] {a b c d : ι} :
    ({a, b} : Finset ι) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  ⟨fun h ↦ by
    have ha : a ∈ ({c, d} : Finset ι) := h ▸ by simp
    have hb : b ∈ ({c, d} : Finset ι) := h ▸ by simp
    have hc : c ∈ ({a, b} : Finset ι) := h.symm ▸ by simp
    have hd : d ∈ ({a, b} : Finset ι) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; tauto,
   fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Finset.pair_comm _ _)⟩

/-- An abstract simplicial complex `K` is combinatorially orientable in dimension `2` if there
exists an alternating boolean orientation `o : ι → ι → ι → Bool` on ordered triples of its
$2$-simplices assigning opposite orientations across every shared edge. -/
def IsCombinatoriallyOrientable (K : AbstractSimplicialComplex ι) : Prop :=
  ∃ o : ι → ι → ι → Bool,
    (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
      o b a c = !o a b c ∧ o a c b = !o a b c) ∧
    (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
      o a b c ≠ o a b d)
theorem isCombinatoriallyOrientable_def (K : AbstractSimplicialComplex ι) :
    K.IsCombinatoriallyOrientable ↔
      ∃ o : ι → ι → ι → Bool,
        (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
          o b a c = !o a b c ∧ o a c b = !o a b c) ∧
        (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
          (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
          o a b c ≠ o a b d) := by rfl
@[simp, grind =]
theorem isCombinatoriallyOrientable_iff :
    K.IsCombinatoriallyOrientable ↔
      ∃ o : ι → ι → ι → Bool,
        (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
          o b a c = !o a b c ∧ o a c b = !o a b c) ∧
        (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
          (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
          o a b c ≠ o a b d) := by rfl

theorem isCombinatoriallyOrientable_iff_finset [DecidableEq ι] :
    K.IsCombinatoriallyOrientable ↔
      ∃ o : ι → ι → ι → Bool,
        (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
          o b a c = !o a b c ∧ o a c b = !o a b c) ∧
        (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
          ({a, b, c} : Finset ι) ∈ K → ({a, b, d} : Finset ι) ∈ K → o a b c ≠ o a b d) := by
  have htriple : ∀ a b c : ι, (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) ↔ ({a, b, c} : Finset ι) ∈ K :=
    fun a b c ↦ ⟨fun ⟨σ, hσ, hset⟩ ↦ by
      rwa [← Finset.coe_inj.mp (by simpa using hset : (σ : Set ι) = ↑({a, b, c} : Finset ι))],
      fun h ↦ ⟨{a, b, c}, h, by simp⟩⟩
  simp_rw [isCombinatoriallyOrientable_iff, htriple]

private lemma isCombinatoriallyOrientable_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (hL : L.IsCombinatoriallyOrientable) : K.IsCombinatoriallyOrientable := by
  classical
  obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp hL
  have hi := EquivLike.injective e
  refine isCombinatoriallyOrientable_iff_finset.mpr ⟨fun a b c ↦ o (e a) (e b) (e c),
    fun a b c hab hbc hac hm ↦ halt _ _ _ (hi.ne hab) (hi.ne hbc) (hi.ne hac)
      (by simpa [Finset.image_insert] using (e.image_mem_iff {a, b, c}).mpr hm),
    fun a b c d hab hac hbc had hbd hcd h1 h2 ↦ hcompat _ _ _ _ (hi.ne hab) (hi.ne hac) (hi.ne hbc)
      (hi.ne had) (hi.ne hbd) (hi.ne hcd)
      (by simpa [Finset.image_insert] using (e.image_mem_iff {a, b, c}).mpr h1)
      (by simpa [Finset.image_insert] using (e.image_mem_iff {a, b, d}).mpr h2)⟩

theorem isCombinatoriallyOrientable_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable :=
  ⟨isCombinatoriallyOrientable_of_simplicialEquiv e,
    isCombinatoriallyOrientable_of_simplicialEquiv e.symm⟩

private lemma vertexEmbedding_triple [LinearOrder ι] (σ : RealizationCell K 2) {x y z : ι}
    (hxy : x < y) (hyz : y < z) (heq : σ.1.1 = {x, y, z}) :
    σ.vertexEmbedding 0 = x ∧ σ.vertexEmbedding 1 = y ∧ σ.vertexEmbedding 2 = z := by
  let g : Fin 3 → ι := ![x, y, z]
  have hmono : StrictMono g :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> [exact hxy; exact hyz]
  have himg : Finset.univ.image σ.vertexEmbedding = Finset.univ.image g := by
    rw [σ.image_vertexEmbedding, heq]; ext w; simp [g, Fin.exists_fin_succ, eq_comm]
  have hfg : ∀ i, ∃ j, σ.vertexEmbedding i = g j := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem σ.vertexEmbedding (Finset.mem_univ i))
    exact ⟨j, hj.symm⟩
  let eFun : Fin 3 → Fin 3 := fun i ↦ (hfg i).choose
  have he : ∀ i, g (eFun i) = σ.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by
    by_contra hnot
    have hgle := hmono.monotone (le_of_not_gt hnot)
    rw [he, he] at hgle; exact not_lt_of_ge hgle (σ.strictMono_vertexEmbedding hij)
  have hall : ∀ i, σ.vertexEmbedding i = g i := fun i ↦ by rw [← he i, hem.eq_id, id]
  exact ⟨hall 0, hall 1, hall 2⟩

private lemma boundary_apply_interior_edge [LinearOrder ι]
    (c : TauCeti.OrderedSimplicialChain K ℤ 2) (e : RealizationCell K 1)
    (σ₁ σ₂ : RealizationCell K 2) (hne : σ₁ ≠ σ₂) (j₁ j₂ : Fin 3)
    (hf₁ : σ₁.face j₁ = e) (hf₂ : σ₂.face j₂ = e)
    (honly : ∀ σ : RealizationCell K 2, e.1.1 ⊆ σ.1.1 → σ = σ₁ ∨ σ = σ₂) :
    TauCeti.OrderedSimplicialChain.boundary ℤ 1 c e =
      (-1 : ℤ) ^ (j₁ : ℕ) * c σ₁ + (-1 : ℤ) ^ (j₂ : ℕ) * c σ₂ := by
  classical
  let S : Finset (RealizationCell K 2) := c.support ∪ {σ₁, σ₂}
  have hc_sum : (∑ σ ∈ S, c σ • Finsupp.single σ (1 : ℤ)) = c := by
    ext τ; rw [Finsupp.finsetSum_apply]
    by_cases hτ : τ ∈ S
    · rw [Finset.sum_eq_single τ (fun σ _ hστ ↦ by simp [hστ]) (fun h ↦ (h hτ).elim)]; simp
    · rw [Finset.sum_eq_zero fun σ hσ ↦ by have hστ : σ ≠ τ := fun h ↦ hτ (h ▸ hσ); simp [hστ]]
      exact (Finsupp.notMem_support_iff.mp fun hm ↦ hτ (Finset.mem_union_left _ hm)).symm
  have hzero : ∀ σ ∈ S, σ ≠ σ₁ ∧ σ ≠ σ₂ →
      TauCeti.OrderedSimplicialChain.boundary ℤ 1 (c σ • Finsupp.single σ (1 : ℤ)) e = 0 :=
    fun σ _ hnot ↦ by
      rw [map_zsmul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ σ e
          (fun hsub ↦ (honly σ hsub).elim hnot.1 hnot.2), smul_zero]
  have hmap := congrArg (fun x ↦ TauCeti.OrderedSimplicialChain.boundary ℤ 1 x e) hc_sum.symm
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_add σ₁ σ₂ hne hzero
    (fun h ↦ (h (by simp [S])).elim) (fun h ↦ (h (by simp [S])).elim)] at hmap
  simp only [map_zsmul, TauCeti.OrderedSimplicialChain.boundary_single_one,
    Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id] at hmap
  rw [← hf₁, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hf₁,
    ← hf₂, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hf₂] at hmap
  exact hmap.trans (by ring)

private def boolSign (b : Bool) : ℤ := if b then 1 else -1
private def invParity [LinearOrder ι] (a b c : ι) : Bool :=
  xor (xor (decide (b < a)) (decide (c < a))) (decide (c < b))

private lemma invParity_swap12 [LinearOrder ι] {a b c : ι} (hab : a ≠ b) :
    invParity b a c = !invParity a b c := by
  have hlt : decide (a < b) = !decide (b < a) := by
    rcases lt_or_gt_of_ne hab with h | h <;> simp [h, not_lt_of_gt h]
  simp only [invParity, hlt]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (c < b) <;> decide

private lemma invParity_swap23 [LinearOrder ι] {a b c : ι} (hbc : b ≠ c) :
    invParity a c b = !invParity a b c := by
  have hlt : decide (b < c) = !decide (c < b) := by
    rcases lt_or_gt_of_ne hbc with h | h <;> simp [h, not_lt_of_gt h]
  simp only [invParity, hlt]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (c < b) <;> decide

private lemma face_sign_eq [LinearOrder ι] {o : ι → ι → ι → Bool}
    (halt : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
      o b a c = !o a b c ∧ o a c b = !o a b c)
    {a b c : ι} (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c)
    (σ : RealizationCell K 2) (hσ : σ.1.1 = {a, b, c})
    (e : RealizationCell K 1) (he : e.1.1 = {a, b}) :
    ∃ j : Fin 3, σ.face j = e ∧
      (-1 : ℤ) ^ (j : ℕ) *
        boolSign (o (σ.vertexEmbedding 0) (σ.vertexEmbedding 1) (σ.vertexEmbedding 2)) =
        boolSign (o a b c) := by
  have hmem : ({a, b, c} : Finset ι) ∈ K := hσ ▸ σ.1.2
  have hmem_acb : ({a, c, b} : Finset ι) ∈ K := by convert hmem using 1; ext x; simp; tauto
  have herase : ({a, b, c} : Finset ι).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hxc, hx⟩ ↦ hx.elim Or.inl (fun h ↦ h.elim Or.inr (fun hc ↦ (hxc hc).elim)),
      fun hx ↦ hx.elim (fun h ↦ ⟨h ▸ hac, Or.inl h⟩) (fun h ↦ ⟨h ▸ hbc, Or.inr (Or.inl h)⟩)⟩
  rcases lt_or_gt_of_ne hac with hca_gt | hca_lt
  · rcases lt_or_gt_of_ne hbc with hcb_gt | hcb_lt
    · obtain ⟨h0, h1, h2⟩ := vertexEmbedding_triple σ hab hcb_gt hσ
      refine ⟨2, RealizationCell.ext (by rw [RealizationCell.face_val, hσ, he, h2, herase]), ?_⟩
      rw [h0, h1, h2]; norm_num
    · obtain ⟨h0, h1, h2⟩ := vertexEmbedding_triple σ hca_gt hcb_lt
        (hσ.trans (by ext x; simp; tauto))
      refine ⟨1, RealizationCell.ext (by rw [RealizationCell.face_val, hσ, he, h1, herase]), ?_⟩
      rw [h0, h1, h2, (halt a b c hab.ne hbc hac hmem).2]; cases o a b c <;> decide
  · obtain ⟨h0, h1, h2⟩ := vertexEmbedding_triple σ hca_lt hab (hσ.trans (by ext x; simp; tauto))
    refine ⟨0, RealizationCell.ext (by rw [RealizationCell.face_val, hσ, he, h0, herase]), ?_⟩
    rw [h0, h1, h2, (halt a c b hac hbc.symm hab.ne hmem_acb).1,
      (halt a b c hab.ne hbc hac hmem).2, Bool.not_not]; norm_num

private lemma incidentFacets_eq_pair (hfin : K.faces.Finite) {ρ t₁ t₂ : Finset ι}
    (hinc2 : (K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2)
    (hne : t₁ ≠ t₂) (h1 : t₁ ∈ K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ)
    (h2 : t₂ ∈ K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ) :
    K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ = {t₁, t₂} := by
  have hsub : ({t₁, t₂} : Set (Finset ι)) ⊆ K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ :=
    fun _ hx ↦ hx.elim (· ▸ h1) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ h2)
  refine (Set.eq_of_subset_of_ncard_le hsub ?_
    (PreAbstractSimplicialComplex.finite_incidentFacets_of_finite_faces hfin 2 ρ)).symm
  have hn : (K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).ncard = 2 := by
    simpa [Set.ncard_def] using congrArg ENat.toNat hinc2
  rw [hn, Set.ncard_pair hne]

private lemma only_two_cells_of_incident {e : RealizationCell K 1} {σ₁ σ₂ : RealizationCell K 2}
    (hinc_eq : K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1 = {σ₁.1.1, σ₂.1.1})
    (σ : RealizationCell K 2) (hsub : e.1.1 ⊆ σ.1.1) : σ = σ₁ ∨ σ = σ₂ :=
  (hinc_eq ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨σ.1.2, hsub, σ.2⟩ :
      σ.1.1 ∈ ({σ₁.1.1, σ₂.1.1} : Set (Finset ι))).elim
    (fun h1 ↦ Or.inl (RealizationCell.ext h1))
    (fun h2 ↦ Or.inr (RealizationCell.ext (Set.mem_singleton_iff.mp h2)))

/-- On any surface triangulation with a linear order on vertices, order-free combinatorial
orientability is equivalent to `IsOrientablePseudomanifold 2`. -/
theorem isCombinatoriallyOrientable_iff_isOrientablePseudomanifold [LinearOrder ι]
    (hK : K.IsSurfaceTriangulation) :
    K.IsCombinatoriallyOrientable ↔ K.IsOrientablePseudomanifold 2 := by
  classical
  have _ : Finite ι := hK.finite; have hfin : K.faces.Finite := hK.finite_faces
  have hweak : K.IsWeakPseudomanifold 2 := hK.isWeakPseudomanifold_two
  have hsign0 : ∀ b₁ b₂ : Bool, boolSign b₁ + boolSign b₂ = 0 ↔ b₁ ≠ b₂ := fun b₁ b₂ ↦ by
    cases b₁ <;> cases b₂ <;> decide
  rw [isCombinatoriallyOrientable_iff_finset, isOrientablePseudomanifold_iff]
  constructor
  · rintro ⟨o, halt, hcompat⟩
    let _ : Finite (RealizationCell K 2) := finite_realizationCell_of_finite hfin
    let _ := Fintype.ofFinite (RealizationCell K 2)
    let c : TauCeti.OrderedSimplicialChain K ℤ 2 := Finsupp.equivFunOnFinite.symm fun σ ↦
      boolSign (o (σ.vertexEmbedding 0) (σ.vertexEmbedding 1) (σ.vertexEmbedding 2))
    refine ⟨hweak, hfin, c, isFundamentalChain_iff.mpr ⟨fun σ ↦ ?_, fun e he ↦ ?_⟩⟩
    · change boolSign _ = 1 ∨ boolSign _ = -1
      cases o (σ.vertexEmbedding 0) (σ.vertexEmbedding 1) (σ.vertexEmbedding 2) <;> simp [boolSign]
    · rw [outBoundary_succ]
      obtain ⟨-, hinc2⟩ := PreAbstractSimplicialComplex.isInteriorRidge_iff.mp
        (isInteriorRidge_iff.mp he)
      obtain ⟨t₁, t₂, htne, hinc_eq⟩ := Set.encard_eq_two.mp hinc2
      obtain ⟨ht₁K, ht₁sub, ht₁card⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
        (hinc_eq.symm ▸ Set.mem_insert t₁ {t₂})
      obtain ⟨ht₂K, ht₂sub, ht₂card⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
        (hinc_eq.symm ▸ Set.mem_insert_of_mem t₁ (Set.mem_singleton t₂))
      let σ₁ : RealizationCell K 2 := ⟨⟨t₁, ht₁K⟩, ht₁card⟩
      let σ₂ : RealizationCell K 2 := ⟨⟨t₂, ht₂K⟩, ht₂card⟩
      let a := e.vertexEmbedding 0; let b := e.vertexEmbedding 1
      have hab : a < b := e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
      have he_eq : e.1.1 = {a, b} := by
        rw [← e.image_vertexEmbedding]; ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, a, b]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
          fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
      obtain ⟨c₁, hc₁a, hc₁b, hσ₁eq⟩ := exists_third_of_card_three hab.ne (he_eq ▸ ht₁sub) ht₁card
      obtain ⟨c₂, hc₂a, hc₂b, hσ₂eq⟩ := exists_third_of_card_three hab.ne (he_eq ▸ ht₂sub) ht₂card
      obtain ⟨j₁, hf₁, hs₁⟩ := face_sign_eq halt hab hc₁a.symm hc₁b.symm σ₁ hσ₁eq.symm e he_eq
      obtain ⟨j₂, hf₂, hs₂⟩ := face_sign_eq halt hab hc₂a.symm hc₂b.symm σ₂ hσ₂eq.symm e he_eq
      rw [boundary_apply_interior_edge c e σ₁ σ₂ (fun h ↦ htne (congrArg (fun x ↦ x.1.1) h))
        j₁ j₂ hf₁ hf₂ (only_two_cells_of_incident hinc_eq)]
      change (-1 : ℤ) ^ (j₁ : ℕ) * boolSign _ + (-1 : ℤ) ^ (j₂ : ℕ) * boolSign _ = 0
      rw [hs₁, hs₂, hsign0]
      exact hcompat a b c₁ c₂ hab.ne hc₁a.symm hc₁b.symm hc₂a.symm hc₂b.symm
        (fun h ↦ htne (hσ₁eq.symm.trans (h ▸ hσ₂eq))) (hσ₁eq.symm ▸ ht₁K) (hσ₂eq.symm ▸ ht₂K)
  · rintro ⟨-, -, c, hc⟩
    obtain ⟨hcoeff, hbdry⟩ := isFundamentalChain_iff.mp hc
    let o : ι → ι → ι → Bool := fun a b c' ↦
      if hmem : ({a, b, c'} : Finset ι) ∈ K ∧ ({a, b, c'} : Finset ι).card = 3 then
        xor (decide (c ⟨⟨{a, b, c'}, hmem.1⟩, hmem.2⟩ = 1)) (invParity a b c')
      else false
    have halt : ∀ a b c' : ι, a ≠ b → b ≠ c' → a ≠ c' → ({a, b, c'} : Finset ι) ∈ K →
        o b a c' = !o a b c' ∧ o a c' b = !o a b c' := by
      intro a b c' hab hbc hac hmem
      have hs1 : ({b, a, c'} : Finset ι) = {a, b, c'} := by ext x; simp; tauto
      have hs2 : ({a, c', b} : Finset ι) = {a, b, c'} := by ext x; simp; tauto
      have hm0 : ({a, b, c'} : Finset ι) ∈ K ∧ ({a, b, c'} : Finset ι).card = 3 :=
        ⟨hmem, card_triple hab hac hbc⟩
      have hm1 := hs1 ▸ hm0; have hm2 := hs2 ▸ hm0
      have hc1 : (⟨⟨{b, a, c'}, hm1.1⟩, hm1.2⟩ : RealizationCell K 2) = ⟨⟨_, hm0.1⟩, hm0.2⟩ :=
        RealizationCell.ext hs1
      have hc2 : (⟨⟨{a, c', b}, hm2.1⟩, hm2.2⟩ : RealizationCell K 2) = ⟨⟨_, hm0.1⟩, hm0.2⟩ :=
        RealizationCell.ext hs2
      constructor
      · simp only [o, dite_eq_left hm1, dite_eq_left hm0, hc1, invParity_swap12 hab]
        cases decide (c ⟨⟨{a, b, c'}, hm0.1⟩, hm0.2⟩ = 1) <;> cases invParity a b c' <;> decide
      · simp only [o, dite_eq_left hm2, dite_eq_left hm0, hc2, invParity_swap23 hbc]
        cases decide (c ⟨⟨{a, b, c'}, hm0.1⟩, hm0.2⟩ = 1) <;> cases invParity a b c' <;> decide
    have hbool_eq : ∀ σ : RealizationCell K 2,
        boolSign (o (σ.vertexEmbedding 0) (σ.vertexEmbedding 1) (σ.vertexEmbedding 2)) = c σ := by
      intro σ
      have h01 := σ.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
      have h12 := σ.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
      have hset : ({σ.vertexEmbedding 0, σ.vertexEmbedding 1, σ.vertexEmbedding 2} : Finset ι) =
          σ.1.1 := by
        rw [← σ.image_vertexEmbedding]; ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
        · rcases hx with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
        · fin_cases i <;>
            [exact Or.inl hi.symm; exact Or.inr (Or.inl hi.symm); exact Or.inr (Or.inr hi.symm)]
      have hm : ({σ.vertexEmbedding 0, σ.vertexEmbedding 1, σ.vertexEmbedding 2} : Finset ι) ∈ K ∧
          ({σ.vertexEmbedding 0, σ.vertexEmbedding 1, σ.vertexEmbedding 2} : Finset ι).card = 3 :=
        ⟨hset ▸ σ.1.2, hset ▸ σ.2⟩
      have hcell : (⟨⟨_, hm.1⟩, hm.2⟩ : RealizationCell K 2) = σ := RealizationCell.ext hset
      have hinv : invParity (σ.vertexEmbedding 0) (σ.vertexEmbedding 1)
          (σ.vertexEmbedding 2) = false := by
        simp [invParity, not_lt_of_gt h01, not_lt_of_gt h12, not_lt_of_gt (h01.trans h12)]
      simp only [o, dite_eq_left hm, hcell, hinv, Bool.xor_false]
      rcases hcoeff σ with h1 | hm1 <;> [simp [h1, boolSign]; simp [hm1, boolSign]]
    have hcompat_lt : ∀ a b c₁ c₂ : ι, a < b → a ≠ c₁ → b ≠ c₁ → a ≠ c₂ → b ≠ c₂ → c₁ ≠ c₂ →
        ({a, b, c₁} : Finset ι) ∈ K → ({a, b, c₂} : Finset ι) ∈ K → o a b c₁ ≠ o a b c₂ := by
      intro a b c₁ c₂ hab hac₁ hbc₁ hac₂ hbc₂ hcne hmem₁ hmem₂
      let σ₁ : RealizationCell K 2 := ⟨⟨{a, b, c₁}, hmem₁⟩, card_triple hab.ne hac₁ hbc₁⟩
      let σ₂ : RealizationCell K 2 := ⟨⟨{a, b, c₂}, hmem₂⟩, card_triple hab.ne hac₂ hbc₂⟩
      have hne' : σ₁.1.1 ≠ σ₂.1.1 := fun heq ↦ by
        have hm : c₁ ∈ ({a, b, c₂} : Finset ι) := by
          have h1 : c₁ ∈ σ₁.1.1 := by simp [σ₁]
          rwa [heq] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | h' <;> [exact hac₁ rfl; exact hbc₁ rfl; exact hcne h']
      have hedgeK : ({a, b} : Finset ι) ∈ K := (K.isRelLowerSet_faces hmem₁).2
        (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty a {b})
      let e : RealizationCell K 1 := ⟨⟨{a, b}, hedgeK⟩, Finset.card_pair hab.ne⟩
      have hinc1 : σ₁.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1 :=
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨hmem₁, by simp [e, σ₁, Finset.insert_subset_iff], σ₁.2⟩
      have hinc2' : σ₂.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1 :=
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨hmem₂, by simp [e, σ₂, Finset.insert_subset_iff], σ₂.2⟩
      have hinc2 : (K.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1).encard = 2 :=
        le_antisymm ((PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
          (isWeakPseudomanifold_iff.mp hweak)).2
          (PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hedgeK, Finset.card_pair hab.ne⟩))
          (Set.encard_pair hne' ▸ Set.encard_mono fun _ hx ↦
            hx.elim (· ▸ hinc1) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hinc2'))
      have hbd0 := hbdry e (isInteriorRidge_iff.mpr
        (PreAbstractSimplicialComplex.isInteriorRidge_iff.mpr
          ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hedgeK, Finset.card_pair hab.ne⟩, hinc2⟩))
      rw [outBoundary_succ] at hbd0
      obtain ⟨j₁, hf₁, hs₁⟩ := face_sign_eq halt hab hac₁ hbc₁ σ₁ rfl e rfl
      obtain ⟨j₂, hf₂, hs₂⟩ := face_sign_eq halt hab hac₂ hbc₂ σ₂ rfl e rfl
      rw [boundary_apply_interior_edge c e σ₁ σ₂ (fun h ↦ hne' (congrArg (fun x ↦ x.1.1) h))
        j₁ j₂ hf₁ hf₂ (only_two_cells_of_incident
          (incidentFacets_eq_pair hfin hinc2 hne' hinc1 hinc2')),
        ← hbool_eq σ₁, ← hbool_eq σ₂, hs₁, hs₂, hsign0] at hbd0
      exact hbd0
    refine ⟨o, halt, fun a b c₁ c₂ hab hac₁ hbc₁ hac₂ hbc₂ hcne h1 h2 ↦ ?_⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hcompat_lt a b c₁ c₂ hlt hac₁ hbc₁ hac₂ hbc₂ hcne h1 h2
    · have hne' := hcompat_lt b a c₁ c₂ hgt hbc₁ hac₁ hbc₂ hac₂ hcne
        (by convert h1 using 1; ext x; simp; tauto) (by convert h2 using 1; ext x; simp; tauto)
      rw [(halt a b c₁ hab hbc₁ hac₁ h1).1, (halt a b c₂ hab hbc₂ hac₂ h2).1] at hne'
      exact fun heq ↦ hne' (congrArg (!·) heq)

end CombinatorialOrientability

/-! ### 2. Combinatorial surface-type predicates -/

section SurfaceTypes

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- A combinatorial sphere triangulation: closed, orientable, with $\chi(K) = 2$. -/
def IsSphereTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 2
theorem isSphereTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsSphereTriangulation ↔
      K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 2 := by rfl
@[simp, grind =]
theorem isSphereTriangulation_iff : K.IsSphereTriangulation ↔
    K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 2 := by rfl
theorem isSphereTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsSphereTriangulation ↔ K.IsSphereTriangulation := by
  rw [isSphereTriangulation_iff, isSphereTriangulation_iff,
    isClosedSurfaceTriangulation_iff_of_simplicialEquiv e,
    isCombinatoriallyOrientable_iff_of_simplicialEquiv e, eulerChar_eq_of_simplicialEquiv e]

/-- A combinatorial disk triangulation: once-punctured, orientable, with $\chi(K) = 1$. -/
def IsDiskTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsOncePuncturedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 1
theorem isDiskTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsDiskTriangulation ↔ K.IsOncePuncturedSurfaceTriangulation ∧
      K.IsCombinatoriallyOrientable ∧ K.eulerChar = 1 := by rfl
@[simp, grind =]
theorem isDiskTriangulation_iff : K.IsDiskTriangulation ↔ K.IsOncePuncturedSurfaceTriangulation ∧
    K.IsCombinatoriallyOrientable ∧ K.eulerChar = 1 := by rfl
theorem isDiskTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsDiskTriangulation ↔ K.IsDiskTriangulation := by
  rw [isDiskTriangulation_iff, isDiskTriangulation_iff,
    isOncePuncturedSurfaceTriangulation_iff_of_simplicialEquiv e,
    isCombinatoriallyOrientable_iff_of_simplicialEquiv e, eulerChar_eq_of_simplicialEquiv e]

/-- A combinatorial real projective plane triangulation: closed, non-orientable, $\chi = 1$. -/
def IsProjectivePlaneTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsClosedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 1
theorem isProjectivePlaneTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsProjectivePlaneTriangulation ↔
      K.IsClosedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 1 := by rfl
@[simp, grind =]
theorem isProjectivePlaneTriangulation_iff : K.IsProjectivePlaneTriangulation ↔
    K.IsClosedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 1 := by rfl
theorem isProjectivePlaneTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsProjectivePlaneTriangulation ↔ K.IsProjectivePlaneTriangulation := by
  rw [isProjectivePlaneTriangulation_iff, isProjectivePlaneTriangulation_iff,
    isClosedSurfaceTriangulation_iff_of_simplicialEquiv e,
    isCombinatoriallyOrientable_iff_of_simplicialEquiv e, eulerChar_eq_of_simplicialEquiv e]

/-- A combinatorial Möbius band triangulation: once-punctured, non-orientable, $\chi = 0$. -/
def IsMobiusBandTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsOncePuncturedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0
theorem isMobiusBandTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsMobiusBandTriangulation ↔ K.IsOncePuncturedSurfaceTriangulation ∧
      ¬ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0 := by rfl
@[simp, grind =]
theorem isMobiusBandTriangulation_iff : K.IsMobiusBandTriangulation ↔
    K.IsOncePuncturedSurfaceTriangulation ∧ ¬ K.IsCombinatoriallyOrientable ∧
      K.eulerChar = 0 := by rfl
theorem isMobiusBandTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsMobiusBandTriangulation ↔ K.IsMobiusBandTriangulation := by
  rw [isMobiusBandTriangulation_iff, isMobiusBandTriangulation_iff,
    isOncePuncturedSurfaceTriangulation_iff_of_simplicialEquiv e,
    isCombinatoriallyOrientable_iff_of_simplicialEquiv e, eulerChar_eq_of_simplicialEquiv e]

/-- A combinatorial torus triangulation: closed, orientable, with $\chi(K) = 0$. -/
def IsTorusTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0
theorem isTorusTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsTorusTriangulation ↔
      K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0 := by rfl
@[simp, grind =]
theorem isTorusTriangulation_iff : K.IsTorusTriangulation ↔
    K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 0 := by rfl
theorem isTorusTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsTorusTriangulation ↔ K.IsTorusTriangulation := by
  rw [isTorusTriangulation_iff, isTorusTriangulation_iff,
    isClosedSurfaceTriangulation_iff_of_simplicialEquiv e,
    isCombinatoriallyOrientable_iff_of_simplicialEquiv e, eulerChar_eq_of_simplicialEquiv e]

end SurfaceTypes

/-! ### 3. Elementary Euler characteristic upper bound ($\chi(K) \le 2$) -/

section EulerBound

variable {ι : Type*}

private def dualGraph [DecidableEq ι] (K : AbstractSimplicialComplex ι) (T : SimpleGraph ι) :
    SimpleGraph {t : Finset ι // t ∈ K.toPreAbstractSimplicialComplex ∧ t.card = 3} where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ∃ u v, u ≠ v ∧ ¬ T.Adj u v ∧
    ({u, v} : Finset ι) ⊆ t₁.1 ∧ ({u, v} : Finset ι) ⊆ t₂.1
  symm := ⟨fun _ _ ⟨hne, u, v, huv, hT, h1, h2⟩ ↦ ⟨hne.symm, u, v, huv, hT, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma acyclic_even_degree_false [Fintype ι] {H : SimpleGraph ι} [DecidableRel H.Adj]
    (hacyc : H.IsAcyclic) (hne : ∃ u v, H.Adj u v)
    (heven : ∀ v : ι, Even (H.degree v)) : False := by
  classical
  obtain ⟨u, v, huv⟩ := hne
  let C := H.connectedComponentMk u
  have huC : u ∈ C.supp := (C.mem_supp_iff u).mpr rfl
  have hvC : v ∈ C.supp :=
    (C.mem_supp_iff v).mpr (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable)
  have _ : Nontrivial C.supp := ⟨⟨u, huC⟩, ⟨v, hvC⟩, fun heq ↦
    H.loopless.irrefl u (by have h' : u = v := congrArg Subtype.val heq; rwa [← h'] at huv)⟩
  obtain ⟨x, hxdeg⟩ := (hacyc.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  have hdeg_same : C.toSimpleGraph.degree x = H.degree x.1 := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ (H.mem_neighborFinset x.1 y.1).mpr
        ((C.toSimpleGraph.mem_neighborFinset x y).mp hy))
      (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun w hw ↦ ?_)
    have hwH : H.Adj x.1 w := (H.mem_neighborFinset x.1 w).mp hw
    have hwC : w ∈ C.supp := (C.mem_supp_iff w).mpr
      ((SimpleGraph.ConnectedComponent.eq.mpr hwH.symm.reachable).trans
        ((C.mem_supp_iff x.1).mp x.2))
    exact ⟨⟨w, hwC⟩, (C.toSimpleGraph.mem_neighborFinset x ⟨w, hwC⟩).mpr hwH, rfl⟩
  have := Nat.even_iff.mp (heven x.1); rw [hdeg_same] at hxdeg; omega

private lemma dual_graph_connected [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (h : K.IsClosedSurfaceTriangulation) {T : SimpleGraph ι} (hTle : T ≤ K.oneSkeleton)
    (hTtree : T.IsTree) : (dualGraph K T).Connected := by
  classical
  have _ : Finite ι := h.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  let Tri := {t : Finset ι // t ∈ K.toPreAbstractSimplicialComplex ∧ t.card = 3}
  have _ : Nonempty Tri := by
    obtain ⟨v⟩ := h.isSurfaceTriangulation.nonempty
    obtain ⟨t, htK, -, htcard⟩ := h.isSurfaceTriangulation.isPure_two.exists_coface
      (K.singleton_mem v)
    exact ⟨⟨t, htK, htcard⟩⟩
  refine ⟨fun t₀ t₁ ↦ ?_⟩; by_contra hnr
  let S : Set Tri := {t | (dualGraph K T).Reachable t₀ t}
  let H : SimpleGraph ι :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ a b : Tri, a ∈ S ∧ b ∉ S ∧
        ({u, v} : Finset ι) ⊆ a.1 ∧ ({u, v} : Finset ι) ⊆ b.1
      symm := ⟨fun u v ⟨huv, a, b, ha, hb, h1, h2⟩ ↦
        ⟨huv.symm, a, b, ha, hb, by rwa [Finset.pair_comm], by rwa [Finset.pair_comm]⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hH_le_T : H ≤ T := fun u v ⟨huv, a, b, ha, hb, h1, h2⟩ ↦ by
    by_contra hnotT
    exact hb (ha.trans (SimpleGraph.Adj.reachable ⟨fun e ↦ hb (e ▸ ha), u, v, huv, hnotT, h1, h2⟩))
  have hH_ne : ∃ u v, H.Adj u v := by
    have hrt := (PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
      (isPseudomanifold_iff.mp h.isSurfaceTriangulation.isPseudomanifold_two)).2 t₀ t₁
    have hstep : ∀ x y : Tri, Relation.ReflTransGen
        (fun τ₁ τ₂ : Tri ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1) x y →
        x ∈ S → y ∉ S → ∃ a b : Tri, a ∈ S ∧ b ∉ S ∧
          PreAbstractSimplicialComplex.RidgeAdjacent 2 a.1 b.1 := fun _ _ hxy ↦
      hxy.rec (fun hx hnx ↦ (hnx hx).elim) fun _ hpq ih hx hnq ↦
        if hp : _ ∈ S then ⟨_, _, hp, hnq, hpq⟩ else ih hx hp
    obtain ⟨a, b, ha, hb, hr⟩ := hstep t₀ t₁ hrt (SimpleGraph.Reachable.refl t₀) hnr
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp
      (PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hr).2
    exact ⟨u, v, huv, a, b, ha, hb, huv_eq ▸ Finset.inter_subset_left,
      huv_eq ▸ Finset.inter_subset_right⟩
  refine acyclic_even_degree_false (hTtree.isAcyclic.anti hH_le_T) hH_ne fun v ↦ ?_
  let Sfin : Finset Tri := Finset.univ.filter (· ∈ S)
  let N : Finset ι := Finset.univ.filter (K.oneSkeleton.Adj v)
  have hdouble : ∑ t ∈ Sfin.filter (fun t ↦ v ∈ t.1), 2 =
      ∑ u ∈ N, (Sfin.filter fun t ↦ ({v, u} : Finset ι) ⊆ t.1).card := by
    trans ∑ t ∈ Sfin.filter (fun t ↦ v ∈ t.1),
        ∑ u ∈ N, if ({v, u} : Finset ι) ⊆ t.1 then 1 else 0
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hv : v ∈ t.1 := (Finset.mem_filter.mp ht).2
      rw [← Finset.card_filter]
      have heq : N.filter (fun u ↦ ({v, u} : Finset ι) ⊆ t.1) = t.1.erase v := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, N,
          oneSkeleton_adj, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨fun ⟨⟨hvu, _⟩, _, hut⟩ ↦ ⟨hvu.symm, hut⟩, fun ⟨huv, hut⟩ ↦
          ⟨⟨huv.symm, (K.isRelLowerSet_faces t.2.1).2 (by simp [Finset.insert_subset_iff, hv, hut])
            (Finset.insert_nonempty v {u})⟩, hv, hut⟩⟩
      rw [heq, Finset.card_erase_of_mem hv, t.2.2]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext t
      simp [Finset.insert_subset_iff]; tauto
  have hterm : ∀ u ∈ N, (Sfin.filter fun t ↦ ({v, u} : Finset ι) ⊆ t.1).card % 2 =
      if H.Adj v u then 1 else 0 := fun u hu ↦ by
    obtain ⟨hvu, hedge⟩ := oneSkeleton_adj.mp (Finset.mem_filter.mp hu).2
    have hinc2 : (K.toPreAbstractSimplicialComplex.incidentFacets 2 {v, u}).encard = 2 := by
      rw [← encard_neighbors_vertexLink_eq_incidentFacets hvu]
      exact (isInteriorVertex_iff.mp (h.isInteriorVertex v)).encard_neighbors_eq_two
        (mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨hvu, hedge⟩))
    obtain ⟨t₁, t₂, htne, hinc_eq⟩ := Set.encard_eq_two.mp hinc2
    obtain ⟨ht₁K, ht₁sub, ht₁card⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
      (hinc_eq.symm ▸ Set.mem_insert t₁ {t₂})
    obtain ⟨ht₂K, ht₂sub, ht₂card⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
      (hinc_eq.symm ▸ Set.mem_insert_of_mem t₁ (Set.mem_singleton t₂))
    let a₁ : Tri := ⟨t₁, ht₁K, ht₁card⟩; let a₂ : Tri := ⟨t₂, ht₂K, ht₂card⟩
    have hane : a₁ ≠ a₂ := fun heq ↦ htne (congrArg Subtype.val heq)
    have hall : ∀ t : Tri, ({v, u} : Finset ι) ⊆ t.1 ↔ t = a₁ ∨ t = a₂ := fun t ↦
      ⟨fun hsub ↦ (hinc_eq ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨t.2.1, hsub, t.2.2⟩ : t.1 ∈ ({t₁, t₂} : Set (Finset ι))).elim
        (fun h1 ↦ Or.inl (Subtype.ext h1))
        (fun h2 ↦ Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h2))),
       fun ht ↦ ht.elim (· ▸ ht₁sub) (· ▸ ht₂sub)⟩
    have hfil : Sfin.filter (fun t ↦ ({v, u} : Finset ι) ⊆ t.1) =
        ({a₁, a₂} : Finset Tri).filter (· ∈ S) := by ext t; simp [Sfin, hall, and_comm]
    have hH_iff : H.Adj v u ↔ (a₁ ∈ S ∧ a₂ ∉ S) ∨ (a₂ ∈ S ∧ a₁ ∉ S) :=
      ⟨fun ⟨_, a, b, ha, hb, h1, h2⟩ ↦ by
        rcases (hall a).mp h1 with rfl | rfl <;> rcases (hall b).mp h2 with rfl | rfl <;> tauto,
       fun hc ↦ hc.elim (fun ⟨h1, h2⟩ ↦ ⟨hvu, a₁, a₂, h1, h2, ht₁sub, ht₂sub⟩)
         (fun ⟨h2, h1⟩ ↦ ⟨hvu, a₂, a₁, h2, h1, ht₂sub, ht₁sub⟩)⟩
    by_cases h1 : a₁ ∈ S <;> by_cases h2 : a₂ ∈ S <;>
      simp [hfil, hH_iff, Finset.filter_insert, Finset.filter_singleton, h1, h2, hane]
  have hdeg_eq : H.degree v = ∑ u ∈ N, if H.Adj v u then 1 else 0 := by
    rw [← Finset.card_filter, SimpleGraph.degree]; congr 1; ext u
    simp only [H.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, N]
    exact ⟨fun hH ↦ ⟨hTle (hH_le_T hH), hH⟩, And.right⟩
  exact Nat.even_iff.mpr (by
    rw [hdeg_eq, ← Finset.sum_congr rfl hterm, ← Finset.sum_nat_mod, ← hdouble,
      Finset.sum_const, smul_eq_mul]; omega)

/-- Every closed combinatorial surface triangulation satisfies $\chi(K) \le 2$. -/
theorem IsClosedSurfaceTriangulation.eulerChar_le_two {K : AbstractSimplicialComplex ι}
    (h : K.IsClosedSurfaceTriangulation) : K.eulerChar ≤ 2 := by
  classical
  have _ : Finite ι := h.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  have hfin : K.faces.Finite := h.isSurfaceTriangulation.finite_faces
  let Tri := {t : Finset ι // t ∈ K.toPreAbstractSimplicialComplex ∧ t.card = 3}
  have hTriFin : {t : Finset ι | t ∈ K.toPreAbstractSimplicialComplex ∧ t.card = 3}.Finite :=
    hfin.subset fun _ ht ↦ ht.1
  have _ : Finite Tri := hTriFin; let _ := Fintype.ofFinite Tri
  obtain ⟨T, hTle, hTtree⟩ := h.isSurfaceTriangulation.oneSkeleton_connected.exists_isTree_le
  obtain ⟨TD, hTDle, hTDtree⟩ := (dual_graph_connected h hTle hTtree).exists_isTree_le
  have hT_card : T.edgeFinset.card + 1 = Fintype.card ι := hTtree.card_edgeFinset
  have hTD_card : TD.edgeFinset.card + 1 = Fintype.card Tri := hTDtree.card_edgeFinset
  have hTD_le_D := Finset.card_le_card (SimpleGraph.edgeFinset_mono hTDle)
  let KEdges : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ K ∧ e.card = 2
  let symToFin : Sym2 ι → Finset ι :=
    Sym2.lift ⟨fun u v ↦ ({u, v} : Finset ι), fun _ _ ↦ Finset.pair_comm _ _⟩
  let TEdges : Finset (Finset ι) := T.edgeFinset.image symToFin
  have hTE_sub : TEdges ⊆ KEdges := fun e he ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    induction p using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, hmem⟩ := oneSkeleton_adj.mp (hTle (SimpleGraph.mem_edgeFinset.mp hp))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, Finset.card_pair huv⟩
  have hTE_card : TEdges.card = T.edgeFinset.card :=
    Finset.card_image_of_injOn fun p₁ _ p₂ _ heq ↦ by
      induction p₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction p₂ using Sym2.ind with
        | _ u₂ v₂ =>
          simp only [symToFin, Sym2.lift_mk, pair_eq_pair_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
  let phi : Sym2 Tri → Finset ι :=
    Sym2.lift ⟨fun t₁ t₂ ↦ t₁.1 ∩ t₂.1, fun _ _ ↦ Finset.inter_comm _ _⟩
  have hinter_eq : ∀ {a b : Tri} {u v : ι}, a ≠ b → u ≠ v →
      ({u, v} : Finset ι) ⊆ a.1 → ({u, v} : Finset ι) ⊆ b.1 → a.1 ∩ b.1 = {u, v} := by
    intro a b u v hab huv ha hb
    have hlt3 : (a.1 ∩ b.1).card < 3 := by
      by_contra hge
      have e1 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left (s₁ := a.1) (s₂ := b.1)) (by rw [a.2.2]; omega)
      have e2 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_right (s₁ := a.1) (s₂ := b.1)) (by rw [b.2.2]; omega)
      exact hab (Subtype.ext (e1.symm.trans e2))
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter ha hb)
      (by rw [Finset.card_pair huv]; omega)).symm
  have hD_le : (dualGraph K T).edgeFinset.card ≤ (KEdges \ TEdges).card := by
    refine Finset.card_le_card_of_injOn phi (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · induction e using Sym2.ind with
      | _ t₁ t₂ =>
        obtain ⟨hne, u, v, huv, hnotT, h1, h2⟩ := SimpleGraph.mem_edgeFinset.mp he
        have hint := hinter_eq hne huv h1 h2
        change phi s(t₁, t₂) ∈ KEdges \ TEdges
        rw [Finset.mem_sdiff, Finset.mem_filter]
        simp only [phi, Sym2.lift_mk, hint, Finset.mem_univ, true_and]
        refine ⟨⟨(K.isRelLowerSet_faces t₁.2.1).2 h1 (Finset.insert_nonempty u {v}),
          Finset.card_pair huv⟩, fun hmem ↦ ?_⟩
        obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hmem
        induction p using Sym2.ind with
        | _ x y =>
          have hTxy : T.Adj x y := SimpleGraph.mem_edgeFinset.mp hp
          simp only [symToFin, Sym2.lift_mk, pair_eq_pair_iff] at hpq
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hnotT hTxy; exact hnotT hTxy.symm]
    · induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne1, u, v, huv, -, ha1, hb1⟩ := SimpleGraph.mem_edgeFinset.mp he₁
          obtain ⟨hne2, -, -, -, -, -, -⟩ := SimpleGraph.mem_edgeFinset.mp he₂
          have h1 := hinter_eq hne1 huv ha1 hb1; simp only [phi, Sym2.lift_mk, h1] at heq
          have hedge : ({u, v} : Finset ι) ∈ K :=
            (K.isRelLowerSet_faces a₁.2.1).2 ha1 (Finset.insert_nonempty u {v})
          have hinc2 : (K.toPreAbstractSimplicialComplex.incidentFacets 2 {u, v}).encard = 2 := by
            rw [← encard_neighbors_vertexLink_eq_incidentFacets huv]
            exact (isInteriorVertex_iff.mp (h.isInteriorVertex u)).encard_neighbors_eq_two
              (mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨huv, hedge⟩))
          have hpair_inc := incidentFacets_eq_pair hfin hinc2 (fun h' ↦ hne1 (Subtype.ext h'))
            (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨a₁.2.1, ha1, a₁.2.2⟩)
            (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨b₁.2.1, hb1, b₁.2.2⟩)
          have ha2_in : a₂.1 ∈ ({a₁.1, b₁.1} : Set (Finset ι)) := hpair_inc ▸
            PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
              ⟨a₂.2.1, heq ▸ Finset.inter_subset_left, a₂.2.2⟩
          have hb2_in : b₂.1 ∈ ({a₁.1, b₁.1} : Set (Finset ι)) := hpair_inc ▸
            PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
              ⟨b₂.2.1, heq ▸ Finset.inter_subset_right, b₂.2.2⟩
          rcases ha2_in with ha | ha <;> rcases hb2_in with hb | hb
          · exact absurd (Subtype.ext (ha.trans hb.symm)) hne2
          · rw [Subtype.ext ha, Subtype.ext (Set.mem_singleton_iff.mp hb)]
          · rw [Subtype.ext (Set.mem_singleton_iff.mp ha), Subtype.ext hb, Sym2.eq_swap]
          · exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp ha).trans
              (Set.mem_singleton_iff.mp hb).symm)) hne2
  have hf0 : K.faceCount 0 = Fintype.card ι := by
    rw [faceCount_zero_eq_natCard K, Nat.card_eq_fintype_card]
  have hf1 : K.faceCount 1 = KEdges.card := by
    rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [KEdges]
  have hf2 : K.faceCount 2 = Fintype.card Tri := by
    rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, Set.ncard_ofPred,
      Nat.card_eq_fintype_card]
  have hsdiff := Finset.card_sdiff_of_subset hTE_sub; have hTE_le := Finset.card_le_card hTE_sub
  have hchi := h.isSurfaceTriangulation.eulerChar_eq; omega

end EulerBound
end AbstractSimplicialComplex
