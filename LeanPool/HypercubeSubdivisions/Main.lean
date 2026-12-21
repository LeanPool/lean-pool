/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted Solution.lean with explicit inequalities and narrower imports.
module

public import LeanPool.HypercubeSubdivisions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

/-! # The average-degree lower bound for hypercube subdivisions -/

@[expose] public section

namespace KimLiu2401

/-! ### Section 1: Hypercube Vertex and Edge Counts -/

section HypercubeCounts

private def flipCoord {d : ℕ} (x : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun j ↦ if j = i then !(x j) else x j

private lemma flipCoord_injective {d : ℕ} (x : Fin d → Bool) :
    Function.Injective (flipCoord x) := by
  intro i j hij
  by_contra hne
  have hval := congrFun hij i
  simp [flipCoord, hne] at hval

private lemma filter_diff_flipCoord {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (Finset.univ.filter fun j : Fin d ↦ x j ≠ flipCoord x i j) = {i} := by
  ext j
  simp only [Finset.mem_singleton, flipCoord]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma hypercube_adj_iff_exists_flip {d : ℕ} (x y : Fin d → Bool) :
    (hypercube d).Adj x y ↔ ∃ i : Fin d, y = flipCoord x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, funext fun j ↦ ?_⟩
    have hmem : j ∈ (Finset.univ.filter fun k : Fin d ↦ x k ≠ y k) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp only [flipCoord]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      have hne : x j ≠ y j := hmem.mpr hji
      cases hx : x j <;> cases hy : y j <;> simp_all
    · simp only [hji, ↓reduceIte]
      by_contra hne
      exact hji (hmem.mp (Ne.symm hne))
  · rintro ⟨i, rfl⟩
    change (Finset.univ.filter fun j : Fin d ↦ x j ≠ flipCoord x i j).card = 1
    rw [filter_diff_flipCoord, Finset.card_singleton]

private lemma hypercube_twice_card_edges (d : ℕ) [DecidableRel (hypercube d).Adj] :
    2 * (hypercube d).edgeFinset.card = d * 2 ^ d := by
  have hdeg : ∀ x : Fin d → Bool, (hypercube d).degree x = d := by
    intro x
    have hnf : (hypercube d).neighborFinset x = Finset.univ.image (flipCoord x) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
        hypercube_adj_iff_exists_flip, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      Finset.card_image_of_injective _ (flipCoord_injective x), Finset.card_fin]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (hypercube d)
  rw [← hsum]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma hypercube_card_edges {d : ℕ} (hd : 1 ≤ d) [DecidableRel (hypercube d).Adj] :
    (hypercube d).edgeFinset.card = d * 2 ^ (d - 1) := by
  have h2 := hypercube_twice_card_edges d
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ, mul_comm]
  have h2' : 2 * (hypercube d).edgeFinset.card = 2 * (d * 2 ^ (d - 1)) := by
    rw [h2, hpow]
    ring
  omega

end HypercubeCounts

/-! ### Section 2: Lemma 1 (Direct-Edge Lower Bound for Subdivisions) -/

section DirectEdgeBound

private lemma walk_internal_vertex_of_not_adj {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ∃ x ∈ p.support, x ≠ a ∧ x ≠ b := by
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ c _ h₁ q =>
    cases q with
    | nil => exact (hnadj h₁).elim
    | @cons _ d _ h₂ r =>
      refine ⟨c, ?_, ?_, ?_⟩
      · simp
      · have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        intro hca
        exact hnd.1 (hca ▸ List.mem_cons_self ..)
      · have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        have hmem : b ∈ (SimpleGraph.Walk.cons h₂ r).support := SimpleGraph.Walk.end_mem_support _
        have hmem' : b ∈ r.support := SimpleGraph.Walk.end_mem_support r
        intro hcb
        exact hnd.2.1 (hcb ▸ hmem')

/-- Each edge of a subdivision lacking a direct host edge uses a distinct internal vertex. -/
lemma exists_direct_edges_of_containsSubdivision
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hsub : ContainsSubdivision G H) :
    ∃ f : W → V, Function.Injective f ∧
      H.edgeFinset.card + Fintype.card W ≤
        (H.edgeFinset.filter fun e ↦ e.map f ∈ G.edgeFinset).card + Fintype.card V := by
  classical
  rcases hsub with ⟨f, P, hf, hpath, hrev, hbranch, hdisj⟩
  refine ⟨f, hf, ?_⟩
  let A : Finset (Sym2 W) := H.edgeFinset.filter fun e ↦ e.map f ∈ G.edgeFinset
  let B : Finset (Sym2 W) := H.edgeFinset.filter fun e ↦ e.map f ∉ G.edgeFinset
  have hAB : A.card + B.card = H.edgeFinset.card :=
    H.edgeFinset.card_filter_add_card_filter_not (fun e ↦ e.map f ∈ G.edgeFinset)
  by_cases hV : Nonempty V
  swap
  · have hW0 : Fintype.card W = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun w ↦ hV ⟨f w⟩⟩
    have hE0 : H.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u _ => exact hV ⟨f u⟩
    omega
  obtain ⟨v₀⟩ := hV
  -- For every non-direct edge e ∈ B, pick an internal vertex of its path.
  have hex : ∀ e : Sym2 W, e ∈ B →
      ∃ x : V, x ∉ Finset.univ.image f ∧
        ∀ u v (h : H.Adj u v), e = s(u, v) → x ∈ (P u v h).support := by
    intro e he
    have heH : e ∈ H.edgeFinset := (Finset.mem_filter.mp he).1
    have heNotG : e.map f ∉ G.edgeFinset := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
      have hnadj : ¬ G.Adj (f u) (f v) := by
        intro hadj
        apply heNotG
        change s(f u, f v) ∈ G.edgeFinset
        exact SimpleGraph.mem_edgeFinset.mpr hadj
      have hne : f u ≠ f v := fun h ↦ huv.ne (hf h)
      obtain ⟨x, hxmem, hxu, hxv⟩ :=
        walk_internal_vertex_of_not_adj (P u v huv) (hpath u v huv) hne hnadj
      refine ⟨x, ?_, ?_⟩
      · intro hximg
        rcases Finset.mem_image.mp hximg with ⟨w, _, rfl⟩
        rcases hbranch u v huv w hxmem with rfl | rfl
        · exact hxu rfl
        · exact hxv rfl
      · intro u' v' h' heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxmem
        · rw [hrev u v huv, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hxmem
  let pick : Sym2 W → V := fun e ↦
    if he : e ∈ B then (hex e he).choose else v₀
  have hpick_mem : ∀ e ∈ B, pick e ∈ (Finset.univ \ Finset.univ.image f : Finset V) := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    simp only [pick, he, ↓reduceDIte]
    exact (hex e he).choose_spec.1
  have hpick_supp : ∀ e (he : e ∈ B) u v (h : H.Adj u v),
      e = s(u, v) → pick e ∈ (P u v h).support := by
    intro e he u v h heq
    simp only [pick, he, ↓reduceDIte]
    exact (hex e he).choose_spec.2 u v h heq
  have hpick_inj : Set.InjOn pick (B : Set (Sym2 W)) := by
    intro e₁ he₁ e₂ he₂ hpeq
    by_contra hne
    have he₁H : e₁ ∈ H.edgeFinset := (Finset.mem_filter.mp he₁).1
    have he₂H : e₂ ∈ H.edgeFinset := (Finset.mem_filter.mp he₂).1
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h₁ : H.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp he₁H
        have h₂ : H.Adj u₂ v₂ := SimpleGraph.mem_edgeFinset.mp he₂H
        have hx₁ : pick s(u₁, v₁) ∈ (P u₁ v₁ h₁).support :=
          hpick_supp _ he₁ u₁ v₁ h₁ rfl
        have hx₂ : pick s(u₁, v₁) ∈ (P u₂ v₂ h₂).support := by
          rw [hpeq]
          exact hpick_supp _ he₂ u₂ v₂ h₂ rfl
        have hEnd := (hdisj u₁ v₁ h₁ u₂ v₂ h₂ hne _ hx₁ hx₂).1
        have hnotimg : pick s(u₁, v₁) ∉ Finset.univ.image f :=
          (Finset.mem_sdiff.mp (hpick_mem _ he₁)).2
        apply hnotimg
        rcases hEnd with hfu | hfv
        · exact Finset.mem_image.mpr ⟨u₁, Finset.mem_univ _, hfu.symm⟩
        · exact Finset.mem_image.mpr ⟨v₁, Finset.mem_univ _, hfv.symm⟩
  have hB_le : B.card ≤ (Finset.univ \ Finset.univ.image f : Finset V).card :=
    Finset.card_le_card_of_injOn pick (fun e he ↦ hpick_mem e he) hpick_inj
  have hImg_card : (Finset.univ.image f).card = Fintype.card W := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hSdiff_card :
      (Finset.univ \ Finset.univ.image f : Finset V).card + (Finset.univ.image f).card =
        Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  dsimp only [A] at hAB
  omega

end DirectEdgeBound

/-! ### Section 3: Binomial Weights on Finite Subsets -/

section BinomialWeights

private def binomWeight {α : Type*} (U : Finset α) (p : ℝ) (E : Finset α) : ℝ :=
  p ^ E.card * (1 - p) ^ (U.card - E.card)

private lemma binomWeight_pos {α : Type*} (U E : Finset α) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binomWeight U p E := by
  unfold binomWeight
  exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)

private lemma sum_binomWeight {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ E ∈ U.powerset, binomWeight U p E = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp [binomWeight]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h1 : ∑ E ∈ s.powerset, binomWeight (insert a s) p E =
        (1 - p) * ∑ E ∈ s.powerset, binomWeight s p E := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      have hsub : E ⊆ s := Finset.mem_powerset.mp hE
      have hle : E.card ≤ s.card := Finset.card_le_card hsub
      unfold binomWeight
      rw [Finset.card_insert_of_notMem ha]
      have hdiff : s.card + 1 - E.card = (s.card - E.card) + 1 := by omega
      rw [hdiff, pow_succ]
      ring
    have h2 : ∑ E ∈ s.powerset, binomWeight (insert a s) p (insert a E) =
        p * ∑ E ∈ s.powerset, binomWeight s p E := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      have hsub : E ⊆ s := Finset.mem_powerset.mp hE
      have haE : a ∉ E := fun h ↦ ha (hsub h)
      unfold binomWeight
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haE]
      have hdiff : s.card + 1 - (E.card + 1) = s.card - E.card := by omega
      rw [hdiff, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

private lemma sum_binomWeight_filter_subset {α : Type*} [DecidableEq α]
    (U F : Finset α) (hFU : F ⊆ U) (p : ℝ) :
    ∑ E ∈ U.powerset.filter (fun E ↦ F ⊆ E), binomWeight U p E = p ^ F.card := by
  have hbij :
      ∑ E ∈ U.powerset.filter (fun E ↦ F ⊆ E), binomWeight U p E =
        ∑ E' ∈ (U \ F).powerset, binomWeight U p (F ∪ E') := by
    symm
    refine Finset.sum_bij (fun E' _ ↦ F ∪ E') ?_ ?_ ?_ ?_
    · intro E' hE'
      have hE'sub : E' ⊆ U \ F := Finset.mem_powerset.mp hE'
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
      exact Finset.union_subset hFU (hE'sub.trans Finset.sdiff_subset)
    · intro E₁ hE₁ E₂ hE₂ heq
      have hd₁ : Disjoint F E₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hE₁)
      have hd₂ : Disjoint F E₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hE₂)
      ext x
      constructor
      · intro hx
        have hxm : x ∈ F ∪ E₂ := heq ▸ Finset.mem_union_right F hx
        rcases Finset.mem_union.mp hxm with hxF | hxE₂
        · exact (Finset.disjoint_left.mp hd₁ hxF hx).elim
        · exact hxE₂
      · intro hx
        have hxm : x ∈ F ∪ E₁ := heq.symm ▸ Finset.mem_union_right F hx
        rcases Finset.mem_union.mp hxm with hxF | hxE₁
        · exact (Finset.disjoint_left.mp hd₂ hxF hx).elim
        · exact hxE₁
    · intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hEU, hFE⟩
      have hEU' : E ⊆ U := Finset.mem_powerset.mp hEU
      refine ⟨E \ F, Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.sdiff_subset_sdiff hEU' (Finset.Subset.refl _)
      · exact Finset.union_sdiff_of_subset hFE
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ E' ∈ (U \ F).powerset,
      binomWeight U p (F ∪ E') = p ^ F.card * binomWeight (U \ F) p E' := by
    intro E' hE'
    have hE'sub : E' ⊆ U \ F := Finset.mem_powerset.mp hE'
    have hd : Disjoint F E' := Finset.disjoint_sdiff.mono_right hE'sub
    unfold binomWeight
    rw [Finset.card_union_of_disjoint hd, pow_add]
    have hUcard : (U \ F).card + F.card = U.card :=
      Finset.card_sdiff_add_card_eq_card hFU
    have hdiff : U.card - (F.card + E'.card) = (U \ F).card - E'.card := by omega
    rw [hdiff]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomWeight, mul_one]

private lemma sum_binomWeight_mul_card {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ E ∈ U.powerset, binomWeight U p E * (E.card : ℝ) = p * (U.card : ℝ) := by
  classical
  have hcard : ∀ E ∈ U.powerset,
      binomWeight U p E * (E.card : ℝ) =
        ∑ e ∈ U, if e ∈ E then binomWeight U p E else 0 := by
    intro E hE
    have hEU : E ⊆ U := Finset.mem_powerset.mp hE
    have h1 : (E.card : ℝ) = ∑ e ∈ U, if e ∈ E then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hfilt : U.filter (fun e ↦ e ∈ E) = E := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hEU h, h⟩⟩
      rw [hfilt]
      simp
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  have hinner : ∀ e ∈ U,
      (∑ E ∈ U.powerset, if e ∈ E then binomWeight U p E else 0) = p := by
    intro e he
    rw [← Finset.sum_filter]
    have hfilt : U.powerset.filter (fun E ↦ e ∈ E) = U.powerset.filter (fun E ↦ {e} ⊆ E) := by
      ext E
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    rw [hfilt, sum_binomWeight_filter_subset U {e} (Finset.singleton_subset_iff.mpr he) p]
    simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

end BinomialWeights

/-! ### Section 4: Lemma 2 (Finite Weighted-Sum Existence Criterion) -/

section ExistenceCriterion

private def graphOfEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

private lemma edgeFinset_graphOfEdges {n : ℕ} (E : Finset (Sym2 (Fin n)))
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    [DecidableRel (graphOfEdges E).Adj]
    (hE : E ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    (graphOfEdges E).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  change e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet ↔ e ∈ E
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe]
  constructor
  · intro h; exact h.1
  · intro he
    refine ⟨he, ?_⟩
    have htop := SimpleGraph.mem_edgeFinset.mp (hE he)
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ htop

private lemma card_top_edgeFinset (n : ℕ) [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] :
    2 * ((⊤ : SimpleGraph (Fin n)).edgeFinset.card) = n * (n - 1) := by
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
    intro v
    have hnf : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))]
  simp [hdeg]

/-- A finite binomial-weight criterion for a subdivision-free graph of large average degree. -/
lemma exists_subdivision_free_graph
    {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (n k : ℕ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hn2 : 2 ≤ n)
    (hk : k + n ≤ H.edgeFinset.card + Fintype.card W)
    (hbound : (n : ℝ) ^ Fintype.card W * (2 : ℝ) ^ H.edgeFinset.card * p ^ k ≤ p / 2) :
    ∃ G : SimpleGraph (Fin n),
      ¬ ContainsSubdivision G H ∧
      (p / 2) * ((n : ℝ) - 1) ≤ avgDegree G := by
  classical
  let U : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let InjF : Finset (W → Fin n) := Finset.univ.filter Function.Injective
  let SubK : Finset (Finset (Sym2 W)) := H.edgeFinset.powerset.filter (fun S ↦ S.card = k)
  let bad : Finset (Sym2 (Fin n)) → ℝ := fun E ↦
    if ContainsSubdivision (graphOfEdges E) H then 1 else 0
  -- Pointwise union bound on the indicator `bad E`.
  have hbad_le : ∀ E ∈ U.powerset,
      bad E ≤ ∑ f ∈ InjF, ∑ S ∈ SubK, if S.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0 := by
    intro E hEU
    have hEsub : E ⊆ U := Finset.mem_powerset.mp hEU
    by_cases hsub : ContainsSubdivision (graphOfEdges E) H
    · have hbad1 : bad E = 1 := by simp [bad, hsub]
      rw [hbad1]
      obtain ⟨f, hf, hcard⟩ := exists_direct_edges_of_containsSubdivision (graphOfEdges E) H hsub
      rw [Fintype.card_fin, edgeFinset_graphOfEdges E hEsub] at hcard
      let A := H.edgeFinset.filter (fun e ↦ e.map f ∈ E)
      have hkA : k ≤ A.card := by
        dsimp only [A]
        omega
      obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hkA
      have hfmem : f ∈ InjF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      have hSH : S ⊆ H.edgeFinset := hSA.trans (Finset.filter_subset _ _)
      have hSmem : S ∈ SubK := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSH, hScard⟩
      have hImgSub : S.image (Sym2.map f) ⊆ E := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, heS, rfl⟩
        exact (Finset.mem_filter.mp (hSA heS)).2
      have hinner : (1 : ℝ) ≤ ∑ S' ∈ SubK, if S'.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = (if S.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0) := by simp [hImgSub]
          _ ≤ ∑ S' ∈ SubK, if S'.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun S' ↦ if S'.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0)
              (fun S' _ ↦ by split_ifs <;> norm_num) hSmem
      calc (1 : ℝ) ≤ ∑ S' ∈ SubK, if S'.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0 := hinner
        _ ≤ ∑ f' ∈ InjF, ∑ S' ∈ SubK, if S'.image (Sym2.map f') ⊆ E then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun f' ↦ ∑ S' ∈ SubK, if S'.image (Sym2.map f') ⊆ E then (1 : ℝ) else 0)
            (fun f' _ ↦ Finset.sum_nonneg fun S' _ ↦ by split_ifs <;> norm_num) hfmem
    · have hbad0 : bad E = 0 := by simp [bad, hsub]
      rw [hbad0]
      exact Finset.sum_nonneg fun f' _ ↦
        Finset.sum_nonneg fun S' _ ↦ by split_ifs <;> norm_num
  -- Bound the weighted sum of `bad E`.
  have hsum_bad : ∑ E ∈ U.powerset, binomWeight U p E * bad E ≤ p / 2 := by
    have hstep1 :
        ∑ E ∈ U.powerset, binomWeight U p E * bad E ≤
          ∑ E ∈ U.powerset,
            binomWeight U p E *
              (∑ f ∈ InjF, ∑ S ∈ SubK, if S.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun E hE ↦ ?_
      exact mul_le_mul_of_nonneg_left (hbad_le E hE) (le_of_lt (binomWeight_pos U E hp0 hp1))
    have hstep2 :
        ∑ E ∈ U.powerset,
            binomWeight U p E *
              (∑ f ∈ InjF, ∑ S ∈ SubK, if S.image (Sym2.map f) ⊆ E then (1 : ℝ) else 0) =
          ∑ f ∈ InjF, ∑ S ∈ SubK,
            ∑ E ∈ U.powerset.filter (fun E ↦ S.image (Sym2.map f) ⊆ E), binomWeight U p E := by
      trans (∑ E ∈ U.powerset, ∑ f ∈ InjF, ∑ S ∈ SubK,
        if S.image (Sym2.map f) ⊆ E then binomWeight U p E else 0)
      · refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_filter]
    have hstep3 :
        ∑ f ∈ InjF, ∑ S ∈ SubK,
            ∑ E ∈ U.powerset.filter (fun E ↦ S.image (Sym2.map f) ⊆ E), binomWeight U p E =
          (InjF.card : ℝ) * (SubK.card : ℝ) * p ^ k := by
      have heval : ∀ f ∈ InjF, ∀ S ∈ SubK,
          (∑ E ∈ U.powerset.filter (fun E ↦ S.image (Sym2.map f) ⊆ E), binomWeight U p E) =
            p ^ k := by
        intro f hf S hS
        have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
        have hSH : S ⊆ H.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        have hScard : S.card = k := (Finset.mem_filter.mp hS).2
        have hImgU : S.image (Sym2.map f) ⊆ U := by
          intro e' he'
          rcases Finset.mem_image.mp he' with ⟨e, heS, rfl⟩
          have heH : e ∈ H.edgeFinset := hSH heS
          induction e using Sym2.ind with
          | _ u v =>
            have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
            change s(f u, f v) ∈ U
            exact SimpleGraph.mem_edgeFinset.mpr (fun h ↦ huv.ne (hfinj h))
        rw [sum_binomWeight_filter_subset U (S.image (Sym2.map f)) hImgU p]
        rw [Finset.card_image_of_injective S (Sym2.map.injective hfinj), hScard]
      calc ∑ f ∈ InjF, ∑ S ∈ SubK,
              ∑ E ∈ U.powerset.filter (fun E ↦ S.image (Sym2.map f) ⊆ E), binomWeight U p E
          = ∑ f ∈ InjF, ∑ S ∈ SubK, p ^ k := by
            refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr rfl fun S hS ↦ heval f hf S hS
        _ = (InjF.card : ℝ) * (SubK.card : ℝ) * p ^ k := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
    have hInjCard : (InjF.card : ℝ) ≤ (n : ℝ) ^ Fintype.card W := by
      have h1 : InjF.card ≤ (Finset.univ : Finset (W → Fin n)).card :=
        Finset.card_filter_le _ _
      have h2 : (Finset.univ : Finset (W → Fin n)).card = n ^ Fintype.card W := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast (h1.trans_eq h2)
    have hSubKCard : (SubK.card : ℝ) ≤ (2 : ℝ) ^ H.edgeFinset.card := by
      have h1 : SubK.card ≤ H.edgeFinset.powerset.card := Finset.card_filter_le _ _
      have h2 : H.edgeFinset.powerset.card = 2 ^ H.edgeFinset.card := Finset.card_powerset _
      exact_mod_cast (h1.trans_eq h2)
    have hstep4 : (InjF.card : ℝ) * (SubK.card : ℝ) * p ^ k ≤
        (n : ℝ) ^ Fintype.card W * (2 : ℝ) ^ H.edgeFinset.card * p ^ k := by
      have hpk : 0 ≤ p ^ k := pow_nonneg hp0.le _
      have hmul : (InjF.card : ℝ) * (SubK.card : ℝ) ≤
          (n : ℝ) ^ Fintype.card W * (2 : ℝ) ^ H.edgeFinset.card :=
        mul_le_mul hInjCard hSubKCard (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg n) _)
      exact mul_le_mul_of_nonneg_right hmul hpk
    exact hstep1.trans (hstep2.le.trans (hstep3.le.trans (hstep4.trans hbound)))
  -- Potential function argument: Φ(E) = |E| - |U| * bad(E).
  let Φ : Finset (Sym2 (Fin n)) → ℝ := fun E ↦ (E.card : ℝ) - (U.card : ℝ) * bad E
  have hsum_Φ : (p / 2) * (U.card : ℝ) ≤ ∑ E ∈ U.powerset, binomWeight U p E * Φ E := by
    have hexpand :
        ∑ E ∈ U.powerset, binomWeight U p E * Φ E =
          (∑ E ∈ U.powerset, binomWeight U p E * (E.card : ℝ)) -
            (U.card : ℝ) * (∑ E ∈ U.powerset, binomWeight U p E * bad E) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      dsimp only [Φ]
      ring
    rw [hexpand, sum_binomWeight_mul_card U p]
    have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    have hmul : (U.card : ℝ) * (∑ E ∈ U.powerset, binomWeight U p E * bad E) ≤
        (U.card : ℝ) * (p / 2) := mul_le_mul_of_nonneg_left hsum_bad hU0
    linarith
  -- There exists E ∈ U.powerset with Φ(E) ≥ (p / 2) * |U|.
  have hex_E : ∃ E ∈ U.powerset, (p / 2) * (U.card : ℝ) ≤ Φ E := by
    by_contra hno
    push Not at hno
    have hne : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset U⟩
    have hlt :
        ∑ E ∈ U.powerset, binomWeight U p E * Φ E <
          ∑ E ∈ U.powerset, binomWeight U p E * ((p / 2) * (U.card : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun E hE ↦ ?_
      exact mul_lt_mul_of_pos_left (hno E hE) (binomWeight_pos U E hp0 hp1)
    rw [← Finset.sum_mul, sum_binomWeight, one_mul] at hlt
    linarith
  rcases hex_E with ⟨E, hEU, hΦE⟩
  have hEsub : E ⊆ U := Finset.mem_powerset.mp hEU
  have hU_eq : 2 * U.card = n * (n - 1) := card_top_edgeFinset n
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have h1 : 0 < U.card := by
      have h2le : 2 ≤ n * (n - 1) := by
        calc 2 = 2 * 1 := by norm_num
          _ ≤ n * (n - 1) := Nat.mul_le_mul hn2 (by omega)
      omega
    exact_mod_cast h1
  have hΦ_pos : 0 < Φ E := by
    exact (mul_pos (half_pos hp0) hU_pos).trans_le hΦE
  have hnot_sub : ¬ ContainsSubdivision (graphOfEdges E) H := by
    intro hsub
    have hbad1 : bad E = 1 := by simp [bad, hsub]
    have hEleU : (E.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hEsub
    have hΦle : Φ E ≤ 0 := by
      dsimp only [Φ]
      rw [hbad1, mul_one]
      linarith
    exact hΦle.not_gt hΦ_pos
  have hbad0 : bad E = 0 := by simp [bad, hnot_sub]
  have hEcard_ge : (p / 2) * (U.card : ℝ) ≤ (E.card : ℝ) := by
    dsimp only [Φ] at hΦE
    rw [hbad0, mul_zero, sub_zero] at hΦE
    exact hΦE
  refine ⟨graphOfEdges E, hnot_sub, ?_⟩
  -- Compute avgDegree (graphOfEdges E).
  unfold avgDegree
  have hdeg_eq :
      (letI := Classical.decRel (graphOfEdges E).Adj; (graphOfEdges E).edgeFinset) = E :=
    @edgeFinset_graphOfEdges n E _ (Classical.decRel (graphOfEdges E).Adj) hEsub
  rw [hdeg_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU_real : 2 * (U.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : (2 * U.card : ℝ) = (n * (n - 1) : ℕ) := by exact_mod_cast hU_eq
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at h1
    linarith
  rw [le_div_iff₀ hn_pos]
  calc (p / 2) * ((n : ℝ) - 1) * (n : ℝ)
      = (p / 2) * (2 * (U.card : ℝ)) := by rw [hU_real]; ring
    _ = 2 * ((p / 2) * (U.card : ℝ)) := by ring
    _ ≤ 2 * (E.card : ℝ) := by linarith [hEcard_ge]

end ExistenceCriterion

/-! ### Section 5: Lemma 3 (Integer-Power Inequality for `Q_d`, `d ≥ 4`) -/

section IntegerPowerBound

private lemma sq_le_two_pow {d : ℕ} (hd : 4 ≤ d) : d ^ 2 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma union_bound_nat {d : ℕ} (hd : 4 ≤ d) :
    (d * 2 ^ (d - 2)) ^ (2 ^ d) * 2 ^ (d * 2 ^ (d - 1)) * 512 ≤
      256 ^ (d * 2 ^ (d - 2)) := by
  let E := 2 ^ (d - 1)
  have h2d : 2 ^ d = 2 * E := by
    change 2 ^ d = 2 * 2 ^ (d - 1)
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega)]
    rw [pow_succ, mul_comm]
  have hnh : (d * 2 ^ (d - 2)) ^ (2 ^ d) = (d ^ 2 * 2 ^ (2 * d - 4)) ^ E := by
    rw [h2d, pow_mul]
    congr 1
    rw [mul_pow, ← pow_mul]
    congr 1
    have : (d - 2) * 2 = 2 * d - 4 := by omega
    rw [this]
  have h2m : 2 ^ (d * 2 ^ (d - 1)) = (2 ^ d) ^ E := by
    change 2 ^ (d * E) = (2 ^ d) ^ E
    rw [pow_mul]
  have hrhs : 256 ^ (d * 2 ^ (d - 2)) = (16 * 2 ^ (4 * d - 4)) ^ E := by
    have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [h256, ← pow_mul]
    have hexp : 8 * (d * 2 ^ (d - 2)) = 4 * d * E := by
      change 8 * (d * 2 ^ (d - 2)) = 4 * d * 2 ^ (d - 1)
      have h2d1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
        have hsub : d - 1 = (d - 2) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      rw [h2d1]
      ring
    rw [hexp, pow_mul]
    congr 1
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16, ← pow_add]
    congr 1
    omega
  have hbase : d ^ 2 * 2 ^ (2 * d - 4) * 2 ^ d ≤ 2 ^ (4 * d - 4) := by
    calc d ^ 2 * 2 ^ (2 * d - 4) * 2 ^ d
        ≤ 2 ^ d * 2 ^ (2 * d - 4) * 2 ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sq_le_two_pow hd))
      _ = 2 ^ (d + (2 * d - 4) + d) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (4 * d - 4) := by congr 1; omega
  have hEge : 3 ≤ E := by
    change 3 ≤ 2 ^ (d - 1)
    calc 3 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h512 : 512 ≤ 16 ^ E := by
    calc 512 ≤ 16 ^ 3 := by norm_num
      _ ≤ 16 ^ E := Nat.pow_le_pow_right (by norm_num) hEge
  calc (d * 2 ^ (d - 2)) ^ (2 ^ d) * 2 ^ (d * 2 ^ (d - 1)) * 512
      = (d ^ 2 * 2 ^ (2 * d - 4)) ^ E * (2 ^ d) ^ E * 512 := by rw [hnh, h2m]
    _ = (d ^ 2 * 2 ^ (2 * d - 4) * 2 ^ d) ^ E * 512 := by rw [← mul_pow]
    _ ≤ (2 ^ (4 * d - 4)) ^ E * 16 ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) h512
    _ = (2 ^ (4 * d - 4) * 16) ^ E := by rw [← mul_pow]
    _ = (16 * 2 ^ (4 * d - 4)) ^ E := by rw [mul_comm]
    _ = 256 ^ (d * 2 ^ (d - 2)) := hrhs.symm

private lemma union_bound_real {d : ℕ} (hd : 4 ≤ d) :
    ((d * 2 ^ (d - 2) : ℕ) : ℝ) ^ (2 ^ d) * (2 : ℝ) ^ (d * 2 ^ (d - 1)) *
      ((1 : ℝ) / 256) ^ (d * 2 ^ (d - 2)) ≤ ((1 : ℝ) / 256) / 2 := by
  have hnat :
      (((d * 2 ^ (d - 2)) ^ (2 ^ d) * 2 ^ (d * 2 ^ (d - 1)) * 512 : ℕ) : ℝ) ≤
        ((256 ^ (d * 2 ^ (d - 2)) : ℕ) : ℝ) := by
    exact_mod_cast union_bound_nat hd
  push_cast at hnat
  have hpos : (0 : ℝ) < (256 : ℝ) ^ (d * 2 ^ (d - 2)) := pow_pos (by norm_num) _
  rw [one_div, inv_pow]
  rw [show (256 : ℝ)⁻¹ / 2 = 1 / 512 by norm_num]
  have hdiv :
      ((d : ℝ) * (2 : ℝ) ^ (d - 2)) ^ (2 ^ d) * (2 : ℝ) ^ (d * 2 ^ (d - 1)) *
          ((256 : ℝ) ^ (d * 2 ^ (d - 2)))⁻¹ ≤ 1 / 512 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 512)]
    linarith
  simpa [Nat.cast_mul, Nat.cast_pow] using hdiv

end IntegerPowerBound

/-! ### Section 6: Theorem 1 (for `d ≥ 4`) and Main Disproof -/

/-- In every dimension at least four, there is a nonempty finite graph of average degree at
least `(15 / 32768) * d * 2^d` with no subdivision of the hypercube. -/
theorem exists_hypercube_witness {d : ℕ} (hd : 4 ≤ d) :
    ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      ¬ ContainsSubdivision G (hypercube d) ∧
      (15 : ℝ) / 32768 * ((d : ℝ) * (2 : ℝ) ^ d) ≤ avgDegree G := by
  classical
  let n : ℕ := d * 2 ^ (d - 2)
  let k : ℕ := d * 2 ^ (d - 2)
  let p : ℝ := 1 / 256
  have hn16 : 16 ≤ n := by
    change 16 ≤ d * 2 ^ (d - 2)
    have hpow : 4 ≤ 2 ^ (d - 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 16 = 4 * 4 := by norm_num
      _ ≤ d * 2 ^ (d - 2) := Nat.mul_le_mul hd hpow
  have hcardW : Fintype.card (Fin d → Bool) = 2 ^ d := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hcardE : (hypercube d).edgeFinset.card = d * 2 ^ (d - 1) :=
    hypercube_card_edges (by omega)
  have hk_cond : k + n ≤ (hypercube d).edgeFinset.card + Fintype.card (Fin d → Bool) := by
    rw [hcardE, hcardW]
    have h2 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
      have : d - 1 = (d - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hkn : d * 2 ^ (d - 2) + d * 2 ^ (d - 2) = d * (2 * 2 ^ (d - 2)) := by ring
    dsimp only [k, n]
    rw [h2, hkn]
    omega
  have hbound : (n : ℝ) ^ Fintype.card (Fin d → Bool) *
      (2 : ℝ) ^ (hypercube d).edgeFinset.card * p ^ k ≤ p / 2 := by
    rw [hcardW, hcardE]
    exact union_bound_real hd
  obtain ⟨G, hGfree, hGdeg⟩ :=
    exists_subdivision_free_graph (hypercube d) n k p
      (by norm_num) (by norm_num) (by omega) hk_cond hbound
  refine ⟨n, by omega, G, hGfree, ?_⟩
  have h4n : 4 * (n : ℝ) = (d : ℝ) * (2 : ℝ) ^ d := by
    have hnat : 4 * n = d * 2 ^ d := by
      change 4 * (d * 2 ^ (d - 2)) = d * 2 ^ d
      have hpow : 2 ^ d = 4 * 2 ^ (d - 2) := by
        have hsub : d = (d - 2) + 2 := by omega
        conv_lhs => rw [hsub, pow_add]
        ring
      rw [hpow]
      ring
    exact_mod_cast hnat
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have halg : (15 : ℝ) / 32768 * ((d : ℝ) * (2 : ℝ) ^ d) ≤ (p / 2) * ((n : ℝ) - 1) := by
    dsimp only [p]
    linarith
  exact halg.trans hGdeg

/-- No sublinear-in-`d * 2^d` average-degree threshold forces all hypercube subdivisions. -/
theorem no_sublinear_threshold : ¬ HypercubeSubdivisionProblem := by
  rintro ⟨q, hqo, hq⟩
  have hbound := hqo.bound (show (0 : ℝ) < 1 / 4096 by norm_num)
  rw [Filter.eventually_atTop] at hbound
  rcases hbound with ⟨N, hN⟩
  let d := max N 4
  have hdN : N ≤ d := le_max_left N 4
  have hd4 : 4 ≤ d := le_max_right N 4
  obtain ⟨n, hn, G, hGfree, hGdeg⟩ := exists_hypercube_witness hd4
  have hqd := hN d hdN
  have hnonneg : (0 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ d :=
    mul_nonneg (Nat.cast_nonneg d) (pow_nonneg zero_le_two _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hqd
  have hqle : q d ≤ avgDegree G := by
    have h1 : q d ≤ |q d| := le_abs_self (q d)
    linarith
  exact hGfree (hq d n hn G hqle)

end KimLiu2401
