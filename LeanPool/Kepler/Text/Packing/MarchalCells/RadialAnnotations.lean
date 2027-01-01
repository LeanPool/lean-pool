/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Symmetry, RadialAnnotations
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Marchal-Cell Permutation Symmetries and Vertex Characterization (`RVFXZBU`, `HDTFNFZ`, `YNHYJIT`)

Port of Flyspeck `packing/RVFXZBU.hl`, `packing/HDTFNFZ.hl`, and `packing/YNHYJIT.hl`.
-/

@[expose] public section

/-! ### Section: `Symmetry` -/
section
namespace Kepler.Text

open Kepler.Geom Set

/-! ### Tail-fixed permutation kit -/

private theorem mem_iff_getD {α : Type*} [Inhabited α] {ul : List α} {x : α} :
    x ∈ ul ↔ ∃ k, k < ul.length ∧ ul.getD k default = x := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, hk] using h⟩,
    fun ⟨k, hk, h⟩ => ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, hk] using h⟩⟩

private theorem perm_lt_iff {p : Equiv.Perm ℕ} {i : ℕ}
    (hperm : permutes p (Set.Icc 0 (i - 1))) (hfix : ∀ j, i ≤ j → p j = j) (m : ℕ) :
    m < i ↔ p m < i := by
  constructor
  · intro hm
    have hp := (hperm m).mp ⟨Nat.zero_le _, by omega⟩
    simp only [Set.mem_Icc] at hp
    omega
  · intro hm
    by_contra hge
    rw [hfix m (by omega)] at hm
    omega

private theorem perm_symm_lt {p : Equiv.Perm ℕ} {i : ℕ}
    (hfix : ∀ j, i ≤ j → p j = j) {m : ℕ} (hm : m < i) : p.symm m < i := by
  by_contra hge
  have h1 := hfix (p.symm m) (by omega)
  rw [Equiv.apply_symm_apply] at h1
  omega

private theorem toFinset_leftActionList_fix {p : Equiv.Perm ℕ} {ul : List V3} {i : ℕ}
    (hlen : ul.length = i) (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    ((leftActionList p ul).toFinset : Set V3) = (ul.toFinset : Set V3) := by
  ext x
  simp only [Finset.mem_coe, List.mem_toFinset, leftActionList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact mem_iff_getD.2 ⟨p.symm j, hlen ▸ perm_symm_lt hfix (hlen ▸ hj), hx⟩
  · intro hx
    obtain ⟨k, hk, hkx⟩ := mem_iff_getD.1 hx
    exact ⟨p k, hlen ▸ (perm_lt_iff hperm hfix k).1 (hlen ▸ hk), by rwa [Equiv.symm_apply_apply]⟩

private theorem leftActionList_refl {α : Type*} [Inhabited α] (ul : List α) :
    leftActionList (Equiv.refl ℕ) ul = ul := by
  apply List.ext_get
  · simp [leftActionList]
  · intro n _ h2; simp [leftActionList, h2]

private theorem eq_refl_of_fix {p : Equiv.Perm ℕ}
    (h0 : p 0 = 0) (hfix : ∀ j, 1 ≤ j → p j = j) : p = Equiv.refl ℕ :=
  Equiv.ext fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h0
    · simpa using hfix j hj

private theorem perm_pair_cases {p : Equiv.Perm ℕ}
    (hperm : permutes p (Set.Icc 0 1)) (hfix : ∀ j, 2 ≤ j → p j = j) :
    p = Equiv.refl ℕ ∨
      ∀ u0 u1 u2 u3 : V3, leftActionList p [u0, u1, u2, u3] = [u1, u0, u2, u3] := by
  have hp0 : p 0 ≤ 1 := ((hperm 0).mp ⟨Nat.zero_le _, by omega⟩).2
  have hp1 : p 1 ≤ 1 := ((hperm 1).mp ⟨Nat.zero_le _, by omega⟩).2
  have hne : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
  rcases Nat.eq_zero_or_pos (p 0) with h0 | h0pos
  · left
    exact eq_refl_of_fix h0 fun j hj => by
      rcases Nat.lt_or_ge j 2 with hlt | hge
      · have : j = 1 := by omega
        subst this; omega
      · exact hfix j hge
  · right
    have h0 : p 0 = 1 := by omega
    have h1 : p 1 = 0 := by omega
    have hs0 : p.symm 0 = 1 := by rw [← h1, Equiv.symm_apply_apply]
    have hs1 : p.symm 1 = 0 := by rw [← h0, Equiv.symm_apply_apply]
    have hs2 : p.symm 2 = 2 := p.symm_apply_eq.mpr (hfix 2 le_rfl).symm
    have hs3 : p.symm 3 = 3 := p.symm_apply_eq.mpr (hfix 3 (by omega)).symm
    intro u0 u1 u2 u3
    simp [leftActionList, List.range_succ, hs0, hs1, hs2, hs3]

/-! ### Voronoi & `{0,1}`-swap invariance kit -/

private theorem closestPoint_congr {K : Set V3} {x x' : V3}
    (h : ∀ y ∈ K, dist x y = dist x' y) : closestPoint K x = closestPoint K x' := by
  refine congrArg Classical.epsilon (funext fun y => propext ?_)
  constructor <;> rintro ⟨hy, hmin⟩ <;> refine ⟨hy, fun z hz => ?_⟩
  · rw [← h y hy, ← h z hz]; exact hmin z hz
  · rw [h y hy, h z hz]; exact hmin z hz

private theorem voronoiList_eq_of_toFinset {V : Set V3} {ul vl : List V3}
    (h : (ul.toFinset : Set V3) = (vl.toFinset : Set V3)) : voronoiList V ul = voronoiList V vl :=
  congrArg (voronoiSet V) h

private theorem toFinset_swap_head {a b : V3} {l : List V3} :
    ((a :: b :: l).toFinset : Set V3) = ((b :: a :: l).toFinset : Set V3) := by
  ext x; simp; tauto

private theorem voronoiList_mono {V : Set V3} {ul vl : List V3}
    (hsub : (ul.toFinset : Set V3) ⊆ (vl.toFinset : Set V3)) : voronoiList V vl ⊆ voronoiList V ul
      := by
  intro x hx
  refine Set.mem_sInter.2 fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := hw
  exact Set.mem_sInter.1 hx _ ⟨v, hsub hv, rfl⟩

private theorem voronoiList_dist_eq {V : Set V3} {ul : List V3} {a b x : V3}
    (hx : x ∈ voronoiList V ul) (ha : a ∈ (ul.toFinset : Set V3)) (hb : b ∈ (ul.toFinset : Set V3))
    (haV : a ∈ V) (hbV : b ∈ V) : dist x a = dist x b :=
  le_antisymm
    ((Set.mem_sInter.1 hx _ ⟨a, ha, rfl⟩) b hbV)
    ((Set.mem_sInter.1 hx _ ⟨b, hb, rfl⟩) a haV)

private theorem seg_dist_eq {a b x y : V3} (h1 : dist a x = dist a y)
    (h2 : dist b x = dist b y) {p : V3} (hp : p ∈ segment ℝ a b) : dist p x = dist p y := by
  change a ∈ bis x y at h1
  change b ∈ bis x y at h2
  change p ∈ bis x y
  rw [BIS_EQ_HYPERPLANE] at h1 h2 ⊢
  obtain ⟨α, β, _, _, hαβ, rfl⟩ := hp
  simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  linear_combination α * h1 + β * h2 + hαβ * ((y : Fin 3 → ℝ) ⬝ᵥ y - (x : Fin 3 → ℝ) ⬝ᵥ x)

private theorem omegaListN1_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 1 = omegaListN V [u0, u1, u2, u3] 1 := by
  change closestPoint (voronoiList V (truncateSimplex 1 [u1, u0, u2, u3])) u1 =
    closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3])) u0
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
    voronoiList_eq_of_toFinset toFinset_swap_head]
  refine closestPoint_congr fun y hy => ?_
  rw [dist_comm u1 y, dist_comm u0 y]
  exact (voronoiList_dist_eq hy (by simp) (by simp) hu0 hu1).symm

private theorem omegaListN2_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2 := by
  change closestPoint (voronoiList V (truncateSimplex 2 [u1, u0, u2, u3]))
      (omegaListN V [u1, u0, u2, u3] 1) =
    closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 1)
  rw [omegaListN1_swap V u0 u1 u2 u3 hu0 hu1,
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2,
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
    voronoiList_eq_of_toFinset toFinset_swap_head]

private theorem omegaListN3_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3 := by
  change closestPoint (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3]))
      (omegaListN V [u1, u0, u2, u3] 2) =
    closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2)
  rw [omegaListN2_swap V u0 u1 u2 u3 hu0 hu1,
    TRUNCATE_SIMPLEX_EXPLICIT_3 u1 u0 u2 u3,
    TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3,
    voronoiList_eq_of_toFinset toFinset_swap_head]

private theorem mxi_congr {V : Set V3} {ul xl : List V3}
    (hhl2 : hl (truncateSimplex 2 xl) = hl (truncateSimplex 2 ul))
    (hω2 : omegaListN V xl 2 = omegaListN V ul 2)
    (hω3 : omegaListN V xl 3 = omegaListN V ul 3)
    (hseg : ∀ q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3),
      dist q (hdV xl) = dist q (hdV ul)) :
    mxi V xl = mxi V ul := by
  unfold mxi
  rw [hhl2, hω2, hω3]
  split_ifs with hcond
  · rfl
  · refine congrArg Classical.epsilon (funext fun q => propext ?_)
    rw [convexHull_pair]
    exact ⟨fun ⟨hq, hd⟩ => ⟨hq, by rwa [← hseg q hq]⟩,
      fun ⟨hq, hd⟩ => ⟨hq, by rwa [hseg q hq]⟩⟩

private theorem mxi_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
  have hω2 : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiList V [u0, u1] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hbar (by omega)
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
    exact voronoiList_mono (by simp [Set.subset_def]) h
  have hω3 : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiList V [u0, u1] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hbar le_rfl
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3] at h
    exact voronoiList_mono (by simp [Set.subset_def]) h
  refine mxi_congr ?_ (omegaListN2_swap V u0 u1 u2 u3 hu0 hu1)
    (omegaListN3_swap V u0 u1 u2 u3 hu0 hu1) fun q hq => ?_
  · simp only [hl, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]
    exact congrArg radV toFinset_swap_head
  · exact seg_dist_eq
      (voronoiList_dist_eq hω2 (by simp) (by simp) hu1 hu0)
      (voronoiList_dist_eq hω3 (by simp) (by simp) hu1 hu0) hq

private theorem mcell2_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    mcell 2 V [u1, u0, u2, u3] = mcell 2 V [u0, u1, u2, u3] := by
  have hhl1 : hl (truncateSimplex 1 [u1, u0, u2, u3]) = hl (truncateSimplex 1 [u0, u1, u2, u3]) :=
    by
    simp only [hl, (TRUNCATE_SIMPLEX_EXPLICIT_1 _ _ _ _).2.2]
    exact congrArg radV toFinset_swap_head
  have hhl0 : hl [u1, u0, u2, u3] = hl [u0, u1, u2, u3] := congrArg radV toFinset_swap_head
  simp only [mcell, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
    mcell2, List.tail_cons, hdV, List.headD_cons, hhl1, hhl0]
  split_ifs
  · rw [mxi_swap V u0 u1 u2 u3 hu0 hu1 hbar, omegaListN3_swap V u0 u1 u2 u3 hu0 hu1,
      Set.inter_comm (rconeGe u1 u0 _) (rconeGe u0 u1 _), Set.pair_comm u1 u0]
  · rfl

/-! ### The `S₃` left-action kit -/

private theorem permutes_four {p : Equiv.Perm ℕ} (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) : permutes p {i : ℕ | i < 4} := by
  intro x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_cases hx3 : x < 3
    · have hp := (hperm x).1 ⟨Nat.zero_le _, by omega⟩
      exact Nat.lt_of_le_of_lt hp.2 (by decide)
    · have : x = 3 := by omega
      subst this; rw [hfix 3 le_rfl]; decide
  · intro hpx
    by_contra hx
    rw [hfix x (by omega)] at hpx
    omega

private theorem leftActionList_four (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3) :
    leftActionList p [u0, u1, u2, u3] =
      [[u0, u1, u2, u3].getD (p.symm 0) default, [u0, u1, u2, u3].getD (p.symm 1) default,
       [u0, u1, u2, u3].getD (p.symm 2) default, [u0, u1, u2, u3].getD (p.symm 3) default] := by
  simp [leftActionList, List.range_succ]

private theorem getD_symm_mem {p : Equiv.Perm ℕ} (u0 u1 u2 u3 : V3)
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) {j : ℕ} (hj : j < 3) :
    [u0, u1, u2, u3].getD (p.symm j) default ∈ ({u0, u1, u2} : Set V3) := by
  have hs := perm_symm_lt hfix hj
  interval_cases h : p.symm j <;> simp

private theorem toFinset_trunc2_leftAction {p : Equiv.Perm ℕ} (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    ((truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])).toFinset : Set V3) = {u0, u1, u2} := by
  rw [leftActionList_four, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]
  ext x
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
    · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
    · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
  · have hmem : ∀ k < 3, ∃ j < 3, [u0, u1, u2, u3].getD (p.symm j) default =
        [u0, u1, u2, u3].getD k default := fun k hk =>
      ⟨p k, Nat.lt_of_le_of_lt ((hperm k).1 ⟨Nat.zero_le _, by omega⟩).2 (by decide),
        by rw [Equiv.symm_apply_apply]⟩
    rintro (rfl | rfl | rfl)
    · obtain ⟨j, hj, he⟩ := hmem 0 (by decide)
      interval_cases j
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)
    · obtain ⟨j, hj, he⟩ := hmem 1 (by decide)
      interval_cases j
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)
    · obtain ⟨j, hj, he⟩ := hmem 2 (by decide)
      interval_cases j
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)

private theorem affDim_voronoiList_pair (V : Set V3) (a b : V3)
    (hp : Packing V) (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (hhl : hl [a, b] < Real.sqrt 2) :
    affDim (voronoiList V [a, b]) = 2 := by
  have hpair : ([a, b].toFinset : Set V3) = ({a, b} : Set V3) := by simp
  have hsub : ([a, b].toFinset : Set V3) ⊆ V := by rw [hpair]; exact Set.pair_subset ha hb
  have hind : ¬ affineDependent (([a, b].toFinset : Set V3)) := by
    rw [affineDependent, not_not, hpair]
    have : Fintype ↥({a, b} : Set V3) := (Set.toFinite _).fintype
    have hcard : Fintype.card ↥({a, b} : Set V3) = 0 + 2 := by
      have hn : Nat.card ({a, b} : Set V3) = 2 := by
        change ({a, b} : Set V3).ncard = 2
        rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
      rw [Nat.card_eq_fintype_card] at hn; omega
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({a, b} : Set V3) => (x : V3)) hcard, Subtype.range_coe,
      vectorSpan_pair, finrank_span_singleton (show (a -ᵥ b : V3) ≠ 0 from sub_ne_zero.mpr hne)]
    norm_num
  rw [YIFVQDV_lemma_aff_dim V [a, b] hp hsub hind hhl]
  have hinter : (⋂₀ {bis (hdV [a, b]) v | v ∈ ([a, b].toFinset : Set V3)}) = bis a b := by
    ext q
    simp only [hdV, List.headD_cons, hpair, Set.mem_sInter, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h _ ⟨b, Or.inr rfl, rfl⟩,
      fun h _ ⟨w, hw, hwT⟩ => hwT ▸ hw.elim (fun hwa => hwa ▸ rfl) (fun hwb => hwb ▸ h)⟩
  rw [hinter, BIS_EQ_HYPERPLANE]
  have heq : {x : V3 | 2 * ((b - a) ⬝ᵥ x) = b ⬝ᵥ b - a ⬝ᵥ a} =
      {x : V3 | (b - a) ⬝ᵥ x = (b ⬝ᵥ b - a ⬝ᵥ a) / 2} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq]
  exact affDim_hyperplane (sub_ne_zero.mpr (Ne.symm hne)) _

private theorem barV_three_leftAction {V : Set V3} {ul : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    barV V 3 (leftActionList p ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
  set yl := leftActionList p [u0, u1, u2, u3] with hyl
  set g : ℕ → V3 := fun j => [u0, u1, u2, u3].getD (p.symm j) default
  have hyllen : yl.length = 4 := by rw [hyl, LENGTH_LEFT_ACTION_LIST]; rfl
  have hyl_exp : yl = [g 0, g 1, g 2, g 3] := leftActionList_four p u0 u1 u2 u3
  have hVsub : ([u0, u1, u2, u3].toFinset : Set V3) ⊆ V := BARV_SUBSET V 3 _ hbar
  have htri : ({u0, u1, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by simp
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := fun x hx =>
    hVsub (by simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢; tauto)
  have hg0V : g 0 ∈ V := htriV (getD_symm_mem u0 u1 u2 u3 hfix (by decide))
  have hg1V : g 1 ∈ V := htriV (getD_symm_mem u0 u1 u2 u3 hfix (by decide))
  have hg01 : g 0 ≠ g 1 := fun he =>
    (CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [u0, u1, u2, u3]
      (BARV_IMP_LENGTH_EQ_CARD V _ 3 hpack hbar).2 (p.symm 0) (p.symm 1)
      (by have := perm_symm_lt hfix (m := 0) (by decide); change p.symm 0 < 4; omega)
      (by have := perm_symm_lt hfix (m := 1) (by decide); change p.symm 1 < 4; omega)
      (fun h => absurd (p.symm.injective h) (by decide))) he
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hbar (by decide)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  have hhl2 : hl [g 0, g 1] < Real.sqrt 2 := by
    have hsub_t : ([g 0, g 1].toFinset : Set V3) ⊆ ({u0, u1, u2} : Set V3) := by
      intro x hx
      rcases (by simpa using hx : x = g 0 ∨ x = g 1) with rfl | rfl
      · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
      · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
    have hrad := RADV_MONO ({u0, u1, u2} : Set V3) (([g 0, g 1].toFinset : Set V3))
      (htri ▸ BARV_AFFINE_INDEPENDENT V [u0, u1, u2] 2 hpack hbar2)
      hsub_t (fun h => by
        have hm : g 0 ∈ ([g 0, g 1].toFinset : Set V3) := by simp
        rw [h] at hm; exact hm)
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h1
    exact lt_of_le_of_lt hrad (by rwa [htri])
  have hsetf : (yl.toFinset : Set V3) = ([u0, u1, u2, u3].toFinset : Set V3) :=
    SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p (by simpa using permutes_four hperm hfix)
  refine ⟨hyllen, ?_⟩
  rintro vl ⟨hinit, hpos⟩
  have hle : vl.length ≤ 4 := by have := INITIAL_SUBLIST_LENGTH_LE hinit; omega
  have hvltrunc := INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hinit (by omega : 1 ≤ vl.length)
  refine ⟨by omega, fun x hx => hVsub (hsetf ▸ SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit hx), ?_⟩
  interval_cases hlen : vl.length
  · have hv : vl = [g 0] := by
      rw [hvltrunc.1]; change truncateSimplex 0 yl = [g 0]
      rw [hyl_exp, TRUNCATE_0_EQ_HEAD _ (by simp)]; rfl
    rw [hv, VORONOI_LIST_SING, AFF_DIM_VORONOI_CLOSED V (g 0) hpack]; norm_num
  · have hv : vl = [g 0, g 1] := by
      rw [hvltrunc.1]; change truncateSimplex 1 yl = [g 0, g 1]
      rw [hyl_exp]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 (g 0) (g 1) (g 2) (g 3)).2.2
    rw [hv, affDim_voronoiList_pair V (g 0) (g 1) hpack hg0V hg1V hg01 hhl2]; norm_num
  · have hset3 : (vl.toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by
      rw [hvltrunc.1, hyl, toFinset_trunc2_leftAction u0 u1 u2 u3 hperm hfix, htri]
    rw [voronoiList_eq_of_toFinset hset3]
    exact (hbar2.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
  · have hv : vl = yl := by
      rw [hvltrunc.1]; exact TRUNCATE_SIMPLEX_REFL 3 yl hyllen
    rw [hv, voronoiList_eq_of_toFinset hsetf]
    exact (hbar.2 [u0, u1, u2, u3] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2

private theorem omega2_eq_circumcenter (V : Set V3) (u0 u1 u2 u3 : V3)
    (hpack : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (h1 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2) :
    omegaListN V [u0, u1, u2, u3] 2 = circumcenter (((truncateSimplex 2 [u0, u1, u2, u3]).toFinset :
      Set V3)) := by
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h1 ⊢
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by decide)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, XNHPWAB1 V [u0, u1, u2] 2 hpack hbar2 h1]

private theorem omega3_eq_of_set {V : Set V3} {wl zl : List V3}
    (hlen : wl.length = 4) (hlen2 : zl.length = 4)
    (hset : (wl.toFinset : Set V3) = (zl.toFinset : Set V3))
    (hω2 : omegaListN V wl 2 = omegaListN V zl 2) :
    omegaListN V wl 3 = omegaListN V zl 3 := by
  change closestPoint (voronoiList V (truncateSimplex 3 wl)) (omegaListN V wl 2) =
    closestPoint (voronoiList V (truncateSimplex 3 zl)) (omegaListN V zl 2)
  rw [TRUNCATE_SIMPLEX_REFL 3 wl hlen, TRUNCATE_SIMPLEX_REFL 3 zl hlen2,
    hω2, voronoiList_eq_of_toFinset hset]

/-- HOL `LEFT_ACTION_LIST_PROPERTIES` (marchal2.hl:4460-4474): the `S₃` action on
`leftActionList p ul` preserves `barV V 3`, the omega points 2 and 3, and `mxi`. -/
theorem LEFT_ACTION_LIST_PROPERTIES {V : Set V3} {ul xl : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hsat : saturated V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul := by
  subst hxl
  have _ := hsat; have _ := h2
  have hbxl := barV_three_leftAction hpack hbar h1 hperm hfix
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
  obtain ⟨w0, w1, w2, w3, hwl⟩ := BARV_3_EXPLICIT V (leftActionList p [u0, u1, u2, u3]) hbxl
  rw [hwl] at hbxl ⊢
  have hset_pref3 : ([w0, w1, w2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2, ← hwl]
    exact toFinset_trunc2_leftAction u0 u1 u2 u3 hperm hfix
  have hset_pref3u : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by
    ext x; simp
  have hset_tr2 : ((truncateSimplex 2 [w0, w1, w2, w3]).toFinset : Set V3) =
      ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3, hset_pref3u]
  have hset_full : ([w0, w1, w2, w3].toFinset : Set V3) = ([u0, u1, u2, u3].toFinset : Set V3) := by
    rw [← hwl]
    exact SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p
      (by simpa using permutes_four hperm hfix)
  have hhl2 : hl (truncateSimplex 2 [w0, w1, w2, w3]) =
      hl (truncateSimplex 2 [u0, u1, u2, u3]) := congrArg radV hset_tr2
  have hω2 : omegaListN V [w0, w1, w2, w3] 2 = omegaListN V [u0, u1, u2, u3] 2 := by
    rw [omega2_eq_circumcenter V w0 w1 w2 w3 hpack hbxl (hhl2.symm ▸ h1),
      omega2_eq_circumcenter V u0 u1 u2 u3 hpack hbar h1, hset_tr2]
  have hω3 : omegaListN V [w0, w1, w2, w3] 3 = omegaListN V [u0, u1, u2, u3] 3 :=
    omega3_eq_of_set hbxl.1 hbar.1 hset_full hω2
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := fun x hx =>
    BARV_SUBSET V 3 _ hbar (by simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  have hw0_tri : w0 ∈ ({u0, u1, u2} : Set V3) := hset_pref3 ▸ (by simp)
  have hw0V : w0 ∈ V := htriV hw0_tri
  have hu0V : u0 ∈ V := htriV (by simp)
  have hw0_pref : w0 ∈ ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3u]; exact hw0_tri
  have hu0_pref : u0 ∈ ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]; simp
  have hmxi : mxi V [w0, w1, w2, w3] = mxi V [u0, u1, u2, u3] :=
    mxi_congr hhl2 hω2 hω3 fun q hq => seg_dist_eq
      (voronoiList_dist_eq (OMEGA_LIST_N_IN_VORONOI_LIST V _ 3 2 hbar (by decide))
        hw0_pref hu0_pref hw0V hu0V)
      (voronoiList_dist_eq (OMEGA_LIST_N_IN_VORONOI_LIST V _ 3 3 hbar le_rfl)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3, ← hset_full]; simp)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3]; simp) hw0V hu0V)
      hq
  exact ⟨hbxl, hω2, hω3, hmxi⟩

/-! ## RVFXZBU: cell invariance under the left action -/

/-- HOL `RVFXZBU_concl` (RVFXZBU.hl:32-36): permuting the first `i` points
of a `barV V 3` list by `p` leaves the cell `mcell i` unchanged. -/
theorem RVFXZBU {V : Set V3} {ul : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    mcell i V (leftActionList p ul) = mcell i V ul := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [eq_refl_of_fix (hfix 0 le_rfl) (fun j _ => hfix j (Nat.zero_le j)), leftActionList_refl]
  · have h0 : p 0 = 0 := by
      have hp0 := (hperm 0).mp ⟨le_rfl, le_rfl⟩
      simp only [Set.mem_Icc] at hp0; omega
    rw [eq_refl_of_fix h0 hfix, leftActionList_refl]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rcases perm_pair_cases hperm hfix with rfl | hswap
    · rw [leftActionList_refl]
    · have hVsub := BARV_SUBSET V 3 _ hbar
      rw [hswap u0 u1 u2 u3]
      exact mcell2_swap V u0 u1 u2 u3 (hVsub (by simp)) (hVsub (by simp)) hbar
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    have hsetFull : ((leftActionList p [u0, u1, u2, u3]).toFinset : Set V3) = ([u0, u1, u2,
      u3].toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p (by simpa using permutes_four hperm hfix)
    have hsetTr2 : ((truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])).toFinset : Set V3) =
        ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
      rw [toFinset_trunc2_leftAction u0 u1 u2 u3 hperm hfix,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      ext x; simp
    have hhlFull : hl (leftActionList p [u0, u1, u2, u3]) = hl [u0, u1, u2, u3] :=
      congrArg radV hsetFull
    have hhlTr2 : hl (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) =
        hl (truncateSimplex 2 [u0, u1, u2, u3]) := congrArg radV hsetTr2
    simp only [mcell, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, mcell3, hhlTr2, hhlFull]
    split_ifs with hcond
    · obtain ⟨-, -, -, hmxi⟩ :=
        LEFT_ACTION_LIST_PROPERTIES (V := V) (p := p) hpack hsat hbar hcond.1 hcond.2 hperm hfix rfl
      rw [hsetTr2, hmxi]
    · rfl
  · have hset := toFinset_leftActionList_fix hbar.1 hperm hfix
    have hhl : hl (leftActionList p ul) = hl ul := congrArg radV hset
    simp only [mcell, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, mcell4, hhl, hset]

/-! ## HDTFNFZ: vertices of a non-null cell -/

/-- HOL `HDTFNFZ_concl` (HDTFNFZ.hl:32-38): for a non-null cell, `VX V X = V ∩ X`. -/
theorem HDTFNFZ {V : Set V3} {ul : List V3} {k : ℕ} {v : V3} {X : Set V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hX : X = mcell k V ul) (hnull : ¬nullSet X) :
    VX V X = V ∩ X := by
  classical
  let _ := v
  have hwit : (min k 4 : ℕ) ≤ 4 ∧ barV V 3 ul ∧ X = mcell (min k 4) V ul := by
    refine ⟨Nat.min_le_right k 4, hbar, ?_⟩
    rcases le_or_gt k 4 with hle | hgt
    · rwa [min_eq_left hle]
    · rw [min_eq_right (by omega : 4 ≤ k), hX]
      simp [mcell, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by
        omega]
  set pp := cellParams V X
  have hsel : pp.1 ≤ 4 ∧ barV V 3 pp.2 ∧ X = mcell pp.1 V pp.2 :=
    Classical.epsilon_spec
      (p := fun p : ℕ × List V3 => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2)
      ⟨(min k 4, ul), hwit⟩
  have hXne : X ≠ ∅ := fun he => hnull (by rw [nullSet, he]; exact MeasureTheory.measure_empty)
  by_cases hm0 : pp.1 = 0
  · have hvx : VX V X = ∅ := by simp [VX, hnull, hm0, pp]
    rw [hvx, hsel.2.2, hm0]
    exact (LEPJBDJ_0 V pp.2 hsat hpack hsel.2.1).symm
  · have hne : mcell pp.1 V pp.2 ≠ ∅ := hsel.2.2 ▸ hXne
    have hvx : VX V X = ((truncateSimplex (pp.1 - 1) pp.2).toFinset : Set V3) := by
      simp [VX, hnull, hm0, pp]
    rw [hvx, hsel.2.2]
    exact (LEPJBDJ V pp.2 pp.1 hsat hpack hsel.2.1 (by omega) hsel.1 hne).symm

/-! ## YNHYJIT: left-action invariance of omega points -/

/-- HOL `YNHYJIT_concl` (YNHYJIT.hl:33-40): when the level `i-1` truncation is small and the
whole simplex is large, the left action of a permutation of `0..i-1` preserves `barV` and the
omega points at levels `i-1..3`. -/
theorem YNHYJIT {V : Set V3} {ul vl : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hi : i ∈ ({2, 3, 4} : Set ℕ))
    (h1 : hl (truncateSimplex (i - 1) ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, i - 1 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j := by
  subst hvl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rcases perm_pair_cases hperm hfix with rfl | hswap
    · rw [leftActionList_refl]; exact ⟨hbar, fun _ _ _ => rfl⟩
    · have hVsub := BARV_SUBSET V 3 _ hbar
      have hu0 : u0 ∈ V := hVsub (by simp)
      have hu1 : u1 ∈ V := hVsub (by simp)
      rw [hswap u0 u1 u2 u3]
      refine ⟨⟨rfl, ?_⟩, fun j hj1 hj3 => ?_⟩
      · rintro wl ⟨hinit, hpos⟩
        have hle : wl.length ≤ 4 := INITIAL_SUBLIST_LENGTH_LE hinit
        have htr := INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hinit hpos
        refine ⟨by omega,
          fun x hx => hVsub (toFinset_swap_head ▸ SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit hx), ?_⟩
        interval_cases hlen : wl.length
        · have hv : wl = [u1] := by
            rw [htr.1]; change truncateSimplex 0 [u1, u0, u2, u3] = [u1]
            rw [TRUNCATE_0_EQ_HEAD _ (by simp)]; rfl
          rw [hv, VORONOI_LIST_SING, AFF_DIM_VORONOI_CLOSED V u1 hpack]; norm_num
        · rw [htr.1, (TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
            voronoiList_eq_of_toFinset toFinset_swap_head]
          exact (hbar.2 [u0, u1] ⟨INITIAL_SUBLIST_APPEND [u0, u1] [u2, u3], by simp⟩).2.2
        · rw [htr.1, (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2,
            voronoiList_eq_of_toFinset toFinset_swap_head]
          exact (hbar.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_APPEND [u0, u1, u2] [u3], by simp⟩).2.2
        · rw [htr.1]; change affDim (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3])) + 4 = 4
          rw [TRUNCATE_SIMPLEX_REFL 3 _ (by simp), voronoiList_eq_of_toFinset toFinset_swap_head]
          exact (hbar.2 [u0, u1, u2, u3] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
      · interval_cases j
        · exact omegaListN1_swap V u0 u1 u2 u3 hu0 hu1
        · exact omegaListN2_swap V u0 u1 u2 u3 hu0 hu1
        · exact omegaListN3_swap V u0 u1 u2 u3 hu0 hu1
  · obtain ⟨hbxl, hω2, hω3, -⟩ :=
      LEFT_ACTION_LIST_PROPERTIES (V := V) (p := p) hpack hsat hbar h1 h2 hperm hfix rfl
    refine ⟨hbxl, fun j hj1 hj3 => ?_⟩
    interval_cases j
    · exact hω2
    · exact hω3
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3] at h1
    linarith

end Kepler.Text
end

/-! ### Section: `RadialAnnotations` -/
section
/-!
# Marchal Cells: Radial Annotations, Cone Convexity, and Closedness (`marchal2.hl`, Part 1)

Port of Flyspeck `packing/marchal2.hl` (lines 57–608):
* Reconstructed radial annotations (`radial_p12`, `radialNorm_p12`, `eventuallyRadial_p12`)
  and orthogonal projection `projHL`.
* `AFF_GE_2_2`, `MEASURABLE_ROGERS`, `CONVEX_RCONE_GE`, `FINITE_PERMUTE_3/4`,
  `DIHV_SYM`, `RCONE_GT_SUBSET_RCONE_GE`, `MCELL_EXPLICIT`.
* Closedness of Rogers simplices, radial cones, and polyhedral `affGe` cones
  (`CLOSED_ROGERS`, `CLOSED_RCONE_GE`, `SEGMENT_INTER_CBALL_LEMMA`,
  `BARV_IMP_HL_1_POS_LT`, `p12_isClosed_affGe_pair_pair`).
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Reconstructed radial annotations (defining file absent from export) -/

/-- HOL `radial r x C` (reconstruction; see file header). -/
def radialP12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, r ≤ dist u x ∧ dist u x ≤ r + ε ∧ u ∉ C

/-- HOL `radial_norm r x C` (reconstruction; see file header). -/
def radialNormP12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, dist u x ∈ Icc r (r + ε) ∧ u ∉ C

/-- HOL `eventually_radial x C` (reconstruction; see file header). -/
def eventuallyRadialP12 (x : V3) (C : Set V3) : Prop := ∃ r, radialP12 r x C

/-! ## Helper kit -/

/-- HOL `projection e x` reconstruction (see file header). -/
def projHL (e x : V3) : V3 := projection x e

/-- `convex hull {a, b} = segment ℝ a b`. -/
theorem p12_hull_pair (a b : V3) : convexHull ℝ {a, b} = segment ℝ a b :=
  convexHull_pair a b

private theorem p12_mem_affGe_of_mem {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ s ∪ t) : v ∈ affGe s t := by
  have hvF : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr hv
  refine ⟨fun p => if p = v then 1 else 0, hfin, ?_,
    fun p _ => by change 0 ≤ (if p = v then (1 : ℝ) else 0); split_ifs <;> norm_num, ?_⟩
  · change v = ∑ p ∈ hfin.toFinset, (if p = v then (1 : ℝ) else 0) • p
    rw [Finset.sum_eq_single v (fun _ _ h => by simp [h]) (fun h => absurd hvF h)]
    simp
  · change (∑ p ∈ hfin.toFinset, (if p = v then (1 : ℝ) else 0)) = 1
    simp [hvF]

/-- A vertex of `s` lies in `affGe s t` (finite `s ∪ t`). -/
theorem p12_mem_affGe_vertex {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ s) : v ∈ affGe s t :=
  p12_mem_affGe_of_mem hfin (Set.mem_union_left _ hv)

/-- A vertex of `t` lies in `affGe s t` (finite `s ∪ t`). -/
theorem p12_mem_affGe_vertex_t {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ t) : v ∈ affGe s t :=
  p12_mem_affGe_of_mem hfin (Set.mem_union_right _ hv)

/-- `affGe s t` is convex for finite `s ∪ t`. -/
theorem p12_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨f1, _, hx1, hx2, hx3⟩ := hx
  obtain ⟨f2, _, hy1, hy2, hy3⟩ := hy
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_,
    fun p hp => add_nonneg (mul_nonneg ha (hx2 p hp)) (mul_nonneg hb (hy2 p hp)), ?_⟩
  · change a • x + b • y = ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q) • q
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hx1, hy1]
  · change (∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx3, hy3]
    linarith

/-! ## marchal2.hl:57 AFF_GE_2_2 -/

private theorem p12_sum_pair {M : Type*} [AddCommMonoid M] (a b : V3) (g : V3 → M) :
    ∑ p ∈ ({a, b} : Finset V3), g p = g a + if a = b then 0 else g b := by
  by_cases h : a = b
  · subst h; simp
  · rw [Finset.sum_pair h, ite_eq_right h]

/-- HOL `AFF_GE_2_2` (marchal2.hl:57): explicit weight characterization of
`aff_ge {x,v} {w,z}` under disjointness of the two pairs. -/
theorem AFF_GE_2_2 (x v w z : V3) (hdis : Disjoint ({x, v} : Set V3) ({w, z} : Set V3)) :
    affGe {x, v} {w, z} =
      {y : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • w + t4 • z} := by
  have hfinUV : (({x, v} : Set V3) ∪ {w, z}).Finite := by simp
  have hFdis : Disjoint ({x, v} : Finset V3) ({w, z} : Finset V3) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact Set.disjoint_left.1 hdis (by simpa using ha) (by simpa using hb)
  have hF_eq : ∀ hfin : (({x, v} : Set V3) ∪ {w, z}).Finite,
      hfin.toFinset = ({x, v} : Finset V3) ∪ ({w, z} : Finset V3) := fun hfin => by
    ext a; simp; tauto
  ext y
  simp only [affGe, Affsign, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hfin, hy, hneg, hsum⟩
    refine ⟨f x, if x = v then 0 else f v, f w, if w = z then 0 else f z,
      hneg w (by simp), by by_cases h : w = z <;> simp [h, hneg z (by simp)], ?_, ?_⟩
    · rw [hF_eq hfin, Finset.sum_union hFdis, p12_sum_pair, p12_sum_pair] at hsum
      linarith
    · rw [hy, hF_eq hfin, Finset.sum_union hFdis, p12_sum_pair, p12_sum_pair]
      split_ifs <;> simp [add_assoc]
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, htsum, hty⟩
    refine ⟨fun p => (if p = x then t1 else 0) + (if p = v then t2 else 0) +
        (if p = w then t3 else 0) + (if p = z then t4 else 0), hfinUV, ?_, ?_, ?_⟩
    · have hterm : ∀ (a : V3) (c : ℝ), a ∈ hfinUV.toFinset →
          ∑ p ∈ hfinUV.toFinset, (if p = a then c else 0) • p = c • a := fun a c ha => by
        rw [Finset.sum_eq_single a (fun _ _ h => by simp [h]) (fun h => absurd ha h)]
        simp
      change y = ∑ p ∈ hfinUV.toFinset, _
      simp_rw [add_smul, Finset.sum_add_distrib]
      rw [hterm x t1 (by simp), hterm v t2 (by simp), hterm w t3 (by simp), hterm z t4 (by simp),
        hty]
    · intro p hp
      have hnx : p ≠ x := fun h => Set.disjoint_left.1 hdis (h ▸ by simp) hp
      have hnv : p ≠ v := fun h => Set.disjoint_left.1 hdis (h ▸ by simp) hp
      simp only [hnx, hnv, ite_false, zero_add]
      exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    · change (∑ p ∈ hfinUV.toFinset, _) = 1
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hfinUV.mem_toFinset,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ite_true]
      exact htsum

/-! ## marchal2.hl:68 MEASURABLE_ROGERS -/

private theorem p12_rogers_finite (V : Set V3) (ul : List V3) :
    (omegaListN V ul '' {j : ℕ | j < ul.length}).Finite :=
  ((Set.finite_lt_nat ul.length).image _).subset fun _ h => h

/-- HOL `MEASURABLE_ROGERS` (marchal2.hl:68). -/
theorem MEASURABLE_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    MeasurableSet (rogers V ul) :=
  ((p12_rogers_finite V ul).isCompact_convexHull ℝ).isClosed.measurableSet

/-! ## marchal2.hl:90 CONVEX_RCONE_GE -/

/-- HOL `CONVEX_RCONE_GE` (marchal2.hl:90). -/
theorem CONVEX_RCONE_GE (a : V3) (b : V3) (r : ℝ) (hr : 0 ≤ r) :
    Convex ℝ (rconeGe a b r) := by
  intro x hx y hy u v hu hv huv
  simp only [rconeGe, Set.mem_ofPred_eq] at hx hy ⊢
  have hsub : u • x + v • y - a = u • (x - a) + v • (y - a) := by
    have h1 : a = u • a + v • a := by rw [← add_smul, huv, one_smul]
    conv_lhs => rw [h1]
    rw [smul_sub, smul_sub]; abel
  have hdist : dist (u • x + v • y) a ≤ u * dist x a + v * dist y a := by
    rw [dist_eq_norm, hsub]
    calc ‖u • (x - a) + v • (y - a)‖ ≤ ‖u • (x - a)‖ + ‖v • (y - a)‖ := norm_add_le _ _
      _ = u * dist x a + v * dist y a := by
          simp [norm_smul, Real.norm_eq_abs, dist_eq_norm, abs_of_nonneg hu, abs_of_nonneg hv]
  have hdot : (u • x + v • y - a) ⬝ᵥ (b - a) =
      u * ((x - a) ⬝ᵥ (b - a)) + v * ((y - a) ⬝ᵥ (b - a)) := by
    rw [← inner_eq_dot, hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot]
  have h1 : u * (dist x a * dist b a * r) ≤ u * ((x - a) ⬝ᵥ (b - a)) :=
    mul_le_mul_of_nonneg_left hx hu
  have h2 : v * (dist y a * dist b a * r) ≤ v * ((y - a) ⬝ᵥ (b - a)) :=
    mul_le_mul_of_nonneg_left hy hv
  have h3 : dist (u • x + v • y) a * (dist b a * r) ≤
      (u * dist x a + v * dist y a) * (dist b a * r) :=
    mul_le_mul_of_nonneg_right hdist (mul_nonneg dist_nonneg hr)
  linarith

/-! ## marchal2.hl:163 / :166 FINITE_PERMUTE_3 / FINITE_PERMUTE_4 -/

private theorem p12_finite_permute (n : ℕ) :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, n ≤ j → p j = j} := by
  have hlt : ∀ (p : {p : Equiv.Perm ℕ | ∀ j, n ≤ j → p j = j}) (i : Fin n), p.val i < n := by
    intro p i
    by_contra h
    have := p.val.injective (p.property (p.val i) (Nat.le_of_not_lt h)).symm
    omega
  refine Finite.of_injective (f := fun p (i : Fin n) => (⟨p.val i, hlt p i⟩ : Fin n)) ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  refine Subtype.ext (Equiv.ext fun j => ?_)
  by_cases hj : j < n
  · exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
  · exact (hp j (Nat.le_of_not_lt hj)).trans (hq j (Nat.le_of_not_lt hj)).symm

/-- HOL `FINITE_PERMUTE_3` (marchal2.hl:163). -/
theorem FINITE_PERMUTE_3 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 3 ≤ j → p j = j} :=
  p12_finite_permute 3

/-- HOL `FINITE_PERMUTE_4` (marchal2.hl:166). -/
theorem FINITE_PERMUTE_4 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 4 ≤ j → p j = j} :=
  p12_finite_permute 4

/-! ## marchal2.hl:194 DIHV_SYM -/

/-- HOL `DIHV_SYM` (marchal2.hl:194): `dihV x y z t = dihV y x z t`. -/
theorem DIHV_SYM (x y z t : V3) : dihV x y z t = dihV y x z t := by
  simp only [dihV]
  congr 1 <;> (ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dotProduct,
    Fin.sum_univ_three]; ring)

/-! ## marchal2.hl:255 RCONE_GT_SUBSET_RCONE_GE -/

/-- HOL `RCONE_GT_SUBSET_RCONE_GE` (marchal2.hl:255). -/
theorem RCONE_GT_SUBSET_RCONE_GE (z w : V3) (h : ℝ) :
    rconeGt z w h ⊆ rconeGe z w h := fun _ hx =>
  le_of_lt (show dist _ z * dist w z * h < _ from hx)

/-! ## marchal2.hl:262 MCELL_EXPLICIT -/

/-- HOL `MCELL_EXPLICIT` (marchal2.hl:262): the `mcell` dispatch on `i`. -/
theorem MCELL_EXPLICIT (k : ℕ) (V : Set V3) (ul : List V3) :
    mcell 0 V ul = mcell0 V ul ∧
    mcell 1 V ul = mcell1 V ul ∧
    mcell 2 V ul = mcell2 V ul ∧
    mcell 3 V ul = mcell3 V ul ∧
    (4 ≤ k → mcell k V ul = mcell4 V ul) :=
  ⟨rfl, rfl, rfl, rfl, fun hk => by
    rw [mcell, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]⟩

/-! ## marchal2.hl:291 / :306 EVENTUALLY_RADIAL_* -/

/-- HOL `EVENTUALLY_RADIAL_EMPTY` (marchal2.hl:291). -/
theorem EVENTUALLY_RADIAL_EMPTY (v : V3) : eventuallyRadialP12 v ∅ :=
  ⟨0, le_rfl, fun ε hε => ⟨v, by simp, by simpa using hε.le, by simp⟩⟩

/-- HOL `EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET` (marchal2.hl:306). -/
theorem EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET (v : V3) (S : Set V3) (hS : v ∉ S)
    (hc : IsClosed S) : eventuallyRadialP12 v S := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hc.isOpen_compl v hS
  refine ⟨0, le_rfl, fun ε hε => ?_⟩
  have hpos : 0 ≤ min e ε / 2 := by positivity
  set u := v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hdist : dist u v = min e ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    simp
  refine ⟨u, dist_nonneg, by linarith [min_le_right e ε], fun hu => ?_⟩
  exact hsub (Metric.mem_ball.mpr (by linarith [min_le_left e ε])) hu

/-! ## marchal2.hl:349–487 Closedness & `BARV_IMP_HL_1_POS_LT` -/

/-- HOL `CLOSED_CONVEX_HULL_FINITE` (marchal2.hl:349). -/
theorem CLOSED_CONVEX_HULL_FINITE (s : Set V3) (hs : s.Finite) :
    IsClosed (convexHull ℝ s) :=
  (hs.isCompact_convexHull ℝ).isClosed

/-- HOL `CLOSED_ROGERS` (marchal2.hl:355). -/
theorem CLOSED_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (rogers V ul) :=
  ((p12_rogers_finite V ul).isCompact_convexHull ℝ).isClosed

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_1` (marchal2.hl:376). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_1 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (((truncateSimplex 2 ul).toFinset : Set V3) ∪ {mxi V ul})) :=
  (((truncateSimplex 2 ul).toFinset.finite_toSet.union (Set.finite_singleton
    _)).isCompact_convexHull ℝ).isClosed

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_2` (marchal2.hl:396). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_2 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (ul.toFinset : Set V3)) :=
  (ul.toFinset.finite_toSet.isCompact_convexHull ℝ).isClosed

/-- HOL `CLOSED_RCONE_GE` (marchal2.hl:413). -/
theorem CLOSED_RCONE_GE (v0 v1 : V3) (a : ℝ) (_ha : 0 < a) : IsClosed (rconeGe v0 v1 a) := by
  have hc1 : Continuous fun x : V3 => dist x v0 * dist v1 v0 * a := by fun_prop
  have hc2 : Continuous fun x : V3 => (x - v0) ⬝ᵥ (v1 - v0) := by fun_prop
  exact isClosed_le hc1 hc2

/-- HOL `SEGMENT_INTER_CBALL_LEMMA` (marchal2.hl:2481). -/
theorem SEGMENT_INTER_CBALL_LEMMA (x : V3) (r : ℝ) (a b : V3)
    (h1 : dist x a ≤ r) (h2 : r ≤ dist x b) :
    ∃ c : V3, c ∈ segment ℝ a b ∧ dist x c = r := by
  have hcont : ContinuousOn (fun t : ℝ => dist x (AffineMap.lineMap a b t)) (uIcc (0 : ℝ) 1) :=
    (Continuous.dist continuous_const AffineMap.lineMap_continuous).continuousOn
  have key : r ∈ uIcc (dist x (AffineMap.lineMap a b (0 : ℝ)))
      (dist x (AffineMap.lineMap a b (1 : ℝ))) := by
    simpa [AffineMap.lineMap_apply] using mem_uIcc_of_le h1 h2
  obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc hcont key
  exact ⟨AffineMap.lineMap a b t,
    lineMap_mem_segment ℝ a b (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht), hval⟩

/-- HOL `BARV_IMP_HL_1_POS_LT` (marchal2.hl:487). -/
theorem BARV_IMP_HL_1_POS_LT (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    0 < hl (truncateSimplex 1 ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hbar1 : barV V 1 [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 _ hb (by omega)
  have hne : u0 ≠ u1 := by
    have haff := MHFTTZN1 V [u0, u1] 1 _hp hbar1
    intro he
    rw [he, show ([u1, u1].toFinset : Set V3) = ({u1} : Set V3) by simp,
      affDim_singleton] at haff
    omega
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, HL_EQ_DIST0 V 1 [u0, u1] _hp hbar1,
    show ([u0, u1].toFinset : Set V3) = {u0, u1} by simp, CIRCUMCENTER_2]
  change 0 < dist (midpoint ℝ u0 u1) u0
  rw [dist_midpoint_left, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_pos (by norm_num) (dist_pos.mpr hne)

/-! ### Closure kit for the `CLOSED_MCELL` `k = 2` wedge `affGe` -/

section
open scoped Pointwise

private theorem p12_orthant_span_mem {a b x y t : ℝ}
    (hx : 0 ≤ x - t * a) (hy : 0 ≤ y - t * b) :
    (x, y) ∈ (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) :=
  ⟨(x - t * a, y - t * b), ⟨hx, hy⟩, t • (a, b),
    Submodule.mem_span_singleton.2 ⟨t, rfl⟩, by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] <;> ring⟩

/-- The closed plane orthant stays closed after adding any line. -/
private theorem p12_closed_orthant_add_line (a b : ℝ) :
    IsClosed (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) := by
  wlog ha : 0 ≤ a generalizing a b
  · have hneg : Submodule.span ℝ {(-a, -b)} = Submodule.span ℝ {(a, b)} := by
      rw [show (-a, -b) = (-1 : ℝ) • (a, b) by ext <;> simp]
      exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) _
    rw [← hneg]
    exact this (-a) (-b) (by linarith)
  rcases eq_or_lt_of_le ha with rfl | hap
  · by_cases hb : b = 0
    · subst hb
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))) =
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨?_, fun h => p12_orthant_span_mem (t := 0) (by simpa using h.1) (by simpa using
          h.2)⟩
        rintro ⟨p, hp, _, hq, hxy⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
        have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
        have hx : p.1 = x := by simpa using h1
        have hy : p.2 = y := by simpa using h2
        exact ⟨hx ▸ hp.1, hy ▸ hp.2⟩
      rw [hset]
      exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {((0 : ℝ), b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨?_, fun hx => p12_orthant_span_mem (t := y / b) (by simpa)
          (by rw [div_mul_cancel₀ _ hb, sub_self])⟩
        rintro ⟨p, hp, _, hq, hxy⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
        have hx : p.1 = x := by simpa using congrArg Prod.fst hxy
        exact hx ▸ hp.1
      rw [hset]; exact isClosed_Ici.preimage continuous_fst
  · rcases lt_trichotomy b 0 with hbn | rfl | hbp
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ -b * q.1 + a * q.2} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, _, hq, hxy⟩
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
          have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] at h1 h2
          rw [← h1, ← h2]
          nlinarith
        · intro hxy
          refine p12_orthant_span_mem (t := y / b) ?_ (by rw [div_mul_cancel₀ _ hbn.ne, sub_self])
          rw [show x - y / b * a = (b * x - a * y) / b by field_simp [hbn.ne]]
          exact div_nonneg_of_nonpos (by linarith) hbn.le
      rw [hset]
      exact isClosed_Ici.preimage
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, (0 : ℝ))} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.2} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨?_, fun hy => p12_orthant_span_mem (t := x / a)
          (by rw [div_mul_cancel₀ _ hap.ne', sub_self]) (by simpa)⟩
        rintro ⟨p, hp, _, hq, hxy⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
        have hy : p.2 = y := by simpa using congrArg Prod.snd hxy
        exact hy ▸ hp.2
      rw [hset]; exact isClosed_Ici.preimage continuous_snd
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = Set.univ := by
        ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
        refine p12_orthant_span_mem (t := min (x / a) (y / b)) ?_ ?_
        · have := mul_le_mul_of_nonneg_right (min_le_left (x / a) (y / b)) hap.le
          rw [div_mul_cancel₀ _ hap.ne'] at this; linarith
        · have := mul_le_mul_of_nonneg_right (min_le_right (x / a) (y / b)) hbp.le
          rw [div_mul_cancel₀ _ hbp.ne'] at this; linarith
      rw [hset]; exact isClosed_univ

private theorem p12_closed_slab_add_subspace (T : Submodule ℝ (ℝ × ℝ × ℝ)) :
    IsClosed (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ))) := by
  let π₀ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun r => (r.2.1, r.2.2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  set W := Submodule.map π₀ T
  have hbase : (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ))) =
      π₀ ⁻¹' (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) + (W : Set (ℝ × ℝ))) := by
    ext z; simp only [Set.mem_add, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨k, hk, t, ht, rfl⟩
      exact ⟨(k.2.1, k.2.2), hk, π₀ t, ⟨t, ht, rfl⟩, map_add π₀ k t⟩
    · rintro ⟨p, hp, _, ⟨t, ht, rfl⟩, hzp⟩
      exact ⟨(z.1 - t.1, (p.1, p.2)), hp, t, ht,
        Prod.ext (sub_add_cancel _ _) (Prod.ext (congrArg Prod.fst hzp) (congrArg Prod.snd hzp))⟩
  rw [hbase]
  refine IsClosed.preimage π₀.continuous_of_finiteDimensional ?_
  rcases eq_or_ne W ⊥ with hbot | hne
  · rw [hbot, show (⊥ : Submodule ℝ (ℝ × ℝ)) = Submodule.span ℝ {((0 : ℝ), (0 : ℝ))} by
      ext x; simp [Submodule.mem_span_singleton, Prod.ext_iff, eq_comm]]
    exact p12_closed_orthant_add_line 0 0
  · rcases eq_or_ne W ⊤ with htop | hne2
    · rw [htop]
      have htop' : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          ((⊤ : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))) = Set.univ :=
        Set.eq_univ_of_forall fun z => ⟨0, ⟨le_rfl, le_rfl⟩, z, Submodule.mem_top, zero_add z⟩
      rw [htop']; exact isClosed_univ
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hspan : W = Submodule.span ℝ {v} := by
        have hle : Submodule.span ℝ {v} ≤ W := Submodule.span_le.2 (Set.singleton_subset_iff.2 hvW)
        refine le_antisymm ?_ hle
        by_contra hcon
        have hlt : Submodule.span ℝ {v} < W := lt_of_le_of_ne hle fun e => hcon (e.symm ▸ le_rfl)
        have hf1 : Module.finrank ℝ ↥(Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
        have hf2 := Submodule.finrank_lt_finrank_of_lt hlt
        have hf3 : Module.finrank ℝ ↥W ≤ Module.finrank ℝ (ℝ × ℝ) := Submodule.finrank_le W
        have hf4 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
        exact hne2 (Submodule.eq_top_of_finrank_eq (by omega))
      rw [hspan]
      exact p12_closed_orthant_add_line v.1 v.2

private def p12_affGeLin (a b c d : V3) : (ℝ × ℝ × ℝ) →ₗ[ℝ] V3 where
  toFun r := r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' _ _ := by simp [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]

private theorem p12_Ψ_image_closed (a b c d : V3) :
    IsClosed ((p12_affGeLin a b c d) ''
      ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
  set Ψ := p12_affGeLin a b c d
  have hKcl := p12_closed_slab_add_subspace (LinearMap.ker Ψ)
  have hGcl : IsClosed ((LinearMap.range Ψ : Submodule ℝ V3) : Set V3) :=
    Submodule.isClosed_of_finiteDimensional _
  refine IsSeqClosed.isClosed fun x y hxy hx => ?_
  choose z hz using fun n => (Set.mem_image _ _ _).1 (hxy n)
  have hxmem : ∀ n, x n ∈ (LinearMap.range Ψ : Submodule ℝ V3) := fun n => ⟨z n, (hz n).2⟩
  have hy : y ∈ (LinearMap.range Ψ : Submodule ℝ V3) := hGcl.isSeqClosed hxmem hx
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective Ψ.rangeRestrict
    (LinearMap.range_rangeRestrict Ψ)
  have hσkey : ∀ w : LinearMap.range Ψ, Ψ (σ w) = w.val := fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hσ w)
  have hsub : ∀ n, σ ⟨x n, hxmem n⟩ ∈
      (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
        (LinearMap.ker Ψ : Set _)) := fun n =>
    ⟨z n, (hz n).1, σ ⟨x n, hxmem n⟩ - z n,
      by simp [LinearMap.mem_ker, hσkey, (hz n).2], by abel_nf⟩
  have hlim : Filter.Tendsto (fun n => σ ⟨x n, hxmem n⟩) Filter.atTop (nhds (σ ⟨y, hy⟩)) :=
    (σ.continuous_of_finiteDimensional.tendsto _).comp (tendsto_subtype_rng.2 hx)
  obtain ⟨k, hk, t, ht, heq⟩ := hKcl.isSeqClosed hsub hlim
  refine ⟨k, hk, ?_⟩
  have h1 : Ψ (σ ⟨y, hy⟩) = Ψ (k + t) := congrArg Ψ heq.symm
  rw [hσkey, map_add, LinearMap.mem_ker.1 ht, add_zero] at h1
  exact h1.symm

theorem p12_isClosed_affGe_pair_pair {a b c d : V3}
    (hdis : Disjoint ({a, b} : Set V3) ({c, d} : Set V3)) :
    IsClosed (affGe {a, b} {c, d}) := by
  have hrep : affGe {a, b} {c, d} =
      (a + ·) '' ((p12_affGeLin a b c d) ''
        ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
    rw [AFF_GE_2_2 a b c d hdis]
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t1, t2, t3, t4, ht3, ht4, hsum, rfl⟩
      refine ⟨p12_affGeLin a b c d (t2, t3, t4), ⟨(t2, t3, t4), ⟨ht3, ht4⟩, rfl⟩, ?_⟩
      rw [show t1 = 1 - t2 - t3 - t4 by linarith]
      change a + (t2 • (b - a) + t3 • (c - a) + t4 • (d - a)) = _
      module
    · rintro ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, rfl⟩
      refine ⟨1 - r.1 - r.2.1 - r.2.2, r.1, r.2.1, r.2.2, hr1, hr2, by ring, ?_⟩
      change a + (r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a)) = _
      module
  rw [hrep]
  exact (Homeomorph.addLeft a).isClosed_image.2 (p12_Ψ_image_closed a b c d)

/-! ### Scratch 2: disjointness + the two kit theorems -/

theorem p12_sqrt2_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem p12_barV_head_tail_ne {V : Set V3} {u0 u1 u2 u3 : V3}
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) : u0 ≠ u1 := by
  have hbar1 : barV V 1 [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 _ hb (by norm_num)
  have haff := MHFTTZN1 V [u0, u1] 1 hp hbar1
  intro he
  rw [he, show ([u1, u1].toFinset : Set V3) = ({u1} : Set V3) by simp,
    affDim_singleton] at haff
  omega

end

end Kepler.Text
end
end
