/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: VoronoiFacets, RogersCover, VoronoiAffDim
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Logic.Equiv.Set

/-!
# Rogers Simplices: Bisector Faces, Voronoi Facets, and `GLTVHUM` (`Rogers.hl`, Part 1A)
-/

@[expose] public section

/-! ### Section: `VoronoiFacets` -/
section
namespace Kepler.Text

open Kepler.Geom Set EuclideanGeometry

/-! ## Rogers.hl:35-521 — faces of the bisector halfspace -/

theorem BIS_FACE_OF_BIS_LE (u v : V3) : FaceOf (bis u v) (bisLe u v) := by
  refine ⟨fun x hx => le_of_eq hx, CONVEX_BIS u v, fun a b x ha hb hx hseg => ?_⟩
  rw [BIS_EQ_HYPERPLANE] at hx ⊢
  rw [BIS_LE_EQ_HALFSPACE] at ha hb
  obtain ⟨t1, t2, ht1, ht2, ht12, rfl⟩ := hseg
  simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at ha hb hx ⊢
  have hnn1 : 0 ≤ t1 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ a)) := mul_nonneg ht1.le (by linarith)
  have hnn2 : 0 ≤ t2 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ b)) := mul_nonneg ht2.le (by linarith)
  have hsum : t1 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ a)) +
      t2 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ b)) = 0 := by
    linear_combination ht12 * (v ⬝ᵥ v - u ⬝ᵥ u) - hx
  exact ⟨by nlinarith, by nlinarith⟩

private theorem barV_zero (V : Set V3) (hP : Packing V) (v : V3) (hv : v ∈ V) :
    barV V 0 [v] := by
  refine ⟨by simp, ?_⟩
  rintro wl ⟨⟨yl, heq⟩, hpos⟩
  have hyl : yl = [] := List.length_eq_zero_iff.mp (by
    have := congrArg List.length heq; simp at this; omega)
  subst hyl; simp only [List.append_nil] at heq; subst heq
  refine ⟨by simp, fun z hz => ?_, ?_⟩
  · have : z = v := by simpa using hz
    exact this ▸ hv
  rw [VORONOI_LIST_SING]
  have := AFF_DIM_VORONOI_CLOSED V v hP
  simp only [List.length_cons, List.length_nil]; omega

private theorem voronoiList_eq_inters_bis (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul = voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)}
      := by
  have hhd_mem : hdV ul ∈ (ul.toFinset : Set V3) := by
    cases ul with
    | nil => simp at h1
    | cons a t => simp [hdV]
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, Set.mem_sInter, Set.mem_ofPred_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hx
    have hA : x ∈ voronoiClosed V (hdV ul) := hx (hdV ul) hhd_mem
    exact ⟨hA, fun u hu => le_antisymm (hA u (hsub hu)) (hx u hu (hdV ul) (hsub hhd_mem))⟩
  · rintro ⟨hA, hB⟩ u hu w hw
    rw [← hB u hu]; exact hA w hw

theorem KHEJKCI_GEN (V : Set V3) (k r : ℕ) (ul vl : List V3)
    (hs : saturated V) (hP : Packing V) (hk : barV V k ul) (hr : barV V r vl)
    (hinit : initialSublist ul vl) :
    FaceOf (voronoiList V vl) (voronoiList V ul) := by
  have _ := hs; have _ := hP
  obtain ⟨h, t, rfl, -⟩ := BARV_CONS V k ul hk
  obtain ⟨yl, rfl⟩ := hinit
  have hsubU : ((h :: t).toFinset : Set V3) ⊆ V := BARV_SUBSET V k _ hk
  have hsubV : (((h :: t) ++ yl).toFinset : Set V3) ⊆ V := BARV_SUBSET V r _ hr
  rw [voronoiList_eq_inters_bis V (h :: t) hsubU (by simp),
    voronoiList_eq_inters_bis V ((h :: t) ++ yl) hsubV (by simp)]
  change FaceOf (voronoiClosed V h ∩ ⋂₀ {bis h u | u ∈ (((h :: t) ++ yl).toFinset : Set V3)})
    (voronoiClosed V h ∩ ⋂₀ {bis h u | u ∈ ((h :: t).toFinset : Set V3)})
  refine ⟨fun x ⟨hx1, hx2⟩ => ⟨hx1, Set.mem_sInter.2 fun _ ⟨u, hu, hT⟩ =>
      hT ▸ hx2 _ ⟨u, by
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢
        tauto, rfl⟩⟩,
    (CONVEX_VORONOI_CLOSED V h).inter
      (convex_sInter fun _ ⟨_, _, hT⟩ => hT ▸ CONVEX_BIS _ _),
    fun a b x ⟨ha1, _⟩ ⟨hb1, _⟩ ⟨_, hx2⟩ hseg => ?_⟩
  have hstep : ∀ u ∈ (((h :: t) ++ yl).toFinset : Set V3), a ∈ bis h u ∧ b ∈ bis h u := fun u hu =>
    (BIS_FACE_OF_BIS_LE h u).2.2 a b x (ha1 u (hsubV hu)) (hb1 u (hsubV hu))
      (hx2 _ ⟨u, hu, rfl⟩) hseg
  exact ⟨⟨ha1, Set.mem_sInter.2 fun _ ⟨u, hu, hT⟩ => hT ▸ (hstep u hu).1⟩,
    ⟨hb1, Set.mem_sInter.2 fun _ ⟨u, hu, hT⟩ => hT ▸ (hstep u hu).2⟩⟩

theorem KHEJKCI (V : Set V3) (k : ℕ) (ul : List V3) (hs : saturated V)
    (hP : Packing V) (hk : barV V k ul) :
    FaceOf (voronoiList V ul) (voronoiClosed V (hdV ul)) := by
  obtain ⟨h, t, rfl, -⟩ := BARV_CONS V k ul hk
  have h0V : h ∈ V := BARV_SUBSET V k _ hk (by simp)
  simpa [VORONOI_LIST_SING, hdV] using KHEJKCI_GEN V 0 k [h] (h :: t) hs hP (barV_zero V hP h h0V)
    hk ⟨t, rfl⟩

theorem VORONOI_BARV_CANONICAL (V : Set V3) (k : ℕ) (ul : List V3)
    (hP : Packing V) (hs : saturated V) (hk : barV V k ul) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ hdV ul ∧ (a = bisLe v (hdV ul) ∨ a = bisLe (hdV ul) v)) ∧
      ∀ K' ⊂ K, voronoiList V ul ⊂
        (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K' := by
  obtain ⟨h, t, rfl, -⟩ := BARV_CONS V k ul hk
  exact VORONOI_LIST_CANONICAL V (h :: t) h t hP hs (BARV_SUBSET V k _ hk) rfl

theorem REAL_LINE_BOUNDED (a b : ℝ) (h : ∀ t : ℝ, t * a ≤ b) : a = 0 := by
  by_contra hne
  have h1 : (b + 1) / a * a = b + 1 := by field_simp
  linarith [h ((b + 1) / a)]

theorem REAL_NEG_LE_RMUL (x y z : ℝ) (hz : z < 0) : x ≤ y ↔ y * z ≤ x * z :=
  ⟨fun h => mul_le_mul_of_nonpos_right h hz.le,
   fun h => by_contra fun hxy => not_lt.2 h (mul_lt_mul_of_neg_right (not_le.mp hxy) hz)⟩

private theorem dot_self_eq_zero_imp {y : V3} (h : (y : Fin 3 → ℝ) ⬝ᵥ y = 0) : y = 0 :=
  WithLp.ofLp_injective _ (by simpa using dotProduct_self_eq_zero.mp h)

theorem HALFSPACE_EQ (a : V3) (b : ℝ) (c : V3) (d : ℝ) :
    {x : V3 | a ⬝ᵥ x ≤ b} = {x : V3 | c ⬝ᵥ x ≤ d} ↔
      (∃ t : ℝ, c = t • a ∧ d = t * b ∧ 0 < t) ∨
        (a = 0 ∧ c = 0 ∧ ((0 ≤ b ∧ 0 ≤ d) ∨ (b < 0 ∧ d < 0))) := by
  constructor
  · intro heq
    have hiff : ∀ x : V3, a ⬝ᵥ x ≤ b ↔ c ⬝ᵥ x ≤ d := fun x => by
      simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp heq x
    by_cases ha : a = 0
    · subst ha
      have hiff0 : ∀ x : V3, 0 ≤ b ↔ c ⬝ᵥ x ≤ d := fun x => by
        simpa [zero_dotProduct] using hiff x
      by_cases hc : c = 0
      · subst hc
        refine Or.inr ⟨rfl, rfl, ?_⟩
        have hz : 0 ≤ b ↔ 0 ≤ d := by simpa [zero_dotProduct] using hiff0 0
        rcases le_or_gt 0 b with hb | hb
        · exact Or.inl ⟨hb, hz.1 hb⟩
        · exact Or.inr ⟨hb, lt_of_not_ge fun hd => not_le_of_gt hb (hz.2 hd)⟩
      · exfalso
        have hcc : (c : Fin 3 → ℝ) ⬝ᵥ c ≠ 0 := fun h0 => hc (dot_self_eq_zero_imp h0)
        rcases le_or_gt 0 b with hb | hb
        · have hx := (hiff0 (((d + 1) / (c ⬝ᵥ c)) • c)).1 hb
          rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc] at hx
          linarith
        · have hx : (c : Fin 3 → ℝ) ⬝ᵥ ((d / (c ⬝ᵥ c)) • c : V3) ≤ d := by
            rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc]
          linarith [(hiff0 _).2 hx]
    · have haa : (a : Fin 3 → ℝ) ⬝ᵥ a ≠ 0 := fun h0 => ha (dot_self_eq_zero_imp h0)
      have hge0 : 0 ≤ (a : Fin 3 → ℝ) ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hsample : ∀ r : ℝ, (a : Fin 3 → ℝ) ⬝ᵥ ((r / (a ⬝ᵥ a)) • a : V3) = r := fun r => by
        rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ haa]
      have key : ∀ u : ℝ, u * ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c)) ≤
          d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c) := fun u => by
        set w := (b - u * (a ⬝ᵥ c)) / (a ⬝ᵥ a)
        have hwaa : w * (a ⬝ᵥ a) = b - u * (a ⬝ᵥ c) := div_mul_cancel₀ _ haa
        have hax : (a : Fin 3 → ℝ) ⬝ᵥ (w • a + u • c : V3) = b := by
          rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, dotProduct_add,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwaa]; ring
        have hcx : (c : Fin 3 → ℝ) ⬝ᵥ (w • a + u • c : V3) ≤ d := (hiff _).1 hax.le
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm (c : Fin 3 → ℝ)] at hcx
        have h3 := mul_le_mul_of_nonneg_right hcx hge0
        have e1 : w * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (b - u * (a ⬝ᵥ c)) * (a ⬝ᵥ c) := by
          rw [← hwaa]; ring
        nlinarith
      have hCauchy : (a ⬝ᵥ a) * (c ⬝ᵥ c) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by
        linarith [REAL_LINE_BOUNDED _ _ key]
      set s : ℝ := (a ⬝ᵥ c) / (a ⬝ᵥ a)
      have hSab : s * (a ⬝ᵥ a) = a ⬝ᵥ c := div_mul_cancel₀ _ haa
      have hcc' : (c : Fin 3 → ℝ) ⬝ᵥ c = s * (a ⬝ᵥ c) := by
        have h2 : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by
          rw [show s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (s * (a ⬝ᵥ a)) * (a ⬝ᵥ c) by ring, hSab]
        exact (mul_right_cancel₀ haa (by nlinarith : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (c ⬝ᵥ c) * (a ⬝ᵥ
          a))).symm
      have hceq : c = s • a := sub_eq_zero.mp (dot_self_eq_zero_imp (by
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, sub_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (c : Fin 3 → ℝ)]
        linear_combination hcc' + s * hSab))
      have hc_sample : ∀ r : ℝ, (c : Fin 3 → ℝ) ⬝ᵥ ((r / (a ⬝ᵥ a)) • a : V3) = s * r := fun r => by
        rw [hceq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hsample]
      have hs0 : s ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hceq
        have h1 : 0 ≤ d := by
          have := (hiff (((b - 1) / (a ⬝ᵥ a)) • a)).1 (by rw [hsample]; linarith)
          simpa [hceq, zero_dotProduct] using this
        have h2 := (hiff (((b + 1) / (a ⬝ᵥ a)) • a)).2 (by simpa [hceq, zero_dotProduct] using h1)
        rw [hsample] at h2; linarith
      have h1 : s * b ≤ d := by
        have := (hiff ((b / (a ⬝ᵥ a)) • a)).1 (hsample b).le
        rwa [hc_sample] at this
      have h4 : d / s ≤ b := by
        have := (hiff (((d / s) / (a ⬝ᵥ a)) • a)).2 (by rw [hc_sample, mul_div_cancel₀ _ hs0])
        rwa [hsample] at this
      rcases lt_or_gt_of_ne hs0 with hsneg | hpos
      · exfalso
        have hnot : ¬ ((c : Fin 3 → ℝ) ⬝ᵥ (((b + 1) / (a ⬝ᵥ a)) • a : V3) ≤ d) := fun h => by
          have := (hiff _).2 h; rw [hsample] at this; linarith
        rw [hc_sample] at hnot; linarith
      · exact Or.inl ⟨s, hceq, le_antisymm ((div_le_iff₀ hpos).mp h4 |> fun h => by linarith) h1,
        hpos⟩
  · rintro (⟨t, rfl, rfl, ht⟩ | ⟨rfl, rfl, hsign⟩)
    · ext x
      simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
      exact (mul_le_mul_iff_of_pos_left ht).symm
    · ext x
      simp only [Set.mem_ofPred_eq, WithLp.ofLp_zero, zero_dotProduct]
      rcases hsign with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · exact ⟨fun _ => hd, fun _ => hb⟩
      · exact iff_of_false (not_le.2 hb) (not_le.2 hd)

theorem HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a v w : V3) (b : ℝ) (ha : a ≠ 0)
    (h : {x : V3 | a ⬝ᵥ x ≤ b} = bisLe v w) :
    {x : V3 | a ⬝ᵥ x = b} = bis v w := by
  have h2 : {x : V3 | a ⬝ᵥ x ≤ b} =
      {y : V3 | ((2 : ℝ) • (w - v)) ⬝ᵥ y ≤ w ⬝ᵥ w - v ⬝ᵥ v} := by
    rw [h, BIS_LE_EQ_HALFSPACE]
    ext y; simp [smul_dotProduct]
  rcases (HALFSPACE_EQ a b ((2 : ℝ) • (w - v)) (w ⬝ᵥ w - v ⬝ᵥ v)).1 h2 with
    ⟨t, ht1, ht2, ht3⟩ | hcase
  · rw [BIS_EQ_HYPERPLANE v w]
    ext y
    have e1 : 2 * ((w - v) ⬝ᵥ y) = t * (a ⬝ᵥ y) := by
      have := congrArg (fun z : V3 => (z : Fin 3 → ℝ) ⬝ᵥ y) ht1
      simpa [smul_dotProduct] using this
    simp only [Set.mem_ofPred_eq, e1, ht2]
    exact ⟨fun hh => by rw [hh], fun hh => mul_left_cancel₀ ht3.ne' hh⟩
  · exact absurd hcase.1 ha

theorem FACET_OF_POLYHEDRON_EXPLICIT_BIS (V : Set V3) (K : Set (Set V3)) (s : Set V3)
    (u : V3) (h1 : K.Finite) (h2 : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ K)
    (h3 : ∀ a ∈ K, ∃ v ∈ V, v ≠ u ∧ (a = bisLe v u ∨ a = bisLe u v))
    (h4 : ∀ K' ⊂ K, s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ K') :
    ∀ c : Set V3, FacetOf c s ↔
      ∃ v ∈ V, (bisLe v u ∈ K ∨ bisLe u v ∈ K) ∧ c = s ∩ bis u v := by
  classical
  intro c
  have hbisRep : ∀ p q : V3, p ≠ q →
      (2 : ℝ) • (q - p) ≠ 0 ∧ bisLe p q = {x : V3 | ((2 : ℝ) • (q - p)) ⬝ᵥ x ≤ q ⬝ᵥ q - p ⬝ᵥ p} :=
    fun p q hpq => ⟨smul_ne_zero (by norm_num) (sub_ne_zero.mpr hpq.symm), by
      rw [BIS_LE_EQ_HALFSPACE]; ext x; simp [smul_dotProduct]⟩
  obtain ⟨a, b, hab⟩ : ∃ a : Set V3 → V3, ∃ b : Set V3 → ℝ,
      ∀ h ∈ K, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h} := by
    have hsk : ∀ h : Set V3, ∃ a : V3, ∃ b : ℝ, h ∈ K → (a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}) := fun h
      => by
      by_cases hK : h ∈ K
      · obtain ⟨v, _, hvu, rfl | rfl⟩ := h3 h hK
        · exact ⟨_, _, fun _ => hbisRep v u hvu⟩
        · exact ⟨_, _, fun _ => hbisRep u v hvu.symm⟩
      · exact ⟨0, 0, fun hm => absurd hm hK⟩
    choose a b hab using hsk
    exact ⟨a, b, fun h hK => hab h hK⟩
  rw [FACET_OF_POLYHEDRON_EXPLICIT (s := s) (F := K) a b h1 h2 hab h4 c]
  constructor
  · rintro ⟨h, hK, rfl⟩
    obtain ⟨v, hvV, _, rfl | rfl⟩ := h3 h hK
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨v, hvV, Or.inl hK, by rw [hp, BIS_SYM]⟩
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨v, hvV, Or.inr hK, by rw [hp]⟩
  · rintro ⟨v, _, hK | hK, rfl⟩
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨bisLe v u, hK, by rw [hp, BIS_SYM]⟩
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨bisLe u v, hK, by rw [hp]⟩

/-! ## Rogers.hl:523-825 — facets of Voronoi lists, existence of barV lists -/

private theorem initialSublist_prefix {w u z : List V3}
    (h1 : initialSublist w z) (h2 : initialSublist u z) (hlen : w.length ≤ u.length) :
    initialSublist w u := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.mp (ht1.symm.trans ht2) with ⟨t, hw, -⟩ | ⟨t, hu, -⟩
  · exact ⟨t, hw⟩
  · have ht0 : t = [] := List.length_eq_zero_iff.mp (by
      have := congrArg List.length hu; simp at this; omega)
    subst ht0; exact ⟨[], by simpa using hu.symm⟩

theorem IDBEZAL (V : Set V3) (ul : List V3) (k : ℕ) (F : Set V3) (hs : saturated V)
    (hP : Packing V) (hbar : barV V k ul) (h3 : k < 3) :
    FacetOf F (voronoiList V ul) ↔
      ∃ vl : List V3, F = voronoiList V vl ∧ barV V (k + 1) vl ∧
        truncateSimplex k vl = ul := by
  constructor
  · intro hF
    obtain ⟨h, t, hcons, hhd⟩ := BARV_CONS V k ul hbar
    have hcons' : ul = hdV ul :: t := hcons.trans (by rw [← hhd])
    have hsub : (ul.toFinset : Set V3) ⊆ V := BARV_SUBSET V k ul hbar
    obtain ⟨K, hKfin, hKeq, hKprop, hKmin⟩ := VORONOI_BARV_CANONICAL V k ul hP hs hbar
    obtain ⟨v, hvV, -, hFv⟩ :=
      (FACET_OF_POLYHEDRON_EXPLICIT_BIS V K (voronoiList V ul) (hdV ul) hKfin hKeq
        hKprop hKmin F).mp hF
    have hts : truncateSimplex k (ul ++ [v]) = ul :=
      ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul (ul ++ [v])).2
        ⟨INITIAL_SUBLIST_APPEND ul [v], hbar.1⟩).1
    have hFext : voronoiList V (ul ++ [v]) = F := by
      rw [← VORONOI_LIST_INTER_BIS V ul v (hdV ul) t hsub hvV hcons', hFv]
    refine ⟨ul ++ [v], hFext.symm, ⟨by simp [hbar.1], ?_⟩, hts⟩
    rintro w ⟨hwinit, hwpos⟩
    by_cases hlen : w.length ≤ k + 1
    · exact hbar.2 w ⟨initialSublist_prefix hwinit (INITIAL_SUBLIST_APPEND ul [v]) (hbar.1 ▸ hlen),
      hwpos⟩
    · have hwle := INITIAL_SUBLIST_LENGTH_LE hwinit
      simp only [List.length_append, List.length_singleton, hbar.1] at hwle
      have hwEq : w = ul ++ [v] :=
        INITIAL_SUBLIST_UNIQUE hwinit (INITIAL_SUBLIST_REFL _) (by simp [hbar.1]; omega) rfl
      subst hwEq
      refine ⟨by simp [hbar.1]; omega, fun z hz => ?_, ?_⟩
      · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hsub (by simp [hz])
        · exact hvV
      · have h1 := hF.2.2
        rw [AFF_DIM_VORONOI_LIST V ul k hbar] at h1
        rw [hFext]; simp only [List.length_append, List.length_singleton, hbar.1]; omega
  · rintro ⟨vl, rfl, hbarvl, hts⟩
    obtain ⟨hinit, -⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul vl).1 ⟨hts, by
      have := hbarvl.1
      omega⟩
    refine ⟨KHEJKCI_GEN V k (k + 1) ul vl hs hP hbar hbarvl hinit,
      BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl (k + 1) hbarvl, ?_⟩
    rw [AFF_DIM_VORONOI_LIST V vl (k + 1) hbarvl, AFF_DIM_VORONOI_LIST V ul k hbar]; omega

private theorem mem_hull_insert_facet (s : Set V3) (p0 v : V3)
    (hsp : polyhedron s) (hcomp : _root_.IsCompact s) (hp0 : p0 ∈ s) (hv : v ∈ s) :
    v = p0 ∨ ∃ f : Set V3, FacetOf f s ∧ v ∈ convexHull ℝ (insert p0 f) := by
  classical
  by_cases hv0 : v = p0
  · exact Or.inl hv0
  · right
    have hnormpos : (0 : ℝ) < ‖v - p0‖ := norm_pos_iff.2 (sub_ne_zero.2 hv0)
    set I : Set ℝ := {t : ℝ | p0 + t • (v - p0) ∈ s}
    have hIcl : IsClosed I := hcomp.isClosed.preimage (by fun_prop)
    have hone : (1 : ℝ) ∈ I := by simpa [I] using hv
    have hzero : (0 : ℝ) ∈ I := by simpa [I] using hp0
    have hbdd : BddAbove I := by
      obtain ⟨C, hC⟩ := hcomp.exists_isMaxOn ⟨p0, hp0⟩ (f := fun x : V3 => ‖x‖) (by fun_prop)
      refine ⟨(2 * ‖C‖) / ‖v - p0‖, fun t ht => (le_div_iff₀ hnormpos).2 ?_⟩
      have h1 : |t| * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul, ← add_sub_cancel_left p0 (t • (v - p0))]
        exact (norm_sub_le _ _).trans (add_le_add (hC.2 ht) le_rfl)
      have h2 : t * ‖v - p0‖ ≤ |t| * ‖v - p0‖ := mul_le_mul_of_nonneg_right (le_abs_self t)
        hnormpos.le
      have h3 : ‖p0‖ ≤ ‖C‖ := hC.2 hp0
      linarith
    set T := sSup I
    have hTmem : p0 + T • (v - p0) ∈ s := hIcl.csSup_mem ⟨0, hzero⟩ hbdd
    have hT1 : (1 : ℝ) ≤ T := le_csSup hbdd hone
    have haff : ∀ r : ℝ, p0 + r • (v - p0) ∈ (affineSpan ℝ s : Set V3) := fun r => by
      have hv2 := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ r (direction_affineSpan ℝ s ▸ vsub_mem_vectorSpan ℝ hv hp0))
        (subset_affineSpan ℝ s hp0)
      simpa [vadd_eq_add, add_comm] using hv2
    have hwint : p0 + T • (v - p0) ∉ intrinsicInterior ℝ s := fun hm => by
      obtain ⟨-, ε, hε, hball⟩ := mem_rint_iff.1 hm
      have hpos : 0 < ε / (2 * ‖v - p0‖) := div_pos hε (by linarith)
      have hd : dist (p0 + (T + ε / (2 * ‖v - p0‖)) • (v - p0)) (p0 + T • (v - p0)) < ε := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
        field_simp; linarith
      have hle := le_csSup hbdd (hball ⟨hd, haff _⟩)
      linarith
    rw [RELATIVE_INTERIOR_OF_POLYHEDRON hsp] at hwint
    have hU : p0 + T • (v - p0) ∈ ⋃₀ {f : Set V3 | FacetOf f s} :=
      by_contra fun hcon => hwint ⟨hTmem, hcon⟩
    obtain ⟨f, hf, hwf⟩ := Set.mem_sUnion.1 hU
    refine ⟨f, hf, convexHull_mono (Set.pair_subset (Set.mem_insert p0 f) (Set.mem_insert_of_mem _
      hwf)) ?_⟩
    rw [convexHull_pair, segment_eq_image']
    refine ⟨1 / T, ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).2 hT1⟩, ?_⟩
    change p0 + (1 / T) • ((p0 + T • (v - p0)) - p0) = v
    rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ (by linarith), one_smul,
      add_sub_cancel]

private theorem union_convexHull_facets (s : Set V3) (p : V3) (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) (hdim : 0 < affDim s) (hp : p ∈ s) :
    s = ⋃₀ {convexHull ℝ (insert p f) | f ∈ {f : Set V3 | FacetOf f s}} := by
  classical
  have htwo : ∃ y ∈ s, y ≠ p := by
    by_contra hall
    push Not at hall
    have hseq : s = {p} := Set.eq_singleton_iff_unique_mem.2 ⟨hp, hall⟩
    rw [hseq, affDim_singleton] at hdim; omega
  obtain ⟨y, hy, hyp⟩ := htwo
  obtain ⟨f0, hf0, -⟩ := (mem_hull_insert_facet s p y hsp hcomp hp hy).resolve_left hyp
  ext v
  constructor
  · intro hv
    by_cases hv0 : v = p
    · subst hv0
      exact ⟨_, ⟨f0, hf0, rfl⟩, subset_convexHull ℝ _ (Set.mem_insert v f0)⟩
    · obtain ⟨f, hf, hvm⟩ := (mem_hull_insert_facet s p v hsp hcomp hp hv).resolve_left hv0
      exact ⟨_, ⟨f, hf, rfl⟩, hvm⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, hvT⟩
    exact convexHull_min (Set.insert_subset hp hf.1.1) (POLYHEDRON_IMP_CONVEX hsp) hvT

theorem VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS (V : Set V3) (ul : List V3) (k : ℕ)
    (p : V3) (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hk3 : k < 3)
    (hp : p ∈ voronoiList V ul) :
    voronoiList V ul =
      ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
  have hdim : 0 < affDim (voronoiList V ul) := by rw [AFF_DIM_VORONOI_LIST V ul k hbar]; omega
  rw [union_convexHull_facets (voronoiList V ul) p
    (POLYHEDRON_VORONOI_LIST V ul hP hs (BARV_SUBSET V k ul hbar))
    (POLYTOPE_IMP_COMPACT (POLYTOPE_VORONOI_LIST_BARV V ul k hP hs hbar)) hdim hp]
  congr 1; ext T
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨vl, rfl, h2, h3⟩ := (IDBEZAL V ul k f hs hP hbar hk3).mp hf
    exact ⟨vl, ⟨h2, h3⟩, rfl⟩
  · rintro ⟨vl, ⟨h2, h3⟩, rfl⟩
    exact ⟨voronoiList V vl, (IDBEZAL V ul k _ hs hP hbar hk3).mpr ⟨vl, rfl, h2, h3⟩, rfl⟩

theorem NUMSEG_SUBSET_INDUCT (s : Set ℕ) (a b : ℕ) (ha : a ∈ s)
    (hstep : ∀ k, a ≤ k → k + 1 ≤ b → k ∈ s → k + 1 ∈ s) :
    Set.Icc a b ⊆ s := by
  intro m ⟨hma, hmb⟩
  have key : ∀ d : ℕ, a + d ≤ b → a + d ∈ s := fun d => by
    induction d with
    | zero => intro _; simpa using ha
    | succ d ih => intro h; exact hstep (a + d) (by omega) (by omega) (ih (by omega))
  have hm' : a + (m - a) = m := by omega
  rw [← hm']; exact key (m - a) (by omega)

theorem BARV_EXISTS (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ∃ vl : List V3, barV V (k + 1) vl ∧ truncateSimplex k vl = wl := by
  obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.1 (BARV_IMP_VORONOI_LIST_NOT_EMPTY V wl k hbar)
  have hpmem := hp
  rw [VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k p hP hs hbar hk3 hp] at hpmem
  obtain ⟨_, ⟨vl, hv, rfl⟩, -⟩ := Set.mem_sUnion.1 hpmem
  exact ⟨vl, hv.1, hv.2⟩

theorem BARV_EXISTS_ALT (V : Set V3) (k : ℕ) (hP : Packing V) (hs : saturated V)
    (hk3 : k ≤ 3) : ∃ ul : List V3, barV V k ul := by
  induction k with
  | zero =>
    obtain ⟨v, hv, -⟩ := TIWWFYQ V 0 hP hs
    exact ⟨[v], barV_zero V hP v hv⟩
  | succ k ih =>
    obtain ⟨ul, hul⟩ := ih (by omega)
    obtain ⟨vl, hv2, -⟩ := BARV_EXISTS V ul k hP hs (by omega) hul
    exact ⟨vl, hv2⟩

/-! ## Rogers.hl:826-1255 — GLTVHUM (Rogers simplex covering) -/

private theorem convexHull_union_hull (A B : Set V3) :
    convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) :=
  subset_antisymm
    (convexHull_min (Set.union_subset (Set.subset_union_left.trans (subset_convexHull ℝ _))
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
    (convexHull_mono (Set.union_subset_union_right A (subset_convexHull ℝ B)))

private theorem convexHull_sUnion_left (S : Set V3) (𝒞 : Set (Set V3))
    (hne : 𝒞.Nonempty) (hconv : Convex ℝ (⋃₀ 𝒞)) :
    convexHull ℝ (S ∪ ⋃₀ 𝒞) = ⋃₀ {convexHull ℝ (S ∪ c) | c ∈ 𝒞} := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  refine subset_antisymm (fun x hx => ?_)
    (Set.sUnion_subset fun _ ⟨c, hc, hT⟩ => hT ▸ convexHull_mono
      (Set.union_subset_union_right S (Set.subset_sUnion_of_mem hc)))
  by_cases hSe : S.Nonempty
  · by_cases hUe : (⋃₀ 𝒞).Nonempty
    · rw [convexHull_union hSe hUe] at hx
      obtain ⟨p, hp, q, hq, θ, ϑ, hθ0, hϑ0, hsum, rfl⟩ := mem_convexJoin.1 hx
      obtain ⟨c₁, hc₁, hqc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hq)
      exact ⟨_, ⟨c₁, hc₁, rfl⟩, convex_convexHull ℝ (S ∪ c₁)
        (convexHull_mono Set.subset_union_left hp)
        (subset_convexHull ℝ _ (Set.mem_union_right _ hqc₁)) hθ0 hϑ0 hsum⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hUe, Set.union_empty] at hx
      exact ⟨_, ⟨c₀, hc₀, rfl⟩, convexHull_mono Set.subset_union_left hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hSe, Set.empty_union] at hx
    obtain ⟨c₁, hc₁, xc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hx)
    exact ⟨_, ⟨c₁, hc₁, rfl⟩, by
      rw [Set.not_nonempty_iff_eq_empty.1 hSe, Set.empty_union]; exact subset_convexHull ℝ c₁ xc₁⟩

private theorem gltvhum_union_g (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ⋃₀ {convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)) | vl ∈
      {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} =
    voronoiList V wl := by
  have hp : omegaListN V wl k ∈ voronoiList V wl := by
    simpa [TRUNCATE_SIMPLEX_REFL k wl hbar.1] using OMEGA_LIST_N_IN_VORONOI_LIST V wl k k hbar
      le_rfl
  rw [VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k (omegaListN V wl k) hP hs hbar hk3 hp]
  congr 1; ext T
  simp only [Set.mem_ofPred_eq]
  have hom : ∀ vl : List V3, barV V (k + 1) vl → truncateSimplex k vl = wl →
      omegaListN V vl k = omegaListN V wl k := fun vl hbv hts => by
    have h5 := OMEGA_LIST_N_LEMMA V vl k 0 (by have := hbv.1; omega)
    simpa [hts] using h5
  constructor <;> rintro ⟨vl, ⟨hbv, hts⟩, rfl⟩ <;> exact ⟨vl, ⟨hbv, hts⟩, by rw [hom vl hbv hts]⟩

private theorem image_Icc_succ (f : ℕ → V3) (j k : ℕ) (hjk : j ≤ k) :
    {f i | i ∈ Finset.Icc j (k - 1)} ∪ {f k} = {f i | i ∈ Finset.Icc j k} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_Icc]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases eq_or_ne i k with rfl | hik
    · exact Or.inr rfl
    · exact Or.inl ⟨i, by omega, rfl⟩

private theorem sUnion_image_congr {α : Type*} {F : Set α} {f g : α → Set V3}
    (h : ∀ x ∈ F, f x = g x) : ⋃₀ {f x | x ∈ F} = ⋃₀ {g x | x ∈ F} := by
  ext z; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ => ⟨g x, ⟨x, hx, rfl⟩, h x hx ▸ hz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ => ⟨f x, ⟨x, hx, rfl⟩, (h x hx).symm ▸ hz⟩⟩

private theorem union_split (V : Set V3) (ul : List V3) (j k : ℕ) (hjk : j ≤ k)
    (Q : List V3 → Set V3) :
    ⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex j vl = ul}} =
    ⋃₀ {⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} |
      wl ∈ {wl : List V3 | barV V k wl ∧ truncateSimplex j wl = ul}} := by
  ext z
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, hzT⟩
    have hlen : vl.length = k + 2 := hb.1
    exact ⟨_, ⟨truncateSimplex k vl, ⟨TRUNCATE_SIMPLEX_BARV V k (k + 1) vl hb (by omega),
      (TRUNCATE_TRUNCATE_SIMPLEX vl j k hjk (by omega)).trans ht⟩, rfl⟩,
      ⟨Q vl, ⟨vl, ⟨hb, rfl⟩, rfl⟩, hzT⟩⟩
  · rintro ⟨_, ⟨wl, ⟨_, htw⟩, rfl⟩, _, ⟨v, ⟨hb, hvw⟩, rfl⟩, hzT⟩
    have hlen : v.length = k + 2 := hb.1
    exact ⟨Q v, ⟨v, ⟨hb, (TRUNCATE_TRUNCATE_SIMPLEX v j k hjk (by omega)).symm.trans
      (hvw.symm ▸ htw)⟩, rfl⟩, hzT⟩

theorem GLTVHUM_lemma1 (V : Set V3) (ul : List V3) (j : ℕ) (hP : Packing V)
    (hs : saturated V) (hj : j < 3) (hbar : barV V j ul) :
    {k : ℕ | k ∈ (Finset.Icc j 3 : Set ℕ) ∧ voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V k vl ∧ truncateSimplex j vl = ul}}} = (Finset.Icc j 3 : Set ℕ) := by
  have hbase : voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (j - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V j vl ∧ truncateSimplex j vl = ul}} := by
    have hsing : {vl : List V3 | barV V j vl ∧ truncateSimplex j vl = ul} = {ul} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hbv, hts⟩ =>
          ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST j v v).2 ⟨INITIAL_SUBLIST_REFL v, hbv.1⟩).1.symm.trans
              hts,
        by rintro rfl; exact ⟨hbar, TRUNCATE_SIMPLEX_REFL _ _ hbar.1⟩⟩
    rw [hsing]
    have hsu : ∀ (q : List V3 → Set V3), ⋃₀ {q v | v ∈ ({ul} : Set (List V3))} = q ul := fun q => by
      ext z; simp
    rw [hsu]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hbar.1
      have h0 : {omegaListN V [y] i | i ∈ Finset.Icc 0 (0 - 1)} = {y} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.zero_sub, Finset.mem_Icc]
        exact ⟨fun ⟨i, hi, h⟩ => by
            have hi0 : i = 0 := by omega
            subst hi0; exact h.symm,
          fun h => ⟨0, ⟨le_rfl, le_rfl⟩, h.symm⟩⟩
      rw [VORONOI_LIST_SING, h0, Set.singleton_union,
        Set.insert_eq_of_mem (CENTER_IN_VORONOI_CELL V y).1,
        (CONVEX_VORONOI_CLOSED V y).convexHull_eq]
    · have hempty : {omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hi, -⟩; omega
      rw [hempty, Set.empty_union, (CONVEX_VORONOI_LIST V ul).convexHull_eq]
  have hstep : ∀ k : ℕ, j ≤ k → k + 1 ≤ 3 →
      (voronoiList V ul =
        ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
          voronoiList V vl) | vl ∈ {vl : List V3 |
          barV V k vl ∧ truncateSimplex j vl = ul}}) →
      (voronoiList V ul =
        ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j k} ∪
          voronoiList V vl) | vl ∈ {vl : List V3 |
          barV V (k + 1) vl ∧ truncateSimplex j vl = ul}}) := fun k hjk hk2 ih => by
    rw [union_split V ul j k hjk]
    refine ih.trans (sUnion_image_congr fun wl hwl => ?_).symm
    have hbw := hwl.1
    have hkC := gltvhum_union_g V wl k hP hs (by omega) hbw
    obtain ⟨v0, hv0, hv0t⟩ := BARV_EXISTS V wl k hP hs (by omega) hbw
    have hstar := convexHull_sUnion_left {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)}
      {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
        v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}
      ⟨_, ⟨v0, ⟨hv0, hv0t⟩, rfl⟩⟩ (hkC.symm ▸ CONVEX_VORONOI_LIST V wl)
    have hpt : ∀ v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl},
        convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) =
        convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪
          convexHull ℝ (insert (omegaListN V v k) (voronoiList V v))) := fun v ⟨hb, htk⟩ => by
      rw [convexHull_union_hull, Set.insert_eq, ← Set.union_assoc,
        ← image_Icc_succ (omegaListN V v) j k hjk]
      have hwin : {omegaListN V v i | i ∈ Finset.Icc j (k - 1)} =
          {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} := by
        ext z; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
        have hom : ∀ i, j ≤ i → i ≤ k - 1 → omegaListN V v i = omegaListN V wl i := fun i h1 h2 =>
          by
          have hlen := hb.1
          have h5 := OMEGA_LIST_N_LEMMA V v i (k - i) (by omega)
          rwa [show i + (k - i) = k by omega, htk] at h5
        exact ⟨fun ⟨i, hi, hz⟩ => ⟨i, hi, hom i hi.1 hi.2 ▸ hz⟩,
          fun ⟨i, hi, hz⟩ => ⟨i, hi, (hom i hi.1 hi.2).symm ▸ hz⟩⟩
      rw [hwin]
    have himg2 : ⋃₀ {convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪
        convexHull ℝ (insert (omegaListN V v k) (voronoiList V v))) |
        v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} =
      ⋃₀ {convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ c) |
        c ∈ {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}} := by
      ext z; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hz⟩ => ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hz⟩,
        fun ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hz⟩ => ⟨_, ⟨v, hv, rfl⟩, hz⟩⟩
    exact (sUnion_image_congr hpt).trans (himg2.trans (hstar.symm.trans (by rw [hkC])))
  ext k
  refine ⟨fun h => h.1, fun hk => ?_⟩
  have hkle : j ≤ k ∧ k ≤ 3 := Finset.mem_Icc.1 (Finset.mem_coe.1 hk)
  exact NUMSEG_SUBSET_INDUCT
    {k : ℕ | k ∈ (Finset.Icc j 3 : Set ℕ) ∧ voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 | barV V k vl ∧ truncateSimplex j vl = ul}}}
    j 3
    ⟨Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨le_rfl, hj.le⟩), hbase⟩
    (fun k hk1 hk2 hmem =>
      ⟨Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.le_succ_of_le hk1, hk2⟩), hstep k hk1 hk2 hmem.2⟩)
    (Set.mem_Icc.2 hkle)

theorem GLTVHUM (V : Set V3) (u0 p : V3) (h : Packing V ∧ saturated V) (hu0 : u0 ∈ V) :
    p ∈ voronoiClosed V u0 ↔
      ∃ vl : List V3, barV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0] :=
  GLTVHUM_concl V u0 p h hu0

end Kepler.Text
end

/-! ### Section: `RogersCover` -/
section
/-!
# Rogers Simplices: `ODIGPXU`, `DUUNHOR`, and Circumcenter `OAPVION1..3` (`Rogers.hl`, Part 1B)

Port of Flyspeck `packing/Rogers.hl` (lines 1256–4046).
-/

namespace Kepler.Text

open Kepler.Geom Set EuclideanGeometry

/-! ## Rogers.hl:1256-1681 — Voronoi cells, ODIGPXU, omega/truncate kit -/

/-- Rogers.hl:1256 `VORONOI_CLOSED_EQ_LEMMA`. -/
theorem VORONOI_CLOSED_EQ_LEMMA (V : Set V3) (u v : V3) (_hP : Packing V) (hu : u ∈ V)
    (_hv : v ∈ V) (h : voronoiClosed V u = voronoiClosed V v) : u = v := by
  have h1 := (CENTER_IN_VORONOI_CELL V u).1
  rw [h] at h1
  exact dist_le_zero.mp (by simpa using h1 u hu)

/-- Auxiliary: `closest_point K x = x` when `x ∈ K`. -/
theorem CLOSEST_POINT_MEM (K : Set V3) (x : V3) (hx : x ∈ K) : closestPoint K x = x := by
  have h := Classical.epsilon_spec
    (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨x, hx, fun _ _ => by rw [dist_self]; exact dist_nonneg⟩
  exact (dist_le_zero.mp ((h.2 x hx).trans (by rw [dist_self]))).symm

/-- Rogers.hl:1342 `OMEGA_LIST_N_EQ`. -/
theorem OMEGA_LIST_N_EQ (V : Set V3) (ul : List V3) (i : ℕ)
    (h : omegaListN V ul i ∈ voronoiList V (truncateSimplex (i + 1) ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i :=
  CLOSEST_POINT_MEM _ _ h

/-- Rogers.hl:1267 `ODIGPXU_lemma`. -/
theorem ODIGPXU_lemma (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (_hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s ≤ t := by
  by_contra hcon
  have hst : t < s := lt_of_not_ge hcon
  have hsnz : s ≠ 0 := hs.ne'
  have hq2 : q = (1 - t / s) • p0 + (t / s) • p := smul_right_injective V3 hsnz <| by
    dsimp only
    have hsq : s • q = (s - t) • p0 + t • p := by
      have e1 : s • q + (1 - s) • p0 = (1 - t) • p0 + t • p := by rw [heq]; abel
      linear_combination (norm := module) e1
    rw [hsq, smul_add, smul_smul, smul_smul, show s * (1 - t / s) = s - t by field_simp,
      mul_div_cancel₀ _ hsnz]
  have hseg : q ∈ openSegment ℝ p0 p :=
    ⟨1 - t / s, t / s, sub_pos.mpr ((div_lt_one hs).mpr hst), div_pos ht hs, by ring, hq2.symm⟩
  exact hf (Or.inr (h2.1.2.2 p0 p q hp0 (h1.1.1 hp) hq hseg).1)

/-- Rogers.hl:1321 `ODIGPXU`. -/
theorem ODIGPXU (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s = t :=
  le_antisymm (ODIGPXU_lemma P f f' p0 p q t s hP hp0 hf h1 h2 hp hq ht hs heq)
    (ODIGPXU_lemma P f' f p0 q p s t hP hp0 (Set.union_comm f f' ▸ hf) h2 h1 hq hp hs ht heq.symm)

/-- Rogers.hl:1462 `VORONOI_SET_SUBSET`. -/
theorem VORONOI_SET_SUBSET (V : Set V3) (s t : Set V3) (h : s ⊆ t) :
    voronoiSet V t ⊆ voronoiSet V s := by
  rintro x hx _ ⟨v, hv, rfl⟩
  exact hx _ ⟨v, h hv, rfl⟩

private theorem initialSublist_truncate_truncate (ul : List V3) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 ≤ ul.length) :
    initialSublist (truncateSimplex i ul) (truncateSimplex j ul) := by
  rw [← TRUNCATE_TRUNCATE_SIMPLEX ul i j hij hj]
  exact ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST i _ _).mp
    ⟨rfl, by rw [LENGTH_TRUNCATE_SIMPLEX j ul hj]; omega⟩).1

private theorem voronoiList_initialSublist_mono (V : Set V3) (t u : List V3)
    (h : initialSublist t u) : voronoiList V u ⊆ voronoiList V t :=
  VORONOI_SET_SUBSET V (t.toFinset : Set V3) (u.toFinset : Set V3)
    (SET_OF_LIST_INITIAL_SUBLIST_SUBSET h)

/-- Rogers.hl:1360 `OMEGA_LIST_N_IN_FACET`. -/
theorem OMEGA_LIST_N_IN_FACET (V : Set V3) (ul : List V3) (k i : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hik : i < k) :
    ∃ F : Set V3, FacetOf F (voronoiList V (truncateSimplex i ul)) ∧
      voronoiList V (truncateSimplex (i + 1) ul) = F ∧
      ∀ j, i < j → j ≤ k → omegaListN V ul j ∈ F := by
  have hkle := BARV_IMP_K_LE_3 V ul k hbar
  refine ⟨voronoiList V (truncateSimplex (i + 1) ul), ?_, rfl, fun j hj hjk =>
    voronoiList_initialSublist_mono V _ _ (initialSublist_truncate_truncate ul (by omega)
      (by have := hbar.1; omega)) (OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)⟩
  rw [IDBEZAL V (truncateSimplex i ul) i _ hs hP (TRUNCATE_SIMPLEX_BARV V i k ul hbar (by omega))
    (by omega)]
  exact ⟨truncateSimplex (i + 1) ul, rfl, TRUNCATE_SIMPLEX_BARV V (i + 1) k ul hbar (by omega),
    TRUNCATE_TRUNCATE_SIMPLEX ul i (i + 1) (by omega) (by have := hbar.1; omega)⟩

/-- Rogers.hl:1433 `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`. -/
theorem OMEGA_LIST_N_IN_VORONOI_LIST_GEN (V : Set V3) (ul : List V3) (k i j : ℕ)
    (_hP : Packing V) (_hs : saturated V) (hbar : barV V k ul) (hij : i ≤ j) (hjk : j ≤ k) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex i ul) :=
  voronoiList_initialSublist_mono V _ _
    (initialSublist_truncate_truncate ul hij (by have := hbar.1; omega))
    (OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1468 `TRUNCATE_SIMPLEX_SUBSET`. -/
theorem TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (i j : ℕ) (hji : j ≤ i)
    (hi : i + 1 ≤ ul.length) :
    ((truncateSimplex j ul).toFinset : Set V3) ⊆ ((truncateSimplex i ul).toFinset : Set V3) :=
  SET_OF_LIST_INITIAL_SUBLIST_SUBSET (initialSublist_truncate_truncate ul hji hi)

/-- Rogers.hl:1484 `OMEGA_LIST_N_EQ_GEN`. -/
theorem OMEGA_LIST_N_EQ_GEN (V : Set V3) (ul : List V3) (k i j : ℕ) (_hP : Packing V)
    (_hs : saturated V) (hbar : barV V k ul) (hij : i < j) (hjk : j ≤ k)
    (hmem : omegaListN V ul i ∈ voronoiList V (truncateSimplex j ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i :=
  OMEGA_LIST_N_EQ V ul i <| voronoiList_initialSublist_mono V _ _
    (initialSublist_truncate_truncate ul (by omega) (by have := hbar.1; omega)) hmem

/-- Rogers.hl:1551 `SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`. -/
theorem SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (k : ℕ)
    (h : k + 1 ≤ ul.length) : ((truncateSimplex k ul).toFinset : Set V3) ⊆ (ul.toFinset : Set V3) :=
  SET_OF_LIST_INITIAL_SUBLIST_SUBSET
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).mp ⟨rfl, h⟩).1

/-- Rogers.hl:1641 `VORONOI_LIST_AFF_DIM`. -/
theorem VORONOI_LIST_AFF_DIM (V : Set V3) (ul : List V3) (k i : ℕ) (hbar : barV V k ul)
    (hi : i ≤ k) : affDim (voronoiList V (truncateSimplex i ul)) = 3 - i :=
  AFF_DIM_VORONOI_LIST V (truncateSimplex i ul) i (TRUNCATE_SIMPLEX_BARV V i k ul hbar hi)

/-- Rogers.hl:1499 `CARD_LE_3`. -/
theorem CARD_LE_3 {α : Type*} (s : Set α) (h1 : s ≠ ∅) (h2 : s.Finite)
    (h3 : Nat.card s ≤ 3) : ∃ x y z : α, s = {x, y, z} := by
  classical
  let := h2.fintype
  have hle : h2.toFinset.card ≤ 3 := by rwa [h2.card_toFinset, ← Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp h1
  have hxF : x ∈ h2.toFinset := h2.mem_toFinset.mpr hx
  have hins : h2.toFinset = insert x (h2.toFinset.erase x) := (Finset.insert_erase hxF).symm
  have hgc := Finset.card_erase_of_mem hxF
  rcases (by omega : (h2.toFinset.erase x).card = 0 ∨ (h2.toFinset.erase x).card = 1 ∨
      (h2.toFinset.erase x).card = 2) with h0 | h1' | h2'
  · exact ⟨x, x, x, by rw [← h2.coe_toFinset, hins, Finset.card_eq_zero.mp h0]; simp⟩
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1'
    exact ⟨x, y, y, by rw [← h2.coe_toFinset, hins, hy]; simp⟩
  · obtain ⟨y, z, -, hyz⟩ := Finset.card_eq_two.mp h2'
    exact ⟨x, y, z, by rw [← h2.coe_toFinset, hins, hyz]; simp⟩

/-! ## Rogers.hl:1521-1681 — dimension/coplanarity; Rogers.hl:1682 DUUNHOR -/

private theorem p6b_affineSpan_subset {s t : Set V3} {p : V3} (hps : p ∈ s) (hpt : p ∈ t)
    (hdir : vectorSpan ℝ s ≤ vectorSpan ℝ t) : s ⊆ (affineSpan ℝ t : Set V3) := fun x hx => by
  have hv := AffineSubspace.vadd_mem_of_mem_direction
    (direction_affineSpan ℝ t ▸ hdir (vsub_mem_vectorSpan ℝ hx hps))
    (SetLike.mem_coe.mpr (mem_affineSpan ℝ hpt))
  rwa [vsub_vadd] at hv

private theorem p6b_span_two_of_finrank {W : Submodule ℝ V3}
    (hfr : Module.finrank ℝ ↥W ≤ 2) :
    ∃ d : Fin 2 → V3, W ≤ Submodule.span ℝ (Set.range d) := by
  classical
  set B := Module.finBasis ℝ ↥W
  set n := Module.finrank ℝ ↥W
  set g : Fin n → V3 := fun j => (B j : V3)
  set d : Fin 2 → V3 := fun i => if h : (i : ℕ) < n then g ⟨i, h⟩ else 0
  refine ⟨d, ?_⟩
  have hspan : W = Submodule.span ℝ (Set.range g) := by
    conv_lhs => rw [← Submodule.map_subtype_top W, ← B.span_eq, LinearMap.map_span]
    congr 1; ext z; simp [g]
  rw [hspan]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le i.isLt hfr⟩, by simp [d, i.isLt]⟩

/-- Rogers.hl:1521 `AFF_DIM_LE_2_IMP_COPLANAR`. -/
theorem AFF_DIM_LE_2_IMP_COPLANAR (s : Set V3) (h : affDim s ≤ 2) : Coplanar s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0s⟩
  · exact ⟨0, 0, 0, Set.empty_subset _⟩
  · rw [affDim_of_nonempty ⟨p0, hp0s⟩] at h
    obtain ⟨d, hd⟩ := p6b_span_two_of_finrank (Int.ofNat_le.mp h)
    refine ⟨p0, p0 + d 0, p0 + d 1, p6b_affineSpan_subset hp0s (by simp) (hd.trans ?_)⟩
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show p0 ∈ ({p0, p0 + d 0, p0 + d 1} : Set V3) by simp)]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨p0 + d i, by fin_cases i <;> simp, by simp [vsub_eq_sub]⟩

/-- Rogers.hl:1559 `ROGERS_AFF_DIM_FULL`. -/
theorem ROGERS_AFF_DIM_FULL (V : Set V3) (ul : List V3) (hbar : barV V 3 ul)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → omegaListN V ul i ≠ omegaListN V ul j := by
  classical
  have h4len : ul.length = 4 := hbar.1
  intro i j hi4 hj4 hij hcol
  set u := omegaListN V ul i
  set S : Set V3 := omegaListN V ul '' {k : ℕ | k < 4}
  set TT : Finset ℕ := ((Finset.range 4).erase i).erase j
  have hTTcard : TT.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_range.2 hj4⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 hi4)]; simp
  have h2 : vectorSpan ℝ S ≤ Submodule.span ℝ ↑(TT.image fun k => omegaListN V ul k -ᵥ u) := by
    rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (show u ∈ S from ⟨i, hi4, rfl⟩)]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨m, hm4, rfl⟩, hxne⟩, rfl⟩
    have hmi : m ≠ i := fun h => hxne (by simp [h, u])
    have hmj : m ≠ j := fun h => hxne (by simp [h, hcol, u])
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m,
      Finset.mem_erase.2 ⟨hmj, Finset.mem_erase.2 ⟨hmi, Finset.mem_range.2 hm4⟩⟩, rfl⟩)
  have hmono : vectorSpan ℝ (convexHull ℝ S) ≤ vectorSpan ℝ S := by
    have h := vectorSpan_mono ℝ (convexHull_subset_affineSpan (𝕜 := ℝ) S)
    rwa [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan] at h
  have h3 : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ S)) ≤ 2 := by
    have hF : Module.finrank ℝ (Submodule.span ℝ (↑(TT.image fun k => omegaListN V ul k -ᵥ u) : Set
      V3)) ≤
        (TT.image fun k => omegaListN V ul k -ᵥ u).card := finrank_span_finset_le_card _
    exact (Submodule.finrank_mono (hmono.trans h2)).trans (hF.trans (Finset.card_image_le.trans_eq
      hTTcard))
  have hrogers : rogers V ul = convexHull ℝ S := by rw [rogers, h4len]
  rw [hrogers, affDim_of_nonempty ⟨u, subset_convexHull ℝ S ⟨i, hi4, rfl⟩⟩] at hdim
  omega

/-- Rogers.hl:1657 `AFF_DIM_FINITE_UNION_LE`. -/
theorem AFF_DIM_FINITE_UNION_LE (s t : Set V3) (hs : s.Finite) :
    affDim (s ∪ t) ≤ (Nat.card s : ℤ) + affDim t :=
  affDim_union_le s t hs

/-- Rogers.hl:1682 `DUUNHOR`. -/
theorem DUUNHOR (V : Set V3) (ul vl : List V3) (hP : Packing V) (hs : saturated V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hne : rogers V ul ≠ rogers V vl) :
    Coplanar (rogers V ul ∩ rogers V vl) :=
  DUUNHOR_concl V ul vl hP hs hul hvl hne

/-! ## Rogers.hl:3106-4046 — linear algebra and circumcenter kit -/

/-- Rogers.hl:3106 `AFFINE_INDEPENDENT_IMP_INDEPENDENT`. -/
theorem AFFINE_INDEPENDENT_IMP_INDEPENDENT (S : Set V3) (hS : ¬affineDependent S) :
    ∀ x ∈ S, LinearIndependent ℝ (fun y : (S \ {x} : Set V3) => (y : V3) - x) := fun x hx => by
  rw [affineDependent, not_not, affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) hx] at hS
  have hcoee : ((fun v : ↥((· -ᵥ x) '' (S \ {x})) => (v : V3)) ∘
      Equiv.Set.image (· - x) (S \ {x}) sub_left_injective) =
      (fun y : (S \ {x} : Set V3) => (y : V3) - x) := by funext y; rfl
  exact (linearIndependent_equiv' (Equiv.Set.image (· - x) (S \ {x}) sub_left_injective) hcoee).mpr
    hS

/-- Rogers.hl:3141 `ORTHOGONAL_TO_SPAN_EXISTS`. -/
theorem ORTHOGONAL_TO_SPAN_EXISTS (s t : Set V3)
    (h1 : s ⊆ (Submodule.span ℝ t : Set V3))
    (h2 : Module.finrank ℝ (Submodule.span ℝ s) < Module.finrank ℝ (Submodule.span ℝ t)) :
    ∃ v : V3, v ≠ 0 ∧ v ∈ Submodule.span ℝ t ∧ ∀ x ∈ s, x ⬝ᵥ v = 0 := by
  have hKfr := Submodule.finrank_add_inf_finrank_orthogonal' (Submodule.span_le.2 h1)
    (by omega : Module.finrank ℝ (Submodule.span ℝ s) +
      (Module.finrank ℝ (Submodule.span ℝ t) - Module.finrank ℝ (Submodule.span ℝ s)) =
      Module.finrank ℝ (Submodule.span ℝ t))
  have hKne : ((Submodule.span ℝ s)ᗮ ⊓ Submodule.span ℝ t : Submodule ℝ V3) ≠ ⊥ := fun hc => by
    rw [hc, finrank_bot] at hKfr; omega
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  exact ⟨v, hv0, hvK.2, fun x hx =>
    (inner_eq_dot x v).symm.trans ((Submodule.mem_orthogonal _ v).1 hvK.1 x (Submodule.subset_span
      hx))⟩

/-- Rogers.hl:3286 `ORTHOGONAL_TO_ALL_IMP_ZERO`. -/
theorem ORTHOGONAL_TO_ALL_IMP_ZERO (v : V3) (s : Set V3)
    (h1 : v ∈ Submodule.span ℝ s) (h2 : ∀ x ∈ s, v ⬝ᵥ x = 0) : v = 0 := by
  have hss : Submodule.span ℝ s ≤ LinearMap.ker (innerSL ℝ v).toLinearMap :=
    Submodule.span_le.mpr fun x hx => by
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      rw [inner_eq_dot]; exact h2 x hx
  exact inner_self_eq_zero.mp (hss h1)

/-- Rogers.hl:3224 `INDEPENDENT_EXPLICIT_NUMSEG`. -/
theorem INDEPENDENT_EXPLICIT_NUMSEG (v : ℕ → V3) (f : ℕ → ℝ) (n : ℕ)
    (_h1 : ∀ i j : ℕ, i ∈ Finset.Icc 1 n → j ∈ Finset.Icc 1 n → v i = v j → i = j)
    (h2 : LinearIndependent ℝ (fun i : (Finset.Icc (1 : ℕ) n : Finset ℕ) => v (i : ℕ)))
    (h3 : (∑ i ∈ Finset.Icc (1 : ℕ) n, f i • v (i : ℕ)) = 0) :
    ∀ i ∈ Finset.Icc (1 : ℕ) n, f i = 0 := fun i hi =>
  Fintype.linearIndependent_iff.mp h2 (fun j => f j)
    (by rwa [Finset.sum_coe_sort (Finset.Icc 1 n) (fun j => f j • v j)]) ⟨i, hi⟩

/-- Rogers.hl:3325 `UNIQUE_SOLUTION_lemma`. -/
theorem UNIQUE_SOLUTION_lemma (S : Set V3) (b : V3 → ℝ)
    (hS : LinearIndependent ℝ (fun x : S => (x : V3))) :
    ∃! p : V3, p ∈ Submodule.span ℝ S ∧ ∀ x ∈ S, p ⬝ᵥ x = b x := by
  classical
  let : Fintype ↥S := hS.setFinite.fintype
  have hfrU : Module.finrank ℝ (Submodule.span ℝ S) = Fintype.card ↥S := by
    have h := finrank_span_eq_card hS; rwa [Subtype.range_coe] at h
  let g : Submodule.span ℝ S →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun p x => inner ℝ (p : V3) (x : V3)
      map_add' := fun p q => funext fun x => by simp [inner_add_left]
      map_smul' := fun r p => funext fun x => by simp [real_inner_smul_left] }
  have hkinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    exact Subtype.ext <| ORTHOGONAL_TO_ALL_IMP_ZERO p S p.property fun x hx =>
      (inner_eq_dot _ _).symm.trans (congrFun hp ⟨x, hx⟩)
  have hsurj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi ℝ, hfrU])).1 hkinj
  obtain ⟨p, hp⟩ := hsurj (fun x : ↥S => b x)
  have hpPair : ∀ x ∈ S, (p : V3) ⬝ᵥ x = b x := fun x hx =>
    (inner_eq_dot _ _).symm.trans (congrFun hp ⟨x, hx⟩)
  refine ⟨p, ⟨p.property, hpPair⟩, fun q ⟨hqU, hq⟩ => sub_eq_zero.mp <|
    ORTHOGONAL_TO_ALL_IMP_ZERO (q - p) S (Submodule.sub_mem _ hqU p.property) fun x hx => ?_⟩
  rw [← inner_eq_dot, inner_sub_left, inner_eq_dot, inner_eq_dot, hq x hx, hpPair x hx, sub_self]

/-- Rogers.hl:3609 `UNIQUE_SOLUTION_AFFINE_INDEPENDENT`. -/
theorem UNIQUE_SOLUTION_AFFINE_INDEPENDENT (S : Set V3) (b : V3 → ℝ)
    (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧
      ∀ x ∈ S, ∀ y ∈ S, p ⬝ᵥ (x - y) = b x - b y := by
  classical
  obtain ⟨s0, hs0⟩ := Set.ne_empty_iff_nonempty.mp h1
  have hli := AFFINE_INDEPENDENT_IMP_INDEPENDENT S h2 s0 hs0
  set T0 : Set V3 := (· - s0) '' (S \ {s0})
  have hT0li : LinearIndependent ℝ (fun w : T0 => (w : V3)) :=
    (linearIndependent_equiv' (Equiv.Set.image (· - s0) (S \ {s0}) sub_left_injective) rfl).mp hli
  set cb : V3 → ℝ := fun w => b (w + s0) - b s0 - inner ℝ s0 w
  obtain ⟨q, ⟨hqmem, hqpair⟩, hquniq⟩ := UNIQUE_SOLUTION_lemma T0 cb hT0li
  have hspanT0 : Submodule.span ℝ T0 = vectorSpan ℝ S := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hs0]
    refine le_antisymm (Submodule.span_le.2 fun _ ⟨x, hx, hEq⟩ => hEq ▸ Submodule.subset_span ⟨x,
      hx.1, rfl⟩)
      (Submodule.span_le.2 fun _ ⟨x, hx, hEq⟩ => ?_)
    subst hEq; by_cases hxs : x = s0
    · subst hxs; simp
    · exact Submodule.subset_span ⟨x, ⟨hx, hxs⟩, rfl⟩
  refine ⟨s0 + q, ⟨?_, ?_⟩, ?_⟩
  · have hdir : (s0 + q -ᵥ s0 : V3) ∈ (affineSpan ℝ S).direction := by
      rw [direction_affineSpan, ← hspanT0]; simpa [vsub_eq_sub] using hqmem
    have hv := AffineSubspace.vadd_mem_of_mem_direction hdir (SetLike.mem_coe.mpr (mem_affineSpan ℝ
      hs0))
    rwa [vsub_vadd] at hv
  · have hpairI : ∀ z ∈ S, inner ℝ (s0 + q) (z - s0) = b z - b s0 := fun z hz => by
      by_cases hz0 : z = s0
      · subst hz0; simp
      · have hqp : inner ℝ q (z - s0) = cb (z - s0) :=
          (inner_eq_dot _ _).trans (hqpair (z - s0) ⟨z, ⟨hz, hz0⟩, rfl⟩)
        rw [inner_add_left, hqp]; simp only [cb, sub_add_cancel]; ring
    intro x hx y hy
    rw [← inner_eq_dot]
    change inner ℝ (s0 + q) (x - y) = b x - b y
    rw [show x - y = (x - s0) - (y - s0) by abel, inner_sub_right, hpairI x hx, hpairI y hy]; ring
  · rintro p' ⟨hp'mem, hp'pair⟩
    have hq'mem : p' -ᵥ s0 ∈ Submodule.span ℝ T0 := by
      rw [hspanT0, ← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hp'mem (mem_affineSpan ℝ hs0)
    have hq'cb : ∀ w ∈ T0, (p' -ᵥ s0) ⬝ᵥ w = cb w := fun _ ⟨z, hzS, hEq⟩ => by
      subst hEq
      have hkey : inner ℝ p' (z - s0) = b z - b s0 := (inner_eq_dot _ _).trans (hp'pair z hzS.1 s0
        hs0)
      rw [← inner_eq_dot]
      change inner ℝ (p' - s0) (z - s0) = b ((z - s0) + s0) - b s0 - inner ℝ s0 (z - s0)
      rw [inner_sub_left, hkey, sub_add_cancel]
    have hfin := hquniq (p' -ᵥ s0) ⟨hq'mem, hq'cb⟩
    rw [vsub_eq_sub, sub_eq_iff_eq_add] at hfin; rw [hfin, add_comm]

/-- Rogers.hl:3802 `CIRCUMCENTER_lemma`. -/
theorem CIRCUMCENTER_lemma (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧ ∀ x ∈ S, ∀ y ∈ S, dist p x = dist p y := by
  obtain ⟨y0, hy0⟩ := Set.ne_empty_iff_nonempty.mp h1
  exact ⟨circumcenter S,
    ⟨OAPVION1_concl S h1 h2, fun x hx y hy => (OAPVION2_concl S h2 x hx).symm.trans (OAPVION2_concl
        S h2 y hy)⟩,
    fun q ⟨hqm, hq⟩ => OAPVION3_concl S h2 q hqm ⟨dist q y0, fun w hw => (hq y0 hy0 w hw).symm⟩⟩

/-- Rogers.hl:3816 `CIRCUMCENTER_LEMMA`. -/
theorem CIRCUMCENTER_LEMMA (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ w ∈ S, c = dist p w :=
  ⟨circumcenter S, ⟨OAPVION1_concl S h1 h2, ⟨radV S, OAPVION2_concl S h2⟩⟩,
    fun q ⟨hqm, c, hc⟩ => OAPVION3_concl S h2 q hqm ⟨c, fun w hw => (hc w hw).symm⟩⟩

/-- Rogers.hl:3843 `OAPVION1`. -/
theorem OAPVION1 (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    circumcenter S ∈ (affineSpan ℝ S : Set V3) :=
  OAPVION1_concl S h1 h2

/-- Rogers.hl:3851 `OAPVION2`. -/
theorem OAPVION2 (S : Set V3) (h2 : ¬affineDependent S) :
    ∀ w ∈ S, radV S = dist (circumcenter S) w :=
  OAPVION2_concl S h2

/-- Rogers.hl:3892 `OAPVION3`. -/
theorem OAPVION3 (S : Set V3) (h2 : ¬affineDependent S) :
    ∀ p : V3, p ∈ (affineSpan ℝ S : Set V3) → (∃ c : ℝ, ∀ w ∈ S, dist p w = c) →
      p = circumcenter S :=
  OAPVION3_concl S h2

/-- Rogers.hl:3935 `CIRCUMCENTER_1`. -/
theorem CIRCUMCENTER_1 (x : V3) : circumcenter {x} = x := by
  have h := Classical.epsilon_spec
    (p := fun v : V3 => v ∈ (affineSpan ℝ ({x} : Set V3) : Set V3) ∧
      ∃ c : ℝ, ∀ w ∈ ({x} : Set V3), c = dist v w)
    ⟨x, mem_affineSpan ℝ (Set.mem_singleton x), 0, by simp⟩
  exact (AffineSubspace.mem_affineSpan_singleton ℝ V3).mp h.1

/-- Rogers.hl:3945 `CIRCUMCENTER_NOT_EQ`. -/
theorem CIRCUMCENTER_NOT_EQ (S : Set V3) (h1 : ¬affineDependent S)
    (h2 : 1 < Nat.card S) : ∀ x ∈ S, circumcenter S ≠ x := fun x hx hcc => by
  have hwne : ∃ w ∈ S, w ≠ x := by
    by_contra hcon
    have hsub : S ⊆ {x} := fun y hy => by_contra fun hne => hcon ⟨y, hy, hne⟩
    have hcard : Nat.card S ≤ 1 :=
      (Nat.card_mono (Set.finite_singleton x) hsub).trans (by simp)
    omega
  obtain ⟨w, hwS, hwx⟩ := hwne
  have hrw := hcc ▸ OAPVION2_concl S h1 w hwS
  have hrx := hcc ▸ OAPVION2_concl S h1 x hx
  exact hwx (dist_eq_zero.mp (by rw [← hrw, hrx, dist_self])).symm

private theorem p6_not_affdep_image (s : Set V3) (a : V3) (h2 : ¬affineDependent s) :
    ¬affineDependent ((a + ·) '' s) := by
  let hidx : ↥s ≃ ↥((a + ·) '' s : Set V3) :=
    Equiv.Set.image (a + ·) s (add_right_injective a)
  rw [affineDependent, not_not]
  exact (affineIndependent_equiv hidx).mp <|
    (AffineEquiv.constVAdd ℝ V3 a).affineIndependent_iff.mpr (not_not.mp h2)

/-- Rogers.hl:3972 `CIRCUMCENTER_TRANSLATION`. -/
theorem CIRCUMCENTER_TRANSLATION (s : Set V3) (a : V3) (h1 : s ≠ ∅)
    (h2 : ¬affineDependent s) :
    circumcenter ((fun x : V3 => a + x) '' s) = a + circumcenter s := by
  have hmem : a + circumcenter s ∈ (affineSpan ℝ ((a + ·) '' s) : Set V3) := by
    have h1' : a + circumcenter s ∈ AffineSubspace.map (AffineEquiv.constVAdd ℝ V3 a) (affineSpan ℝ
      s) :=
      AffineSubspace.mem_map.mpr ⟨circumcenter s, OAPVION1_concl s h1 h2, rfl⟩
    rwa [AffineSubspace.map_span] at h1'
  refine (OAPVION3_concl _ (p6_not_affdep_image s a h2) _ hmem ⟨radV s, ?_⟩).symm
  rintro _ ⟨z, hz, rfl⟩
  rw [dist_add_left, OAPVION2_concl s h2 z hz]

/-- Rogers.hl:4002 `RADV_TRANSLATION`. -/
theorem RADV_TRANSLATION (s : Set V3) (a : V3) (h : ¬affineDependent s) :
    radV ((fun x : V3 => a + x) '' s) = radV s := by
  rcases eq_or_ne s ∅ with rfl | hse
  · simp
  · obtain ⟨z, hzs⟩ := Set.ne_empty_iff_nonempty.mp hse
    rw [OAPVION2_concl _ (p6_not_affdep_image s a h) (a + z) ⟨z, hzs, rfl⟩,
      CIRCUMCENTER_TRANSLATION s a hse h, OAPVION2_concl s h z hzs, dist_add_left]

/-- Rogers.hl:4046 `AFF_INTER_SUBSET_INTER_AFF`. -/
theorem AFF_INTER_SUBSET_INTER_AFF (s t : Set V3) :
    (affineSpan ℝ (s ∩ t) : Set V3) ⊆
      (affineSpan ℝ s : Set V3) ∩ (affineSpan ℝ t : Set V3) := fun _ hx =>
  ⟨affineSpan_mono ℝ Set.inter_subset_left hx, affineSpan_mono ℝ Set.inter_subset_right hx⟩

end Kepler.Text
end

/-! ### Section: `VoronoiAffDim` -/
section
/-!
# Rogers Simplices: Voronoi Affine Dimension `MHFTTZN1..4` and Base Angle Cases (`Rogers.hl`, Part
1C)

Port of Flyspeck `packing/Rogers.hl` (lines 4050–5365):
* Affine dimension of `barV` point sets and Voronoi lists (`MHFTTZN_lemma`,
  `MHFTTZN_lemma2`, `MHFTTZN1..4`).
* Obtuse-angle arc/angle criteria and 1–2 point circumcenter base cases
  (`ARCV_GT_PI2`, `XYOFCGX_1`, `CIRCUMCENTER_2`, `XYOFCGX_2`, `ANGLE_GT_PI2`,
  `AZIM_COMPL_EXT`, `AZIM_EQ_SYM`).
-/

namespace Kepler.Text

open Kepler.Geom Set EuclideanGeometry

private noncomputable def p6dot (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a.ofLp x.ofLp y.ofLp
  map_smul' r x := by simp [dotProduct_smul]

private theorem p6_bis_dot (p q x : V3) :
    x ∈ bis p q ↔ 2 * ((q - p) ⬝ᵥ x) = q ⬝ᵥ q - p ⬝ᵥ p := by
  have hsq : ∀ z : V3, dist x z ^ 2 = x ⬝ᵥ x - 2 * (z ⬝ᵥ x) + z ⬝ᵥ z := fun z => by
    rw [dist_eq_norm, norm_sq_eq_dot]
    change (x.ofLp - z.ofLp) ⬝ᵥ (x.ofLp - z.ofLp) = _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x.ofLp z.ofLp]; ring
  have hsub : 2 * ((q - p) ⬝ᵥ x) = 2 * (q ⬝ᵥ x) - 2 * (p ⬝ᵥ x) := by
    change 2 * ((q.ofLp - p.ofLp) ⬝ᵥ x.ofLp) = _; rw [sub_dotProduct]; ring
  constructor
  · intro h; have h2 : dist x p ^ 2 = dist x q ^ 2 := congrArg (· ^ 2) h
    rw [hsq p, hsq q] at h2; linarith
  · intro h; refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [hsq p, hsq q]; linarith

private theorem p6_bis_affspan (p q : V3) :
    (affineSpan ℝ (bis p q) : Set V3) = bis p q := by
  by_cases hpq : p = q
  · subst hpq
    have hb : bis p p = Set.univ := by ext x; simp [bis]
    rw [hb, AffineSubspace.span_univ]; rfl
  · set c : V3 := (2 : ℝ) • (q - p)
    have hcne : c ≠ 0 := smul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm hpq))
    have hcc : c ⬝ᵥ c ≠ 0 := fun h => hcne (by have hz := dotProduct_self_eq_zero.1 h; rwa
      [WithLp.ofLp_eq_zero] at hz)
    have hcxdot : ∀ x : V3, c ⬝ᵥ x = 2 * ((q - p) ⬝ᵥ x) := fun x => by
      change ((2 : ℝ) • (q - p).ofLp) ⬝ᵥ x.ofLp = _; rw [smul_dotProduct, smul_eq_mul]
    set x0 : V3 := ((q ⬝ᵥ q - p ⬝ᵥ p) / (c ⬝ᵥ c)) • c
    have hx0 : c ⬝ᵥ x0 = q ⬝ᵥ q - p ⬝ᵥ p := by
      change c.ofLp ⬝ᵥ (((q ⬝ᵥ q - p ⬝ᵥ p) / (c ⬝ᵥ c)) • c.ofLp) = _
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc]
    have hW : bis p q = ↑(AffineSubspace.mk' x0 (LinearMap.ker (p6dot c))) := by
      ext x; rw [p6_bis_dot, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
      change 2 * ((q - p) ⬝ᵥ x) = q ⬝ᵥ q - p ⬝ᵥ p ↔ c ⬝ᵥ (x - x0) = 0
      rw [show c ⬝ᵥ (x - x0) = c ⬝ᵥ x - c ⬝ᵥ x0 from dotProduct_sub c.ofLp x.ofLp x0.ofLp,
        hx0, hcxdot x, sub_eq_zero]
    rw [hW, AffineSubspace.affineSpan_coe]

private theorem p6_affspan_eq_of_dim (s t : Set V3) (hs : s.Nonempty) (hsub : s ⊆ t)
    (ht : (affineSpan ℝ t : Set V3) = t) (hd : affDim s = affDim t) :
    (affineSpan ℝ s : Set V3) = t := by
  have hle : affineSpan ℝ s ≤ affineSpan ℝ t := affineSpan_le.2 (ht.symm ▸ hsub)
  have hdirs : (affineSpan ℝ s).direction = (affineSpan ℝ t).direction := by
    rw [direction_affineSpan, direction_affineSpan]
    have hfr : Module.finrank ℝ (vectorSpan ℝ t) ≤ Module.finrank ℝ (vectorSpan ℝ s) := by
      rw [affDim_of_nonempty hs, affDim_of_nonempty (hs.mono hsub)] at hd
      exact (Nat.cast_injective hd).ge
    exact Submodule.eq_of_le_of_finrank_le (vectorSpan_mono (k := ℝ) hsub) hfr
  rw [AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirs (hs.mono (subset_affineSpan ℝ s))
    hle, ht]

private theorem p6_affDim_inter_bis (A : Set V3) (p q : V3)
    (hA : (affineSpan ℝ A : Set V3) = A) (hIntNe : (A ∩ bis p q).Nonempty)
    (hnot : ¬ A ⊆ bis p q) : affDim (A ∩ bis p q) = affDim A - 1 :=
  affDim_inter_hyperplane
    (fun x => by rw [p6_bis_dot]; change _ ↔ ((2 : ℝ) • (q - p).ofLp) ⬝ᵥ x.ofLp = _; rw
      [smul_dotProduct, smul_eq_mul])
    hA hIntNe hnot

private theorem p6_voronoiList_nonempty (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : (voronoiList V ul).Nonempty := by
  by_contra h0
  have hkle := BARV_IMP_K_LE_3 V ul k hbar
  have hdim := AFF_DIM_VORONOI_LIST V ul k hbar
  rw [Set.not_nonempty_iff_eq_empty.mp h0, affDim_empty] at hdim; omega

private theorem p6_sInter_bis_insert (p y : V3) (S : Set V3) :
    ⋂₀ {bis p u | u ∈ insert y S} = bis p y ∩ ⋂₀ {bis p u | u ∈ S} := by
  have himg : {bis p u | u ∈ insert y S} = insert (bis p y) {bis p u | u ∈ S} := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨by rintro ⟨u, rfl | hu, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨u, hu, rfl⟩],
      by rintro (rfl | ⟨u, hu, rfl⟩); exacts [⟨y, Or.inl rfl, rfl⟩, ⟨u, Or.inr hu, rfl⟩]⟩
  rw [himg, Set.sInter_insert]

private theorem p6_list_step {V : Set V3} {ul : List V3} {k : ℕ} (hbar : barV V (k + 1) ul) :
    barV V k ul.dropLast ∧ hdV ul.dropLast = hdV ul ∧
    ul = ul.dropLast ++ [elV ul (ul.length - 1)] ∧
    (ul.toFinset : Set V3) = insert (elV ul (ul.length - 1)) (ul.dropLast.toFinset : Set V3) ∧
    elV ul (ul.length - 1) ∈ V := by
  have hlen : ul.length = k + 1 + 1 := hbar.1
  have htr : truncateSimplex k ul = ul.dropLast := by
    have h := TRUNCATE_SIMPLEX_EQ_BUTLAST ul (by omega)
    rwa [show ul.length - 2 = k by omega] at h
  have hbarvl : barV V k ul.dropLast := htr ▸ TRUNCATE_SIMPLEX_BARV V k (k + 1) ul hbar (by omega)
  have hhdv : hdV ul.dropLast = hdV ul := htr ▸ HD_TRUNCATE_SIMPLEX ul k (by omega)
  have happ : ul = ul.dropLast ++ [elV ul (ul.length - 1)] := by
    have h := LIST_EQ_TRUNCATE_SIMPLEX_APPEND_LAST ul (by omega)
    rwa [show ul.length - 2 = k by omega, htr] at h
  have hset : (ul.toFinset : Set V3) = insert (elV ul (ul.length - 1)) (ul.dropLast.toFinset : Set
    V3) := by
    conv_lhs => rw [happ]
    ext x; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_singleton,
      Set.mem_insert_iff]; tauto
  have hlastV : elV ul (ul.length - 1) ∈ V := BARV_SUBSET V (k + 1) ul hbar (by rw [hset]; simp)
  exact ⟨hbarvl, hhdv, happ, hset, hlastV⟩

/-- Rogers.hl:4053 `MHFTTZN_lemma`. -/
theorem MHFTTZN_lemma (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) =
      ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  revert ul
  induction k with
  | zero =>
    intro ul hbar
    have hVh : hdV ul ∈ V := BARV_SUBSET V 0 ul hbar (HD_IN_SET_OF_LIST ul (by
      have := hbar.1
      omega))
    have hball : Metric.ball (hdV ul) 1 ⊆ voronoiClosed V (hdV ul) := fun x hx w hw => by
      rcases eq_or_ne w (hdV ul) with rfl | hne
      · exact le_rfl
      · have hge : 2 ≤ dist w (hdV ul) := by
          by_contra hc; exact hne ((packing_lt V).mp hP w (hdV ul) hw hVh (not_le.1 hc))
        linarith [Metric.mem_ball.1 hx, dist_triangle w x (hdV ul), dist_comm w x]
    rw [LENGTH_1_LEMMA ul hbar.1, VORONOI_LIST_SING,
      CONTAINS_BALL_AFFINE_HULL _ (hdV ul) 1 one_pos hball, AffineSubspace.top_coe]
    symm; ext x; simp [bis, hdV]
  | succ k ih =>
    intro ul hbar
    obtain ⟨hbarvl, hhdv, happ, hsetsplit, hlastV⟩ := p6_list_step hbar
    have ihvl := hhdv ▸ ih ul.dropLast hbarvl
    have hdl1 : 1 ≤ ul.dropLast.length := by
      have hlen := hbar.1; have := LENGTH_BUTLAST ul (by omega); omega
    obtain ⟨h0, tl0, hcons0⟩ := LENGTH_IMP_CONS ul.dropLast hdl1
    have hB1 := VORONOI_LIST_INTER_BIS V ul.dropLast (elV ul (ul.length - 1)) h0 tl0
      (BARV_SUBSET V k ul.dropLast hbarvl) hlastV hcons0
    rw [show h0 = hdV ul from by rw [← hhdv, hcons0]; simp [hdV], ← happ] at hB1
    set y := elV ul (ul.length - 1)
    set A0 := (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3)
    rw [← hB1, hsetsplit, p6_sInter_bis_insert]
    by_cases hcase : A0 ⊆ bis (hdV ul) y
    · rw [Set.inter_eq_self_of_subset_left (fun x hx => hcase (subset_affineSpan ℝ _ hx)),
        show (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3) = A0 from rfl, ihvl,
        Set.inter_comm, Set.inter_eq_self_of_subset_left (ihvl ▸ hcase)]
    · have hsubA1 : voronoiList V ul.dropLast ∩ bis (hdV ul) y ⊆ A0 ∩ bis (hdV ul) y :=
        Set.inter_subset_inter (subset_affineSpan ℝ _) Subset.rfl
      have hvne2 : (voronoiList V ul.dropLast ∩ bis (hdV ul) y).Nonempty :=
        hB1.symm ▸ p6_voronoiList_nonempty V ul (k + 1) hbar
      have hAaff : (affineSpan ℝ A0 : Set V3) = A0 := by rw [AffineSubspace.affineSpan_coe]
      have hdimA0 : affDim A0 = 3 - k := by
        rw [affDim_affineSpan]; exact AFF_DIM_VORONOI_LIST V ul.dropLast k hbarvl
      refine (p6_affspan_eq_of_dim _ _ hvne2 hsubA1 ?_ ?_).trans (by rw [ihvl, Set.inter_comm])
      · refine le_antisymm (fun x hx => ⟨?_, ?_⟩) (subset_affineSpan ℝ _)
        · exact hAaff ▸ (AffineSubspace.le_def _ _).mp (affineSpan_mono ℝ Set.inter_subset_left) hx
        · exact p6_bis_affspan (hdV ul) y ▸ (AffineSubspace.le_def _ _).mp (affineSpan_mono ℝ
          Set.inter_subset_right) hx
      · rw [hB1, AFF_DIM_VORONOI_LIST V ul (k + 1) hbar,
          p6_affDim_inter_bis A0 (hdV ul) y hAaff (hvne2.mono hsubA1) hcase, hdimA0]; omega

/-- HOL `AFFINE_INDEPENDENT_IFF_CARD` direction. -/
theorem p6_affdep_of_dim (S : Set V3) (hfin : S.Finite)
    (h : (Nat.card S : ℤ) ≤ affDim S + 1) : ¬affineDependent S := by
  rw [affineDependent, not_not]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact affineIndependent_of_subsingleton ℝ _
  · have : Fintype ↥S := hfin.fintype
    have : Nonempty ↥S := hne.to_subtype
    have hpos : 0 < Fintype.card ↥S := Fintype.card_pos
    rw [affDim_of_nonempty hne, Nat.card_eq_fintype_card] at h
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ (fun x : ↥S => (x : V3))
      (show Fintype.card ↥S = Fintype.card ↥S - 1 + 1 by omega), Subtype.range_coe]
    omega

/-- Rogers.hl:4340 `MHFTTZN_lemma2`. -/
theorem MHFTTZN_lemma2 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    affDim (ul.toFinset : Set V3) = (k : ℤ) ∧
      ∀ u v : V3, u ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) →
        v ∈ (affineSpan ℝ (ul.toFinset : Set V3) : Set V3) →
          (u - circumcenter (ul.toFinset : Set V3)) ⬝ᵥ (v - circumcenter (ul.toFinset : Set V3)) = 0
            := by
  revert ul
  induction k with
  | zero =>
    intro ul hbar
    rw [LENGTH_1_LEMMA ul hbar.1]
    have hset : ([hdV ul].toFinset : Set V3) = {hdV ul} := by simp
    refine ⟨by rw [hset, affDim_singleton]; rfl, fun u v _ hv => ?_⟩
    rw [hset, CIRCUMCENTER_1]
    rw [hset, show (affineSpan ℝ ({hdV ul} : Set V3) : Set V3) = {hdV ul} by ext z; simp] at hv
    rw [hv, sub_self, dotProduct_zero]
  | succ k ih =>
    intro ul hbar
    obtain ⟨hbarvl, hhdv, -, hsetsplit, -⟩ := p6_list_step hbar
    have ihvl := ih ul.dropLast hbarvl
    have hsub : (ul.dropLast.toFinset : Set V3) ⊆ (ul.toFinset : Set V3) := by
      rw [hsetsplit]; exact Set.subset_insert _ _
    have hdl1 : 1 ≤ ul.dropLast.length := by
      have hlen := hbar.1; have := LENGTH_BUTLAST ul (by omega); omega
    have hneSvl : (ul.dropLast.toFinset : Set V3).Nonempty :=
      ⟨hdV ul.dropLast, HD_IN_SET_OF_LIST _ hdl1⟩
    have hfinS : (ul.toFinset : Set V3).Finite := ul.toFinset.finite_toSet
    have hcardle : Nat.card (ul.toFinset : Set V3) ≤ k + 1 + 1 := by
      rw [Nat.card_coe_set_eq, ncard_coe_finset]
      exact (List.toFinset_card_le ul).trans (le_of_eq hbar.1)
    have hSne : (ul.toFinset : Set V3).Nonempty :=
      ⟨hdV ul, HD_IN_SET_OF_LIST ul (by have := hbar.1; omega)⟩
    have hA1 : affDim (ul.toFinset : Set V3) = (k : ℤ) + 1 := by
      have hle : affDim (ul.toFinset : Set V3) ≤ (k : ℤ) + 1 := by
        have := affDim_le_card hfinS hSne; omega
      by_contra hne_dim
      set y := elV ul (ul.length - 1); set HD := hdV ul
      have hyin : y ∈ (affineSpan ℝ (ul.dropLast.toFinset : Set V3) : Set V3) := by
        by_contra hcon
        have hins := affDim_insert_of_notMem hneSvl hcon
        rw [← hsetsplit] at hins; have := ihvl.1; omega
      set A0 := (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3)
      have hA0ih : A0 = ⋂₀ {bis HD u | u ∈ (ul.dropLast.toFinset : Set V3)} :=
        hhdv ▸ MHFTTZN_lemma V ul.dropLast k hP hbarvl
      have hHDmem : HD ∈ (affineSpan ℝ (ul.dropLast.toFinset : Set V3) : Set V3) :=
        subset_affineSpan ℝ _ (hhdv ▸ HD_IN_SET_OF_LIST ul.dropLast hdl1)
      have hconst : ∀ p ∈ A0, (y - HD) ⬝ᵥ p = (y - HD) ⬝ᵥ circumcenter (ul.dropLast.toFinset : Set
        V3) := fun p hp => by
        have h1 := ihvl.2 p y hp hyin; have h2 := ihvl.2 p HD hp hHDmem
        have h3 : (y - HD) ⬝ᵥ (p - circumcenter (ul.dropLast.toFinset : Set V3)) = 0 := by
          let center := circumcenter (ul.dropLast.toFinset : Set V3)
          change (y.ofLp - HD.ofLp) ⬝ᵥ (p.ofLp - center.ofLp) = 0
          rw [WithLp.ofLp_sub, dotProduct_comm, sub_dotProduct, dotProduct_sub,
            dotProduct_sub] at h1 h2
          rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; linarith
        have h4 : (y - HD) ⬝ᵥ (p - circumcenter (ul.dropLast.toFinset : Set V3)) =
            (y - HD) ⬝ᵥ p - (y - HD) ⬝ᵥ circumcenter (ul.dropLast.toFinset : Set V3) :=
          dotProduct_sub (y - HD).ofLp p.ofLp _
        linarith
      have hsplitA1 : (affineSpan ℝ (voronoiList V ul) : Set V3) = A0 ∩ bis HD y := by
        rw [MHFTTZN_lemma V ul (k + 1) hP hbar, hsetsplit, p6_sInter_bis_insert, ← hA0ih,
          Set.inter_comm]
      have hwne := p6_voronoiList_nonempty V ul (k + 1) hbar
      have hw2 : hwne.choose ∈ A0 ∩ bis HD y := hsplitA1 ▸ subset_affineSpan ℝ _ hwne.choose_spec
      have hsubhull : A0 ⊆ (affineSpan ℝ (voronoiList V ul) : Set V3) := fun p hp => by
        rw [hsplitA1]
        exact ⟨hp, (p6_bis_dot HD y p).2 (by rw [hconst p hp, ← hconst _ hw2.1, (p6_bis_dot HD y
          _).1 hw2.2])⟩
      have hsubdim := affDim_mono hsubhull ((p6_voronoiList_nonempty V ul.dropLast k hbarvl).mono
        (subset_affineSpan ℝ _))
      rw [affDim_affineSpan, affDim_affineSpan, AFF_DIM_VORONOI_LIST V ul.dropLast k hbarvl,
        AFF_DIM_VORONOI_LIST V ul (k + 1) hbar] at hsubdim; omega
    refine ⟨hA1, fun u v hu hv => ?_⟩
    have hdep : ¬affineDependent (ul.toFinset : Set V3) :=
      p6_affdep_of_dim _ hfinS (by rw [hA1]; omega)
    set qc := circumcenter (ul.toFinset : Set V3); set HD := hdV ul
    have hHDmem : HD ∈ (ul.toFinset : Set V3) := hsub (hhdv ▸ HD_IN_SET_OF_LIST ul.dropLast hdl1)
    have hqcHull : qc ∈ (affineSpan ℝ (ul.toFinset : Set V3) : Set V3) :=
      OAPVION1 _ (Set.ne_empty_iff_nonempty.mpr hSne) hdep
    rw [MHFTTZN_lemma V ul (k + 1) hP hbar] at hu
    have key0 : ∀ y' ∈ (ul.toFinset : Set V3), (u - qc) ⬝ᵥ (y' - HD) = 0 := fun y' hy' => by
      have h1 := (p6_bis_dot HD y' u).1 (hu _ ⟨y', hy', rfl⟩)
      have h2 := (p6_bis_dot HD y' qc).1 (show dist qc HD = dist qc y' by
        rw [← OAPVION2 _ hdep HD hHDmem, ← OAPVION2 _ hdep y' hy'])
      change (u.ofLp - qc.ofLp) ⬝ᵥ (y' - HD).ofLp = 0
      rw [sub_dotProduct, dotProduct_comm u.ofLp, dotProduct_comm qc.ofLp]; linarith
    have hKle : vectorSpan ℝ (ul.toFinset : Set V3) ≤ LinearMap.ker (p6dot (u - qc)) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y', hy', rfl⟩
      change (u - qc) ⬝ᵥ (x - y') = 0
      have hx' := key0 x hx; have hy'' := key0 y' hy'
      change (u - qc).ofLp ⬝ᵥ (x.ofLp - HD.ofLp) = 0 at hx'
      change (u - qc).ofLp ⬝ᵥ (y'.ofLp - HD.ofLp) = 0 at hy''
      change (u - qc).ofLp ⬝ᵥ (x.ofLp - y'.ofLp) = 0
      rw [dotProduct_sub] at hx' hy'' ⊢
      linarith
    exact hKle (direction_affineSpan ℝ (ul.toFinset : Set V3) ▸ AffineSubspace.vsub_mem_direction hv
      hqcHull)

/-- Rogers.hl:4862 `MHFTTZN1`. -/
theorem MHFTTZN1 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) : affDim (ul.toFinset : Set V3) = (k : ℤ) :=
  (MHFTTZN_lemma2 V ul k hP hbar).1

/-- Rogers.hl:4871 `MHFTTZN2`. -/
theorem MHFTTZN2 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    ∀ p : V3, p ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) ↔
      ∀ u ∈ (ul.toFinset : Set V3), p ∈ bis (hdV ul) u := by
  rw [MHFTTZN_lemma V ul k hP hbar]
  intro p; simp only [Set.mem_sInter]
  exact ⟨fun hp u hu => hp _ ⟨u, hu, rfl⟩, fun hp _ ⟨u, hu, h⟩ => h ▸ hp u hu⟩

/-- Rogers.hl:4881 `MHFTTZN3`. -/
theorem MHFTTZN3 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) ∩
      (affineSpan ℝ (ul.toFinset : Set V3) : Set V3) = {circumcenter (ul.toFinset : Set V3)} := by
  have hhd : hdV ul ∈ (ul.toFinset : Set V3) := HD_IN_SET_OF_LIST ul (by have := hbar.1; omega)
  have hne : (ul.toFinset : Set V3).Nonempty := ⟨hdV ul, hhd⟩
  have hfinS : (ul.toFinset : Set V3).Finite := ul.toFinset.finite_toSet
  have hcard_le : Nat.card (ul.toFinset : Set V3) ≤ k + 1 := by
    rw [Nat.card_coe_set_eq, ncard_coe_finset]
    exact (List.toFinset_card_le ul).trans (le_of_eq hbar.1)
  have hdep : ¬affineDependent (ul.toFinset : Set V3) :=
    p6_affdep_of_dim _ hfinS (by rw [MHFTTZN1 V ul k hP hbar]; omega)
  ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw1, hw2⟩
    have h0 : inner ℝ (w - circumcenter (ul.toFinset : Set V3)) (w - circumcenter (ul.toFinset : Set
      V3)) = 0 :=
      (inner_eq_dot _ _).trans ((MHFTTZN_lemma2 V ul k hP hbar).2 w w hw1 hw2)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · rintro rfl
    refine ⟨(MHFTTZN2 V ul k hP hbar _).mpr fun u hu => ?_,
        OAPVION1 _ (Set.ne_empty_iff_nonempty.mpr
      hne) hdep⟩
    change dist (circumcenter (ul.toFinset : Set V3)) (hdV ul) =
      dist (circumcenter (ul.toFinset : Set V3)) u
    rw [← OAPVION2 _ hdep u hu, ← OAPVION2 _ hdep (hdV ul) hhd]

/-- Rogers.hl:4985 `MHFTTZN4`. -/
theorem MHFTTZN4 (V : Set V3) (ul : List V3) (k : ℕ) (u v : V3) (hP : Packing V)
    (hbar : barV V k ul)
    (hu : u ∈ (affineSpan ℝ (voronoiList V ul) : Set V3))
    (hv : v ∈ (affineSpan ℝ (ul.toFinset : Set V3) : Set V3)) :
    (u - circumcenter (ul.toFinset : Set V3)) ⬝ᵥ (v - circumcenter (ul.toFinset : Set V3)) = 0 :=
  (MHFTTZN_lemma2 V ul k hP hbar).2 u v hu hv

private theorem p6_pi2_cos (a : ℝ) (h0 : 0 ≤ a) (hp : a ≤ Real.pi) :
    Real.pi / 2 < a ↔ Real.cos a < 0 := by
  constructor
  · intro h
    simpa [Real.cos_pi_div_two] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hp h
  · intro h; by_contra hc
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨h0, hp⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (le_of_not_gt hc)
    rw [Real.cos_pi_div_two] at h2; linarith

private theorem p6_vec_pi2_dot (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ x ⬝ᵥ y < 0 := by
  rw [p6_pi2_cos _ (InnerProductGeometry.angle_nonneg x y) (InnerProductGeometry.angle_le_pi x y),
    InnerProductGeometry.cos_angle, inner_eq_dot]
  by_cases hnorm : ‖x‖ * ‖y‖ = 0
  · rw [hnorm, div_zero]
    have hx0 : x ⬝ᵥ y = 0 := by
      rcases mul_eq_zero.mp hnorm with hx | hy
      · simp [norm_eq_zero.mp hx]
      · simp [norm_eq_zero.mp hy]
    simp [hx0]
  · have hpos : 0 < ‖x‖ * ‖y‖ := lt_of_le_of_ne
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hnorm)
    exact div_neg_iff.trans
      ⟨fun h => h.elim (fun h1 => absurd h1.2 (not_lt.mpr hpos.le)) (fun h2 => h2.1),
       fun h => Or.inr ⟨h, hpos⟩⟩

/-- Rogers.hl:5003 `ARCV_GT_PI2`. -/
theorem ARCV_GT_PI2 (p u v : V3) :
    Real.pi / 2 < arcV p u v ↔ Real.cos (arcV p u v) < 0 := by
  have hcs : |(u - p) ⬝ᵥ (v - p)| ≤ dist u p * dist v p := by
    simpa [inner_eq_dot, Real.norm_eq_abs, dist_eq_norm] using norm_inner_le_norm (𝕜 := ℝ) (u - p)
      (v - p)
  set q : ℝ := (u - p) ⬝ᵥ (v - p) / (dist u p * dist v p)
  have hq : -1 ≤ q ∧ q ≤ 1 := by
    by_cases h0 : dist u p * dist v p = 0
    · simp [q, h0]
    · have hpos : 0 < dist u p * dist v p := lt_of_le_of_ne
        (mul_nonneg dist_nonneg dist_nonneg) (Ne.symm h0)
      rw [le_div_iff₀ hpos, div_le_iff₀ hpos]; constructor <;> linarith [(abs_le.mp hcs).1,
        (abs_le.mp hcs).2]
  change Real.pi / 2 < Real.arccos q ↔ Real.cos (Real.arccos q) < 0
  rw [Real.cos_arccos hq.1 hq.2]
  have hkey : Real.pi / 2 < Real.arccos q ↔ Real.arccos (-q) < Real.pi / 2 := by
    rw [Real.arccos_neg]; constructor <;> intro h <;> linarith
  exact hkey.trans ((Real.arccos_lt_pi_div_two (x := -q)).trans (by simp))

/-- Rogers.hl:5022 `XYOFCGX_lemma0`. -/
theorem XYOFCGX_lemma0 (V S : Set V3) (p w : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (hr : radV S < Real.sqrt 2)
    (hw : w ∈ V \ S) (hdw : dist p w ≤ radV S) (hcard : 1 < Nat.card S) :
    (∀ u ∈ S, Real.pi / 2 < arcV p w u) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Real.pi / 2 < arcV p u v := by
  have key : ∀ a b c : V3, a ≠ b → a ≠ c → dist a b < Real.sqrt 2 →
      dist a c < Real.sqrt 2 → 2 ≤ dist b c → Real.pi / 2 < arcV a b c := by
    intro a b c hab hac hdb hdc hbc
    rw [ARCV_GT_PI2]
    have hid : 2 * ((b - a) ⬝ᵥ (c - a)) = dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2 := by
      have h := norm_sub_sq_real (b - a) (c - a)
      rw [inner_eq_dot, show (b - a) - (c - a) = b - c by abel] at h
      simp only [WithLp.ofLp_sub] at h ⊢
      rw [dist_eq_norm, norm_sub_rev a b, dist_eq_norm, norm_sub_rev a c, dist_eq_norm]; linarith
    have h1 : dist a b ^ 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        dist_nonneg (x := a) (y := b)]
    have h3 : dist a c ^ 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        dist_nonneg (x := a) (y := c)]
    have hdot : (b - a) ⬝ᵥ (c - a) < 0 := by nlinarith [dist_nonneg (x := b) (y := c)]
    have hcs : |(b - a) ⬝ᵥ (c - a)| ≤ dist b a * dist c a := by
      simpa [inner_eq_dot, Real.norm_eq_abs, dist_eq_norm] using norm_inner_le_norm (𝕜 := ℝ) (b - a)
        (c - a)
    have hden : 0 < dist b a * dist c a := mul_pos (dist_pos.mpr (Ne.symm hab)) (dist_pos.mpr
      (Ne.symm hac))
    rw [arcV, Real.cos_arccos (by rw [le_div_iff₀ hden]; nlinarith [(abs_le.mp hcs).1])
      (by rw [div_le_iff₀ hden]; nlinarith [(abs_le.mp hcs).2])]
    exact div_neg_of_neg_of_pos hdot hden
  have hSne : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun h => by simp [h] at hcard
  have hp_ne (u : V3) (hu : u ∈ S) : p ≠ u := hp ▸ CIRCUMCENTER_NOT_EQ S hS hcard u hu
  have hp_dist (u : V3) (hu : u ∈ S) : dist p u < Real.sqrt 2 := by
    rw [hp, ← OAPVION2 S hS u hu]
    exact hr
  have hpw : p ≠ w := fun hpeq => by
    obtain ⟨u₀, hu₀⟩ := hSne
    have h1 : dist w u₀ < Real.sqrt 2 := hpeq ▸ hp_dist u₀ hu₀
    have h2 := hV.dist_ge_two hw.1 (hSV hu₀) (by rintro rfl; exact hw.2 hu₀)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨fun u hu => ?_, fun u hu v hv huv =>
    key p u v (hp_ne u hu) (hp_ne v hv) (hp_dist u hu) (hp_dist v hv) (hV.dist_ge_two (hSV hu) (hSV
      hv) huv)⟩
  have hcomm : arcV p w u = arcV p u w := by unfold arcV; simp only [WithLp.ofLp_sub]; rw
    [dotProduct_comm, mul_comm]
  rw [hcomm]
  exact key p u w (hp_ne u hu) hpw (hp_dist u hu) (lt_of_le_of_lt hdw hr)
    (hV.dist_ge_two (hSV hu) hw.1 (by rintro rfl; exact hw.2 hu))

/-- Rogers.hl:5180 `CARD_1_IMP_SING`. -/
theorem CARD_1_IMP_SING {α : Type*} (s : Set α) (h1 : s.Finite) (h2 : Nat.card s = 1) :
    ∃ x : α, s = {x} := by
  have := h1.fintype
  have hc : h1.toFinset.card = 1 := by rw [h1.card_toFinset, ← Nat.card_eq_fintype_card]; exact h2
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  exact ⟨x, by rw [← h1.coe_toFinset, hx]; simp⟩

/-- Rogers.hl:5195 `XYOFCGX_1`. -/
theorem XYOFCGX_1 (V S : Set V3) (p : V3) (_hV : Packing V) (_hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (_hr : radV S < Real.sqrt 2)
    (hcard : Nat.card S ≤ 1) :
    ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p := by
  intro u hu v hv
  have hfinite : Finite ↥S := (finite_vectorSpan_iff_finite ℝ (not_not.mp hS)).mp inferInstance
  have hfin : S.Finite := Set.toFinite S
  have hpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨u, hu⟩, hfin⟩
  obtain ⟨x, rfl⟩ := CARD_1_IMP_SING S hfin (by omega)
  have hux : u = x := Set.mem_singleton_iff.mp hu
  have hvx : v ≠ x := fun h => hv.2 (h ▸ Set.mem_singleton x)
  rw [hp, CIRCUMCENTER_1, hux, dist_self]; exact dist_pos.mpr hvx

/-- Rogers.hl:5222 `CIRCUMCENTER_2`. -/
theorem CIRCUMCENTER_2 (a b : V3) : circumcenter {a, b} = midpoint ℝ a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [CIRCUMCENTER_1]
  · have hsing : ({a, b} : Set V3) \ {a} = {b} := by
      ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
    have key : AffineIndependent ℝ (fun x : ({a, b} : Set V3) => (x : V3)) := by
      rw [affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) (Set.mem_insert a {b}),
        hsing, Set.image_singleton, vsub_eq_sub, linearIndependent_unique_iff]
      exact sub_ne_zero.mpr (Ne.symm hab)
    have hmid : midpoint ℝ a b ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) :=
      Convex.midpoint_mem (AffineSubspace.convex _)
        (mem_affineSpan ℝ (Set.mem_insert a {b})) (mem_affineSpan ℝ (by simp))
    refine (OAPVION3_concl _ (not_not_intro key) _ hmid ⟨dist a b / 2, fun w hw => ?_⟩).symm
    rcases hw with rfl | rfl
    · rw [dist_midpoint_left]; norm_num; ring
    · rw [dist_midpoint_right]; norm_num; ring

/-- Rogers.hl:5243 `CARD_2_IMP_DOUBLE`. -/
theorem CARD_2_IMP_DOUBLE {α : Type*} (s : Set α) (h1 : s.Finite) (h2 : Nat.card s = 2) :
    ∃ a b : α, s = {a, b} ∧ a ≠ b := by
  classical
  have := h1.fintype
  have hc : h1.toFinset.card = 2 := by rw [h1.card_toFinset, ← Nat.card_eq_fintype_card]; exact h2
  obtain ⟨x, y, hxy, hcard⟩ := Finset.card_eq_two.mp hc
  exact ⟨x, y, by rw [← h1.coe_toFinset, hcard]; simp, hxy⟩

/-- Rogers.hl:5252 `XYOFCGX_2`. -/
theorem XYOFCGX_2 (V S : Set V3) (p : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (hr : radV S < Real.sqrt 2)
    (hcard : Nat.card S = 2) :
    ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p := by
  intro u hu v hv; by_contra hcon
  have hdv : dist p v ≤ radV S := by
    rw [dist_comm p v, hp, OAPVION2 S hS u hu, dist_comm (circumcenter S) u, ← hp]
    exact le_of_not_gt hcon
  have h0 := (XYOFCGX_lemma0 V S p v hV hSV hS hp hr hv hdv (by omega)).1
  have hfinite : Finite ↥S := (finite_vectorSpan_iff_finite ℝ (not_not.mp hS)).mp inferInstance
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨a, b, rfl, -⟩ := CARD_2_IMP_DOUBLE S hfin hcard
  have hpa : p = midpoint ℝ a b := hp.trans (CIRCUMCENTER_2 a b)
  have hA := h0 a (by simp); have hB := h0 b (by simp)
  have hrel : arcV p v b = Real.pi - arcV p v a := by
    rw [hpa]; set m := midpoint ℝ a b
    have hsub : b - m = -(a - m) := by rw [left_sub_midpoint, right_sub_midpoint, ← smul_neg,
      neg_sub]
    have hdist : dist b m = dist a m := by rw [dist_comm b, dist_comm a, dist_midpoint_left,
      dist_midpoint_right]
    have hdot : ∀ x : V3, (v - m) ⬝ᵥ (x - m) = inner ℝ (v - m) (x - m) := fun x => (inner_eq_dot _
      _).symm
    unfold arcV; rw [hdot b, hdot a, hsub, hdist, inner_neg_right, neg_div, Real.arccos_neg]
  linarith

/-- Rogers.hl:5292 `ANGLE_GT_PI2`. -/
theorem ANGLE_GT_PI2 (a b c : V3) :
    Real.pi / 2 < EuclideanGeometry.angle a b c ↔ (a - b) ⬝ᵥ (c - b) < 0 :=
  p6_vec_pi2_dot (a - b) (c - b)

/-- Rogers.hl:5348 `AZIM_COMPL_EXT`. -/
theorem AZIM_COMPL_EXT (v w a b : V3) :
    azim v w b a =
      if azim v w a b = 0 then 0 else 2 * Real.pi - azim v w a b := by
  by_cases ha : Collinear3 v w a
  · simp [azim, ha]
  · by_cases hb : Collinear3 v w b
    · simp [azim, hb]
    · exact azim_compl ha hb

/-- Rogers.hl:5365 `AZIM_EQ_SYM`. -/
theorem AZIM_EQ_SYM (v w a b c : V3) :
    azim v w b a = azim v w c a ↔ azim v w a b = azim v w a c := by
  by_cases ha : Collinear3 v w a
  · simp [azim, ha]
  · by_cases hb : Collinear3 v w b <;> by_cases hc : Collinear3 v w c
    · simp [azim, hb, hc]
    · simp only [show azim v w b a = 0 by simp [azim, hb], show azim v w a b = 0 by simp [azim, hb],
        eq_comm (a := (0 : ℝ))]
      exact azim_eq_zero_symm hc ha
    · simp only [show azim v w c a = 0 by simp [azim, hc], show azim v w a c = 0 by simp [azim, hc]]
      exact azim_eq_zero_symm hb ha
    · exact ⟨fun h => by rw [azim_compl hb ha, azim_compl hc ha, h],
        fun h => by rw [azim_compl ha hb, azim_compl ha hc, h]⟩

end Kepler.Text
end
