/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: TruncationBridge, ClosestPointCapstones, VertexIntersection, BetaBump,
-- Measurability
module

public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.IntervalCases

/-! ### Section: `TruncationBridge` -/

@[expose] public section

section
/-!
# Marchal-Cell Truncation Bridge (`marchal1.hl`)
-/

namespace Kepler.Text

open Kepler.Geom Set

theorem TRUNCATE_SIMPLEX_GENERAL_0 (xl : List V3) (hne : xl ≠ []) :
    truncateSimplex 0 xl = [hdV xl] :=
  TRUNCATE_0_EQ_HEAD xl (List.length_pos_of_ne_nil hne)

theorem TRUNCATE_SIMPLEX_EXPLICIT_0 (u0 u1 u2 u3 : V3) :
    truncateSimplex 0 [u0] = [u0] ∧
    truncateSimplex 0 [u0, u1] = [u0] ∧
    truncateSimplex 0 [u0, u1, u2] = [u0] ∧
    truncateSimplex 0 [u0, u1, u2, u3] = [u0] :=
  ⟨TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp), TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp),
   TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp), TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp)⟩

private theorem truncate_prefix {k : ℕ} (p vl : List V3) (hlen : p.length = k + 1) :
    truncateSimplex k (p ++ vl) = p :=
  ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k p (p ++ vl)).2 ⟨INITIAL_SUBLIST_APPEND p vl, hlen⟩).1

theorem TRUNCATE_SIMPLEX_EXPLICIT_1 (a b c d : V3) :
    truncateSimplex 1 [a, b] = [a, b] ∧
    truncateSimplex 1 [a, b, c] = [a, b] ∧
    truncateSimplex 1 [a, b, c, d] = [a, b] :=
  ⟨truncate_prefix [a, b] [] rfl, truncate_prefix [a, b] [c] rfl, truncate_prefix [a, b] [c, d] rfl⟩

theorem TRUNCATE_SIMPLEX_EXPLICIT_2 (a b c d : V3) :
    truncateSimplex 2 [a, b, c] = [a, b, c] ∧
    truncateSimplex 2 [a, b, c, d] = [a, b, c] :=
  ⟨truncate_prefix [a, b, c] [] rfl, truncate_prefix [a, b, c] [d] rfl⟩

theorem TRUNCATE_SIMPLEX_EXPLICIT_3 (a b c d : V3) :
    truncateSimplex 3 [a, b, c, d] = [a, b, c, d] :=
  TRUNCATE_SIMPLEX_REFL 3 [a, b, c, d] rfl

theorem OMEGA_LIST_TRUNCATE_1 (V : Set V3) (u0 u1 u2 u3 : V3) :
    omegaListN V [u0, u1, u2, u3] 1 = omegaList V [u0, u1] := by
  change closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3])) (hdV [u0, u1, u2, u3]) =
    closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) (hdV [u0, u1])
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).1]
  rfl

theorem OMEGA_LIST_TRUNCATE_2 (V : Set V3) (u0 u1 u2 u3 : V3) :
    omegaListN V [u0, u1, u2, u3] 2 = omegaList V [u0, u1, u2] := by
  change closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 1) =
    closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2]))
      (omegaListN V [u0, u1, u2] 1)
  have h1 : omegaListN V [u0, u1, u2] 1 = omegaList V [u0, u1] := by
    change closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2])) (hdV [u0, u1, u2]) =
      closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) (hdV [u0, u1])
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.1, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).1];
      rfl
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).1,
      OMEGA_LIST_TRUNCATE_1, h1]

private theorem omega_list_prefix_circumcenter (V : Set V3) (p suf : List V3) (k : ℕ)
    (hpack : Packing V) (hbar : barV V 3 (p ++ suf)) (hlt : hl (p ++ suf) < Real.sqrt 2)
    (hlen : p.length = k + 1) (hk : k < 3) :
    omegaList V p = circumcenter (p.toFinset : Set V3) := by
  have hbp : barV V k p := by
    simpa [hlen] using BARV_INITIAL_SUBLIST V 3 (p ++ suf) p hbar (INITIAL_SUBLIST_APPEND p suf) (by
      omega)
  have hmono := XNHPWAB4 V (p ++ suf) 3 hpack hbar hlt k 3 hk (le_refl 3)
  rw [truncate_prefix p suf hlen, TRUNCATE_SIMPLEX_REFL 3 (p ++ suf) hbar.1] at hmono
  exact XNHPWAB1 V p k hpack hbp (hmono.trans hlt)

theorem OMEGA_LIST_1_EXPLICIT (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hsat : saturated V) (_hpack : Packing V) (hbar : barV V 3 ul)
    (_hlt : hl ul < Real.sqrt 2) (hul : ul = [a, b, c, d]) :
    omegaListN V ul 1 = circumcenter {a, b} := by
  subst hul
  rw [OMEGA_LIST_TRUNCATE_1, omega_list_prefix_circumcenter V [a, b] [c, d] 1 _hpack hbar _hlt rfl
    (by omega)]
  simp

theorem OMEGA_LIST_2_EXPLICIT (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hsat : saturated V) (_hpack : Packing V) (hbar : barV V 3 ul)
    (_hlt : hl ul < Real.sqrt 2) (hul : ul = [a, b, c, d]) :
    omegaListN V ul 2 = circumcenter {a, b, c} := by
  subst hul
  rw [OMEGA_LIST_TRUNCATE_2, omega_list_prefix_circumcenter V [a, b, c] [d] 2 _hpack hbar _hlt rfl
    (by omega)]
  simp

theorem OMEGA_LIST_3_EXPLICIT (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hsat : saturated V) (_hpack : Packing V) (hbar : barV V 3 ul)
    (_hlt : hl ul < Real.sqrt 2) (hul : ul = [a, b, c, d]) :
    omegaListN V ul 3 = circumcenter {a, b, c, d} := by
  subst hul
  change omegaList V [a, b, c, d] = circumcenter {a, b, c, d}
  rw [XNHPWAB1 V [a, b, c, d] 3 _hpack hbar _hlt]
  simp

theorem BARV_3_EXPLICIT (V : Set V3) (vl : List V3) (h : barV V 3 vl) :
    ∃ u0 u1 u2 u3 : V3, vl = [u0, u1, u2, u3] := by
  have h4 : vl.length = 4 := h.1
  rcases vl with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;> simp_all

end Kepler.Text
end

/-! ### Section: `ClosestPointCapstones` -/
section
/-!
# Marchal-Cell Boundary and Closest-Point Capstones (`EMNWUUS`, `NJIUTIU`, `TEZFFSK`)
-/

namespace Kepler.Text

open Kepler.Geom Set

theorem CLOSEST_POINT_SUBSET_lemma (a x : V3) (S P : Set V3)
    (_ha : a = closestPoint S x) (_haP : a ∈ P) (_hsub : P ⊆ S)
    (_hc : Convex ℝ P) (_hPc : IsClosed P) (_hSc : IsClosed S) (_hne : P ≠ ∅) :
    a = closestPoint P x := by
  obtain ⟨y, hy, hmin⟩ : ∃ y ∈ S, ∀ z ∈ S, dist x y ≤ dist x z := by
    have hcomp : IsCompact (S ∩ Metric.closedBall x (dist a x)) :=
      (isCompact_closedBall x (dist a x)).inter_left _hSc
    obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨a, _hsub _haP, Metric.mem_closedBall.2 le_rfl⟩
      (continuous_const.dist continuous_id).continuousOn
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal] at hmin
    refine ⟨y, hy.1, fun z hz => ?_⟩
    by_cases hz' : z ∈ Metric.closedBall x (dist a x)
    · exact hmin z ⟨hz, hz'⟩
    · have hy' : dist x y ≤ dist x a := hmin a ⟨_hsub _haP, Metric.mem_closedBall.2 le_rfl⟩
      rw [Metric.mem_closedBall, not_le, dist_comm a x, dist_comm z x] at hz'
      exact hy'.trans hz'.le
  have h' : closestPoint S x ∈ S ∧ ∀ z ∈ S, dist x (closestPoint S x) ≤ dist x z :=
    Classical.epsilon_spec (p := fun w => w ∈ S ∧ ∀ z ∈ S, dist x w ≤ dist x z) ⟨y, hy, hmin⟩
  rw [← _ha] at h'
  have hq : a ∈ P ∧ ∀ z ∈ P, dist x a ≤ dist x z := ⟨_haP, fun z hz => h'.2 z (_hsub hz)⟩
  have hcspec : closestPoint P x ∈ P ∧ ∀ z ∈ P, dist x (closestPoint P x) ≤ dist x z :=
    Classical.epsilon_spec (p := fun w => w ∈ P ∧ ∀ z ∈ P, dist x w ≤ dist x z) ⟨a, hq⟩
  by_contra hne'
  have hab : ‖x - a‖ = ‖x - closestPoint P x‖ := by
    simpa only [dist_eq_norm] using le_antisymm (hq.2 _ hcspec.1) (hcspec.2 a _haP)
  have hkey : ‖x - a‖ ≤ ‖x - midpoint ℝ a (closestPoint P x)‖ := by
    simpa only [dist_eq_norm] using hq.2 _ (_hc.midpoint_mem _haP hcspec.1)
  have hsplit : x - midpoint ℝ a (closestPoint P x) = (1 / 2 : ℝ) • ((x - a) + (x - closestPoint P
    x)) := by
    rw [midpoint_eq_smul_add]; norm_num; module
  have hstrict : ‖x - midpoint ℝ a (closestPoint P x)‖ < ‖x - a‖ := by
    rw [hsplit, norm_midpoint_lt_iff hab]
    exact fun hcon => hne' (sub_right_injective (b := x) hcon)
  linarith

theorem AFF_DEPENDENT_AFF_DIM_4 (a b c d : V3) (h : affineDependent {a, b, c, d}) :
    affDim {a, b, c, d} ≤ 2 := by
  have hne : ({a, b, c, d} : Set V3) ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨a, by simp⟩
  rw [affDim, ite_eq_right hne]
  have : Finite ({a, b, c, d} : Set V3) := (Set.toFinite _).to_subtype
  let : Fintype ({a, b, c, d} : Set V3) := Fintype.ofFinite _
  have hcpos : 0 < Fintype.card ({a, b, c, d} : Set V3) := Fintype.card_pos
  have hc4 : Fintype.card ({a, b, c, d} : Set V3) ≤ 4 := by
    rw [Set.fintypeCard_eq_ncard]
    have := Set.ncard_insert_le a (insert b (insert c {d} : Set V3))
    have := Set.ncard_insert_le b (insert c {d} : Set V3)
    have := Set.ncard_insert_le c ({d} : Set V3)
    have := Set.ncard_singleton (α := V3) d
    omega
  have hrange : Set.range (fun x : ({a, b, c, d} : Set V3) => (x : V3)) = {a, b, c, d} :=
    Subtype.range_coe
  by_cases hc3 : Fintype.card ({a, b, c, d} : Set V3) ≤ 3
  · have hle := finrank_vectorSpan_range_le (k := ℝ) (V := V3) (P := V3)
      (fun x : ({a, b, c, d} : Set V3) => (x : V3)) (n := Fintype.card ({a, b, c, d} : Set V3) - 1)
        (by omega)
    rw [hrange] at hle; omega
  · have hkey := finrank_vectorSpan_le_iff_not_affineIndependent (k := ℝ) (V := V3) (P := V3)
      (fun x : ({a, b, c, d} : Set V3) => (x : V3)) (n := 2) (by omega)
    rw [hrange] at hkey; exact_mod_cast hkey.2 h

private theorem rogers_explicit_local (V : Set V3) (ul : List V3) (hb : barV V 3 ul) :
    rogers V ul = convexHull ℝ {hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} :=
      by
  have h4 : ul.length = 4 := hb.1
  rw [rogers]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩; rw [h4] at hj; interval_cases j <;> simp [omegaListN]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩

private theorem hd_eq_of_rogers_eq (V : Set V3) (ul vl : List V3) (hs : saturated V) (hP : Packing
  V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hrogers : rogers V ul = rogers V vl) :
    hdV ul = hdV vl := by
  have hmem : hdV ul ∈ rogers V vl := hrogers ▸ (rogers_explicit_local V ul hul).symm ▸
    subset_convexHull ℝ _ (by simp)
  have hV : hdV ul ∈ V := BARV_SUBSET V 3 ul hul (HD_IN_SET_OF_LIST ul (by rw [hul.1]; omega))
  obtain ⟨v0, v1, v2, v3, hvle⟩ := BARV_3_EXPLICIT V vl hvl
  have hv0 : v0 ∈ V := BARV_SUBSET V 3 vl hvl (by simp [hvle])
  have hgl := (GLTVHUM_concl V v0 (hdV ul) ⟨hP, hs⟩ hv0).2
    ⟨vl, hvl, hmem, hvle ▸ (TRUNCATE_SIMPLEX_EXPLICIT_0 v0 v1 v2 v3).2.2.2⟩
  have hdist : dist (hdV ul) v0 = 0 := le_antisymm (by simpa using hgl (hdV ul) hV) dist_nonneg
  rw [dist_eq_zero.mp hdist, hvle]; rfl

private theorem omega_eq_closestPoint_rem (V : Set V3) (ul : List V3) (hb : barV V 3 ul)
    (hdim : affDim (rogers V ul) = 3) (i : ℕ) (hi : i < 3) :
    let W : Set V3 := {hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3}
    omegaListN V ul (i + 1) = closestPoint (convexHull ℝ (W \ (omegaListN V ul '' Set.Iio (i + 1))))
      (omegaListN V ul i) := by
  intro W
  have hdist := ROGERS_AFF_DIM_FULL V ul hb hdim
  have hWfin : W.Finite := by simp [W]
  have hmemP : omegaListN V ul (i + 1) ∈ convexHull ℝ (W \ (omegaListN V ul '' Set.Iio (i + 1))) :=
    subset_convexHull ℝ _ ⟨by interval_cases i <;> simp [W],
      fun ⟨j, hj, hjy⟩ => by
        have hj' : j < i + 1 := hj
        exact hdist (i + 1) j (by omega) (by omega) (by omega) hjy.symm⟩
  have hcell : ∀ k, i + 1 ≤ k → k ≤ 3 → omegaListN V ul k ∈ voronoiList V (truncateSimplex (i + 1)
    ul) := by
    intro k hk hk3
    have htt := TRUNCATE_TRUNCATE_SIMPLEX ul (i + 1) k hk (by rw [hb.1]; omega)
    have hlenj : (i + 1) + 1 ≤ (truncateSimplex k ul).length := by
      rw [LENGTH_TRUNCATE_SIMPLEX k ul (by rw [hb.1]; omega)]; omega
    have hiniti : initialSublist (truncateSimplex (i + 1) ul) (truncateSimplex k ul) :=
      htt ▸ ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST (i + 1) _ _).1 ⟨rfl, hlenj⟩).1
    have hsub := SET_OF_LIST_INITIAL_SUBLIST_SUBSET hiniti
    rintro t ⟨w, hw, rfl⟩
    exact OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 k hb hk3 _ ⟨w, hsub hw, rfl⟩
  have hPsub : convexHull ℝ (W \ (omegaListN V ul '' Set.Iio (i + 1))) ⊆
      voronoiList V (truncateSimplex (i + 1) ul) := by
    refine convexHull_min ?_ (CONVEX_VORONOI_LIST V _)
    rintro y ⟨hyW, hyn⟩
    simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hyW
    rcases hyW with rfl | rfl | rfl | rfl
    · exact absurd ⟨0, Set.mem_Iio.2 (by omega), rfl⟩ hyn
    · exact hcell 1 (by by_contra hc; exact hyn ⟨1, Set.mem_Iio.2 (by omega), rfl⟩) (by omega)
    · exact hcell 2 (by by_contra hc; exact hyn ⟨2, Set.mem_Iio.2 (by omega), rfl⟩) (by omega)
    · exact hcell 3 (by by_contra hc; exact hyn ⟨3, Set.mem_Iio.2 (by omega), rfl⟩) (by omega)
  exact CLOSEST_POINT_SUBSET_lemma _ _ _ _ rfl hmemP hPsub (convex_convexHull ℝ _)
    (hWfin.sdiff.isClosed_convexHull ℝ) (CLOSED_VORONOI_LIST V _)
    (Set.ne_empty_iff_nonempty.2 ⟨_, hmemP⟩)

theorem NJIUTIU (V : Set V3) (ul vl : List V3) (hs : saturated V) (hP : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hrogers : rogers V ul = rogers V vl)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i := by
  have hdimv : affDim (rogers V vl) = 3 := hrogers ▸ hdim
  have hnd : ∀ wl, barV V 3 wl → affDim (rogers V wl) = 3 →
      ¬ affineDependent ({hdV wl, omegaListN V wl 1, omegaListN V wl 2, omegaListN V wl 3} : Set V3)
        :=
    fun wl hbw hdw hdep => by
      have := AFF_DEPENDENT_AFF_DIM_4 _ _ _ _ hdep
      rw [rogers_explicit_local V wl hbw, affDim_convexHull] at hdw; omega
  have hW : ({hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} : Set V3) =
      {hdV vl, omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} :=
    (CONVEX_HULL_EQ_EQ_SET_EQ _ _ (hnd ul hul hdim) (hnd vl hvl hdimv)).1
      (by rw [← rogers_explicit_local V ul hul, ← rogers_explicit_local V vl hvl, hrogers])
  have hstep : ∀ i < 3, (∀ j ≤ i, omegaListN V ul j = omegaListN V vl j) →
      omegaListN V ul (i + 1) = omegaListN V vl (i + 1) := fun i hi hpre => by
    have himg : omegaListN V ul '' Set.Iio (i + 1) = omegaListN V vl '' Set.Iio (i + 1) := by
      ext y; exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by have : j < i + 1 := hj; omega)).symm.trans
        h⟩,
                    fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by have : j < i + 1 := hj; omega)).trans h⟩⟩
    rw [omega_eq_closestPoint_rem V ul hul hdim i hi, omega_eq_closestPoint_rem V vl hvl hdimv i hi,
        hW, himg, hpre i le_rfl]
  have hd0 : omegaListN V ul 0 = omegaListN V vl 0 := hd_eq_of_rogers_eq V ul vl hs hP hul hvl
    hrogers
  have h1 := hstep 0 (by omega) fun j hj => by interval_cases j; exact hd0
  have h2 := hstep 1 (by omega) fun j hj => by
    interval_cases j
    · exact hd0
    · exact h1
  have h3 := hstep 2 (by omega) fun j hj => by
    interval_cases j
    · exact hd0
    · exact h1
    · exact h2
  intro i hi; interval_cases i <;> assumption

theorem TEZFFSK (V : Set V3) (ul vl : List V3) (k : ℕ) (hs : saturated V)
    (hP : Packing V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hrogers : rogers V ul = rogers V vl) (hdim : affDim (rogers V ul) = 3)
    (hk : k ≤ 3) (hlt : hl (truncateSimplex k ul) < Real.sqrt 2) :
    truncateSimplex k ul = truncateSimplex k vl := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hvl
  have homega := NJIUTIU V [u0, u1, u2, u3] [v0, v1, v2, v3] hs hP hul hvl hrogers hdim
  have hd0 : u0 = v0 := homega 0 (by omega)
  have hltv : hl (truncateSimplex k [v0, v1, v2, v3]) < Real.sqrt 2 := by
    have hle := WAUFCHE1 V (truncateSimplex k [v0, v1, v2, v3]) k hP (TRUNCATE_SIMPLEX_BARV V k 3 _
      hvl hk)
    have hwl := WAUFCHE2 V (truncateSimplex k [u0, u1, u2, u3]) k hP (TRUNCATE_SIMPLEX_BARV V k 3 _
      hul hk) hlt
    rw [OMEGA_LIST_LEMMA V _ k (by simp; omega),
      HD_TRUNCATE_SIMPLEX _ k (by simp; omega)] at hle hwl
    rw [← homega k hk, show hdV [v0, v1, v2, v3] = hdV [u0, u1, u2, u3] from hd0.symm, ← hwl] at hle
    linarith
  have hmono : ∀ wl, barV V 3 wl → hl (truncateSimplex k wl) < Real.sqrt 2 →
      ∀ i ≤ k, hl (truncateSimplex i wl) < Real.sqrt 2 := fun wl hbw hltw i hik => by
    have h1 := TRUNCATE_TRUNCATE_SIMPLEX wl i k hik (by rw [hbw.1]; omega)
    have h3 := HL_DECREASE V (truncateSimplex k wl) k i hP (TRUNCATE_SIMPLEX_BARV V k 3 wl hbw hk)
      hik
    rw [h1] at h3; linarith
  have hsub_tr : ∀ m ≤ k, ((truncateSimplex m [v0, v1, v2, v3]).toFinset : Set V3) ⊆
      ((truncateSimplex m [u0, u1, u2, u3]).toFinset : Set V3) := fun m hmk v hv => by
    by_contra hnot
    have hbu := TRUNCATE_SIMPLEX_BARV V m 3 [u0, u1, u2, u3] hul (by omega)
    have hbv := TRUNCATE_SIMPLEX_BARV V m 3 [v0, v1, v2, v3] hvl (by omega)
    have hltu := hmono _ hul hlt m hmk
    have hltvm := hmono _ hvl hltv m hmk
    have hind_u := BARV_AFFINE_INDEPENDENT V _ m hP hbu
    have hind_v := BARV_AFFINE_INDEPENDENT V _ m hP hbv
    have hgap := XYOFCGX V _ _ hP (BARV_SUBSET V m _ hbu) hind_u rfl hltu
    have hu0_in : u0 ∈ ((truncateSimplex m [u0, u1, u2, u3]).toFinset : Set V3) := by
      have := HD_IN_SET_OF_LIST (truncateSimplex m [u0, u1, u2, u3])
        (by rw [LENGTH_TRUNCATE_SIMPLEX m _ (by simp; omega)]; omega)
      rwa [HD_TRUNCATE_SIMPLEX _ m (by simp; omega)] at this
    have hv0_in : v0 ∈ ((truncateSimplex m [v0, v1, v2, v3]).toFinset : Set V3) := by
      have := HD_IN_SET_OF_LIST (truncateSimplex m [v0, v1, v2, v3])
        (by rw [LENGTH_TRUNCATE_SIMPLEX m _ (by simp; omega)]; omega)
      rwa [HD_TRUNCATE_SIMPLEX _ m (by simp; omega)] at this
    have hcu : circumcenter ((truncateSimplex m [u0, u1, u2, u3]).toFinset : Set V3) =
        circumcenter ((truncateSimplex m [v0, v1, v2, v3]).toFinset : Set V3) := by
      rw [← XNHPWAB1 V _ m hP hbu hltu, ← XNHPWAB1 V _ m hP hbv hltvm,
          OMEGA_LIST_LEMMA V _ m (by simp; omega), OMEGA_LIST_LEMMA V _ m (by simp; omega),
          homega m (by omega)]
    have h1 := hgap u0 v hu0_in ⟨BARV_SUBSET V m _ hbv hv, hnot⟩
    rw [hcu, dist_comm u0, dist_comm v, hd0,
        ← OAPVION2 _ hind_v v0 hv0_in, ← OAPVION2 _ hind_v v hv] at h1
    exact lt_irrefl _ h1
  have hcard4 : ({v0, v1, v2, v3} : Set V3).ncard = 4 := by
    have h := (BARV_IMP_LENGTH_EQ_CARD V [v0, v1, v2, v3] 3 hP hvl).2
    rw [Nat.card_coe_set_eq] at h
    simpa using h
  have hle3 : ∀ a b c : V3, ({a, b, c} : Set V3).ncard ≤ 3 := fun a b c => by
    have := Set.ncard_insert_le a ({b, c} : Set V3)
    have := Set.ncard_insert_le b ({c} : Set V3)
    have := Set.ncard_singleton (α := V3) c
    omega
  have hvne : ∀ (a b c d : V3), ({a, b, c, d} : Set V3) = {v0, v1, v2, v3} → a ≠ b :=
    fun a b c d hEq hab => by
      have hsub : ({v0, v1, v2, v3} : Set V3) = {b, c, d} := by
        rw [← hEq, hab]; ext; simp
      have h3 := hle3 b c d; rw [hsub] at hcard4; omega
  have hv01 : v0 ≠ v1 := hvne v0 v1 v2 v3 rfl
  have hv02 : v0 ≠ v2 := hvne v0 v2 v1 v3 (by ext; simp; tauto)
  have hv03 : v0 ≠ v3 := hvne v0 v3 v1 v2 (by ext; simp; tauto)
  have hv12 : v1 ≠ v2 := hvne v1 v2 v0 v3 (by ext; simp; tauto)
  have hv13 : v1 ≠ v3 := hvne v1 v3 v0 v2 (by ext; simp; tauto)
  have hv23 : v2 ≠ v3 := hvne v2 v3 v0 v1 (by ext; simp; tauto)
  have hu1 : 1 ≤ k → u1 = v1 := fun hk1 => by
    have hmem : v1 ∈ ([u0, u1].toFinset : Set V3) := by
      have := hsub_tr 1 hk1; rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
        (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2] at this
      exact this (by simp)
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact absurd (hd0.symm.trans h.symm) hv01
    · exact h.symm
  have hu2 : 2 ≤ k → u2 = v2 := fun hk2 => by
    have hd1 := hu1 (by omega)
    have hmem : v2 ∈ ([u0, u1, u2].toFinset : Set V3) := by
      have := hsub_tr 2 hk2; rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at this
      exact this (by simp)
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact absurd (hd0.symm.trans h.symm) hv02
    · exact absurd (hd1.symm.trans h.symm) hv12
    · exact h.symm
  have hu3 : 3 ≤ k → u3 = v3 := fun hk3 => by
    have hd1 := hu1 (by omega); have hd2 := hu2 (by omega)
    have hmem : v3 ∈ ([u0, u1, u2, u3].toFinset : Set V3) := by
      have := hsub_tr 3 hk3; rw [TRUNCATE_SIMPLEX_EXPLICIT_3, TRUNCATE_SIMPLEX_EXPLICIT_3] at this
      exact this (by simp)
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · exact absurd (hd0.symm.trans h.symm) hv03
    · exact absurd (hd1.symm.trans h.symm) hv13
    · exact absurd (hd2.symm.trans h.symm) hv23
    · exact h.symm
  interval_cases k
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2, (TRUNCATE_SIMPLEX_EXPLICIT_0 v0 v1 v2
    v3).2.2.2, hd0]
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2
    v3).2.2, hd0, hu1 le_rfl]
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2,
    hd0, hu1 (by omega), hu2 le_rfl]
  · rw [TRUNCATE_SIMPLEX_EXPLICIT_3, TRUNCATE_SIMPLEX_EXPLICIT_3, hd0, hu1 (by omega), hu2 (by
    omega), hu3 le_rfl]

end Kepler.Text
end

/-! ### Section: `VertexIntersection` -/
section
/-!
# Marchal-Cell Vertex Intersection (`LEPJBDJ`, `LEPJBDJ_0`)

Port of Flyspeck `packing/LEPJBDJ.hl` (VU KHAC KY):
* `LEPJBDJ`: for a saturated packing `V`, a `barV V 3` list `ul`, and `1 ≤ k ≤ 4` with
  `mcell k V ul ≠ ∅`, `V ∩ mcell k V ul = setOfList (truncateSimplex (k - 1) ul)`.
* `LEPJBDJ_0`: under the same hypotheses, `V ∩ mcell 0 V ul = ∅`.
-/

namespace Kepler.Text

open Kepler.Geom Set

/-! ## Private supporting chain -/

private theorem simplexFurthestLt2 (a : V3) (s : Set V3) (hfin : s.Finite)
    (x : V3) (hx : x ∈ convexHull ℝ s) (hxs : x ∉ s) :
    ∃ y ∈ s, ‖x - a‖ < ‖y - a‖ := by
  have hne : s.Nonempty := by
    by_contra hc; rw [Set.not_nonempty_iff_eq_empty.mp hc, convexHull_empty] at hx; exact hx
  have htne : hfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  obtain ⟨y0, hy0, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun y => ‖y - a‖) htne
  have key : ∀ t' : Finset V3, (∀ z ∈ t', z ∈ hfin.toFinset) →
      ∀ p ∈ convexHull ℝ (t' : Set V3), p ∈ s ∨ ‖p - a‖ < ‖y0 - a‖ := by
    intro t'
    induction t' using Finset.induction_on with
    | empty => intro _ p hp; rw [Finset.coe_empty, convexHull_empty] at hp; exact hp.elim
    | @insert u t' _ ih =>
      intro hsub p hp
      have hu : u ∈ s := hfin.coe_toFinset ▸ hsub u (Finset.mem_insert_self u t')
      have huM : ‖u - a‖ ≤ ‖y0 - a‖ := hmax u (hsub u (Finset.mem_insert_self u t'))
      rw [Finset.coe_insert] at hp
      by_cases hte : (t' : Set V3).Nonempty
      · rw [convexHull_insert hte, mem_convexJoin] at hp
        obtain ⟨u', hu'1, q, hq2, c, d, hc0, hd0, hcd, hpeq⟩ := hp
        rw [Set.mem_singleton_iff.mp hu'1] at hpeq
        have hq' := ih (fun z hz => hsub z (Finset.mem_insert_of_mem hz)) q hq2
        have hqM : ‖q - a‖ ≤ ‖y0 - a‖ := hq'.elim
          (fun h => hmax q (hfin.mem_toFinset.mpr h)) le_of_lt
        by_cases huq : u = q
        · rw [huq, ← add_smul, hcd, one_smul] at hpeq; exact Or.inl (hpeq ▸ huq ▸ hu)
        by_cases hpu : p = u
        · exact Or.inl (hpu ▸ hu)
        by_cases hpq : p = q
        · exact hpq ▸ hq'
        have hcpos : 0 < c := lt_of_le_of_ne hc0 fun h =>
          hpq (by rw [← hpeq, ← h, zero_smul, zero_add, show d = 1 by linarith, one_smul])
        have hdpos : 0 < d := lt_of_le_of_ne hd0 fun h =>
          hpu (by rw [← hpeq, ← h, zero_smul, add_zero, show c = 1 by linarith, one_smul])
        have hsub2 := (strictConvex_closedBall (𝕜 := ℝ) a ‖y0 - a‖).openSegment_subset
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using huM)
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hqM)
          huq ⟨c, d, hcpos, hdpos, hcd, hpeq⟩
        rw [interior_closedBall', Metric.mem_ball, dist_eq_norm] at hsub2
        exact Or.inr hsub2
      · rw [Set.not_nonempty_iff_eq_empty.mp hte, show insert u (∅ : Set V3) = {u} by simp,
          convexHull_singleton] at hp
        exact Or.inl (hp ▸ hu)
  rcases key hfin.toFinset (fun _ hz => hz) x (hfin.coe_toFinset.symm ▸ hx) with h | h
  · exact absurd h hxs
  · exact ⟨y0, hfin.mem_toFinset.mp hy0, h⟩

private theorem k1Case (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 1 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 1 V [u0, u1, u2, u3] = ((truncateSimplex 0 [u0, u1, u2, u3]).toFinset : Set V3) := by
  set L := [u0, u1, u2, u3]
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2]
  have hcond : Real.sqrt 2 ≤ hl L := by
    by_contra hc; exact hne (by change mcell1 V L = ∅; rw [mcell1, ite_eq_right hc])
  have hcell : mcell 1 V L = (rogers V L ∩ Metric.closedBall u0 (Real.sqrt 2)) \
      rconeGt u0 u1 (hl (truncateSimplex 1 L) / Real.sqrt 2) := by
    change mcell1 V L = _; rw [mcell1, ite_eq_left hcond]; rfl
  have hu0V : u0 ∈ V := BARV_SUBSET V 3 L hb (by simp [L])
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hxV, hx⟩
    rw [hcell] at hx
    have hxu : x = u0 := by
      by_contra hxn
      have h2 := Packing.dist_ge_two hp hxV hu0V hxn
      have hB : dist x u0 ≤ Real.sqrt 2 := Metric.mem_closedBall.mp hx.1.2
      nlinarith only [h2, hB, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    simp [hxu]
  · rintro x hx
    rw [show x = u0 by simpa using hx]
    refine ⟨hu0V, hcell ▸ ⟨⟨subset_convexHull ℝ _ ⟨0, by simp [L], rfl⟩, by simp⟩, fun h => ?_⟩⟩
    simp only [rconeGt, Set.mem_ofPred_eq, sub_self, dist_self, zero_mul] at h
    norm_num at h

private theorem k2Case (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 2 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 2 V [u0, u1, u2, u3] = ((truncateSimplex 1 [u0, u1, u2, u3]).toFinset : Set V3) := by
  set L := [u0, u1, u2, u3]
  have htr1 : truncateSimplex 1 L = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have hcond : hl (truncateSimplex 1 L) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl L := by
    by_contra hc; exact hne (by change mcell2 V L = ∅; rw [mcell2, ite_eq_right hc])
  set a := hl (truncateSimplex 1 L) / Real.sqrt 2
  have hcell : mcell 2 V L = (rconeGe u0 u1 a ∩ rconeGe u1 u0 a) ∩
      affGe {u0, u1} {mxi V L, omegaListN V L 3} := by
    change mcell2 V L = _; rw [mcell2, ite_eq_left hcond]; rfl
  have hVsub := BARV_SUBSET V 3 L hb
  have hu0V : u0 ∈ V := hVsub (by simp [L])
  have hu1V : u1 ∈ V := hVsub (by simp [L])
  have hb1 : barV V 1 [u0, u1] := htr1 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 L hb (by omega)
  have hne01 : u0 ≠ u1 := by
    rintro rfl
    have h1 := (hb.2 [u0, u0] ⟨⟨[u2, u3], rfl⟩, by simp⟩).2.2
    have h0 := (hb.2 [u0] ⟨⟨[u0, u2, u3], rfl⟩, by simp⟩).2.2
    simp only [voronoiList, List.length_cons, List.length_nil,
      show ([u0, u0].toFinset : Set V3) = ([u0].toFinset : Set V3) by simp] at h1 h0
    omega
  have hhl1 : hl [u0, u1] = dist u0 u1 / 2 := by
    rw [HL_EQ_DIST0 V 1 [u0, u1] hp hb1,
      show ([u0, u1].toFinset : Set V3) = {u0, u1} by ext z; simp,
      CIRCUMCENTER_2, show hdV [u0, u1] = u0 from rfl, dist_midpoint_left,
      Real.norm_eq_abs, abs_of_pos two_pos]; ring
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have haL : a = dist u0 u1 / (2 * Real.sqrt 2) := by
    simp only [a, htr1, hhl1]; ring
  have ha_lt_one : a < 1 := (div_lt_one hspos).mpr hcond.1
  have memAff : ∀ {v : V3}, v ∈ ({u0, u1} : Set V3) →
      v ∈ affGe {u0, u1} {mxi V L, omegaListN V L 3} := fun {v} hv => by
    have hfin : ({u0, u1} ∪ {mxi V L, omegaListN V L 3} : Set V3).Finite := by simp
    have hvF : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Or.inl hv)
    refine ⟨fun q => if q = v then 1 else 0, hfin, ?_, fun q _ => by dsimp only; split <;> norm_num,
      ?_⟩
    · rw [Finset.sum_eq_single v (fun q _ hq => by simp [hq]) (fun h => absurd hvF h)]; simp
    · rw [Finset.sum_eq_single v (fun q _ hq => by simp [hq]) (fun h => absurd hvF h)]; simp
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hxV, hxcell⟩
    rw [htr1]
    by_contra hxS
    have hx0 : x ≠ u0 := fun h => hxS (by simp [h])
    have hx1 : x ≠ u1 := fun h => hxS (by simp [h])
    rw [hcell] at hxcell
    obtain ⟨⟨hr0, hr1⟩, -⟩ := hxcell
    set e := dist u0 u1
    have hepos : 0 < e := dist_pos.mpr hne01
    have hc1 : dist x u0 * e * a ≤ inner ℝ (x - u0) (u1 - u0) := by
      rw [inner_eq_dot, show e = dist u1 u0 from dist_comm u0 u1]; exact hr0
    have hc2 : dist x u1 * e * a ≤ inner ℝ (x - u1) (u0 - u1) := by
      rw [inner_eq_dot]; exact hr1
    have hdot : inner ℝ (x - u0) (u1 - u0) + inner ℝ (x - u1) (u0 - u1) = e ^ 2 := by
      rw [show x - u1 = (x - u0) - (u1 - u0) by module, show u0 - u1 = -(u1 - u0) by module,
        inner_neg_right, inner_sub_left (x - u0), real_inner_self_eq_norm_sq,
        show e = ‖u1 - u0‖ by simp only [e, dist_eq_norm, norm_sub_rev]]; ring
    have h0ge : 2 ≤ dist x u0 := Packing.dist_ge_two hp hxV hu0V hx0
    have h1ge : 2 ≤ dist x u1 := Packing.dist_ge_two hp hxV hu1V hx1
    have hsum : (dist x u0 + dist x u1) * e * a ≤ e ^ 2 := by linarith only [hc1, hc2, hdot]
    have h4 : 4 * e * a ≤ e ^ 2 := by
      have ha0 : 0 < a := by rw [haL]; positivity
      nlinarith only [hsum, h0ge, h1ge, hepos, ha0]
    have hmul : 4 * e * (e / (2 * Real.sqrt 2)) * Real.sqrt 2 = 2 * e ^ 2 := by
      field_simp [hspos.ne']; ring
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [haL] at h4
    have hle2 : 2 * e ^ 2 ≤ e ^ 2 * Real.sqrt 2 := by
      have := mul_le_mul_of_nonneg_right h4 hspos.le; linarith only [this, hmul]
    nlinarith only [hle2, hsq, hspos, sq_pos_of_pos hepos]
  · intro x hx
    rw [htr1] at hx
    have hsq : ∀ p q : V3, (p - q).ofLp ⬝ᵥ (p.ofLp - q.ofLp) = dist p q * dist p q := fun p q => by
      have h1 : (p - q).ofLp ⬝ᵥ (p.ofLp - q.ofLp) = ‖p - q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (p - q), inner_eq_dot]; rfl
      rw [h1, dist_eq_norm, sq]
    rcases (by simpa using hx : x = u0 ∨ x = u1) with hx0 | hx1
    · rw [hx0]
      refine ⟨hu0V, hcell ▸ ⟨⟨by simp [rconeGe], ?_⟩, memAff (by simp)⟩⟩
      simp only [rconeGe, Set.mem_ofPred_eq, hsq]
      nlinarith only [ha_lt_one, mul_nonneg (dist_nonneg (x := u0) (y := u1)) (dist_nonneg (x := u0)
        (y := u1))]
    · rw [hx1]
      refine ⟨hu1V, hcell ▸ ⟨⟨?_, by simp [rconeGe]⟩, memAff (by simp)⟩⟩
      simp only [rconeGe, Set.mem_ofPred_eq, hsq]
      nlinarith only [ha_lt_one, mul_nonneg (dist_nonneg (x := u1) (y := u0)) (dist_nonneg (x := u1)
        (y := u0))]

private theorem k3Case (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 3 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 3 V [u0, u1, u2, u3] = ([u0, u1, u2].toFinset : Set V3) := by
  set L := [u0, u1, u2, u3]
  have htr2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hcond : hl (truncateSimplex 2 L) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl L := by
    by_contra hc; exact hne (by change mcell3 V L = ∅; rw [mcell3, ite_eq_right hc])
  have hcell : mcell 3 V L = convexHull ℝ (([u0, u1, u2].toFinset : Set V3) ∪ {mxi V L}) := by
    change mcell3 V L = _; rw [mcell3, ite_eq_left hcond, htr2]
  have hVsub := BARV_SUBSET V 3 L hb
  have hu0V : u0 ∈ V := hVsub (by simp [L])
  have hu1V : u1 ∈ V := hVsub (by simp [L])
  have hu2V : u2 ∈ V := hVsub (by simp [L])
  refine Set.Subset.antisymm ?_ fun x hx =>
    ⟨hVsub (by simp [L] at hx ⊢; tauto), hcell ▸ subset_convexHull ℝ _ (Or.inl hx)⟩
  rintro x ⟨hxV, hxcell⟩
  by_contra hxS
  have hbar2 : barV V 2 [u0, u1, u2] := htr2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have hlt2 : dist u0 (omegaListN V L 2) < Real.sqrt 2 := by
    rw [OMEGA_LIST_TRUNCATE_2, XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 (htr2 ▸ hcond.1), dist_comm]
    have h := (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm
    change dist (circumcenter ([u0, u1, u2].toFinset : Set V3)) u0 = hl [u0, u1, u2] at h
    rw [h]; exact htr2 ▸ hcond.1
  have hge3 : Real.sqrt 2 ≤ dist u0 (omegaListN V L 3) := by
    have h := WAUFCHE1 V L 3 hp hb
    change hl L ≤ dist (omegaListN V L 3) u0 at h
    rw [dist_comm] at h; linarith [hcond.2]
  have hmxiP : mxi V L ∈ convexHull ℝ {omegaListN V L 2, omegaListN V L 3} ∧
      dist (mxi V L) u0 = Real.sqrt 2 := by
    have hcont : ContinuousOn (fun t : ℝ => dist u0 (AffineMap.lineMap (omegaListN V L 2)
      (omegaListN V L 3) t))
        (uIcc (0 : ℝ) 1) := (continuous_const.dist AffineMap.lineMap_continuous).continuousOn
    have key : Real.sqrt 2 ∈ uIcc (dist u0 (AffineMap.lineMap (omegaListN V L 2) (omegaListN V L 3)
      (0 : ℝ)))
        (dist u0 (AffineMap.lineMap (omegaListN V L 2) (omegaListN V L 3) (1 : ℝ))) := by
      simpa [AffineMap.lineMap_apply] using mem_uIcc_of_le hlt2.le hge3
    obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc hcont key
    have hI : t ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    unfold mxi; rw [ite_eq_right (not_le.mpr hcond.1)]
    exact Classical.epsilon_spec
      (p := fun y : V3 => y ∈ convexHull ℝ {omegaListN V L 2, omegaListN V L 3} ∧ dist y (hdV L) =
        Real.sqrt 2)
      ⟨AffineMap.lineMap _ _ t, convexHull_pair (𝕜 := ℝ) (omegaListN V L 2) (omegaListN V L 3) ▸
        lineMap_mem_segment ℝ _ _ hI, by rw [dist_comm]; exact hval⟩
  have hs2 : omegaListN V L 2 ∈ voronoiList V [u0, u1, u2] :=
    htr2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST V L 3 2 hb (by omega)
  have hs3 : omegaListN V L 3 ∈ voronoiList V [u0, u1, u2] := by
    have h3 := OMEGA_LIST_N_IN_VORONOI_LIST V L 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3] at h3
    exact VORONOI_SET_SUBSET V ([u0, u1, u2].toFinset : Set V3) (L.toFinset : Set V3)
      (fun z hz => by simp [L] at hz ⊢; tauto) h3
  have hsvl : mxi V L ∈ voronoiList V [u0, u1, u2] :=
    convexHull_min (by rintro z (rfl | rfl) <;> assumption) (CONVEX_VORONOI_LIST V [u0, u1, u2])
      hmxiP.1
  have hvc : ∀ y ∈ ({u0, u1, u2} : Set V3), mxi V L ∈ voronoiClosed V y := fun y hy =>
    Set.mem_sInter.mp hsvl (voronoiClosed V y) ⟨y, by simpa using hy, rfl⟩
  have hbase : dist (mxi V L) u0 = Real.sqrt 2 := hmxiP.2
  have h01 : dist (mxi V L) u0 ≤ dist (mxi V L) u1 := hvc u0 (by simp) u1 hu1V
  have h12 : dist (mxi V L) u1 ≤ dist (mxi V L) u2 := hvc u1 (by simp) u2 hu2V
  have h20 : dist (mxi V L) u2 ≤ dist (mxi V L) u0 := hvc u2 (by simp) u0 hu0V
  have hd1 : dist (mxi V L) u1 = Real.sqrt 2 := by linarith
  have hd2 : dist (mxi V L) u2 = Real.sqrt 2 := by linarith
  have hmV : mxi V L ∉ V := fun hm => by
    have := hvc u0 (by simp) (mxi V L) hm
    rw [dist_self] at this; linarith [Real.sqrt_pos.mpr two_pos]
  rw [hcell, show ([u0, u1, u2].toFinset : Set V3) ∪ {mxi V L} = ({u0, u1, u2, mxi V L} : Set V3) by
    ext z; simp; tauto] at hxcell
  have hxS' : x ∉ ({u0, u1, u2, mxi V L} : Set V3) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact hxS (by simp)
    · exact hxS (by simp)
    · exact hxS (by simp)
    · exact hmV hxV
  obtain ⟨y, hyS, hxy⟩ := simplexFurthestLt2 (mxi V L) {u0, u1, u2, mxi V L} (by simp) x hxcell hxS'
  have hbound : ‖y - mxi V L‖ ≤ Real.sqrt 2 := by
    rcases hyS with rfl | rfl | rfl | rfl
    · rw [← dist_eq_norm, dist_comm]; exact hbase.le
    · rw [← dist_eq_norm, dist_comm]; exact hd1.le
    · rw [← dist_eq_norm, dist_comm]; exact hd2.le
    · simp [Real.sqrt_nonneg]
  have hge : Real.sqrt 2 ≤ ‖x - mxi V L‖ := by
    have hle := hvc u0 (by simp) x hxV
    rw [dist_comm (mxi V L) x, dist_eq_norm x (mxi V L)] at hle; linarith
  linarith

private theorem k4Case (V : Set V3) (u0 u1 u2 u3 : V3)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 4 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 4 V [u0, u1, u2, u3] = ([u0, u1, u2, u3].toFinset : Set V3) := by
  set L := [u0, u1, u2, u3]
  have hlt : hl L < Real.sqrt 2 := by
    by_contra hc; exact hne (by change mcell4 V L = ∅; rw [mcell4, ite_eq_right hc])
  have hcell : mcell 4 V L = convexHull ℝ (L.toFinset : Set V3) := by
    change mcell4 V L = _; rw [mcell4, ite_eq_left hlt]
  have hVsub := BARV_SUBSET V 3 L hb
  refine Set.Subset.antisymm ?_ fun x hx => ⟨hVsub hx, hcell ▸ subset_convexHull ℝ _ hx⟩
  rintro x ⟨hxV, hxHull⟩
  rw [hcell] at hxHull
  by_contra hxS
  obtain ⟨y, hyS, hydist⟩ := simplexFurthestLt2 (omegaList V L) (L.toFinset : Set V3)
    L.toFinset.finite_toSet x hxHull hxS
  have hle := Set.mem_sInter.mp (OMEGA_LIST_IN_VORONOI_LIST V L 3 hb)
    (voronoiClosed V y) ⟨y, hyS, rfl⟩ x hxV
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (omegaList V L) y,
    norm_sub_rev (omegaList V L) x] at hle
  linarith

/-! ## The two `LEPJBDJ` conclusions -/

/-- HOL `LEPJBDJ` (LEPJBDJ.hl:29-32): the packing points of a nonempty Marchal
cell are exactly the first `k` truncation vertices. -/
theorem LEPJBDJ (V : Set V3) (ul : List V3) (k : ℕ) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (h1 : 1 ≤ k) (h4 : k ≤ 4)
    (hne : mcell k V ul ≠ ∅) :
    V ∩ mcell k V ul = ((truncateSimplex (k - 1) ul).toFinset : Set V3) := by
  have _ := hs
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
  · exact k1Case V u0 u1 u2 u3 hp hb hne
  · exact k2Case V u0 u1 u2 u3 hp hb hne
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]; exact k3Case V u0 u1 u2 u3 hp hb hne
  · rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3]; exact k4Case V u0 u1 u2 u3 hb hne

/-- HOL `LEPJBDJ_0` (LEPJBDJ.hl:34-39): the radial sliver `mcell 0` contains no
packing points. -/
theorem LEPJBDJ_0 (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) : V ∩ mcell 0 V ul = ∅ := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxV, hxr, hxb⟩ => ?_
  have hu0V : u0 ∈ V := BARV_SUBSET V 3 [u0, u1, u2, u3] hb (by simp)
  have hvc : x ∈ voronoiClosed V u0 :=
    (GLTVHUM V u0 x ⟨hp, hs⟩ hu0V).mpr
      ⟨[u0, u1, u2, u3], hb, hxr, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
  have hxu : x = u0 := dist_eq_zero.mp (le_antisymm (by simpa using hvc x hxV) dist_nonneg)
  exact hxb (by simp [hxu, Metric.mem_ball, hdV])

end Kepler.Text
end

/-! ### Section: `BetaBump` -/
section
/-!
# Marchal-Cell Edge Kit and Beta-Bump Potential (`bump.hl`)
-/

namespace Kepler.Text

open Kepler.Geom Set

open Classical in
/-- Correction term for the paired critical edges of a nonnull Marchal cell. -/
noncomputable def betaBump (V : Set V3) (e : Set V3) (X : Set V3) : ℝ :=
  let e' := VX V X \ e
  if X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      e' ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = e' ∨ f ∈ subcriticalEdgeX V X then
    bump (radV e) - bump (radV e')
  else 0

namespace BumpP4

private theorem truncateSimplex_eq_take {ul : List V3} {j : ℕ} (h : j + 1 ≤ ul.length) :
    truncateSimplex j ul = ul.take (j + 1) := by
  have hspec : (truncateSimplex j ul).length = j + 1 ∧ initialSublist (truncateSimplex j ul) ul :=
    Classical.epsilon_spec (p := fun vl : List V3 => vl.length = j + 1 ∧ initialSublist vl ul)
      ⟨ul.take (j + 1), by rw [List.length_take]; omega,
       ⟨ul.drop (j + 1), (List.take_append_drop (j + 1) ul).symm⟩⟩
  obtain ⟨t, ht⟩ := hspec.2
  conv_rhs => rw [ht, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem hdtfnfz {V : Set V3} {ul : List V3} {k : ℕ} {X : Set V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hX : X = mcell k V ul) (hnull : ¬nullSet X) : VX V X = V ∩ X := by
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 :=
    if hk : k < 4 then ⟨(k, ul), by omega, hbar, hX⟩
    else ⟨(4, ul), le_rfl, hbar, hX.trans (by
      simp only [mcell, ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega),
        ite_eq_right (show k ≠ 2 by omega), ite_eq_right (show k ≠ 3 by omega)]; rfl)⟩
  have hspec : (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 := Classical.epsilon_spec hex
  set N := cellParams V X with hN
  obtain ⟨h4, hbar', hX'⟩ := hspec
  have hne : mcell N.1 V N.2 ≠ ∅ := fun hc =>
    hnull (by change MeasureTheory.volume X = 0; rw [hX', hc, MeasureTheory.measure_empty])
  simp only [VX, ite_eq_right hnull, ← hN]
  rw [hX']
  rcases Nat.eq_zero_or_pos N.1 with h0 | h0
  · rw [ite_eq_left h0, h0, LEPJBDJ_0 V N.2 hsat hpack hbar']
  · rw [ite_eq_right (by omega : N.1 ≠ 0), LEPJBDJ V N.2 N.1 hsat hpack hbar' (by omega) h4 hne]

private theorem barV_elV_ne {V : Set V3} {ul : List V3} (hb : barV V 3 ul)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) : elV ul i ≠ elV ul j := by
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  intro heq
  have hlen : ul.length = 4 := hb.1
  have hsub1 : initialSublist (ul.take j) ul := ⟨ul.drop j, (List.take_append_drop j ul).symm⟩
  have hsub2 : initialSublist (ul.take (j + 1)) ul := ⟨ul.drop (j + 1), (List.take_append_drop (j +
    1) ul).symm⟩
  have h1 := hb.2 (ul.take j) ⟨hsub1, by rw [List.length_take]; omega⟩
  have h2 := hb.2 (ul.take (j + 1)) ⟨hsub2, by rw [List.length_take]; omega⟩
  have hS : ((ul.take j).toFinset : Set V3) = ((ul.take (j + 1)).toFinset : Set V3) := by
    ext x; simp only [Finset.mem_coe, List.mem_toFinset, List.take_succ_eq_append_getElem (by omega
      : j < ul.length),
      List.mem_append, List.mem_singleton]
    refine ⟨Or.inl, fun h => h.elim id fun hxj => ?_⟩
    have hi_mem : ul[i]'(by omega) ∈ ul.take j := by
      rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_take]; omega, by simp⟩
    have hel : ul[j]'(by omega) = ul[i]'(by omega) := by
      simpa [elV, List.getElem?_eq_getElem (by omega : i < ul.length),
             List.getElem?_eq_getElem (by omega : j < ul.length)] using heq.symm
    exact hxj ▸ hel ▸ hi_mem
  have hvo : voronoiList V (ul.take j) = voronoiList V (ul.take (j + 1)) := by
    change voronoiSet V _ = voronoiSet V _; rw [hS]
  have e1 := h1.2.2; have e2 := h2.2.2
  rw [hvo, List.length_take] at e1; rw [List.length_take] at e2; omega

private theorem edgeX_pair_iff {V X s : Set V3} (hvx : VX V X = s) {u v : V3} :
    ({u, v} : Set V3) ∈ edgeX V X ↔ u ≠ v ∧ {u, v} ⊆ s := by
  simp only [edgeX, Set.mem_ofPred_eq, hvx]
  constructor
  · rintro ⟨u', v', hpair, hu', hv', hne'⟩
    have h1 : u = u' ∨ u = v' := by
      have : u ∈ ({u', v'} : Set V3) := hpair ▸ Set.mem_insert u {v}; simpa using this
    have h2 : v = u' ∨ v = v' := by
      have : v ∈ ({u', v'} : Set V3) := hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton v); simpa
        using this
    refine ⟨fun huv => ?_, fun x hx => by rcases hx with rfl | rfl <;> rcases h1 with rfl | rfl <;>
      rcases h2 with rfl | rfl <;> assumption⟩
    subst huv
    have hsub : ({u', v'} : Set V3) ⊆ {u} := hpair ▸ Set.insert_subset_iff.2 ⟨Set.mem_singleton u,
      Subset.rfl⟩
    exact hne' ((Set.mem_singleton_iff.1 (hsub (by simp))).trans (Set.mem_singleton_iff.1 (hsub (by
      simp))).symm)
  · rintro ⟨huv, hsub⟩
    exact ⟨u, v, rfl, hsub (by simp), hsub (by simp), huv⟩

private theorem criticalEdgeX_subset_VX {V X e : Set V3} (he : e ∈ criticalEdgeX V X) :
    e ⊆ VX V X := by
  obtain ⟨u, v, rfl, ⟨w, w', heq, hw, hw', -⟩, -, -⟩ := he
  intro x hx
  have hx' : x ∈ ({w, w'} : Set V3) := heq ▸ hx
  rcases hx' with rfl | rfl <;> assumption

theorem SET_OF_LIST_TRUNCATE_1 (ul : List V3) (h : 2 ≤ ul.length) :
    ((truncateSimplex 1 ul).toFinset : Set V3) = {elV ul 0, elV ul 1} := by
  rcases ul with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h
  · simp at h
  · rw [truncateSimplex_eq_take h]; ext; simp [elV]

theorem SET_OF_LIST_TRUNCATE_2 (ul : List V3) (h : 3 ≤ ul.length) :
    ((truncateSimplex 2 ul).toFinset : Set V3) = {elV ul 0, elV ul 1, elV ul 2} := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · rw [truncateSimplex_eq_take h]; ext; simp [elV]

theorem VX_EMPTY (V : Set V3) (vl : List V3) (k : ℕ) (h : nullSet (mcell k V vl)) :
    VX V (mcell k V vl) = ∅ := by simp [VX, h]

theorem RIJRIED (V : Set V3) (vl : List V3) (k : ℕ) (h : nullSet (mcell k V vl)) :
    edgeX V (mcell k V vl) = ∅ := by simp [edgeX, VX_EMPTY V vl k h]

theorem HDTFNFZ_ALT (V : Set V3) (ul : List V3) (k : ℕ) (X : Set V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hX : X = mcell k V ul) (_hn : ¬nullSet X) : VX V X = V ∩ X :=
  hdtfnfz _hs _hp _hb _hX _hn

theorem V_CELL1_SINGLE (V : Set V3) (vl : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 vl) : V ∩ mcell1 V vl ⊆ {hdV vl} := by
  have hdis : mcell1 V vl = mcell 1 V vl := by simp [mcell]
  rw [hdis]
  by_cases h0 : mcell 1 V vl = ∅
  · simp [h0]
  · rw [LEPJBDJ V vl 1 _hs _hp _hb (by omega) (by omega) h0,
        truncateSimplex_eq_take (by have := _hb.1; omega)]
    rcases vl with _ | ⟨a, t⟩
    · have := _hb.1; simp at this
    · simp [hdV]

theorem EDGE_IMP_K2 (V : Set V3) (vl : List V3) (k : ℕ) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 vl) (_hk : k ≤ 1) :
    edgeX V (mcell k V vl) = ∅ := by
  by_cases hn : nullSet (mcell k V vl)
  · exact RIJRIED V vl k hn
  · have hne : mcell k V vl ≠ ∅ := fun hc => hn (by rw [hc]; exact MeasureTheory.measure_empty)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : VX V (mcell 0 V vl) = ∅ := by rw [hdtfnfz _hs _hp _hb rfl hn, LEPJBDJ_0 V vl _hs _hp
      _hb]
      simp [edgeX, h0]
    · have hk1 : k = 1 := by omega
      subst hk1
      have hsub : VX V (mcell 1 V vl) ⊆ {hdV vl} := by
        rw [hdtfnfz _hs _hp _hb rfl hn]
        simpa [mcell] using V_CELL1_SINGLE V vl _hs _hp _hb
      ext e; simp only [edgeX, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, w, rfl, hu, hw, huv⟩
      exact huv ((Set.mem_singleton_iff.1 (hsub hu)).trans (Set.mem_singleton_iff.1 (hsub hw)).symm)

theorem MCELL2_VERTEX (V : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) :
    VX V (mcell2 V ul) ⊆ {elV ul 0, elV ul 1} := by
  rw [show mcell2 V ul = mcell 2 V ul by simp [mcell]]
  by_cases hn : nullSet (mcell 2 V ul)
  · rw [VX_EMPTY V ul 2 hn]; exact Set.empty_subset _
  · have hne : mcell 2 V ul ≠ ∅ := fun hc => hn (by rw [hc]; exact MeasureTheory.measure_empty)
    rw [hdtfnfz _hs _hp _hb rfl hn, LEPJBDJ V ul 2 _hs _hp _hb (by omega) (by omega) hne,
        SET_OF_LIST_TRUNCATE_1 ul (by have := _hb.1; omega)]

theorem MCELL2_EDGE (V : Set V3) (ul : List V3) (e : Set V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_he : e ∈ edgeX V (mcell2 V ul)) :
    e = {elV ul 0, elV ul 1} := by
  obtain ⟨u, v, rfl, hu, hv, huv⟩ := _he
  have hsub := MCELL2_VERTEX V ul _hs _hp _hb
  rcases Set.mem_insert_iff.1 (hsub hu) with rfl | hu' <;>
    rcases Set.mem_insert_iff.1 (hsub hv) with rfl | hv'
  · exact absurd rfl huv
  · rw [Set.mem_singleton_iff.1 hv']
  · rw [Set.mem_singleton_iff.1 hu']; ext; simp; tauto
  · exact absurd ((Set.mem_singleton_iff.1 hu').trans (Set.mem_singleton_iff.1 hv').symm) huv

theorem MCELL4 (V : Set V3) (ul : List V3) : mcell4 V ul = mcell 4 V ul := by simp [mcell]
theorem MCELL3 (V : Set V3) (ul : List V3) : mcell3 V ul = mcell 3 V ul := by simp [mcell]
theorem MCELL2 (V : Set V3) (ul : List V3) : mcell2 V ul = mcell 2 V ul := by simp [mcell]
theorem MCELL1 (V : Set V3) (ul : List V3) : mcell1 V ul = mcell 1 V ul := by simp [mcell]

theorem MCELL4_EDGE (V : Set V3) (ul : List V3) (u v : V3) (_hp : Packing V)
    (_hs : saturated V) (_hn : ¬nullSet (mcell4 V ul)) (_hb : barV V 3 ul) :
    ({u, v} : Set V3) ∈ edgeX V (mcell4 V ul) ↔ u ≠ v ∧ {u, v} ⊆ (ul.toFinset : Set V3) := by
  rw [MCELL4] at _hn ⊢
  have hne : mcell 4 V ul ≠ ∅ := fun hc => _hn (by rw [hc]; exact MeasureTheory.measure_empty)
  have hvx : VX V (mcell 4 V ul) = (ul.toFinset : Set V3) := by
    rw [hdtfnfz _hs _hp _hb rfl _hn, LEPJBDJ V ul 4 _hs _hp _hb (by omega) (by omega) hne,
      truncateSimplex_eq_take (by have := _hb.1; omega),
      List.take_of_length_le (by have := _hb.1; omega)]
  exact edgeX_pair_iff hvx

theorem MCELL3_EDGE (V : Set V3) (ul : List V3) (u v : V3) (_hp : Packing V)
    (_hs : saturated V) (_hn : ¬nullSet (mcell3 V ul)) (_hb : barV V 3 ul) :
    ({u, v} : Set V3) ∈ edgeX V (mcell3 V ul) ↔
      u ≠ v ∧ {u, v} ⊆ ((truncateSimplex 2 ul).toFinset : Set V3) := by
  rw [MCELL3] at _hn ⊢
  have hne : mcell 3 V ul ≠ ∅ := fun hc => _hn (by rw [hc]; exact MeasureTheory.measure_empty)
  have hvx : VX V (mcell 3 V ul) = ((truncateSimplex 2 ul).toFinset : Set V3) := by
    rw [hdtfnfz _hs _hp _hb rfl _hn, LEPJBDJ V ul 3 _hs _hp _hb (by omega) (by omega) hne]
  exact edgeX_pair_iff hvx

theorem MCELL_EDGE (V : Set V3) (ul : List V3) (k : ℕ) (e : Set V3) (_hk : k < 4)
    (_hp : Packing V) (_hs : saturated V) (_hn : ¬nullSet (mcell k V ul))
    (_hb : barV V 3 ul) (_he : e ∈ edgeX V (mcell k V ul)) :
    e ⊆ ((truncateSimplex 2 ul).toFinset : Set V3) := by
  have hne : mcell k V ul ≠ ∅ := fun hc => _hn (by rw [hc]; exact MeasureTheory.measure_empty)
  obtain ⟨p, q, rfl, hp, hq, -⟩ := _he
  rw [hdtfnfz _hs _hp _hb rfl _hn] at hp hq
  have hsub : V ∩ mcell k V ul ⊆ ((truncateSimplex 2 ul).toFinset : Set V3) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [LEPJBDJ_0 V ul _hs _hp _hb]; exact Set.empty_subset _
    · rw [LEPJBDJ V ul k _hs _hp _hb hk (by omega) hne,
          truncateSimplex_eq_take (by have := _hb.1; omega),
          truncateSimplex_eq_take (by have := _hb.1; omega)]
      have htake : ul.take (k - 1 + 1) = (ul.take 3).take (k - 1 + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset] at hz ⊢
      exact List.mem_of_mem_take (htake ▸ hz)
  exact Set.insert_subset_iff.2 ⟨hsub hp, Set.singleton_subset_iff.2 (hsub hq)⟩

theorem DIFF_EDGEX (V : Set V3) (X : Set V3) (ul : List V3) (k : ℕ) (e : Set V3)
    (_hk : k < 4) (_hp : Packing V) (_hs : saturated V) (_hX : X = mcell k V ul)
    (_hn : ¬nullSet X) (_hb : barV V 3 ul) (_he : e ∈ edgeX V X) :
    VX V X \ e ∉ edgeX V X := by
  subst _hX; intro hcon
  have hE := MCELL_EDGE V ul k e _hk _hp _hs _hn _hb _he
  have hE' := MCELL_EDGE V ul k _ _hk _hp _hs _hn _hb hcon
  obtain ⟨p, q, rfl, -, -, hpq⟩ := _he
  obtain ⟨p', q', heq', -, -, hpq'⟩ := hcon
  have hp'd : p' ∉ ({p, q} : Set V3) := (heq' ▸ Set.mem_insert p' {q'} : p' ∈ VX V _ \ {p, q}).2
  have hq'd : q' ∉ ({p, q} : Set V3) := (heq' ▸ Set.mem_insert_of_mem p' rfl : q' ∈ VX V _ \ {p,
    q}).2
  have hsub : ({p, q, p', q'} : Set V3) ⊆ {elV ul 0, elV ul 1, elV ul 2} := by
    rw [← SET_OF_LIST_TRUNCATE_2 ul (by have := _hb.1; omega)]
    rintro z (rfl | rfl | rfl | rfl)
    · exact hE (by simp)
    · exact hE (by simp)
    · exact hE' (heq' ▸ by simp)
    · exact hE' (heq' ▸ by simp)
  have h4 : ({p, q, p', q'} : Set V3).ncard = 4 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp'd hq'd
    rw [Set.ncard_insert_of_notMem (by simp [hpq, Ne.symm hp'd.1, Ne.symm hq'd.1]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [Ne.symm hp'd.2, Ne.symm hq'd.2]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hpq']) (Set.toFinite _), Set.ncard_singleton]
  have h3 : ({elV ul 0, elV ul 1, elV ul 2} : Set V3).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [barV_elV_ne _hb (by omega) (by omega) (by omega : 0 ≠
      1),
          barV_elV_ne _hb (by omega) (by omega) (by omega : 0 ≠ 2)]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [barV_elV_ne _hb (by omega) (by omega) (by omega : 1 ≠
          2)]) (Set.toFinite _),
        Set.ncard_singleton]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

theorem MCELL_BUMP_0 (V : Set V3) (ul : List V3) (e : Set V3) (k : ℕ)
    (_hk : k < 4) (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul)
    (_hn : ¬nullSet (mcell k V ul)) : betaBump V e (mcell k V ul) = 0 := by
  simp only [betaBump]
  refine ite_eq_right fun ⟨_, _, ⟨_, _, _, hxe, _, _⟩, ⟨_, _, _, hxe', _, _⟩, _⟩ =>
    DIFF_EDGEX V _ ul k e _hk _hp _hs rfl _hn _hb hxe hxe'

theorem BETA_BUMP_INVOLUTION (V : Set V3) (X : Set V3) (r : Set V3 → Set V3)
    (e : Set V3) (_hs : saturated V) (_hp : Packing V) (_hm : X ∈ mcellSet V)
    (_he : e ∈ criticalEdgeX V X) (hr : (fun e => VX V X \ e) = r) :
    r (r e) = e := by
  subst hr; have hsub := criticalEdgeX_subset_VX _he
  ext x; simp only [Set.mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hc => h2 ⟨h1, hc⟩, fun hx
    => ⟨hsub hx, fun h => h.2 hx⟩⟩

theorem BETA_BUMP_INVOLUTION_CRITICAL (V : Set V3) (X : Set V3)
    (r : Set V3 → Set V3) (e : Set V3) (_hs : saturated V) (_hp : Packing V)
    (_hm : X ∈ mcellSet V) (_he : e ∈ criticalEdgeX V X)
    (_hb : betaBump V e X ≠ 0) (hr : (fun e => VX V X \ e) = r) :
    r e ∈ criticalEdgeX V X := by
  subst hr; by_contra hc; simp only [betaBump] at _hb
  exact _hb (ite_eq_right fun h => hc h.2.2.2.1)

theorem BETA_BUMP_INVOLUTION_NEG (V : Set V3) (X : Set V3) (r : Set V3 → Set V3)
    (e : Set V3) (_hs : saturated V) (_hp : Packing V) (_hm : X ∈ mcellSet V)
    (_he : e ∈ criticalEdgeX V X) (_hb : betaBump V e X ≠ 0)
    (hr : (fun e => VX V X \ e) = r) :
    betaBump V (r e) X = -betaBump V e X := by
  have hinv := BETA_BUMP_INVOLUTION V X r e _hs _hp _hm _he hr
  subst hr
  change VX V X \ (VX V X \ e) = e at hinv
  have hcond : X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      VX V X \ e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = VX V X \ e ∨ f ∈ subcriticalEdgeX V X := by
    by_contra hc; simp only [betaBump] at _hb; exact _hb (ite_eq_right hc)
  have hc2 : X ∈ mcellSet V ∧ ¬nullSet X ∧ VX V X \ e ∈ criticalEdgeX V X ∧
      e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = VX V X \ e ∨ f = e ∨ f ∈ subcriticalEdgeX V X :=
    ⟨hcond.1, hcond.2.1, hcond.2.2.2.1, hcond.2.2.1, fun f hf => by
      rcases hcond.2.2.2.2 f hf with h | h | h <;> tauto⟩
  simp only [betaBump]
  rw [hinv, ite_eq_left hc2, ite_eq_left hcond]
  ring

theorem SUM_BETA_BUMP_LEMMA (V : Set V3) (X : Set V3) (_hs : saturated V)
    (_hp : Packing V) (_hm : X ∈ mcellSet V) :
    setSum {e | e ∈ criticalEdgeX V X} (fun e => betaBump V e X) = 0 := by
  let r : Set V3 → Set V3 := fun e => VX V X \ e
  have hfinVX : (VX V X).Finite := by
    simp only [VX]; split_ifs
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset.finite_toSet
  have hfinE : (edgeX V X).Finite :=
    ((hfinVX.prod hfinVX).image fun p : V3 × V3 => ({p.1, p.2} : Set V3)).subset
      fun _ ⟨u, v, heq, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, heq.symm⟩
  have hfin : {e : Set V3 | e ∈ criticalEdgeX V X}.Finite :=
    hfinE.subset fun _ ⟨_, _, _, hxe, _, _⟩ => hxe
  set F := hfin.toFinset.filter fun e => betaBump V e X ≠ 0
  have hsplit : ∑ e ∈ hfin.toFinset, betaBump V e X = ∑ e ∈ F, betaBump V e X := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => by by_cases h : betaBump V e X = 0
      <;> simp [h]
  have hcrit : ∀ e ∈ F, e ∈ criticalEdgeX V X := fun e he => by simpa using (Finset.mem_filter.1
    he).1
  have hne0 : ∀ e ∈ F, betaBump V e X ≠ 0 := fun e he => (Finset.mem_filter.1 he).2
  have hneg : ∀ e ∈ F, betaBump V (r e) X = -betaBump V e X := fun e he =>
    BETA_BUMP_INVOLUTION_NEG V X r e _hs _hp _hm (hcrit e he) (hne0 e he) rfl
  have hmaps : ∀ e ∈ F, r e ∈ F := fun e he =>
    Finset.mem_filter.2
      ⟨by
        simpa using BETA_BUMP_INVOLUTION_CRITICAL V X r e _hs _hp _hm (hcrit e he) (hne0 e he) rfl,
        fun h0 => hne0 e he (by linarith [hneg e he])⟩
  have hinv : ∀ e ∈ F, r (r e) = e := fun e he =>
    BETA_BUMP_INVOLUTION V X r e _hs _hp _hm (hcrit e he) rfl
  have hsum_neg : ∑ e ∈ F, betaBump V e X = -∑ e ∈ F, betaBump V e X := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun e _ => r e) hmaps
      (fun a ha b hb hab => by rw [← hinv a ha, ← hinv b hb, hab])
      (fun b hb => ⟨r b, hmaps b hb, hinv b hb⟩)
      (fun e he => by linarith [hneg e he])
  rw [setSum, dite_eq_left hfin, hsplit]; linarith

theorem CRITICAL_EDGEX_BOUND :
    ∃ c1 : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3),
      e ∈ criticalEdgeX V X → abs (radV e - h0) ≤ c1 := by
  refine ⟨max |hminus - h0| |hplus - h0|, fun V X e he => ?_⟩
  obtain ⟨u, v, rfl, -, hlo, hhi⟩ := he
  have hlr : hl [u, v] = radV ({u, v} : Set V3) := by simp [hl]
  rw [hlr] at hlo hhi
  rw [abs_le]; constructor
  · linarith [le_max_left |hminus - h0| |hplus - h0|, neg_le_abs (hminus - h0)]
  · linarith [le_max_right |hminus - h0| |hplus - h0|, le_abs_self (hplus - h0)]

theorem ABS_BUMP (h c1 : ℝ) (hc : abs (h - h0) ≤ c1) :
    abs (bump h) ≤ abs 0.005 * (1 + c1 ^ 2 / abs ((hplus - h0) ^ 2)) := by
  have hsq : |h - h0| ^ 2 ≤ c1 ^ 2 := by nlinarith [abs_nonneg (h - h0)]
  have h1 : |1 - (h - h0) ^ 2 / (hplus - h0) ^ 2| ≤ 1 + c1 ^ 2 / |(hplus - h0) ^ 2| := by
    have hq : |(h - h0) ^ 2 / (hplus - h0) ^ 2| ≤ c1 ^ 2 / |(hplus - h0) ^ 2| := by
      rw [abs_div, abs_pow]; exact div_le_div_of_nonneg_right hsq (abs_nonneg _)
    exact (abs_sub _ _).trans (by simpa using add_le_add_left hq 1)
  rw [bump, abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem BOUND_BETA_BUMP :
    ∃ c : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3), saturated V → Packing V →
      X ∈ mcellSet V → e ∈ criticalEdgeX V X → betaBump V e X ≤ c := by
  obtain ⟨c1, hc1⟩ := CRITICAL_EDGEX_BOUND
  let B := |0.005| * (1 + c1 ^ 2 / |(hplus - h0) ^ 2|)
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (by positivity)
  refine ⟨2 * B, fun V X e _ _ _ he => ?_⟩
  simp only [betaBump]; split_ifs with hcond
  · have h1 : |bump (radV e)| ≤ B := ABS_BUMP (radV e) c1 (hc1 V X e he)
    have h2 : |bump (radV (VX V X \ e))| ≤ B := ABS_BUMP (radV (VX V X \ e)) c1 (hc1 V X _
      hcond.2.2.2.1)
    linarith [le_abs_self (bump (radV e)), neg_le_abs (bump (radV (VX V X \ e)))]
  · linarith

end BumpP4

end Kepler.Text
end

/-! ### Section: `Measurability` -/
section
/-!
# Marchal-Cell Boundedness and Measurability (`URRPHBZ1`)
-/

namespace Kepler.Text

open Kepler.Geom Set

private theorem inter_rcone_ge_le_aux {a b p s : V3} {r : ℝ}
    (hab : ¬(a = b)) (hs : s = midpoint ℝ a b) (hr : 0 < r)
    (hpa : ¬(p = a)) (hpb : ¬(p = b)) (hinv : 1 / 2 ≤ r ^ 2)
    (hmem : p ∈ rconeGe a b r ∩ rconeGe b a r) :
    dist s p ≤ dist s a := by
  set v : V3 := b - a with hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  set A : ℝ := inner ℝ (p - a) v / ‖v‖
  set B : ℝ := ‖v‖ - A
  set hsq : ℝ := ‖p - a‖ ^ 2 - A ^ 2
  have hpa_in : inner ℝ (p - a) v = A * ‖v‖ := (div_mul_cancel₀ _ hnv.ne').symm
  have hpb_in : inner ℝ (p - b) (a - b) = B * ‖v‖ := by
    rw [show p - b = (p - a) - v by rw [hv]; abel, show a - b = -v by rw [hv]; abel,
        inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq, hpa_in]
    simp only [B]; ring
  have hA_ge : ‖p - a‖ * r ≤ A := by
    have h1 : dist p a * dist b a * r ≤ inner ℝ (p - a) v := by rw [inner_eq_dot]; exact hmem.1
    rw [dist_eq_norm, dist_eq_norm, hpa_in] at h1
    exact le_of_mul_le_mul_right (by linarith) hnv
  have hB_ge : ‖p - b‖ * r ≤ B := by
    have h2 : dist p b * dist a b * r ≤ inner ℝ (p - b) (a - b) := by rw [inner_eq_dot]; exact
      hmem.2
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev a b, hpb_in] at h2
    exact le_of_mul_le_mul_right (by linarith) hnv
  have hApos : 0 < A := lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpa)) hr) hA_ge
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpb)) hr) hB_ge
  have hpb_sq : ‖p - b‖ ^ 2 = B ^ 2 + hsq := by
    rw [show p - b = (p - a) - v by rw [hv]; abel, norm_sub_sq_real, hpa_in]; simp only [B, hsq];
      ring
  have hcone1 : r ^ 2 * (A ^ 2 + hsq) ≤ A ^ 2 := by
    have h1sq : (‖p - a‖ * r) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr.le)
      hA_ge 2
    have hpa2 : ‖p - a‖ ^ 2 = A ^ 2 + hsq := by simp only [hsq]; ring
    nlinarith only [h1sq, hpa2]
  have hcone2 : r ^ 2 * (B ^ 2 + hsq) ≤ B ^ 2 := by
    have h2sq : (‖p - b‖ * r) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr.le)
      hB_ge 2
    nlinarith only [h2sq, hpb_sq]
  have hsq_le_AB : hsq ≤ A * B := by
    have hsqA : hsq ≤ A ^ 2 := by nlinarith only [hcone1, hinv]
    have hsqB : hsq ≤ B ^ 2 := by nlinarith only [hcone2, hinv]
    rcases le_total A B with h | h <;> nlinarith only [h, hsqA, hsqB, hApos, hBpos]
  have hsa : s - a = (1 / 2 : ℝ) • v := by rw [hs, midpoint_sub_left, hv]; norm_num
  have hps_sq : ‖p - s‖ ^ 2 = hsq + ((A - B) / 2) ^ 2 := by
    rw [show p - s = (p - a) - (s - a) by abel, norm_sub_sq_real, hsa, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        real_inner_smul_right, hpa_in]
    simp only [B, hsq]; ring
  have hsa_sq : ‖a - s‖ ^ 2 = ((A + B) / 2) ^ 2 := by
    rw [norm_sub_rev, hsa, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [B]; ring
  have hsq_d : dist s p ^ 2 ≤ dist s a ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev s p, norm_sub_rev s a, hps_sq, hsa_sq]
    nlinarith only [hsq_le_AB]
  nlinarith only [hsq_d, dist_nonneg (x := s) (y := p), dist_nonneg (x := s) (y := a)]

private theorem hl_pair (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : ([u, v].toFinset : Set V3) = ({u, v} : Set V3) := by simp
  have hcc : circumcenter ({u, v} : Set V3) = midpoint ℝ u v := CIRCUMCENTER_2 u v
  have hexi : ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3), c = dist (circumcenter ({u, v} : Set V3)) w :=
    ⟨dist (midpoint ℝ u v) u, fun w hw => by
      rw [hcc]; rcases hw with rfl | rfl <;> simp⟩
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    Classical.epsilon_spec hexi u (Set.mem_insert u {v})
  change radV ([u, v].toFinset : Set V3) = _
  rw [hset, key, hcc]; simp; ring

theorem MCELL_2_PROPERTIES_lemma1 {V : Set V3} {ul : List V3} {p : V3}
    (_hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hp : p ∈ mcell2 V ul) :
    dist (midpoint ℝ (hdV ul) (hdV ul.tail)) p ≤ hl (truncateSimplex 1 ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
  have hT : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2
    u3).2.2
  have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [u0, u1, u2,
    u3] := by
    by_contra hc; rw [mcell2, ite_eq_right hc] at hp; exact hp
  have hcones : p ∈ rconeGe u0 u1 (hl [u0, u1] / Real.sqrt 2) ∩ rconeGe u1 u0 (hl [u0, u1] /
    Real.sqrt 2) := by
    rw [mcell2, ite_eq_left hcond, hT] at hp; exact hp.1
  change dist (midpoint ℝ u0 u1) p ≤ hl (truncateSimplex 1 [u0, u1, u2, u3])
  rw [hT]
  have hb1 : barV V 1 [u0, u1] := hT ▸ TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hbar (by omega)
  have hab : ¬(u0 = u1) := by
    rintro rfl; have := BARV_IMP_LENGTH_EQ_CARD V [u0, u0] 1 hpack hb1
    have : Nat.card ([u0, u0].toFinset : Set V3) = 1 := by simp
    omega
  have hhl : hl [u0, u1] = dist u0 u1 / 2 := hl_pair u0 u1
  have hmid : dist (midpoint ℝ u0 u1) u0 = hl [u0, u1] := by
    rw [hhl, dist_midpoint_left, Real.norm_ofNat]; ring
  by_cases hp0 : p = u0
  · subst hp0; exact hmid.le
  by_cases hp1 : p = u1
  · subst hp1; rw [dist_midpoint_right, hhl, Real.norm_ofNat]; linarith
  have hsub := BARV_SUBSET V 1 [u0, u1] hb1
  have hle2 : 2 ≤ dist u0 u1 := Packing.dist_ge_two hpack (hsub (by simp)) (hsub (by simp)) hab
  have hhl1 : 1 ≤ hl [u0, u1] := by rw [hhl]; linarith
  have hr : 0 < hl [u0, u1] / Real.sqrt 2 := div_pos (by linarith) (by positivity)
  have hinv : 1 / 2 ≤ (hl [u0, u1] / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith only [hhl1]
  exact hmid ▸ inter_rcone_ge_le_aux hab rfl hr hp0 hp1 hinv hcones

private theorem rogers_isCompact (V : Set V3) (ul : List V3) : IsCompact (rogers V ul) :=
  (Set.Finite.image _ (Set.finite_Iio ul.length)).isCompact_convexHull (𝕜 := ℝ)

private theorem mcell_ge_four (V : Set V3) (ul : List V3) {k : ℕ} (hk : 4 ≤ k) :
    mcell k V ul = mcell4 V ul := by
  simp only [mcell, ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega),
    ite_eq_right (show k ≠ 2 by omega), ite_eq_right (show k ≠ 3 by omega)]

theorem BOUNDED_MCELL (V : Set V3) (ul : List V3) (k : ℕ)
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul) :
    Bornology.IsBounded (mcell k V ul) := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact (rogers_isCompact V ul).isBounded.subset fun _ hx => hx.1
    · change Bornology.IsBounded (mcell1 V ul); rw [mcell1]
      split_ifs
      · exact (rogers_isCompact V ul).isBounded.subset fun _ hx => hx.1.1
      · exact Bornology.isBounded_empty
    · refine (Metric.isBounded_ball (x := midpoint ℝ (hdV ul) (hdV ul.tail))
        (r := hl (truncateSimplex 1 ul) + 1)).subset fun x hx => ?_
      rw [Metric.mem_ball, dist_comm x]
      exact lt_add_of_le_of_pos (MCELL_2_PROPERTIES_lemma1 hsat hpack hbar hx) one_pos
    · change Bornology.IsBounded (mcell3 V ul); rw [mcell3]
      split_ifs
      · exact (((truncateSimplex 2 ul).toFinset.finite_toSet).union (Set.finite_singleton
        _)).isCompact_convexHull (𝕜 := ℝ) |>.isBounded
      · exact Bornology.isBounded_empty
  · rw [mcell_ge_four V ul hk, mcell4]
    split_ifs
    · exact ul.toFinset.finite_toSet.isCompact_convexHull (𝕜 := ℝ) |>.isBounded
    · exact Bornology.isBounded_empty

private theorem continuous_rcone (v w : V3) (a : ℝ) :
    Continuous fun x : V3 => (x - v) ⬝ᵥ (w - v) - dist x v * dist w v * a := by
  have hdot : Continuous fun x : V3 => (x - v) ⬝ᵥ (w - v) := by
    have h : Continuous fun x : V3 => inner ℝ (x - v) (w - v) :=
      (continuous_id.sub continuous_const).inner continuous_const
    exact (show (fun x : V3 => inner ℝ (x - v) (w - v)) = fun x : V3 => (x - v) ⬝ᵥ (w - v) from
      funext fun x => inner_eq_dot (x - v) (w - v)) ▸ h
  exact hdot.sub (((continuous_id.dist continuous_const).mul continuous_const).mul continuous_const)

private theorem measurableSet_rconeGe (v w : V3) (a : ℝ) : MeasurableSet (rconeGe v w a) := by
  have hset : rconeGe v w a = (fun x : V3 => (x - v) ⬝ᵥ (w - v) - dist x v * dist w v * a) ⁻¹'
    Set.Ici 0 := by
    ext x; simp only [rconeGe, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, sub_nonneg]
  exact hset ▸ isClosed_Ici.preimage (continuous_rcone v w a) |>.measurableSet

private theorem measurableSet_rconeGt (v w : V3) (a : ℝ) : MeasurableSet (rconeGt v w a) := by
  have hset : rconeGt v w a = (fun x : V3 => (x - v) ⬝ᵥ (w - v) - dist x v * dist w v * a) ⁻¹'
    Set.Ioi 0 := by
    ext x; simp only [rconeGt, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, sub_pos]
  exact hset ▸ isOpen_Ioi.preimage (continuous_rcone v w a) |>.measurableSet

private theorem measurableSet_affGe_finite {s t : Set V3}
    (hs : s.Finite) (ht : t.Finite) : MeasurableSet (affGe s t) := by
  classical
  let S : Finset V3 := (hs.union ht).toFinset
  have hS : (S : Set V3) = s ∪ t := by ext; simp [S]
  let φ : (S → ℝ) → V3 := fun g => ∑ w : S, g w • (w : V3)
  let K : ℕ → Set (S → ℝ) := fun n =>
    Set.univ.pi (fun w : S => if (w : V3) ∈ t then Set.Icc (0 : ℝ) n else Set.Icc (-(n : ℝ)) n) ∩
      {g | ∑ w, g w = 1}
  have hEq : affGe s t = ⋃ n : ℕ, φ '' K n := by
    ext v; constructor
    · rintro ⟨f, hfin, rfl, hpos, hsum⟩
      have hEqS : hfin.toFinset = S := by ext x; simp [S]
      let g : S → ℝ := fun w => f w
      let n : ℕ := Finset.univ.sup fun w : S => ⌈|g w|⌉₊
      refine Set.mem_iUnion.mpr ⟨n, g, ⟨fun w _ => ?_, ?_⟩, ?_⟩
      · have hb : |g w| ≤ n :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.le_sup (f := fun w : S => ⌈|g w|⌉₊)
            (Finset.mem_univ w)))
        dsimp only; split_ifs with hwt
        · exact ⟨hpos w hwt, (le_abs_self _).trans hb⟩
        · exact abs_le.mp hb
      · change ∑ w : S, f w = 1
        rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach S f, ← hEqS]; exact hsum
      · change ∑ w : S, f w • (w : V3) = ∑ x ∈ hfin.toFinset, f x • x
        rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach S (fun x => f x • x), hEqS]
    · rintro ⟨_, ⟨n, rfl⟩, g, ⟨hKn, hsum⟩, rfl⟩
      have hfin : (s ∪ t).Finite := hs.union ht
      have hEqS : hfin.toFinset = S := by ext x; simp [S]
      refine ⟨fun z => if hz : z ∈ S then g ⟨z, hz⟩ else 0, hfin, ?_, ?_, ?_⟩
      · rw [hEqS, ← Finset.sum_attach S, ← Finset.sum_coe_sort_eq_attach]
        exact Finset.sum_congr rfl fun w _ => by simp [w.property]
      · intro z hzt
        have hzS : z ∈ S := by rw [← Finset.mem_coe, hS]; exact Or.inr hzt
        have := hKn ⟨z, hzS⟩ trivial
        simp only [dite_eq_left hzS, ite_eq_left hzt] at this ⊢; exact this.1
      · rw [hEqS, ← Finset.sum_attach S, ← Finset.sum_coe_sort_eq_attach]
        simpa [Finset.sum_congr rfl fun (w : S) _ => dite_eq_left w.property] using hsum
  rw [hEq]
  refine MeasurableSet.iUnion fun n => ?_
  have hKcomp : IsCompact (K n) :=
    (isCompact_univ_pi fun w => by split_ifs <;> exact isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const)
  exact (hKcomp.image (continuous_finsetSum _ fun w _ => (continuous_apply w).smul
    continuous_const)).measurableSet

theorem MEASURABLE_MCELL (V : Set V3) (ul : List V3) (k : ℕ)
    (_hsat : saturated V) (_hpack : Packing V) (_hbar : barV V 3 ul) :
    MeasurableSet (mcell k V ul) := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact (rogers_isCompact V ul).measurableSet.diff Metric.isOpen_ball.measurableSet
    · change MeasurableSet (mcell1 V ul); rw [mcell1]
      split_ifs
      · exact ((rogers_isCompact V ul).measurableSet.inter
        Metric.isClosed_closedBall.measurableSet).diff
          (measurableSet_rconeGt _ _ _)
      · exact MeasurableSet.empty
    · change MeasurableSet (mcell2 V ul); rw [mcell2]
      split_ifs
      · exact ((measurableSet_rconeGe _ _ _).inter (measurableSet_rconeGe _ _ _)).inter
          (measurableSet_affGe_finite (by simp) (by simp))
      · exact MeasurableSet.empty
    · change MeasurableSet (mcell3 V ul); rw [mcell3]
      split_ifs
      · exact (((truncateSimplex 2 ul).toFinset.finite_toSet).union (Set.finite_singleton
        _)).isCompact_convexHull (𝕜 := ℝ) |>.measurableSet
      · exact MeasurableSet.empty
  · rw [mcell_ge_four V ul hk, mcell4]
    split_ifs
    · exact ul.toFinset.finite_toSet.isCompact_convexHull (𝕜 := ℝ) |>.measurableSet
    · exact MeasurableSet.empty

theorem URRPHBZ1 (V : Set V3) (ul : List V3) (k : ℕ) (hsat : saturated V)
    (hpack : Packing V) (hbar : barV V 3 ul) : MeasurableSet (mcell k V ul) :=
  MEASURABLE_MCELL V ul k hsat hpack hbar

end Kepler.Text
end
