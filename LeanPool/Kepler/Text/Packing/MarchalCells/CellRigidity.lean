/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: PolytopeEdges, CellClearance, AnnulusBoundary, CellRigidity
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Nodup
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Polytope Edges (`EXPAND_EDGE_POLYTOPE`)

This module proves Flyspeck `EXPAND_EDGE_POLYTOPE` (`polyhedron.hl:1893`):
every 1-dimensional face of a polytope in `ℝ³` is a closed line segment.
-/

@[expose] public section

/-! ### Section: `PolytopeEdges` -/
section
namespace Kepler.Text

open Kepler.Geom

private theorem vectorSpan_pair_p7 (a b : V3) :
    vectorSpan ℝ {a, b} = ℝ ∙ (b - a) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    intro z hz
    rw [Set.mem_vsub] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [vsub_self]; exact Submodule.zero_mem _
    · refine Submodule.mem_span_singleton.2 ⟨-1, ?_⟩
      rw [neg_one_smul, vsub_eq_sub]; module
    · refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
      rw [one_smul, vsub_eq_sub]
    · rw [vsub_self]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz; subst hz
    have h := vsub_rev_mem_vectorSpan_pair ℝ a b
    rw [vsub_eq_sub] at h; exact SetLike.mem_coe.2 h

private theorem mem_affineSpan_pair_p7 {a b x : V3} :
    x ∈ (affineSpan ℝ {a, b} : Set V3) ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  constructor
  · intro hx
    have ha : a ∈ (affineSpan ℝ {a, b} : Set V3) :=
      subset_affineSpan ℝ {a, b} (Set.mem_insert a {b})
    have hxa : (x - a) + a ∈ (affineSpan ℝ {a, b} : Set V3) := by
      rw [show (x - a) + a = x from by abel]; exact hx
    have hx2 : x - a ∈ (affineSpan ℝ {a, b}).direction :=
      (AffineSubspace.vadd_mem_iff_mem_direction (v := x - a) (p := a) ha).1 hxa
    rw [direction_affineSpan, vectorSpan_pair_p7] at hx2
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hx2
    refine ⟨t, ?_⟩
    rw [show x = (x - a) + a from by abel, ht]; abel
  · rintro ⟨t, rfl⟩
    have ha : a ∈ (affineSpan ℝ {a, b} : Set V3) :=
      subset_affineSpan ℝ {a, b} (Set.mem_insert a {b})
    have h2 : t • (b - a) ∈ (affineSpan ℝ {a, b}).direction := by
      rw [direction_affineSpan, vectorSpan_pair_p7]
      exact Submodule.mem_span_singleton.2 ⟨t, rfl⟩
    have hmem : t • (b - a) + a ∈ (affineSpan ℝ {a, b} : Set V3) :=
      (AffineSubspace.vadd_mem_iff_mem_direction (v := t • (b - a)) (p := a) ha).2 h2
    rwa [add_comm] at hmem

private theorem image_Icc_eq_segment_p7 (a e : V3) {t1 t2 : ℝ} (hle : t1 ≤ t2) :
    (fun t : ℝ => a + t • e) '' Set.Icc t1 t2 =
      segment ℝ (a + t1 • e) (a + t2 • e) := by
  rw [segment_eq_image_lineMap]
  refine Set.ext fun x => ?_
  by_cases h12 : t1 = t2
  · subst h12
    rw [Set.Icc_self, Set.image_singleton]
    constructor
    · intro hx
      refine ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [AffineMap.lineMap_same_apply]; exact hx.symm
    · intro hx
      obtain ⟨lam, -, hlx⟩ := hx
      rw [AffineMap.lineMap_same_apply] at hlx
      rw [Set.mem_singleton_iff.2 hlx.symm]; exact Set.mem_singleton _
  · have hpos : 0 < t2 - t1 := sub_pos.mpr (lt_of_le_of_ne hle h12)
    have hlamIcc : ∀ t ∈ Set.Icc t1 t2, (t - t1) / (t2 - t1) ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ⟨ht1, ht2⟩
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have hlammul : ∀ t : ℝ, (t - t1) / (t2 - t1) * (t2 - t1) = t - t1 :=
      fun t => by field_simp
    have hsub2 : a + t2 • e - (a + t1 • e) = (t2 - t1) • e := by module
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t - t1) / (t2 - t1), hlamIcc t ht, ?_⟩
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hsub2, smul_smul, hlammul t]; module
    · rintro ⟨lam, hlamI, rfl⟩
      refine ⟨t1 + lam * (t2 - t1),
        ⟨by nlinarith [(Set.mem_Icc.mp hlamI).1, hle],
         by nlinarith [(Set.mem_Icc.mp hlamI).2, hle]⟩, ?_⟩
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hsub2, smul_smul]; module

private theorem compact_convex_subset_line {s : Set V3} (hcomp : IsCompact s)
    (hconv : Convex ℝ s) (hne : s.Nonempty) {a b : V3} (hab : a ≠ b)
    (hsub : s ⊆ affineSpan ℝ {a, b}) : ∃ c d, s = segment ℝ c d := by
  classical
  set e : V3 := b - a
  set F : ℝ → V3 := fun t => a + t • e
  have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hFcont : Continuous F := by fun_prop
  set T : Set ℝ := F ⁻¹' s
  have hpre : ∀ x ∈ s, ∃ t : ℝ, F t = x ∧ t ∈ T := by
    intro x hx
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_p7.1 (hsub hx)
    refine ⟨t, ht.symm, ?_⟩
    change a + t • (b - a) ∈ s
    rwa [← ht]
  have hsFT : s = F '' T := Set.ext fun x =>
    ⟨fun hx => let ⟨t, ht1, ht2⟩ := hpre x hx; ⟨t, ht2, ht1⟩, fun ⟨_, ht, hfx⟩ => hfx ▸ ht⟩
  have hTne : T.Nonempty := let ⟨x, hx⟩ := hne; let ⟨t, _, ht2⟩ := hpre x hx; ⟨t, ht2⟩
  have hTconv : Convex ℝ T := by
    intro u hu v hv α β hα hβ hab'
    change F (α * u + β * v) ∈ s
    have key : α • F u + β • F v = F (α * u + β * v) := by
      simp only [F, smul_add, smul_smul, add_assoc, add_left_comm, ← add_smul]
      rw [← add_assoc, ← add_smul, hab', one_smul]
    rw [← key]; exact hconv hu hv hα hβ hab'
  have hTclosed : IsClosed T := hcomp.isClosed.preimage hFcont
  have hTbd : Bornology.IsBounded T := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : V3)).mp hcomp.isBounded
    rw [Metric.isBounded_iff_subset_ball (0 : ℝ)]
    refine ⟨(R + ‖a‖) / ‖e‖ + 1, fun t ht => ?_⟩
    have h1 : ‖F t‖ < R := by
      have h1' := Metric.mem_ball.1 (hR ht); rwa [dist_zero_right] at h1'
    have hpos' : 0 < ‖e‖ := norm_pos_iff.mpr he0
    have h2 : ‖F t - a‖ ≤ ‖F t‖ + ‖a‖ := norm_sub_le _ _
    have h3 : ‖F t - a‖ = |t| * ‖e‖ := by
      simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have h6 : |t| ≤ (R + ‖a‖) / ‖e‖ := (le_div_iff₀ hpos').2 (by linarith)
    linarith
  have hTcomp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hTclosed hTbd
  obtain ⟨t1, h1T, h1min⟩ := hTcomp.exists_isMinOn hTne continuousOn_id
  obtain ⟨t2, h2T, h2max⟩ := hTcomp.exists_isMaxOn hTne continuousOn_id
  have hle : t1 ≤ t2 := h1min h2T
  have hTeq : T = Set.Icc t1 t2 := Set.ext fun t =>
    ⟨fun ht => ⟨h1min ht, h2max ht⟩, fun ht => by
      rw [← segment_eq_Icc hle, segment_eq_image_lineMap] at ht
      obtain ⟨lam, hlamI, rfl⟩ := ht; exact hTconv.lineMap_mem h1T h2T hlamI⟩
  exact ⟨F t1, F t2, by rw [hsFT, hTeq, image_Icc_eq_segment_p7 a e hle]⟩

/-- HOL `EXPAND_EDGE_POLYTOPE` (`polyhedron.hl:1893`): every 1-dimensional face
of a polytope is a closed segment. -/
theorem EXPAND_EDGE_POLYTOPE {f p : Set V3}
    (hp : ∃ t : Set V3, t.Finite ∧ p = convexHull ℝ t)
    (hf : FaceOf f p) (hdim : affDim f = 1) :
    ∃ a b : V3, f = segment ℝ a b := by
  classical
  obtain ⟨t, htfin, hpt⟩ := hp
  have hfconv : Convex ℝ f := hf.2.1
  have hpconv : Convex ℝ p := by rw [hpt]; exact convex_convexHull ℝ t
  have hpcomp : IsCompact p := by rw [hpt]; exact htfin.isCompact_convexHull ℝ
  have hfne : f ≠ ∅ := by
    intro h; rw [h, affDim_empty] at hdim; omega
  have hfvr : Module.finrank ℝ (vectorSpan ℝ f) = 1 := by
    rw [affDim_ne_empty hfne] at hdim; exact_mod_cast hdim
  have hnebot : vectorSpan ℝ f ≠ ⊥ := fun h => by rw [h, finrank_bot] at hfvr; omega
  obtain ⟨d, hd, hd0⟩ : ∃ d : V3, d ∈ vectorSpan ℝ f ∧ d ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hnebot ((Submodule.eq_bot_iff _).2 hcon)
  have hspan : (ℝ ∙ d : Submodule ℝ V3) = vectorSpan ℝ f :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd))
      (by rw [finrank_span_singleton hd0, hfvr])
  have haffclosed : IsClosed (affineSpan ℝ f : Set V3) :=
    AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ f)
  have hfclosed : IsClosed f := by
    have hfeq : f = (affineSpan ℝ f : Set V3) ∩ p := Set.ext fun x =>
      ⟨fun hx => ⟨subset_affineSpan ℝ f hx, hf.1 hx⟩,
       fun ⟨hxaff, hxp⟩ => faceOf_eq_affineInter hpconv hf ⟨hxaff, hxp⟩⟩
    rw [hfeq]; exact haffclosed.inter hpcomp.isClosed
  have hfcomp : IsCompact f :=
    Metric.isCompact_of_isClosed_isBounded hfclosed (hpcomp.isBounded.subset hf.1)
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hfne
  have hab : a ≠ a + d := fun h => hd0 (by
    have h3 := congrArg (fun z : V3 => z - a) h
    rw [sub_self, add_sub_cancel_left] at h3; exact h3.symm)
  have hsubline : f ⊆ affineSpan ℝ {a, a + d} := by
    intro x hx
    have hxv : x - a ∈ vectorSpan ℝ f := vsub_mem_vectorSpan ℝ hx ha
    rw [← hspan] at hxv
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hxv
    rw [mem_affineSpan_pair_p7]
    exact ⟨s, by rw [show (a + d) - a = d from by rw [add_sub_cancel_left], hs]; abel⟩
  exact compact_convex_subset_line hfcomp hfconv
    (Set.nonempty_iff_ne_empty.mpr hfne) hab hsubline

end Kepler.Text
end

/-! ### Section: `CellClearance` -/
section
/-!
# Marchal-Cell Clearance and Positive-Measure Uniqueness (`URRPHBZ3`, `AJRIPQN`)
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## URRPHBZ3 -/

theorem URRPHBZ3 {V : Set V3} {ul : List V3} {k : ℕ} {v : V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hnull : ¬nullSet (mcell k V ul)) (hv : v ∈ V \ VX V (mcell k V ul)) :
    ∃ t : ℝ, t > 0 ∧ ∀ p ∈ mcell k V ul, t < dist p v := by
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell k V ul = mcell p.1 V p.2 :=
    if hk : k < 4 then ⟨(k, ul), by omega, hbar, rfl⟩
    else ⟨(4, ul), le_rfl, hbar, (MCELL_EXPLICIT k V ul).2.2.2.2 (by omega)⟩
  have hspec : (cellParams V (mcell k V ul)).1 ≤ 4 ∧ barV V 3 (cellParams V (mcell k V ul)).2 ∧
      mcell k V ul = mcell (cellParams V (mcell k V ul)).1 V (cellParams V (mcell k V ul)).2 :=
    Classical.epsilon_spec hex
  set N := cellParams V (mcell k V ul) with hN
  obtain ⟨h4, hbar', hX'⟩ := hspec
  have hne : mcell N.1 V N.2 ≠ ∅ := fun hc => hnull (by change volume _ = 0; rw [hX', hc,
    measure_empty])
  have hhdt : VX V (mcell k V ul) = V ∩ mcell k V ul := by
    simp only [VX, ite_eq_right hnull, ← hN]
    rw [hX']
    rcases Nat.eq_zero_or_pos N.1 with h0 | h0
    · rw [ite_eq_left h0, h0, LEPJBDJ_0 V N.2 hsat hpack hbar']
    · rw [ite_eq_right (by omega : N.1 ≠ 0), LEPJBDJ V N.2 N.1 hsat hpack hbar' (by omega) h4 hne]
  have hvX : v ∉ mcell k V ul := fun hc => hv.2 (hhdt ▸ ⟨hv.1, hc⟩)
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 (CLOSED_MCELL V ul hsat hpack hbar k).isOpen_compl v
    hvX
  exact ⟨e / 2, by linarith, fun p hp => by
    have hge : e ≤ dist p v := le_of_not_gt fun hcon => hsub (Metric.mem_ball.2 hcon) hp
    linarith⟩

/-! ## AJRIPQN helpers -/

private theorem volPosLtAffDim3 (S : Set V3) (hv : 0 < volume S) : affDim S = 3 := by
  have hne : S ≠ ∅ := fun h => by rw [h, measure_empty] at hv; exact hv.false
  have hV3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 3 := by
    simpa [hV3] using Submodule.finrank_le (vectorSpan ℝ S)
  have hge : 3 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    by_contra hlt
    have htop : (affineSpan ℝ S : AffineSubspace ℝ V3) ≠ ⊤ := fun hE => by
      have hvs := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE
      rw [hvs, finrank_top, hV3] at hlt; omega
    have h0 := measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace volume _
      htop)
    rw [h0] at hv; exact hv.false
  rw [affDim_ne_empty hne]; exact_mod_cast le_antisymm hle hge

private theorem finite_quad_lists {s : Set V3} (hs : s.Finite) :
    {y : List V3 | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]}.Finite :=
  ((hs.prod (hs.prod (hs.prod hs))).image fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1,
    q.2.2.2]).subset
    fun _ ⟨u0, h0, u1, h1, u2, h2, u3, h3, heq⟩ => ⟨(u0, u1, u2, u3), ⟨h0, h1, h2, h3⟩, heq.symm⟩

private theorem pick_pos {X : Set V3} {fam : Set (Set V3)}
    (hcover : X ⊆ ⋃₀ fam) (hfin : fam.Finite) (hpos : 0 < volume X) :
    ∃ T ∈ fam, 0 < volume T := by
  by_contra hcon; push Not at hcon
  have h0 : volume (⋃₀ fam) = 0 :=
    (measure_sUnion_null_iff hfin.countable).2 fun T hT => le_antisymm (hcon T hT) zero_le
  exact hpos.ne' (measure_mono_null hcover h0)

private theorem coplanar_null {s : Set V3} (hcop : Coplanar s) : volume s = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := fun htop => by
    have hle : vectorSpan ℝ ({u, v, w} : Set V3) ≤ Submodule.span ℝ (({v - u, w - u} : Finset V3) :
      Set V3) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : u ∈ ({u, v, w} : Set V3)),
        Submodule.span_le]
      rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    have hfr := (Submodule.finrank_mono hle).trans (finrank_span_finset_le_card (R := ℝ) ({v - u, w
      - u} : Finset V3))
    have hcard : ({v - u, w - u} : Finset V3).card ≤ 2 := (Finset.card_insert_le _ _).trans (by
      simp)
    have htop' := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 htop
    rw [htop', finrank_top, finrank_euclideanSpace_fin] at hfr
    omega
  exact measure_mono_null hsp (Measure.addHaar_affineSubspace volume _ hne)

private theorem barV_entries_dist_le_four {V : Set V3} {u0 u1 u2 u3 : V3}
    (hs : saturated V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    ∀ z ∈ ([u0, u1, u2, u3].toFinset : Set V3), dist z u0 ≤ 4 := by
  have hom := OMEGA_LIST_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 hbar
  obtain ⟨y, hyV, hyd⟩ := hs (omegaList V [u0, u1, u2, u3])
  have hlt2 : ∀ w ∈ ([u0, u1, u2, u3].toFinset : Set V3), dist (omegaList V [u0, u1, u2, u3]) w < 2
    := fun w hw => by
    have hcl : omegaList V [u0, u1, u2, u3] ∈ voronoiClosed V w :=
      Set.mem_sInter.1 hom _ ⟨w, hw, rfl⟩
    linarith [hcl y hyV]
  intro z hz
  have h1 := hlt2 z hz; rw [dist_comm] at h1
  linarith [dist_triangle z (omegaList V [u0, u1, u2, u3]) u0, hlt2 u0 (by simp)]

/-! ## AJRIPQN -/

theorem AJRIPQN (V : Set V3) (ul vl : List V3) (i j : ℕ)
    (hs : saturated V) (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ)) (hj : j ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hvol : ¬nullSet (mcell i V ul ∩ mcell j V vl)) :
    i = j ∧ mcell i V ul = mcell j V vl := by
  have hi4 : i ≤ 4 := by simp at hi; omega
  have hj4 : j ≤ 4 := by simp at hj; omega
  have hvolpos : 0 < volume (mcell i V ul ∩ mcell j V vl) :=
    pos_iff_ne_zero.2 fun h0 => hvol h0
  -- Stage 1: pigeonhole over Voronoi cells
  obtain ⟨a, haS⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V3)).1
    ((BOUNDED_MCELL V ul i hs hp hb1).subset inter_subset_left)
  let I1 := {v : V3 | v ∈ V ∧ (voronoiClosed V v ∩ (mcell i V ul ∩ mcell j V vl)).Nonempty}
  have hI1fin : I1.Finite := (KIUMVTC 0 (a + 2) V hp).subset fun z ⟨hzV, x, hxV, hxS⟩ =>
    ⟨hzV, Metric.mem_ball.2 <| by
      have h1 := Metric.mem_closedBall.1 (haS hxS)
      have h2 := Metric.mem_ball.1 (VORONOI_BALL2 V z hs hxV); rw [dist_comm] at h2
      linarith [dist_triangle z x 0]⟩
  obtain ⟨_, ⟨v, hvI1, rfl⟩, hS1pos⟩ := pick_pos (X := mcell i V ul ∩ mcell j V vl)
    (fam := (fun v => voronoiClosed V v ∩ (mcell i V ul ∩ mcell j V vl)) '' I1)
    (fun x hx => by obtain ⟨v, hvV, hvx⟩ := TIWWFYQ V x hp hs; exact ⟨_, ⟨v, ⟨hvV, x, hvx, hx⟩,
      rfl⟩, hvx, hx⟩)
    (hI1fin.image _) hvolpos
  set S1 := voronoiClosed V v ∩ (mcell i V ul ∩ mcell j V vl)
  -- Stage 2: pigeonhole over Rogers simplices rooted at v
  have hB4fin : {z : V3 | z ∈ V ∧ dist z v ≤ 4}.Finite :=
    (KIUMVTC v 5 V hp).subset fun z ⟨hzV, hdz⟩ => ⟨hzV, Metric.mem_ball.2 (by linarith)⟩
  let I2 := {wl : List V3 | barV V 3 wl ∧ truncateSimplex 0 wl = [v] ∧ (rogers V wl ∩ S1).Nonempty}
  have hI2fin : I2.Finite := (finite_quad_lists hB4fin).subset fun wl ⟨hbar, htr, _⟩ => by
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V wl hbar
    have hu0 : u0 = v := by rw [(TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2] at htr; simpa using
      htr
    have hV := BARV_SUBSET V 3 [u0, u1, u2, u3] hbar
    have hbd := barV_entries_dist_le_four hs hbar
    exact ⟨u0, ⟨hV (by simp), hu0 ▸ hbd u0 (by simp)⟩,
      u1, ⟨hV (by simp), hu0 ▸ hbd u1 (by simp)⟩,
      u2, ⟨hV (by simp), hu0 ▸ hbd u2 (by simp)⟩,
      u3, ⟨hV (by simp), hu0 ▸ hbd u3 (by simp)⟩, rfl⟩
  obtain ⟨_, ⟨wl, ⟨hbarw, _, _⟩, rfl⟩, hS2pos⟩ := pick_pos (X := S1)
    (fam := (fun wl => rogers V wl ∩ S1) '' I2)
    (fun x hx => by
      obtain ⟨w, hbw, hxR, htr⟩ := (GLTVHUM_concl V v x ⟨hp, hs⟩ hvI1.1).1 hx.1
      exact ⟨_, ⟨w, ⟨hbw, htr, x, hxR, hx⟩, rfl⟩, hxR, hx⟩)
    (hI2fin.image _) hS1pos
  set S2 := rogers V wl ∩ S1
  -- Stage 3: trim away other Rogers simplices
  obtain ⟨w0, w1, w2, w3, hwl⟩ := BARV_3_EXPLICIT V wl hbarw
  have hB12fin : {z : V3 | z ∈ V ∧ dist z w0 ≤ 12}.Finite :=
    (KIUMVTC w0 15 V hp).subset fun z ⟨hzV, hdz⟩ => ⟨hzV, Metric.mem_ball.2 (by linarith)⟩
  let I3 := {kl : List V3 | barV V 3 kl ∧ (rogers V kl ∩ S2).Nonempty}
  have hI3fin : I3.Finite := (finite_quad_lists hB12fin).subset fun kl ⟨hbarK, p, hpK, hpS2⟩ => by
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V kl hbarK
    have hVK := BARV_SUBSET V 3 [u0, u1, u2, u3] hbarK
    have hVW := BARV_SUBSET V 3 wl hbarw
    have hpKu0 : p ∈ voronoiClosed V u0 :=
      (GLTVHUM_concl V u0 p ⟨hp, hs⟩ (hVK (by simp))).2
        ⟨[u0, u1, u2, u3], hbarK, hpK, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
    have hpW0 : p ∈ voronoiClosed V w0 :=
      (GLTVHUM_concl V w0 p ⟨hp, hs⟩ (hVW (by simp [hwl]))).2
        ⟨wl, hbarw, hpS2.1, hwl ▸ (TRUNCATE_SIMPLEX_EXPLICIT_0 w0 w1 w2 w3).2.2.2⟩
    obtain ⟨yp, hypV, hypd⟩ := hs p
    have hd4 := barV_entries_dist_le_four hs hbarK
    have h12 : ∀ z ∈ ([u0, u1, u2, u3].toFinset : Set V3), dist z w0 ≤ 12 := fun z hz => by
      have hdu0p : dist u0 p < 2 := by rw [dist_comm]; linarith [hpKu0 yp hypV]
      have hdpw0 : dist p w0 < 2 := by linarith [hpW0 yp hypV]
      linarith [hd4 z hz, dist_triangle z u0 w0, dist_triangle u0 p w0]
    exact ⟨u0, ⟨hVK (by simp), h12 u0 (by simp)⟩,
      u1, ⟨hVK (by simp), h12 u1 (by simp)⟩,
      u2, ⟨hVK (by simp), h12 u2 (by simp)⟩,
      u3, ⟨hVK (by simp), h12 u3 (by simp)⟩, rfl⟩
  let bad := (fun kl => rogers V kl ∩ rogers V wl) '' (I3 \ {zl | rogers V zl = rogers V wl})
  have hbad0 : volume (⋃₀ bad) = 0 :=
    (measure_sUnion_null_iff ((hI3fin.sdiff.image _).countable)).2 <| by
      rintro _ ⟨kl, ⟨hkl, hne⟩, rfl⟩
      exact coplanar_null (DUUNHOR_concl V kl wl hp hs hkl.1 hbarw hne)
  set S3 := S2 \ ⋃₀ bad
  have hS3pos : 0 < volume S3 := by rwa [measure_sdiff_null hbad0]
  have hS3disj : ∀ kl, barV V 3 kl → rogers V kl ≠ rogers V wl → S3 ∩ rogers V kl = ∅ := fun kl hbk
    hne =>
    Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨hxS2, hxnot⟩, hxK⟩ =>
      hxnot ⟨_, ⟨kl, ⟨⟨hbk, x, hxK, hxS2⟩, hne⟩, rfl⟩, hxK, hxS2.1⟩
  -- Stage 4: pigeonhole over the 5 Marchal cells of wl
  let I4 := {k : ℕ | k ≤ 4 ∧ (mcell k V wl ∩ S3).Nonempty}
  obtain ⟨_, ⟨k, ⟨hk4, _⟩, rfl⟩, hS4pos⟩ := pick_pos (X := S3)
    (fam := (fun k => mcell k V wl ∩ S3) '' I4)
    (fun x hx => by
      obtain ⟨m, hm4, hxm⟩ := SLTSTLO1 V wl x hs hp hbarw hx.1.1
      exact ⟨_, ⟨m, ⟨hm4, x, hxm, hx⟩, rfl⟩, hxm, hx⟩)
    (((Set.finite_le_nat 4).subset fun (_ : ℕ) (h : _ ∈ I4) => h.1).image _) hS3pos
  set S4 := mcell k V wl ∩ S3
  -- Stage 5: remove SLTSTLO2 null set and pick witness x₀
  obtain ⟨Z, hZ⟩ := SLTSTLO2 V wl
  have hZ0 : volume Z = 0 := (hZ 0 hs hp hbarw).1
  set S5 := S4 \ Z
  have hS5pos : 0 < volume S5 := by rwa [measure_sdiff_null hZ0]
  obtain ⟨x₀, hx₀⟩ : S5.Nonempty := Set.nonempty_iff_ne_empty.2 fun hE => by
    rw [hE, measure_empty] at hS5pos; exact hS5pos.false
  have hdim : affDim (rogers V wl) = 3 :=
    volPosLtAffDim3 (rogers V wl) (lt_of_lt_of_le hS5pos (measure_mono fun _ h => h.1.2.1.1))
  -- Symmetric cell-matching lemma for both (ul, i) and (vl, j)
  have hmatch : ∀ (w : List V3) (m : ℕ), barV V 3 w → m ≤ 4 → x₀ ∈ mcell m V w →
      m = k ∧ mcell m V w = mcell k V wl := fun w m hbw hm4 hx₀m => by
    have hm_in : m ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by simp; omega
    obtain ⟨_, ⟨p, ⟨hpIcc, hpfix⟩, rfl⟩, hx₀R⟩ :=
      Set.mem_sUnion.1 (QZKSYKG2 hs hp hbw hm_in hx₀m)
    have hnem : mcell m V w ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨x₀, hx₀m⟩
    have hbarp : barV V 3 (leftActionList p w) := QZKSYKG1 hs hp hbw hm_in hnem hpIcc hpfix rfl
    have hReq : rogers V (leftActionList p w) = rogers V wl := by
      by_contra hneq
      exact Set.notMem_empty x₀ (hS3disj _ hbarp hneq ▸ ⟨hx₀.1.2, hx₀R⟩)
    have hRV : mcell m V (leftActionList p w) = mcell m V w := RVFXZBU_p14 hm_in hs hp hbw hpIcc
      hpfix
    have hDD : mcell m V (leftActionList p w) = mcell m V wl :=
      DDZUPHJ V _ wl m hs hp hm4 hbarp hbarw hReq (hReq ▸ hdim) (hRV ▸ hnem)
    have hcell : mcell m V w = mcell m V wl := hRV.symm.trans hDD
    obtain ⟨i', hi'⟩ := (hZ x₀ hs hp hbarw).2 ⟨hx₀.1.2.1.1, hx₀.2⟩
    have hmk : m = k := (hi'.2 m ⟨hm4, hcell ▸ hx₀m⟩).trans (hi'.2 k ⟨hk4, hx₀.1.1⟩).symm
    exact ⟨hmk, hmk ▸ hcell⟩
  have ⟨hik, hci⟩ := hmatch ul i hb1 hi4 hx₀.1.2.1.2.2.1
  have ⟨hjk, hcj⟩ := hmatch vl j hb2 hj4 hx₀.1.2.1.2.2.2
  exact ⟨hik.trans hjk.symm, hci.trans hcj.symm⟩

end Kepler.Text
end

/-! ### Section: `AnnulusBoundary` -/
section
/-!
# Marchal Cells: Annulus Boundary Counting and Ball Bounds

Flyspeck source: `packing/marchal3.hl` (lines 47–1167).
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Support kit and chapter definitions -/

/-- Integer lattice points strictly within an open Euclidean ball. -/
def intBall (c : V3) (r : ℝ) : Set V3 :=
  {x : V3 | (∀ i : Fin 3, ∃ n : ℤ, (x i : ℝ) = (n : ℝ)) ∧ x ∈ Metric.ball c r}

/-- Intersection of a closed ball with the open cone sharing its center. -/
noncomputable def conicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩ rconeGt v0 v1 a

/-- Open azimuthal sector between two rays around a directed axis. -/
def wedge (v0 v1 w1 w2 : V3) : Set V3 :=
  {y : V3 | ¬Collinear3 v0 v1 y ∧ 0 < azim v0 v1 w1 y ∧
    azim v0 v1 w1 y < azim v0 v1 w1 w2}

/-- Choice of a value of a binary function on a pair enumerating a two-point set. -/
noncomputable def patternPair {β : Type*} [Nonempty β] (g : V3 → V3 → β) : Set V3 → β :=
  fun e => Classical.epsilon fun x : β => ∃ u v : V3, e = ({u, v} : Set V3) ∧ g u v = x

/-- Choice of an ordered pair whose unordered set is the given edge. -/
noncomputable def pairOf (e : Set V3) : V3 × V3 :=
  Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}

theorem p15_arcV_sym (u v w : V3) : arcV u v w = arcV u w v := by
  unfold arcV; congr 1; simp [dotProduct_comm, mul_comm]

theorem p15_dihV_range (x y z t : V3) : 0 ≤ dihV x y z t ∧ dihV x y z t ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem p15_card_image {α β : Type*} (F : α → β) (S : Set α)
    (hInj : Set.InjOn F S) : Nat.card ↥(F '' S) = Nat.card ↥S :=
  Nat.card_congr (Equiv.Set.imageOfInjOn F S hInj).symm

theorem p15_dot_contOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → V3} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x ⬝ᵥ g x) s := by
  simpa only [← inner_eq_dot] using hf.inner hg

/-! ## Rogers/Voronoi membership and finite Marchal cell sets -/

private theorem p15_omega_mem_voronoi_hd (V : Set V3) (ul : List V3)
    (hb : barV V 3 ul) {i : ℕ} (hi : i ≤ 3) :
    omegaListN V ul i ∈ voronoiClosed V (hdV ul) := by
  have hw := OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 i hb hi
  exact Set.mem_sInter.mp hw _ ⟨hdV ul, by
    rw [← HD_TRUNCATE_SIMPLEX ul i (by rw [hb.1]; omega)]
    exact HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul (by rw [hb.1]; omega)]; omega),
    rfl⟩

theorem HD_IN_ROGERS (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) : hdV ul ∈ rogers V ul := by
  rw [ROGERS_EXPLICIT V ul hs hp hb]
  exact subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem ROGERS_SUBSET_VORONOI_CLOSED (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) : rogers V ul ⊆ voronoiClosed V (hdV ul) := by
  rw [ROGERS_EXPLICIT V ul hs hp hb]
  refine convexHull_min ?_ (CONVEX_VORONOI_CLOSED V (hdV ul))
  rintro z (rfl | rfl | rfl | rfl)
  · intro w _; rw [dist_self]; exact dist_nonneg
  · exact p15_omega_mem_voronoi_hd V ul hb (by omega)
  · exact p15_omega_mem_voronoi_hd V ul hb (by omega)
  · exact p15_omega_mem_voronoi_hd V ul hb (by omega)

theorem p15_barV3ImpFinite2 {V : Set V3} {ul : List V3} {v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hv : v ∈ (ul.toFinset : Set V3)) :
    (ul.toFinset : Set V3) ⊆ Metric.ball v 4 := by
  obtain ⟨a, ha1, -, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V ul hp hs hb
  have hamem : a ∈ voronoiList V ul := ha1 ▸ Set.mem_singleton a
  have key : ∀ s ∈ (ul.toFinset : Set V3), dist a s < 2 := fun s hsmem => by
    obtain ⟨y, hyV, hyd⟩ := hs a
    exact lt_of_le_of_lt ((Set.mem_sInter.mp hamem _ ⟨s, hsmem, rfl⟩) y hyV) hyd
  intro s hsmem
  rw [Metric.mem_ball]
  linarith [dist_triangle s a v, dist_comm s a, key s hsmem, key v hv]

theorem HD_IN_MCELL (V : Set V3) (ul : List V3) (i : ℕ) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell i V ul)
    (hne : X ≠ ∅) (hi : i ≠ 0) : hdV ul ∈ X := by
  subst hX
  rcases Nat.lt_or_ge i 4 with hlt | h4
  · interval_cases i
    · exact absurd rfl hi
    · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hne ⊢
      split_ifs at hne ⊢ with hcond
      · refine ⟨⟨HD_IN_ROGERS V ul hs hp hb, by simp [Metric.mem_closedBall, Real.sqrt_nonneg]⟩, ?_⟩
        intro hm; simp [rconeGt] at hm
      · exact absurd rfl hne
    · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at hne ⊢
      split_ifs at hne ⊢ with hcond
      · have hale : hl (truncateSimplex 1 ul) / Real.sqrt 2 ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr hcond.1.le
        refine ⟨⟨by simp [rconeGe], ?_⟩,
          CONVEX_HULL_4_SUBSET_AFF_GE_2_2 _ _ _ _ (subset_convexHull ℝ _ (by simp))⟩
        simp only [rconeGe, Set.mem_ofPred_eq]
        rw [show (hdV ul - hdV ul.tail) ⬝ᵥ (hdV ul - hdV ul.tail) = ‖hdV ul - hdV ul.tail‖ ^ 2 from
          (inner_eq_dot _ _).symm.trans (real_inner_self_eq_norm_sq _), dist_eq_norm, sq]
        nlinarith [mul_nonneg (norm_nonneg (hdV ul - hdV ul.tail)) (norm_nonneg (hdV ul - hdV
          ul.tail))]
      · exact absurd rfl hne
    · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3] at hne ⊢
      split_ifs at hne ⊢ with hcond
      · refine subset_convexHull ℝ _ (Or.inl ?_)
        rw [← HD_TRUNCATE_SIMPLEX ul 2 (by rw [hb.1]; omega)]
        exact HD_IN_SET_OF_LIST _ (by
          rw [LENGTH_TRUNCATE_SIMPLEX 2 ul (by rw [hb.1]; omega)]
          omega)
      · exact absurd rfl hne
  · rw [(MCELL_EXPLICIT i V ul).2.2.2.2 h4, mcell4] at hne ⊢
    split_ifs at hne ⊢ with hcond
    · exact subset_convexHull ℝ _ (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))
    · exact absurd rfl hne

theorem FINITE_MCELL_SET_lemma1 (V : Set V3) (ul : List V3) (i : ℕ) (r : ℝ) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell i V ul)
    (hball : X ⊆ Metric.ball 0 r) (hne : X ≠ ∅) :
    ∀ u ∈ (ul.toFinset : Set V3), u ∈ Metric.ball 0 (r + 6) := by
  have hsub : (ul.toFinset : Set V3) ⊆ Metric.ball (hdV ul) 4 :=
    p15_barV3ImpFinite2 hp hs hb (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))
  have hhd0 : dist (hdV ul) 0 < r + 2 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · obtain ⟨s, hsmem⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hs0 : dist s 0 < r := hball hsmem
      rw [hX, (MCELL_EXPLICIT 0 V ul).1] at hsmem
      obtain ⟨y, hyV, hyd⟩ := hs s
      have h1 : dist s (hdV ul) ≤ dist s y := ROGERS_SUBSET_VORONOI_CLOSED V ul hs hp hb hsmem.1 y
        hyV
      linarith [dist_triangle (hdV ul) s 0, dist_comm (hdV ul) s]
    · have : dist (hdV ul) 0 < r := hball (HD_IN_MCELL V ul i X hp hs hb hX hne hpos.ne')
      linarith
  intro u hu
  have hu4 : dist u (hdV ul) < 4 := hsub hu
  rw [Metric.mem_ball]
  linarith [dist_triangle u (hdV ul) 0]

/-- Finiteness of the Marchal cells contained in a bounded ball of a saturated packing. -/
def FINITE_MCELL_SET_LEMMA_concl : Prop :=
  ∀ (V : Set V3) (r : ℝ), Packing V → saturated V →
    {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}.Finite

theorem FINITE_MCELL_SET_LEMMA : FINITE_MCELL_SET_LEMMA_concl := by
  intro V r hp hs
  set B := V ∩ Metric.ball 0 (r + 6)
  have hB : B.Finite := hp.finite_inter_ball (r + 6)
  set L4 : Set (List V3) := (fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]) ''
    (B ×ˢ (B ×ˢ (B ×ˢ B)))
  have hL4 : L4.Finite := (hB.prod (hB.prod (hB.prod hB))).image _
  refine (Set.Finite.insert (∅ : Set V3) (((Set.finite_Iic 4).prod hL4).image
    fun t : ℕ × List V3 => mcell t.1 V t.2)).subset ?_
  rintro X ⟨hballX, i, ul, hXmul, hbul⟩
  by_cases hne : X = ∅
  · exact Or.inl hne
  · refine Or.inr ⟨(min i 4, ul), ⟨min_le_right i 4, ?_⟩, ?_⟩
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbul
      have hm : ∀ u ∈ ([u0, u1, u2, u3].toFinset : Set V3), u ∈ B := fun u hu =>
        ⟨BARV_SUBSET V 3 _ hbul hu, FINITE_MCELL_SET_lemma1 V _ i r X hp hs hbul hXmul hballX hne u
          hu⟩
      exact ⟨(u0, u1, u2, u3), ⟨hm u0 (by simp), hm u1 (by simp),
        hm u2 (by simp), hm u3 (by simp)⟩, rfl⟩
    · rcases le_or_gt i 4 with hle | hgt
      · rw [min_eq_left hle, hXmul]
      · rw [min_eq_right hgt.le, hXmul]
        exact ((MCELL_EXPLICIT i V ul).2.2.2.2 hgt.le).symm

/-! ## Shell volume and lattice / packing annulus counting -/

private theorem p15_norm_sq_eq_sum_three (x : V3) :
    ‖x‖ ^ 2 = ∑ i : Fin 3, ((x : Fin 3 → ℝ) i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem p15_coord_sq_le_norm_sq (z : V3) (i : Fin 3) :
    ((z : Fin 3 → ℝ) i) ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [p15_norm_sq_eq_sum_three z]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem p15w1_intBall_finite (c : V3) (r : ℝ) : (intBall c r).Finite := by
  set B : ℝ := r + ‖c‖ + 1
  set f : V3 → (Fin 3 → ℤ) := fun x i => Int.floor ((x : Fin 3 → ℝ) i)
  have hinj : Set.InjOn f (intBall c r) := fun x hx y hy hxy =>
    WithLp.ofLp_injective 2 <| funext fun i => by
      obtain ⟨nx, hnx⟩ := hx.1 i
      obtain ⟨ny, hny⟩ := hy.1 i
      have hi := congrFun hxy i
      simp only [f, hnx, hny, Int.floor_intCast] at hi
      rw [hnx, hny, hi]
  have himage : f '' (intBall c r) ⊆ Set.univ.pi fun _ : Fin 3 => Set.Ico ⌊-B⌋ ⌈B⌉ := by
    rintro _ ⟨x, ⟨-, hxball⟩, rfl⟩
    have hxb : ‖x - c‖ < r := by simpa [dist_eq_norm] using hxball
    have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hxb
    refine Set.mem_pi.mpr fun i _ => ?_
    have hcabs : |(c : Fin 3 → ℝ) i| ≤ ‖c‖ := by
      have := p15_coord_sq_le_norm_sq c i
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg c]
    have hxabs : |(x : Fin 3 → ℝ) i - (c : Fin 3 → ℝ) i| < r := by
      have h1 : ((x : Fin 3 → ℝ) i - (c : Fin 3 → ℝ) i) ^ 2 < r ^ 2 :=
        lt_of_le_of_lt (p15_coord_sq_le_norm_sq (x - c) i)
          ((sq_lt_sq₀ (norm_nonneg _) hrpos.le).mpr hxb)
      rw [abs_lt]; constructor <;> nlinarith
    have hci := abs_le.mp hcabs
    have hxi := abs_lt.mp hxabs
    exact ⟨Int.floor_le_floor (by linarith),
      Int.cast_lt (R := ℝ).mp (lt_of_le_of_lt (Int.floor_le _) (lt_of_lt_of_le (by linarith)
        (Int.le_ceil B)))⟩
  exact (Set.finite_image_iff hinj).mp ((Set.Finite.pi fun _ => Set.finite_Ico _ _).subset himage)

private theorem p15_intBall_dist_ge {x y : V3}
    (hx : ∀ i : Fin 3, ∃ n : ℤ, (x i : ℝ) = (n : ℝ))
    (hy : ∀ i : Fin 3, ∃ n : ℤ, (y i : ℝ) = (n : ℝ)) (hne : x ≠ y) : 1 ≤ dist x y := by
  have hxy : (x : Fin 3 → ℝ) ≠ (y : Fin 3 → ℝ) := fun hc => hne (WithLp.ofLp_injective 2 hc)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (x : Fin 3 → ℝ) i ≠ (y : Fin 3 → ℝ) i := by
    by_contra hc; push Not at hc; exact hxy (funext hc)
  obtain ⟨nx, hnx⟩ := hx i
  obtain ⟨ny, hny⟩ := hy i
  have hint : nx - ny ≠ 0 := fun h0 => hi (by rw [hnx, hny, sub_eq_zero.mp h0])
  have hab : (1 : ℝ) ≤ |((nx - ny : ℤ) : ℝ)| :=
    le_of_not_gt (by exact_mod_cast Int.abs_lt_one_iff.not.mpr hint)
  have hcoord : (1 : ℝ) ≤ ((x : Fin 3 → ℝ) i - (y : Fin 3 → ℝ) i) ^ 2 := by
    rw [hnx, hny, show ((nx : ℝ) - (ny : ℝ)) = ((nx - ny : ℤ) : ℝ) by push_cast; ring, ← sq_abs]
    nlinarith
  have h2 := p15_coord_sq_le_norm_sq (x - y) i
  rw [WithLp.ofLp_sub, Pi.sub_apply] at h2
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

private theorem p15_volume_ball_ne_top (p : V3) (r : ℝ) : volume (Metric.ball p r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

theorem BOUNDARY_VOLUME (p : V3) (k1 k2 : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real (Metric.ball p (r + k1) \ Metric.ball p (r - k2)) ≤ C * r ^ 2 := by
  refine ⟨(Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2), fun r hr1 => ?_⟩
  by_cases hk : 0 ≤ k1 + k2
  · have hRle : r - k2 ≤ r + k1 := by linarith
    rw [measureReal_sdiff (Metric.ball_subset_ball hRle) measurableSet_ball (p15_volume_ball_ne_top
      _ _)]
    have hvol : ∀ t : ℝ, volume.real (Metric.ball p t) = max t 0 ^ 3 * (Real.pi * 4 / 3) := fun t =>
      by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
    rw [hvol, hvol, ← sub_mul]
    set u := max (r + k1) 0
    set l := max (r - k2) 0
    have hu0 : 0 ≤ u := le_max_right _ _
    have hl0 : 0 ≤ l := le_max_right _ _
    have hlu : l ≤ u := max_le_max hRle le_rfl
    have hub : u ≤ (|k1| + 1) * r := max_le (by nlinarith [le_abs_self k1, abs_nonneg k1]) (by
      positivity)
    have hud : u - l ≤ max (k1 + k2) 0 := by
      have : u ≤ max (k1 + k2) 0 + l := max_le
        (by linarith [le_max_left (k1 + k2) 0, le_max_left (r - k2) 0])
        (by linarith [le_max_right (k1 + k2) 0, le_max_right (r - k2) 0])
      linarith
    have hq : u ^ 2 + u * l + l ^ 2 ≤ 3 * u ^ 2 := by
      nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hlu), sq_nonneg (u - l)]
    have hM0 : 0 ≤ max (k1 + k2) 0 := le_max_right _ _
    have hu2 : u ^ 2 ≤ ((|k1| + 1) * r) ^ 2 := pow_le_pow_left₀ hu0 hub 2
    have hcube : u ^ 3 - l ^ 3 ≤ 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by
      calc u ^ 3 - l ^ 3 = (u - l) * (u ^ 2 + u * l + l ^ 2) := by ring
        _ ≤ max (k1 + k2) 0 * (3 * u ^ 2) := mul_le_mul hud hq (by positivity) hM0
        _ ≤ max (k1 + k2) 0 * (3 * ((|k1| + 1) * r) ^ 2) := mul_le_mul_of_nonneg_left (by linarith)
          hM0
        _ = 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by ring
    have hcpos : 0 < Real.pi * 4 / 3 := by positivity
    nlinarith
  · rw [sdiff_eq_empty.mpr (Metric.ball_subset_ball (by linarith)), measureReal_empty,
      max_eq_right (not_le.mp hk).le]
    ring_nf; exact le_rfl

/-- Shared ball-packing shell cardinality bound for any finite `(2 * ρ)`-separated subset of a
shell. -/
private theorem p15_shell_card_bound (p : V3) (k1 k2 ρ : ℝ) (hρ : 0 < ρ)
    (P : V3 → Prop) (hsep : ∀ u v, P u → P v → u ≠ v → 2 * ρ ≤ dist u v)
    (hfin : ∀ r : ℝ, ({z | P z ∧ z ∈ Metric.ball p (r + k1)} \
      {z | P z ∧ z ∈ Metric.ball p (r - k2)}).Finite) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((Nat.card ↥({z | P z ∧ z ∈ Metric.ball p (r + k1)} \
        {z | P z ∧ z ∈ Metric.ball p (r - k2)}) : ℕ) : ℝ) ≤ C * r ^ 2 := by
  obtain ⟨Cv, hCv⟩ := BOUNDARY_VOLUME p (k1 + ρ) (k2 + ρ)
  refine ⟨Cv / (Real.pi * 4 / 3 * ρ ^ 3), fun r hr1 => ?_⟩
  set A := {z | P z ∧ z ∈ Metric.ball p (r + k1)} \ {z | P z ∧ z ∈ Metric.ball p (r - k2)}
  have hfinA := hfin r
  have hshell : (⋃ z ∈ hfinA.toFinset, Metric.ball z ρ) ⊆
      Metric.ball p (r + (k1 + ρ)) \ Metric.ball p (r - (k2 + ρ)) := by
    intro w hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨z, hzT, hwz⟩ := hw
    obtain ⟨⟨hzP, hzp⟩, hzn⟩ := hfinA.mem_toFinset.mp hzT
    have hzp' : dist z p < r + k1 := Metric.mem_ball.mp hzp
    have hwz' : dist w z < ρ := Metric.mem_ball.mp hwz
    have hzn' : r - k2 ≤ dist z p := le_of_not_gt fun h => hzn ⟨hzP, Metric.mem_ball.mpr h⟩
    refine ⟨Metric.mem_ball.mpr (by linarith [dist_triangle w z p]), fun h => ?_⟩
    rw [Metric.mem_ball] at h
    linarith [dist_triangle z w p, dist_comm z w]
  have hdisj : (hfinA.toFinset : Set V3).PairwiseDisjoint (fun z => Metric.ball z ρ) := by
    intro u hu v hv hne
    have hdist := hsep u v (hfinA.mem_toFinset.mp hu).1.1 (hfinA.mem_toFinset.mp hv).1.1 hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_triangle u w v, dist_comm u w]
  have hle := measureReal_mono hshell
    (ne_top_of_le_ne_top (p15_volume_ball_ne_top _ _) (measure_mono Set.sdiff_subset)) (μ := volume)
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
    (fun _ _ => p15_volume_ball_ne_top _ _)] at hle
  have hbv : ∀ z ∈ hfinA.toFinset, volume.real (Metric.ball z ρ) = Real.pi * 4 / 3 * ρ ^ 3 := fun z
    _ => by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [Finset.sum_congr rfl hbv, Finset.sum_const, nsmul_eq_mul] at hle
  have hcard : ((hfinA.toFinset.card : ℕ) : ℝ) * (Real.pi * 4 / 3 * ρ ^ 3) ≤ Cv * r ^ 2 :=
    le_trans hle (hCv r hr1)
  have hnat : Nat.card ↥A = hfinA.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinA]
  rw [hnat]
  have hunit : 0 < Real.pi * 4 / 3 * ρ ^ 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hunit]
  exact hcard

theorem CARD_BOUNDARY_INT_BALL_BOUND_1 (x : V3) (k1 k2 : ℝ) (hk1 : 0 < k1) (hk2 : 0 < k2) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)) ≤ C * r ^ 2 := by
  have _ := hk1; have _ := hk2
  exact p15_shell_card_bound x k1 k2 (1 / 2) (by norm_num)
    (fun z => ∀ i : Fin 3, ∃ n : ℤ, (z i : ℝ) = (n : ℝ))
    (fun u v hu hv hne => by linarith [p15_intBall_dist_ge hu hv hne])
    (fun r => (p15w1_intBall_finite x (r + k1)).sdiff)

theorem CARD_BOUNDARY_INT_BALL_BOUND (x : V3) (k1 k2 : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)) ≤ C * r ^ 2 :=
  p15_shell_card_bound x k1 k2 (1 / 2) (by norm_num)
    (fun z => ∀ i : Fin 3, ∃ n : ℤ, (z i : ℝ) = (n : ℝ))
    (fun u v hu hv hne => by linarith [p15_intBall_dist_ge hu hv hne])
    (fun r => (p15w1_intBall_finite x (r + k1)).sdiff)

theorem PACKING_BALL_BOUNDARY (V : Set V3) (p : V3) (k1 k2 : ℝ) (hp : Packing V) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((V ∩ Metric.ball p (r + k1)) \ (V ∩ Metric.ball p (r - k2))) : ℕ) : ℝ))
        ≤ C * r ^ 2 :=
  p15_shell_card_bound p k1 k2 1 one_pos (· ∈ V)
    (fun u v hu hv hne => by linarith [hp.dist_ge_two hu hv hne])
    (fun r => (hp.finite_inter_ball (r + k1 + ‖p‖ + 1)).subset fun v hv =>
      ⟨hv.1.1, Metric.mem_ball.mpr (by
        have hvp : dist v p < r + k1 := Metric.mem_ball.mp hv.1.2
        have hpd : dist p 0 = ‖p‖ := by rw [dist_eq_norm, sub_zero]
        linarith [dist_triangle v p 0])⟩)

/-! ## Radius-4 enclosure of Marchal cells (`MCELL_SUBSET_BALL_4`) -/

private theorem p15_hl_pair2 (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : ([u, v].toFinset : Set V3) = ({u, v} : Set V3) := by ext x; simp
  have hcc : circumcenter ({u, v} : Set V3) = midpoint ℝ u v := CIRCUMCENTER_2 u v
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    (Classical.epsilon_spec (p := fun c : ℝ => ∀ w ∈ ({u, v} : Set V3),
        c = dist (circumcenter ({u, v} : Set V3)) w)
      ⟨dist (midpoint ℝ u v) u, fun w hw => by
        rw [hcc]; rcases hw with rfl | rfl <;> simp⟩) u (Set.mem_insert u {v})
  change radV (([u, v].toFinset : Set V3)) = dist u v / 2
  rw [hset, key, hcc]; simp; ring

theorem p15_omega_dist_hd (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (j : ℕ) (hj : j ≤ 3) :
    dist (hdV ul) (omegaListN V ul j) < 2 := by
  have _ := hp
  obtain ⟨y, hyV, hyd⟩ := hs (omegaListN V ul j)
  rcases Nat.eq_zero_or_pos j with rfl | _
  · rw [omegaListN, dist_self]; norm_num
  · have h1 : dist (omegaListN V ul j) (hdV ul) ≤ dist (omegaListN V ul j) y :=
      p15_omega_mem_voronoi_hd V ul hb hj y hyV
    rw [dist_comm]; linarith

theorem MCELL_SUBSET_BALL_4 (V : Set V3) (X : Set V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) : ∃ p : V3, X ⊆ Metric.ball p 4 := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  refine ⟨hdV ul, ?_⟩
  have hlist4 : (ul.toFinset : Set V3) ⊆ Metric.ball (hdV ul) 4 :=
    p15_barV3ImpFinite2 hp hs hb (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))
  have hrog : rogers V ul ⊆ Metric.ball (hdV ul) 4 := by
    rw [ROGERS_EXPLICIT V ul hs hp hb]
    refine convexHull_min ?_ (convex_ball _ _)
    rintro z (rfl | rfl | rfl | rfl)
    · rw [Metric.mem_ball, dist_self]; norm_num
    · exact Metric.mem_ball.mpr (by rw [dist_comm]; linarith [p15_omega_dist_hd V ul hp hs hb 1 (by
      omega)])
    · exact Metric.mem_ball.mpr (by rw [dist_comm]; linarith [p15_omega_dist_hd V ul hp hs hb 2 (by
      omega)])
    · exact Metric.mem_ball.mpr (by rw [dist_comm]; linarith [p15_omega_dist_hd V ul hp hs hb 3 (by
      omega)])
  rcases Nat.lt_or_ge i 4 with hlt | h4
  · interval_cases i
    · rw [(MCELL_EXPLICIT 0 V ul).1, mcell0]; exact fun _ hx => hrog hx.1
    · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1]; split_ifs
      · exact fun _ hx => hrog hx.1.1
      · exact Set.empty_subset _
    · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2]; split_ifs with hc
      · subst hul
        have ha_val : hl (truncateSimplex 1 [u0, u1, u2, u3]) / Real.sqrt 2 =
            dist u0 u1 / (2 * Real.sqrt 2) := by
          rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, p15_hl_pair2]; ring
        have hdpos : 0 < dist u0 u1 :=
          dist_pos.mpr (p12_barV_head_tail_ne hp hb)
        intro x ⟨⟨hx1, hx2⟩, _⟩
        simp only [rconeGe, hdV, List.tail_cons, List.headD_cons, ha_val,
          Set.mem_ofPred_eq] at hx1 hx2
        have hdot : (x - u0) ⬝ᵥ (u1 - u0) + (x - u1) ⬝ᵥ (u0 - u1) = dist u0 u1 ^ 2 := by
          have h1 : (x - u0) ⬝ᵥ (u1 - u0) + (x - u1) ⬝ᵥ (u0 - u1) = (u1 - u0) ⬝ᵥ (u1 - u0) := by
            simp only [dotProduct, PiLp.sub_apply, Pi.sub_apply, Fin.sum_univ_three]; ring
          have h2 : (u1 - u0) ⬝ᵥ (u1 - u0) = ‖u1 - u0‖ ^ 2 :=
            (inner_eq_dot (u1 - u0) (u1 - u0)).symm.trans (real_inner_self_eq_norm_sq _)
          rw [h1, h2, dist_comm, dist_eq_norm]
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        set c := dist u0 u1 * (dist u0 u1 / (2 * Real.sqrt 2))
        have hcpos : 0 < c := by positivity
        have hkey : (dist x u0 + dist x u1) * c ≤ (2 * Real.sqrt 2) * c := by
          have hval : dist u0 u1 ^ 2 = (2 * Real.sqrt 2) * c := by simp only [c]; field_simp
          rw [dist_comm u1 u0] at hx1
          linarith
        have hdx : dist x u0 + dist x u1 ≤ 2 * Real.sqrt 2 := le_of_mul_le_mul_right hkey hcpos
        rw [Metric.mem_ball]; simp only [hdV, List.headD_cons]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), dist_nonneg (x := x) (y := u1)]
      · exact Set.empty_subset _
    · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3]; split_ifs with hc
      · obtain ⟨s, -, hdist, hseq⟩ := MXI_EXPLICIT V ul u0 u1 u2 u3 hs hp hb hul hc.1 hc.2
        refine convexHull_min ?_ (convex_ball _ _)
        rintro z (hz | rfl)
        · exact hlist4 (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul 2 (by rw [hb.1]; norm_num) hz)
        · rw [← hseq, Metric.mem_ball, dist_comm, hdist]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      · exact Set.empty_subset _
  · rw [(MCELL_EXPLICIT i V ul).2.2.2.2 h4, mcell4]; split_ifs
    · exact convexHull_min hlist4 (convex_ball _ _)
    · exact Set.empty_subset _

end Kepler.Text
end

/-! ### Section: `CellRigidity` -/
section
/-!
# Marchal Cells: Permutation Rigidity of `omegaListN` and `mxi`

Flyspeck source: `packing/marchal3.hl` (lines 1264–2170 and 4172).

Proves that two non-null Marchal cells sharing the same set must agree on their
prefix circumcenters (`MCELL_ID_OMEGA_LIST_N`) and on their truncation apexes
`mxi` (`MCELL_ID_MXI` and `MCELL_ID_MXI_2`).
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Finite index permutations -/

/-- Equivalence that identifies `Fin n` with the initial segment of the natural numbers and
shifts the tail by `n`. -/
noncomputable def p15_natEquiv (n : ℕ) : Fin n ⊕ ℕ ≃ ℕ :=
  Equiv.ofBijective (Sum.elim (fun i : Fin n => (i : ℕ)) (fun k : ℕ => n + k)) <| by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Fin.ext h)
      · have := i.isLt; simp only [Sum.elim_inl, Sum.elim_inr] at h; omega
      · have := j.isLt; simp only [Sum.elim_inl, Sum.elim_inr] at h; omega
      · exact congrArg Sum.inr (Nat.add_left_cancel h)
    · intro m
      by_cases hm : m < n
      · exact ⟨Sum.inl ⟨m, hm⟩, rfl⟩
      · exact ⟨Sum.inr (m - n), by simp [Sum.elim]; omega⟩

private theorem p15_natEquiv_symm_apply_lt (n : ℕ) (i : Fin n) :
    (p15_natEquiv n).symm (i : ℕ) = Sum.inl i :=
  (p15_natEquiv n).symm_apply_apply (Sum.inl i)

private theorem p15_natEquiv_symm_apply_ge (n : ℕ) {j : ℕ} (hj : n ≤ j) :
    (p15_natEquiv n).symm j = Sum.inr (j - n) := by
  have h : p15_natEquiv n (Sum.inr (j - n)) = j := by
    simp [p15_natEquiv]; omega
  exact (congrArg (p15_natEquiv n).symm h.symm).trans ((p15_natEquiv n).symm_apply_apply _)

/-- Extend a permutation of the initial natural-number segment by fixing its tail. -/
noncomputable def p15_natPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ :=
  ((p15_natEquiv n).symm.trans (σ.sumCongr (Equiv.refl ℕ))).trans (p15_natEquiv n)

theorem p15_natPerm_apply_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    p15_natPerm σ (i : ℕ) = (σ i : ℕ) := by
  simp only [p15_natPerm, Equiv.trans_apply, p15_natEquiv_symm_apply_lt,
    Equiv.sumCongr_apply, Sum.map_inl]; rfl

theorem p15_natPerm_apply_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : ℕ}
    (hj : n ≤ j) : p15_natPerm σ j = j := by
  simp only [p15_natPerm, Equiv.trans_apply, p15_natEquiv_symm_apply_ge n hj,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
  change n + (j - n) = j; omega

theorem p15_natPerm_permutes {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutes (p15_natPerm σ) {j : ℕ | j < n} := fun j => by
  constructor
  · intro hj; rw [p15_natPerm_apply_lt σ ⟨j, hj⟩]; exact (σ ⟨j, hj⟩).isLt
  · intro hj; by_contra hcon
    rw [p15_natPerm_apply_ge σ (Nat.le_of_not_lt hcon)] at hj
    exact hcon hj

theorem p15_Icc_eq_Iio (n : ℕ) (hn : 1 ≤ n) :
    Set.Icc 0 (n - 1) = {j : ℕ | j < n} := by
  ext j; simp only [Set.mem_Icc, Set.mem_ofPred_eq]; omega

private theorem p15_finite_tailfix_perms (n : ℕ) (hn : 1 ≤ n) :
    {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (n - 1)) ∧ ∀ j : ℕ, n ≤ j → p j = j}.Finite := by
  refine (Set.finite_range (fun σ : Equiv.Perm (Fin n) => p15_natPerm σ)).subset ?_
  rintro p ⟨hp, hfix⟩
  have hp' : permutes p {j : ℕ | j < n} := p15_Icc_eq_Iio n hn ▸ hp
  let f : Fin n → Fin n := fun i => ⟨p i, (hp' i).1 i.isLt⟩
  have hinj : Function.Injective f := fun a b h => Fin.ext (p.injective (congrArg Fin.val h))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, Equiv.ext fun j => ?_⟩
  by_cases hj : j < n
  · exact p15_natPerm_apply_lt σ ⟨j, hj⟩
  · rw [p15_natPerm_apply_ge σ (Nat.le_of_not_lt hj), hfix j (Nat.le_of_not_lt hj)]

/-! ## Measure / dimension helpers and common Rogers simplex -/

private theorem p15_coplanar_null {s t : Set V3} (hcop : Coplanar s) (hsub : t ⊆ s) :
    volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hvs : vectorSpan ℝ ({u, v, w} : Set V3) = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show u ∈ ({u, v, w} : Set V3) from by simp)]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr rfl)
    · rintro _ (rfl | rfl)
      · exact Submodule.subset_span ⟨v, by simp, rfl⟩
      · exact Submodule.subset_span ⟨w, by simp, rfl⟩
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := fun htop => by
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      have h2 := finrank_span_finset_le_card (R := ℝ) ({v - u, w - u} : Finset V3)
      unfold Set.finrank at h2
      rw [Finset.coe_insert, Finset.coe_singleton] at h2
      exact h2.trans ((Finset.card_insert_le _ _).trans (by simp))
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  exact measure_mono_null (hsub.trans hsp) (Measure.addHaar_affineSubspace volume _ hne)

private theorem p15_pick_pos {X : Set V3} {fam : Set (Set V3)}
    (hcover : X ⊆ ⋃₀ fam) (hfin : fam.Finite) (hpos : 0 < volume X) :
    ∃ T ∈ fam, 0 < volume T := by
  by_contra hcon
  push Not at hcon
  have hzero : volume (⋃₀ fam) = 0 := by
    refine le_antisymm ((measure_mono fun x hx => ?_).trans ((measure_biUnion_finset_le
      hfin.toFinset id).trans ?_)) zero_le
    · obtain ⟨T, hT, hxT⟩ := Set.mem_sUnion.1 hx
      exact Set.mem_biUnion (hfin.mem_toFinset.mpr hT) hxT
    · exact le_of_eq (Finset.sum_eq_zero fun T hT => le_antisymm (hcon T (hfin.mem_toFinset.mp hT))
      zero_le)
  exact hpos.ne' (le_antisymm ((measure_mono hcover).trans_eq hzero) zero_le)

private theorem p15_volPosLtAffDim3 (S : Set V3) (hv : 0 < volume S) : affDim S = 3 := by
  have hne : S ≠ ∅ := fun h => hv.ne' (by rw [h, measure_empty])
  have hV3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 3 := by
    simpa [hV3] using Submodule.finrank_le (vectorSpan ℝ S)
  have hge : 3 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    by_contra hlt
    have htop : (affineSpan ℝ S : AffineSubspace ℝ V3) ≠ ⊤ := fun hE => by
      have hvtop := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE
      rw [hvtop, finrank_top, hV3] at hlt
      omega
    have h0 := measure_mono_null (subset_affineSpan ℝ S)
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ S) htop)
    exact hv.ne' h0
  rw [affDim_ne_empty hne]
  exact_mod_cast le_antisymm hle hge

/-- Common-permutation Rogers simplex extracted from a non-null cell. -/
theorem p15_rogers_common (V : Set V3) (i : ℕ) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell i V ul = mcell i V vl) (hnull : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3, 4} : Set ℕ)) :
    ∃ p q : Equiv.Perm ℕ,
      permutes p (Set.Icc 0 (i - 1)) ∧ (∀ n : ℕ, i ≤ n → p n = n) ∧
      permutes q (Set.Icc 0 (i - 1)) ∧ (∀ n : ℕ, i ≤ n → q n = n) ∧
      barV V 3 (leftActionList p ul) ∧ barV V 3 (leftActionList q vl) ∧
      rogers V (leftActionList p ul) = rogers V (leftActionList q vl) ∧
      affDim (rogers V (leftActionList p ul)) = 3 := by
  have hi4 : i ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  have hpos : 0 < volume (mcell i V ul) := lt_of_le_of_ne zero_le (Ne.symm hnull)
  have hne : mcell i V ul ≠ ∅ := fun hc => hnull (by rw [hc]; exact measure_empty)
  have hne' : mcell i V vl ≠ ∅ := fun hc => hne (hcell.trans hc)
  have hPfin : {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (i - 1)) ∧ ∀ j : ℕ, i ≤ j → p j = j}.Finite
    :=
    p15_finite_tailfix_perms i (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      omega)
  have hcovu := QZKSYKG2 (V := V) (ul := ul) (k := i) hs hp hul hi4
  have hcovu' : mcell i V ul ⊆ ⋃₀ ((fun R => mcell i V ul ∩ R) ''
      ((fun p => rogers V (leftActionList p ul)) '' _)) := fun x hx => by
    obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hcovu hx)
    exact Set.mem_sUnion.2 ⟨mcell i V ul ∩ R, Set.mem_image_of_mem _ hR, hx, hxR⟩
  obtain ⟨S1, ⟨_, ⟨p, hpu, rfl⟩, rfl⟩, hS1pos⟩ := p15_pick_pos hcovu' ((hPfin.image _).image _) hpos
  have hcovv := QZKSYKG2 (V := V) (ul := vl) (k := i) hs hp hvl hi4
  have hcovv' : mcell i V ul ∩ rogers V (leftActionList p ul) ⊆
      ⋃₀ ((fun R => (mcell i V ul ∩ rogers V (leftActionList p ul)) ∩ R) ''
        ((fun q => rogers V (leftActionList q vl)) '' _)) := fun x hx => by
    obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hcovv (hcell ▸ hx.1))
    exact Set.mem_sUnion.2 ⟨_, Set.mem_image_of_mem _ hR, hx, hxR⟩
  obtain ⟨S2, ⟨_, ⟨q, hqv, rfl⟩, rfl⟩, hS2pos⟩ := p15_pick_pos hcovv' ((hPfin.image _).image _)
    hS1pos
  have hbaru : barV V 3 (leftActionList p ul) := QZKSYKG1 hs hp hul hi4 hne hpu.1 hpu.2 rfl
  have hbarv : barV V 3 (leftActionList q vl) := QZKSYKG1 hs hp hvl hi4 hne' hqv.1 hqv.2 rfl
  have hReq : rogers V (leftActionList p ul) = rogers V (leftActionList q vl) := by
    by_contra hneR
    have hzero : volume ((mcell i V ul ∩ rogers V (leftActionList p ul)) ∩ rogers V (leftActionList
      q vl)) = 0 :=
      p15_coplanar_null (DUUNHOR V _ _ hp hs hbaru hbarv hneR)
        (Set.subset_inter (Set.inter_subset_left.trans Set.inter_subset_right)
          Set.inter_subset_right)
    exact hS2pos.ne' hzero
  have hdim := p15_volPosLtAffDim3 _ (lt_of_lt_of_le hS1pos (measure_mono Set.inter_subset_right))
  exact ⟨p, q, hpu.1, hpu.2, hqv.1, hqv.2, hbaru, hbarv, hReq, hdim⟩

/-! ## `MCELL_ID_OMEGA_LIST_N` -/

private theorem p15_mcell2_cond {V : Set V3} {ul : List V3} (hne : mcell 2 V ul ≠ ∅) :
    hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
  by_contra hc
  exact hne (by rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2, ite_eq_right hc])

private theorem p15_mcell3_cond {V : Set V3} {ul : List V3} (hne : mcell 3 V ul ≠ ∅) :
    hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
  by_contra hc
  exact hne (by rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3, ite_eq_right hc])

private theorem p15_mcell4_cond {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    hl ul < Real.sqrt 2 := by
  by_contra hc
  exact hne (by rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl, mcell4, ite_eq_right hc])

/-- marchal3.hl:1264 `MCELL_ID_OMEGA_LIST_N`. -/
theorem MCELL_ID_OMEGA_LIST_N (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3, 4} : Set ℕ)) (hj : j ∈ ({2, 3, 4} : Set ℕ)) :
    i = j ∧ ∀ k : ℕ, i - 1 ≤ k ∧ k ≤ 3 → omegaListN V ul k = omegaListN V vl k := by
  have hi4 : i ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  have hj4 : j ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢; omega
  obtain ⟨rfl, hcell⟩ := AJRIPQN V ul vl i j hs hp hul hvl hi4 hj4 (by simpa [heq] using hnel)
  refine ⟨rfl, ?_⟩
  have hne : mcell i V ul ≠ ∅ := fun hc => hnel (by rw [hc]; exact measure_empty)
  have hne' : mcell i V vl ≠ ∅ := fun hc => hne (hcell.trans hc)
  obtain ⟨p, q, hperm_p, hfix_p, hperm_q, hfix_q, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V i ul vl hp hs hul hvl hcell hnel hi
  have homegpq := NJIUTIU V (leftActionList p ul) (leftActionList q vl) hs hp hbar_p hbar_q hrog
    hdim
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl
  · have hbru := p15_mcell2_cond hne; have hbrv := p15_mcell2_cond hne'
    have hI : Set.Icc 0 (2 - 1) = ({0, 1} : Set ℕ) := by ext x; simp; omega
    have hPu := LEFT_ACTION_LIST_1_PROPERTIES_ALT V ul _ p hp hs hul (hI ▸ hperm_p) hfix_p hbru.1
      hbru.2 rfl
    have hQv := LEFT_ACTION_LIST_1_PROPERTIES_ALT V vl _ q hp hs hvl (hI ▸ hperm_q) hfix_q hbrv.1
      hbrv.2 rfl
    intro k hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · exact hPu.2.1.symm.trans ((homegpq 1 (by omega)).trans hQv.2.1)
    · exact hPu.2.2.1.symm.trans ((homegpq 2 (by omega)).trans hQv.2.2.1)
    · exact hPu.2.2.2.1.symm.trans ((homegpq 3 (by omega)).trans hQv.2.2.2.1)
  · have hbru := p15_mcell3_cond hne; have hbrv := p15_mcell3_cond hne'
    have hPu := ynhyjit_i3_p14 (V := V) (ul := ul) (vl := leftActionList p ul) (p := p)
      hs hp hul hbru.1 hbru.2 hperm_p hfix_p rfl
    have hQv := ynhyjit_i3_p14 (V := V) (ul := vl) (vl := leftActionList q vl) (p := q)
      hs hp hvl hbrv.1 hbrv.2 hperm_q hfix_q rfl
    intro k hk
    exact (hPu.2 k (by omega) hk.2).symm.trans ((homegpq k hk.2).trans (hQv.2 k (by omega) hk.2))
  · have hbru := p15_mcell4_cond hne; have hbrv := p15_mcell4_cond hne'
    have hI4 : Set.Icc 0 (4 - 1) = {n : ℕ | n < 4} := p15_Icc_eq_Iio 4 (by omega)
    have hset_p : ((leftActionList p ul).toFinset : Set V3) = (ul.toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST ul p (by rwa [hul.1, ← hI4])
    have hset_q : ((leftActionList q vl).toFinset : Set V3) = (vl.toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST vl q (by rwa [hvl.1, ← hI4])
    have htr_p := TRUNCATE_SIMPLEX_REFL 3 (leftActionList p ul) (by simp [leftActionList, hul.1])
    have htr_q := TRUNCATE_SIMPLEX_REFL 3 (leftActionList q vl) (by simp [leftActionList, hvl.1])
    have hltp : hl (truncateSimplex 3 (leftActionList p ul)) < Real.sqrt 2 := by
      rw [htr_p]
      change radV ((leftActionList p ul).toFinset : Set V3) < _
      rwa [hset_p]
    have hlist : leftActionList p ul = leftActionList q vl := by
      rw [← htr_p, ← htr_q]
      exact TEZFFSK V _ _ 3 hs hp hbar_p hbar_q hrog hdim (by omega) hltp
    have hset_eq : (ul.toFinset : Set V3) = (vl.toFinset : Set V3) := by rw [← hset_p, ← hset_q,
      hlist]
    intro k hk
    obtain rfl : k = 3 := by omega
    have hu : omegaListN V ul 3 = circumcenter ((ul.toFinset : Set V3)) := by
      simpa [omegaList, hul.1] using XNHPWAB1 V ul 3 hp hul hbru
    have hv : omegaListN V vl 3 = circumcenter ((vl.toFinset : Set V3)) := by
      simpa [omegaList, hvl.1] using XNHPWAB1 V vl 3 hp hvl hbrv
    rw [hu, hv, hset_eq]

/-! ## `MCELL_ID_MXI` and `MCELL_ID_MXI_2` -/

private theorem p15w1_trunc_leftAction (p : Equiv.Perm ℕ) (ul : List V3) (k : ℕ)
    (hk : k < ul.length) (hperm : permutes p (Set.Icc 0 k)) :
    ((truncateSimplex k (leftActionList p ul)).toFinset : Set V3) = ((truncateSimplex k ul).toFinset
      : Set V3) := by
  have hlenp : (leftActionList p ul).length = ul.length := by simp [leftActionList]
  have htr : ∀ (L : List V3), k < L.length →
      ((truncateSimplex k L).toFinset : Set V3) = {x : V3 | ∃ j ≤ k, L.getD j default = x} := fun L
        hL => by
    obtain ⟨⟨yl, hyl⟩, hlen⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k L) L).1 ⟨rfl,
      hL⟩
    have hget : ∀ j ≤ k, (truncateSimplex k L).getD j default = L.getD j default := fun j hjk => by
      have hj : j < (truncateSimplex k L).length := by omega
      have := congrArg (fun l : List V3 => l[j]?) hyl
      simp only [List.getD_eq_getElem?_getD, this, List.getElem?_append_left hj]
    ext x
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjk : j ≤ k := by omega
      refine ⟨j, hjk, ?_⟩
      rw [← hget j hjk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    · rintro ⟨j, hjk, rfl⟩
      have hj : j < (truncateSimplex k L).length := by omega
      refine ⟨j, hj, ?_⟩
      rw [← hget j hjk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
  rw [htr _ (hlenp ▸ hk), htr _ hk]
  ext x; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hjk, rfl⟩
    have hjL : j < ul.length := by omega
    have hpsj : p.symm j ≤ k := by
      have h := (hperm (p.symm j)).2 (by simpa using (show j ∈ Set.Icc 0 k from ⟨Nat.zero_le _,
        hjk⟩))
      exact (Set.mem_Icc.mp h).2
    refine ⟨p.symm j, hpsj, ?_⟩
    simp [leftActionList, List.getD_eq_getElem?_getD, hjL]
  · rintro ⟨i, hik, rfl⟩
    have hpi : p i ≤ k := (Set.mem_Icc.mp ((hperm i).1 ⟨Nat.zero_le _, hik⟩)).2
    have hpiL : p i < ul.length := by omega
    refine ⟨p i, hpi, ?_⟩
    simp [leftActionList, List.getD_eq_getElem?_getD, hpiL]

theorem p15w1_trunc_set_eq (V : Set V3) (i : ℕ) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell i V ul = mcell i V vl) (hnull : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) :
    ((truncateSimplex (i - 1) ul).toFinset : Set V3) = ((truncateSimplex (i - 1) vl).toFinset : Set
      V3) := by
  have hi234 : i ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  obtain ⟨p, q, hperm_p, _, hperm_q, _, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V i ul vl hp hs hul hvl hcell hnull hi234
  have hne : mcell i V ul ≠ ∅ := fun hc => hnull (by rw [hc]; exact measure_empty)
  have hlt : hl (truncateSimplex (i - 1) ul) < Real.sqrt 2 := by
    rcases (by simpa using hi : i = 2 ∨ i = 3) with rfl | rfl
    · exact (p15_mcell2_cond hne).1
    · exact (p15_mcell3_cond hne).1
  have hik : i - 1 < ul.length := by
    rw [hul.1]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega
  have hsetp := p15w1_trunc_leftAction p ul (i - 1) hik hperm_p
  have hsetq := p15w1_trunc_leftAction q vl (i - 1) (by rw [hvl.1, ← hul.1]; exact hik) hperm_q
  have hhlp : hl (truncateSimplex (i - 1) (leftActionList p ul)) = hl (truncateSimplex (i - 1) ul)
    := by
    simp only [hl, hsetp]
  have htr := TEZFFSK V (leftActionList p ul) (leftActionList q vl) (i - 1) hs hp
    hbar_p hbar_q hrog hdim (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
    (by rwa [hhlp])
  rw [← hsetp, ← hsetq, htr]

private theorem p15w1_mxi_eq_of_lt (V : Set V3) (ul vl : List V3) (_hp : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hω2 : omegaListN V ul 2 = omegaListN V vl 2)
    (hω3 : omegaListN V ul 3 = omegaListN V vl 3)
    (hbu : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2)
    (humem : hdV ul ∈ ((truncateSimplex 2 vl).toFinset : Set V3)) :
    mxi V ul = mxi V vl := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hvl
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at humem
  have huV : u0 ∈ V := BARV_SUBSET V 3 [u0, u1, u2, u3] hul (by simp)
  have hvV : v0 ∈ V := BARV_SUBSET V 3 [v0, v1, v2, v3] hvl (by simp)
  have hcellmem : convexHull ℝ
      ({omegaListN V [v0, v1, v2, v3] 2, omegaListN V [v0, v1, v2, v3] 3} : Set V3) ⊆
      voronoiList V [v0, v1, v2] := by
    refine convexHull_min ?_ (CONVEX_VORONOI_LIST V [v0, v1, v2])
    rintro _ (rfl | rfl)
    · have h2 := OMEGA_LIST_N_IN_VORONOI_LIST V [v0, v1, v2, v3] 3 2 hvl (by omega)
      rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at h2
    · have h3 := OMEGA_LIST_N_IN_VORONOI_LIST V [v0, v1, v2, v3] 3 3 hvl le_rfl
      rw [TRUNCATE_SIMPLEX_EXPLICIT_3 v0 v1 v2 v3] at h3
      intro T ⟨v, hv, hT⟩
      exact h3 T ⟨v, by simp at hv ⊢; tauto, hT⟩
  simp only [mxi, ite_eq_right (not_le.mpr hbu), ite_eq_right (not_le.mpr hbv)]
  refine congrArg Classical.epsilon (funext fun q => propext ?_)
  simp only [hω2, hω3, hdV]
  have heq : ∀ hq : q ∈ convexHull ℝ
      ({omegaListN V [v0, v1, v2, v3] 2, omegaListN V [v0, v1, v2, v3] 3} : Set V3),
      dist q u0 = dist q v0 := fun hq => by
    have hqv := hcellmem hq
    have h1 : q ∈ voronoiClosed V v0 := Set.mem_sInter.1 hqv _ ⟨v0, by simp, rfl⟩
    have h2 : q ∈ voronoiClosed V u0 := Set.mem_sInter.1 hqv _ ⟨u0, humem, rfl⟩
    exact le_antisymm (h2 v0 hvV) (h1 u0 huV)
  exact ⟨fun ⟨hq, hd⟩ => ⟨hq, by change dist q v0 = _; rw [← heq hq]; exact hd⟩,
    fun ⟨hq, hd⟩ => ⟨hq, by change dist q u0 = _; rw [heq hq]; exact hd⟩⟩

private theorem p15w1_mxi_mixed_contra (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hω2 : omegaListN V ul 2 = omegaListN V vl 2)
    (hhdmem : hdV vl ∈ ((truncateSimplex 2 ul).toFinset : Set V3))
    (hlt : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 vl)) : False := by
  have hbaru2 := TRUNCATE_SIMPLEX_BARV V 2 3 ul hul (by omega)
  have hbarl2 := TRUNCATE_SIMPLEX_BARV V 2 3 vl hvl (by omega)
  have hprop := HL_PROPERTIES V (truncateSimplex 2 ul) 2 hp hbaru2
  rw [← XNHPWAB1 V (truncateSimplex 2 ul) 2 hp hbaru2 hlt,
    OMEGA_LIST_LEMMA V ul 2 (by rw [hul.1]; omega), hω2] at hprop
  have hle := WAUFCHE1 V (truncateSimplex 2 vl) 2 hp hbarl2
  rw [OMEGA_LIST_LEMMA V vl 2 (by rw [hvl.1]; omega),
    HD_TRUNCATE_SIMPLEX vl 2 (by rw [hvl.1]; omega)] at hle
  linarith [hprop (hdV vl) hhdmem]

theorem p15w1_mxi_2_main (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl := by
  have hi34 : i ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  have hj34 : j ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢; omega
  obtain ⟨rfl, homega⟩ := MCELL_ID_OMEGA_LIST_N V i j ul vl hp hs hul hvl heq hnel hi34 hj34
  have htrunc := p15w1_trunc_set_eq V i ul vl hp hs hul hvl heq hnel hi
  have hω2 : omegaListN V ul 2 = omegaListN V vl 2 :=
    homega 2 ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega, by omega⟩
  have hω3 : omegaListN V ul 3 = omegaListN V vl 3 :=
    homega 3 ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega, le_rfl⟩
  have hhdmem : ∀ (L : List V3), L.length = 4 → hdV L ∈ ((truncateSimplex (i - 1) L).toFinset : Set
    V3) := fun L hL => by
    have hik : i - 1 < L.length := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      omega
    rw [← HD_TRUNCATE_SIMPLEX L (i - 1) hik]
    exact HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX (i - 1) L hik]; omega)
  have humem : hdV ul ∈ ((truncateSimplex 2 vl).toFinset : Set V3) :=
    TRUNCATE_SIMPLEX_SUBSET vl 2 (i - 1)
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
      (by rw [hvl.1]; omega) (htrunc ▸ hhdmem ul hul.1)
  have hvdmem : hdV vl ∈ ((truncateSimplex 2 ul).toFinset : Set V3) :=
    TRUNCATE_SIMPLEX_SUBSET ul 2 (i - 1)
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
      (by rw [hul.1]; omega) (htrunc.symm ▸ hhdmem vl hvl.1)
  by_cases hbu : hl (truncateSimplex 2 ul) < Real.sqrt 2
  · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
    · exact p15w1_mxi_eq_of_lt V ul vl hp hul hvl hω2 hω3 hbu hbv humem
    · exact (p15w1_mxi_mixed_contra V ul vl hp hul hvl hω2 hvdmem hbu (le_of_not_gt hbv)).elim
  · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
    · exact (p15w1_mxi_mixed_contra V vl ul hp hvl hul hω2.symm humem hbv (le_of_not_gt hbu)).elim
    · simp only [mxi, ite_eq_left (le_of_not_gt hbu), ite_eq_left (le_of_not_gt hbv), hω2]

/-- marchal3.hl:1636 `MCELL_ID_MXI`. -/
theorem MCELL_ID_MXI (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl) (hhd : hdV ul = hdV vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl := by
  let _ := hhd
  exact p15w1_mxi_2_main V i j ul vl hp hs hul hvl heq hnel hi hj

/-- Flyspeck (`marchal3.hl:4172` `MCELL_ID_MXI_2`): `mxi` rigidity without requiring `hdV ul = hdV
vl`. -/
theorem MCELL_ID_MXI_2 (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl :=
  p15w1_mxi_2_main V i j ul vl hp hs hul hvl heq hnel hi hj

end Kepler.Text
end
