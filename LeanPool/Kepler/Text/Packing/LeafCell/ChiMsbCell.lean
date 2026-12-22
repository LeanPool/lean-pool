/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Defs, ArclengthMono, ChiMsbCell
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.GammaXBounds
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Trig.SphereKit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Leaf Cells: Core Definitions and Cell-Cluster Parameters

Defines `leaf`, `stem`, `reEqvl`, `conv0`, the leaf-cell parameter choice functions
(`ccPe1`, `ccPe2`, `ccUh`, `ccKe`, `ccA0`, `ccCell`), `FACET_OF_SEGMENT`,
`CC_PE_FACET_OF`, `NWVRFMF`, `arcLength`, `selectd`, `complexDot`, `normalize`,
and `SUM_GAMMAX_LMFUN_ESTIMATE_concl`.
-/

@[expose] public section

/-! ### Section: `Defs` -/
section
namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

theorem det3_of (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = Matrix.det (Matrix.of ![a, b, c]) := rfl

/-- Two-dimensional packing simplex satisfying the strict square-root-of-two height bound. -/
def leaf (V : Set V3) (ul : List V3) : Prop := barV V 2 ul ∧ hl ul < Real.sqrt 2

/-- Set of vertices of the one-dimensional truncation of the simplex. -/
def stem (ul : List V3) : Set V3 := ((truncateSimplex 1 ul).toFinset : Set V3)

/-- Equivalence of real coefficients up to multiplication by a positive scalar. -/
def reEqvl (a b : ℝ) : Prop := ∃ t : ℝ, 0 < t ∧ a = t * b

/-- Positive affine hull on the supplied generating set. -/
def conv0 (S : Set V3) : Set V3 := affGt ∅ S

theorem FACET_OF_SEGMENT (a b : V3) (h : a ≠ b) :
    FacetOf {a} (segment ℝ a b) := by
  refine ⟨faceOf_sing.2 ((EXTREME_POINT_OF_SEGMENT a b a).2 (Or.inl rfl)), by simp, ?_⟩
  rw [affDim_singleton, (affDim_segment a b).2 h]
  norm_num

theorem NWVRFMF {V : Set V3} {ul : List V3} {p : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul)
    (hf : FacetOf {p} (voronoiList V ul)) :
    ∃ vl, barV V 3 vl ∧ truncateSimplex 2 vl = ul ∧ omegaList V vl = p := by
  obtain ⟨vl, hF, hbar3, htr⟩ := (IDBEZAL V ul 2 {p} hs hp hl'.1 (by norm_num)).1 hf
  have hom : omegaList V vl ∈ voronoiList V vl := OMEGA_LIST_IN_VORONOI_LIST V vl 3 hbar3
  exact ⟨vl, hbar3, htr, Set.mem_singleton_iff.1 (hF ▸ hom)⟩

/-! ## Private helpers for `cc_pe_exists` -/

private theorem p18cc_vectorSpan_triple_le (a b c : V3) :
    vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({a - b, a - c} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert a _), Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with rfl | rfl | rfl
  · simp
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem p18cc_COPLANAR_IMP_AFF_DIM {s : Set V3} (h : Coplanar s) : affDim s ≤ 2 := by
  obtain ⟨u, v, w, hsub⟩ := h
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [affDim_empty]
  · exact (affDim_mono hsub hne).trans ((affDim_affineSpan _).le.trans (affDim_triple_le u v w))

private theorem p18cc_YBZFUPO {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) :
    ∃ p1 p2 : V3, voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧ p1 ≠ p2 ∧
      ∀ f, FacetOf f (voronoiList V ul) → f = {p1} ∨ f = {p2} := by
  have hdim : affDim (voronoiList V ul) = 1 := by
    have := AFF_DIM_VORONOI_LIST V ul 2 hl'.1; omega
  obtain ⟨F, hFfin, hFconv⟩ := POLYTOPE_VORONOI_LIST_BARV V ul 2 hp hs hl'.1
  have hface := FaceOf.refl (CONVEX_VORONOI_LIST V ul)
  obtain ⟨a, b, hab⟩ := EXPAND_EDGE_POLYTOPE ⟨F, hFfin, hFconv.symm⟩
    ⟨hface.1, hface.2.1, hface.2.2⟩ hdim
  have hne : a ≠ b := fun he => by
    subst he; rw [hab, segment_same, affDim_singleton] at hdim; norm_num at hdim
  refine ⟨a, b, hab.trans (convexHull_pair a b).symm, hne, fun f hf => ?_⟩
  rw [hab] at hf
  obtain ⟨x, rfl⟩ := affDim_eq_zero_iff.mp (show affDim f = 0 by
    have := hf.2.2; rw [(affDim_segment a b).2 hne] at this; omega)
  rcases (EXTREME_POINT_OF_SEGMENT a b x).1 (faceOf_sing.1 hf.1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem p18cc_dist_sq_diff (x a b : V3) :
    (a - b) ⬝ᵥ (2 • x - (a + b)) = ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2 := by
  rw [Kepler.Geom.norm_sq_eq_dot (x - b), Kepler.Geom.norm_sq_eq_dot (x - a)]
  simp only [WithLp.ofLp_sub, dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_comm]
  ring

private theorem p18cc_dist_half_plane (x a b : V3) :
    (dist x a ≤ dist x b ↔ 0 ≤ (a - b) ⬝ᵥ (2 • x - (a + b))) ∧
    (dist x a = dist x b ↔ (a - b) ⬝ᵥ (2 • x - (a + b)) = 0) ∧
    (dist x a < dist x b ↔ 0 < (a - b) ⬝ᵥ (2 • x - (a + b))) := by
  rw [dist_eq_norm, dist_eq_norm, p18cc_dist_sq_diff]
  have h1 := norm_nonneg (x - a)
  have h2 := norm_nonneg (x - b)
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩

private theorem p18cc_FUZBZGI_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (ul.toFinset : Set V3) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1) :
    0 < t2 := by
  have hlen : ul.length = 3 := hl'.1.1
  have hfac1 : FacetOf {p1} (voronoiList V ul) := by
    rw [hv, convexHull_pair]; exact FACET_OF_SEGMENT p1 p2 hne
  obtain ⟨vl, hbar3, htr, hom⟩ := NWVRFMF hp hs hl' hfac1
  have hvl4 : vl.length = 4 := hbar3.1
  have hsub : (ul.toFinset : Set V3) ⊆ (vl.toFinset : Set V3) :=
    htr ▸ SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET vl 2 (by omega)
  have hhdvmem : hdV vl ∈ (vl.toFinset : Set V3) := HD_IN_SET_OF_LIST vl (by omega)
  have helV3mem : elV vl 3 ∈ (vl.toFinset : Set V3) := by
    rw [show elV vl 3 = vl[3] from List.getD_eq_getElem (l := vl) (0 : V3) (by omega)]
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
  have helV3V : elV vl 3 ∈ V := BARV_SUBSET V 3 vl hbar3 helV3mem
  have helV3notin : elV vl 3 ∉ (ul.toFinset : Set V3) := by
    intro hmem
    have hspec : (truncateSimplex 2 vl).length = 3 ∧ initialSublist (truncateSimplex 2 vl) vl :=
      Classical.epsilon_spec (p := fun xl : List V3 => xl.length = 3 ∧ initialSublist xl vl)
        ⟨vl.take 3, List.length_take_of_le (by omega),
          ⟨vl.drop 3, (List.take_append_drop 3 vl).symm⟩⟩
    obtain ⟨yl, hyl⟩ := hspec.2
    have hyl1 : yl.length = 1 := by have := congrArg List.length hyl; simp at this; omega
    obtain ⟨y, rfl⟩ : ∃ y, yl = [y] := by
      rcases yl with _ | ⟨y, _ | _⟩
      · simp at hyl1
      · exact ⟨y, rfl⟩
      · simp at hyl1
    have hy3 : elV vl 3 = y := by
      change vl.getD 3 0 = y
      rw [hyl, List.getD_append_right _ _ _ _ (by omega), hspec.1]; simp
    have hsub' : (vl.toFinset : Set V3) ⊆ (ul.toFinset : Set V3) := fun x hx => by
      rw [Finset.mem_coe, List.mem_toFinset, hyl, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (htr ▸ hx))
      · exact hy3 ▸ hmem
    have h1 := MHFTTZN1 V vl 3 hp hbar3
    have h2 := MHFTTZN1 V ul 2 hp hl'.1
    rw [Set.Subset.antisymm hsub' hsub] at h1; omega
  have hcirc : circumcenter (vl.toFinset : Set V3) = p1 := by
    obtain ⟨a, hcell, hca, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V vl hp hs hbar3
    have hmem : omegaList V vl ∈ voronoiList V vl := OMEGA_LIST_IN_VORONOI_LIST V vl 3 hbar3
    rw [hcell, Set.mem_singleton_iff] at hmem
    rw [← hca, ← hmem, hom]
  have hd1 : (hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3)) = 0 := by
    refine (p18cc_dist_half_plane p1 (hdV ul) (elV vl 3)).2.1.mp ?_
    have hhdveq : hdV vl = hdV ul := by
      have := HD_TRUNCATE_SIMPLEX vl 2 (by omega); rw [htr] at this; exact this.symm
    rw [← hcirc, ← hhdveq]
    exact (HL_PROPERTIES V vl 3 hp hbar3 (hdV vl) hhdvmem).trans
      (HL_PROPERTIES V vl 3 hp hbar3 (elV vl 3) helV3mem).symm
  have hd2 : 0 ≤ (hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3)) := by
    refine (p18cc_dist_half_plane p2 (hdV ul) (elV vl 3)).1.mp ?_
    have hp2mem : p2 ∈ voronoiList V ul := hv ▸ IN_SET_IMP_IN_CONVEX_HULL_SET p2 {p1, p2} (by simp)
    exact VORONOI_LIST_SUBSET_VORONOI_CLOSED V ul (by omega) hp2mem (elV vl 3) helV3V
  have hXY := XYOFCGX V (ul.toFinset : Set V3) (circumcenter (ul.toFinset : Set V3)) hp
    (BARV_SUBSET V 2 ul hl'.1) (BARV_AFFINE_INDEPENDENT V ul 2 hp hl'.1) rfl hl'.2
    (hdV ul) (elV vl 3) (HD_IN_SET_OF_LIST ul (by omega)) ⟨helV3V, helV3notin⟩
  have hposdot : 0 < (hdV ul - elV vl 3) ⬝ᵥ (2 • circumcenter (ul.toFinset : Set V3) - (hdV ul + elV
    vl 3)) :=
    (p18cc_dist_half_plane _ _ _).2.2.mp (by rwa [dist_comm _ (hdV ul), dist_comm _ (elV vl 3)])
  have hvec : 2 • circumcenter (ul.toFinset : Set V3) - (hdV ul + elV vl 3) =
      t1 • (2 • p1 - (hdV ul + elV vl 3)) + t2 • (2 • p2 - (hdV ul + elV vl 3)) := by
    rw [hc, show t1 = 1 - t2 by linarith]; module
  have hvecPi : (2 • (circumcenter (ul.toFinset : Set V3)).ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp))
    =
      t1 • (2 • p1.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)) +
      t2 • (2 • p2.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)) := by
    simpa using congrArg WithLp.ofLp hvec
  have hdot : (hdV ul - elV vl 3) ⬝ᵥ (2 • circumcenter (ul.toFinset : Set V3) - (hdV ul + elV vl 3))
    =
      t1 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3))) +
      t2 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3))) := by
    rw [hvecPi, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hdot, hd1, mul_zero, zero_add] at hposdot
  nlinarith

private theorem p18cc_CHI_MSB_ADDITIVE (ul : List V3) (p1 p2 : V3) (t1 t2 : ℝ) (ht : t1 + t2 = 1) :
    chiMsb ul (t1 • p1 + t2 • p2) = t1 * chiMsb ul p1 + t2 * chiMsb ul p2 := by
  have key : t1 • p1 + t2 • p2 - ul[0]! = t1 • (p1 - ul[0]!) + t2 • (p2 - ul[0]!) := by
    rw [show t1 = 1 - t2 by linarith]; module
  simp only [chiMsb]
  rw [key, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

private theorem p18cc_AFFINE_IMP_CHI_MSB_0 (ul : List V3) (p : V3) (hlen : ul.length = 3)
    (hp : p ∈ affineSpan ℝ (ul.toFinset : Set V3)) : chiMsb ul p = 0 := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  have hset : ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by ext; simp
  rw [hset] at hp
  have hdir : (p -ᵥ a : V3) ∈ vectorSpan ℝ ({a, b, c} : Set V3) :=
    direction_affineSpan ℝ ({a, b, c} : Set V3) ▸
      AffineSubspace.vsub_mem_direction hp (mem_affineSpan ℝ (by simp))
  obtain ⟨r2, r3, hv2⟩ := Submodule.mem_span_pair.1 (p18cc_vectorSpan_triple_le a b c hdir)
  have hrow : ((p - a : V3) : Fin 3 → ℝ) =
      (-r2) • ((b - a : V3) : Fin 3 → ℝ) + (-r3) • ((c - a : V3) : Fin 3 → ℝ) := by
    change WithLp.ofLp (p -ᵥ a) = _
    rw [← hv2]; ext i; simp [Pi.sub_apply]; ring
  have hdet : chiMsb [a, b, c] p =
      Matrix.det ![((p - a : V3) : Fin 3 → ℝ), ((b - a : V3) : Fin 3 → ℝ),
        ((c - a : V3) : Fin 3 → ℝ)] := by
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [dotProduct_comm, triple_product_eq_det]
  rw [hdet, hrow]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem p18cc_JDHAWAY_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (ul.toFinset : Set V3) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (ht2 : 0 < t2) : chiMsb ul p1 ≠ 0 := by
  intro hchi
  have hlen : ul.length = 3 := hl'.1.1
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  have hcop : Coplanar (insert p1 ([a, b, c].toFinset : Set V3)) := by
    have hins : insert p1 ([a, b, c].toFinset : Set V3) = ({a, b, c, p1} : Set V3) := by
      ext; simp; tauto
    rw [hins]; by_contra hnc
    exact coplanar_cross_dot a b c p1 hnc (by simpa [chiMsb] using hchi)
  have haff : p1 ∈ (affineSpan ℝ ([a, b, c].toFinset : Set V3) : Set V3) := by
    by_contra hcon
    have hdim := MHFTTZN1 V [a, b, c] 2 hp hl'.1
    have hins := affDim_insert_of_notMem ⟨a, by simp⟩ hcon
    have hle := p18cc_COPLANAR_IMP_AFF_DIM hcop
    omega
  have hv2 : p1 ∈ (affineSpan ℝ (voronoiList V [a, b, c]) : Set V3) := by
    rw [hv, affineSpan_convexHull]; exact mem_affineSpan ℝ (by simp)
  have hmem : p1 ∈ (affineSpan ℝ (voronoiList V [a, b, c]) : Set V3) ∩
      (affineSpan ℝ ([a, b, c].toFinset : Set V3) : Set V3) := ⟨hv2, haff⟩
  rw [MHFTTZN3 V [a, b, c] 2 hp hl'.1, Set.mem_singleton_iff] at hmem
  have hz2 : t2 • p1 = t2 • p2 := by
    have h1 : t1 • p1 + t2 • p1 = t1 • p1 + t2 • p2 := by rw [← add_smul, hts, one_smul, ← hc, ←
      hmem]
    exact add_left_cancel h1
  exact hne (smul_right_injective V3 ht2.ne' hz2)

/-! ## Leaf-cell parameter existence and definitions -/

theorem cc_pe_exists (V : Set V3) (ul : List V3) :
    ∃ p1 p2 : V3, Packing V → saturated V → leaf V ul →
      voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧ p1 ≠ p2 ∧
        0 < chiMsb ul p1 := by
  by_cases hcond : Packing V ∧ saturated V ∧ leaf V ul
  · obtain ⟨hp, hs, hhl⟩ := hcond
    obtain ⟨q1, q2, hv, hne, -⟩ := p18cc_YBZFUPO hp hs hhl
    have hspan : circumcenter (ul.toFinset : Set V3) ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) :=
      by
      have h0 : circumcenter (ul.toFinset : Set V3) ∈ ({circumcenter (ul.toFinset : Set V3)} : Set
        V3) := rfl
      rw [← MHFTTZN3 V ul 2 hp hhl.1] at h0; exact h0.1
    rw [hv, affineSpan_convexHull] at hspan
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hspan
    have hcc : circumcenter (ul.toFinset : Set V3) = (1 - r) • q1 + r • q2 := by
      rw [← hr, AffineMap.lineMap_apply_module]
    have ht2 : 0 < r := p18cc_FUZBZGI_0 hp hs hhl hv hne hcc (by ring)
    have hv' : voronoiList V ul = convexHull ℝ ({q2, q1} : Set V3) := by rw [hv, Set.pair_comm]
    have ht1 : 0 < 1 - r := p18cc_FUZBZGI_0 hp hs hhl hv' hne.symm (by rw [hcc]; abel) (by ring)
    by_cases hchi : 0 < chiMsb ul q1
    · exact ⟨q1, q2, fun _ _ _ => ⟨hv, hne, hchi⟩⟩
    · have hn0 := p18cc_JDHAWAY_0 hp hhl hv hne hcc (by ring) ht2
      have hlt : chiMsb ul q1 < 0 := lt_of_le_of_ne (le_of_not_gt hchi) hn0
      have hz := p18cc_AFFINE_IMP_CHI_MSB_0 ul (circumcenter (ul.toFinset : Set V3)) hhl.1.1
        (BARV_CIRCUMCENTER_EXISTS V ul 2 hp hhl.1)
      have hadd := p18cc_CHI_MSB_ADDITIVE ul q1 q2 (1 - r) r (by ring)
      rw [← hcc, hz] at hadd
      exact ⟨q2, q1, fun _ _ _ => ⟨hv', hne.symm, by nlinarith⟩⟩
  · exact ⟨0, 0, fun hp hs hl' => absurd ⟨hp, hs, hl'⟩ hcond⟩

/-- Voronoi segment endpoint where the leaf comparison function is positive. -/
noncomputable def ccPe1 (V : Set V3) (ul : List V3) : V3 :=
  Classical.choose (cc_pe_exists V ul)

/-- Other endpoint of the leaf's Voronoi segment. -/
noncomputable def ccPe2 (V : Set V3) (ul : List V3) : V3 :=
  Classical.choose (Classical.choose_spec (cc_pe_exists V ul))

theorem CC_PE_FACET_OF {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    FacetOf {ccPe1 V ul} (voronoiList V ul) := by
  obtain ⟨hhull, hne, -⟩ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs
    hl'
  rw [hhull, convexHull_pair]
  exact FACET_OF_SEGMENT _ _ hne

theorem cc_uh_exists (V : Set V3) (ul : List V3) :
    ∃ vl : List V3, Packing V → saturated V → leaf V ul →
      barV V 3 vl ∧ truncateSimplex 2 vl = ul ∧ omegaList V vl = ccPe1 V ul := by
  by_cases hx : Packing V ∧ saturated V ∧ leaf V ul
  · obtain ⟨hp, hs, hl'⟩ := hx
    obtain ⟨vl, hbar, htr, hom⟩ := NWVRFMF hp hs hl' (CC_PE_FACET_OF hp hs hl')
    exact ⟨vl, fun _ _ _ => ⟨hbar, htr, hom⟩⟩
  · exact ⟨[0, 0, 0, 0], fun hp hs hl' => absurd ⟨hp, hs, hl'⟩ hx⟩

/-- Choose the three-dimensional simplex extending the leaf at its selected endpoint. -/
noncomputable def ccUh (V : Set V3) (ul : List V3) : List V3 :=
  Classical.choose (cc_uh_exists V ul)

/-- Select the cell type using the height of the extending simplex. -/
def ccKe (V : Set V3) (ul : List V3) : ℕ :=
  if hl (ccUh V ul) < Real.sqrt 2 then 4 else 3

/-- Open affine side of the plane spanned by the simplex truncation. -/
def ccA0 (ul : List V3) : Set V3 := affGt {ul[0]!, ul[1]!} {ul[2]!}

/-- Marchal cell selected for the leaf and its extension. -/
def ccCell (V : Set V3) (ul : List V3) : Set V3 := mcell (ccKe V ul) V (ccUh V ul)

/-- Angle opposite the third side of a triangle with the supplied lengths. -/
noncomputable def arcLength (a b c : ℝ) : ℝ :=
  Real.pi / 2 +
    atn2 (Real.sqrt (upsX (a * a) (b * b) (c * c))) (c * c - a * a - b * b)

open Classical in
/-- Choose a witness of the predicate when one exists, with a default otherwise. -/
def selectd {α : Type*} [Nonempty α] (P : α → Prop) (d : α) : α :=
  if ∃ r, P r then Classical.epsilon P else d

/-- Real Euclidean inner product under the complex-plane representation. -/
def complexDot (z1 z2 : ℂ) : ℝ := z1.re * z2.re + z1.im * z2.im

/-- Scale a vector by the inverse of its Euclidean norm. -/
noncomputable def normalize (v : V3) : V3 := (‖v‖ : ℝ)⁻¹ • v

/-- Quadratic lower bound on the total modified Marchal-cell score within a ball. -/
def SUM_GAMMAX_LMFUN_ESTIMATE_concl : Prop :=
  ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V → 1 ≤ r →
    cellClusterInequality V → TSKAJXY_statement →
    c * r ^ 2 ≤ setSum {X | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
      (fun X => gammaX V X lmfun)

end

end Kepler.Text
end

/-! ### Section: `ArclengthMono` -/
section
/-!
# Leaf Cells: Spherical Arclength Monotonicity and Planar Geometry

Flyspeck source: `packing/YSSKQOY.hl` and `packing/leaf_cell.hl` (generic lemmas).
-/

namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

/-! ## Azimuth–affine bridge kit -/

theorem pa18_toFinset3 {v0 v1 w : V3} (h01 : v0 ≠ v1) (h0w : v0 ≠ w) (h1w : v1 ≠ w)
    (hfin : ({v0, v1} ∪ {w} : Set V3).Finite) :
    hfin.toFinset = insert v0 (insert v1 ({w} : Finset V3)) := by
  have _ := h01; have _ := h0w; have _ := h1w; ext z; simp; tauto

private theorem pa18_collinear3_line_affGe {v0 v1 w x : V3} (hcolx : Collinear3 v0 v1 x)
    (hw : ¬Collinear3 v0 v1 w) : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 := ne₁₂_of_not_collinear hw
  have h0w := ne₁₃_of_not_collinear hw
  have h1w := ne₂₃_of_not_collinear hw
  have hfin : ({v0, v1} ∪ {w} : Set V3).Finite := Set.toFinite _
  obtain ⟨c, hc⟩ := (collinear3_iff_smul h01.symm).1 hcolx
  have hv0 : v0 ∉ insert v1 ({w} : Finset V3) := by simp [h01, h0w]
  have hv1 : v1 ∉ ({w} : Finset V3) := by simp [h1w]
  refine ⟨fun z => if z = v0 then 1 - c else if z = v1 then c else 0, hfin, ?_, ?_, ?_⟩
  · rw [pa18_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp only [ite_true, h01.symm, h0w.symm, h1w.symm, ite_false, zero_smul, add_zero]
    linear_combination (norm := module) hc
  · intro z hz; rw [Set.mem_singleton_iff.1 hz]; simp [h0w.symm, h1w.symm]
  · rw [pa18_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp [h01.symm, h0w.symm, h1w.symm]

/-- A point of `affGe {v0,v1} {w}` off the base line lies in `affGt`. -/
theorem pa18_affGe_affGt_of_ncol {v0 v1 w x : V3} (hw : ¬Collinear3 v0 v1 w)
    (hx : ¬Collinear3 v0 v1 x) (hmem : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3)) :
    x ∈ affGt ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 := ne₁₂_of_not_collinear hw
  have h0w := ne₁₃_of_not_collinear hw
  have h1w := ne₂₃_of_not_collinear hw
  have hv0 : v0 ∉ insert v1 ({w} : Finset V3) := by simp [h01, h0w]
  have hv1 : v1 ∉ ({w} : Finset V3) := by simp [h1w]
  obtain ⟨f, hf, hvec, hpos, hone⟩ := hmem
  have hvec3 := hvec
  have hone3 := hone
  rw [pa18_toFinset3 h01 h0w h1w hf, Finset.sum_insert hv0, Finset.sum_insert hv1,
    Finset.sum_singleton] at hvec3 hone3
  refine ⟨f, hf, hvec, fun z hz => ?_, hone⟩
  obtain rfl := Set.mem_singleton_iff.1 hz
  refine lt_of_le_of_ne (hpos z rfl) fun hfw => hx ?_
  rw [← hfw, zero_smul, add_zero] at hvec3
  rw [← hfw, add_zero] at hone3
  refine (collinear3_iff_smul h01.symm).2 ⟨f v1, ?_⟩
  have h2 : (f v0 + f v1 - 1) • v0 = 0 := by rw [hone3, sub_self, zero_smul]
  linear_combination (norm := module) hvec3 + h2

theorem pa18_azim_zero_affGe {v0 v1 w x : V3} (hw : ¬Collinear3 v0 v1 w) :
    azim v0 v1 w x = 0 ↔ x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  by_cases hcolx : Collinear3 v0 v1 x
  · exact ⟨fun _ => pa18_collinear3_line_affGe hcolx hw, fun _ => by simp [azim, hcolx]⟩
  · constructor
    · intro h0
      obtain ⟨f, hf, hvec, hpos, hone⟩ := (azim_eq_zero_iff_alt hw hcolx).1 h0
      exact ⟨f, hf, hvec, fun z hz => (hpos z hz).le, hone⟩
    · intro hmem
      exact (azim_eq_zero_iff_alt hw hcolx).2 (pa18_affGe_affGt_of_ncol hw hcolx hmem)

/-! ## `YSSKQOY.hl`: general, complex, cardinality, and arclength lemmas -/

/-! ## Planar geometry, `reEqvl`, and affine dimension -/

/-- HOL `plane` (collect_geom.hl:217-218). -/
def Plane (x : Set V3) : Prop :=
  ∃ u v w : V3, ¬Collinear3 u v w ∧ x = affineSpan ℝ {u, v, w}

/-- HOL `coplanar_alt` (collect_geom.hl:222). -/
def CoplanarAlt (S : Set V3) : Prop := ∃ x : Set V3, Plane x ∧ S ⊆ x

private theorem pa18_exists_notMem_span_single (d : V3) :
    ∃ e : V3, e ∉ Submodule.span ℝ ({d} : Set V3) := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({d} : Set V3)) ≤ 1 :=
    (finrank_span_le_card (R := ℝ) (M := V3) (s := ({d} : Set V3))).trans (by simp)
  refine SetLike.exists_notMem_of_ne_top _ fun htop => ?_
  have h3 : Module.finrank ℝ (⊤ : Submodule ℝ V3) = 3 := by
    rw [finrank_top]; exact finrank_euclideanSpace_fin
  rw [htop] at h1; omega

/-- HOL `coplanar_eq_coplanar_alt` (leaf_cell.hl:23-27). -/
theorem coplanar_eq_coplanar_alt {s : Set V3} : Coplanar s ↔ CoplanarAlt s := by
  refine ⟨?_, fun ⟨_, ⟨u, v, w, _, rfl⟩, hsub⟩ => ⟨u, v, w, hsub⟩⟩
  rintro ⟨u, v, w, hsub⟩
  by_cases hnc : Collinear3 u v w
  · obtain ⟨p₀, d, hd⟩ := (collinear_iff_exists_forall_eq_smul_vadd ({u, v, w} : Set V3)).mp hnc
    have mk_plane : ∀ {a b : V3}, a ≠ 0 → b ∉ Submodule.span ℝ ({a} : Set V3) →
        ¬Collinear3 p₀ (p₀ + a) (p₀ + b) := fun {a b} ha hb hcol => by
      obtain ⟨c₀, hc₀⟩ := (collinear3_iff_smul (show p₀ + a ≠ p₀ by simpa using ha)).mp hcol
      exact hb (Submodule.mem_span_singleton.2 ⟨c₀, by simpa using hc₀.symm⟩)
    rcases eq_or_ne d 0 with rfl | hdne
    · obtain ⟨e, he⟩ := pa18_exists_notMem_span_single (0 : V3)
      have he0 : e ≠ 0 := fun h0 => he (by rw [h0]; exact Submodule.zero_mem _)
      obtain ⟨f, hf⟩ := pa18_exists_notMem_span_single e
      refine ⟨affineSpan ℝ ({p₀, p₀ + e, p₀ + f} : Set V3),
        ⟨p₀, p₀ + e, p₀ + f, mk_plane he0 hf, rfl⟩, hsub.trans ?_⟩
      refine affineSpan_mono ℝ fun q hq => ?_
      obtain ⟨c, hc⟩ := hd q hq; simp [hc]
    · obtain ⟨e, he⟩ := pa18_exists_notMem_span_single d
      refine ⟨affineSpan ℝ ({p₀, p₀ + d, p₀ + e} : Set V3),
        ⟨p₀, p₀ + d, p₀ + e, mk_plane hdne he, rfl⟩, hsub.trans ?_⟩
      have hpair : affineSpan ℝ ({p₀, p₀ + d} : Set V3) ≤
          affineSpan ℝ ({p₀, p₀ + d, p₀ + e} : Set V3) :=
        affineSpan_mono ℝ (by intro x hx; rcases hx with rfl | rfl <;> simp)
      refine affineSpan_le_of_subset_coe fun q hq => hpair ?_
      obtain ⟨c, hc⟩ := hd q hq
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.2
        ⟨c, by simp [hc, AffineMap.lineMap_apply]⟩
  · exact ⟨affineSpan ℝ ({u, v, w} : Set V3), ⟨u, v, w, hnc, rfl⟩, hsub⟩

/-- HOL `COPLANAR_IMP_AFF_DIM` (leaf_cell.hl:209-226). -/
theorem COPLANAR_IMP_AFF_DIM {s : Set V3} (h : Coplanar s) : affDim s ≤ 2 := by
  obtain ⟨u, v, w, hsub⟩ := h
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [affDim_empty]
  · exact (affDim_mono hsub hne).trans ((affDim_affineSpan _).le.trans (affDim_triple_le u v w))

/-- HOL `NOT_COLLINEAR_AFF_DIM2` (leaf_cell.hl:3913-3926). -/
theorem NOT_COLLINEAR_AFF_DIM2 (a b c : V3) (h : ¬Collinear3 a b c) :
    affDim {a, b, c} = 2 := by
  have hle := affDim_triple_le a b c
  have hgt : 1 < Module.finrank ℝ (vectorSpan ℝ {a, b, c}) := by
    by_contra h1; exact h ((collinear_iff_finrank_le_one (s := {a, b, c})).2 (by omega))
  have hne : ({a, b, c} : Set V3).Nonempty := ⟨a, by simp⟩
  rw [affDim_of_nonempty hne] at hle ⊢
  omega

/-- HOL `COPLANAR_INSERT` (leaf_cell.hl:227-240). -/
theorem COPLANAR_INSERT {s : Set V3} (p : V3) (h : affDim s = 2)
    (hc : Coplanar (insert p s)) : p ∈ affineSpan ℝ s := by
  by_contra hcon
  have hne : s.Nonempty := Set.nonempty_iff_ne_empty.2 fun h0 => by simp [h0, affDim_empty] at h
  have hle := COPLANAR_IMP_AFF_DIM hc
  rw [affDim_insert_of_notMem hne hcon, h] at hle
  norm_num at hle

/-- HOL `COPLANAR_UNION` (leaf_cell.hl:241-303). -/
theorem COPLANAR_UNION {P Q : Set V3} {a b : V3} (hP : P ≠ ∅) (hQ : Q ≠ ∅)
    (h1 : ∀ p ∈ P, ¬Collinear3 p a b) (h2 : ∀ q ∈ Q, ¬Collinear3 q a b)
    (h3 : ∀ p ∈ P, ∀ q ∈ Q, Coplanar ({p, q, a, b} : Set V3)) :
    Coplanar (P ∪ Q ∪ {a, b} : Set V3) := by
  obtain ⟨x, hxP⟩ := Set.nonempty_iff_ne_empty.2 hP
  obtain ⟨y, hyQ⟩ := Set.nonempty_iff_ne_empty.2 hQ
  have hdim := NOT_COLLINEAR_AFF_DIM2 x a b (h1 x hxP)
  have hdim' := NOT_COLLINEAR_AFF_DIM2 y a b (h2 y hyQ)
  have hyMem : y ∈ (affineSpan ℝ ({x, a, b} : Set V3) : Set V3) :=
    COPLANAR_INSERT y hdim (by
      rw [show ({y, x, a, b} : Set V3) = {x, y, a, b} from by ext; simp; tauto]
      exact h3 x hxP y hyQ)
  have hspanle : affineSpan ℝ ({y, a, b} : Set V3) ≤ affineSpan ℝ ({x, a, b} : Set V3) :=
    affineSpan_le_of_subset_coe fun w hw => by
      rcases hw with rfl | rfl | rfl
      · exact hyMem
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
  refine ⟨x, a, b, fun z hz => ?_⟩
  rcases hz with (hz | hz) | hz
  · exact hspanle (COPLANAR_INSERT z hdim' (h3 z hz y hyQ))
  · exact COPLANAR_INSERT z hdim (by
      rw [show ({z, x, a, b} : Set V3) = {x, z, a, b} from by ext; simp; tauto]
      exact h3 x hxP z hz)
  · exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem x hz)

/-- HOL `CONNECTED_SEGMENT_NOT_COVERED` (leaf_cell.hl:304-327). -/
theorem CONNECTED_SEGMENT_NOT_COVERED {A B : Set V3} {a b : V3}
    (hA : IsOpen A) (hB : IsOpen B) (ha : a ∈ A) (hb : b ∈ B) (hd : A ∩ B = ∅) :
    ∃ x, x ∈ segment ℝ a b ∧ x ∉ A ∧ x ∉ B := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : segment ℝ a b ⊆ A ∪ B := fun y hy =>
    if hyA : y ∈ A then Or.inl hyA else Or.inr (hcon y hy hyA)
  obtain ⟨_, _, hxAB⟩ := (convex_segment a b).isPreconnected A B hA hB hsub
    ⟨a, left_mem_segment ℝ a b, ha⟩ ⟨b, right_mem_segment ℝ a b, hb⟩
  rw [hd] at hxAB; exact hxAB

/-- HOL `WEDGE_WEDGE_GE` (leaf_cell.hl:107-153). -/
theorem WEDGE_WEDGE_GE (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) :
    wedgeGe u0 u1 v1 v2 ⊆ wedge u0 u1 v1 v2 ∪ affGe {u0, u1} {v1} ∪
      affGe {u0, u1} {v2} := by
  intro z hz
  by_cases h0 : azim u0 u1 v1 z = 0
  · exact Or.inl (Or.inr ((pa18_azim_zero_affGe h1).1 h0))
  · by_cases hcol : Collinear3 u0 u1 z
    · exact absurd (by simp [azim, hcol] : azim u0 u1 v1 z = 0) h0
    · rcases lt_or_eq_of_le hz.2 with hlt | heq
      · exact Or.inl (Or.inl ⟨hcol, lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm h0), hlt⟩)
      · obtain ⟨f, hf, hvec, hpos, hone⟩ := (azim_eq_azim_iff h1 h2 hcol).1 heq.symm
        exact Or.inr ⟨f, hf, hvec, fun w2 hw2 => (hpos w2 hw2).le, hone⟩

/-- HOL `GBEWYFX` (leaf_cell.hl:328-341). -/
theorem GBEWYFX {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) : ¬Collinear3 ul[0]! ul[1]! ul[2]! := by
  have _ := hs
  have hdim0 : affDim (ul.toFinset : Set V3) = 2 := MHFTTZN1 V ul 2 hp hl'.1
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ul = [a, b, c] := by
    have h3 := hl'.1.1
    rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at h3
    · simp at h3
    · simp at h3
    · exact ⟨a, b, c, rfl⟩
    · simp at h3
  have hset : ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by ext; simp
  rw [hset] at hdim0
  rw [affDim_of_nonempty (⟨a, by simp⟩ : ({a, b, c} : Set V3).Nonempty)] at hdim0
  intro hcol
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at hcol
  have h1 := (collinear_iff_finrank_le_one (s := ({a, b, c} : Set V3))).1 hcol
  omega

end

end Kepler.Text
end

/-! ### Section: `ChiMsbCell` -/
section
/-!
# Leaf Cells: Oriented Determinant (`chiMsb`) and `ccCell` Structure

Flyspeck source: `packing/leaf_cell.hl` (lines 424–1528).
-/

namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

private theorem pa18_initSublist_three {a b c : V3} {zl : List V3}
    (hini : initialSublist zl [a, b, c]) (hz : 0 < zl.length) :
    zl = [a, b, c] ∨ zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl⟩ := hini
  have hlen : zl.length + yl.length = 3 := by
    rw [← List.length_append, ← hyl]
    rfl
  have htake : [a, b, c].take zl.length = zl := hyl.symm ▸ List.take_left
  have hcases : zl.length = 1 ∨ zl.length = 2 ∨ zl.length = 3 := by omega
  rcases hcases with h | h | h
  · rw [h] at htake
    exact Or.inr (Or.inr htake.symm)
  · rw [h] at htake
    exact Or.inr (Or.inl htake.symm)
  · rw [h] at htake
    exact Or.inl htake.symm

theorem pa18_voronoiNondg_congr {V : Set V3} {a b : List V3}
    (hset : (a.toFinset : Set V3) = (b.toFinset : Set V3)) (hlen : a.length = b.length) :
    voronoiNondg V a ↔ voronoiNondg V b := by
  simp only [voronoiNondg, voronoiList, hset, hlen]

theorem ZASUVOR {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V [u0, u1, u2]) :
    leaf V [u1, u0, u2] ∧ stem [u0, u1, u2] = stem [u1, u0, u2] := by
  have _ := hs
  obtain ⟨hbar, hhl⟩ := hl'
  have hset : ([u1, u0, u2].toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by
    ext x; simp; tauto
  have hsetp : ([u1, u0].toFinset : Set V3) = ([u0, u1].toFinset : Set V3) := by
    ext x; simp; tauto
  have hfull : voronoiNondg V [u0, u1, u2] := hbar.2 _ ⟨⟨[], by simp⟩, by simp⟩
  have hbar' : barV V 2 [u1, u0, u2] := ⟨rfl, fun vl ⟨hini, hpos⟩ => by
    rcases pa18_initSublist_three hini hpos with rfl | rfl | rfl
    · exact (pa18_voronoiNondg_congr hset rfl).mpr hfull
    · exact (pa18_voronoiNondg_congr hsetp rfl).mpr (hbar.2 [u0, u1] ⟨⟨[u2], rfl⟩, by simp⟩)
    · refine ⟨by norm_num, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'; · exact hfull.2.1 (by simp)
        · exact absurd hx' (by simp)
      · change affDim (voronoiList V [u1]) + ((1 : ℕ) : ℤ) = 4
        rw [VORONOI_LIST_SING V u1, AFF_DIM_VORONOI_CLOSED V u1 hp]; norm_num⟩
  refine ⟨⟨hbar', by unfold hl; rw [hset]; exact hhl⟩, ?_⟩
  unfold stem
  rw [((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 [u0, u1] [u0, u1, u2]).mpr ⟨⟨[u2], rfl⟩, by simp⟩).1,
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 [u1, u0] [u1, u0, u2]).mpr ⟨⟨[u2], rfl⟩, by simp⟩).1]
  exact hsetp.symm

theorem list3_eq (ul : List V3) (h : ul.length = 3) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h; rfl

theorem list4_eq (ul : List V3) (h : ul.length = 4) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h; rfl

theorem coe_sub18 (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

theorem chiMsb_det (a b c d : V3) :
    chiMsb [a, b, c] d
      = Matrix.det ![((d - a : V3) : Fin 3 → ℝ), ((b - a : V3) : Fin 3 → ℝ),
        ((c - a : V3) : Fin 3 → ℝ)] := by
  have h1 : chiMsb [a, b, c] d
      = ((d - a : V3) : Fin 3 → ℝ) ⬝ᵥ crossProduct ((b - a : V3) : Fin 3 → ℝ)
          ((c - a : V3) : Fin 3 → ℝ) := by
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero]
    exact dotProduct_comm _ _
  rw [h1, triple_product_eq_det]

/-! ## `chiMsb` swap, additivity, convexity, and coplanarity laws -/

theorem chi_msb_swap_01 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [b, a, c] d := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, Pi.sub_apply]
  ring

theorem chi_msb_swap_23 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [a, b, d] c := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, Pi.sub_apply]
  ring

theorem chi_msb_additive_d (a b c d : V3) (t1 t2 t3 t4 : ℝ) (ht : t1 + t2 + t3 + t4 = 1) :
    chiMsb [a, b, c] (t1 • a + t2 • b + t3 • c + t4 • d) = t4 * chiMsb [a, b, c] d := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

theorem CHI_MSB_ADDITIVE (ul : List V3) (p1 p2 : V3) (t1 t2 : ℝ) (ht : t1 + t2 = 1) :
    chiMsb ul (t1 • p1 + t2 • p2) = t1 * chiMsb ul p1 + t2 * chiMsb ul p2 := by
  have key : ((t1 • p1 + t2 • p2 - ul[0]! : V3) : Fin 3 → ℝ)
      = t1 • ((p1 - ul[0]! : V3) : Fin 3 → ℝ) + t2 • ((p2 - ul[0]! : V3) : Fin 3 → ℝ) := by
    funext i
    simp only [coe_sub18, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination ((ul[0]! : Fin 3 → ℝ) i) * ht
  simp only [chiMsb]
  rw [key, dotProduct_add, dotProduct_smul, dotProduct_smul]
  ring

theorem CHI_MSB_CONVEX (ul : List V3) : Convex ℝ {p | 0 ≤ chiMsb ul p} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ chiMsb ul (a • x + b • y)
  rw [CHI_MSB_ADDITIVE ul x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem AFFINE_IMP_CHI_MSB_0 (ul : List V3) (p : V3) (hlen : ul.length = 3)
    (hp : p ∈ affineSpan ℝ (ul.toFinset : Set V3)) : chiMsb ul p = 0 := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ul = [a, b, c] := ⟨_, _, _, list3_eq ul hlen⟩
  have hset : ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by ext t; simp
  rw [hset] at hp
  have hdir : (p -ᵥ a : V3) ∈ vectorSpan ℝ ({a, b, c} : Set V3) := by
    have h := AffineSubspace.vsub_mem_direction hp (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set
      V3)))
    rwa [direction_affineSpan] at h
  have hsub : vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({a - b, a - c} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert a ({b, c} : Set V3)),
      Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx1 | hx1 | hx1
    · rw [hx1]; change a -ᵥ a ∈ _; rw [vsub_self]; exact Submodule.zero_mem _
    · rw [hx1]; exact Submodule.subset_span (Or.inl rfl)
    · rw [hx1]; exact Submodule.subset_span (Or.inr rfl)
  obtain ⟨r2, r3, hv2⟩ := Submodule.mem_span_pair.mp (hsub hdir)
  have hrow : ((p - a : V3) : Fin 3 → ℝ)
      = (-r2) • ((b - a : V3) : Fin 3 → ℝ) + (-r3) • ((c - a : V3) : Fin 3 → ℝ) := by
    have hv' := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hv2
    funext i
    have hi := congrFun hv' i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, coe_sub18, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, vsub_eq_sub] at hi ⊢
    linarith
  rw [chiMsb_det, hrow]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pa18_coplanar_chi_zero {x1 x2 x3 x4 u v w : V3}
    (hsub : ({x1, x2, x3, x4} : Set V3) ⊆ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) :
    crossProduct ((x2 - x1 : V3) : Fin 3 → ℝ) ((x3 - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((x4 - x1 : V3) : Fin 3 → ℝ) = 0 := by
  have hspan : (affineSpan ℝ ({u, v, w} : Set V3)).direction
      ≤ Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert u _),
      Submodule.span_le]
    rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inr rfl)
  have hcoord : ∀ p ∈ ({x1, x2, x3, x4} : Set V3), ∃ α β : ℝ,
      ((p - x1 : V3) : Fin 3 → ℝ) = α • ((v - u : V3) : Fin 3 → ℝ) + β • ((w - u : V3) : Fin 3 → ℝ)
        :=
    fun p hp => by
      obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp (hspan (AffineSubspace.vsub_mem_direction
        (SetLike.mem_coe.mpr (hsub hp)) (SetLike.mem_coe.mpr (hsub (Set.mem_insert x1 _)))))
      exact ⟨α, β, by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, vsub_eq_sub] using
        (congrArg (fun z : V3 => (z : Fin 3 → ℝ)) h).symm⟩
  obtain ⟨α1, α2, hA⟩ := hcoord x2 (by simp)
  obtain ⟨β1, β2, hB⟩ := hcoord x3 (by simp)
  obtain ⟨γ1, γ2, hC⟩ := hcoord x4 (by simp)
  rw [hA, hB, hC]
  set P1 : Fin 3 → ℝ := ((v - u : V3) : Fin 3 → ℝ)
  set P2 : Fin 3 → ℝ := ((w - u : V3) : Fin 3 → ℝ)
  have hlin : crossProduct (α1 • P1 + α2 • P2) (β1 • P1 + β2 • P2)
      = (α1 * β2 - α2 * β1) • crossProduct P1 P2 := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self,
      smul_zero, zero_add, add_zero, smul_smul, ← cross_anticomm P1 P2, smul_neg, sub_smul,
      mul_comm β1 α2, mul_comm β2 α1]
    abel
  rw [hlin, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (crossProduct P1 P2) P1, dotProduct_comm (crossProduct P1 P2) P2,
    dot_self_cross, dot_cross_self, smul_zero, smul_zero, add_zero, smul_zero]

theorem CHI_MSB_COPLANAR (a b c d : V3) :
    Coplanar ({a, b, c, d} : Set V3) ↔ chiMsb [a, b, c] d = 0 :=
  ⟨fun ⟨_, _, _, hsub⟩ => by
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero]
    exact pa18_coplanar_chi_zero hsub,
   fun h => by by_contra hnc; exact coplanar_cross_dot a b c d hnc h⟩

theorem JDHAWAY_1 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    chiMsb ul (circumcenter (ul.toFinset : Set V3)) = 0 := by
  have _ := hs
  exact AFFINE_IMP_CHI_MSB_0 ul _ hl'.1.1 (BARV_CIRCUMCENTER_EXISTS V ul 2 hp hl'.1)

/-! ## `ccCell`, `ccUh`, and `affine_invert` -/

theorem CC_CELL4 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    ccCell V ul = convexHull ℝ ((ccUh V ul).toFinset : Set V3) := by
  have _ := hp; have _ := hs; have _ := hl'
  unfold ccCell ccKe at *
  rw [h4]
  have hif : hl (ccUh V ul) < Real.sqrt 2 := by
    by_contra hc; simp only [hc, ↓reduceIte] at h4; norm_num at h4
  change mcell 4 V (ccUh V ul) = _
  rw [(MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl, mcell4]
  simp only [hif, ↓reduceIte]

theorem CC_KE_34 (V : Set V3) (ul : List V3) : ccKe V ul = 3 ∨ ccKe V ul = 4 := by
  unfold ccKe; split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem pa18_ccUh_spec {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    barV V 3 (ccUh V ul) ∧ truncateSimplex 2 (ccUh V ul) = ul ∧
      omegaList V (ccUh V ul) = ccPe1 V ul :=
  (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'

theorem BARV3_TRUNC2 {V : Set V3} {ul : List V3} (hb : barV V 3 ul) :
    truncateSimplex 2 ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := by
  rw [list4_eq ul hb.1]
  exact ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 2 [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] _).mpr
    ⟨⟨[ul.getD 3 0], rfl⟩, by simp⟩).1

theorem CC_CELL3 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    ccCell V ul = convexHull ℝ (((truncateSimplex 2 (ccUh V ul)).toFinset : Set V3) ∪
      {mxi V (ccUh V ul)}) := by
  have hbar := pa18_ccUh_spec hp hs hl'
  unfold ccCell ccKe at *
  rw [h3]
  have hle : Real.sqrt 2 ≤ hl (ccUh V ul) := le_of_not_gt fun hc => by
    simp only [hc, ↓reduceIte] at h3; norm_num at h3
  have hlt : hl (truncateSimplex 2 (ccUh V ul)) < Real.sqrt 2 := hbar.2.1.symm ▸ hl'.2
  change mcell 3 V (ccUh V ul) = _
  rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3]
  simp only [hlt, hle, and_self, ↓reduceIte]

theorem LIST_OF_CC_UH {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) :
    ccUh V ul = [(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      (ccUh V ul).getD 3 0] :=
  list4_eq _ (pa18_ccUh_spec hp hs hl').1.1

theorem SET_OF_LIST_CC_UH {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) :
    ((ccUh V ul).toFinset : Set V3) = {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, (ccUh V ul).getD 3 0} := by
  rw [LIST_OF_CC_UH hs hp hl']; ext t; simp

theorem CC_CELL34 {V : Set V3} {ul : List V3} {pp : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    ccCell V ul = convexHull ℝ ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pp} : Set V3) := by
  have hbar := pa18_ccUh_spec hp hs hl'
  by_cases h3 : ccKe V ul = 3
  · simp only [h3, ↓reduceIte] at hpp
    rw [CC_CELL3 hp hs hl' h3, hpp, BARV3_TRUNC2 hbar.1]
    congr 1; ext t; simp; tauto
  · have h4 : ccKe V ul = 4 := (CC_KE_34 V ul).resolve_left h3
    simp only [h3, ↓reduceIte] at hpp
    rw [CC_CELL4 hp hs hl' h4, SET_OF_LIST_CC_UH hs hp hl', hpp]

theorem U2_IN_CC_CELL {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 2 0 ∈ ccCell V ul := by
  rw [CC_CELL34 hp hs hl' rfl]
  exact subset_convexHull ℝ _ (by simp)

theorem U2_IN_AFF_GT {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 2 0 ∈ affGt {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0}
      {(ccUh V ul).getD 2 0} := by
  have _ := hp; have _ := hs; have _ := hl'
  set a := (ccUh V ul).getD 0 0
  set b := (ccUh V ul).getD 1 0
  set c := (ccUh V ul).getD 2 0
  have hfin : ({a, b} ∪ {c} : Set V3).Finite := by simp
  refine ⟨fun w => if w = c then (1 : ℝ) else 0, hfin, ?_, fun w hw => by simp
    [Set.mem_singleton_iff.mp hw], ?_⟩
  · rw [Finset.sum_eq_single c (fun _ _ hw => by simp [hw])
      (fun hc => absurd (hfin.mem_toFinset.mpr (Or.inr rfl)) hc)]
    simp
  · rw [Finset.sum_eq_single c (fun _ _ hw => by simp [hw])
      (fun hc => absurd (hfin.mem_toFinset.mpr (Or.inr rfl)) hc)]
    simp

theorem EL_CC_UH {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 0 0 = ul.getD 0 0 ∧ (ccUh V ul).getD 1 0 = ul.getD 1 0 ∧
      (ccUh V ul).getD 2 0 = ul.getD 2 0 := by
  have hb := pa18_ccUh_spec hp hs hl'
  have heq := (BARV3_TRUNC2 hb.1).symm.trans (hb.2.1.trans (list3_eq ul hl'.1.1))
  simpa using heq

theorem NUNRRDS_0 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ccA0 ul ∩ ccCell V ul ≠ ∅ := by
  have hA := U2_IN_AFF_GT hp hs hl'
  have hC := U2_IN_CC_CELL hp hs hl'
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have hget : ul[0]! = ul.getD 0 0 ∧ ul[1]! = ul.getD 1 0 ∧ ul[2]! = ul.getD 2 0 := by
    have h3 := hl'.1.1
    rcases ul with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at h3 ⊢
  have hmem : (ccUh V ul).getD 2 0 ∈ ccA0 ul := by
    unfold ccA0; rw [hget.1, hget.2.1, hget.2.2, ← e0, ← e1, ← e2]; exact hA
  exact Set.nonempty_iff_ne_empty.mp ⟨_, hmem, hC⟩

theorem K4_CHI_MSB_EQVL {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    reEqvl (chiMsb ul ((ccUh V ul).getD 3 0)) (chiMsb ul (ccPe1 V ul)) := by
  have hbar := pa18_ccUh_spec hp hs hl'
  have hQ : 0 < chiMsb ul (ccPe1 V ul) :=
    (Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl').2.2
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have hhl4 : hl (ccUh V ul) < Real.sqrt 2 := by
    unfold ccKe at h4; by_contra hcon; simp only [hcon, ↓reduceIte] at h4; norm_num at h4
  have hmem := XNHPWAB2 V (ccUh V ul) 3 hp hbar.1 hhl4
  rw [SET_OF_LIST_CC_UH hs hp hl', hbar.2.2, CONVEX_HULL_4] at hmem
  obtain ⟨t1, t2, t3, t4, _, _, _, ht4, hsum, hccPe⟩ := hmem
  have key : chiMsb ul (ccPe1 V ul) = t4 * chiMsb ul ((ccUh V ul).getD 3 0) := by
    have hstep : ∀ q : V3, chiMsb ul q = chiMsb [(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V
      ul).getD 2 0] q :=
      fun q => by rw [e0, e1, e2]; conv_lhs => rw [list3_eq ul hl'.1.1]
    rw [hstep (ccPe1 V ul), hstep _, hccPe, chi_msb_additive_d _ _ _ _ _ _ _ _ hsum]
  have ht4pos : 0 < t4 := lt_of_le_of_ne ht4 fun h0 => hQ.ne' (by rw [key, ← h0, zero_mul])
  exact ⟨t4⁻¹, inv_pos.mpr ht4pos, by rw [key]; field_simp⟩

theorem K4_CHI_MSB_POS {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    0 < chiMsb ul ((ccUh V ul).getD 3 0) := by
  have hQ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  obtain ⟨t, ht0, heq⟩ := K4_CHI_MSB_EQVL hp hs hl' h4
  exact heq ▸ mul_pos ht0 hQ.2.2

theorem MXI_BETWEEN {V : Set V3} {ul vl : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3)
    (hv : ccUh V ul = vl) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      mxi V vl = (1 - t) • omegaListN V vl 2 + t • omegaListN V vl 3) ∧
      dist (vl.getD 0 0) (mxi V vl) = Real.sqrt 2 := by
  subst hv
  have hbar := pa18_ccUh_spec hp hs hl'
  have hle : Real.sqrt 2 ≤ hl (ccUh V ul) := le_of_not_gt fun hcon => by
    unfold ccKe at h3; simp only [hcon, ↓reduceIte] at h3; norm_num at h3
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have h2 : hl (truncateSimplex 2 (ccUh V ul)) < Real.sqrt 2 := by
    rw [BARV3_TRUNC2 hbar.1, e0, e1, e2, ← list3_eq ul hl'.1.1]; exact hl'.2
  obtain ⟨s, ⟨u, w, hu, hw, hsum, hpt⟩, hdist, hmxi⟩ :=
    MXI_EXPLICIT V (ccUh V ul) _ _ _ _ hs hp hbar.1 (LIST_OF_CC_UH hs hp hl') h2 hle
  refine ⟨⟨w, hw, by linarith, by rw [← hmxi, ← hpt, show u = 1 - w by linarith]⟩, ?_⟩
  rw [← hmxi, show (ccUh V ul).getD 0 0 = hdV (ccUh V ul) by cases ccUh V ul <;> simp [hdV]]
  exact hdist

end

end Kepler.Text
end
