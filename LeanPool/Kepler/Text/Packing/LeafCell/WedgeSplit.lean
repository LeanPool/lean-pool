/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: CellConvexity, Compatibility, WedgeSplit
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Packing.LeafCell.ChiMsbCell
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.GammaXBounds
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Trig.SphereKit

/-!
# Leaf Cells: Cayley–Menger Coplanarity Bridge and Marchal-Cell Convexity

Flyspeck source: `packing/leaf_cell.hl` (lines 1529–2177) and `Collect_geom2`.
-/

@[expose] public section

/-! ### Section: `CellConvexity` -/
section
namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

/-! ## `cc_cell` non-degeneracy and sign -/

/-- HOL `CELL3_NONDEG` (leaf_cell.hl:1529-1575). -/
theorem CELL3_NONDEG {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    (mxi V (ccUh V ul)) ∉ affineSpan ℝ (ul.toFinset : Set V3) ∧
      0 < chiMsb ul (mxi V (ccUh V ul)) := by
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have hQ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  have hlen4 : (ccUh V ul).length = 4 := hbar.1.1
  have ho3 : omegaListN V (ccUh V ul) 3 = ccPe1 V ul := by
    have : omegaList V (ccUh V ul) = omegaListN V (ccUh V ul) 3 := by simp [omegaList, hlen4]
    exact this ▸ hbar.2.2
  have ho2 : omegaListN V (ccUh V ul) 2 = circumcenter (ul.toFinset : Set V3) := by
    have hstab : omegaListN V (ccUh V ul) 2 = omegaListN V (truncateSimplex 2 (ccUh V ul)) 2 :=
      OMEGA_LIST_N_LEMMA V (ccUh V ul) 2 0 (by omega)
    have hstab2 : omegaListN V ul 2 = omegaList V ul := by simp [omegaList, hl'.1.1]
    have htr : truncateSimplex 2 (ccUh V ul) = ul := hbar.2.1
    rw [hstab, htr, hstab2, XNHPWAB1 V ul 2 hp hl'.1 hl'.2]
  obtain ⟨⟨t, ht0, _, hmxi⟩, hdist⟩ := MXI_BETWEEN hp hs hl' h3 rfl
  have hchi : chiMsb ul (mxi V (ccUh V ul)) = t * chiMsb ul (ccPe1 V ul) := by
    rw [hmxi, CHI_MSB_ADDITIVE ul _ _ (1 - t) t (by ring), ho2, ho3,
      JDHAWAY_1 hp hs hl', mul_zero, zero_add]
  have htpos : 0 < t := lt_of_le_of_ne ht0 fun htz => by
    have hmx0 : mxi V (ccUh V ul) = circumcenter (ul.toFinset : Set V3) := by
      simp [hmxi, ← htz, ho2, ho3]
    have hd : dist (circumcenter (ul.toFinset : Set V3)) (hdV ul) = Real.sqrt 2 := by
      rw [dist_comm, ← hmx0, show hdV ul = (ccUh V ul).getD 0 0 from by
        rw [(EL_CC_UH hp hs hl').1]; cases ul <;> rfl]
      exact hdist
    linarith [HL_EQ_DIST0 V 2 ul hp hl'.1, hl'.2]
  have hpos : 0 < chiMsb ul (mxi V (ccUh V ul)) := hchi ▸ mul_pos htpos hQ.2.2
  exact ⟨fun hmem => absurd (AFFINE_IMP_CHI_MSB_0 ul _ hl'.1.1 hmem) hpos.ne', hpos⟩

/-- HOL `CELL_NN` (leaf_cell.hl:1529-1575). -/
theorem CELL_NN {V : Set V3} {ul : List V3} {p : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (hp' : p ∈ ccCell V ul) :
    0 ≤ chiMsb ul p := by
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  have h3l : ul.length = 3 := hl'.1.1
  have hul3 := list3_eq ul h3l
  have hchi0 : ∀ i ∈ ({0, 1, 2} : Set ℕ), 0 ≤ chiMsb ul (ul.getD i 0) := by
    intro i hi
    have hmem : ul.getD i 0 ∈ (ul.toFinset : Set V3) := by
      rw [hul3]; rcases hi with rfl | rfl | rfl <;> simp
    rw [AFFINE_IMP_CHI_MSB_0 ul _ h3l (mem_affineSpan ℝ hmem)]
  refine convexHull_min ?_ (CHI_MSB_CONVEX ul) (h34 ▸ hp')
  intro q hq
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  rcases hq with rfl | rfl | rfl | rfl
  · exact f0 ▸ hchi0 0 (by simp)
  · exact f1 ▸ hchi0 1 (by simp)
  · exact f2 ▸ hchi0 2 (by simp)
  · split_ifs with h3
    · exact (CELL3_NONDEG hp hs hl' h3).2.le
    · exact (K4_CHI_MSB_POS hp hs hl' ((CC_KE_34 V ul).resolve_left h3)).le

/-- HOL `delta_delta_x` (leaf_cell.hl:1576-1584). -/
theorem delta_delta_x (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaP x1 x2 x3 x6 x5 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaP, deltaX]; ring

/-! ## Cayley–Menger `delta` ↔ coplanarity and positive tetrahedron volume -/

private theorem pa18_deltaP_eq_chi (x1 x2 x3 x4 : V3) :
    deltaP (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2)
        (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x3 x4 ^ 2)
      = 4 * (crossProduct ((x2 - x1 : V3) : Fin 3 → ℝ)
          ((x3 - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((x4 - x1 : V3) : Fin 3 → ℝ)) ^ 2 := by
  set a : Fin 3 → ℝ := ((x2 - x1 : V3) : Fin 3 → ℝ)
  set b : Fin 3 → ℝ := ((x3 - x1 : V3) : Fin 3 → ℝ)
  set c : Fin 3 → ℝ := ((x4 - x1 : V3) : Fin 3 → ℝ)
  have d1 : ∀ z : V3, dist x1 z ^ 2 = ((z - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((z - x1 : V3) : Fin 3 → ℝ) :=
    fun z => by rw [dist_comm, dist_eq_norm, norm_sq_eq_dot]
  have d2 : ∀ y z : V3, dist y z ^ 2 =
      (((y - x1 : V3) : Fin 3 → ℝ) - ((z - x1 : V3) : Fin 3 → ℝ)) ⬝ᵥ
      (((y - x1 : V3) : Fin 3 → ℝ) - ((z - x1 : V3) : Fin 3 → ℝ)) := fun y z => by
    rw [dist_eq_norm, norm_sq_eq_dot, ← coe_sub18]; congr 2 <;> abel
  have dmix : ∀ f g : Fin 3 → ℝ, (f - g) ⬝ᵥ (f - g) = f ⬝ᵥ f + g ⬝ᵥ g - 2 * (f ⬝ᵥ g) :=
    fun f g => by rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm f g]; ring
  have k1 : ∀ A B C AB AC BC : ℝ,
      deltaP A B C (A + B - 2 * AB) (A + C - 2 * AC) (B + C - 2 * BC) =
        4 * (A * B * C + 2 * (AB * AC * BC) - A * BC ^ 2 - B * AC ^ 2 - C * AB ^ 2) :=
    fun _ _ _ _ _ _ => by simp only [deltaP]; ring
  have k2 : (crossProduct a b ⬝ᵥ c) ^ 2 =
      (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) + 2 * ((a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c)) -
        (a ⬝ᵥ a) * (b ⬝ᵥ c) ^ 2 - (b ⬝ᵥ b) * (a ⬝ᵥ c) ^ 2 - (c ⬝ᵥ c) * (a ⬝ᵥ b) ^ 2 := by
    rw [cross_apply]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  rw [d1 x2, d1 x3, d1 x4, d2 x2 x3, d2 x2 x4, d2 x3 x4]
  change deltaP (a ⬝ᵥ a) (b ⬝ᵥ b) (c ⬝ᵥ c) ((a - b) ⬝ᵥ (a - b)) ((a - c) ⬝ᵥ (a - c))
    ((b - c) ⬝ᵥ (b - c)) = _
  rw [dmix a b, dmix a c, dmix b c, k1, k2]

/-- HOL `POS_EQ_NOT_COPLANANR` (collect_geom2.hl:979-988). -/
theorem POS_EQ_NOT_COPLANANR (x1 x2 x3 x4 : V3) :
    0 < deltaP (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2)
        (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x3 x4 ^ 2) ↔
      ¬ CoplanarAlt ({x1, x2, x3, x4} : Set V3) := by
  rw [pa18_deltaP_eq_chi]
  constructor
  · intro h hcop
    obtain ⟨u, v, w, hsub⟩ := coplanar_eq_coplanar_alt.mpr hcop
    rw [pa18_coplanar_chi_zero hsub] at h; norm_num at h
  · intro hnc
    have hne := coplanar_cross_dot x1 x2 x3 x4 (fun hc => hnc (coplanar_eq_coplanar_alt.mp hc))
    exact mul_pos (by norm_num) (sq_pos_iff.2 hne)

private theorem pa18_vol4_vectorSpan4 (a b c d : V3) :
    vectorSpan ℝ ({a, b, c, d} : Set V3)
      = Submodule.span ℝ ({b - a, c - a, d - a} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, b, c, d} : Set V3) from by simp)]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨p, rfl | rfl | rfl | rfl, rfl⟩
    · simp
    all_goals exact Submodule.subset_span (by simp)
  · rintro _ (rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨b, by simp, rfl⟩
    · exact Submodule.subset_span ⟨c, by simp, rfl⟩
    · exact Submodule.subset_span ⟨d, by simp, rfl⟩

theorem pa18_vol4_span_pair_le (x y : V3) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set V3)) ≤ 2 := by
  have h2 := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset V3)
  rw [Set.finrank, show (({x, y} : Finset V3) : Set V3) = ({x, y} : Set V3) from by simp] at h2
  exact h2.trans ((Finset.card_insert_le x {y}).trans (by simp))

private theorem pa18_vol4_linInd {a b c d : V3}
    (h : ¬Coplanar ({a, b, c, d} : Set V3)) :
    LinearIndependent ℝ ![b - a, c - a, d - a] := by
  rw [linearIndependent_iff_card_eq_finrank_span,
    show Set.range ![b - a, c - a, d - a] = ({b - a, c - a, d - a} : Set V3) from by
      ext x; simp; tauto]
  by_contra hfr
  simp only [Fintype.card_fin] at hfr
  have h3le : ({b - a, c - a, d - a} : Set V3).finrank ℝ ≤ 3 :=
    (Submodule.finrank_mono le_top).trans (by simp)
  have h2' : Module.finrank ℝ (vectorSpan ℝ ({a, b, c, d} : Set V3)) ≤ 2 := by
    rw [pa18_vol4_vectorSpan4]; change ({b - a, c - a, d - a} : Set V3).finrank ℝ ≤ 2; omega
  have haff : affDim ({a, b, c, d} : Set V3) ≤ 2 := by
    rw [affDim_of_nonempty ⟨a, by simp⟩]; exact_mod_cast h2'
  exact h (AFF_DIM_LE_2_IMP_COPLANAR _ haff)

private theorem pa18_vol4_hull_pos {a b c d : V3}
    (hind : LinearIndependent ℝ ![b - a, c - a, d - a]) :
    0 < MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) := by
  set b0 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set w : Fin 3 → V3 := ![b - a, c - a, d - a]
  set f : V3 →ₗ[ℝ] V3 := b0.constr ℝ w
  have hfeq : ∀ t, f t = ∑ i, b0.equivFun t i • w i := fun t => by
    conv_lhs => rw [← b0.sum_equivFun t]
    simp [f]
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun t ht
    => by
    have h0 : b0.equivFun t = 0 := funext (Fintype.linearIndependent_iff.mp hind _ (hfeq t ▸ ht))
    rw [← b0.equivFun.symm_apply_apply t, h0, map_zero]
  set e : V3 ≃ₗ[ℝ] V3 := LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp
    hinj⟩
  set σ : Set V3 := {t | (∀ i, 0 ≤ b0.equivFun t i) ∧
    b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2 ≤ 1}
  set u : V3 := b0.equivFun.symm (fun _ => (1 / 4 : ℝ))
  have hcoord : ∀ (t : V3) (i : Fin 3), |b0.equivFun t i - 1 / 4| ≤ ‖t - u‖ := fun t i => by
    have hmap : b0.equivFun (t - u) i = b0.equivFun t i - 1 / 4 := by
      rw [map_sub, Pi.sub_apply, show b0.equivFun u i = 1 / 4 from
        congrFun (b0.equivFun.apply_symm_apply _) i]
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← hmap, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hball : Metric.ball u (1 / 12) ⊆ σ := fun t ht => by
    have hnorm : ‖t - u‖ < (1 : ℝ) / 12 := Metric.mem_ball.1 ht
    have h0 := abs_le.1 ((hcoord t 0).trans hnorm.le)
    have h1 := abs_le.1 ((hcoord t 1).trans hnorm.le)
    have h2 := abs_le.1 ((hcoord t 2).trans hnorm.le)
    refine ⟨fun i => ?_, by linarith⟩
    have hi := abs_le.1 ((hcoord t i).trans hnorm.le); linarith
  have hσpos : 0 < MeasureTheory.volume σ :=
    (Metric.isOpen_ball.measure_pos _ ⟨u, Metric.mem_ball_self (by norm_num)⟩).trans_le
      (MeasureTheory.measure_mono hball)
  have hσsub : σ ⊆ e ⁻¹' ((fun x => a + x) ⁻¹' (convexHull ℝ ({a, b, c, d} : Set V3))) := by
    intro t ⟨hnn, hsum⟩
    refine mem_convexHull_of_exists_fintype
      (w := ![1 - (b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2),
        b0.equivFun t 0, b0.equivFun t 1, b0.equivFun t 2]) (z := ![a, b, c, d]) ?_ ?_ ?_ ?_
    · intro i; fin_cases i
      · change 0 ≤ 1 - (b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2); linarith
      · exact hnn 0
      · exact hnn 1
      · exact hnn 2
    · rw [Fin.sum_univ_four]
      change (1 - (b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2)) +
        b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2 = 1; ring
    · intro i; fin_cases i <;> simp
    · change _ = a + f t
      rw [hfeq t, Fin.sum_univ_three, Fin.sum_univ_four]
      simp only [w, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      module
  by_contra h0
  have hzero : MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) = 0 :=
    le_antisymm (not_lt.1 h0) zero_le
  have hle : MeasureTheory.volume σ ≤ 0 := (MeasureTheory.measure_mono hσsub).trans <| by
    rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv MeasureTheory.volume e _,
      MeasureTheory.measure_preimage_add _ _ _, hzero, mul_zero]
  exact hσpos.not_ge hle

/-- HOL `ZWVCBMN` (leaf_cell.hl:1585-1629). -/
theorem ZWVCBMN (a b c d : V3) (h : ¬Coplanar ({a, b, c, d} : Set V3)) :
    0 < MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) :=
  pa18_vol4_hull_pos (pa18_vol4_linInd h)

private theorem pa18_ncol3_affDep {a b c : V3} (h : ¬Collinear3 a b c) :
    ¬affineDependent ({a, b, c} : Set V3) := by
  have hdim := NOT_COLLINEAR_AFF_DIM2 a b c h
  have hfin : Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set V3)) = 2 := by
    rw [affDim_of_nonempty (⟨a, by simp⟩ : ({a, b, c} : Set V3).Nonempty)] at hdim
    exact_mod_cast hdim
  have hcard : Nat.card ({a, b, c} : Set V3) = 3 := by
    change ({a, b, c} : Set V3).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [ne₁₂_of_not_collinear h, ne₁₃_of_not_collinear h]),
      Set.ncard_insert_of_notMem (by simp [ne₂₃_of_not_collinear h]), Set.ncard_singleton]
  have hcardfi : Fintype.card ↥({a, b, c} : Set V3) = 3 := by rwa [Nat.card_eq_fintype_card] at
    hcard
  intro hdep
  refine hdep ?_
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ
    (fun x : ↥({a, b, c} : Set V3) => (x : V3)) (n := 2) hcardfi, Subtype.range_coe]
  exact hfin.ge

/-! ## Voronoi-list identities and `mcell3` non-planarity -/

/-- HOL `MXI_IN_VORONOI_LIST` (leaf_cell.hl:1630-1665). -/
theorem MXI_IN_VORONOI_LIST {V : Set V3} {vl : List V3} (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 vl) (h1 : Real.sqrt 2 ≤ hl vl)
    (h2 : hl (truncateSimplex 2 vl) < Real.sqrt 2) :
    mxi V vl ∈ voronoiList V (truncateSimplex 2 vl) ∧
      dist (vl.getD 0 0) (mxi V vl) = Real.sqrt 2 := by
  have ho2 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 2 2 hp hs hb le_rfl (by omega)
  have ho3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 2 3 hp hs hb (by omega) (by omega)
  obtain ⟨s, hseg, hdist, hmxi⟩ :=
    MXI_EXPLICIT V vl (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) (vl.getD 3 0) hs hp hb
      (list4_eq vl hb.1) h2 h1
  refine ⟨convexHull_min ?_ (CONVEX_VORONOI_LIST V _) (by rw [convexHull_pair, ← hmxi]; exact hseg),
    by rw [show vl.getD 0 0 = hdV vl from by cases vl <;> simp [hdV], ← hmxi]; exact hdist⟩
  rintro _ (rfl | rfl)
  · exact ho2
  · exact ho3

/-- HOL `VORONOI_LIST_EQ` (leaf_cell.hl:1666-1687). -/
theorem VORONOI_LIST_EQ {V : Set V3} {ul : List V3} {p : V3} {k : ℕ}
    (hp : p ∈ voronoiList V ul) (hb : barV V k ul) :
    ∃ r : ℝ, ∀ q ∈ (ul.toFinset : Set V3), dist p q = r := by
  rw [voronoiList, voronoiSet, Set.mem_sInter] at hp
  have hle : ∀ v ∈ (ul.toFinset : Set V3), ∀ w ∈ V, dist p v ≤ dist p w :=
    fun v hv => hp _ ⟨v, hv, rfl⟩
  have hhd := HD_IN_SET_OF_LIST ul (by have := hb.1; omega)
  have hsub := BARV_SUBSET V k ul hb
  exact ⟨dist p (hdV ul), fun q hq => le_antisymm (hle q hq _ (hsub hhd)) (hle _ hhd q (hsub hq))⟩

/-- HOL `NOT_COL_IMP_RADV` (leaf_cell.hl:1688-1869). -/
theorem NOT_COL_IMP_RADV (va vb vc : V3) (h : ¬Collinear3 va vb vc) :
    ∀ w ∈ ({va, vb, vc} : Set V3),
      radV ({va, vb, vc} : Set V3) = dist (circumcenter ({va, vb, vc} : Set V3)) w :=
  OAPVION2_concl ({va, vb, vc} : Set V3) (pa18_ncol3_affDep h)

/-- HOL `MCELL3_NONPLANAR` (leaf_cell.hl:1698-1794). -/
theorem MCELL3_NONPLANAR {V : Set V3} {vl : List V3} (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 vl) (h1 : Real.sqrt 2 ≤ hl vl)
    (h2 : hl (truncateSimplex 2 vl) < Real.sqrt 2) :
    ¬Coplanar (mcell3 V vl) := by
  have e0 := BARV3_TRUNC2 hb
  have hb2 := TRUNCATE_SIMPLEX_BARV V 2 3 vl hb (by omega)
  have hT : ((truncateSimplex 2 vl).toFinset : Set V3) =
      ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) := by rw [e0]; ext; simp
  have hncol : ¬Collinear3 (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) := by
    have := GBEWYFX hp hs ⟨hb2, h2⟩; rwa [e0] at this
  have hmxi := MXI_IN_VORONOI_LIST hp hs hb h1 h2
  have hnotin : mxi V vl ∉ (affineSpan ℝ ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) : Set
    V3) := by
    intro hmem
    obtain ⟨r, hr⟩ := VORONOI_LIST_EQ hmxi.1 hb2
    have hd0 : dist (mxi V vl) (vl.getD 0 0) = Real.sqrt 2 := by rw [dist_comm]; exact hmxi.2
    have hr0 : dist (mxi V vl) (vl.getD 0 0) = r := hr _ (by rw [hT]; simp)
    have hcirc := OAPVION3 ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3)
      (pa18_ncol3_affDep hncol) (mxi V vl) hmem
      ⟨Real.sqrt 2, fun w hw => by rw [hr w (hT.symm ▸ hw), ← hr0, hd0]⟩
    have hhlbad : hl (truncateSimplex 2 vl) = Real.sqrt 2 := by
      change radV ((truncateSimplex 2 vl).toFinset : Set V3) = Real.sqrt 2
      rw [hT, NOT_COL_IMP_RADV _ _ _ hncol (vl.getD 0 0) (by simp), ← hcirc, hd0]
    linarith
  rintro ⟨u, v, w, hcsub⟩
  have hm3 : mcell3 V vl = convexHull ℝ (((truncateSimplex 2 vl).toFinset : Set V3) ∪ {mxi V vl}) :=
    by
    simp [mcell3, h1, h2]
  have hdimU : affDim (insert (mxi V vl) ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3)) ≤ 2 :=
    COPLANAR_IMP_AFF_DIM ⟨u, v, w, fun q hq => hcsub <| by
      rw [hm3]; exact subset_convexHull ℝ _ (by
        rw [hT]; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢;
          tauto)⟩
  rw [affDim_insert_of_notMem ⟨vl.getD 0 0, by simp⟩ hnotin,
    NOT_COLLINEAR_AFF_DIM2 _ _ _ hncol] at hdimU
  norm_num at hdimU

/-! ## Marchal-cell convexity and affine intersections -/

/-- HOL `MCELL2_SUBSET_AFF_GE`. -/
theorem MCELL2_SUBSET_AFF_GE (V : Set V3) (ul : List V3) :
    mcell2 V ul ⊆ affGe {hdV ul, hdV ul.tail} {mxi V ul, omegaListN V ul 3} := by
  unfold mcell2; split_ifs
  · exact fun _ hx => hx.2
  · exact Set.empty_subset _

/-- HOL `CONDS_IN_CONV2_pa18`. -/
theorem CONDS_IN_CONV2_pa18 {v w : V3} {t2 t3 : ℝ} (h2 : 0 ≤ t2) (h3 : 0 ≤ t3)
    (hne : ¬(t2 = 0 ∧ t3 = 0)) :
    (t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w ∈ convexHull ℝ ({v, w} : Set V3) := by
  have hpos : 0 < t2 + t3 := lt_of_le_of_ne (add_nonneg h2 h3) fun h0 =>
    hne ⟨by linarith, by linarith⟩
  rw [convexHull_pair]
  exact ⟨t2 / (t2 + t3), t3 / (t2 + t3), div_nonneg h2 hpos.le, div_nonneg h3 hpos.le,
    by field_simp, rfl⟩

private theorem pa18_mem_convexHull_triple {a b c p : V3} :
    c ∈ convexHull ℝ ({a, b, p} : Set V3) ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
        c = u • a + v • b + w • p := by
  have hset : ({a, b, p, p} : Set V3) = ({a, b, p} : Set V3) := by ext; simp
  rw [← hset, CONVEX_HULL_4]
  exact ⟨fun ⟨t1, t2, t3, t4, h1, h2, h3, h4, hs, hc⟩ =>
      ⟨t1, t2, t3 + t4, h1, h2, add_nonneg h3 h4, by linarith, by rw [hc]; module⟩,
    fun ⟨u, v, w, h1, h2, h3, hs, hc⟩ =>
      ⟨u, v, w, 0, h1, h2, h3, le_rfl, by linarith, by rw [hc]; module⟩⟩

/-- HOL `CONVEX_PLANE_INTER` (leaf_cell.hl:1870-2053). -/
theorem CONVEX_PLANE_INTER (a b p q : V3) (hab : a ≠ b) (hd : a ≠ p ∧ b ≠ p)
    (hq : q ∈ affGt {a, b} {p}) :
    ∃ c, c ∈ affGt {a, b} {p} ∧
      c ∈ convexHull ℝ ({a, b, p} : Set V3) ∩ convexHull ℝ ({a, b, q} : Set V3) := by
  obtain ⟨t3, ht3, t2, hvec⟩ := (affGt_pair_iff hab hd.1.symm hd.2.symm).1 hq
  have hqrep : q = (1 - t2 - t3) • a + t2 • b + t3 • p := by
    have : q = a + (q - a) := by module
    rw [this, hvec]; module
  have hm1 : (0 : ℝ) ≤ max (1 - t2 - t3) 0 := le_max_right _ _
  have hm2 : (0 : ℝ) ≤ max t2 0 := le_max_right _ _
  have hle1 : 1 - t2 - t3 ≤ max (1 - t2 - t3) 0 := le_max_left _ _
  have hle2 : t2 ≤ max t2 0 := le_max_left _ _
  set D := 2 * max (1 - t2 - t3) 0 + 2 * max t2 0 + t3 + 1
  have hDpos : 0 < D := by linarith
  have hτpos : 0 < t3 / D := div_pos ht3 hDpos
  have hτ1 : t3 / D ≤ 1 := (div_le_one hDpos).2 (by linarith)
  refine ⟨((1 - t3 / D) / 2) • a + ((1 - t3 / D) / 2) • b + (t3 / D) • p, ?_, ?_, ?_⟩
  · exact (affGt_pair_iff hab hd.1.symm hd.2.symm).2 ⟨t3 / D, hτpos, (1 - t3 / D) / 2, by module⟩
  · exact pa18_mem_convexHull_triple.2 ⟨(1 - t3 / D) / 2, (1 - t3 / D) / 2, t3 / D,
      by linarith, by linarith, hτpos.le, by ring, rfl⟩
  · refine pa18_mem_convexHull_triple.2 ⟨(1 - t3 / D) / 2 - (1 - t2 - t3) / D,
      (1 - t3 / D) / 2 - t2 / D, 1 / D, ?_, ?_, by positivity, by field_simp; ring, ?_⟩
    · rw [show (1 - t3 / D) / 2 - (1 - t2 - t3) / D =
        (2 * max t2 0 + 1 + 2 * (max (1 - t2 - t3) 0 - (1 - t2 - t3))) / (2 * D) by
        dsimp [D]; field_simp; ring]
      exact div_nonneg (by linarith) (by linarith)
    · rw [show (1 - t3 / D) / 2 - t2 / D =
        (2 * max (1 - t2 - t3) 0 + 1 + 2 * (max t2 0 - t2)) / (2 * D) by
        dsimp [D]; field_simp; ring]
      exact div_nonneg (by linarith) (by linarith)
    · rw [hqrep]
      apply WithLp.ofLp_injective; funext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

private theorem pa18_disjoint_of_notCoplanar {a b c p : V3}
    (hnc : ¬Coplanar ({a, b, c, p} : Set V3)) : Disjoint ({a, b, c} : Set V3) {p} := by
  rw [Set.disjoint_singleton_right]
  intro hmem
  refine hnc ⟨a, b, c, fun t ht => ?_⟩
  rcases ht with rfl | rfl | rfl | rfl
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ hmem

/-- HOL `CONVEX_R3_INTER` (leaf_cell.hl:1870-2053). -/
theorem CONVEX_R3_INTER (a b c p q : V3) (hnc : ¬Coplanar ({a, b, c, p} : Set V3))
    (hq : q ∈ affGt {a, b, c} {p}) :
    ∃ d : V3, ¬Coplanar ({a, b, c, d} : Set V3) ∧
      d ∈ convexHull ℝ ({a, b, c, p} : Set V3) ∩ convexHull ℝ ({a, b, c, q} : Set V3) := by
  rw [AFF_GT_3_1 a b c p (pa18_disjoint_of_notCoplanar hnc)] at hq
  obtain ⟨t1, t2, t3, t4, ht4, hsum4, hpoint⟩ := hq
  set D := 4 + 3 * |t1| + 3 * |t2| + 3 * |t3|
  have hDpos : 0 < D := by positivity
  have hs1 : 1 / D ≤ 1 := (div_le_one hDpos).2 (by
    linarith [abs_nonneg t1, abs_nonneg t2, abs_nonneg t3])
  have hw : ∀ t : ℝ, 3 * |t| ≤ D - 1 → 0 ≤ (1 - 1 / D) / 3 + 1 / D * t := fun t ht => by
    field_simp; linarith [neg_abs_le t]
  have hw1 := hw t1 (by linarith [abs_nonneg t2, abs_nonneg t3])
  have hw2 := hw t2 (by linarith [abs_nonneg t1, abs_nonneg t3])
  have hw3 := hw t3 (by linarith [abs_nonneg t1, abs_nonneg t2])
  have hcomb : (1 - 1 / D) / 3 + 1 / D * t1 + ((1 - 1 / D) / 3 + 1 / D * t2) +
      ((1 - 1 / D) / 3 + 1 / D * t3) + 1 / D * t4 = 1 := by field_simp; linarith
  have hdcomb : ((1 - 1 / D) / 3) • a + ((1 - 1 / D) / 3) • b + ((1 - 1 / D) / 3) • c +
      (1 / D) • q = ((1 - 1 / D) / 3 + 1 / D * t1) • a + ((1 - 1 / D) / 3 + 1 / D * t2) • b +
      ((1 - 1 / D) / 3 + 1 / D * t3) • c + (1 / D * t4) • p := by rw [hpoint]; module
  refine ⟨((1 - 1 / D) / 3) • a + ((1 - 1 / D) / 3) • b + ((1 - 1 / D) / 3) • c + (1 / D) • q,
    fun hc => ?_, ?_, ?_⟩
  · have h0 := (CHI_MSB_COPLANAR a b c _).1 hc
    rw [hdcomb, chi_msb_additive_d a b c p _ _ _ _ hcomb] at h0
    have hχp : chiMsb [a, b, c] p ≠ 0 := fun h => hnc ((CHI_MSB_COPLANAR a b c p).2 h)
    exact hχp ((mul_eq_zero.1 h0).resolve_left (by positivity))
  · rw [CONVEX_HULL_4]
    exact ⟨_, _, _, _, hw1, hw2, hw3, by positivity, hcomb, hdcomb⟩
  · rw [CONVEX_HULL_4]
    exact ⟨_, _, _, _, by linarith, by linarith, by linarith, by positivity, by ring, rfl⟩

private theorem pa18_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  rintro x ⟨f1, _, hx1, hx2, hx3⟩ y ⟨f2, _, hy1, hy2, hy3⟩ a b ha hb hab
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_, fun p hp =>
    add_nonneg (mul_nonneg ha (hx2 p hp)) (mul_nonneg hb (hy2 p hp)), ?_⟩
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hx1, hy1]
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx3, hy3, mul_one]; exact hab

/-- HOL `MCELL2_CONVEX` (leaf_cell.hl:2054-2131). -/
theorem MCELL2_CONVEX {V : Set V3} {vl : List V3} (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 vl) : Convex ℝ (mcell2 V vl) := by
  unfold mcell2; split_ifs
  · have hrcone := div_nonneg (BARV_IMP_HL_1_POS_LT V vl hs hp hb).le (Real.sqrt_nonneg 2)
    have hfin : (({hdV vl, hdV vl.tail} ∪ {mxi V vl, omegaListN V vl 3} : Set V3).Finite) :=
      (Set.toFinite _).union (Set.toFinite _)
    exact ((CONVEX_RCONE_GE _ _ _ hrcone).inter (CONVEX_RCONE_GE _ _ _ hrcone)).inter
      (pa18_convex_affGe hfin)
  · exact convex_empty

/-- HOL `MCELL_CONVEX` (leaf_cell.hl:2054-2131). -/
theorem MCELL_CONVEX {V : Set V3} {vl : List V3} {k : ℕ} (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 vl) (hk : 2 ≤ k) : Convex ℝ (mcell k V vl) := by
  match k with
  | 2 => exact MCELL2_CONVEX hs hp hb
  | 3 =>
    change Convex ℝ (mcell3 V vl)
    unfold mcell3; split_ifs
    · exact convex_convexHull ℝ _
    · exact convex_empty
  | n + 4 =>
    have : mcell (n + 4) V vl = mcell4 V vl := by simp [mcell]
    rw [this]; unfold mcell4; split_ifs
    · exact convex_convexHull ℝ _
    · exact convex_empty

/-! ## `chiMsb` positivity and `AJRIPQN_0` -/

/-- HOL `CHI_MSB_AFF_GT_0` (leaf_cell.hl:2132-2177). -/
theorem CHI_MSB_AFF_GT_0 (a b c q q' : V3)
    (hnc : ¬Coplanar ({a, b, c, q} : Set V3))
    (hq : 0 < chiMsb [a, b, c] q) (hq' : 0 < chiMsb [a, b, c] q') :
    q' ∈ affGt {a, b, c} {q} := by
  have hnc' : ¬Coplanar ({a, q, b, c} : Set V3) := by
    rwa [show ({a, q, b, c} : Set V3) = {a, b, c, q} from by ext; simp; tauto]
  have hli := pa18_vol4_linInd hnc'
  have hspan : Submodule.span ℝ (Set.range ![q - a, b - a, c - a]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]
      simp)
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1
    (hspan.symm ▸ Submodule.mem_top : q' - a ∈ _)
  have hdec : f 0 • (q - a) + f 1 • (b - a) + f 2 • (c - a) = q' - a := by
    simpa [Fin.sum_univ_three] using hf
  have hrep : q' = (1 - f 0 - f 1 - f 2) • a + f 1 • b + f 2 • c + f 0 • q := by
    have : q' = a + (q' - a) := by module
    rw [this, ← hdec]; module
  have hchiq' : chiMsb [a, b, c] q' = f 0 * chiMsb [a, b, c] q := by
    rw [hrep]; exact chi_msb_additive_d a b c q _ _ _ _ (by ring)
  rw [AFF_GT_3_1 a b c q (pa18_disjoint_of_notCoplanar hnc)]
  exact ⟨1 - f 0 - f 1 - f 2, f 1, f 2, f 0, by nlinarith, by ring, hrep⟩

/-- HOL `CHI_MSB_POS2` (leaf_cell.hl:2132-2177). -/
theorem CHI_MSB_POS2 (a b c d p : V3) (hd : a ≠ b ∧ b ≠ c)
    (hd' : d ∈ affGt {a, b} {c}) :
    reEqvl (chiMsb [a, b, d] p) (chiMsb [a, b, c] p) := by
  by_cases hca : c = a
  · subst hca
    have hzc : chiMsb [c, b, c] p = 0 := by
      rw [chiMsb_det]; exact Matrix.det_eq_zero_of_row_eq_zero 2 (by intro j; simp)
    have hd0 : chiMsb [c, b, d] p = 0 := by
      rw [chi_msb_swap_23 c b d p, neg_eq_zero]
      obtain ⟨f, hfin, hdsum, -, hdsum1⟩ := hd'
      have hE : hfin.toFinset = {c, b} := by ext w; simp
      rw [hE, Finset.sum_pair hd.1] at hdsum hdsum1
      refine AFFINE_IMP_CHI_MSB_0 [c, b, p] d (by norm_num) ?_
      have hset : ([c, b, p].toFinset : Set V3) = ({c, b, p} : Set V3) := by ext; simp
      rw [hset]
      have hsub : affineSpan ℝ ({c, b} : Set V3) ≤ affineSpan ℝ ({c, b, p} : Set V3) :=
        affineSpan_mono ℝ (by intro x hx; rcases hx with rfl | rfl <;> simp)
      refine hsub ?_
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨f b, by rw [hdsum, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        show f c = 1 - f b by linarith]; module⟩
    rw [hd0, hzc]; exact ⟨1, one_pos, by ring⟩
  · obtain ⟨t3, ht3, hcoe, hdvec⟩ := (affGt_pair_iff hd.1 hca hd.2.symm).1 hd'
    have hadd : chiMsb [a, b, p] d = t3 * chiMsb [a, b, p] c := by
      rw [chiMsb_det a b p d, chiMsb_det a b p c, hdvec]
      simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val', WithLp.ofLp_add, WithLp.ofLp_smul, coe_sub18, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    exact ⟨t3, ht3, by linear_combination (chi_msb_swap_23 a b d p) - hadd -
      t3 * (chi_msb_swap_23 a b c p)⟩

/-- HOL `MCELL_ARG_REDUCE` (leaf_cell.hl:2132-2177). -/
theorem MCELL_ARG_REDUCE (V : Set V3) (ul : List V3) (i : ℕ) :
    ∃ j, j ≤ 4 ∧ mcell i V ul = mcell j V ul := by
  match i with
  | 0 | 1 | 2 | 3 => exact ⟨_, by omega, rfl⟩
  | n + 4 => exact ⟨4, by omega, by simp [mcell]⟩

/-- HOL `AJRIPQN_0` (leaf_cell.hl:2132-2177). -/
theorem AJRIPQN_0 {V : Set V3} {ul vl : List V3} {i j : ℕ} (hp : Packing V)
    (hs : saturated V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hvol : ¬nullSet (mcell i V ul ∩ mcell j V vl)) :
    mcell j V vl = mcell i V ul := by
  obtain ⟨i', hi', hi'e⟩ := MCELL_ARG_REDUCE V ul i
  obtain ⟨j', hj', hj'e⟩ := MCELL_ARG_REDUCE V vl j
  have hmem : ∀ n ≤ 4, n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun n hn => by simp; omega
  rw [hi'e, hj'e]
  exact (AJRIPQN V ul vl i' j' hs hp hb1 hb2 (hmem i' hi') (hmem j' hj')
    (by rwa [← hi'e, ← hj'e])).2.symm

end

end Kepler.Text
end

/-! ### Section: `Compatibility` -/
section
/-!
# Leaf Cells: `CFFONNL` Compatibility and Extreme-Point Rigidity (`FUEIMOV`)

Flyspeck source: `packing/leaf_cell.hl` (lines 2178–3103).
-/

namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

/-! ### Local helpers -/

private theorem pa18_ccUh_barV {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) : barV V 3 (ccUh V ul) :=
  (Classical.choose_spec (cc_uh_exists V ul) hp hs hl').1

private theorem pa18_ccUh_trunc {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) : truncateSimplex 2 (ccUh V ul) = ul :=
  (Classical.choose_spec (cc_uh_exists V ul) hp hs hl').2.1

private theorem pa18_ccKe_eq3_imp {V : Set V3} {ul : List V3} (h3 : ccKe V ul = 3) :
    Real.sqrt 2 ≤ hl (ccUh V ul) := by
  unfold ccKe at h3; split_ifs at h3 with h <;> [norm_num at h3; exact not_lt.mp h]

private theorem pa18_ccKe_eq4_imp {V : Set V3} {ul : List V3} (h4 : ccKe V ul = 4) :
    hl (ccUh V ul) < Real.sqrt 2 := by
  unfold ccKe at h4; split_ifs at h4 with h <;> [exact h; norm_num at h4]

private theorem pa18_pair_eq_cases {a b c d : V3} (h : ({a, b} : Set V3) = {c, d}) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hc : c ∈ ({a, b} : Set V3) := h ▸ by simp
  have hd : d ∈ ({a, b} : Set V3) := h ▸ by simp
  have ha : a ∈ ({c, d} : Set V3) := h.symm ▸ by simp
  have hb : b ∈ ({c, d} : Set V3) := h.symm ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hd ha hb
  grind

/-! ### CFFONNL assembly kit (leaf_cell.hl:2178-2514) -/

/-- `getD` reads a 3-list positionally. -/
theorem pa18_getD3_0 (a b c : V3) : ([a, b, c] : List V3).getD 0 0 = a := rfl

theorem pa18_getD3_1 (a b c : V3) : ([a, b, c] : List V3).getD 1 0 = b := rfl

theorem pa18_getD3_2 (a b c : V3) : ([a, b, c] : List V3).getD 2 0 = c := rfl

theorem pa18_set3 (a b c : V3) :
    ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by
  ext t; simp

/-- Subsets of a coplanar set are Lebesgue-null. -/
theorem pa18_coplanar_measure_null {s t : Set V3} (hcop : Coplanar s)
    (hsub : t ⊆ s) : MeasureTheory.volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hvs : vectorSpan ℝ ({u, v, w} : Set V3)
      = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : u ∈ ({u, v, w} : Set V3))]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z ⟨q, hq, rfl⟩
      rcases hq with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr rfl)
    · rintro z (rfl | rfl)
      · exact Submodule.subset_span ⟨v, by simp, rfl⟩
      · exact Submodule.subset_span ⟨w, by simp, rfl⟩
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := by
    intro htop
    have hdir : (affineSpan ℝ ({u, v, w} : Set V3)).direction = ⊤ :=
      htop ▸ AffineSubspace.direction_top ℝ V3 V3
    have h2 := finrank_span_finset_le_card (R := ℝ) ({v - u, w - u} : Finset V3)
    unfold Set.finrank at h2
    rw [Finset.coe_insert, Finset.coe_singleton] at h2
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      exact h2.trans ((Finset.card_insert_le _ _).trans (by simp))
    rw [hdir, finrank_top] at hle
    norm_num at hle
  exact MeasureTheory.measure_mono_null (hsub.trans hsp)
    (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ hne)

/-- `chiMsb ul ·` is affine in the point (`CHI_MSB_ADDITIVE`), so its
nonnegative halfspace is convex. -/
theorem pa18_chi_halfspace_convex (ul : List V3) :
    Convex ℝ {z : V3 | 0 ≤ chiMsb ul z} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [CHI_MSB_ADDITIVE ul x y a b hab]
  positivity

/-- The apex of the cc-cell (`mxi` for `k = 3`, `(ccUh V ul).getD 3 0` for `k = 4`)
lies in the cell with strictly positive `chiMsb`. -/
theorem pa18_ccCell_apex_pos {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ∃ a : V3, a ∈ ccCell V ul ∧ 0 < chiMsb ul a := by
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  by_cases hk : ccKe V ul = 3
  · simp only [h34, hk, ↓reduceIte]
    exact ⟨mxi V (ccUh V ul), subset_convexHull ℝ _ (by simp), (CELL3_NONDEG hp hs hl' hk).2⟩
  · have h4 : ccKe V ul = 4 := (CC_KE_34 V ul).resolve_left hk
    simp only [h34, hk, ↓reduceIte]
    exact ⟨(ccUh V ul).getD 3 0, subset_convexHull ℝ _ (by simp), K4_CHI_MSB_POS hp hs hl' h4⟩

/-- HOL `CFFONNL` (leaf_cell.hl:2178-2514). -/
theorem CFFONNL {V : Set V3} {ul : List V3} {X : Set V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (hX : X ∈ mcellSet V)
    (he : {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} ∈ edgeX V X)
    (hA : X ∩ ccA0 ul ≠ ∅) (hne : X ≠ ccCell V ul) :
    X = ccCell V [(ccUh V ul).getD 1 0, (ccUh V ul).getD 0 0, (ccUh V ul).getD 2 0] := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := ul) hp hs hl'
  obtain ⟨u0, u1, u2, rfl⟩ : ∃ u0 u1 u2, ul = [u0, u1, u2] := ⟨_, _, _, list3_eq ul hl'.1.1⟩
  rw [e0, e1, pa18_getD3_0, pa18_getD3_1] at he
  rw [e1, e0, e2, pa18_getD3_1, pa18_getD3_0, pa18_getD3_2]
  have hcol0 := GBEWYFX (V := V) (ul := [u0, u1, u2]) hp hs hl'
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hcol0
  have hne01 : u0 ≠ u1 := ne₁₂_of_not_collinear hcol0
  have hne02 : u0 ≠ u2 := ne₁₃_of_not_collinear hcol0
  have hne12 : u1 ≠ u2 := ne₂₃_of_not_collinear hcol0
  obtain ⟨i, ul2, hXeq, hbar2⟩ := hX
  have hnullX : ¬nullSet X := fun hcon => by
    rw [hXeq] at hcon; rw [hXeq, BumpP4.RIJRIED V ul2 i hcon] at he; exact he
  have hXcop : ¬Coplanar X := fun hc => hnullX (pa18_coplanar_measure_null hc subset_rfl)
  simp only [ccA0, List.getElem!_cons_zero, List.getElem!_cons_succ] at hA
  obtain ⟨p, hpX, hpA⟩ := Set.nonempty_iff_ne_empty.mpr hA
  have hdim2 : affDim ({u0, u1, u2} : Set V3) = 2 :=
    pa18_set3 u0 u1 u2 ▸ MHFTTZN1 V [u0, u1, u2] 2 hp hl'.1
  obtain ⟨q, hqX, hqspan⟩ :
      ∃ q, q ∈ X ∧ q ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    by_contra hcon; push Not at hcon; exact hXcop ⟨u0, u1, u2, hcon⟩
  have hχq : chiMsb [u0, u1, u2] q ≠ 0 := fun h0 => by
    refine hqspan (COPLANAR_INSERT q hdim2 ?_)
    convert (CHI_MSB_COPLANAR u0 u1 u2 q).2 h0 using 1
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hstemsub : ({u0, u1} : Set V3) ⊆ X :=
    EDGEX_SUBSET_MCELL V X ({u0, u1} : Set V3) hp hs ⟨i, ul2, hXeq, hbar2⟩ he
  have hik2 : 2 ≤ i := by
    by_contra hcon
    rw [hXeq, BumpP4.EDGE_IMP_K2 V ul2 i hs hp hbar2 (by omega)] at he; exact he
  have hconvX : Convex ℝ X := hXeq ▸ MCELL_CONVEX hs hp hbar2 hik2
  obtain ⟨wl, hwlpos, hwlleaf, hwlast, hwlpair, hwne01, hwne12, hwlcase⟩ :
      ∃ wl : List V3, 0 < chiMsb wl q ∧ leaf V wl ∧ wl.getD 2 0 = u2 ∧
        ({wl.getD 0 0, wl.getD 1 0} : Set V3) = {u0, u1} ∧
        wl.getD 0 0 ≠ wl.getD 1 0 ∧ wl.getD 1 0 ≠ wl.getD 2 0 ∧
        (wl = [u0, u1, u2] ∨ wl = [u1, u0, u2]) := by
    by_cases hsign : 0 < chiMsb [u0, u1, u2] q
    · exact ⟨[u0, u1, u2], hsign, hl', rfl, rfl, hne01, hne12, Or.inl rfl⟩
    · refine ⟨[u1, u0, u2], ?_, (ZASUVOR hp hs hl').1, rfl,
        by ext t; simp; tauto, hne01.symm, hne02, Or.inr rfl⟩
      rw [chi_msb_swap_01 u1 u0 u2 q]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hsign) hχq)
  have hbarY : barV V 3 (ccUh V wl) := pa18_ccUh_barV hp hs hwlleaf
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH (V := V) (ul := wl) hp hs hwlleaf
  have hcc34 := CC_CELL34 (V := V) (ul := wl)
    (pp := if ccKe V wl = 3 then mxi V (ccUh V wl) else (ccUh V wl).getD 3 0) hp hs hwlleaf rfl
  rw [f0, f1, f2] at hcc34
  have hconvY : Convex ℝ (ccCell V wl) := by
    unfold ccCell; rcases CC_KE_34 V wl with hk | hk <;> rw [hk] <;>
      exact MCELL_CONVEX hs hp hbarY (by omega)
  have hwl3 : wl = [wl.getD 0 0, wl.getD 1 0, wl.getD 2 0] := list3_eq wl hwlleaf.1.1
  have hwlset : ({wl.getD 0 0, wl.getD 1 0, wl.getD 2 0} : Set V3) = {u0, u1, u2} := by
    rcases hwlcase with rfl | rfl
    · rfl
    · ext t; simp; tauto
  have hmemY : ({u0, u1, u2} : Set V3) ⊆ ccCell V wl := by
    rw [hcc34, ← hwlset]
    rintro z (rfl | rfl | rfl) <;> exact subset_convexHull ℝ _ (by simp)
  obtain ⟨q', hq'Y, hq'χ⟩ := pa18_ccCell_apex_pos hp hs hwlleaf
  obtain ⟨c, hcA, hcH1, hcH2⟩ := CONVEX_PLANE_INTER u0 u1 u2 p hne01 ⟨hne02, hne12⟩ hpA
  obtain ⟨k1, hk1, heq1⟩ := CHI_MSB_POS2 (wl.getD 0 0) (wl.getD 1 0) (wl.getD 2 0) c q
    ⟨hwne01, hwne12⟩ (by rw [hwlpair, hwlast]; exact hcA)
  obtain ⟨k2, hk2, heq2⟩ := CHI_MSB_POS2 (wl.getD 0 0) (wl.getD 1 0) (wl.getD 2 0) c q'
    ⟨hwne01, hwne12⟩ (by rw [hwlpair, hwlast]; exact hcA)
  have hχcq : 0 < chiMsb [wl.getD 0 0, wl.getD 1 0, c] q := by
    rw [heq1, ← hwl3]; exact mul_pos hk1 hwlpos
  have hχcq' : 0 < chiMsb [wl.getD 0 0, wl.getD 1 0, c] q' := by
    rw [heq2, ← hwl3]; exact mul_pos hk2 hq'χ
  have hncq : ¬Coplanar ({wl.getD 0 0, wl.getD 1 0, c, q} : Set V3) := fun hc =>
    hχcq.ne' ((CHI_MSB_COPLANAR (wl.getD 0 0) (wl.getD 1 0) c q).1 hc)
  obtain ⟨d, hdnc, hdH1, hdH2⟩ := CONVEX_R3_INTER (wl.getD 0 0) (wl.getD 1 0) c q q' hncq
    (CHI_MSB_AFF_GT_0 (wl.getD 0 0) (wl.getD 1 0) c q q' hncq hχcq hχcq')
  have hwl0u : wl.getD 0 0 ∈ ({u0, u1} : Set V3) := by rw [← hwlpair]; simp
  have hwl1u : wl.getD 1 0 ∈ ({u0, u1} : Set V3) := by rw [← hwlpair]; simp
  have hwl0Y : wl.getD 0 0 ∈ ccCell V wl := hmemY (hwlset ▸ by simp)
  have hwl1Y : wl.getD 1 0 ∈ ccCell V wl := hmemY (hwlset ▸ by simp)
  have hcX : c ∈ X := convexHull_min (by
    rintro z (rfl | rfl | rfl)
    · exact hstemsub (by simp)
    · exact hstemsub (by simp)
    · exact hpX) hconvX hcH2
  have hcY : c ∈ ccCell V wl := convexHull_min hmemY hconvY hcH1
  have hdX : d ∈ X := convexHull_min (by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hstemsub hwl0u
    · exact hstemsub hwl1u
    · exact hcX
    · exact hqX) hconvX hdH1
  have hdY : d ∈ ccCell V wl := convexHull_min (by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hwl0Y
    · exact hwl1Y
    · exact hcY
    · exact hq'Y) hconvY hdH2
  have hsubXY : convexHull ℝ ({wl.getD 0 0, wl.getD 1 0, c, d} : Set V3) ⊆ X ∩ ccCell V wl :=
    convexHull_min (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact ⟨hstemsub hwl0u, hwl0Y⟩
      · exact ⟨hstemsub hwl1u, hwl1Y⟩
      · exact ⟨hcX, hcY⟩
      · exact ⟨hdX, hdY⟩) (hconvX.inter hconvY)
  have hnullXY : ¬nullSet (X ∩ ccCell V wl) := fun h0 =>
    (ZWVCBMN (wl.getD 0 0) (wl.getD 1 0) c d hdnc).ne' (MeasureTheory.measure_mono_null hsubXY h0)
  have hXYc : X = ccCell V wl :=
    hXeq.trans (AJRIPQN_0 (V := V) (ul := ul2) (vl := ccUh V wl) (i := i)
      (j := ccKe V wl) hp hs hbar2 hbarY (hXeq ▸ hnullXY)).symm
  rcases hwlcase with rfl | rfl
  · exact absurd hXYc hne
  · exact hXYc

/-! ### Swap-refutation kit -/

/-- Every point of the cc-cell has nonnegative `chiMsb`. -/
theorem pa18_ccCell_chi_nonneg {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V [u0, u1, u2]) :
    ∀ z ∈ ccCell V [u0, u1, u2], 0 ≤ chiMsb [u0, u1, u2] z := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, u2]) hp hs hl'
  have h0 : ∀ w ∈ ({u0, u1, u2} : Set V3), 0 ≤ chiMsb [u0, u1, u2] w := fun w hw =>
    (AFFINE_IMP_CHI_MSB_0 [u0, u1, u2] w (by simp)
      (subset_affineSpan ℝ _ (by rw [pa18_set3]; exact hw))).symm.le
  have hvtx : ({(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0,
      (ccUh V [u0, u1, u2]).getD 2 0,
      if ccKe V [u0, u1, u2] = 3 then mxi V (ccUh V [u0, u1, u2])
      else (ccUh V [u0, u1, u2]).getD 3 0} : Set V3)
      ⊆ {z : V3 | 0 ≤ chiMsb [u0, u1, u2] z} := by
    rintro w (rfl | rfl | rfl | rfl)
    · rw [e0, pa18_getD3_0]; exact h0 u0 (by simp)
    · rw [e1, pa18_getD3_1]; exact h0 u1 (by simp)
    · rw [e2, pa18_getD3_2]; exact h0 u2 (by simp)
    · split_ifs with hk
      · exact (CELL3_NONDEG hp hs hl' hk).2.le
      · exact (K4_CHI_MSB_POS hp hs hl' ((CC_KE_34 V _).resolve_left hk)).le
  intro z hz
  rw [CC_CELL34 (V := V) (ul := [u0, u1, u2])
    (pp := if ccKe V [u0, u1, u2] = 3 then mxi V (ccUh V [u0, u1, u2])
      else (ccUh V [u0, u1, u2]).getD 3 0) hp hs hl' rfl] at hz
  exact convexHull_min hvtx (pa18_chi_halfspace_convex [u0, u1, u2]) hz

/-- The two orientations of the cc-cell are distinct sets. -/
theorem pa18_ccCell_swap_ne {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V)
    (hs : saturated V) (hl : leaf V [u0, u1, u2]) :
    ccCell V [u0, u1, u2] ≠ ccCell V [u1, u0, u2] := by
  intro hEq
  obtain ⟨a, haY, haχ⟩ := pa18_ccCell_apex_pos hp hs hl
  have h1 := pa18_ccCell_chi_nonneg hp hs (ZASUVOR hp hs hl).1 a (hEq ▸ haY)
  rw [chi_msb_swap_01 u1 u0 u2 a] at h1
  linarith

/-- HOL `CC_CELL_IN_MCELL_SET` (leaf_cell.hl:2515-2584). -/
theorem CC_CELL_IN_MCELL_SET {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) : ccCell V ul ∈ mcellSet V :=
  ⟨ccKe V ul, ccUh V ul, rfl, pa18_ccUh_barV hp hs hl'⟩

/-- HOL `CARD4_ALL_DISTINCT`. -/
theorem CARD4_ALL_DISTINCT {a b c d : V3} (h4 : Nat.card ({a, b, c, d} : Set V3) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle3 : ∀ x y z : V3, Nat.card ({x, y, z} : Set V3) ≤ 3 := fun x y z => by
    change ({x, y, z} : Set V3).ncard ≤ 3
    have h1 := Set.ncard_insert_le x ({y, z} : Set V3)
    have h2 := Set.ncard_insert_le y ({z} : Set V3)
    have h3 := Set.ncard_singleton z
    omega
  have hne : ∀ x y z : V3, ({a, b, c, d} : Set V3) = {x, y, z} → False := fun x y z heq => by
    have := hle3 x y z; rw [← heq] at this; omega
  refine ⟨fun h => hne a c d ?_, fun h => hne a b d ?_, fun h => hne a b c ?_,
    fun h => hne a b d ?_, fun h => hne a b c ?_, fun h => hne a b c ?_⟩ <;>
    (subst h; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- HOL `LENGTH4_SET2`. -/
theorem LENGTH4_SET2 {a b c d e f : V3} (h4 : Nat.card ({a, b, c, d} : Set V3) = 4)
    (hset : ([a, b, c, d].toFinset : Set V3) = ([a, b, e, f].toFinset : Set V3)) :
    (e = c ∧ f = d) ∨ (e = d ∧ f = c) := by
  have h4s : ∀ (p q r s : V3), ([p, q, r, s].toFinset : Set V3) = {p, q, r, s} := fun p q r s => by
    ext t; simp
  rw [h4s, h4s] at hset
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := CARD4_ALL_DISTINCT h4
  obtain ⟨_, hae, haf, hbe, hbf, hef⟩ := CARD4_ALL_DISTINCT (hset ▸ h4)
  have he : e ∈ ({a, b, c, d} : Set V3) := hset ▸ by simp
  have hf : f ∈ ({a, b, c, d} : Set V3) := hset ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he hf
  grind

/-- HOL `LENGTH4_SET2_SWAP01`. -/
theorem LENGTH4_SET2_SWAP01 {a b c d e f : V3}
    (h4 : Nat.card ({a, b, c, d} : Set V3) = 4)
    (hset : ([a, b, c, d].toFinset : Set V3) = ([b, a, e, f].toFinset : Set V3)) :
    (e = c ∧ f = d) ∨ (e = d ∧ f = c) :=
  LENGTH4_SET2 h4 (hset.trans (by ext t; simp; tauto))

/-- HOL `MCELL4_NONPLANAR` (leaf_cell.hl:1608-1629). -/
private theorem pa18_mcell4_nonplanar {V : Set V3} {vl : List V3} (hp : Packing V)
    (hb : barV V 3 vl) (hhl : hl vl < Real.sqrt 2) : ¬Coplanar (mcell4 V vl) := by
  simp only [mcell4, hhl, ↓reduceIte]
  intro hcop
  obtain ⟨x, hplane, hsub⟩ := coplanar_eq_coplanar_alt.1 hcop
  have h1 : affDim (vl.toFinset : Set V3) ≤ 2 :=
    COPLANAR_IMP_AFF_DIM (coplanar_eq_coplanar_alt.2
      ⟨x, hplane, fun q hq => hsub (subset_convexHull ℝ _ hq)⟩)
  have h2 := MHFTTZN1 V vl 3 hp hb
  omega

/-- HOL `CC_CELL_NOT_COPLANAR` (leaf_cell.hl:2585-2621). -/
theorem CC_CELL_NOT_COPLANAR {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) : ¬Coplanar (ccCell V ul) := by
  have hb := pa18_ccUh_barV hp hs hl'
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  rcases CC_KE_34 V ul with h3 | h4
  · rw [ccCell, h3, (MCELL_EXPLICIT 3 V (ccUh V ul)).2.2.2.1]
    refine MCELL3_NONPLANAR hp hs hb (pa18_ccKe_eq3_imp h3) ?_
    rw [BARV3_TRUNC2 hb, e0, e1, e2, ← list3_eq ul hl'.1.1]
    exact hl'.2
  · rw [ccCell, h4, (MCELL_EXPLICIT 4 V (ccUh V ul)).2.2.2.2 (Nat.le_refl 4)]
    exact pa18_mcell4_nonplanar hp hb (pa18_ccKe_eq4_imp h4)

/-- HOL `CC_CELL_NOT_COPLANAR_EXTREME` (leaf_cell.hl:2622-2640). -/
theorem CC_CELL_NOT_COPLANAR_EXTREME {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    ¬Coplanar ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp} : Set V3) :=
      by
  rintro ⟨u2, v2, w2, hcpsub⟩
  refine CC_CELL_NOT_COPLANAR hp hs hl' ⟨u2, v2, w2, ?_⟩
  rw [CC_CELL34 (V := V) (ul := ul) (pp := pp) hp hs hl' hpp]
  exact convexHull_min hcpsub (AffineSubspace.convex _)

/-- HOL `CC_CELL_NOT_NULLSET` (leaf_cell.hl:2641-2661). -/
theorem CC_CELL_NOT_NULLSET {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) : ¬nullSet (ccCell V ul) := by
  intro hnull
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  have hnc := CC_CELL_NOT_COPLANAR_EXTREME (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  rw [nullSet, h34] at hnull
  exact (ZWVCBMN _ _ _ _ hnc).ne' hnull

/-- Four pairwise-distinct points give a 4-element set. -/
theorem pa18_card4_of_distinct {a b c d : V3} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Nat.card ({a, b, c, d} : Set V3) = 4 := by
  change ({a, b, c, d} : Set V3).ncard = 4
  rw [Set.ncard_insert_of_notMem (by simp; tauto),
    Set.ncard_insert_of_notMem (by simp; tauto),
    Set.ncard_insert_of_notMem (by simp; tauto), Set.ncard_singleton]

private theorem pa18_coplanar4_of_card_ne4 {a b c d : V3}
    (hcard : Nat.card ({a, b, c, d} : Set V3) ≠ 4) : Coplanar ({a, b, c, d} : Set V3) := by
  by_contra hnc
  have hsub : ∀ x y z : V3, ({a, b, c, d} : Set V3) ⊆ {x, y, z} → False := fun x y z h =>
    hnc ⟨x, y, z, h.trans (subset_affineSpan ℝ _)⟩
  refine hcard (pa18_card4_of_distinct ?_ ?_ ?_ ?_ ?_ ?_) <;>
    intro h <;> subst h
  · exact hsub a c d (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b d (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b c (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b d (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b c (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b c (by rintro q (rfl | rfl | rfl | rfl) <;> simp)

/-- HOL `CC_CELL_EXTREME_CARD` (leaf_cell.hl:2662-2678). -/
theorem CC_CELL_EXTREME_CARD {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    Nat.card ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp} : Set V3)
      = 4 := by
  by_contra hcon
  exact CC_CELL_NOT_COPLANAR_EXTREME hp hs hl' hpp (pa18_coplanar4_of_card_ne4 hcon)

/-- HOL `CC_CELL_INDEPENDENT` (leaf_cell.hl:2679-2708). -/
theorem CC_CELL_INDEPENDENT {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    AffineIndependent ℝ (fun x : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pp} : Set V3) => (x : V3)) := by
  set S : Set V3 := {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp}
  have hcard := CC_CELL_EXTREME_CARD hp hs hl' hpp
  have hne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(ccUh V ul).getD 0 0, by simp [S]⟩
  have hfin : S.Finite := ((Set.finite_singleton pp).insert _).insert _ |>.insert _
  let : Fintype ↥S := hfin.fintype
  have hcardfi : Fintype.card ↥S = 4 := by rwa [Nat.card_eq_fintype_card] at hcard
  rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ (fun x : ↥S => (x : V3)) (n := 2) hcardfi,
    Subtype.range_coe]
  intro hle
  refine CC_CELL_NOT_COPLANAR_EXTREME hp hs hl' hpp (AFF_DIM_LE_2_IMP_COPLANAR S ?_)
  rw [affDim_ne_empty hne]; exact_mod_cast hle

/-- HOL `CC_CELL_CONVEX_HULL_INJ` (leaf_cell.hl:2709-2731). -/
theorem CC_CELL_CONVEX_HULL_INJ {V : Set V3} {ul vl : List V3} {pu pv : V3}
    (hp : Packing V) (hs : saturated V) (hl1 : leaf V ul) (hl2 : leaf V vl)
    (hpu : pu = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0)
    (hpv : pv = if ccKe V vl = 3 then mxi V (ccUh V vl) else (ccUh V vl).getD 3 0)
    (heq : ccCell V ul = ccCell V vl) :
    ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pu} : Set V3)
      = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0, (ccUh V vl).getD 2 0, pv} := by
  have hhull : convexHull ℝ ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pu} : Set V3) = convexHull ℝ ({(ccUh V vl).getD 0 0,
      (ccUh V vl).getD 1 0, (ccUh V vl).getD 2 0, pv} : Set V3) := by
    rw [← CC_CELL34 hp hs hl1 hpu, ← CC_CELL34 hp hs hl2 hpv, heq]
  exact (CONVEX_HULL_EQ_EQ_SET_EQ _ _
    (fun h => h (CC_CELL_INDEPENDENT hp hs hl1 hpu))
    (fun h => h (CC_CELL_INDEPENDENT hp hs hl2 hpv))).1 hhull

/-- HOL `FUEIMOV_K` (leaf_cell.hl:2732-2749). -/
theorem FUEIMOV_K {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (heq : ccCell V ul = ccCell V vl) :
    ccKe V ul = ccKe V vl :=
  (AJRIPQN V (ccUh V ul) (ccUh V vl) (ccKe V ul) (ccKe V vl) hs hp
    (pa18_ccUh_barV hp hs hl1) (pa18_ccUh_barV hp hs hl2)
    (by rcases CC_KE_34 V ul with h | h <;> simp [h])
    (by rcases CC_KE_34 V vl with h | h <;> simp [h])
    (by change ¬nullSet (ccCell V ul ∩ ccCell V vl); rw [heq, Set.inter_self]
        exact CC_CELL_NOT_NULLSET hp hs hl2)).1

/-- HOL `MCELL4_EXTREME_POINT` (leaf_cell.hl:2793-?). -/
theorem MCELL4_EXTREME_POINT {V : Set V3} {ul vl : List V3} (hs : saturated V)
    (hp : Packing V) (hl1 : leaf V ul) (hl2 : leaf V vl)
    (heq : ccCell V ul = ccCell V vl) (h4 : ccKe V ul = 4) :
    ((ccUh V ul).toFinset : Set V3) = ((ccUh V vl).toFinset : Set V3) := by
  have h4v : ccKe V vl = 4 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h4
  rw [SET_OF_LIST_CC_UH hs hp hl1, SET_OF_LIST_CC_UH hs hp hl2]
  exact CC_CELL_CONVEX_HULL_INJ hp hs hl1 hl2 (by simp [h4]) (by simp [h4v]) heq

/-- HOL `STEM_OF_LEAF` (leaf_cell.hl:2793-?). -/
theorem STEM_OF_LEAF {V : Set V3} {ul : List V3} (hl' : leaf V ul) :
    stem ul = {ul.getD 0 0, ul.getD 1 0} := by
  rw [stem, list3_eq ul hl'.1.1]
  have hinit : initialSublist [ul.getD 0 0, ul.getD 1 0]
      [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := ⟨[ul.getD 2 0], rfl⟩
  rw [((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 _ _).2 ⟨hinit, by simp⟩).1]
  ext t; simp

/-- HOL `FUEIMOV_4` (leaf_cell.hl:2793-2894). -/
theorem FUEIMOV_4 {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (heq : ccCell V ul = ccCell V vl)
    (hst : stem ul = stem vl) (h4 : ccKe V ul = 4) (hne : ul ≠ vl) :
    ccUh V vl = [(ccUh V ul).getD 1 0, (ccUh V ul).getD 0 0, (ccUh V ul).getD 3 0,
      (ccUh V ul).getD 2 0] := by
  have h4v : ccKe V vl = 4 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h4
  have hset4 : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      (ccUh V ul).getD 3 0} : Set V3) = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0,
      (ccUh V vl).getD 2 0, (ccUh V vl).getD 3 0} := by
    rw [← SET_OF_LIST_CC_UH hs hp hl1, ← SET_OF_LIST_CC_UH hs hp hl2]
    exact MCELL4_EXTREME_POINT hs hp hl1 hl2 heq h4
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl2
  have hcard4 : Nat.card ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0,
      (ccUh V ul).getD 3 0} : Set V3) = 4 := by
    rw [← e0, ← e1, ← e2]
    exact CC_CELL_EXTREME_CARD hp hs hl1 (by simp [h4])
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl1.1.1
  have hvl3 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] := list3_eq vl hl2.1.1
  have hU3 : 0 < chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] ((ccUh V ul).getD 3 0) :=
    (show chiMsb ul _ = _ by conv_lhs => rw [hul3]) ▸ K4_CHI_MSB_POS hp hs hl1 h4
  have hV3 : 0 < chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] ((ccUh V vl).getD 3 0) :=
    (show chiMsb vl _ = _ by conv_lhs => rw [hvl3]) ▸ K4_CHI_MSB_POS hp hs hl2 h4v
  rw [e0, e1, e2, f0, f1, f2] at hset4
  have h4s : ∀ (p q r s : V3), ({p, q, r, s} : Set V3) = ([p, q, r, s].toFinset : Set V3) :=
    fun p q r s => by ext t; simp
  rcases pa18_pair_eq_cases (STEM_OF_LEAF hl1 ▸ STEM_OF_LEAF hl2 ▸ hst) with
    ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
  · rw [hv0, hv1, h4s, h4s] at hset4
    rcases LENGTH4_SET2 hcard4 hset4 with ⟨he1, _⟩ | ⟨he1, he2⟩
    · exact absurd (by rw [hul3, hvl3, hv0, hv1, he1]) hne
    · rw [chi_msb_swap_23] at hU3; rw [hv0, hv1, he1, he2] at hV3; linarith
  · rw [hv0, hv1, h4s, h4s] at hset4
    rcases LENGTH4_SET2_SWAP01 hcard4 hset4 with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · rw [chi_msb_swap_01] at hU3; rw [hv0, hv1, he1, he2] at hV3; linarith
    · rw [LIST_OF_CC_UH hs hp hl2, f0.trans hv0, f1.trans hv1, f2.trans he1, he2, e1, e0, e2]

/-- HOL `MXI_NOT_IN_V` (leaf_cell.hl:2894-2948). -/
theorem MXI_NOT_IN_V {V : Set V3} {ul : List V3} (hs : saturated V) (hp : Packing V)
    (hl' : leaf V ul) (h3 : ccKe V ul = 3) : mxi V (ccUh V ul) ∉ V := by
  have hbar := pa18_ccUh_barV hp hs hl'
  have hdist : dist ((ccUh V ul).getD 0 0) (mxi V (ccUh V ul)) = Real.sqrt 2 :=
    (MXI_IN_VORONOI_LIST hp hs hbar (pa18_ccKe_eq3_imp h3)
      (by rw [pa18_ccUh_trunc hp hs hl']; exact hl'.2)).2
  have hdIn : (ccUh V ul).getD 0 0 ∈ V :=
    BARV_SUBSET V 3 (ccUh V ul) hbar (by rw [SET_OF_LIST_CC_UH hs hp hl']; simp)
  have hne : (ccUh V ul).getD 0 0 ≠ mxi V (ccUh V ul) := fun he => by
    rw [he, dist_self] at hdist
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne hdist
  have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  intro hIn
  have h2le := Packing.dist_ge_two hp hdIn hIn hne
  linarith

/-- HOL `MCELL_V_INTER_EXTREME` (leaf_cell.hl:2949-2976). -/
theorem MCELL_V_INTER_EXTREME {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    V ∩ {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
        mxi V (ccUh V ul)} = (ul.toFinset : Set V3) := by
  have hul3 : (ul.toFinset : Set V3) = {ul.getD 0 0, ul.getD 1 0, ul.getD 2 0} := by
    conv_lhs => rw [list3_eq ul hl'.1.1]
    exact pa18_set3 _ _ _
  have hsubV : (ul.toFinset : Set V3) ⊆ V := BARV_SUBSET V 2 ul hl'.1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  rw [f0, f1, f2, hul3]
  ext q
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hqV, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hqV (MXI_NOT_IN_V hs hp hl' h3)
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨hsubV (hul3 ▸ by simp), by simp⟩

/-- HOL `MCELL_EXTREME_DIFF_V` (leaf_cell.hl:2977-3000). -/
theorem MCELL_EXTREME_DIFF_V {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
        mxi V (ccUh V ul)} : Set V3) \ V = {mxi V (ccUh V ul)} := by
  have hsubV : ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0} : Set V3) ⊆ V := by
    rw [← pa18_set3, ← list3_eq ul hl'.1.1]; exact BARV_SUBSET V 2 ul hl'.1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  rw [f0, f1, f2]
  ext q
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
    · exact absurd (hsubV (by simp)) hqV
    · exact absurd (hsubV (by simp)) hqV
    · exact absurd (hsubV (by simp)) hqV
    · rfl
  · rintro rfl; exact ⟨by simp, MXI_NOT_IN_V hs hp hl' h3⟩

/-- HOL `FUEIMOV_3` (leaf_cell.hl:3000-3114). -/
theorem FUEIMOV_3 {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (h3 : ccKe V ul = 3)
    (hst : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} : Set V3)
        = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0})
    (heq : ccCell V ul = ccCell V vl) : ul = vl := by
  have h3v : ccKe V vl = 3 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h3
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl2
  have hset4 := CC_CELL_CONVEX_HULL_INJ (pu := mxi V (ccUh V ul)) (pv := mxi V (ccUh V vl))
    hp hs hl1 hl2 (by simp [h3]) (by simp [h3v]) heq
  have hmxi : mxi V (ccUh V ul) = mxi V (ccUh V vl) :=
    Set.singleton_eq_singleton_iff.mp <| by
      rw [← MCELL_EXTREME_DIFF_V hs hp hl1 h3, ← MCELL_EXTREME_DIFF_V hs hp hl2 h3v, hset4]
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl1.1.1
  have hvl3 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] := list3_eq vl hl2.1.1
  have htri : ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0} : Set V3)
      = {vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} := by
    rw [← pa18_set3, ← pa18_set3, ← hul3, ← hvl3,
      ← MCELL_V_INTER_EXTREME hs hp hl1 h3, ← MCELL_V_INTER_EXTREME hs hp hl2 h3v, hset4]
  have hcard : Nat.card ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0,
      mxi V (ccUh V ul)} : Set V3) = 4 := by
    rw [← e0, ← e1, ← e2]
    exact CC_CELL_EXTREME_CARD hp hs hl1 (by simp [h3])
  obtain ⟨_, d02, _, d12, _, _⟩ := CARD4_ALL_DISTINCT hcard
  have hu2m : ul.getD 2 0 ∈ ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) := htri ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2m
  have hU3 : 0 < chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] (mxi V (ccUh V ul)) :=
    (show chiMsb ul _ = _ by conv_lhs => rw [hul3]) ▸ (CELL3_NONDEG hp hs hl1 h3).2
  have hV3 : 0 < chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] (mxi V (ccUh V vl)) :=
    (show chiMsb vl _ = _ by conv_lhs => rw [hvl3]) ▸ (CELL3_NONDEG hp hs hl2 h3v).2
  rw [e0, e1, f0, f1] at hst
  rcases pa18_pair_eq_cases hst with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
  · rw [hv0, hv1] at hu2m
    rcases hu2m with hc | hc | hc
    · exact absurd hc d02.symm
    · exact absurd hc d12.symm
    · rw [hul3, hvl3, hv0, hv1, hc.symm]
  · rw [hv0, hv1] at hu2m
    rcases hu2m with hc | hc | hc
    · exact absurd hc d12.symm
    · exact absurd hc d02.symm
    · rw [hv0, hv1, hc.symm, chi_msb_swap_01, ← hmxi] at hV3; linarith

end

end Kepler.Text
end

/-! ### Section: `WedgeSplit` -/
section
/-!
# Leaf Cells: Azimuth Base-Shift and Wedge Decomposition

Flyspeck source: `packing/leaf_cell.hl` (lines 3529–3950).

Proves azimuth base-shift monotonicity (`AZIM_BASE_SHIFT_LE`), closed-wedge
splitting (`WEDGE_GE_SPLIT`), open-segment midpoint and affine-wedge inclusions
(`AFF_GT_0_2`, `MIDPOINT_IN_CONV0`, `WEDGE_INTER_AFF_GE`, `AFF_GE_SUBSET_WEDGE_GE`,
`BDXKHTW_PREP_LEMMA`, `WEDGE_SUBSET_WEDGE_GE`, `AFF_INTER_IMP_COPLANAR`, `ADD_NN_ZERO`).
-/

namespace Kepler.Text

open Kepler.Geom Set

noncomputable section

/-- HOL `AZIM_BASE_SHIFT_LE` (leaf_cell.hl:3529-3547), via two applications of
fan.hl:1698 `sum4_azim_fan` (the three-point azimuth addition) and linear
arithmetic. -/
theorem AZIM_BASE_SHIFT_LE (x y b1 b2 w1 w2 : V3)
    (h1 : ¬Collinear3 x y b1) (h2 : ¬Collinear3 x y b2) (h3 : ¬Collinear3 x y w1)
    (h4 : ¬Collinear3 x y w2)
    (h5 : azim x y b1 b2 ≤ azim x y b1 w1) (h6 : azim x y b1 b2 ≤ azim x y b1 w2) :
    azim x y b1 w2 - azim x y b1 w1 = azim x y b2 w2 - azim x y b2 w1 := by
  have hyx : y ≠ x := fun he => h1 (collinear3_of_eq he)
  have e1 := sum4_azim_fan hyx h1 h2 h4 h6
  have e2 := sum4_azim_fan hyx h1 h2 h3 h5
  linarith

/-- HOL `WEDGE_GE_SPLIT` (leaf_cell.hl:3548-3611): inserting an interior ray
splits the closed wedge into two closed wedges (`AZIM_BASE_SHIFT_LE`). -/
theorem WEDGE_GE_SPLIT (u0 u1 u2 u3 w : V3)
    (h2 : ¬Collinear3 u0 u1 u2) (h3 : ¬Collinear3 u0 u1 u3)
    (hw : w ∈ wedge u0 u1 u2 u3) :
    ¬Collinear3 u0 u1 w ∧
      wedgeGe u0 u1 u2 u3 = wedgeGe u0 u1 u2 w ∪ wedgeGe u0 u1 w u3 := by
  rw [wedge, Set.mem_ofPred_eq] at hw
  refine ⟨hw.1, Set.ext fun x => ?_⟩
  simp only [wedgeGe, Set.mem_union, Set.mem_ofPred_eq]
  by_cases hcol : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 u2 x = 0 := by simp only [azim, hcol, or_true, ↓reduceIte]
    rw [hx0]
    exact ⟨fun _ => Or.inl ⟨le_rfl, hw.2.1.le⟩, fun _ => ⟨le_rfl, azim_nonneg u0 u1 u2 u3⟩⟩
  · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle | hgt
    · exact ⟨fun _ => Or.inl ⟨azim_nonneg u0 u1 u2 x, hle⟩,
        fun hx => ⟨azim_nonneg u0 u1 u2 x,
          hx.elim (fun h => h.2.trans hw.2.2.le) (fun _ => hle.trans hw.2.2.le)⟩⟩
    · have hshift := AZIM_BASE_SHIFT_LE u0 u1 u2 w x u3 h2 hw.1 hcol h3 hgt.le hw.2.2.le
      constructor
      · intro hx; exact Or.inr ⟨azim_nonneg u0 u1 w x, by linarith⟩
      · rintro (hx | hx)
        · exact ⟨hx.1, hx.2.trans hw.2.2.le⟩
        · exact ⟨azim_nonneg u0 u1 u2 x, by linarith⟩

/-- HOL `AFF_GT_0_2` (leaf_cell.hl:3589-3602, proved unconditionally by
`AFF_TAC`). -/
theorem AFF_GT_0_2 (v w : V3) :
    conv0 {v, w} = {y | ∃ t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t2 + t3 = 1 ∧
      y = t2 • v + t3 • w} := by
  refine Set.ext fun y => ?_
  rw [conv0, affGt, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hvec, hpos, hone⟩
    by_cases hvw : v = w
    · subst hvw
      have h1 : hfin.toFinset = ({v} : Finset V3) := by ext z; simp
      rw [h1, Finset.sum_singleton] at hvec hone
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hvec, hone]; module⟩
    · have h1 : hfin.toFinset = ({v, w} : Finset V3) := by ext z; simp
      rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton] at hvec hone
      exact ⟨f v, f w, hpos v (Set.mem_insert _ _),
        hpos w (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hone, hvec⟩
  · rintro ⟨t2, t3, h2, h3, h4, h5⟩
    have hfin : (∅ ∪ {v, w} : Set V3).Finite :=
      Set.finite_empty.union ((Set.finite_singleton w).insert v)
    by_cases hvw : v = w
    · subst hvw
      have h1 : hfin.toFinset = ({v} : Finset V3) := by ext z; simp
      refine ⟨fun _ => 1, hfin, ?_, fun _ _ => zero_lt_one, by rw [h1, Finset.sum_singleton]⟩
      rw [h1, Finset.sum_singleton, h5, ← add_smul, h4, one_smul]
    · have h1 : hfin.toFinset = ({v, w} : Finset V3) := by ext z; simp
      refine ⟨fun z => if z = v then t2 else if z = w then t3 else 0, hfin, ?_, ?_, ?_⟩
      · rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton, h5]
        simp [Ne.symm hvw]
      · intro z hz
        rcases hz with rfl | rfl <;> simp [Ne.symm hvw, h2, h3]
      · rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
        simp [Ne.symm hvw, h4]

/-- HOL `MIDPOINT_IN_CONV0` (leaf_cell.hl:3659-?). -/
theorem MIDPOINT_IN_CONV0 (p q : V3) :
    ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∈ conv0 {p, q} := by
  rw [AFF_GT_0_2]
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-- HOL `WEDGE_INTER_AFF_GE` (leaf_cell.hl:3710-3743): the open wedge is
disjoint from both bounding half-planes of the axis. -/
theorem WEDGE_INTER_AFF_GE (u0 u1 v1 v2 : V3) :
    wedge u0 u1 v1 v2 ∩ affGe {u0, u1} {v1} = ∅ ∧
      wedge u0 u1 v1 v2 ∩ affGe {u0, u1} {v2} = ∅ := by
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_inter_iff, wedge, Set.mem_ofPred_eq] at hx
    by_cases h1 : Collinear3 u0 u1 v1
    · simp only [azim, h1, true_or, ↓reduceIte] at hx; norm_num at hx
    · have h0 := (pa18_azim_zero_affGe h1).2 hx.2
      rw [h0] at hx; norm_num at hx
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_inter_iff, wedge, Set.mem_ofPred_eq] at hx
    by_cases hcolx : Collinear3 u0 u1 x
    · simp only [azim, hcolx, or_true, ↓reduceIte] at hx; norm_num at hx
    · have hv2n : ¬Collinear3 u0 u1 v2 := fun hc => by
        have h0 : azim u0 u1 v1 v2 = 0 := by simp only [azim, hc, or_true, ↓reduceIte]
        linarith [hx.1.2.2, azim_nonneg u0 u1 v1 x]
      have hv1n : ¬Collinear3 u0 u1 v1 := fun hc => by
        simp only [azim, hc, true_or, ↓reduceIte] at hx; norm_num at hx
      have hgt := pa18_affGe_affGt_of_ncol hv2n hcolx hx.2
      rw [(azim_eq_azim_iff hv1n hv2n hcolx).2 hgt] at hx
      norm_num at hx

/-- HOL `AFF_GE_SUBSET_WEDGE_GE` (leaf_cell.hl:3744-3766): each bounding
half-plane lies in the closed wedge. -/
theorem AFF_GE_SUBSET_WEDGE_GE (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) :
    affGe {u0, u1} {v1} ⊆ wedgeGe u0 u1 v1 v2 ∧ affGe {u0, u1} {v2} ⊆ wedgeGe u0 u1 v1 v2 := by
  constructor
  · intro x hx
    rw [wedgeGe, Set.mem_ofPred_eq]
    exact ⟨azim_nonneg u0 u1 v1 x,
      ((pa18_azim_zero_affGe h1).2 hx).symm ▸ azim_nonneg u0 u1 v1 v2⟩
  · intro x hx
    have h0 : azim u0 u1 v2 x = 0 := (pa18_azim_zero_affGe h2).2 hx
    rw [wedgeGe, Set.mem_ofPred_eq]
    refine ⟨azim_nonneg u0 u1 v1 x, ?_⟩
    by_cases hcolx : Collinear3 u0 u1 x
    · simp only [azim, hcolx, or_true, ↓reduceIte]; exact azim_nonneg u0 u1 v1 v2
    · have hgt := (azim_eq_zero_iff_alt h2 hcolx).1 h0
      rw [(azim_eq_azim_iff h1 h2 hcolx).2 hgt]

private theorem pa18w3_ne {a b c : V3} (h : ¬Collinear3 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩
  · subst h0; exact (collinear_pair ℝ a c).subset (by intro w; simp)
  · subst h0; exact (collinear_pair ℝ a b).subset (by intro w; simp [or_comm])
  · subst h0; exact (collinear_pair ℝ a b).subset (by intro w; simp)

private theorem pa18w3_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone
    norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have hw₀S : w₀ ∈ (s ∪ t : Set V3) := (Set.Finite.mem_toFinset hfin).1 hw₀F
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      have h1 : (∑ w ∈ hfin.toFinset, f w • (w - w₀) : V3)
          = (∑ w ∈ hfin.toFinset, f w • w) - (∑ w ∈ hfin.toFinset, f w) • w₀ := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => smul_sub _ _ _
      rw [h1, hvec, hone, one_smul]
    have hd : (v - w₀ : V3) ∈ vectorSpan ℝ (s ∪ t : Set V3) := by
      rw [vectorSpan_def, key]
      exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_vsub.2 ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S,
          rfl⟩))
    have hvv : v = (v -ᵥ w₀) +ᵥ w₀ := (vsub_vadd v w₀).symm
    rw [SetLike.mem_coe, hvv,
      AffineSubspace.vadd_mem_iff_mem_direction (v -ᵥ w₀) (subset_affineSpan ℝ (s ∪ t : Set V3)
        hw₀S),
      direction_affineSpan]
    exact hd

private theorem pa18w3_nullSet_affGe2 (u0 u1 v : V3) :
    nullSet (affGe ({u0, u1} : Set V3) ({v} : Set V3)) := by
  refine pa18_coplanar_measure_null ⟨u0, u1, v, fun x hx => ?_⟩ subset_rfl
  rw [← show (({u0, u1} : Set V3) ∪ {v}) = ({u0, u1, v} : Set V3) from by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  exact pa18w3_affsign_mem_affSpan hx

/-- HOL `BDXKHTW_PREP_LEMMA` (leaf_cell.hl:3767-3903). -/
theorem BDXKHTW_PREP_LEMMA {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (_haz : azim u0 u1 v1 v2 ≠ 0)
    (hy : ∃ y, y ∈ X ∩ wedge u0 u1 v1 v2)
    (hx : ∃ x, x ∈ X ∧ x ∉ wedgeGe u0 u1 v1 v2) :
    Convex ℝ X ∧ u0 ≠ u1 ∧ ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 ∧
      ∃ p q, p ∈ X ∩ wedge u0 u1 v1 v2 ∧ q ∈ X \ wedgeGe u0 u1 v1 v2 ∧
        ¬Coplanar ({p, q, u0, u1} : Set V3) ∧
        p ∉ affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2} ∧
        q ∉ affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2} := by
  simp only [mcellSet, Set.mem_ofPred_eq] at hX
  obtain ⟨k, ul, hXk, hbar⟩ := hX
  have hnullX : ¬nullSet X := fun hn => by
    rw [hXk] at hn he; rw [BumpP4.RIJRIED V ul k hn] at he; exact he
  have hk2 : 2 ≤ k := by
    by_contra hc
    rw [hXk] at he; rw [BumpP4.EDGE_IMP_K2 V ul k hs hp hbar (by omega)] at he; exact he
  have hconv : Convex ℝ X := hXk ▸ MCELL_CONVEX hs hp hbar hk2
  have hn1 : ¬Collinear3 u0 u1 v1 := by simpa using GBEWYFX hp hs hl1
  have hn2 : ¬Collinear3 u0 u1 v2 := by simpa using GBEWYFX hp hs hl2
  have h01 : u0 ≠ u1 := (pa18w3_ne hn1).1
  obtain ⟨y, hy⟩ := hy
  obtain ⟨x, hx⟩ := hx
  let s : Set V3 := affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2}
  have hnulls : nullSet s :=
    MeasureTheory.measure_union_null (pa18w3_nullSet_affGe2 u0 u1 v1) (pa18w3_nullSet_affGe2 u0 u1
      v2)
  have hWIA := WEDGE_INTER_AFF_GE u0 u1 v1 v2
  have hys : y ∉ s := fun hc => hc.elim
    (fun h => Set.notMem_empty y (hWIA.1 ▸ ⟨hy.2, h⟩))
    (fun h => Set.notMem_empty y (hWIA.2 ▸ ⟨hy.2, h⟩))
  have hxs : x ∉ s := fun hc => hc.elim
    (fun h => hx.2 ((AFF_GE_SUBSET_WEDGE_GE u0 u1 v1 v2 hn1 hn2).1 h))
    (fun h => hx.2 ((AFF_GE_SUBSET_WEDGE_GE u0 u1 v1 v2 hn1 hn2).2 h))
  have hyX' : y ∈ (X \ s) ∩ wedge u0 u1 v1 v2 := ⟨⟨hy.1, hys⟩, hy.2⟩
  have hxX' : x ∈ (X \ s) \ wedgeGe u0 u1 v1 v2 := ⟨⟨hx.1, hxs⟩, hx.2⟩
  have hkey : ∀ z ∈ X, Collinear3 z u0 u1 → z ∈ s := fun z _ hcol => by
    have hcolz : Collinear3 u0 u1 z := by
      change Collinear ℝ ({u0, u1, z} : Set V3)
      rwa [show ({u0, u1, z} : Set V3) = {z, u0, u1} from by ext w; simp; tauto]
    have haz0 : azim u0 u1 v1 z = 0 := by simp only [azim, hcolz, or_true, ↓reduceIte]
    exact Or.inl ((pa18_azim_zero_affGe hn1).1 haz0)
  have hXsub : X ⊆ (X \ s) ∪ s := fun z hz => by
    by_cases hzs : z ∈ s
    · exact Or.inr hzs
    · exact Or.inl ⟨hz, hzs⟩
  have hsub : (X \ s) ⊆ ((X \ s) ∩ wedge u0 u1 v1 v2) ∪
      ((X \ s) \ wedgeGe u0 u1 v1 v2) ∪ ({u0, u1} : Set V3) := fun z hz => by
    by_cases hzw : z ∈ wedge u0 u1 v1 v2
    · exact Or.inl (Or.inl ⟨hz, hzw⟩)
    · by_cases hzwg : z ∈ wedgeGe u0 u1 v1 v2
      · rcases WEDGE_WEDGE_GE u0 u1 v1 v2 hn1 hn2 hzwg with (h | h) | h
        · exact absurd h hzw
        · exact absurd (Or.inl h) hz.2
        · exact absurd (Or.inr h) hz.2
      · exact Or.inl (Or.inr ⟨hz, hzwg⟩)
  have hncX'' : ¬Coplanar (((X \ s) ∩ wedge u0 u1 v1 v2) ∪
      ((X \ s) \ wedgeGe u0 u1 v1 v2) ∪ ({u0, u1} : Set V3)) := fun hcop =>
    hnullX (MeasureTheory.measure_mono_null hXsub
      (MeasureTheory.measure_union_null
        (pa18_coplanar_measure_null (Geom.Coplanar.subset hsub hcop) subset_rfl) hnulls))
  refine ⟨hconv, h01, hn1, hn2, ?_⟩
  by_contra hcon
  exact hncX'' (COPLANAR_UNION
    (Set.nonempty_iff_ne_empty.mp ⟨_, hyX'⟩)
    (Set.nonempty_iff_ne_empty.mp ⟨_, hxX'⟩)
    (fun p hp hcol => hp.1.2 (hkey p hp.1.1 hcol))
    (fun q hq hcol => hq.1.2 (hkey q hq.1.1 hcol))
    fun p hp q hq => by
      by_contra hc
      exact hcon ⟨p, q, ⟨hp.1.1, hp.2⟩, ⟨hq.1.1, hq.2⟩, hc, hp.1.2, hq.1.2⟩)

/-- HOL `WEDGE_SUBSET_WEDGE_GE` (leaf_cell.hl:3904-3912). -/
theorem WEDGE_SUBSET_WEDGE_GE (u0 u1 u2 u3 : V3) :
    wedge u0 u1 u2 u3 ⊆ wedgeGe u0 u1 u2 u3 :=
  fun _ hy => ⟨hy.2.1.le, hy.2.2.le⟩

/-- HOL `AFF_INTER_IMP_COPLANAR` (leaf_cell.hl:3913-3963). -/
theorem AFF_INTER_IMP_COPLANAR (a b c d : V3)
    (h : (affineSpan ℝ {a, b} : Set V3) ∩ (affineSpan ℝ {c, d} : Set V3) ≠ ∅) :
    Coplanar ({a, b, c, d} : Set V3) := by
  obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr h
  refine AFF_DIM_LE_2_IMP_COPLANAR _ ?_
  have hne : ({a, b, c, d} : Set V3).Nonempty := ⟨a, by simp⟩
  rw [affDim_of_nonempty hne]
  have hdir_le : ∀ p q : V3, (affineSpan ℝ ({p, q} : Set V3)).direction ≤ Submodule.span ℝ ({q - p}
    : Set V3) := by
    intro p q
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert p {q}),
      Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    rcases hu with hu | hu
    · rw [hu]; dsimp only; rw [vsub_self]; exact Submodule.zero_mem _
    · rw [hu]; dsimp only; rw [vsub_eq_sub]; exact Submodule.subset_span (Set.mem_singleton _)
  have hmem1 : ∀ p ∈ ({a, b} : Set V3), p - x ∈ Submodule.span ℝ ({b - a} : Set V3) := fun p hp =>
    hdir_le a b (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hp) hx1)
  have hmem2 : ∀ p ∈ ({c, d} : Set V3), p - x ∈ Submodule.span ℝ ({d - c} : Set V3) := fun p hp =>
    hdir_le c d (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hp) hx2)
  have hkey : vectorSpan ℝ ({a, b, c, d} : Set V3) ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
    by
    have hle1 : Submodule.span ℝ ({b - a} : Set V3) ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
      Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    have hle2 : Submodule.span ℝ ({d - c} : Set V3) ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
      Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton
        _)))
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a {b, c, d}), Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    have hmemu : u - x ∈ Submodule.span ℝ ({b - a, d - c} : Set V3) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with hu | hu | hu | hu <;> rw [hu]
      · exact hle1 (hmem1 a (by simp))
      · exact hle1 (hmem1 b (by simp))
      · exact hle2 (hmem2 c (by simp))
      · exact hle2 (hmem2 d (by simp))
    have hmemx : a - x ∈ Submodule.span ℝ ({b - a, d - c} : Set V3) := hle1 (hmem1 a (by simp))
    change (u - a : V3) ∈ Submodule.span ℝ ({b - a, d - c} : Set V3)
    rw [show (u - a : V3) = (u - x) - (a - x) from by abel_nf]
    exact Submodule.sub_mem _ hmemu hmemx
  have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({b - a, d - c} : Set V3)) ≤ 2 := by
    have hle := finrank_span_finset_le_card (R := ℝ) ({b - a, d - c} : Finset V3)
    unfold Set.finrank at hle
    have hcoe : (({b - a, d - c} : Finset V3) : Set V3) = {b - a, d - c} := by simp
    rw [hcoe] at hle
    exact hle.trans (Finset.card_insert_le _ _ |>.trans (by simp))
  exact_mod_cast (Submodule.finrank_mono hkey).trans hfr2

/-- HOL `NOT_COLLINEAR_AFF_DIM2` is proved above; `ADD_NN_ZERO` here. -/
theorem ADD_NN_ZERO (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : a * x + b * y = 0) : x = 0 ∧ y = 0 := by
  have hax : a * x = 0 := by linarith [mul_nonneg ha.le hx, mul_nonneg hb.le hy]
  have hby : b * y = 0 := by linarith [mul_nonneg ha.le hx, mul_nonneg hb.le hy]
  exact ⟨(mul_eq_zero.1 hax).resolve_left ha.ne', (mul_eq_zero.1 hby).resolve_left hb.ne'⟩


end

end Kepler.Text
end
