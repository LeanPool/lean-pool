/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: ConicCapPositivity, SmallestAngle
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList

/-!
# Marchal Cells: Conic-Cap Positivity and Measurability

Flyspeck source: `packing/marchal3.hl` (lines 2623–3671).
Proves positivity of conic caps intersected with wedges, half-open affine hulls,
and 4-point convex hulls (`CONIC_CAP_WEDGE_EQ_0`, `CONIC_CAP_AFF_GT_EQ_0`,
`CONIC_CAP_INTER_CONVEX_HULL_4_GT_0`), `MEASURABLE_BALL_AFF_GE`, and finite
pair lemmas (`FINITE_LIST_KY_LEMMA_2`, `FINITE_SET_PRODUCT_KY_LEMMA`).
-/

@[expose] public section

/-! ### Section: `ConicCapPositivity` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Collinearity, coplanarity, and linear independence -/

private theorem p15_span_triple {x p q y : V3} {c h : ℝ}
    (hy : y = x + c • (q - x) + h • (p - x)) :
    y ∈ (affineSpan ℝ ({x, p, q} : Set V3) : Set V3) := by
  have hxS : x ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hd3 := Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (by simp :
    q ∈ _)) hxS)
  have hd4 := Submodule.smul_mem _ h (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (by simp :
    p ∈ _)) hxS)
  rw [show y = h • (p - x) +ᵥ (c • (q - x) +ᵥ x) by rw [hy, vadd_eq_add, vadd_eq_add]; abel]
  exact AffineSubspace.vadd_mem_of_mem_direction hd4 (AffineSubspace.vadd_mem_of_mem_direction hd3
    hxS)

private theorem p15_copl_of_coll {u0 u1 a b : V3} (hc : Collinear3 u0 u1 a) :
    Coplanar ({u0, u1, a, b} : Set V3) := by
  by_cases h01 : u0 = u1
  · subst h01
    have hset : ({u0, u0, a, b} : Set V3) = {u0, a, b} := by ext p; simp
    rw [hset]; exact Kepler.Geom.coplanar_triple u0 a b
  · refine ⟨u0, u1, b, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · obtain ⟨c, hc'⟩ := (collinear3_iff_smul (w := u1) (v := u0) (Ne.symm h01)).mp hc
      exact p15_span_triple (x := u0) (p := u1) (q := b) (c := 0) (h := c) (by
        rw [zero_smul, add_zero, ← hc']
        abel)
    · exact mem_affineSpan ℝ (by simp)

private theorem p15_coplML {s : Set V3} (h : Coplanar s) : Coplanar ℝ s := by
  obtain ⟨u, v, w, hsub⟩ := h
  have hdir : vectorSpan ℝ s ≤ Submodule.span ℝ ({u - v, w - v} : Set V3) := by
    have hstep : ∀ z ∈ s, z - v ∈ Submodule.span ℝ ({u - v, w - v} : Set V3) := fun z hz => by
      refine affineSpan_induction (h := hsub hz) ?_ ?_
      · rintro p (rfl | rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · simp
        · exact Submodule.subset_span (by simp)
      · intro c u' v' w' hu' hv' hw'
        rw [show (c • (u' -ᵥ v') +ᵥ w') - v = c • ((u' - v) - (v' - v)) + (w' - v) by
          rw [vadd_eq_add, vsub_eq_sub]; module]
        exact add_mem (Submodule.smul_mem _ c (sub_mem hu' hv')) hw'
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [show (x -ᵥ y : V3) = (x - v) - (y - v) by rw [vsub_eq_sub]; abel]
    exact sub_mem (hstep x hx) (hstep y hy)
  rw [coplanar_iff_finrank_le_two]
  have h2 := finrank_span_finset_le_card (R := ℝ) ({u - v, w - v} : Finset V3)
  have hc : ({u - v, w - v} : Finset V3).card ≤ 2 := Finset.card_le_two
  have hco : (({u - v, w - v} : Finset V3) : Set V3) = {u - v, w - v} := by simp
  rw [Set.finrank, hco] at h2
  exact (Submodule.finrank_mono hdir).trans (h2.trans hc)

private theorem p15_li_of_ncopl {u0 u1 w1 w2 : V3}
    (hcop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3)) :
    LinearIndependent ℝ ![u1 - u0, w1 - u0, w2 - u0] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • (u1 - u0) + g 1 • (w1 - u0) + g 2 • (w2 - u0) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  by_cases h0 : g 0 = 0
  · by_cases h1 : g 1 = 0
    · by_cases h2 : g 2 = 0
      · intro i; fin_cases i <;> assumption
      · rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at hsum
        have hw2 : w2 = u0 := sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left h2)
        have hset : ({u0, u1, w1, w2} : Set V3) = {u0, u1, w1} := by ext p; simp [hw2]; tauto
        exact absurd (hset ▸ coplanar_triple u0 u1 w1) hcop
    · rw [h0, zero_smul, zero_add] at hsum
      have hrel : w1 - u0 = (-g 2 / g 1) • (w2 - u0) := by
        have := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
        simpa [inv_smul_smul₀ h1, smul_neg, smul_smul, div_eq_inv_mul] using this
      refine absurd ⟨u0, u1, w2, fun p hp => ?_⟩ hcop
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact p15_span_triple (x := u0) (p := u1) (q := w2) (c := -g 2 / g 1) (h := 0)
          (by rw [zero_smul, add_zero, ← hrel]; abel)
      · exact mem_affineSpan ℝ (by simp)
  · have hrel : u1 - u0 = (-g 1 / g 0) • (w1 - u0) + (-g 2 / g 0) • (w2 - u0) := by
      have hmove : g 0 • (u1 - u0) = -(g 1 • (w1 - u0) + g 2 • (w2 - u0)) :=
        eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsum)
      have := congrArg ((g 0)⁻¹ • ·) hmove
      simp only [inv_smul_smul₀ h0, smul_neg, smul_add, smul_smul, neg_add] at this
      simpa [div_eq_inv_mul, add_comm] using this
    refine absurd ⟨u0, w1, w2, fun p hp => ?_⟩ hcop
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact p15_span_triple (x := u0) (p := w1) (q := w2) (c := -g 2 / g 0) (h := -g 1 / g 0)
        (by rw [add_assoc, add_comm ((-g 2 / g 0) • _), ← hrel]; abel)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)

/-! ## Bisector point and linear independence in a wedge -/

private theorem p15_coll3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases h : a = x
  · subst h; simp only [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq
    rfl⟩
  · rw [collinear3_iff_smul h, collinear3_iff_smul (sub_ne_zero.mpr h)]; simp

private theorem p15_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [p15_coll3_zero_sub (x := x) (a := a) (b := b), p15_coll3_zero_sub (x := x) (a := a) (b := c)]
  have hpred : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) := funext fun _ => propext (by
    unfold AzimSpec; simp only [sub_zero, sub_ne_zero, dist_eq_norm])
  rw [hpred]

private theorem p15_bisector_exists {v0 v1 w1 w2 : V3}
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2)
    (h0 : 0 < azim v0 v1 w1 w2) :
    ∃ b : V3, azim v0 v1 w1 b = azim v0 v1 w1 w2 / 2 ∧
      ¬ Collinear3 v0 v1 b ∧ LinearIndependent ℝ ![v1 - v0, w1 - v0, b - v0] := by
  have hv0v1 : v0 ≠ v1 := fun he => h1 (collinear3_of_eq he.symm)
  have hdne : v1 - v0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv0v1)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v1 - v0) hdne
  have hax : v1 - v0 = dist v1 v0 • f3 := by rw [dist_eq_norm]; exact halign
  have hax0 : v1 - v0 = dist (v1 - v0) 0 • f3 := by rw [dist_eq_norm, sub_zero]; exact halign
  obtain ⟨ψ, r1, -, hr1, -, hz1, -⟩ := azim_frame_spec h1 h2 hon hax (Ne.symm hv0v1)
  set θ := azim v0 v1 w1 w2
  set b : V3 := v0 + Real.cos (ψ + θ / 2) • f1 + Real.sin (ψ + θ / 2) • f2 with hbdef
  have hbv : b - v0 = Real.cos (ψ + θ / 2) • f1 + Real.sin (ψ + θ / 2) • f2 := by rw [hbdef]; abel
  have hdot1 : (b - v0) ⬝ᵥ f1 = Real.cos (ψ + θ / 2) := by
    rw [hbv, ← inner_eq_dot, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot, hon.1, ← inner_eq_dot, real_inner_comm, inner_eq_dot,
        hon.2.2.2.1]; ring
  have hdot2 : (b - v0) ⬝ᵥ f2 = Real.sin (ψ + θ / 2) := by
    rw [hbv, ← inner_eq_dot, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot, hon.2.1, hon.2.2.2.1]; ring
  have hzb : zOf f1 f2 (b - v0) = Complex.exp ((ψ + θ / 2 : ℝ) * Complex.I) := by
    change _ + _ * Complex.I = _
    rw [hdot1, hdot2, Complex.exp_mul_I]
    push_cast
    ring
  have hbnc : ¬ Collinear3 0 (v1 - v0) (b - v0) := by
    rw [← zOf_ne_zero_iff (e1 := f1) (e2 := f2) (e3 := f3) hon (by rwa [sub_zero]) hdne,
      sub_zero, hzb]
    exact Complex.exp_ne_zero _
  have haz : azim v0 v1 w1 b = θ / 2 := by
    rw [p15_azim_sub_self v0 v1 w1 b,
      azim_eq_ang_of_frame f1 f2 f3 hon hax0 hdne (fun hc => h1 (p15_coll3_zero_sub.mpr hc)) hbnc,
        hzb]
    have hdiv : (zOf f1 f2 (w1 - v0))⁻¹ * Complex.exp ((ψ + θ / 2 : ℝ) * Complex.I)
        = ((r1 : ℝ)⁻¹ : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
      rw [hz1, exp_add_I]
      have hr1c : (r1 : ℂ) ≠ 0 := by exact_mod_cast hr1.ne'
      have hE : Complex.exp ((ψ : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    rw [hdiv, ← Complex.ofReal_inv, ang_ofReal_mul_of_pos (by positivity),
      ang_exp_mul_I (by linarith [azim_nonneg v0 v1 w1 w2])
        (by linarith [azim_lt_two_pi v0 v1 w1 w2])]
  refine ⟨b, haz, fun hc => hbnc (p15_coll3_zero_sub.mp hc), ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • (v1 - v0) + g 1 • (w1 - v0) + g 2 • (b - v0) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have hzax : zOf f1 f2 (v1 - v0) = 0 := by
    change (v1 - v0) ⬝ᵥ f1 + (v1 - v0) ⬝ᵥ f2 * Complex.I = 0
    rw [(axis_perp hax hon).1, (axis_perp hax hon).2]; simp
  have hz : (g 1 : ℂ) * (r1 : ℂ) + (g 2 : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I) = 0 := by
    have h0' := congrArg (fun x => Complex.exp (-(ψ : ℂ) * Complex.I) * zOf f1 f2 x) hsum
    rw [zOf_add, zOf_add, zOf_smul, zOf_smul, zOf_smul, hzax, hzb, show zOf f1 f2 0 = 0 by simp
      [zOf],
      mul_zero, zero_add, mul_zero, hz1] at h0'
    have hE1 : Complex.exp (-(ψ : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hE2 : Complex.exp (-(ψ : ℂ) * Complex.I) * Complex.exp ((ψ + θ / 2 : ℝ) * Complex.I) =
        Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_add, mul_left_comm, mul_left_comm (Complex.exp _) (r1 : ℂ), hE1, mul_one,
      mul_left_comm, hE2] at h0'
    exact h0'
  have him : g 2 * Real.sin (θ / 2) = 0 := by
    have h4 := congrArg Complex.im hz
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h4
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, Complex.zero_im, zero_mul, zero_add, mul_zero, add_zero, mul_one] at h4
    exact h4
  have hg2 : g 2 = 0 := (mul_eq_zero.mp him).resolve_right
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [azim_lt_two_pi v0 v1 w1 w2])).ne'
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
    have hre := congrArg Complex.re hz; rw [hg2] at hre; simpa using hre)).resolve_right hr1.ne'
  rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hsum
  have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hdne
  intro i; fin_cases i <;> assumption

/-! ## Affine-box volume positivity -/

private noncomputable def p15_bvec (u0 u1 w1 w2 : V3) : Fin 3 → V3 := ![u1 - u0, w1 - u0, w2 - u0]

private noncomputable def p15_comboMap (u0 u1 w1 w2 : V3) : V3 →ₗ[ℝ] V3 where
  toFun v := ∑ i : Fin 3, (WithLp.ofLp v) i • p15_bvec u0 u1 w1 w2 i
  map_add' x y := by simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Pi.smul_apply, smul_eq_mul]

private theorem p15_comboMap_det {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    LinearMap.det (p15_comboMap u0 u1 w1 w2) ≠ 0 := by
  have hinj : Function.Injective (p15_comboMap u0 u1 w1 w2) := LinearMap.ker_eq_bot.mp <|
    LinearMap.ker_eq_bot'.mpr fun x hx => by
      have hg := (Fintype.linearIndependent_iff.mp hli) (fun i => (WithLp.ofLp x) i) hx
      ext i; exact hg i
  exact (LinearEquiv.isUnit_det'
    (LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)).ne_zero

private theorem p15_ne_of_li {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    u0 ≠ u1 ∧ w1 ≠ u0 ∧ w1 ≠ u1 ∧ w2 ≠ u0 ∧ w2 ≠ u1 ∧ w1 ≠ w2 := by
  have hg := Fintype.linearIndependent_iff.mp hli
  have kill : ∀ (v : Fin 3 → ℝ) (i : Fin 3), v i ≠ 0 →
      v 0 • (u1 - u0) + v 1 • (w1 - u0) + v 2 • (w2 - u0) = 0 → False := fun v i hvi h =>
    hvi (hg v (by simpa [Fin.sum_univ_three, p15_bvec] using h) i)
  refine ⟨fun h => kill ![1, 0, 0] 0 (by simp) (by simp [h]),
    fun h => kill ![0, 1, 0] 1 (by simp) (by simp [h]),
    fun h => kill ![1, -1, 0] 0 (by simp) (by simp [h]),
    fun h => kill ![0, 0, 1] 2 (by simp) (by simp [h]),
    fun h => kill ![1, 0, -1] 0 (by simp) (by simp [h]),
    fun h => kill ![0, 1, -1] 1 (by simp) (by simp [h])⟩

private theorem p15_mem_affGt {u0 u1 w1 w2 : V3} {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h1 : u0 ≠ u1) (h2 : w1 ≠ u0) (h3 : w1 ≠ u1) (h4 : w2 ≠ u0) (h5 : w2 ≠ u1) (h6 : w1 ≠ w2) :
    (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 ∈
      affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) := by
  have hfin : (({u0, u1} : Set V3) ∪ {w1, w2}).Finite :=
    ((Set.finite_singleton u1).insert u0).union ((Set.finite_singleton w2).insert w1)
  set f : V3 → ℝ := fun p => if p = u0 then 1 - x - y - z else if p = u1 then x
    else if p = w1 then y else if p = w2 then z else 0
  have hTF : hfin.toFinset = ({u0, u1, w1, w2} : Finset V3) := by
    ext p; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU0 : u0 ∉ insert u1 (insert w1 ({w2} : Finset V3)) := by simp [h1, h2.symm, h4.symm]
  have hU1 : u1 ∉ insert w1 ({w2} : Finset V3) := by simp [h3.symm, h5.symm]
  have hU2 : w1 ∉ ({w2} : Finset V3) := by simp [h6]
  refine ⟨f, hfin, ?_, ?_, ?_⟩
  · rw [hTF, Finset.sum_insert hU0, Finset.sum_insert hU1, Finset.sum_insert hU2,
    Finset.sum_singleton]
    simp only [f, h1.symm, h2, h3, h4, h5, h6.symm, ↓reduceIte]; abel
  · rintro w (rfl | rfl) <;> simp [f, h2, h3, h4, h5, h6.symm, hy, hz]
  · rw [hTF, Finset.sum_insert hU0, Finset.sum_insert hU1, Finset.sum_insert hU2,
    Finset.sum_singleton]
    simp only [f, h1.symm, h2, h3, h4, h5, h6.symm, ↓reduceIte]; ring

private theorem p15_mem_convexHull {u0 u1 w1 w2 : V3} {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hsum : x + y + z < 1) :
    (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  have hσ : 0 < y + z := by linarith
  have hden : 1 - (y + z) ≠ 0 := by linarith
  have hAin : ((1 - x - y - z) / (1 - (y + z))) • u0 + (x / (1 - (y + z))) • u1 ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) :=
    segment_subset_convexHull (by simp) (by simp) ⟨_, _, div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by rw [← add_div, show 1 - x - y - z + x = 1 - (y + z)
        by ring, div_self hden], rfl⟩
  have hBin : (y / (y + z)) • w1 + (z / (y + z)) • w2 ∈ convexHull ℝ ({u0, u1, w1, w2} : Set V3) :=
    segment_subset_convexHull (by simp) (by simp) ⟨_, _, div_nonneg hy.le hσ.le,
      div_nonneg hz.le hσ.le, by rw [← add_div, div_self hσ.ne'], rfl⟩
  refine (convex_convexHull ℝ _).segment_subset hAin hBin ⟨1 - (y + z), y + z, by linarith, by
    linarith, by ring, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _
      hσ.ne']; abel

private theorem p15_norm_triple (b1 b2 b3 : V3) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ‖x • b1 + y • b2 + z • b3‖ ≤ x * ‖b1‖ + (y * ‖b2‖ + z * ‖b3‖) := by
  calc ‖x • b1 + y • b2 + z • b3‖
      ≤ ‖x • b1‖ + (‖y • b2‖ + ‖z • b3‖) := by
        rw [add_assoc]; exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = x * ‖b1‖ + (y * ‖b2‖ + z * ‖b3‖) := by
        simp [norm_smul, abs_of_pos hx, abs_of_pos hy, abs_of_pos hz]

private theorem p15_mem_of_good {u0 u1 w1 w2 v : V3} {r a : ℝ}
    (h1 : u0 ≠ u1) (h2 : w1 ≠ u0) (h3 : w1 ≠ u1) (h4 : w2 ≠ u0) (h5 : w2 ≠ u1) (h6 : w1 ≠ w2)
    (hx0 : 0 < (WithLp.ofLp v) 0) (hy0 : 0 < (WithLp.ofLp v) 1) (hz0 : 0 < (WithLp.ofLp v) 2)
    (hC1 : (WithLp.ofLp v) 0 * dist u0 u1 > (WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 *
      dist u0 w2)
    (hC2 : (WithLp.ofLp v) 0 * dist u0 u1 * (1 - a) > (1 + a) * ((WithLp.ofLp v) 1 * dist u0 w1 +
      (WithLp.ofLp v) 2 * dist u0 w2))
    (hball : ‖p15_comboMap u0 u1 w1 w2 v‖ < r) (hsum : (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 +
      (WithLp.ofLp v) 2 < 1) :
    u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set
      V3) ∧
    u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3)
      := by
  set x := (WithLp.ofLp v) 0; set y := (WithLp.ofLp v) 1; set z := (WithLp.ofLp v) 2
  have hD : 0 < dist u0 u1 := dist_pos.mpr h1
  have hδlow : ∀ w : V3, -(dist u0 w * dist u0 u1) ≤ (w - u0) ⬝ᵥ (u1 - u0) := fun w => by
    have hcs : |(w - u0) ⬝ᵥ (u1 - u0)| ≤ dist u0 w * dist u0 u1 := by
      rw [← inner_eq_dot, ← dist_comm w u0, ← dist_comm u1 u0, dist_eq_norm, dist_eq_norm]
      exact abs_real_inner_le_norm _ _
    linarith [neg_abs_le ((w - u0) ⬝ᵥ (u1 - u0))]
  have h11 : (u1 - u0) ⬝ᵥ (u1 - u0) = dist u0 u1 * dist u0 u1 := by
    change (u1 - u0 : V3) ⬝ᵥ (u1 - u0 : V3) = _
    rw [← norm_sq_eq_dot, pow_two, ← dist_eq_norm, dist_comm]
  have hcmb : p15_comboMap u0 u1 w1 w2 v = x • (u1 - u0) + y • (w1 - u0) + z • (w2 - u0) := by
    dsimp only [p15_comboMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [Fin.sum_univ_three]; simp
      [p15_bvec, x, y, z]
  have hdoteq : (p15_comboMap u0 u1 w1 w2 v) ⬝ᵥ (u1 - u0) =
      x * (dist u0 u1 * dist u0 u1) + y * ((w1 - u0) ⬝ᵥ (u1 - u0)) + z * ((w2 - u0) ⬝ᵥ (u1 - u0)) :=
        by
    rw [hcmb, ← inner_eq_dot, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot, h11]
  have hnormUB : ‖p15_comboMap u0 u1 w1 w2 v‖ ≤ x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2)
    := by
    simpa [hcmb, norm_sub_rev, dist_eq_norm] using p15_norm_triple (u1 - u0) (w1 - u0) (w2 - u0) hx0
      hy0 hz0
  have hδ1ge : -(y * dist u0 w1 * dist u0 u1) ≤ y * ((w1 - u0) ⬝ᵥ (u1 - u0)) := by
    nlinarith only [hy0, hδlow w1]
  have hδ2ge : -(z * dist u0 w2 * dist u0 u1) ≤ z * ((w2 - u0) ⬝ᵥ (u1 - u0)) := by
    nlinarith only [hz0, hδlow w2]
  have hconemem : u0 + p15_comboMap u0 u1 w1 w2 v ∈ rconeGt u0 u1 a := by
    change (u0 + p15_comboMap u0 u1 w1 w2 v - u0) ⬝ᵥ (u1 - u0) >
      dist (u0 + p15_comboMap u0 u1 w1 w2 v) u0 * dist u1 u0 * a
    rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, dist_comm u1 u0]
    by_cases ha0 : 0 ≤ a
    · have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnormUB hD.le) ha0
      nlinarith only [hdoteq, hδ1ge, hδ2ge, hC2, hD, hbound]
    · have hR : ‖p15_comboMap u0 u1 w1 w2 v‖ * dist u0 u1 * a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) hD.le) (le_of_not_ge ha0)
      nlinarith only [hdoteq, hδ1ge, hδ2ge, hR, mul_pos hD (show 0 < x * dist u0 u1 - y * dist u0 w1
        - z * dist u0 w2 by linarith only [hC1])]
  have hcap : u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a :=
    ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hball.le),
      hconemem⟩
  have hqform : u0 + p15_comboMap u0 u1 w1 w2 v = (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 :=
    by
    rw [hcmb]; module
  exact ⟨⟨hcap, hqform ▸ p15_mem_affGt hy0 hz0 h1 h2 h3 h4 h5 h6⟩,
    ⟨hcap, hqform ▸ p15_mem_convexHull hx0 hy0 hz0 hsum⟩⟩

private theorem p15_box_pos {u0 u1 w1 w2 : V3} {r a : ℝ} (hr : 0 < r) (ha : a < 1)
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    0 < volume.real (conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3)) ∧
    0 < volume.real (conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3)) := by
  obtain ⟨hu0u1, hw1u0, hw1u1, hw2u0, hw2u1, hw1w2⟩ := p15_ne_of_li hli
  have hD : 0 < dist u0 u1 := dist_pos.mpr hu0u1
  have hE : 0 < dist u0 w1 := dist_pos.mpr (Ne.symm hw1u0)
  have hF : 0 < dist u0 w2 := dist_pos.mpr (Ne.symm hw2u0)
  have hκ_ex : ∃ κ : ℝ, 0 < κ ∧ κ * dist u0 u1 > dist u0 w1 + dist u0 w2 ∧
      κ * dist u0 u1 * (1 - a) > (1 + a) * (dist u0 w1 + dist u0 w2) := by
    set D := dist u0 u1; set S := dist u0 w1 + dist u0 w2
    have hS : 0 < S := by linarith only [hE, hF]
    have h1ma : 0 < 1 - a := by linarith only [ha]
    by_cases h1a : 0 < 1 + a
    · have hTD : 0 < (1 - a) * D := mul_pos h1ma hD
      refine ⟨(2 * ((1 + a) * S) + (1 - a) * (D + 2 * S)) / ((1 - a) * D),
        div_pos (by nlinarith only [h1a, h1ma, hS, hD]) hTD, ?_, ?_⟩
      · have h1 : S * (1 - a) < (2 * ((1 + a) * S) + (1 - a) * (D + 2 * S)) / ((1 - a) * D) * D * (1
        - a) := by
          rw [mul_assoc, mul_comm D (1 - a), div_mul_cancel₀ _ hTD.ne']; nlinarith only [h1a, h1ma,
            hS, hD]
        exact lt_of_mul_lt_mul_right h1 h1ma.le
      · rw [mul_assoc, mul_comm D (1 - a), div_mul_cancel₀ _ hTD.ne']; nlinarith only [h1a, h1ma,
        hS, hD]
    · refine ⟨(D + S) / D, div_pos (by linarith only [hD, hS]) hD, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hD.ne']; linarith only [hD]
      · rw [div_mul_cancel₀ _ hD.ne']; nlinarith only [h1a, h1ma, hS, hD]
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ := hκ_ex
  set P := κ + 2; set Q := κ * dist u0 u1 + dist u0 w1 + dist u0 w2
  have hP : 0 < P := by linarith only [hκ0]
  have hQ : 0 < Q := by nlinarith only [hκ0, hD, hE, hF]
  set c := min (1 / (2 * P)) (r / (2 * Q))
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c * P < 1 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * P)) (r / (2 * Q))) hP.le
    rw [show 1 / (2 * P) * P = 1 / 2 by field_simp] at h1; linarith
  have hc2 : c * Q < r := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * P)) (r / (2 * Q))) hQ.le
    rw [show r / (2 * Q) * Q = r / 2 by field_simp] at h1; linarith
  set vstar : V3 := WithLp.toLp 2 ![c * κ, c, c]
  have hcont : ∀ i : Fin 3, Continuous fun v : V3 => (WithLp.ofLp v) i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  set G : Set V3 := (fun v : V3 => (WithLp.ofLp v) 0) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 1) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 2) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 - ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp
      v) 2 * dist u0 w2)) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 * (1 - a) - (1 + a) * ((WithLp.ofLp v) 1 * dist u0
      w1 + (WithLp.ofLp v) 2 * dist u0 w2)) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 + (WithLp.ofLp v) 2) ⁻¹' Set.Ioo 0 1 ∩
    (p15_comboMap u0 u1 w1 w2) ⁻¹' Metric.ball 0 r
  have hGopen : IsOpen G := by
    have hc0c : Continuous fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 := (hcont 0).mul
      continuous_const
    have hc1c : Continuous fun v : V3 => (WithLp.ofLp v) 1 * dist u0 w1 := (hcont 1).mul
      continuous_const
    have hc2c : Continuous fun v : V3 => (WithLp.ofLp v) 2 * dist u0 w2 := (hcont 2).mul
      continuous_const
    exact ((((((isOpen_Ioi.preimage (hcont 0)).inter (isOpen_Ioi.preimage (hcont 1))).inter
      (isOpen_Ioi.preimage (hcont 2))).inter (isOpen_Ioi.preimage (hc0c.sub (hc1c.add hc2c)))).inter
      (isOpen_Ioi.preimage ((hc0c.mul continuous_const).sub (continuous_const.mul (hc1c.add
        hc2c))))).inter
      (isOpen_Ioo.preimage (((hcont 0).add (hcont 1)).add (hcont 2)))).inter
      (Metric.isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional _))
  have hvG : vstar ∈ G := by
    simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, sub_pos,
      Metric.mem_ball, dist_zero_right, vstar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    refine ⟨⟨⟨⟨⟨⟨mul_pos hc0 hκ0, hc0⟩, hc0⟩, by nlinarith only [hc0, hκ1]⟩,
      by nlinarith only [hc0, hκ2]⟩, ⟨by nlinarith only [hc0, hκ0], by nlinarith only [hc1]⟩⟩, ?_⟩
    have hcmbv : p15_comboMap u0 u1 w1 w2 (WithLp.toLp 2 ![c * κ, c, c]) =
        (c * κ) • (u1 - u0) + c • (w1 - u0) + c • (w2 - u0) := by
      dsimp only [p15_comboMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [Fin.sum_univ_three]; simp
        [p15_bvec]
    have hnb := p15_norm_triple (u1 - u0) (w1 - u0) (w2 - u0) (mul_pos hc0 hκ0) hc0 hc0
    rw [norm_sub_rev u1 u0, norm_sub_rev w1 u0, norm_sub_rev w2 u0,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at hnb
    rw [hcmbv]; linarith only [hnb, hc2]
  obtain ⟨ε, hε0, hεsub⟩ := Metric.isOpen_iff.mp hGopen vstar hvG
  have hposB : 0 < volume.real (Metric.ball vstar ε) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (IsOpen.measure_pos volume Metric.isOpen_ball ⟨vstar,
      Metric.mem_ball_self hε0⟩).ne'
      measure_ball_lt_top.ne
  have hposI : 0 < volume.real ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar
    ε) := by
    rw [show (fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε =
      (fun p : V3 => u0 + p) '' (p15_comboMap u0 u1 w1 w2 '' Metric.ball vstar ε) by
        rw [← Set.image_comp]
        rfl,
      volume_real_add_left u0, Measure.real_def, Measure.addHaar_image_linearMap,
        ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real_def]
    exact mul_pos (abs_pos.mpr (p15_comboMap_det hli)) hposB
  have hgood : ∀ v ∈ Metric.ball vstar ε,
      u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} :
        Set V3) ∧
      u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set
        V3) := fun v hv => by
    have hmem := hεsub hv
    simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, sub_pos,
      Metric.mem_ball, dist_zero_right] at hmem
    obtain ⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hz0⟩, hC1⟩, hC2⟩, ⟨_, hsum⟩⟩, hball⟩ := hmem
    exact p15_mem_of_good hu0u1 hw1u0 hw1u1 hw2u0 hw2u1 hw1w2 hx0 hy0 hz0 hC1 hC2 hball hsum
  have hTfin : ∀ T : Set V3, T ⊆ Metric.closedBall u0 r → volume T ≠ ⊤ := fun T hT =>
    ((measure_mono fun p hp => Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp (hT
      hp)])).trans_lt
      (measure_ball_lt_top (x := u0) (r := r + 1))).ne
  have hfinI : volume ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) ≠ ⊤
    :=
    hTfin _ (by rintro _ ⟨v, hv, rfl⟩; exact (hgood v hv).1.1.1)
  have hmono : ∀ T : Set V3, T ⊆ Metric.closedBall u0 r →
      ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) ⊆ T →
      0 < volume.real T := fun T hT hsub =>
    lt_of_lt_of_le hposI (by rw [Measure.real_def, Measure.real_def]; exact
      (ENNReal.toReal_le_toReal hfinI (hTfin T hT)).mpr (measure_mono hsub))
  constructor
  · apply hmono _ (Set.inter_subset_left.trans Set.inter_subset_left)
    rintro _ ⟨v, hv, rfl⟩
    exact (hgood v hv).1
  · apply hmono _ (Set.inter_subset_left.trans Set.inter_subset_left)
    rintro _ ⟨v, hv, rfl⟩
    exact (hgood v hv).2

/-! ## marchal3.hl:2623–3671: conic caps, measurability, pair calculus -/

/-- marchal3.hl:2623 `CONIC_CAP_WEDGE_EQ_0`. -/
theorem CONIC_CAP_WEDGE_EQ_0 (v0 v1 : V3) (a r : ℝ) (w1 w2 : V3) (ha : a < 1) (hr : 0 < r)
    (h : volume.real (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) = 0) :
    Coplanar ℝ ({v0, v1, w1, w2} : Set V3) := by
  by_contra hcop
  have hcopG : ¬ Coplanar ({v0, v1, w1, w2} : Set V3) := fun hc => hcop (p15_coplML hc)
  have h1 : ¬ Collinear3 v0 v1 w1 := fun hc => hcopG (p15_copl_of_coll hc)
  have h2 : ¬ Collinear3 v0 v1 w2 := fun hc => hcopG (by
    have hset : ({v0, v1, w1, w2} : Set V3) = {v0, v1, w2, w1} := by ext p; simp; tauto
    exact hset ▸ p15_copl_of_coll hc)
  have haz_ne : azim v0 v1 w1 w2 ≠ 0 := fun h0 => by
    have hmem := (azim_eq_zero_iff_alt h1 h2).mp h0
    have hzw : v0 ≠ v1 := fun he => h1 (collinear3_of_eq he.symm)
    obtain ⟨c, -, h', hpeq⟩ := (affGt_pair_iff hzw (fun he => h1 (collinear3_pair_left he))
      (fun he => h1 (collinear3_pair_right he))).mp hmem
    refine hcopG ⟨v0, v1, w1, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p15_span_triple (x := v0) (p := v1) (q := w1) (c := c) (h := h') (by
        rw [show p = (p - v0) + v0 by abel, hpeq]
        abel)
  have hθ0 : 0 < azim v0 v1 w1 w2 := lt_of_le_of_ne (azim_nonneg v0 v1 w1 w2) haz_ne.symm
  obtain ⟨b, hbz, hbnc, hbli⟩ := p15_bisector_exists h1 h2 hθ0
  have hbw : wedge v0 v1 w1 b = affGt ({v0, v1} : Set V3) ({w1, b} : Set V3) :=
    wedge_eq_affGt h1 hbnc (by linarith) (by linarith [azim_lt_two_pi v0 v1 w1 w2])
  have hsub : wedge v0 v1 w1 b ⊆ wedge v0 v1 w1 w2 := fun y ⟨hnc, hpos, hlt⟩ => ⟨hnc, hpos, by
    linarith⟩
  have hbox := hbw ▸ (p15_box_pos hr ha hbli).1
  have hsubset : conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2 ⊆ Metric.ball v0 (r + 1) := by
    intro p hp
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hp.1.1])
  have hBne : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ≠ ⊤ :=
    ((measure_mono hsubset).trans_lt measure_ball_lt_top).ne
  have hB0 : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) = 0 :=
    by_contra fun hB0' => absurd h (ENNReal.toReal_pos hB0' hBne).ne'
  have hA0 : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 b) = 0 :=
    le_antisymm ((measure_mono (Set.inter_subset_inter_right _ hsub)).trans hB0.le) bot_le
  exact absurd hbox (by rw [Measure.real_def, hA0]; simp)

/-- marchal3.hl:2657 `CONIC_CAP_AFF_GT_EQ_0`. -/
theorem CONIC_CAP_AFF_GT_EQ_0 (v0 v1 : V3) (a r : ℝ) (w1 w2 : V3) (ha : a < 1) (hr : 0 < r)
    (h : volume.real (conicCap v0 v1 r a ∩ affGt {v0, v1} {w1, w2}) = 0) :
    Coplanar ℝ ({v0, v1, w1, w2} : Set V3) := by
  by_contra hcop
  exact absurd (p15_box_pos hr ha (p15_li_of_ncopl fun hc => hcop (p15_coplML hc))).1 (by
    rw [h]
    exact lt_irrefl 0)

/-- marchal3.hl:2708 `CONIC_CAP_INTER_CONVEX_HULL_4_GT_0`. -/
theorem CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 (u0 u1 w1 w2 : V3) (r a : ℝ) (hr : 0 < r)
    (ha : a < 1) (_ha0 : 0 ≤ a) (hcop : ¬Coplanar ℝ ({u0, u1, w1, w2} : Set V3)) :
    0 < volume.real (conicCap u0 u1 r a ∩ convexHull ℝ {u0, u1, w1, w2}) :=
  (p15_box_pos hr ha (p15_li_of_ncopl fun hc => hcop (p15_coplML hc))).2

private theorem p15_convex_affGe (s t : Set V3) : Convex ℝ (affGe s t) := by
  rintro x ⟨f1, hfin, h1sum, h1pos, h1lin⟩ y ⟨f2, _, h2sum, h2pos, h2lin⟩ a b ha hb hab
  refine ⟨fun w => a * f1 w + b * f2 w, hfin, ?_, fun w hw => add_nonneg (mul_nonneg ha (h1pos w
    hw)) (mul_nonneg hb (h2pos w hw)), ?_⟩
  · simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, h1sum, h2sum]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1lin, h2lin, mul_one, mul_one,
    hab]

/-- marchal3.hl:3573 `MEASURABLE_BALL_AFF_GE`. -/
theorem MEASURABLE_BALL_AFF_GE (z : V3) (r : ℝ) (s t : Set V3) :
    NullMeasurableSet (Metric.ball z r ∩ affGe s t) volume :=
  Convex.nullMeasurableSet (μ := volume) ((convex_ball z r).inter (p15_convex_affGe s t))

/-- marchal3.hl:3582 `FINITE_LIST_KY_LEMMA_2`. -/
theorem FINITE_LIST_KY_LEMMA_2 {α : Type*} (s : Set α) (hs : s.Finite) :
    {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, y = [u0, u1]}.Finite := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, y = [u0, u1]} = (fun p : α × α => [p.1, p.2]) '' (s
    ×ˢ s) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, hu0, u1, hu1, h⟩ => ⟨(u0, u1), ⟨hu0, hu1⟩, h.symm⟩,
      fun ⟨p, ⟨hu0, hu1⟩, h⟩ => ⟨p.1, hu0, p.2, hu1, h.symm⟩⟩
  rw [heq]; exact (hs.prod hs).image _

/-- marchal3.hl:3597 `FINITE_SET_PRODUCT_KY_LEMMA`. -/
theorem FINITE_SET_PRODUCT_KY_LEMMA {α : Type*} (s : Set α) (hs : s.Finite) :
    {e : Set α | ∃ u0 ∈ s, ∃ u1 ∈ s, e = {u0, u1}}.Finite := by
  have heq : {e : Set α | ∃ u0 ∈ s, ∃ u1 ∈ s, e = {u0, u1}} = (fun p : α × α => {p.1, p.2}) '' (s ×ˢ
    s) := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, hu0, u1, hu1, h⟩ => ⟨(u0, u1), ⟨hu0, hu1⟩, h.symm⟩,
      fun ⟨p, ⟨hu0, hu1⟩, h⟩ => ⟨p.1, hu0, p.2, hu1, h.symm⟩⟩
  rw [heq]; exact (hs.prod hs).image _

end Kepler.Text
end

/-! ### Section: `SmallestAngle` -/
section
/-!
# Marchal Cells: Voronoi Dimension, Continuity, and Smallest-Angle Lines

Flyspeck source: `packing/marchal3.hl` (lines 1050–1330 and 2170–2620).

Establishes two-point circumradius bounds and Voronoi dimension (`HL_2`,
`HL_LE_SQRT2_IMP_BARV_1`), boundedness and dihedral helpers (`RCONE_GT_SUBSET`,
`SUBSPACE_BOUNDED_EQ_TRIVIAL`, `DIHV_SYM_2`), finiteness of cell edge sets
(`AFFINE_HULL_3_INSERT`, `FINITE_EDGE_X2`), continuity of lifted real functionals,
the `smallestAngleLine` construction (`SMALLEST_ANGLE_LINE_EXISTS`,
`SMALLEST_ANGLE_IN_CONVEX_HULL`, `SMALLEST_ANGLE_LINE_PROPERTY`), and radius-8
cell containment (`MCELL_SUBSET_BALL8`, `FINITE_MCELL_SET_LEMMA_2`).
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-- marchal3.hl:1034 `HL_2` (HOL: `hl [u; v] = inv (&2) * dist (u, v)`). -/
theorem HL_2 (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : ([u, v].toFinset : Set V3) = ({u, v} : Set V3) := by ext x; simp
  have hcc : circumcenter ({u, v} : Set V3) = midpoint ℝ u v := CIRCUMCENTER_2 u v
  have hexi : ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3), c = dist (circumcenter ({u, v} : Set V3)) w :=
    ⟨dist (midpoint ℝ u v) u, fun w hw => by
      rw [hcc]; rcases hw with rfl | rfl <;> simp⟩
  have key := Classical.epsilon_spec hexi u (Set.mem_insert u {v})
  change radV (([u, v].toFinset : Set V3)) = _
  rw [hset, radV, key, hcc]; simp; ring

private def p15_dotR (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a.ofLp x.ofLp y.ofLp
  map_smul' r x := by
    change a.ofLp ⬝ᵥ (r • x.ofLp) = r * (a.ofLp ⬝ᵥ x.ofLp)
    rw [dotProduct_smul, smul_eq_mul]

private theorem p15_finrank_ker_dot {a : V3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (p15_dotR a)) = 2 := by
  have hDpos : (0 : ℝ) < a ⬝ᵥ a := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr ha) 2
  have hrange_ne : LinearMap.range (p15_dotR a) ≠ ⊥ := fun hbot => by
    have hx : p15_dotR a a ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ ⟨a, rfl⟩
    exact hDpos.ne' ((Submodule.mem_bot (R := ℝ)).mp hx)
  have hnk := LinearMap.finrank_range_add_finrank_ker (p15_dotR a)
  rw [finrank_euclideanSpace_fin] at hnk
  have hfrle : Module.finrank ℝ (LinearMap.range (p15_dotR a)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  have hfrne : Module.finrank ℝ (LinearMap.range (p15_dotR a)) ≠ 0 :=
    fun h => hrange_ne (Submodule.finrank_eq_zero.mp h)
  omega

private theorem p15_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  rw [BIS_EQ_HYPERPLANE, show {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
      {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  exact affDim_hyperplane (sub_ne_zero.mpr hne.symm) _

private theorem p15_affDim_voronoiList2 (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    affDim (voronoiList V [u0, u1]) = 2 := by
  classical
  set S : Set V3 := voronoiList V [u0, u1]
  set p : V3 := u0 + (2 : ℝ)⁻¹ • (u1 - u0)
  set d2 : ℝ := dist u0 u1 / 2
  have hd2pos : 0 ≤ d2 := by positivity
  have hd2lt : d2 < Real.sqrt 2 := by rwa [HL_2] at hhl
  have hmid0 : p - u0 = (2 : ℝ)⁻¹ • (u1 - u0) := by simp only [p]; module
  have hmid1 : p - u1 = -((2 : ℝ)⁻¹ • (u1 - u0)) := by simp only [p]; module
  have hpu0 : ‖p - u0‖ = d2 := by
    rw [hmid0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      ← dist_eq_norm, dist_comm]; ring
  have hpu1 : ‖p - u1‖ = d2 := by
    rw [hmid1, norm_neg, ← hmid0, hpu0]
  set D : Submodule ℝ V3 := LinearMap.ker (p15_dotR (u1 - u0))
  have hD2 : Module.finrank ℝ D = 2 := p15_finrank_ker_dot (sub_ne_zero.mpr hne.symm)
  have hDmid0 : ∀ v ∈ D, inner ℝ (p - u0) v = 0 := fun v hv => by
    have hv' : (u1 - u0) ⬝ᵥ v = 0 := LinearMap.mem_ker.mp hv
    rw [hmid0, real_inner_smul_left, inner_eq_dot, hv', mul_zero]
  have hDmid1 : ∀ v ∈ D, inner ℝ (p - u1) v = 0 := fun v hv => by
    rw [hmid1, inner_neg_left, ← hmid0, hDmid0 v hv, neg_zero]
  have hd2sq : d2 ^ 2 < 2 := by
    nlinarith only [hd2lt, hd2pos, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  set s : ℝ := Real.sqrt (4 - d2 ^ 2)
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hsd2 : d2 < s := by
    have hsq : d2 ^ 2 < s ^ 2 := by rw [Real.sq_sqrt (by linarith only [hd2sq])]; linarith only
      [hd2sq]
    exact lt_of_pow_lt_pow_left₀ 2 hsnn hsq
  set R : ℝ := (s - d2) / 4
  have hRpos : 0 < R := by positivity
  have hmargin : ∀ w ∈ V, w ≠ u0 → w ≠ u1 → s ≤ ‖w - p‖ := fun w hw hw0 hw1 => by
    have hsep0 : (2 : ℝ) ≤ ‖w - u0‖ := dist_eq_norm w u0 ▸ hp.dist_ge_two hw hu0 hw0
    have hsep1 : (2 : ℝ) ≤ ‖w - u1‖ := dist_eq_norm w u1 ▸ hp.dist_ge_two hw hu1 hw1
    have h0 : ‖w - u0‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * inner ℝ (w - p) (p - u0) + d2 ^ 2 := by
      rw [show w - u0 = (w - p) + (p - u0) by abel, norm_add_sq_real, hpu0]
    have h1 : ‖w - u1‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * inner ℝ (w - p) (p - u1) + d2 ^ 2 := by
      rw [show w - u1 = (w - p) + (p - u1) by abel, norm_add_sq_real, hpu1]
    have hcross : inner ℝ (w - p) (p - u0) + inner ℝ (w - p) (p - u1) = 0 := by
      rw [← inner_add_right, show (p - u0) + (p - u1) = 0 by rw [hmid0, hmid1]; abel,
        inner_zero_right]
    have hsq : s ^ 2 ≤ ‖w - p‖ ^ 2 := by
      rw [Real.sq_sqrt (by linarith only [hd2sq])]
      have hsq0 : (4 : ℝ) ≤ ‖w - u0‖ ^ 2 := by nlinarith only [hsep0]
      have hsq1 : (4 : ℝ) ≤ ‖w - u1‖ ^ 2 := by nlinarith only [hsep1]
      linarith only [h0, h1, hcross, hsq0, hsq1]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hpair : S = voronoiClosed V u1 ∩ voronoiClosed V u0 := by
    change voronoiSet V (([u0, u1].toFinset : Set V3)) = _
    rw [show ([u0, u1].toFinset : Set V3) = ({u0, u1} : Set V3) by ext x; simp, VORONOI_SET_2]
  have hdeq : ∀ v ∈ D, dist (p + v) u0 = dist (p + v) u1 := fun v hv => by
    have h0 : ‖(p + v) - u0‖ ^ 2 = d2 ^ 2 + ‖v‖ ^ 2 := by
      rw [show (p + v) - u0 = (p - u0) + v by abel, norm_add_sq_real, hDmid0 v hv, hpu0]; ring
    have h1 : ‖(p + v) - u1‖ ^ 2 = d2 ^ 2 + ‖v‖ ^ 2 := by
      rw [show (p + v) - u1 = (p - u1) + v by abel, norm_add_sq_real, hDmid1 v hv, hpu1]; ring
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h0.trans h1.symm)
  have hmem : ∀ v ∈ D, ‖v‖ ≤ R → p + v ∈ S := fun v hv hvR => by
    have hmain : ∀ w ∈ V, dist (p + v) u0 ≤ dist (p + v) w := fun w hw => by
      rcases eq_or_ne w u0 with rfl | hw0
      · exact le_rfl
      rcases eq_or_ne w u1 with rfl | hw1
      · exact (hdeq v hv).le
      have hdu0 : dist (p + v) u0 ≤ d2 + ‖v‖ := by
        rw [dist_eq_norm, show (p + v) - u0 = (p - u0) + v by abel]
        exact (norm_add_le _ _).trans (by rw [hpu0])
      have htri : dist w p ≤ dist (p + v) w + ‖v‖ := by
        have := dist_triangle w (p + v) p
        rwa [dist_comm w (p + v), dist_eq_norm (p + v) p, add_sub_cancel_left] at this
      have hm := hmargin w hw hw0 hw1
      have hR : 2 * R ≤ s - d2 := by simp only [R]; linarith
      rw [dist_eq_norm] at htri
      linarith
    rw [hpair]
    exact ⟨fun w hw => (hdeq v hv) ▸ hmain w hw, hmain⟩
  have hDne : D ≠ ⊥ := fun h => by rw [h] at hD2; simp at hD2
  obtain ⟨v1, hv1D, hv1ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
  have hD1 : Submodule.span ℝ {v1} ≤ D := Submodule.span_le.2 (Set.singleton_subset_iff.2 hv1D)
  obtain ⟨v2, hv2D, hv2s⟩ : ∃ v2 ∈ D, v2 ∉ Submodule.span ℝ {v1} := by
    by_contra hcon; push Not at hcon
    have hEq : D = Submodule.span ℝ {v1} := le_antisymm hcon hD1
    rw [hEq, finrank_span_singleton hv1ne] at hD2; omega
  have hv2ne : v2 ≠ 0 := fun h => hv2s (h ▸ Submodule.zero_mem _)
  set w1 : V3 := (R / ‖v1‖) • v1
  set w2 : V3 := (R / ‖v2‖) • v2
  have hw1n : ‖w1‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hRpos (norm_pos_iff.mpr hv1ne)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv1ne)]
  have hw2n : ‖w2‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hRpos (norm_pos_iff.mpr hv2ne)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv2ne)]
  have hw1ne : w1 ≠ 0 := fun h => by rw [h, norm_zero] at hw1n; linarith
  have hw2n1 : w2 ∉ Submodule.span ℝ {w1} := fun h => by
    rw [show Submodule.span ℝ {w1} = Submodule.span ℝ {v1} from
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (div_pos hRpos (norm_pos_iff.mpr
        hv1ne)).ne') _] at h
    rcases Submodule.mem_span_singleton.mp h with ⟨t, ht⟩
    refine hv2s (Submodule.mem_span_singleton.2 ⟨t / (R / ‖v2‖), ?_⟩)
    have hc2 : R / ‖v2‖ ≠ 0 := (div_pos hRpos (norm_pos_iff.mpr hv2ne)).ne'
    exact smul_right_injective V3 hc2 (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc2, ht])
  have hli : LinearIndependent ℝ ![w1, w2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      refine hw2n1 (Submodule.mem_span_singleton.2 ⟨-g 0 / g 1, ?_⟩)
      exact smul_right_injective V3 h1 (by
        dsimp only; rw [smul_smul, mul_div_cancel₀ _ h1, neg_smul, neg_eq_iff_add_eq_zero]; exact
          hg)
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hw1ne
    fin_cases i <;> assumption
  have hpS : p ∈ S := by simpa using hmem 0 (Submodule.zero_mem D) (by simp [hRpos.le])
  have hsuble : Submodule.span ℝ {w1, w2} ≤ vectorSpan ℝ S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_vsub.2 ⟨p + w1, hmem w1 (Submodule.smul_mem _ _ hv1D)
      hw1n.le,
        p, hpS, by simp [vsub_eq_sub]⟩)
    · exact Submodule.subset_span (Set.mem_vsub.2 ⟨p + w2, hmem w2 (Submodule.smul_mem _ _ hv2D)
      hw2n.le,
        p, hpS, by simp [vsub_eq_sub]⟩)
  have hfrS : 2 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    have hrange : Set.range ![w1, w2] = {w1, w2} := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp [← hi],
        fun h => h.elim (fun e => ⟨0, e.symm⟩) (fun e => ⟨1, e.symm⟩)⟩
    have h2 : Module.finrank ℝ (Submodule.span ℝ {w1, w2}) = 2 := by
      rw [← hrange, finrank_span_eq_card hli]; norm_num
    exact h2 ▸ Submodule.finrank_mono hsuble
  have hSsub : S ⊆ bis u0 u1 := fun x hx => by
    rw [hpair] at hx; exact le_antisymm (hx.2 u1 hu1) (hx.1 u0 hu0)
  have hd_le : affDim S ≤ 2 := (affDim_mono hSsub ⟨p, hpS⟩).trans (p15_affDim_bis_pair hne).le
  have hd_ge : (2 : ℤ) ≤ affDim S := by
    rw [affDim_of_nonempty ⟨p, hpS⟩]; exact_mod_cast hfrS
  exact le_antisymm hd_le hd_ge

/-- marchal3.hl:1054 `HL_LE_SQRT2_IMP_BARV_1`. -/
theorem HL_LE_SQRT2_IMP_BARV_1 (V : Set V3) (u0 u1 : V3) (hs : saturated V) (hp : Packing V)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1) (h : hl [u0, u1] < Real.sqrt 2) :
    barV V 1 [u0, u1] := by
  let _ := hs
  refine ⟨rfl, ?_⟩
  rintro vl ⟨⟨yl, hyl⟩, hpos⟩
  rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · exact absurd hpos (by simp)
  · obtain ⟨rfl, -⟩ := List.cons.inj hyl
    refine ⟨by norm_num, fun x hx => ?_, ?_⟩
    · simpa only [List.mem_singleton.mp hx] using hu0
    have hsing : voronoiList V [u0] = voronoiClosed V u0 := by
      change voronoiSet V (([u0].toFinset : Set V3)) = _
      rw [show ([u0].toFinset : Set V3) = ({u0} : Set V3) by ext x; simp, VORONOI_SET_SING]
    rw [hsing, AFF_DIM_VORONOI_CLOSED V u0 hp]; norm_num
  · obtain ⟨rfl, h2⟩ := List.cons.inj hyl
    obtain ⟨rfl, -⟩ := List.cons.inj h2
    refine ⟨by norm_num, fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [p15_affDim_voronoiList2 V u0 u1 hp hu0 hu1 hne h]
      norm_num
  · simp at hyl

/-! ## marchal3.hl:1142-1330: cone/boundedness/division kit -/

/-- marchal3.hl:1142 `RCONE_GT_SUBSET`. -/
theorem RCONE_GT_SUBSET (u0 u1 : V3) (a b : ℝ) (h : a ≤ b) :
    rconeGt u0 u1 b ⊆ rconeGt u0 u1 a := fun x hx =>
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hx

/-- marchal3.hl:1164 `BOUNDED_SING`. -/
theorem BOUNDED_SING (a : V3) : Bornology.IsBounded ({a} : Set V3) :=
  Bornology.isBounded_singleton

/-- marchal3.hl:1168 `SUBSPACE_BOUNDED_EQ_TRIVIAL`. -/
theorem SUBSPACE_BOUNDED_EQ_TRIVIAL (s : Submodule ℝ V3) :
    Bornology.IsBounded (s : Set V3) ↔ (s : Set V3) = {0} := by
  refine ⟨fun hb => ?_, fun h => h ▸ Bornology.isBounded_singleton⟩
  by_contra hne
  obtain ⟨x, hx, hxne⟩ : ∃ x ∈ (s : Set V3), x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Set.ext fun x => ⟨hall x, fun h => h ▸ Submodule.zero_mem s⟩)
  obtain ⟨r, hrb⟩ := (Metric.isBounded_iff_subset_ball 0).mp hb
  have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg x) (by
    simpa [dist_eq_norm] using Metric.mem_ball.mp (hrb hx))
  have hlt := Metric.mem_ball.mp (hrb (SetLike.mem_coe.mpr (Submodule.smul_mem s ((r + 1) / ‖x‖)
    hx)))
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith)
    (norm_pos_iff.mpr hxne)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hxne)] at hlt
  linarith

/-- marchal3.hl:1220 `DIHV_SYM_2`. -/
theorem DIHV_SYM_2 (x y z t : V3) : dihV x y z t = dihV x y t z :=
  p15_arcV_sym 0 _ _

/-- marchal3.hl:1229 `REAL_DIV_LE_1_TACTICS`. -/
theorem REAL_DIV_LE_1_TACTICS (m n : ℝ) (hn : 0 < n) (h : m ≤ n) : m / n ≤ 1 :=
  (div_le_one hn).mpr h

/-- marchal3.hl:1244 `REAL_DIV_LT_1_TACTICS`. -/
theorem REAL_DIV_LT_1_TACTICS (m n : ℝ) (hn : 0 < n) (h : m < n) : m / n < 1 :=
  (div_lt_one hn).mpr h

/-- marchal3.hl:2172 `AFFINE_HULL_3_INSERT`. -/
theorem AFFINE_HULL_3_INSERT (a : V3) (S : Set V3) (h : a ∈ (affineSpan ℝ S : Set V3)) :
    (affineSpan ℝ (insert a S) : Set V3) = (affineSpan ℝ S : Set V3) :=
  congrArg (fun t : AffineSubspace ℝ V3 => (t : Set V3))
    (affineSpan_insert_eq_affineSpan ℝ (SetLike.mem_coe.mp h))

/-! ## Translated-packing finiteness & `FINITE_EDGE_X2` -/

private theorem p15_finite_inter_ball_at (V : Set V3) (c : V3) (r : ℝ) (hp : Packing V) :
    (V ∩ Metric.ball c r).Finite := by
  have hp' : Packing ((· - c) '' V) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hdist
    rw [dist_sub_right] at hdist
    rw [hp u hu v hv hdist]
  have hfin := hp'.finite_inter_ball r
  refine (hfin.image (· + c)).subset fun x ⟨hxV, hxb⟩ => ⟨x - c, ⟨⟨x, hxV, rfl⟩, ?_⟩, sub_add_cancel
    x c⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hxb

private theorem p15_voronoi_dist_lt2 {V : Set V3} {s x : V3} (hs : saturated V)
    (hx : x ∈ voronoiClosed V s) : dist x s < 2 := by
  obtain ⟨y, hyV, hyd⟩ := hs x
  exact lt_of_le_of_lt (hx y hyV) hyd

private theorem p15_cone_pair_bound {x u0 u1 : V3} {A : ℝ}
    (hLpos : 0 < dist u0 u1)
    (hself : inner ℝ (u1 - u0) (u1 - u0) = dist u0 u1 * dist u0 u1)
    (hA : A * (2 * Real.sqrt 2) = dist u0 u1)
    (hc1 : (x - u0) ⬝ᵥ (u1 - u0) ≥ dist x u0 * dist u1 u0 * A)
    (hc2 : (x - u1) ⬝ᵥ (u0 - u1) ≥ dist x u1 * dist u0 u1 * A) :
    dist x u0 + dist x u1 ≤ 2 * Real.sqrt 2 := by
  have hApos : 0 < A := by nlinarith [Real.sqrt_pos.2 two_pos]
  have hc1' : dist x u0 * (dist u0 u1 * A) ≤ inner ℝ (x - u0) (u1 - u0) := by
    rw [inner_eq_dot, ← mul_assoc, dist_comm u0 u1]; exact hc1
  have hc2' : inner ℝ (x - u1) (u1 - u0) ≤ -(dist x u1 * (dist u0 u1 * A)) := by
    have h : dist x u1 * (dist u0 u1 * A) ≤ inner ℝ (x - u1) (u0 - u1) := by
      rw [inner_eq_dot, ← mul_assoc]; exact hc2
    rw [show u0 - u1 = -(u1 - u0) by abel, inner_neg_right] at h; linarith
  have hlin : inner ℝ (u1 - u0) (u1 - u0) =
      inner ℝ (x - u0) (u1 - u0) - inner ℝ (x - u1) (u1 - u0) := by
    rw [← inner_sub_left, show (x - u0) - (x - u1) = u1 - u0 by abel]
  have h1 : (dist x u0 + dist x u1) * (dist u0 u1 * A) ≤ (2 * Real.sqrt 2) * (dist u0 u1 * A) := by
    have eL : dist u0 u1 * dist u0 u1 = (2 * Real.sqrt 2) * (dist u0 u1 * A) := by rw [← hA]; ring
    linarith
  exact le_of_mul_le_mul_right h1 (mul_pos hLpos hApos)

/-- marchal3.hl:2184 `FINITE_EDGE_X2`. -/
theorem FINITE_EDGE_X2 (V : Set V3) (e : Set V3) (u0 u1 : V3) (hp : Packing V)
    (hs : saturated V) (he : e = {u0, u1}) :
    {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X}.Finite := by
  classical
  set B := V ∩ Metric.ball u0 4
  have hVb : B.Finite := p15_finite_inter_ball_at V u0 4 hp
  have hT : ((fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]) ''
      (B ×ˢ (B ×ˢ (B ×ˢ B)))).Finite := (hVb.prod (hVb.prod (hVb.prod hVb))).image _
  refine (((Set.finite_Iic (4 : ℕ)).prod hT).image fun t : ℕ × List V3 => mcell t.1 V t.2).subset ?_
  rintro X ⟨⟨i, ul, hXmul, hbul⟩, ⟨w0, w1, he0, hw0, hw1, -⟩⟩
  have hu0vx : u0 ∈ VX V X := by
    have hu0in : u0 ∈ ({w0, w1} : Set V3) := (he0.symm.trans he).symm ▸ Set.mem_insert u0 {u1}
    rcases hu0in with rfl | rfl <;> assumption
  by_cases hnull : nullSet X
  · rw [VX, ite_eq_left hnull] at hu0vx; exact hu0vx.elim
  have hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 :=
    ⟨(min i 4, ul), Nat.min_le_right i 4, hbul, by
      by_cases hle : i ≤ 4
      · rwa [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right (by omega)]
        exact hXmul.trans ((MCELL_EXPLICIT i V ul).2.2.2.2 (by omega))⟩
  obtain ⟨hk4, hbarp, hXp⟩ :
      (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
        X = mcell (cellParams V X).1 V (cellParams V X).2 :=
    Classical.epsilon_spec hwit
  by_cases hk0 : (cellParams V X).1 = 0
  · rw [VX, ite_eq_right hnull, ite_eq_left hk0] at hu0vx; exact hu0vx.elim
  rw [VX, ite_eq_right hnull, ite_eq_right hk0] at hu0vx
  obtain ⟨⟨yl, hyl⟩, -⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST ((cellParams V X).1 - 1)
    (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2) (cellParams V X).2).1
    ⟨rfl, by rw [hbarp.1]; omega⟩
  have hu0list : u0 ∈ ((cellParams V X).2.toFinset : Set V3) :=
    Finset.mem_coe.mpr (List.mem_toFinset.mpr (hyl ▸ List.mem_append_left yl (List.mem_toFinset.mp
      hu0vx)))
  obtain ⟨a, b, c, d, hulp⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hbarp
  have hpts : ∀ z ∈ ((cellParams V X).2.toFinset : Set V3), z ∈ B := fun z hz =>
    ⟨BARV_SUBSET V 3 _ hbarp hz, p15_barV3ImpFinite2 hp hs hbarp hu0list hz⟩
  refine ⟨((cellParams V X).1, (cellParams V X).2), ⟨hk4, ⟨(a, b, c, d), ?_, hulp.symm⟩⟩, hXp.symm⟩
  exact ⟨hpts a (by simp [hulp]), hpts b (by simp [hulp]),
    hpts c (by simp [hulp]), hpts d (by simp [hulp])⟩

/-! ## marchal3.hl:2304-2350: LIFT_* continuity kit -/

/-- marchal3.hl:2304 `CONTINUOUS_ON_LIFT_DOT2`. -/
theorem CONTINUOUS_ON_LIFT_DOT2 {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → V3} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x : X => (fun _ : Fin 1 => f x ⬝ᵥ g x)) s :=
  continuousOn_pi.mpr fun _ => p15_dot_contOn hf hg

/-- marchal3.hl:2316 `LIFT_MUL_CONTINUOUS_ON`. -/
theorem LIFT_MUL_CONTINUOUS_ON {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℝ} (hf : ContinuousOn (fun x : X => (fun _ : Fin 1 => f x)) s)
    (hg : ContinuousOn (fun x : X => (fun _ : Fin 1 => g x)) s) :
    ContinuousOn (fun x : X => (fun _ : Fin 1 => f x * g x)) s :=
  continuousOn_pi.mpr fun i => ((continuousOn_pi.mp hf) i).mul ((continuousOn_pi.mp hg) i)

/-- marchal3.hl:2324 `LIFT_DIV_CONTINUOUS_ON`. -/
theorem LIFT_DIV_CONTINUOUS_ON {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℝ} (hf : ContinuousOn (fun x : X => (fun _ : Fin 1 => f x)) s)
    (hg : ContinuousOn (fun x : X => (fun _ : Fin 1 => g x)) s)
    (h0 : ∀ x ∈ s, g x ≠ 0) :
    ContinuousOn (fun x : X => (fun _ : Fin 1 => f x / g x)) s :=
  continuousOn_pi.mpr fun i => ((continuousOn_pi.mp hf) i).div ((continuousOn_pi.mp hg) i) h0

/-- marchal3.hl:2335 `LIFT_DOT_CONTINUOUS_ON`. -/
theorem LIFT_DOT_CONTINUOUS_ON (a b : V3) (s : Set V3) :
    ContinuousOn (fun x : V3 => (fun _ : Fin 1 => (x - a) ⬝ᵥ b)) s :=
  continuousOn_pi.mpr fun _ => p15_dot_contOn (continuousOn_id.sub continuousOn_const)
    continuousOn_const

/-- marchal3.hl:2342 `LIFT_NORM_CONTINUOUS_ON`. -/
theorem LIFT_NORM_CONTINUOUS_ON (a : V3) (s : Set V3) :
    ContinuousOn (fun x : V3 => (fun _ : Fin 1 => norm (x - a))) s :=
  continuousOn_pi.mpr fun _ => (continuousOn_id.sub continuousOn_const).norm

/-! ## marchal3.hl:2352-2620: smallest-angle kit, ball8, finite mcell set 2 -/

/-- marchal3.hl:2352 `aff_ge_alt`. -/
def affGeAlt (s t : Set V3) (v : V3) : Prop :=
  ∃ f : V3 → ℝ, ∃ q : Set V3, q.Finite ∧ q ⊆ t ∧
    v = linCombo (s ∪ q) f ∧ (∀ w ∈ q, 0 ≤ f w) ∧ setSum (s ∪ q) f = 1

/-- marchal3.hl:2358 `smallest_angle_set`. -/
noncomputable def smallestAngleSet (s : Set V3) (u0 u1 : V3) : V3 :=
  Classical.epsilon fun x => x ∈ s ∧ ∀ y ∈ s,
    ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)) ≤
      ((x - u0) ⬝ᵥ (u1 - u0)) / (norm (x - u0) * norm (u1 - u0))

/-- marchal3.hl:2367 `smallest_angle_line`. -/
noncomputable def smallestAngleLine (a b c d : V3) : V3 :=
  smallestAngleSet (convexHull ℝ {a, b}) c d

/-- marchal3.hl:2371 `SMALLEST_ANGLE_LINE_EXISTS`. -/
theorem SMALLEST_ANGLE_LINE_EXISTS (a b u0 u1 : V3) (hu0 : u0 ≠ u1)
    (hu0K : u0 ∉ convexHull ℝ {a, b}) :
    ∃ x, x ∈ convexHull ℝ {a, b} ∧ ∀ y ∈ convexHull ℝ {a, b},
      ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)) ≤
        ((x - u0) ⬝ᵥ (u1 - u0)) / (norm (x - u0) * norm (u1 - u0)) := by
  have hKcp : IsCompact (convexHull ℝ ({a, b} : Set V3)) :=
    ((Set.finite_singleton b).insert a).isCompact_convexHull ℝ
  have hcont : ContinuousOn (fun y : V3 =>
      ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)))
      (convexHull ℝ {a, b}) :=
    (p15_dot_contOn (continuousOn_id.sub continuousOn_const) continuousOn_const).div
      (((continuousOn_id.sub continuousOn_const).norm).mul continuousOn_const)
      fun y hy h0 => (mul_eq_zero.mp h0).elim
        (fun h => hu0K ((sub_eq_zero.mp (norm_eq_zero.mp h)) ▸ hy))
        (fun h => hu0 (sub_eq_zero.mp (norm_eq_zero.mp h)).symm)
  obtain ⟨x, hxK, hmax⟩ := hKcp.exists_isMaxOn ⟨a, subset_convexHull ℝ _ (by simp)⟩ hcont
  exact ⟨x, hxK, fun y hy => hmax hy⟩

/-- marchal3.hl:2419 `SMALLEST_ANGLE_IN_CONVEX_HULL`. -/
theorem SMALLEST_ANGLE_IN_CONVEX_HULL (m n p q x : V3) (hpq : p ≠ q)
    (hp : p ∉ convexHull ℝ {m, n}) (hx : x = smallestAngleLine m n p q) :
    x ∈ convexHull ℝ {m, n} :=
  hx ▸ (Classical.epsilon_spec (SMALLEST_ANGLE_LINE_EXISTS m n p q hpq hp)).1

/-- marchal3.hl:2438 `SMALLEST_ANGLE_LINE_PROPERTY`. -/
theorem SMALLEST_ANGLE_LINE_PROPERTY (m n u0 u1 x y : V3) (hu0 : u0 ≠ u1)
    (hu0K : u0 ∉ convexHull ℝ {m, n}) (hx : x = smallestAngleLine m n u0 u1)
    (hy : y ∈ convexHull ℝ {m, n}) :
    ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)) ≤
      ((x - u0) ⬝ᵥ (u1 - u0)) / (norm (x - u0) * norm (u1 - u0)) :=
  hx ▸ (Classical.epsilon_spec (SMALLEST_ANGLE_LINE_EXISTS m n u0 u1 hu0 hu0K)).2 y hy

private theorem p15_mcell_subset_ball4_hd (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) :
    ∀ j : ℕ, j ≤ 4 → mcell j V ul ⊆ Metric.ball (hdV ul) 4 := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hlist : ([u0, u1, u2, u3].toFinset : Set V3) ⊆ Metric.ball u0 4 :=
    p15_barV3ImpFinite2 hp hs hb (by simp)
  have htr1 : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2
    u3).2.2
  have htr2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0
    u1 u2 u3).2
  have hHL2 : hl (truncateSimplex 1 [u0, u1, u2, u3]) = dist u0 u1 / 2 := by rw [htr1, HL_2]
  have hLpos : 0 < dist u0 u1 := by linarith [BARV_IMP_HL_1_POS_LT V [u0, u1, u2, u3] hs hp hb]
  have hq : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  · intro x hx
    rw [(MCELL_EXPLICIT 0 V _).1, mcell0] at hx
    exact Metric.mem_ball.mpr (by linarith [p15_voronoi_dist_lt2 hs (ROGERS_SUBSET_VORONOI_CLOSED V
      _ hs hp hb hx.1)])
  · intro x hx
    rw [(MCELL_EXPLICIT 1 V _).2.1, mcell1] at hx
    split_ifs at hx
    · exact Metric.mem_ball.mpr (by linarith [p15_voronoi_dist_lt2 hs (ROGERS_SUBSET_VORONOI_CLOSED
      V _ hs hp hb hx.1.1)])
    · exact hx.elim
  · intro x hx
    rw [(MCELL_EXPLICIT 2 V _).2.2.1, mcell2] at hx
    split_ifs at hx
    · obtain ⟨⟨hc1, hc2⟩, -⟩ := hx
      have hself : inner ℝ (u1 - u0) (u1 - u0) = dist u0 u1 * dist u0 u1 := by
        rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, pow_two]
      have hxS := p15_cone_pair_bound hLpos hself
        (show hl (truncateSimplex 1 [u0, u1, u2, u3]) / Real.sqrt 2 * (2 * Real.sqrt 2) = dist u0 u1
          by
          rw [hHL2]; field_simp) hc1 hc2
      change x ∈ Metric.ball u0 4
      exact Metric.mem_ball.mpr (by linarith [dist_nonneg (x := x) (y := u1)])
    · exact hx.elim
  · intro x hx
    rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3] at hx
    split_ifs at hx with hcond
    · obtain ⟨s, -, hsdist, hsmxi⟩ := MXI_EXPLICIT V _ u0 u1 u2 u3 hs hp hb rfl hcond.1 hcond.2
      refine convexHull_min (fun z hz => ?_) (convex_ball _ _) hx
      rcases hz with hz | rfl
      · exact hlist (by rw [htr2] at hz; simp at hz ⊢; tauto)
      · exact Metric.mem_ball.mpr (by rw [dist_comm, ← hsmxi, hsdist]; linarith)
    · exact hx.elim
  · intro x hx
    rw [(MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl, mcell4] at hx
    split_ifs at hx
    · exact convexHull_min hlist (convex_ball _ _) hx
    · exact hx.elim

/-- marchal3.hl:2465 `MCELL_SUBSET_BALL8_1`. -/
theorem MCELL_SUBSET_BALL8_1 (v : V3) (ul : List V3) (i : ℕ) (V : Set V3)
    (hi : i ≤ 4) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hv : v ∈ mcell i V ul) : mcell i V ul ⊆ Metric.ball v 8 := fun x hx => by
  have h4 := p15_mcell_subset_ball4_hd V ul hp hs hb i hi
  have hv' : dist v (hdV ul) < 4 := Metric.mem_ball.mp (h4 hv)
  have hx' : dist x (hdV ul) < 4 := Metric.mem_ball.mp (h4 hx)
  exact Metric.mem_ball.mpr (by linarith [dist_triangle x (hdV ul) v, dist_comm (hdV ul) v])

/-- marchal3.hl:2585 `MCELL_SUBSET_BALL8`. -/
theorem MCELL_SUBSET_BALL8 (v : V3) (ul : List V3) (i : ℕ) (V : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hv : v ∈ mcell i V ul) : mcell i V ul ⊆ Metric.ball v 8 := by
  rcases Nat.lt_or_ge i 4 with h4 | h4
  · exact MCELL_SUBSET_BALL8_1 v ul i V (by omega) hp hs hb hv
  · have hEq : mcell i V ul = mcell 4 V ul := (MCELL_EXPLICIT i V ul).2.2.2.2 h4
    rw [hEq] at hv ⊢
    exact MCELL_SUBSET_BALL8_1 v ul 4 V le_rfl hp hs hb hv

/-- marchal3.hl:2602 `FINITE_MCELL_SET_LEMMA_2`. -/
theorem FINITE_MCELL_SET_LEMMA_2 (V : Set V3) (r : ℝ) (s : V3) (hp : Packing V)
    (hs : saturated V) : {X : Set V3 | X ⊆ Metric.ball s r ∧ X ∈ mcellSet V}.Finite :=
  (FINITE_MCELL_SET_LEMMA V (‖s‖ + r) hp hs).subset fun X ⟨hX1, hX2⟩ =>
    ⟨fun x hx => Metric.mem_ball.2 (by
      have htri : ‖x‖ ≤ ‖x - s‖ + ‖s‖ := by simpa using norm_add_le (x - s) s
      rw [dist_zero_right]; linarith [Metric.mem_ball.1 (hX1 hx), dist_eq_norm x s]), hX2⟩

end Kepler.Text
end
