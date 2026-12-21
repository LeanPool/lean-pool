/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Mcell2Split, WedgeClosedForm
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Geom.WedgeVolume
public import LeanPool.Kepler.Text.Packing.PA21.ConvexBisector

/-! ### Section: `Mcell2Split` -/

@[expose] public section

section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Matrix

/-! ## Cell Parameters & Dihedral Identities -/

theorem INITIAL_SUBLIST_2 (ul : List V3) (h : ul.length = 4) :
    initialSublist [elV ul 0, elV ul 1] ul := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all [initialSublist, elV]

theorem MCELL2_CELL_PARAMETERS_EXIST (V : Set V3) (ul : List V3) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hX : X = mcell2 V ul) (hb : barV V 3 ul)
    (hn : ¬nullSet X) : (cellParamsD V X [elV ul 0, elV ul 1]).1 = 2 :=
  MCELL_CELL_PARAMETERS_D_EXIST V ul [elV ul 0, elV ul 1] 2 X (by norm_num) hp hs
    (hX.trans (BumpP4.MCELL2 V ul)) hb (INITIAL_SUBLIST_2 ul (by simpa using hb.1)) hn

theorem MCELL2_PARAM_D_UL (V : Set V3) (ul ul' vl : List V3) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hX : X = mcell2 V ul) (hb : barV V 3 ul)
    (hn : ¬nullSet X) (his : initialSublist ul' ul) (hvl : vl = (cellParamsD V X ul').2) :
    X = mcell2 V vl ∧ barV V 3 vl ∧ initialSublist ul' vl :=
  BumpP4.MCELL2 V vl ▸ MCELL_PARAM_D_UL V ul ul' vl X 2 (by norm_num) hp hs hX hb hn his hvl

theorem MCELL2_DIHX (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    dihX V X (elV ul 0, elV ul 1) =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) := by
  have hq1 := MCELL2_CELL_PARAMETERS_EXIST V ul X hp hs hX hb hn
  set vl := (cellParamsD V X [elV ul 0, elV ul 1]).2
  obtain ⟨hXv, hbv, his⟩ := MCELL2_PARAM_D_UL V ul [elV ul 0, elV ul 1] vl X hp hs hX hb hn
    (INITIAL_SUBLIST_2 ul (by simpa using hb.1)) rfl
  have hpre : elV vl 0 = elV ul 0 ∧ elV vl 1 = elV ul 1 := by
    obtain ⟨yl, hy⟩ := his; rw [hy]; simp [elV]
  have hXe : mcell 2 V vl = mcell 2 V ul :=
    (BumpP4.MCELL2 V vl).symm.trans (hXv.symm.trans (hX.trans (BumpP4.MCELL2 V ul)))
  have hd : ¬nullSet (mcell 2 V vl) := fun hc => hn (hXv ▸ (BumpP4.MCELL2 V vl ▸ hc))
  have hI := (MCELL_ID_OMEGA_LIST_N V 2 2 vl ul hp hs hbv hb hXe hd (by simp) (by simp)).2 3 (by
    omega)
  have hM := MCELL_ID_MXI_2 V 2 2 vl ul hp hs hbv hb hXe hd (by simp) (by simp)
  simp only [dihX, hn, ↓reduceIte, hq1, dihu2]
  change dihV (elV vl 0) (elV vl 1) (mxi V vl) (omegaListN V vl 3) = _
  rw [hpre.1, hpre.2, hM, hI]

/-! ## Bisectors, Cones, and Trigonometric Identities -/

theorem BIS_LE_INTER (u0 u1 : V3) : bisLe u0 u1 ∩ bisLe u1 u0 = bis u0 u1 := by
  ext x; exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.symm.le⟩⟩

theorem BIS_LE_UNION (u0 u1 : V3) : bisLe u0 u1 ∪ bisLe u1 u0 = Set.univ := by
  ext x; simp [bisLe, le_total]

theorem BIS_HYPERPLANE (u0 u1 : V3) :
    bis u0 u1 = {p : V3 | ((2:ℝ) • (u0 - u1)) ⬝ᵥ p = (u0 - u1) ⬝ᵥ (u0 + u1)} := by
  ext p
  change dist p u0 = dist p u1 ↔ ((2:ℝ) • (u0 - u1)) ⬝ᵥ p = (u0 - u1) ⬝ᵥ (u0 + u1)
  have h1 : (((2:ℝ) • (u0 - u1)) ⬝ᵥ p : ℝ) = inner ℝ ((2:ℝ) • (u0 - u1)) p := (inner_eq_dot _
    _).symm
  have h2 : ((u0 - u1) ⬝ᵥ (u0 + u1) : ℝ) = inner ℝ (u0 - u1) (u0 + u1) := (inner_eq_dot _ _).symm
  rw [h1, h2, dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, inner_sub_left, inner_sub_left,
    inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm p u0, real_inner_comm p u1, real_inner_comm u1 u0]
  constructor <;> intro h <;> linarith

theorem MCELL2_INTER_BIS_LE_MEASURABLE (u0 u1 : V3) (V : Set V3) (X : Set V3)
    (ul : List V3) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hX : X = mcell2 V ul) : MeasurableSet (X ∩ bisLe u0 u1) :=
  ((hX.trans (BumpP4.MCELL2 V ul)) ▸ MEASURABLE_MCELL V ul 2 hs hp hb).inter
    (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet

private theorem p21_hyperplane_null (c : V3) (hc : c ≠ 0) (d : ℝ) :
    volume {p : V3 | c ⬝ᵥ p = d} = 0 := by
  have hcc : (inner ℝ c c : ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  set p0 : V3 := (d / inner ℝ c c) • c
  have hp0 : inner ℝ c p0 = d := by
    simp only [p0, real_inner_smul_right, div_mul_cancel₀ d hcc]
  set H : AffineSubspace ℝ V3 := AffineSubspace.mk' p0 (Submodule.span ℝ {c})ᗮ
  have hcoe : (H : Set V3) = {p : V3 | c ⬝ᵥ p = d} := by
    ext p; simp only [H, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal,
      vsub_eq_sub, Set.mem_ofPred_eq, ← inner_eq_dot]
    constructor
    · intro hp; have := hp c (Submodule.subset_span rfl)
      rw [inner_sub_right, hp0] at this; linarith
    · intro hp u hu; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [real_inner_smul_left, inner_sub_right, hp, hp0, sub_self, mul_zero]
  have hne : H ≠ ⊤ := fun h => by
    have : p0 + c ∈ (H : Set V3) := h ▸ trivial
    rw [hcoe, Set.mem_ofPred_eq, ← inner_eq_dot, inner_add_right, hp0] at this; exact hcc (by
      linarith)
  exact hcoe ▸ Measure.addHaar_affineSubspace volume H hne

theorem RCONE_PAIR (u v : V3) (t : ℝ) (huv : u ≠ v) (ht : 0 < t) (ht1 : t ≤ 1) :
    rconeGe u v t ∩ bisLe u v ⊆ rconeGe v u t := by
  have _ := huv
  rintro x ⟨hcone, hbis⟩
  have hcone' : dist x u * dist v u * t ≤ inner ℝ (x - u) (v - u) := by
    rwa [inner_eq_dot]
  have hbis' : ‖x - u‖ ≤ ‖x - v‖ := by simpa [bisLe, dist_eq_norm] using hbis
  rw [dist_eq_norm, dist_eq_norm] at hcone'
  set A := inner ℝ (x - u) (v - u)
  set B := inner ℝ (x - v) (u - v)
  set D := ‖v - u‖ ^ 2
  have hAB : A + B = D := by
    simp only [A, B, D, show u - v = -(v - u) by abel, inner_neg_right, ← sub_eq_add_neg,
      ← inner_sub_left, show (x - u) - (x - v) = v - u by abel, real_inner_self_eq_norm_sq]
  have hxv : ‖x - v‖ ^ 2 = ‖x - u‖ ^ 2 + D - 2 * A := by
    have := norm_sub_sq_real (x - u) (v - u)
    rw [show (x - u) - (v - u) = x - v by abel] at this; linarith
  have h2A : 2 * A ≤ D := by nlinarith only [hxv, pow_le_pow_left₀ (norm_nonneg _) hbis' 2]
  have hA0 : 0 ≤ A := (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le).trans hcone'
  have hB0 : 0 ≤ B := by linarith only [hAB, h2A, hA0]
  have ht2D : t ^ 2 * D ≤ D := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, ht1]
    nlinarith only [ht2, show 0 ≤ D from sq_nonneg ‖v - u‖]
  have hL : ‖x - u‖ ^ 2 * (t ^ 2 * D) ≤ A ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le)
      hcone' 2
    have h2 : (‖x - u‖ * ‖v - u‖ * t) ^ 2 = ‖x - u‖ ^ 2 * (t ^ 2 * D) := by simp only [D]; ring
    linarith only [h1, h2]
  have hP : (D - 2 * A) * (t ^ 2 * D) ≤ B ^ 2 - A ^ 2 := by
    have h1 : (D - 2 * A) * (t ^ 2 * D) ≤ (D - 2 * A) * D := mul_le_mul_of_nonneg_left ht2D (by
      linarith only [h2A])
    have h2 : (D - 2 * A) * D = B ^ 2 - A ^ 2 := by rw [← hAB]; ring
    linarith only [h1, h2]
  have hsq : (‖x - v‖ * ‖u - v‖ * t) ^ 2 ≤ B ^ 2 := by
    rw [norm_sub_rev u v]
    have h1 : (‖x - v‖ * ‖v - u‖ * t) ^ 2 = ‖x - v‖ ^ 2 * (t ^ 2 * D) := by simp only [D]; ring
    have h2 : ‖x - v‖ ^ 2 * (t ^ 2 * D) = ‖x - u‖ ^ 2 * (t ^ 2 * D) + (D - 2 * A) * (t ^ 2 * D) :=
      by
      linear_combination (t ^ 2 * D) * hxv
    linarith only [h1, h2, hL, hP]
  have hres := (sq_le_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le) hB0).1 hsq
  change (x - v) ⬝ᵥ (u - v) ≥ dist x v * dist u v * t
  rw [dist_eq_norm, dist_eq_norm]
  exact (inner_eq_dot (x - v) (u - v)) ▸ hres

/-! ## `MCELL2` Split & Volume Split -/

theorem MCELL2_HL_LT_SQRT2 (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    hl (truncateSimplex 1 ul) < Real.sqrt 2 := by
  have _ := hs; have _ := hp; have _ := hb
  by_contra hge
  exact hn (by simp only [mcell2, show ¬(hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧
    Real.sqrt 2 ≤ hl ul) from fun hc => hge hc.1, ↓reduceIte]; exact measure_empty)

private theorem p21_hd_eq {V : Set V3} {ul : List V3} (hb : barV V 3 ul) :
    hdV ul = elV ul 0 ∧ hdV ul.tail = elV ul 1 := by
  rcases ul with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd hb.1 (by simp)
  · exact absurd hb.1 (by simp)
  · exact ⟨rfl, rfl⟩

theorem MCELL2_SPLIT (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    X ∩ bisLe (elV ul 0) (elV ul 1) =
      rconeGe (elV ul 0) (elV ul 1) (hl (truncateSimplex 1 ul) / Real.sqrt 2) ∩
        affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3} ∩
          bisLe (elV ul 0) (elV ul 1) := by
  have huv : elV ul 0 ≠ elV ul 1 := fun heq => hn (hX ▸ p21_mcell2_uv_null V ul heq)
  have hlt := MCELL2_HL_LT_SQRT2 V ul hs hp hb (hX ▸ hn)
  have hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul :=
    ⟨hlt, by_contra fun hge => hn (by
      rw [hX]; simp only [mcell2, show ¬(hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl ul) from fun hc => hge hc.2, ↓reduceIte]; exact measure_empty)⟩
  have h1 : 0 < hl (truncateSimplex 1 ul) / Real.sqrt 2 :=
    div_pos (BARV_IMP_HL_1_POS_LT V ul hs hp hb) (Real.sqrt_pos.mpr two_pos)
  have h2 : hl (truncateSimplex 1 ul) / Real.sqrt 2 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr two_pos)).mpr hlt.le
  have hcent := p21_hd_eq hb
  ext x; simp only [hX, mcell2, hcond, hcent.1, hcent.2, Set.mem_inter_iff]
  exact ⟨fun ⟨⟨⟨hc1, _⟩, hxw⟩, hxb⟩ => ⟨⟨hc1, hxw⟩, hxb⟩,
    fun ⟨⟨hc1, hxw⟩, hxb⟩ => ⟨⟨⟨hc1, RCONE_PAIR _ _ _ huv h1 h2 ⟨hc1, hxb⟩⟩, hxw⟩, hxb⟩⟩

theorem MCELL2_VOL_SPLIT (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    volume.real X = volume.real (X ∩ bisLe (elV ul 0) (elV ul 1)) +
      volume.real (X ∩ bisLe (elV ul 1) (elV ul 0)) := by
  have huv : elV ul 0 ≠ elV ul 1 := fun heq => hn (hX ▸ p21_mcell2_uv_null V ul heq)
  have hc : (2:ℝ) • (elV ul 0 - elV ul 1) ≠ 0 :=
    smul_ne_zero two_ne_zero (sub_ne_zero.mpr huv)
  have hnullbis : volume (bis (elV ul 0) (elV ul 1)) = 0 :=
    BIS_HYPERPLANE _ _ ▸ p21_hyperplane_null _ hc _
  have hXlt : volume X < ⊤ := ((hX.trans (BumpP4.MCELL2 V ul)) ▸ BOUNDED_MCELL V ul 2 hs hp
    hb).measure_lt_top
  have hAne : volume (X ∩ bisLe (elV ul 0) (elV ul 1)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hXlt).ne
  have hBne : volume (X ∩ bisLe (elV ul 1) (elV ul 0)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hXlt).ne
  have hB : MeasurableSet (X ∩ bisLe (elV ul 1) (elV ul 0)) :=
    MCELL2_INTER_BIS_LE_MEASURABLE _ _ V X ul hp hs hb hX
  have hadd := measure_union_add_inter (μ := volume) (X ∩ bisLe (elV ul 0) (elV ul 1)) hB
  rw [show (X ∩ bisLe (elV ul 0) (elV ul 1)) ∪ (X ∩ bisLe (elV ul 1) (elV ul 0)) = X by
      rw [← Set.inter_union_distrib_left, BIS_LE_UNION, Set.inter_univ],
    show (X ∩ bisLe (elV ul 0) (elV ul 1)) ∩ (X ∩ bisLe (elV ul 1) (elV ul 0)) =
      X ∩ bis (elV ul 0) (elV ul 1) by
      rw [← BIS_LE_INTER]; ext x; simp; tauto,
    measure_mono_null Set.inter_subset_right hnullbis, add_zero] at hadd
  rw [Measure.real_def, Measure.real_def, Measure.real_def, hadd, ENNReal.toReal_add hAne hBne]

/-! ## Symmetric Differences & `FRUSTT_RCONE_GE` -/

private theorem p21_cone_surf_null (w : V3) (hw : w ≠ 0) (a : ℝ) (ha : 0 < a) :
    volume {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a} = 0 := by
  obtain ⟨e1, e2, e3, he, hax⟩ := exists_on3_eq_smul w hw
  have hw0 : (0:ℝ) < ‖w‖ := norm_pos_iff.2 hw
  have hNx : ∀ x : V3, ‖x‖ ^ 2 = (x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 := fun x => by
    have hz : ‖zOf e1 e2 x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zOf]; ring
    rw [hz, norm_sq_eq_dot, on3_expand he x]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, he.1, he.2.1, he.2.2.1,
      he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      p21_dot_comm e2 e1, p21_dot_comm e3 e1, p21_dot_comm e3 e2]; ring
  set T : Set (ℝ × ℂ) := {p | p.1 * ‖w‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a}
  have hsub : {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a} ⊆ (fun x => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹' T := by
    intro x hx
    simp only [T, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [← hNx x, Real.sqrt_sq (norm_nonneg x), ← hx]
    have hxw : (x ⬝ᵥ w : ℝ) = ‖w‖ * (x ⬝ᵥ e3) := by
      rw [← inner_eq_dot, ← inner_eq_dot]; nth_rw 1 [hax]; rw [real_inner_smul_right]
    linarith
  have hmeas : MeasurableSet T :=
    (isClosed_eq (continuous_fst.mul continuous_const)
      (((Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2))).mul
        continuous_const).mul continuous_const)).measurableSet
  have hv2 : (volume.prod volume) T = 0 := by
    refine Measure.measure_prod_null_of_ae_null hmeas (Filter.Eventually.of_forall fun t => ?_)
    refine measure_mono_null (fun ζ hζ => ?_)
      (Measure.addHaar_sphere volume (0:ℂ) (t * Real.sqrt (1 - a ^ 2) / a))
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [T, Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    have hts : t = a * Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) := mul_right_cancel₀ hw0.ne' (by linarith)
    have htnn : 0 ≤ t := hts ▸ mul_nonneg ha.le (Real.sqrt_nonneg _)
    have hs2 : Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) ^ 2 = t ^ 2 + ‖ζ‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hzsq : a ^ 2 * ‖ζ‖ ^ 2 = t ^ 2 * (1 - a ^ 2) := by
      have h1 : t ^ 2 = a ^ 2 * Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) ^ 2 := by nth_rw 1 [hts]; ring
      rw [hs2] at h1; linarith only [h1]
    rcases lt_or_ge a 1 with ha1 | ha1
    · have h4 : ‖ζ‖ ^ 2 = (t * Real.sqrt (1 - a ^ 2) / a) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith only [ha, ha1]), eq_div_iff (by
          positivity)]
        linarith only [hzsq]
      exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg htnn (Real.sqrt_nonneg _)) ha.le)).1
        h4
    · have hz0 : ‖ζ‖ = 0 := by
        have h1a : 1 ≤ a ^ 2 := by nlinarith only [ha1]
        have h0 : a ^ 2 * ‖ζ‖ ^ 2 = 0 := le_antisymm (by nlinarith only [hzsq, h1a, sq_nonneg t])
          (by positivity)
        exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (by positivity))
      rw [hz0, Real.sqrt_eq_zero_of_nonpos (by nlinarith only [ha1])]; ring
  have hle := (measure_mono hsub).trans_eq
    ((measurePreserving_proj e1 e2 e3 he).measure_preimage hmeas.nullMeasurableSet)
  exact le_antisymm (hle.trans hv2.le) zero_le

theorem FRUSTT_RCONE_GE (u v : V3) (h a : ℝ) (ha : 0 < a) (huv : u ≠ v) :
    nullSet (symmDiff (frustt u v h a)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})) := by
  have hB : volume {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a} = 0 := by
    have hT := p21_cone_surf_null (v - u) (sub_ne_zero.2 huv.symm) a ha
    have hsub : {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a} ⊆
        (u + ·) '' {y : V3 | y ⬝ᵥ (v - u) = ‖y‖ * ‖v - u‖ * a} :=
      fun x hx => ⟨x - u, by simpa [dist_eq_norm] using hx, add_sub_cancel u x⟩
    exact measure_mono_null hsub (by rw [volume_image_add_left]; exact hT)
  refine measure_mono_null (fun x hx => ?_) hB
  rcases Set.mem_symmDiff.1 hx with ⟨⟨⟨_, hf2⟩, hgt⟩, hxB⟩ | ⟨⟨hge, hH⟩, hxB⟩
  · exact (hxB ⟨show (x - u) ⬝ᵥ (v - u) ≥ dist x u * dist v u * a from hgt.le, hf2⟩).elim
  · exact le_antisymm (not_lt.1 fun hgt => hxB ⟨⟨(mul_nonneg (mul_nonneg dist_nonneg dist_nonneg)
      ha.le).trans hgt.le, hH⟩, hgt⟩) hge

/-! ## Plane Nullity, Coplanarity, and `MCELL2` Dihedral Angle -/

private theorem p21_affSpan3_null (a b c : V3) :
    volume ((affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) = 0 := by
  refine Measure.addHaar_affineSubspace volume _ fun htop => ?_
  have hvs : vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, b, c} : Set V3) by simp),
      Submodule.span_le]
    rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hcard : Module.finrank ℝ (Submodule.span ℝ ({b - a, c - a} : Set V3)) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({b - a, c - a} : Finset V3)
    unfold Set.finrank at h; rw [Finset.coe_pair] at h
    exact h.trans (Finset.card_le_two)
  have hle : Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan]; exact (Submodule.finrank_mono hvs).trans hcard
  rw [htop, AffineSubspace.direction_top, finrank_top] at hle
  have h3 : Module.finrank ℝ V3 = 3 := by simp [V3]
  omega

private theorem p21_affineCombo_mem_of_mem {S : AffineSubspace ℝ V3} {F : Finset V3}
    {f : V3 → ℝ} {b : V3} (hS : ∀ z ∈ F, (z : V3) ∈ (S : Set V3)) (hb : b ∈ S)
    (hsum : ∑ z ∈ F, f z = 1) {x : V3} (hx : x = ∑ z ∈ F, f z • z) : x ∈ (S : Set V3) := by
  have hdir : ∑ z ∈ F, f z • (z - b) ∈ S.direction :=
    Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (hS z
      hz) hb)
  have hx' : x = ∑ z ∈ F, f z • (z - b) + b := by
    calc x = ∑ z ∈ F, f z • z := hx
      _ = ∑ z ∈ F, (f z • (z - b) + f z • b) :=
          Finset.sum_congr rfl fun z _ => by rw [← smul_add, sub_add_cancel]
      _ = ∑ z ∈ F, f z • (z - b) + ∑ z ∈ F, f z • b := Finset.sum_add_distrib
      _ = ∑ z ∈ F, f z • (z - b) + b := by rw [← Finset.sum_smul, hsum, one_smul]
  rw [hx']; exact AffineSubspace.vadd_mem_of_mem_direction hdir hb

private theorem p21_affGe_null (u v w : V3) :
    volume (affGe ({u, v} : Set V3) ({w} : Set V3)) = 0 := by
  refine measure_mono_null (fun x ⟨f, hfin, hx, _, hsum⟩ => ?_) (p21_affSpan3_null u v w)
  exact p21_affineCombo_mem_of_mem (S := affineSpan ℝ {u, v, w}) (b := w)
    (fun z hz => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        at hz
      exact subset_affineSpan ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
    (subset_affineSpan ℝ _ (by simp)) hsum hx

private theorem p21_coplanar_affGe_null {a b c d : V3} (hcp : Coplanar ({a, b, c, d} : Set V3)) :
    volume (affGe ({a, b} : Set V3) ({c, d} : Set V3)) = 0 := by
  obtain ⟨p, q, r, hsub⟩ := hcp
  refine measure_mono_null (fun x ⟨f, hfin, hx, _, hsum⟩ => ?_) (p21_affSpan3_null p q r)
  exact p21_affineCombo_mem_of_mem (S := affineSpan ℝ {p, q, r}) (b := r)
    (fun z hz => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        at hz
      exact hsub (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
    (subset_affineSpan ℝ _ (by simp)) hsum hx

theorem p21_collinear3_coplanar4 (a b c d : V3) (h : Collinear3 a b c) :
    Coplanar ({a, b, c, d} : Set V3) := by
  by_cases hab : a = b
  · subst hab
    refine ⟨a, c, d, fun z hz => ?_⟩
    rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)
  · refine ⟨a, b, d, fun z hz => ?_⟩
    rcases hz with rfl | rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact affineSpan_mono ℝ (fun _ hx => by simp at hx ⊢; tauto)
        (Collinear.mem_affineSpan_of_mem_of_ne h (by simp) (by simp) (by simp) hab)
    · exact subset_affineSpan ℝ _ (by simp)

theorem p21_collinear3_coplanar4_last (a b c d : V3) (h : Collinear3 a b d) :
    Coplanar ({a, b, c, d} : Set V3) := by
  rw [show ({a, b, c, d} : Set V3) = {a, b, d, c} by ext; simp; tauto]
  exact p21_collinear3_coplanar4 a b d c h

private theorem p21_dihV_eq_pi_span {w0 w1 w2 w3 : V3} (hvc : w1 - w0 ≠ 0)
    (hpi : dihV w0 w1 w2 w3 = Real.pi) :
    ∃ s t : ℝ, (w2 - w0 : V3) = s • (w3 - w0) + t • (w1 - w0) := by
  set A := (w1 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp
  have hAne : A ≠ 0 := by
    have h1 : A = inner ℝ (w1 - w0) (w1 - w0) := (inner_eq_dot _ _).symm
    rw [h1, real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hvc)
  set vap := A • (w2 - w0) - ((w2 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp) • (w1 - w0)
  set vbp := A • (w3 - w0) - ((w3 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp) • (w1 - w0)
  have hpi' : Real.arccos ((vap ⬝ᵥ vbp) / (‖vap‖ * ‖vbp‖)) = Real.arccos (-1) := by
    rw [Real.arccos_neg_one, ← hpi]; unfold dihV arcV
    simp only [sub_zero, dist_zero_right, WithLp.ofLp_zero]; rfl
  have hRabs : |(vap ⬝ᵥ vbp : ℝ) / (‖vap‖ * ‖vbp‖)| ≤ 1 := by
    rcases eq_or_ne (‖vap‖ * ‖vbp‖) 0 with h0 | h0
    · simp [h0]
    · have hpos : 0 < ‖vap‖ * ‖vbp‖ :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h0.symm
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← inner_eq_dot]
      exact abs_real_inner_le_norm vap vbp
  have hrat : (vap ⬝ᵥ vbp : ℝ) / (‖vap‖ * ‖vbp‖) = -1 :=
    (Real.arccos_inj (abs_le.1 hRabs).1 (abs_le.1 hRabs).2 (by norm_num) (by norm_num)).1 hpi'
  have hden : ‖vap‖ * ‖vbp‖ ≠ 0 := fun h0 => by simp [h0] at hrat
  have hbpne : ‖vbp‖ ≠ 0 := right_ne_zero_of_mul hden
  have hdot : inner ℝ vap vbp = -‖vap‖ * ‖vbp‖ := by
    rw [inner_eq_dot, ← mul_div_cancel₀ (vap ⬝ᵥ vbp) hden, hrat]; ring
  have hzero : vap + (‖vap‖ / ‖vbp‖) • vbp = 0 := by
    refine norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)
    rw [norm_add_sq_real, real_inner_smul_right, hdot, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖vap‖ / ‖vbp‖)]
    field_simp [hbpne]; ring
  refine ⟨-(‖vap‖ / ‖vbp‖),
    (((w2 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp) + (‖vap‖ / ‖vbp‖) * ((w3 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp)) / A,
      ?_⟩
  refine smul_right_injective V3 hAne ?_
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hAne]
  simp only [vap, vbp] at hzero
  linear_combination (norm := module) hzero

theorem FRUSTT_WEDGE_RCONE_GE (u v w1 w2 : V3) (h a : ℝ) (ha : 0 < a) (huv : u ≠ v)
    (ha1 : a ≤ 1) (hnn : 0 ≤ h) (hc1 : ¬Collinear3 u v w1) (hc2 : ¬Collinear3 u v w2) :
    nullSet (symmDiff (frustt u v h a ∩ wedge u v w1 w2)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖} ∩
        wedgeGe u v w1 w2)) := by
  have _ := ha1; have _ := hnn
  refine measure_mono_null (fun x hx => ?_)
    (measure_union_null (measure_union_null (FRUSTT_RCONE_GE u v h a ha huv) (p21_affGe_null u v
      w1))
      (p21_affGe_null u v w2))
  rcases Set.mem_symmDiff.1 hx with ⟨⟨hxA, hxW⟩, hxN⟩ | ⟨⟨⟨hxB, hxH⟩, hxWg⟩, hxN⟩
  · by_cases h2 : x ∈ rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}
    · exact (hxN ⟨h2, WEDGE_SUBSET_WEDGE_GE u v w1 w2 hxW⟩).elim
    · exact Or.inl (Or.inl (Set.mem_symmDiff.2 (Or.inl ⟨hxA, h2⟩)))
  · by_cases hxA : x ∈ frustt u v h a
    · rcases WEDGE_WEDGE_GE u v w1 w2 hc1 hc2 hxWg with (hy | hy) | hy
      · exact (hxN ⟨hxA, hy⟩).elim
      · exact Or.inl (Or.inr hy)
      · exact Or.inr hy
    · exact Or.inl (Or.inl (Set.mem_symmDiff.2 (Or.inr ⟨⟨hxB, hxH⟩, hxA⟩)))

theorem MCELL2_SUBSET_AFF_GE_p21 (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) :
    mcell2 V ul ⊆ affGe {elV ul 0, elV ul 1} ({mxi V ul, omegaListN V ul 3} : Set V3) := by
  have _ := hp; have _ := hs
  intro x hx; rw [mcell2] at hx
  split_ifs at hx with hcond
  · exact (p21_hd_eq hb).1 ▸ (p21_hd_eq hb).2 ▸ hx.2
  · exact hx.elim

theorem NOT_COPLANAR_EXTREME_MCELL2 (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    ¬Coplanar ({elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3} : Set V3) := fun hcp =>
  hn (measure_mono_null (MCELL2_SUBSET_AFF_GE_p21 V ul hp hs hb) (p21_coplanar_affGe_null hcp))

theorem MCELL2_DIHV_LT_PI (V X : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) < Real.pi := by
  by_contra hge
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb (hX ▸ hn)
  have he1 : elV ul 1 - elV ul 0 ≠ 0 := fun h0 =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ (collinear3_of_eq (sub_eq_zero.1 h0)))
  obtain ⟨s, t, hspan⟩ := p21_dihV_eq_pi_span he1 (le_antisymm (Real.arccos_le_pi _) (not_lt.1 hge))
  refine hncp ⟨elV ul 0, elV ul 1, omegaListN V ul 3, fun z hz => ?_⟩
  rcases hz with rfl | rfl | rfl | rfl
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact p21_mem_affineSpan_of_sum (c0 := 1 - s - t) (c1 := t) (c2 := s)
      (by ring) (by linear_combination (norm := module) hspan)
  · exact subset_affineSpan ℝ _ (by simp)

theorem MCELL2_DIHV_AZIM (V X : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    ∃ w1 w2 : V3, {w1, w2} = ({mxi V ul, omegaListN V ul 3} : Set V3) ∧
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) =
        azim (elV ul 0) (elV ul 1) w1 w2 := by
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb (hX ▸ hn)
  have h1 : ¬Collinear3 (elV ul 0) (elV ul 1) (mxi V ul) := fun hc =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ hc)
  have h2 : ¬Collinear3 (elV ul 0) (elV ul 1) (omegaListN V ul 3) := fun hc =>
    hncp (p21_collinear3_coplanar4_last _ _ _ _ hc)
  by_cases hlt : azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) < Real.pi
  · exact ⟨mxi V ul, omegaListN V ul 3, rfl, (azim_dihv_same h1 h2 hlt).symm⟩
  · have hge := not_lt.1 hlt
    have hne0 : azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) ≠ 0 := by
      linarith [Real.pi_pos]
    refine ⟨omegaListN V ul 3, mxi V ul, Set.pair_comm _ _, ?_⟩
    simp only [azim_compl h1 h2, hne0, ↓reduceIte]
    linarith [azim_dihv_compl h1 h2 hge]

/-! ## Coordinate-free Bisector Norm Characterizations -/

theorem BIS_LE_NORM (u v : V3) :
    bisLe u v = {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ ‖v - u‖ ^ 2 / 2} := by
  ext y; change dist y u ≤ dist y v ↔ (y - u) ⬝ᵥ (v - u) ≤ ‖v - u‖ ^ 2 / 2
  have hd : ((y - u) ⬝ᵥ (v - u) : ℝ) = inner ℝ (y - u) (v - u) := (inner_eq_dot _ _).symm
  rw [hd, dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := norm_sub_sq_real (y - u) (v - u)
  rw [show (y - u) - (v - u) = y - v by abel] at h
  constructor <;> intro h1 <;> linarith

end Kepler.Text
end

/-! ### Section: `WedgeClosedForm` -/
section
/-!
# Marchal 2-Cell Wedge Closed Forms and Radial Closure

Proves the frustum-slab-wedge volume formula `p21w_volume_rcone_slab_wedgeGe`,
the `wedgeGe = affGe` equivalence `p21w_wedgeGe_eq_affGe`, and the apex radiality
theorem `pA_radial_of_mcell2` for `mcell2`.
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Matrix

section WedgeClosedForms
open Complex
open scoped Pointwise

private theorem p21w_mcell2_hl_ul_ge (V : Set V3) (ul : List V3)
    (hn : ¬nullSet (mcell2 V ul)) : Real.sqrt 2 ≤ hl ul := by
  by_contra hge
  exact hn (by
    simp only [mcell2, show ¬(hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul)
      from fun hc => hge hc.2, ↓reduceIte]
    exact measure_empty)

private theorem p21w_span_singleton_ne_top (b : ℂ) :
    (Submodule.span ℝ {b} : Submodule ℝ ℂ) ≠ ⊤ := by
  intro htop
  obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℂ) ∈ _)
  obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (I : ℂ) ∈ _)
  have e1r := congrArg Complex.re hc1; have e1i := congrArg Complex.im hc1
  have e2r := congrArg Complex.re hc2; have e2i := congrArg Complex.im hc2
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero] at e1r e1i e2r e2i
  nlinarith

private theorem p21w_ray_null (a : ℂ) (ha : a ≠ 0) (θ : ℝ) :
    volume {z : ℂ | ang (a⁻¹ * z) = θ} = 0 := by
  have hsub : {z : ℂ | ang (a⁻¹ * z) = θ}
      ⊆ (Submodule.span ℝ {a * Complex.exp (θ * I)} : Set ℂ) := fun z hz => by
    refine Submodule.mem_span_singleton.mpr ⟨‖a⁻¹ * z‖, ?_⟩
    have hw : (a⁻¹ * z : ℂ) = (‖a⁻¹ * z‖ : ℂ) * Complex.exp (θ * I) := hz ▸ ang_mul_exp _
    change ((‖a⁻¹ * z‖ : ℝ) : ℂ) * (a * Complex.exp (θ * I)) = z
    rw [mul_left_comm, ← hw, mul_inv_cancel_left₀ ha z]
  exact measure_mono_null hsub
    (Measure.addHaar_submodule (E := ℂ) volume _ (p21w_span_singleton_ne_top _))

private theorem p21w_closedSector (a : ℂ) (ha : a ≠ 0) (R θ : ℝ) (hR : 0 ≤ R)
    (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) :
    volume {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ ang (a⁻¹ * z) ∧ ang (a⁻¹ * z) ≤ θ}
      = ENNReal.ofReal (R ^ 2 * θ / 2) := by
  let A := {z : ℂ | ‖z‖ < R ∧ 0 < ang (a⁻¹ * z) ∧ ang (a⁻¹ * z) < θ}
  let C := {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ ang (a⁻¹ * z) ∧ ang (a⁻¹ * z) ≤ θ}
  have hAC : A ⊆ C := fun _ ⟨h1, h2, h3⟩ => ⟨h1.le, h2.le, h3.le⟩
  have hdiff : C \ A ⊆ Metric.sphere (0 : ℂ) R ∪
      ({z : ℂ | ang (a⁻¹ * z) = 0} ∪ {z : ℂ | ang (a⁻¹ * z) = θ}) := fun z ⟨⟨h1, h2, h3⟩, hA⟩ => by
    by_cases hr : ‖z‖ < R
    · right
      by_cases h0 : 0 < ang (a⁻¹ * z)
      · exact Or.inr (le_antisymm h3 (not_lt.mp fun hlt => hA ⟨hr, h0, hlt⟩))
      · exact Or.inl (le_antisymm (not_lt.mp h0) h2)
    · exact Or.inl (by rw [Metric.mem_sphere, dist_zero_right]; exact le_antisymm h1 (not_lt.mp hr))
  have hnull : volume (C \ A) = 0 :=
    measure_mono_null hdiff (measure_union_null (Measure.addHaar_sphere volume 0 R)
      (measure_union_null (p21w_ray_null a ha 0) (p21w_ray_null a ha θ)))
  have hle : volume C ≤ volume A := by
    calc volume C ≤ volume (A ∪ C \ A) := measure_mono (fun z hz => by by_cases h : z ∈ A <;> simp
      [h, hz])
      _ ≤ volume A + volume (C \ A) := measure_union_le _ _
      _ = volume A := by rw [hnull, add_zero]
  rw [le_antisymm hle (measure_mono hAC)]
  exact volume_sector_rot ha hR hθ0 hθ2π

private theorem p21w_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases h : a = x
  · subst h; simp only [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq
    rfl⟩
  · rw [collinear3_iff_smul h, collinear3_iff_smul (sub_ne_zero.mpr h)]; simp only [sub_zero]

private theorem p21w_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  have hspec : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) := funext fun _ => propext <|
    by
    unfold AzimSpec; simp only [sub_zero, sub_ne_zero, dist_eq_norm]
  unfold azim
  rw [p21w_collinear3_zero_sub (x := x) (a := a) (b := b),
    p21w_collinear3_zero_sub (x := x) (a := a) (b := c), hspec]

private theorem p21w_on3_norm_sq (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (x : V3) :
    ‖x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 + (x ⬝ᵥ e3) ^ 2 := by
  have h21 : e2 ⬝ᵥ e1 = 0 := dotProduct_comm e2 e1 ▸ he.2.2.2.1
  have h31 : e3 ⬝ᵥ e1 = 0 := dotProduct_comm e3 e1 ▸ he.2.2.2.2.1
  have h32 : e3 ⬝ᵥ e2 = 0 := dotProduct_comm e3 e2 ▸ he.2.2.2.2.2.1
  rw [norm_sq_eq_dot, on3_expand he x]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul,
    he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, h21, h31, h32]
  ring

private theorem p21w_zOf_norm_sq (e1 e2 x : V3) :
    ‖zOf e1 e2 x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [zOf]; ring

private theorem p21w_axis_zOf (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (b : ℝ) :
    zOf e1 e2 (b • e3) = 0 := by
  have e31 : e3 ⬝ᵥ e1 = 0 := dotProduct_comm e3 e1 ▸ he.2.2.2.2.1
  have e32 : e3 ⬝ᵥ e2 = 0 := dotProduct_comm e3 e2 ▸ he.2.2.2.2.2.1
  simp [zOf, WithLp.ofLp_smul, smul_dotProduct, e31, e32]

private def p21w_frustProj (a h θ : ℝ) (u : ℂ) : Set (ℝ × ℂ) :=
  {p : ℝ × ℂ | a * Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) ≤ p.1 ∧ p.1 ≤ h ∧
    0 ≤ ang (u⁻¹ * p.2) ∧ ang (u⁻¹ * p.2) ≤ θ}

private theorem p21w_frustProj_measurable (a h θ : ℝ) (u : ℂ) :
    MeasurableSet (p21w_frustProj a h θ u) := by
  have hf : Measurable fun p : ℝ × ℂ => a * Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
  have hm : Measurable fun p : ℝ × ℂ => ang (u⁻¹ * p.2) :=
    measurable_ang.comp (measurable_const.mul measurable_snd)
  exact (measurableSet_le hf measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)))

private theorem p21w_cone_slice_sq {a t ρ : ℝ} (ha : 0 < a) (ht : 0 < t) :
    a * Real.sqrt (t ^ 2 + ρ ^ 2) ≤ t ↔ ρ ^ 2 ≤ (1 - a ^ 2) / a ^ 2 * t ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have h1 : a * Real.sqrt (t ^ 2 + ρ ^ 2) ≤ t ↔ a ^ 2 * (t ^ 2 + ρ ^ 2) ≤ t ^ 2 := by
    rw [← sq_le_sq₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) ht.le, mul_pow,
      Real.sq_sqrt (by positivity)]
  rw [h1, show (1 - a ^ 2) / a ^ 2 * t ^ 2 = (1 - a ^ 2) * t ^ 2 / a ^ 2 by ring,
    le_div_iff₀ ha2]
  constructor <;> intro h <;> nlinarith

private theorem p21w_slice_vol (a h θ t : ℝ) (u : ℂ) (hu : u ≠ 0) (ha : 0 < a) (ha1 : a < 1)
    (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) :
    volume (Prod.mk t ⁻¹' p21w_frustProj a h θ u)
      = if 0 < t ∧ t ≤ h then ENNReal.ofReal ((1 - a ^ 2) / a ^ 2 * t ^ 2 * θ / 2) else 0 := by
  by_cases ht0 : 0 < t
  · by_cases hth : t ≤ h
    · simp only [ht0, hth, and_self, ↓reduceIte]
      have hsa : 0 ≤ (1 - a ^ 2) / a ^ 2 := div_nonneg (by nlinarith) (by positivity)
      have hsq : Real.sqrt ((1 - a ^ 2) / a ^ 2 * t ^ 2) ^ 2 = (1 - a ^ 2) / a ^ 2 * t ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hkey : Prod.mk t ⁻¹' p21w_frustProj a h θ u
          = {ζ : ℂ | ‖ζ‖ ≤ Real.sqrt ((1 - a ^ 2) / a ^ 2 * t ^ 2) ∧
              0 ≤ ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) ≤ θ} := by
        ext ζ
        simp only [Set.mem_preimage, p21w_frustProj, Set.mem_ofPred_eq, hth, true_and]
        rw [p21w_cone_slice_sq ha ht0, ← sq_le_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg _), hsq]
      rw [hkey, p21w_closedSector u hu _ θ (Real.sqrt_nonneg _) hθ0 hθ2π, hsq]
    · simp only [hth, and_false, ↓reduceIte]
      have hempty : Prod.mk t ⁻¹' p21w_frustProj a h θ u = ∅ := by
        ext ζ; simp only [Set.mem_preimage, p21w_frustProj, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]; exact fun hm => hth hm.2.1
      rw [hempty, measure_empty]
  · simp only [ht0, false_and, ↓reduceIte]
    have hsub : Prod.mk t ⁻¹' p21w_frustProj a h θ u ⊆ {(0 : ℂ)} := fun ζ hζ => by
      have h1 : a * Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) ≤ 0 := hζ.1.trans (not_lt.mp ht0)
      have hz : Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) = 0 :=
        (mul_eq_zero.mp (le_antisymm h1 (mul_nonneg ha.le (Real.sqrt_nonneg _)))).resolve_left
          ha.ne'
      have h0 : t ^ 2 + ‖ζ‖ ^ 2 = 0 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ‖ζ‖ ^ 2), hz, sq, mul_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg t]))
    exact measure_mono_null hsub (measure_singleton 0)

private theorem p21w_lintegral_frust (a h θ : ℝ) (u : ℂ) (hu : u ≠ 0) (ha : 0 < a)
    (ha1 : a < 1) (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) (hh : 0 ≤ h) :
    ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' p21w_frustProj a h θ u)
      = ENNReal.ofReal ((1 - a ^ 2) / a ^ 2 * h ^ 3 * θ / 6) := by
  simp_rw [p21w_slice_vol a h θ _ u hu ha ha1 hθ0 hθ2π]
  have hC0 : 0 ≤ (1 - a ^ 2) / a ^ 2 * θ / 2 :=
    div_nonneg (mul_nonneg (div_nonneg (by nlinarith) (by positivity)) hθ0) (by norm_num)
  have hcompl : ∫⁻ t : ℝ in (Set.Ioc 0 h)ᶜ,
      (if 0 < t ∧ t ≤ h then ENNReal.ofReal ((1 - a ^ 2) / a ^ 2 * t ^ 2 * θ / 2) else 0) = 0 :=
    setLIntegral_eq_zero measurableSet_Ioc.compl fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_Ioc] at ht; simp [ht]
  rw [← lintegral_add_compl _ measurableSet_Ioc, hcompl, add_zero]
  have hcongr : ∫⁻ t : ℝ in Set.Ioc 0 h,
      (if 0 < t ∧ t ≤ h then ENNReal.ofReal ((1 - a ^ 2) / a ^ 2 * t ^ 2 * θ / 2) else 0)
      = ∫⁻ t : ℝ in Set.Ioc 0 h, ENNReal.ofReal ((1 - a ^ 2) / a ^ 2 * θ / 2 * t ^ 2) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp only [ht.1, ht.2, and_self, ↓reduceIte]; congr 1; ring
  rw [hcongr]
  have hint : IntegrableOn (fun t : ℝ => (1 - a ^ 2) / a ^ 2 * θ / 2 * t ^ 2) (Set.Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp
      ((by fun_prop : Continuous fun t : ℝ => (1 - a ^ 2) / a ^ 2 * θ / 2 * t ^
        2).intervalIntegrable 0 h)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 h)]
      (fun t : ℝ => (1 - a ^ 2) / a ^ 2 * θ / 2 * t ^ 2) :=
    Filter.Eventually.of_forall fun t => mul_nonneg hC0 (sq_nonneg t)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_const_mul, integral_pow]
  congr 1; field_simp; ring

private theorem p21w_norm_split (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (x : V3) :
    ‖x‖ ^ 2 = (x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 := by
  rw [p21w_on3_norm_sq e1 e2 e3 he x, p21w_zOf_norm_sq e1 e2 x]; ring

private theorem p21w_wedge_band (u v w1 w2 y : V3) (e1 e2 e3 : V3)
    (he : Orthonormal3 e1 e2 e3) (hax : (v - u : V3) = dist v u • e3)
    (hw : v ≠ u) (hc1 : ¬ Collinear3 u v w1) :
    (y ∈ wedgeGe u v w1 w2 ↔
      0 ≤ ang ((zOf e1 e2 (w1 - u))⁻¹ * zOf e1 e2 (y - u)) ∧
        ang ((zOf e1 e2 (w1 - u))⁻¹ * zOf e1 e2 (y - u)) ≤ azim u v w1 w2) := by
  have hne : (v - u : V3) ≠ 0 := sub_ne_zero.mpr hw
  have hax' : (v - u : V3) = dist (v - u) 0 • e3 := by rwa [dist_zero_right, ← dist_eq_norm]
  have hnc1 : ¬ Collinear3 0 (v - u) (w1 - u) := fun h => hc1 (p21w_collinear3_zero_sub.mpr h)
  have hkey : azim u v w1 y = ang ((zOf e1 e2 (w1 - u))⁻¹ * zOf e1 e2 (y - u)) := by
    rw [p21w_azim_sub_self]
    by_cases hcol : Collinear3 0 (v - u) (y - u)
    · obtain ⟨c, hc⟩ := (collinear3_iff_smul hne).mp hcol
      simp only [sub_zero] at hc
      simp only [azim, Or.inr hcol, ↓reduceIte]
      rw [hc, hax, smul_smul, p21w_axis_zOf e1 e2 e3 he, mul_zero]; simp [ang, angArg]
    · exact azim_eq_ang_of_frame e1 e2 e3 he hax' hne hnc1 hcol
  simp only [wedgeGe, Set.mem_ofPred_eq, hkey]

theorem p21w_volume_rcone_slab_wedgeGe (u v w1 w2 : V3) (h a : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (huv : u ≠ v) (hc1 : ¬ Collinear3 u v w1)
    (_hc2 : ¬ Collinear3 u v w2) (hθ0 : 0 < azim u v w1 w2)
    (hθπ : azim u v w1 w2 < Real.pi) (hh : 0 ≤ h) :
    volume.real (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}
        ∩ wedgeGe u v w1 w2)
      = azim u v w1 w2 * (1 - a ^ 2) / a ^ 2 * h ^ 3 / 6 := by
  have hvu : v ≠ u := huv.symm
  obtain ⟨e1, e2, e3, he, hax⟩ := exists_on3_eq_smul (v - u) (sub_ne_zero.mpr hvu)
  have hDpos : 0 < dist v u := dist_pos.mpr hvu
  have hζ₁0 : zOf e1 e2 (w1 - u) ≠ 0 := (zOf_ne_zero_iff he hax hvu w1).mpr hc1
  have hlam : ∀ p : V3, p.ofLp ⬝ᵥ (v.ofLp - u.ofLp) = dist v u * (p.ofLp ⬝ᵥ e3.ofLp) := fun p => by
    have hvu2 : v.ofLp - u.ofLp = dist v u • (e3.ofLp : Fin 3 → ℝ) := by
      rw [← WithLp.ofLp_smul, ← WithLp.ofLp_sub]
      exact congrArg WithLp.ofLp (by rw [dist_eq_norm]; exact hax)
    rw [hvu2, dotProduct_smul, smul_eq_mul]
  set S : Set V3 := rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}
      ∩ wedgeGe u v w1 w2
  have htrans : volume.real ((fun y : V3 => y - u) '' S) = volume.real S := by
    rw [show (fun y : V3 => y - u) '' S = (fun y : V3 => -u + y) '' S by
      ext z; simp only [Set.mem_image, sub_eq_neg_add], volume_real_add_left]
  have hset : (fun y : V3 => y - u) '' S
      = (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹'
          p21w_frustProj a h (azim u v w1 w2) (zOf e1 e2 (w1 - u)) := by
    ext x
    have hnorm2 : Real.sqrt ((x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2) = ‖x‖ := by
      rw [← p21w_norm_split e1 e2 e3 he x, Real.sqrt_sq (norm_nonneg x)]
    simp only [Set.mem_image, Set.mem_preimage, p21w_frustProj, Set.mem_ofPred_eq, hnorm2]
    constructor
    · rintro ⟨y, ⟨⟨hcone, hslab⟩, hwedge⟩, hx⟩
      have hyx : y = u + x := by rw [← hx]; abel
      subst hyx
      simp only [rconeGe, Set.mem_ofPred_eq, add_sub_cancel_left, dist_eq_norm] at hcone hslab
      rw [hlam x] at hcone hslab
      have hwb := (p21w_wedge_band u v w1 w2 (u + x) e1 e2 e3 he hax hvu hc1).mp hwedge
      simp only [add_sub_cancel_left] at hwb
      exact ⟨by rw [← dist_eq_norm v u] at hcone; nlinarith only [hcone, hDpos],
        le_of_mul_le_mul_left (by rw [← dist_eq_norm v u, mul_comm h] at hslab; exact hslab) hDpos,
        hwb.1, hwb.2⟩
    · rintro ⟨h1, h2, hb1, hb2⟩
      refine ⟨u + x, ⟨⟨?_, ?_⟩, ?_⟩, add_sub_cancel_left u x⟩
      · simp only [rconeGe, Set.mem_ofPred_eq, add_sub_cancel_left, dist_eq_norm]
        rw [hlam x, ← dist_eq_norm v u]; nlinarith only [h1, hDpos]
      · simp only [Set.mem_ofPred_eq, add_sub_cancel_left]
        rw [hlam x, ← dist_eq_norm v u]; nlinarith only [h2, hDpos]
      · exact (p21w_wedge_band u v w1 w2 (u + x) e1 e2 e3 he hax hvu hc1).mpr
          (by simpa [add_sub_cancel_left] using ⟨hb1, hb2⟩)
  have hm := p21w_frustProj_measurable a h (azim u v w1 w2) (zOf e1 e2 (w1 - u))
  have hval0 : 0 ≤ (1 - a ^ 2) / a ^ 2 * h ^ 3 * azim u v w1 w2 / 6 :=
    div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by nlinarith only [ha, ha1]) (by positivity))
      (pow_nonneg hh 3)) hθ0.le) (by norm_num)
  rw [← htrans, Measure.real_def, hset,
    (measurePreserving_proj e1 e2 e3 he).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply hm,
    p21w_lintegral_frust a h (azim u v w1 w2) (zOf e1 e2 (w1 - u)) hζ₁0 ha ha1
      hθ0.le (by linarith [Real.pi_pos]) hh, ENNReal.toReal_ofReal hval0]
  ring

/-! ## The 2D sector-cone equivalence and `wedgeGe = affGe` -/

private theorem p21w_ang_re (z : ℂ) : z.re = ‖z‖ * Real.cos (ang z) := by
  simpa [Complex.exp_re] using congrArg Complex.re (ang_mul_exp z)

private theorem p21w_ang_im (z : ℂ) : z.im = ‖z‖ * Real.sin (ang z) := by
  simpa [Complex.exp_im] using congrArg Complex.im (ang_mul_exp z)

private theorem p21w_ang_lt_pi_of_im_pos {g : ℂ} (hg : g ≠ 0) (hIM : 0 < g.im) :
    0 < ang g ∧ ang g < Real.pi := by
  have hsin : 0 < Real.sin (ang g) := by
    have him := p21w_ang_im g; nlinarith only [him, hIM, norm_pos_iff.mpr hg]
  refine ⟨lt_of_le_of_ne (ang_nonneg g) fun h0 => by simp [← h0] at hsin, ?_⟩
  by_contra hgt; push Not at hgt
  have hne : ang g ≠ Real.pi := fun he => by simp [he] at hsin
  have hper : Real.sin (ang g) = Real.sin (ang g - 2 * Real.pi) := by
    rw [← Real.sin_periodic (ang g - 2 * Real.pi), sub_add_cancel]
  have hneg : Real.sin (ang g - 2 * Real.pi) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ang_lt_two_pi g])
      (by have := lt_of_le_of_ne hgt hne.symm; linarith)
  linarith

private theorem p21w_cross_sin {g w : ℂ} :
    g.re * w.im - g.im * w.re = ‖g‖ * ‖w‖ * Real.sin (ang w - ang g) := by
  rw [p21w_ang_re g, p21w_ang_im g, p21w_ang_re w, p21w_ang_im w, Real.sin_sub]; ring

private theorem p21w_cone_to_band {ζ1 ζ2 : ℂ} (h1 : ζ1 ≠ 0) (h2z : ζ2 ≠ 0)
    (hθ0 : 0 < ang (ζ1⁻¹ * ζ2)) (hθπ : ang (ζ1⁻¹ * ζ2) < Real.pi)
    (f1 f2 : ℝ) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) :
    0 ≤ ang (ζ1⁻¹ * (ζ1 * f1 + ζ2 * f2)) ∧
      ang (ζ1⁻¹ * (ζ1 * f1 + ζ2 * f2)) ≤ ang (ζ1⁻¹ * ζ2) := by
  set w : ℂ := ζ1⁻¹ * ζ2
  have hw0 : w ≠ 0 := mul_ne_zero (inv_ne_zero h1) h2z
  have hwim : 0 < w.im := by
    rw [p21w_ang_im]; exact mul_pos (norm_pos_iff.mpr hw0) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  set g : ℂ := ζ1⁻¹ * (ζ1 * f1 + ζ2 * f2)
  have hgeq : g = f1 + f2 * w := by simp only [g, w]; field_simp
  by_cases hg0 : g = 0
  · rw [hg0]; exact ⟨ang_nonneg 0, by simpa [ang, angArg] using hθ0.le⟩
  · by_cases hf2z : f2 = 0
    · have hgre : g.re = f1 := by simpa [hf2z] using congrArg Complex.re hgeq
      have hgim : g.im = 0 := by simpa [hf2z] using congrArg Complex.im hgeq
      have hzero : g.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hgre ▸ hf1, hgim⟩
      rw [ang_eq_arg_of_nonneg (by rw [hzero]), hzero]
      exact ⟨le_rfl, hθ0.le⟩
    · have hgim : g.im = f2 * w.im := by simpa [Complex.mul_im] using congrArg Complex.im hgeq
      have hpsi := p21w_ang_lt_pi_of_im_pos hg0
        (by rw [hgim]; exact mul_pos (lt_of_le_of_ne hf2 (Ne.symm hf2z)) hwim)
      have hcw : g.re * w.im - g.im * w.re = f1 * w.im := by
        have h1r := congrArg Complex.re hgeq; have h2i := congrArg Complex.im hgeq
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add, add_zero]
          at h1r h2i
        rw [h1r, h2i]
        ring
      have hsin0 : 0 ≤ Real.sin (ang w - ang g) := by
        have hcs : ‖g‖ * ‖w‖ * Real.sin (ang w - ang g) = f1 * w.im := p21w_cross_sin.symm.trans hcw
        nlinarith only [hcs, mul_pos (norm_pos_iff.mpr hg0) (norm_pos_iff.mpr hw0), mul_nonneg hf1
          hwim.le]
      refine ⟨ang_nonneg g, ?_⟩
      by_contra hlt; push Not at hlt
      have hs1 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [hpsi.2])
      rw [show ang w - ang g = -(ang g - ang w) by ring, Real.sin_neg] at hsin0
      linarith

private theorem p21w_band_to_cone {ζ1 ζ2 : ℂ} (h1 : ζ1 ≠ 0) (h2z : ζ2 ≠ 0)
    (hθ0 : 0 < ang (ζ1⁻¹ * ζ2)) (hθπ : ang (ζ1⁻¹ * ζ2) < Real.pi)
    {g : ℂ} (hg1 : 0 ≤ ang g) (hg2 : ang g ≤ ang (ζ1⁻¹ * ζ2)) :
    ∃ f1 f2 : ℝ, 0 ≤ f1 ∧ 0 ≤ f2 ∧ ζ1 * f1 + ζ2 * f2 = ζ1 * g := by
  set w : ℂ := ζ1⁻¹ * ζ2
  have hw0 : w ≠ 0 := mul_ne_zero (inv_ne_zero h1) h2z
  have hwim : 0 < w.im := by
    rw [p21w_ang_im]; exact mul_pos (norm_pos_iff.mpr hw0) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  by_cases hg0 : g = 0
  · exact ⟨0, 0, le_rfl, le_rfl, by simp [hg0]⟩
  · have hf1 : 0 ≤ (g.re * w.im - g.im * w.re) / w.im := by
      refine div_nonneg ?_ hwim.le
      rw [p21w_cross_sin]
      exact mul_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg w))
        (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hg2) (by linarith))
    have hf2 : 0 ≤ g.im / w.im := by
      refine div_nonneg ?_ hwim.le
      rw [p21w_ang_im]
      exact mul_nonneg (norm_nonneg g)
        (Real.sin_nonneg_of_nonneg_of_le_pi hg1 (hg2.trans hθπ.le))
    refine ⟨(g.re * w.im - g.im * w.re) / w.im, g.im / w.im, hf1, hf2, ?_⟩
    have hsplit : g = ↑((g.re * w.im - g.im * w.re) / w.im) + ↑(g.im / w.im) * w := by
      apply Complex.ext
      · simp; field_simp [hwim.ne']; ring
      · simp [hwim.ne']
    conv_rhs => rw [hsplit]
    simp only [w]; field_simp

private theorem p21w_zOf_add (e1 e2 x y : V3) :
    zOf e1 e2 (x + y) = zOf e1 e2 x + zOf e1 e2 y := by
  simp only [zOf, WithLp.ofLp_add, add_dotProduct, Complex.ofReal_add]; ring

private theorem p21w_zOf_smul (e1 e2 : V3) (c : ℝ) (x : V3) :
    zOf e1 e2 (c • x) = c * zOf e1 e2 x := by
  simp only [zOf, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, Complex.ofReal_mul]; ring

private theorem p21w_zOf_sub (e1 e2 x y : V3) :
    zOf e1 e2 (x - y) = zOf e1 e2 x - zOf e1 e2 y := by
  have h := p21w_zOf_add e1 e2 (x - y) y
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private theorem p21w_mem_axis_of_zOf {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3)
    {x : V3} (h : zOf e1 e2 x = 0) : x = (x ⬝ᵥ e3) • e3 := by
  have hz1 : x ⬝ᵥ e1 = 0 := by simpa [zOf] using congrArg Complex.re h
  have hz2 : x ⬝ᵥ e2 = 0 := by simpa [zOf] using congrArg Complex.im h
  have hsq : ‖x - (x ⬝ᵥ e3) • e3‖ ^ 2 = 0 := by
    rw [p21w_on3_norm_sq e1 e2 e3 he]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      hz1, hz2, dotProduct_comm e3 e1 ▸ he.2.2.2.2.1, dotProduct_comm e3 e2 ▸ he.2.2.2.2.2.1,
      he.2.2.1]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private theorem p21w_affGe_2_2_char {u v w1 w2 : V3}
    (hd : u ≠ v ∧ u ≠ w1 ∧ u ≠ w2 ∧ v ≠ w1 ∧ v ≠ w2 ∧ w1 ≠ w2) (y : V3) :
    y ∈ affGe ({u, v} : Set V3) ({w1, w2} : Set V3) ↔
      ∃ c d e : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
        y = c • w1 + d • w2 + e • v + (1 - c - d - e) • u := by
  have hfin : (({u, v} : Set V3) ∪ {w1, w2}).Finite := by simp
  have hF : hfin.toFinset = {u, v, w1, w2} := by ext z; simp; tauto
  have hp' : u ∉ ({v, w1, w2} : Finset V3) := by simp [hd.1, hd.2.1, hd.2.2.1]
  have hv' : v ∉ ({w1, w2} : Finset V3) := by simp [hd.2.2.2.1, hd.2.2.2.2.1]
  have hw' : w1 ∉ ({w2} : Finset V3) := by simp [hd.2.2.2.2.2]
  constructor
  · rintro ⟨f, _, hy, hpos, hsum⟩
    rw [hF, Finset.sum_insert hp', Finset.sum_insert hv', Finset.sum_insert hw',
      Finset.sum_singleton] at hy hsum
    refine ⟨f w1, f w2, f v, hpos w1 (by simp), hpos w2 (by simp), ?_⟩
    rw [hy, show 1 - f w1 - f w2 - f v = f u by linarith]; abel
  · rintro ⟨c, d, e, hc, hd2, hty⟩
    refine ⟨fun w => if w = u then 1 - c - d - e else if w = v then e else if w = w1 then c else d,
      hfin, ?_, ?_, ?_⟩
    · rw [hF, Finset.sum_insert hp', Finset.sum_insert hv', Finset.sum_insert hw',
      Finset.sum_singleton]
      simp only [hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.1.symm,
        hd.2.2.2.2.2.symm, ↓reduceIte]
      rw [hty]; abel
    · rintro w (rfl | rfl)
      · simp [hd.2.1.symm, hd.2.2.2.1.symm, hc]
      · simp [hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, hd2]
    · rw [hF, Finset.sum_insert hp', Finset.sum_insert hv', Finset.sum_insert hw',
      Finset.sum_singleton]
      simp only [hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.1.symm,
        hd.2.2.2.2.2.symm, ↓reduceIte]; ring

theorem p21w_wedgeGe_eq_affGe {u v w1 w2 : V3}
    (hd : u ≠ v ∧ u ≠ w1 ∧ u ≠ w2 ∧ v ≠ w1 ∧ v ≠ w2 ∧ w1 ≠ w2)
    (hθ0 : 0 < azim u v w1 w2) (hθπ : azim u v w1 w2 < Real.pi) :
    wedgeGe u v w1 w2 = affGe ({u, v} : Set V3) ({w1, w2} : Set V3) := by
  have hvu : v ≠ u := hd.1.symm
  have hne : (v - u : V3) ≠ 0 := sub_ne_zero.mpr hvu
  obtain ⟨e1, e2, e3, he, hax⟩ := exists_on3_eq_smul (v - u) hne
  have hax' : (v - u : V3) = dist (v - u) 0 • e3 := by rwa [dist_zero_right, ← dist_eq_norm]
  have hnc : ¬(Collinear3 u v w1 ∨ Collinear3 u v w2) := fun hcol => by
    simp only [azim, hcol, ↓reduceIte] at hθ0; exact lt_irrefl 0 hθ0
  have hc1 : ¬ Collinear3 u v w1 := fun hc => hnc (Or.inl hc)
  have hc2 : ¬ Collinear3 u v w2 := fun hc => hnc (Or.inr hc)
  have hζ1 : zOf e1 e2 (w1 - u) ≠ 0 := (zOf_ne_zero_iff he hax hvu w1).mpr hc1
  have hζ2 : zOf e1 e2 (w2 - u) ≠ 0 := (zOf_ne_zero_iff he hax hvu w2).mpr hc2
  have hθeq : ang ((zOf e1 e2 (w1 - u))⁻¹ * zOf e1 e2 (w2 - u)) = azim u v w1 w2 := by
    rw [p21w_azim_sub_self]
    exact (azim_eq_ang_of_frame e1 e2 e3 he hax' hne
      (fun hc => hc1 (p21w_collinear3_zero_sub.mpr hc))
      (fun hc => hc2 (p21w_collinear3_zero_sub.mpr hc))).symm
  ext y
  rw [p21w_wedge_band u v w1 w2 y e1 e2 e3 he hax hvu hc1, p21w_affGe_2_2_char hd y]
  constructor
  · rintro ⟨hb1, hb2⟩
    obtain ⟨f1, f2, hf1, hf2, hvec⟩ :=
      p21w_band_to_cone hζ1 hζ2 (hθeq.symm ▸ hθ0) (hθeq.symm ▸ hθπ) hb1 (hθeq.symm ▸ hb2)
    rw [mul_inv_cancel_left₀ hζ1] at hvec
    have hxzero : zOf e1 e2 (y - u - f1 • (w1 - u) - f2 • (w2 - u)) = 0 := by
      rw [p21w_zOf_sub, p21w_zOf_sub, p21w_zOf_smul, p21w_zOf_smul, ← hvec]; ring
    set s : ℝ := (y - u - f1 • (w1 - u) - f2 • (w2 - u)) ⬝ᵥ e3 / ‖v - u‖
    have hxeq' : y - u - f1 • (w1 - u) - f2 • (w2 - u) = s • (v - u) := by
      rw [p21w_mem_axis_of_zOf he hxzero, hax, smul_smul,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
    refine ⟨f1, f2, s, hf1, hf2, ?_⟩
    have hyu : y - u = f1 • (w1 - u) + f2 • (w2 - u) + s • (v - u) := by
      rw [← hxeq']; abel
    calc y = u + (y - u) := by abel
      _ = u + (f1 • (w1 - u) + f2 • (w2 - u) + s • (v - u)) := by rw [hyu]
      _ = f1 • w1 + f2 • w2 + s • v + (1 - f1 - f2 - s) • u := by
        simp only [smul_sub, sub_smul, one_smul]; abel
  · rintro ⟨c, d, e, hc, hd2, hty⟩
    have hvec : y - u = c • (w1 - u) + d • (w2 - u) + e • (v - u) := by rw [hty]; module
    have hzof : zOf e1 e2 (y - u) = c * zOf e1 e2 (w1 - u) + d * zOf e1 e2 (w2 - u) := by
      rw [hvec, p21w_zOf_add, p21w_zOf_add, p21w_zOf_smul, p21w_zOf_smul, p21w_zOf_smul,
        hax, p21w_axis_zOf e1 e2 e3 he]; simp
    obtain ⟨hb1, hb2⟩ := p21w_cone_to_band hζ1 hζ2 (hθeq.symm ▸ hθ0) (hθeq.symm ▸ hθπ) c d hc hd2
    rw [mul_comm (zOf e1 e2 (w1 - u)) c, mul_comm (zOf e1 e2 (w2 - u)) d, ← hzof] at hb1 hb2
    rw [hθeq] at hb2
    exact ⟨hb1, hb2⟩

theorem pA_uv_ne {X : Set V3} (V : Set V3) (ul : List V3) (hX : X = mcell2 V ul)
    (hn : ¬nullSet X) : elV ul 0 ≠ elV ul 1 := fun heq =>
  hn (hX ▸ p21_mcell2_uv_null V ul heq)

theorem pA_sdiff_inter {X Y Z : Set V3} (h : nullSet (symmDiff X Y)) :
    nullSet (symmDiff (X ∩ Z) (Y ∩ Z)) :=
  measure_mono_null (fun _ hx => by simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢; tauto)
    h

theorem pA_vol_sdiff {X Y : Set V3} (h : nullSet (symmDiff X Y)) :
    volume.real X = volume.real Y := by
  have hle : ∀ {A B : Set V3}, nullSet (symmDiff A B) → volume A ≤ volume B := fun {A B} hAB => by
    calc volume A ≤ volume (B ∪ symmDiff A B) := measure_mono fun z hz => by
          by_cases hB : z ∈ B <;> simp [hB, hz]
      _ ≤ volume B + volume (symmDiff A B) := measure_union_le _ _
      _ = volume B := by rw [hAB, add_zero]
  exact congrArg ENNReal.toReal (le_antisymm (hle h) (hle (symmDiff_comm X Y ▸ h)))

theorem pA_ball_subset_bis_le (u v : V3) (r : ℝ) (hr : 2 * r ≤ dist u v) :
    Metric.ball u r ⊆ bisLe u v := fun x hx => by
  have := dist_triangle u x v; rw [dist_comm u x] at this
  change dist x u ≤ dist x v; linarith [Metric.mem_ball.mp hx]

theorem pA_ball_subset_bis_lt (u v : V3) (r : ℝ) (hr : 2 * r ≤ dist u v) :
    Metric.ball u r ⊆ {y : V3 | dist y u < dist y v} := fun x hx => by
  have := dist_triangle u x v; rw [dist_comm u x] at this
  change dist x u < dist x v; linarith [Metric.mem_ball.mp hx]

theorem pA_radial_of_mcell2 {X : Set V3} (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    radialNorm (hl (truncateSimplex 1 ul)) (elV ul 0)
      (mcell2 V ul ∩ Metric.ball (elV ul 0) (hl (truncateSimplex 1 ul))) := by
  have huv : elV ul 0 ≠ elV ul 1 := pA_uv_ne V ul hX hn
  have hlt := MCELL2_HL_LT_SQRT2 V ul hs hp hb (hX ▸ hn)
  have hpos : 0 < hl (truncateSimplex 1 ul) := BARV_IMP_HL_1_POS_LT V ul hs hp hb
  have hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul :=
    ⟨hlt, p21w_mcell2_hl_ul_ge V ul (hX ▸ hn)⟩
  have hcent : hdV ul = elV ul 0 ∧ hdV ul.tail = elV ul 1 := by
    rcases ul with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> [exact absurd hb.1 (by simp); exact absurd hb.1 (by
      simp); exact ⟨rfl, rfl⟩]
  set h : ℝ := hl (truncateSimplex 1 ul)
  have hapos : 0 < h / Real.sqrt 2 := div_pos hpos (Real.sqrt_pos.mpr (by norm_num))
  have hale : h / Real.sqrt 2 ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr hlt.le
  have hXm : mcell2 V ul = (rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
      ∩ rconeGe (elV ul 1) (elV ul 0) (h / Real.sqrt 2))
      ∩ affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3} := by
    simp only [mcell2, hcond.1, hcond.2, and_self, ↓reduceIte, hcent.1, hcent.2, h]
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb (hX ▸ hn)
  have hw1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (mxi V ul) := fun hc =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ hc)
  have hw2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (omegaListN V ul 3) := fun hc =>
    hncp (p21_collinear3_coplanar4_last _ _ _ _ hc)
  have hd4 : elV ul 0 ≠ elV ul 1 ∧ elV ul 0 ≠ mxi V ul ∧ elV ul 0 ≠ omegaListN V ul 3 ∧
      elV ul 1 ≠ mxi V ul ∧ elV ul 1 ≠ omegaListN V ul 3 ∧ mxi V ul ≠ omegaListN V ul 3 :=
    ⟨huv,
      fun hcc => hw1 ((collinear3_iff_smul huv.symm).mpr ⟨0, by simp [hcc]⟩),
      fun hcc => hw2 ((collinear3_iff_smul huv.symm).mpr ⟨0, by simp [hcc]⟩),
      fun hcc => hw1 ((collinear3_iff_smul huv.symm).mpr ⟨1, by simp [hcc]⟩),
      fun hcc => hw2 ((collinear3_iff_smul huv.symm).mpr ⟨1, by simp [hcc]⟩),
      fun hcc => hncp ⟨elV ul 0, elV ul 1, mxi V ul, by
        rintro z (rfl | rfl | rfl | rfl) <;> [skip; skip; skip; rw [← hcc]] <;>
          exact subset_affineSpan ℝ _ (by simp)⟩⟩
  refine ⟨fun _ hz => hz.2, fun p hp t ht htn => ?_⟩
  obtain ⟨⟨hup1, -⟩, hup3⟩ := hXm ▸ hp.1
  have hc1 : elV ul 0 + t • p ∈ rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2) := by
    simp only [rconeGe, Set.mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left] at hup1 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le, WithLp.ofLp_smul, smul_dotProduct,
      smul_eq_mul]
    nlinarith [ht.le]
  have hball : elV ul 0 + t • p ∈ Metric.ball (elV ul 0) h := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.le]; exact htn
  have hbis : elV ul 0 + t • p ∈ bisLe (elV ul 0) (elV ul 1) := by
    have h4 : h = dist (elV ul 0) (elV ul 1) / 2 := by
      rw [show h = hl [elV ul 0, elV ul 1] from congrArg hl (BARV3_TRUNC1 V ul hb)]
      exact HL_2 _ _
    exact pA_ball_subset_bis_le _ _ h (by linarith) hball
  have hc2 := RCONE_PAIR (elV ul 0) (elV ul 1) (h / Real.sqrt 2) huv hapos hale ⟨hc1, hbis⟩
  have hc3 : elV ul 0 + t • p ∈ affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3} := by
    obtain ⟨c, d, e, hcc, hdd, hty⟩ := (p21w_affGe_2_2_char hd4 _).mp hup3
    have hpvec : p = c • (mxi V ul - elV ul 0) + d • (omegaListN V ul 3 - elV ul 0)
        + e • (elV ul 1 - elV ul 0) := by
      have : elV ul 0 + p = elV ul 0 + (c • (mxi V ul - elV ul 0) + d • (omegaListN V ul 3 - elV ul
        0)
          + e • (elV ul 1 - elV ul 0)) := by
        rw [hty]
        simp only [sub_smul, one_smul, smul_sub]
        abel
      exact add_left_cancel this
    refine (p21w_affGe_2_2_char hd4 _).mpr ⟨t * c, t * d, t * e,
      mul_nonneg ht.le hcc, mul_nonneg ht.le hdd, ?_⟩
    rw [hpvec]; simp only [smul_add, smul_smul, smul_sub, sub_smul, one_smul]; abel
  exact ⟨hXm ▸ ⟨⟨hc1, hc2⟩, hc3⟩, hball⟩

end WedgeClosedForms

end Kepler.Text
end
