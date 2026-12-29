/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Aff
import LeanPool.FPPFluctuations.Gate.Aff.Geometry
import LeanPool.FPPFluctuations.Gate.Side.Arrival
import LeanPool.FPPFluctuations.Gate.Side.Geometry
import LeanPool.FPPFluctuations.Gate.Side.Topology
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.Analysis.Convex.PathConnected

/-! # The gate side with strict type A (§5, lines 577–599) -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

private noncomputable def sidePath (γ : RectifiableCurve (Pt 1)) {x y : Pt 1}
    (h₀ : γ.toFun 0 = x) (h₁ : γ.toFun 1 = y) : Path x y where
  toFun := fun t => γ.toFun t
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp γ.continuousOn
  source' := h₀
  target' := h₁

private theorem side_connector {n h : ℝ} {a p : Pt 1}
    (ha : a ∈ strip n) (hp : p ∈ strip n) (hh : dist a p ≤ h) (s : unitInterval) :
    Path.segment a p s ∈ strip n ∧ dist (Path.segment a p s) p ≤ h := by
  let t : ℝ := s
  change AffineMap.lineMap a p t ∈ strip n ∧ dist (AffineMap.lineMap a p t) p ≤ h
  have he : AffineMap.lineMap a p t = (1 - t) • a + t • p := AffineMap.lineMap_apply_module _ _ _
  rw [he]
  have hl : Pt.lon ((1 - t) • a + t • p) = (1 - t) * Pt.lon a + t * Pt.lon p := rfl
  have ht := sub_nonneg.mpr s.property.2
  refine ⟨?_, ?_⟩
  · change 0 ≤ Pt.lon _ ∧ Pt.lon _ ≤ n
    rw [hl]
    refine ⟨add_nonneg (mul_nonneg ht ha.1) (mul_nonneg s.property.1 hp.1), ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left ha.2 ht
    have h₂ := mul_le_mul_of_nonneg_left hp.2 s.property.1
    change (1 - t) * Pt.lon a ≤ _ at h₁
    change t * Pt.lon p ≤ _ at h₂
    nlinarith only [h₁, h₂]
  · have hs : (1 - t) • a + t • p - p = (1 - t) • (a - p) := by
      have htp : t • p - p = (t - 1) • p := by rw [sub_smul, one_smul]
      rw [smul_sub, add_sub_assoc, htp, show t - 1 = -(1 - t) by ring, neg_smul]
      exact (sub_eq_add_neg _ _).symm
    rw [dist_eq_norm, hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by linarith only [s.property.1] : 1 - t ≤ 1)).trans (by rwa [← dist_eq_norm])

private theorem side_strip_of_dist {n R : ℝ} {p z : Pt 1}
    (h₀ : R ≤ Pt.lon p) (h₁ : R ≤ n - Pt.lon p) (hz : dist z p ≤ R) :
    z ∈ strip n := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((gate_abs_lon_sub_le_dist z p).trans hz)
  exact ⟨by linarith only [hlo, h₀], by linarith only [hhi, h₁]⟩

private theorem gate_side_segment_bounds {m M P ℓ K H c γ yl yr : ℝ}
    (Fr : Frame m M) (o : Pt 1) (θ' : ℝ) (hP : 20 ≤ P) (hℓ₀ : 0 < ℓ)
    (hwℓ : K * Real.sqrt (ℓ * H) ≤ ℓ) (hu : 0 < (P - 2) * ℓ)
    (hw : 0 < K * Real.sqrt (ℓ * H))
    (hface₀ : P * ℓ ≤ Pt.lon o) (hface₁ : P * ℓ ≤ Fr.n - Pt.lon o)
    (hy : -(3 * (K * Real.sqrt (ℓ * H)) / 2) ≤ yl ∧ yr ≤ 3 * (K * Real.sqrt (ℓ * H)) / 2)
    (haff : ∀ z : Pt 1, |xi o θ' z| ≤ (P + 10) * ℓ →
      |eta o θ' z| ≤ 2 * K * Real.sqrt (ℓ * H) →
      |Fr.D c z - Fr.D c o - xi o θ' z| ≤ γ * H) :
    ∀ z ∈ gateSideSegment o θ' ((P - 2) * ℓ) yl yr,
      z ∈ strip Fr.n ∧ dist z o ≤ P * ℓ ∧
        |Fr.D c z - Fr.D c o - (P - 2) * ℓ| ≤ γ * H := by
  intro z hz
  let w := K * Real.sqrt (ℓ * H)
  have hz' := gateSideSegment_apply.mp hz
  have hη : |eta o θ' z| ≤ 3 * w / 2 :=
    abs_le.mpr ⟨hy.1.trans hz'.2.1, hz'.2.2.trans hy.2⟩
  have hd := gate_side_dist_le hP hℓ₀ hwℓ hz'.1 hη
  refine ⟨side_strip_of_dist hface₀ hface₁ hd, hd, ?_⟩
  rw [← hz'.1]
  apply haff z
  · rw [hz'.1, abs_of_pos hu]
    nlinarith only [hℓ₀]
  · rw [mul_assoc]
    change |eta o θ' z| ≤ 2 * w
    linarith only [hη, hw.le]

private theorem gate_side_route_B {m M c ρ : ℝ} (Fr : Frame m M) (hρ : 0 < ρ)
    {y : Pt 1} (hyS : y ∈ strip Fr.n) (hyA : ¬ Fr.IsTypeA c y) :
    ∃ b : RectifiableCurve (Pt 1), b.toFun 0 = pt 0 Fr.b ∧ b.toFun 1 = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, b.toFun t ∈ strip Fr.n) ∧
      curveCost Fr b + c ≤ Fr.D c y + ρ := by
  have hsource : pt 0 Fr.b ∈ strip Fr.n :=
    pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.b
  obtain ⟨b, hb₀, hb₁, hbS, hb⟩ := exists_curve_le Fr hsource hyS hρ
  refine ⟨b, hb₀, hb₁, hbS, ?_⟩
  have hval : Fr.D c y = Fr.B y + c := min_eq_right (not_lt.mp hyA)
  change curveCost Fr b ≤ Fr.B y + ρ at hb
  linarith only [hval, hb]

private theorem gate_side_prefix_bound {m M h c γ H ρ : ℝ} (Fr : Frame m M)
    {o a : Pt 1} (hoS : o ∈ strip Fr.n) (haS : a ∈ strip Fr.n) (had : dist a o ≤ h)
    (haA : Fr.IsTypeA c a) {α : RectifiableCurve (Pt 1)}
    (ha0 : α.toFun 0 = pt 0 Fr.a) (ha1 : α.toFun 1 = a)
    (haStrip : ∀ t ∈ Icc (0 : ℝ) 1, α.toFun t ∈ strip Fr.n)
    (haCost : curveCost Fr α ≤ Fr.A a + ρ) (hρ1 : ρ ≤ 1)
    (hh : 1 ≤ h) (hcost : (2 * M + 3) * h ≤ γ * H) :
    ∀ s : unitInterval, Fr.D c ((sidePath α ha0 ha1).trans (Path.segment a o) s) ≤
      Fr.D c o + γ * H := by
  intro s
  let pre := (sidePath α ha0 ha1).trans (Path.segment a o)
  let r := Fr.D c o
  have hM := Fr.bounds.upper_pos
  have hra : Fr.A a ≤ r + M * h := by
    have haD : Fr.D c a = Fr.A a := min_eq_left haA.le
    have hd := (stripDist_le_mul_dist Fr.bounds hoS haS).trans
      (mul_le_mul_of_nonneg_left ((dist_comm o a).le.trans had) hM.le)
    have hd' := Fr.D_le_add c haS hoS
    rw [haD] at hd'
    change Fr.d o a ≤ M * h at hd
    linarith only [hd, hd']
  have hMh : M * h + 1 ≤ γ * H := by
    nlinarith only [hcost, hh, mul_nonneg hM.le (zero_le_one.trans hh)]
  have hs : pre s ∈ range (sidePath α ha0 ha1) ∪ range (Path.segment a o) := by
    rw [← Path.trans_range]
    exact mem_range_self _
  rcases hs with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [← hv]
    have h := (gate_side_A_prefix (c := c) α ha0 haStrip (by rwa [ha1]) v.property).2
    rw [ha1] at h
    change Fr.D c (α.toFun v) ≤ r + γ * H
    linarith only [h, hra, hρ1, hMh]
  · rw [← hv]
    obtain ⟨hvS, hvd⟩ := side_connector haS hoS had v
    have hd := (stripDist_le_mul_dist Fr.bounds hoS hvS).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans hvd) hM.le)
    have hd' := Fr.D_le_add c hvS hoS
    change Fr.d o (Path.segment a o v) ≤ _ at hd
    linarith only [hd, hd', hMh]

private theorem side_at_scales_part1 {m M h ℓ H c Λ δ θ K P γ : ℝ} (Fr : Frame m M) (p : ℤ × ℤ)
    (hK : 0 < K) (hP : 20 ≤ P) (hΛ : P + 3 ≤ Λ) (hℓ : 1 ≤ ℓ) (hΛℓ : Λ ≤ ℓ) (hH : 0 < H)
    (hHℓ : H ≤ ℓ) (hh : 1 ≤ h) (hcost : (2 * M + 3) * h ≤ γ * H) (hγ : γ ≤ 1)
    (hγK : γ ≤ K ^ 2 / (1000 * P)) (hδ : δ ≤ γ) (hτ : 2 + 3 * δ * H ≤ K ^ 2 * H / (16 * Λ))
    (hδ₀ : 0 ≤ δ) (hwℓ : K * √(ℓ * H) ≤ ℓ) (hface₀ : P * ℓ ≤ Pt.lon (label p))
    (hface₁ : P * ℓ ≤ Fr.n - Pt.lon (label p)) (hp : Fr.IsContact h c p)
    (hreg : Regular Fr (label p) Λ ℓ δ H) (hdir : IsTailDir Fr (label p) Λ ℓ θ)
    (haff : ∀ (x : Pt 1), |xi (label p) θ x| ≤ (P + 10) * ℓ → |eta (label p) θ x| ≤ 2 * K * √(ℓ *
        H) → |Fr.D c x - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H) (yl : Pt 1)
    (hyl : yl ∈ offsetSeg (label p) θ (-1) K P ℓ H) (hylA : ¬Fr.IsTypeA c yl) (yr : Pt 1)
    (hyr : yr ∈ offsetSeg (label p) θ 1 K P ℓ H) (hyrA : ¬Fr.IsTypeA c yr) :
    let o : Pt 1 := label p
    let w : ℝ := K * √(ℓ * H)
    let u : ℝ := (P - 2) * ℓ
    let E : ℝ := Λ * ℓ
    let _r : ℝ := Fr.D c o
    ∀ (_hℓ₀ : 0 < ℓ) (_hP₀ : 0 < P) (_hΛ₀ : 0 < Λ) (_hE : 0 < E) (_hEgap : u + 5 * ℓ ≤ E)
      (_hu : 0 < u) (_hw : 0 < w) (_hw2 : w ^ 2 = K ^ 2 * (ℓ * H)) (_hylξ : xi o θ yl = u),
    False := by
  intro o w u E r hℓ₀ hP₀ hΛ₀ hE hEgap hu hw hw2 hylξ
  have hyrξ : xi o θ yr = u := hyr.1
  have hylη : -(3 * w / 2) ≤ eta o θ yl ∧ eta o θ yl ≤ -(w / 2) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hyl.2
    exact ⟨by linarith only [hl, hw.le], by linarith only [hr, hw.le]⟩
  have hyrη : w / 2 ≤ eta o θ yr ∧ eta o θ yr ≤ 3 * w / 2 := by
    obtain ⟨hl, hr⟩ := abs_le.mp hyr.2
    exact ⟨by linarith only [hl, hw.le], by linarith only [hr, hw.le]⟩
  let S := gateSideSegment o θ u (eta o θ yl) (eta o θ yr)
  have hseg := gate_side_segment_bounds Fr o θ hP hℓ₀ hwℓ hu hw hface₀ hface₁
    ⟨hylη.1, hyrη.2⟩ haff
  have hy : eta o θ yl < eta o θ yr := by linarith only [hylη.2, hyrη.1, hw]
  have hylS : yl ∈ S := ⟨hylξ, le_rfl, hy.le⟩
  have hyrS : yr ∈ S := ⟨hyrξ, hy.le, le_rfl⟩
  have hM := Fr.bounds.upper_pos
  obtain ⟨a, haS, had, haA⟩ := hp.2.2.1
  -- Use the witness margin for both prefixes and cap the tolerance for the time estimates.
  let μ := Fr.B a + c - Fr.A a
  let ρ := min 1 (μ / 3)
  have hμ : 0 < μ := sub_pos.mpr haA
  have hρ : 0 < ρ := lt_min zero_lt_one (by linarith only [hμ])
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρμ : ρ ≤ μ / 3 := min_le_right _ _
  have hsource (z : ℝ) : pt 0 z ∈ strip Fr.n :=
    pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) z
  obtain ⟨α, ha0, ha1, haStrip, haCost⟩ := exists_curve_le Fr (hsource Fr.a) haS hρ
  have hB (y : Pt 1) (hyS : y ∈ S) (hyA : ¬ Fr.IsTypeA c y) :=
    gate_side_route_B Fr hρ (hseg y hyS).1 hyA
  obtain ⟨bl, hbl₀, hbl₁, hblS, hblcost⟩ := hB yl hylS hylA
  obtain ⟨br, hbr₀, hbr₁, hbrS, hbrcost⟩ := hB yr hyrS hyrA
  obtain ⟨_, tail, t, ht, htI, htE, hfirst, htDir⟩ := hdir
  let pre := (sidePath α ha0 ha1).trans (Path.segment a o)
  let tailPath := sidePath tail ht.1 rfl
  let β := (sidePath bl hbl₀ hbl₁).symm.trans (sidePath br hbr₀ hbr₁)
  have hβ : range β = range (sidePath bl hbl₀ hbl₁) ∪ range (sidePath br hbr₀ hbr₁) := by
    dsimp only [β]
    rw [Path.trans_range, Path.symm_range]
  have hradi : P * ℓ ≤ 2 * Λ * ℓ := by
    dsimp [E] at hE
    nlinarith only [mul_le_mul_of_nonneg_right hΛ hℓ₀.le, hE, hℓ₀]
  have hdOff (y : Pt 1) (hyS : y ∈ S) (hyη : w / 2 ≤ |eta o θ y|) :
      u + (K ^ 2 / (8 * P)) * H - δ * H ≤ Fr.d o y := by
    have hdist := gate_side_dist_lower hP hℓ₀ hw.le (gateSideSegment_apply.mp hyS).1
      hyη (hseg y hyS).2.1
    have heq : w ^ 2 / (8 * (P * ℓ)) = (K ^ 2 / (8 * P)) * H := by
      rw [hw2]
      field_simp
    rw [heq] at hdist
    have hd := (abs_le.mp (hreg o (mem_closedBall_self (by linarith only [hE] : 0 ≤ 2 * Λ * ℓ))
      y (mem_closedBall.mpr ((hseg y hyS).2.1.trans hradi)))).1
    rw [dist_comm o] at hd
    linarith only [hd, hdist]
  have hpreD := gate_side_prefix_bound Fr hp.1 haS had haA ha0 ha1 haStrip haCost hρ1 hh hcost
  have hdis (y : Pt 1) (hyS : y ∈ S) (hyη : w / 2 ≤ |eta o θ y|)
      (b : RectifiableCurve (Pt 1)) (hb₀ : b.toFun 0 = pt 0 Fr.b) (hb₁ : b.toFun 1 = y)
      (hbS : ∀ t ∈ Icc (0 : ℝ) 1, b.toFun t ∈ strip Fr.n)
      (hbCost : curveCost Fr b + c ≤ Fr.D c y + ρ) :
      Disjoint (range pre ∪ range tailPath) (range (sidePath b hb₀ hb₁)) := by
    refine disjoint_left.mpr ?_
    rintro z hz ⟨v, hv⟩
    change b.toFun v = z at hv
    have hb := gate_side_B_route b hb₀ hbS (by rwa [hb₁]) v.property
    rw [hb₁, hv] at hb
    have hzS : z ∈ strip Fr.n := hv ▸ hbS v v.property
    -- An intersection on the connector or tail would exceed the affine arrival bound at y.
    have hsep : r + Fr.d o z - ((2 * M + 1) * h + 1) ≤ Fr.D c z → False := by
      intro hz'
      have htri := stripDist_triangle Fr.bounds hp.1 hzS (hseg y hyS).1
      change Fr.d o y ≤ Fr.d o z + Fr.d z y at htri
      have hoff := hdOff y hyS hyη
      have htop := (abs_le.mp (hseg y hyS).2.2).2
      have hD : Fr.D c z ≤ Fr.B z + c := min_le_right _ _
      have hsmall := mul_le_mul_of_nonneg_right hγK hH.le
      have hsmall' := mul_le_mul_of_nonneg_right hδ hH.le
      have hratio : 3 * (K ^ 2 / (1000 * P) * H) < (K ^ 2 / (8 * P)) * H := by
        have hpos : 0 < K ^ 2 / P * H := mul_pos (div_pos (sq_pos_of_pos hK) hP₀) hH
        linarith only [hpos, show K ^ 2 / (1000 * P) * H = (K ^ 2 / P * H) / 1000 by ring,
          show K ^ 2 / (8 * P) * H = (K ^ 2 / P * H) / 8 by ring]
      linarith only [hb, hz', htri, hoff, htop, hD, hcost, hh, hρ1, hsmall, hsmall', hratio]
    rcases hz with hpz | ⟨s, hs⟩
    · have hpre : pre = (sidePath α ha0 ha1).trans (Path.segment a o) := rfl
      rw [hpre, Path.trans_range] at hpz
      rcases hpz with ⟨s, hs⟩ | ⟨s, hs⟩
      · change α.toFun s = z at hs
        have hmargin := (gate_side_A_prefix (c := c) α ha0 haStrip (by rwa [ha1]) s.property).1
        rw [ha1, hs] at hmargin
        have hA := A_le_A_add_d Fr (hseg y hyS).1 hzS
        have hD : Fr.D c y ≤ Fr.A y := min_le_left _ _
        dsimp [μ] at hρμ
        dsimp [μ] at hμ
        linarith only [hmargin, hb, hA, hD, hρμ, hμ]
      · obtain ⟨_, hdist⟩ := side_connector haS hp.1 had s
        rw [hs] at hdist
        have hd₀ := (stripDist_le_mul_dist Fr.bounds hp.1 hzS).trans
          (mul_le_mul_of_nonneg_left ((dist_comm o z).le.trans hdist) hM.le)
        have hd₁ := (stripDist_le_mul_dist Fr.bounds hzS hp.1).trans
          (mul_le_mul_of_nonneg_left hdist hM.le)
        have hD := Fr.D_le_add c hp.1 hzS
        change Fr.d o z ≤ _ at hd₀
        change Fr.d z o ≤ _ at hd₁
        exact hsep (by nlinarith only [hD, hd₀, hd₁, hh])
    · change tail.toFun s = z at hs
      have hD := gate_side_tail_lower hp tail ht s.property
      have hd := gate_side_tail_dist tail ht s.property
      rw [hs] at hD hd
      exact hsep (by nlinarith only [hD, hd, mul_nonneg hM.le (zero_le_one.trans hh)])
  have haxis := gate_axis_dist_le_one hℓ₀ hΛ₀ hΛℓ htDir
  have hright : u < xi o θ (tail.toFun t) := by
    have he := (abs_le.mp ((gate_side_abs_xi_sub_le o θ (gatePt o θ E 0) (tail.toFun t)).trans
      haxis)).2
    rw [xi_gatePt] at he
    linarith only [he, hEgap, hℓ]
  -- The initial tail stays between the two transverse endpoints.
  have hmid (s : unitInterval) (hst : (s : ℝ) ≤ t) : |eta o θ (tail.toFun s)| < w / 4 := by
    let τ := 2 + 3 * δ * H
    have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
    have hτE : τ ≤ E := by
      have he := mul_le_mul_of_nonneg_right (hδ.trans hγ) hH.le
      dsimp [τ]
      linarith only [he, hHℓ, hℓ, hu, hEgap]
    have hexcess := gate_side_tail_excess tail ht hreg hE.le htI htE hfirst s.property.1 hst
    have hchord := dist_triangle (tail.toFun s) (tail.toFun t) (gatePt o θ E 0)
    rw [dist_comm (tail.toFun t) (gatePt o θ E 0)] at hchord
    have hs := gate_side_transverse_sq hE hτ₀ hτE
      (show dist (tail.toFun s) o + dist (tail.toFun s) (gatePt o θ E 0) ≤ E + τ by
        dsimp [τ, E]
        linarith only [hexcess, hchord, haxis])
    have hτ' : 16 * Λ * τ ≤ K ^ 2 * H := by
      have hh' := (le_div_iff₀ (show 0 < 16 * Λ by positivity)).mp hτ
      simpa only [mul_comm (16 * Λ)] using hh'
    have hmul := mul_le_mul_of_nonneg_right hτ' hℓ₀.le
    rw [← abs_of_nonneg (by positivity : 0 ≤ w / 4)]
    apply sq_lt_sq.mp
    dsimp [E] at hs
    nlinarith only [hs, hmul, hw2, sq_pos_of_pos hw]
  have hafter (s : unitInterval) (hs : t ≤ (s : ℝ)) : tailPath s ∉ S := by
    intro hz
    have hD := gate_side_tail_lower hp tail ht s.property
    have hd := gate_side_tail_dist tail ht htI
    have hmono := arcCost_mono Fr tail hs
    have hd' := (abs_le.mp (hreg o (mem_closedBall_self (by linarith only [hE] : 0 ≤ 2 * Λ * ℓ))
      (tail.toFun t) (mem_closedBall.mpr (by rw [htE]; linarith only [hE])))).1
    rw [dist_comm o, htE] at hd'
    have hu' := (abs_le.mp (hseg _ hz).2.2).2
    change Fr.D c (tail.toFun s) - r - u ≤ γ * H at hu'
    have hleγ := mul_le_mul_of_nonneg_right hγ hH.le
    have hleδ := mul_le_mul_of_nonneg_right (hδ.trans hγ) hH.le
    have hhγ : h + 1 ≤ γ * H := by
      nlinarith only [hcost, hh, mul_nonneg hM.le (zero_le_one.trans hh)]
    linarith only [hD, hd, hmono, hd', hu', hleγ, hleδ, hhγ, hEgap, hHℓ, hℓ]
  refine gate_side_crossing pre tailPath β ⟨t, htI⟩ (gate_lon_pt _ _) ht.2.1
    ?_ hylξ hyrξ hy ?_ (by simpa only [xi_self] using hu) hright ?_ ?_ ?_ hafter
  · rw [hβ]
    rintro z (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact hblS s s.property
    · exact hbrS s s.property
  · rw [hβ]
    apply disjoint_union_right.mpr
    refine ⟨hdis yl hylS ?_ bl hbl₀ hbl₁ hblS hblcost,
      hdis yr hyrS ?_ br hbr₀ hbr₁ hbrS hbrcost⟩
    · rw [abs_of_neg (by linarith only [hylη.2, hw])]
      linarith only [hylη.2]
    · exact hyrη.1.trans (le_abs_self _)
  · intro s hs _
    have hb := abs_lt.mp (hmid s hs)
    change eta o θ yl < eta o θ (tail.toFun s) ∧ eta o θ (tail.toFun s) < eta o θ yr
    exact ⟨by linarith only [hb.1, hylη.2, hw], by linarith only [hb.2, hyrη.1, hw]⟩
  · exact fun z hz => (hseg z hz).1
  · refine disjoint_left.mpr ?_
    rintro z ⟨s, rfl⟩ hz
    have hb := (abs_le.mp (hseg _ hz).2.2).1
    have hγH := mul_le_mul_of_nonneg_right hγ hH.le
    have hu' : 18 * ℓ ≤ u := by
      dsimp [u]
      nlinarith only [mul_le_mul_of_nonneg_right hP hℓ₀.le]
    linarith only [hb, hpreD s, hγH, hHℓ, hu', hℓ]

private theorem side_at_scales {m M h ℓ H c Λ δ θ K P γ : ℝ}
    (Fr : Frame m M) (p : ℤ × ℤ)
    (hK : 0 < K) (hP : 20 ≤ P) (hΛ : P + 3 ≤ Λ)
    (hℓ : 1 ≤ ℓ) (hΛℓ : Λ ≤ ℓ) (hH : 0 < H) (hHℓ : H ≤ ℓ)
    (hh : 1 ≤ h) (hcost : (2 * M + 3) * h ≤ γ * H)
    (hγ : γ ≤ 1) (hγK : γ ≤ K ^ 2 / (1000 * P)) (hδ : δ ≤ γ)
    (hτ : 2 + 3 * δ * H ≤ K ^ 2 * H / (16 * Λ)) (hδ₀ : 0 ≤ δ)
    (hwℓ : K * Real.sqrt (ℓ * H) ≤ ℓ)
    (hface₀ : P * ℓ ≤ Pt.lon (label p)) (hface₁ : P * ℓ ≤ Fr.n - Pt.lon (label p))
    (hp : Fr.IsContact h c p) (hreg : Regular Fr (label p) Λ ℓ δ H)
    (hdir : IsTailDir Fr (label p) Λ ℓ θ)
    (haff : ∀ x : Pt 1, |xi (label p) θ x| ≤ (P + 10) * ℓ →
      |eta (label p) θ x| ≤ 2 * K * Real.sqrt (ℓ * H) →
      |Fr.D c x - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H) :
    ∃ σ ∈ ({-1, 1} : Finset ℝ), ∀ y ∈ offsetSeg (label p) θ σ K P ℓ H, Fr.IsTypeA c y := by
  classical
  by_contra! hbad
  obtain ⟨yl, hyl, hylA⟩ := hbad (-1) (Finset.mem_insert_self _ _)
  obtain ⟨yr, hyr, hyrA⟩ := hbad 1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let o := label p
  let w := K * Real.sqrt (ℓ * H)
  let u := (P - 2) * ℓ
  let E := Λ * ℓ
  let r := Fr.D c o
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hP₀ : 0 < P := by linarith only [hP]
  have hΛ₀ : 0 < Λ := by linarith only [hP, hΛ]
  have hE : 0 < E := mul_pos hΛ₀ hℓ₀
  have hEgap : u + 5 * ℓ ≤ E := by
    dsimp [E, u]
    nlinarith only [mul_le_mul_of_nonneg_right hΛ hℓ₀.le]
  have hu : 0 < u := mul_pos (by linarith only [hP]) hℓ₀
  have hw : 0 < w := mul_pos hK (Real.sqrt_pos.2 (mul_pos hℓ₀ hH))
  have hw2 : w ^ 2 = K ^ 2 * (ℓ * H) := by
    dsimp [w]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hℓ₀.le hH.le)]
  have hylξ : xi o θ yl = u := hyl.1
  exact side_at_scales_part1 Fr p hK hP hΛ hℓ hΛℓ hH hHℓ hh hcost hγ hγK hδ hτ hδ₀ hwℓ hface₀
    hface₁ hp hreg hdir haff yl hyl hylA yr hyr hyrA hℓ₀ hP₀ hΛ₀ hE hEgap hu hw hw2 hylξ

/-- l.584–599: in the coordinates of a tail direction, one of the two offset segments is strictly
of type `A` in the old field. `K, P` are arbitrary (`K > 0`, `P ≥ 20`); `Λ` is large after them,
`δ` small after `Λ`, and the abstract "h large" (`ε`) comes last (R3-01). -/
theorem side_of_regular (m M : ℝ) : ∀ K P : ℝ, 0 < K → 20 ≤ P →
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      ∃ σ ∈ ({-1, 1} : Finset ℝ), ∀ y ∈ offsetSeg (label p) θ σ K P ℓ H, Fr.IsTypeA c y := by
  intro K P hK hP
  have hP₀ : 0 < P := by linarith only [hP]
  let γ := min 1 (K ^ 2 / (1000 * P))
  have hγ : 0 < γ := lt_min zero_lt_one (by positivity)
  obtain ⟨Λa, hΛa⟩ := aff_box_of_regular m M K P γ hK hP hγ
  refine ⟨max Λa (P + 3), fun Λ hΛ => ?_⟩
  have hΛP := (le_max_right Λa (P + 3)).trans hΛ
  have hΛ₀ : 0 < Λ := by linarith only [hΛP, hP]
  obtain ⟨δa, hδa, ha⟩ := hΛa Λ ((le_max_left Λa (P + 3)).trans hΛ)
  let d := K ^ 2 / (1000 * Λ)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨min δa (min γ d), lt_min hδa (lt_min hγ hd), fun δ hδ => ?_⟩
  have hδa' : δ ∈ Ioc (0 : ℝ) δa := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδγ : δ ≤ γ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ ≤ d := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨εa, hεa, haff⟩ := ha δ hδa'
  let Q := 1 + Λ + K ^ 2
  let C := 2 * max M 1 + 3
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hC : 0 < C := by dsimp [C]; linarith only [le_max_right M 1]
  refine ⟨min εa (min (1 / Q) (min (γ / C) d)),
    lt_min hεa (lt_min (by positivity) (lt_min (div_pos hγ hC) hd)), ?_⟩
  intro ε hε Fr h ℓ H c p θ hh hhH hHℓ hface₀ hface₁ hp hreg hdir
  have hεQ : ε * Q ≤ 1 :=
    (le_div_iff₀ hQ).mp (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεC : ε * C ≤ γ :=
    (le_div_iff₀ hC).mp (hε.2.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : ε ≤ d := hε.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hmul {x : ℝ} (hx : x ≤ Q) : ε * x ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx hε.1.le).trans hεQ
  have hε₁ : ε ≤ 1 := by simpa only [mul_one] using hmul (show 1 ≤ Q by
    dsimp [Q]; linarith only [hΛ₀, sq_nonneg K])
  have hεΛ := hmul (show Λ ≤ Q by dsimp [Q]; linarith only [sq_nonneg K])
  have hεK := hmul (show K ^ 2 ≤ Q by dsimp [Q]; linarith only [hΛ₀])
  have hεP := hmul (show P ≤ Q by dsimp [Q]; linarith only [hΛP, sq_nonneg K])
  have hH : 0 < H := pos_of_mul_pos_right (zero_lt_one.trans_le (hh.trans hhH)) hε.1.le
  have hℓ : 0 < ℓ := pos_of_mul_pos_right (hH.trans_le hHℓ) hε.1.le
  have hHℓ' := hHℓ.trans ((mul_le_mul_of_nonneg_right hε₁ hℓ.le).trans_eq (one_mul _))
  have hhH' := hhH.trans ((mul_le_mul_of_nonneg_right hε₁ hH.le).trans_eq (one_mul _))
  have hℓ₁ : 1 ≤ ℓ := hh.trans (hhH'.trans hHℓ')
  have hΛℓ : Λ ≤ ℓ := le_of_mul_le_mul_left ((hεΛ.trans (hh.trans hhH)).trans
    (mul_le_mul_of_nonneg_left hHℓ' hε.1.le)) hε.1
  have hface (x : ℝ) (hx : ℓ ≤ ε * x) : P * ℓ ≤ x := by
    have hx₀ := pos_of_mul_pos_right (hℓ.trans_le hx) hε.1.le
    have hp := mul_le_mul_of_nonneg_left hx hP₀.le
    have hεPx := mul_le_mul_of_nonneg_right hεP hx₀.le
    nlinarith only [hp, hεPx]
  have hC₀ : 2 * M + 3 ≤ C := by dsimp [C]; linarith only [le_max_left M 1]
  have hcost : (2 * M + 3) * h ≤ γ * H := by
    calc
      _ ≤ C * h := mul_le_mul_of_nonneg_right hC₀ (zero_le_one.trans hh)
      _ ≤ C * (ε * H) := mul_le_mul_of_nonneg_left hhH hC.le
      _ = (ε * C) * H := by ring
      _ ≤ γ * H := mul_le_mul_of_nonneg_right hεC hH.le
  have hτ : 2 + 3 * δ * H ≤ K ^ 2 * H / (16 * Λ) := by
    have h₁ := mul_le_mul_of_nonneg_right hδd hH.le
    have h₂ := mul_le_mul_of_nonneg_right hεd hH.le
    have h₃ : d * H ≤ K ^ 2 * H / (16 * Λ) / 5 := by
      dsimp [d]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
      apply (le_div_iff₀ (by positivity : 0 < 16 * Λ)).mpr
      have hd' : K ^ 2 / (1000 * Λ) * Λ = K ^ 2 / 1000 := by field_simp
      rw [show (K ^ 2 / (1000 * Λ) * H) * 5 * (16 * Λ) =
        80 * (K ^ 2 / (1000 * Λ) * Λ) * H by ring, hd']
      nlinarith only [mul_nonneg (sq_nonneg K) hH.le]
    linarith only [h₁, h₂, h₃, hh.trans hhH]
  have hw : K * Real.sqrt (ℓ * H) ≤ ℓ := by
    apply (pow_le_pow_iff_left₀ (by positivity) hℓ.le two_ne_zero).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hℓ.le hH.le)]
    have hh' := mul_le_mul_of_nonneg_left hHℓ (sq_nonneg K)
    have hε' := mul_le_mul_of_nonneg_right hεK hℓ.le
    have hf : K ^ 2 * H ≤ ℓ := by nlinarith only [hh', hε']
    nlinarith only [mul_le_mul_of_nonneg_left hf hℓ.le]
  have hεa' : ε ∈ Ioc (0 : ℝ) εa := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  exact side_at_scales Fr p hK hP hΛP hℓ₁ hΛℓ hH hHℓ' hh hcost
    (min_le_left _ _) (min_le_right _ _) hδγ hτ hδ.1.le hw (hface _ hface₀) (hface _ hface₁)
    hp hreg hdir (fun x hx hy =>
      (haff ε hεa' Fr h ℓ H c p θ hh hhH hHℓ hface₀ hface₁ hp hreg hdir x hx hy).2.2.1)

end FPPFluctuations.Gate
