/-
Copyright (c) 2026 Dean Cureton and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dean Cureton, The Moving Sofa contributors
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.Development005
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Join

/-!
# Bounds from supporting lines and cut arcs
-/

public section

noncomputable section

namespace MovingSofa.CapArcBounds

section

theorem isBounded_of_oblique_bounds (s : Set Point) (a c d A B : ℝ)
    (hc : 0 < c) (hd : 0 < d)
    (hy : ∀ p ∈ s, a ≤ p 1 ∧ p 1 ≤ a + 1)
    (hx : ∀ p ∈ s, c * p 0 + d * p 1 ≤ A ∧ -d * p 0 + c * p 1 ≤ B) :
    Bornology.IsBounded s := by
  let l := (c * a - B) / d
  let u := (A - d * a) / c
  let M := |l| + |u|
  let N := |a| + |a + 1|
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨M + N, ?_⟩
  intro p hp
  obtain ⟨hy0, hy1⟩ := hy p hp
  obtain ⟨hx0, hx1⟩ := hx p hp
  have hl : l ≤ p 0 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [hx1, hc, hy0]
  have hu : p 0 ≤ u := by
    apply (le_div_iff₀ hc).2
    nlinarith only [hx0, hd, hy0]
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hN : 0 ≤ N := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hxabs : |p 0| ≤ M := by
    apply abs_le.mpr
    dsimp [M]
    constructor <;> linarith [neg_abs_le l, le_abs_self u, abs_nonneg l, abs_nonneg u]
  have hyabs : |p 1| ≤ N := by
    apply abs_le.mpr
    dsimp [N]
    constructor <;> linarith [neg_abs_le a, le_abs_self (a + 1),
      abs_nonneg a, abs_nonneg (a + 1)]
  have hx2 := pow_le_pow_left₀ (abs_nonneg (p 0)) hxabs 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg (p 1)) hyabs 2
  have hnorm := EuclideanSpace.norm_sq_eq p
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hnorm hx2 hy2
  nlinarith only [hnorm, hx2, hy2, hM, hN, mul_nonneg hM hN, norm_nonneg p]

theorem CapSpace.mem_interior_of_mem_not_upperBoundary {ω : ℝ}
    (K : CapSpace ω) {p : Point} (hpK : p ∈ (K.val : Set Point))
    (hpδ : p ∉ ⋃ t ∈ Set.Icc 0 (ω + Real.pi / 2),
      exposedEdge K.val (t : Real.Angle)) :
    (⟨p, K.subset_capFan hpK⟩ : capFan ω) ∈
      interior {q : capFan ω | (q : Point) ∈ (K.val : Set Point)} := by
  let I := Set.Icc 0 (ω + Real.pi / 2)
  let gap : ℝ → ℝ := fun t ↦
    supportValue K.val (t : Real.Angle) - inner ℝ p (normalVector (t : Real.Angle))
  have hgap_cont : Continuous gap := (continuous_supportValue_real K.val).sub
    (continuous_const.inner continuous_normalVector_real)
  have hgap_pos : ∀ t ∈ I, 0 < gap t := by
    intro t ht
    have hle := inner_le_supportValue K.val hpK (t : Real.Angle)
    have hne : inner ℝ p (normalVector (t : Real.Angle)) ≠
        supportValue K.val (t : Real.Angle) := by
      intro heq
      apply hpδ
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht,
        ⟨hpK, by simpa [supportingLineHalfPlane, normalLine]⟩⟩⟩
    dsimp [gap]
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hIne : I.Nonempty := ⟨0, by
    change 0 ∈ Set.Icc 0 (ω + Real.pi / 2)
    exact ⟨le_rfl, by linarith only [K.property.1, Real.pi_pos]⟩⟩
  have hIcompact : IsCompact I := by
    dsimp [I]
    exact isCompact_Icc
  obtain ⟨m, hm, hmle⟩ := IsCompact.exists_pos_forall_le hIcompact hIne
    hgap_cont.continuousOn hgap_pos
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ (half_pos hm)) ?_
  intro q hq
  change (q : Point) ∈ (K.val : Set Point)
  apply K.mem_of_mem_capFan_of_lt_supportValue q.property
  intro t ht
  have hdist : ‖(q : Point) - p‖ < m / 2 := by
    change dist (q : Point) p < m / 2 at hq
    simpa [dist_eq_norm] using hq
  have hnorm := norm_normalVector_real t
  have hinner : inner ℝ ((q : Point) - p) (normalVector (t : Real.Angle)) < m / 2 := by
    calc
      inner ℝ ((q : Point) - p) (normalVector (t : Real.Angle))
          ≤ ‖(q : Point) - p‖ * ‖normalVector (t : Real.Angle)‖ := real_inner_le_norm _ _
      _ < m / 2 := by simpa [hnorm] using hdist
  have := hmle t ht
  dsimp [gap] at this
  rw [inner_sub_left] at hinner
  linarith only [hm, hinner, this]

theorem CapSpace.mem_frontier_of_mem_upperBoundary {ω : ℝ}
    (K : CapSpace ω) {p : Point}
    (hp : p ∈ ⋃ t ∈ Set.Icc 0 (ω + Real.pi / 2), exposedEdge K.val (t : Real.Angle)) :
    ∃ z : capFan ω, (z : Point) = p ∧
      z ∈ frontier {q : capFan ω | (q : Point) ∈ (K.val : Set Point)} := by
  obtain ⟨t, hp⟩ := Set.mem_iUnion.mp hp
  obtain ⟨htI, hpedge⟩ := Set.mem_iUnion.mp hp
  let z : capFan ω := ⟨p, K.subset_capFan hpedge.1⟩
  have hzK : z ∈ {q : capFan ω | (q : Point) ∈ (K.val : Set Point)} := hpedge.1
  refine ⟨z, rfl, (mem_frontier_iff_notMem_interior hzK).2 ?_⟩
  intro hzint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzint
  let e := ε / 2
  have he : 0 < e := half_pos hε
  let q : Point := p + e • normalVector (t : Real.Angle)
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi htI.1
    (htI.2.trans (by linarith only [K.property.2.1, Real.pi_pos]))
  have hcos : 0 ≤ Real.cos (t - ω) := Real.cos_nonneg_of_mem_Icc ⟨by
    linarith only [htI.1, K.property.2.1, Real.pi_pos], by linarith only [htI.2]⟩
  have hqfan : q ∈ capFan ω := by
    constructor
    · change 0 ≤ inner ℝ q (normalVector (ω : Real.Angle))
      dsimp [q]
      rw [inner_add_left, inner_smul_left, inner_normalVector_normalVector]
      have hpω := (K.subset_capFan hpedge.1).1
      change 0 ≤ inner ℝ p (normalVector (ω : Real.Angle)) at hpω
      simp at *
      nlinarith only [hpω, he, hcos]
    · change 0 ≤ inner ℝ q (normalVector ((Real.pi / 2 : ℝ) : Real.Angle))
      dsimp [q]
      rw [inner_add_left, inner_smul_left, inner_normalVector_normalVector]
      have hpT := (K.subset_capFan hpedge.1).2
      change 0 ≤ inner ℝ p (normalVector ((Real.pi / 2 : ℝ) : Real.Angle)) at hpT
      rw [Real.cos_sub]
      simp
      nlinarith only [hpT, he, hsin]
  have hqball : (⟨q, hqfan⟩ : capFan ω) ∈ Metric.ball z ε := by
    change dist q p < ε
    simp only [q, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normalVector_real,
      mul_one]
    rw [Real.norm_eq_abs, abs_of_pos he]
    dsimp [e]
    linarith only [hε]
  have hqK := interior_subset (hball hqball)
  change q ∈ (K.val : Set Point) at hqK
  have hqle := inner_le_supportValue K.val hqK (t : Real.Angle)
  have hpedge_eq := hpedge.2
  change inner ℝ p (normalVector (t : Real.Angle)) = supportValue K.val (t : Real.Angle)
    at hpedge_eq
  dsimp [q] at hqle
  rw [inner_add_left, inner_smul_left, inner_normalVector_self, hpedge_eq] at hqle
  simp at hqle
  nlinarith only [he, hqle]

end

section

open Filter
open scoped Topology unitInterval

theorem intersection_tangent_bounds_right (K : ConvexBody Point) (t δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) {q : Point}
    (hq : q ∈ exposedEdge K ((t + δ : ℝ) : Real.Angle)) :
    inner ℝ (edgeVertices K (t : Real.Angle)).1 (tangentVector (t : Real.Angle)) ≤
        (supportValue K ((t + δ : ℝ) : Real.Angle) -
          supportValue K (t : Real.Angle) * Real.cos δ) / Real.sin δ ∧
      (supportValue K ((t + δ : ℝ) : Real.Angle) -
          supportValue K (t : Real.Angle) * Real.cos δ) / Real.sin δ ≤
        inner ℝ q (tangentVector (t : Real.Angle)) := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ.1
    (by linarith only [hδ.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos δ := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hδ.1, Real.pi_pos], hδ.2⟩).le
  have hp := inner_le_supportValue K (edgeVertices_fst_mem K (t : Real.Angle)).1
    ((t + δ : ℝ) : Real.Angle)
  have hqn : inner ℝ q (normalVector ((t + δ : ℝ) : Real.Angle)) =
      supportValue K ((t + δ : ℝ) : Real.Angle) := hq.2
  have hpn : inner ℝ (edgeVertices K (t : Real.Angle)).1
      (normalVector (t : Real.Angle)) = supportValue K (t : Real.Angle) :=
    (edgeVertices_fst_mem K (t : Real.Angle)).2
  rw [normalVector_add_real] at hp hqn
  simp only [inner_add_right, inner_smul_right] at hp hqn
  rw [hpn] at hp
  have hqle := mul_le_mul_of_nonneg_left (inner_le_supportValue K hq.1 (t : Real.Angle)) hc
  constructor
  · rw [le_div_iff₀ hs]
    linarith only [hp]
  · rw [div_le_iff₀ hs]
    linarith only [hqn, hqle]

theorem intersection_tangent_bounds_left (K : ConvexBody Point) (t δ : ℝ)
    (hδ : δ ∈ Set.Ioo (-(Real.pi / 2)) (0 : ℝ)) {q : Point}
    (hq : q ∈ exposedEdge K ((t + δ : ℝ) : Real.Angle)) :
    (supportValue K ((t + δ : ℝ) : Real.Angle) -
          supportValue K (t : Real.Angle) * Real.cos δ) / Real.sin δ ≤
      inner ℝ (edgeVertices K (t : Real.Angle)).2 (tangentVector (t : Real.Angle)) ∧
      inner ℝ q (tangentVector (t : Real.Angle)) ≤
        (supportValue K ((t + δ : ℝ) : Real.Angle) -
          supportValue K (t : Real.Angle) * Real.cos δ) / Real.sin δ := by
  have hs : Real.sin δ < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hδ.2] : 0 < -δ)
      (by linarith only [hδ.1, Real.pi_pos] : -δ < Real.pi)
    simpa using h
  have hc : 0 ≤ Real.cos δ := (Real.cos_pos_of_mem_Ioo
    ⟨hδ.1, by linarith only [hδ.2, Real.pi_pos]⟩).le
  have hp := inner_le_supportValue K (edgeVertices_snd_mem K (t : Real.Angle)).1
    ((t + δ : ℝ) : Real.Angle)
  have hqn : inner ℝ q (normalVector ((t + δ : ℝ) : Real.Angle)) =
      supportValue K ((t + δ : ℝ) : Real.Angle) := hq.2
  have hpn : inner ℝ (edgeVertices K (t : Real.Angle)).2
      (normalVector (t : Real.Angle)) = supportValue K (t : Real.Angle) :=
    (edgeVertices_snd_mem K (t : Real.Angle)).2
  rw [normalVector_add_real] at hp hqn
  simp only [inner_add_right, inner_smul_right] at hp hqn
  rw [hpn] at hp
  have hqle := mul_le_mul_of_nonneg_left (inner_le_supportValue K hq.1 (t : Real.Angle)) hc
  constructor
  · rw [div_le_iff_of_neg hs]
    linarith only [hp]
  · rw [le_div_iff_of_neg hs]
    linarith only [hqn, hqle]

end

section

open MeasureTheory

theorem exists_pos_smul_tangentVector_of_cut
    (K : ConvexBody Point) {a t : ℝ} (hat : a < t) (hta : t < a + Real.pi)
    {P Q : Point} (hP : P = (edgeVertices K (a : Real.Angle)).1)
    (hQK : Q ∈ K) (hne : P ≠ Q)
    (hnormal : inner ℝ P (normalVector (t : Real.Angle)) =
      inner ℝ Q (normalVector (t : Real.Angle))) :
    ∃ d : ℝ, 0 < d ∧ Q - P = d • tangentVector (t : Real.Angle) := by
  let d := inner ℝ (Q - P) (tangentVector (t : Real.Angle))
  have hnormal0 : inner ℝ (Q - P) (normalVector (t : Real.Angle)) = 0 := by
    rw [inner_sub_left, hnormal, sub_self]
  have hdecomp : Q - P = d • tangentVector (t : Real.Angle) := by
    rw [← inner_normalVector_smul_add_inner_tangentVector_smul
      (Q - P) (t : Real.Angle), hnormal0, zero_smul, zero_add]
  have hPa : inner ℝ P (normalVector (a : Real.Angle)) = supportValue K a := by
    rw [hP]
    exact (edgeVertices_fst_mem K (a : Real.Angle)).2
  have hQa : inner ℝ Q (normalVector (a : Real.Angle)) ≤ supportValue K a :=
    inner_le_supportValue K hQK (a : Real.Angle)
  have hinner : inner ℝ (Q - P) (normalVector (a : Real.Angle)) ≤ 0 := by
    rw [inner_sub_left, hPa]
    linarith only [hQa]
  have hsin : 0 < Real.sin (t - a) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hat) (by linarith)
  have htana : inner ℝ (tangentVector (t : Real.Angle))
      (normalVector (a : Real.Angle)) = -Real.sin (t - a) := by
    rw [real_inner_comm]
    have h := sin_sub_eq_neg_inner_normalVector_tangentVector
      (a : Real.Angle) (t : Real.Angle)
    have h' : (((t - a : ℝ) : Real.Angle)).sin =
        -inner ℝ (normalVector (a : Real.Angle)) (tangentVector (t : Real.Angle)) := by
      simpa only [Real.Angle.coe_sub] using h
    rw [Real.Angle.sin_coe] at h'
    linarith only [h']
  have hdnonneg : 0 ≤ d := by
    rw [hdecomp, real_inner_smul_left, htana] at hinner
    nlinarith only [hinner, hsin]
  have hdne : d ≠ 0 := by
    intro hd
    apply hne
    have : Q - P = 0 := by rw [hdecomp, hd, zero_smul]
    exact (sub_eq_zero.mp this).symm
  exact ⟨d, lt_of_le_of_ne hdnonneg (Ne.symm hdne), hdecomp⟩

theorem terminal_surface_term_eq_segmentArea_of_cut
    (K : ConvexBody Point) {t c d : ℝ} {P Q : Point}
    (hPt : inner ℝ P (normalVector (t : Real.Angle)) = c)
    (hQt : inner ℝ Q (normalVector (t : Real.Angle)) = c)
    (hterminal : exposedEdge K (t + Real.pi) = segment ℝ Q P)
    (hd : 0 < d) (hdir : Q - P = d • tangentVector (t : Real.Angle)) :
    (surfaceAreaMeasure K).real {((t + Real.pi : ℝ) : Real.Angle)} *
        supportValue K ((t + Real.pi : ℝ) : Real.Angle) / 2 =
      segmentArea Q P := by
  let θ : Real.Angle := (t + Real.pi : ℝ)
  have hterminal' : exposedEdge K θ = segment ℝ Q P := by
    simpa only [θ, Real.Angle.coe_add] using hterminal
  have hmass : (surfaceAreaMeasure K).real {θ} = d := by
    have htangent_norm : ‖tangentVector (t : Real.Angle)‖ = 1 := by
      have hsq : ‖tangentVector (t : Real.Angle)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_tangentVector_self]
      nlinarith only [hsq, norm_nonneg (tangentVector (t : Real.Angle))]
    rw [Measure.real, (surfaceAreaMeasure_atom_length K θ).1, hterminal',
      MeasureTheory.hausdorffMeasure_segment, edist_dist]
    simp only [dist_eq_norm, sub_eq_add_neg]
    rw [show Q + -P = Q - P by rfl, hdir, norm_smul, htangent_norm,
      mul_one, Real.norm_eq_abs, abs_of_pos hd]
    exact ENNReal.toReal_ofReal hd.le
  have hsupp : supportValue K θ = -c := by
    have hPterm : P ∈ exposedEdge K θ := by
      rw [hterminal']
      exact right_mem_segment ℝ Q P
    have h := hPterm.2
    change inner ℝ P (normalVector θ) = supportValue K θ at h
    change inner ℝ P (normalVector (((t + Real.pi : ℝ) : Real.Angle))) = _ at h
    rw [normalVector_add_pi, inner_neg_right, hPt] at h
    linarith only [h]
  have hQline : Q ∈ normalLine θ (-c) := by
    change inner ℝ Q (normalVector θ) = -c
    change inner ℝ Q (normalVector (((t + Real.pi : ℝ) : Real.Angle))) = -c
    rw [normalVector_add_pi, inner_neg_right, hQt]
  have hPline : P ∈ normalLine θ (-c) := by
    change inner ℝ P (normalVector θ) = -c
    change inner ℝ P (normalVector (((t + Real.pi : ℝ) : Real.Angle))) = -c
    rw [normalVector_add_pi, inner_neg_right, hPt]
  have hdir' : P - Q = d • tangentVector θ := by
    have htangent : tangentVector θ = -tangentVector (t : Real.Angle) := by
      ext i
      fin_cases i <;> simp [θ, tangentVector, frame]
    calc
      P - Q = -(Q - P) := by module
      _ = -(d • tangentVector (t : Real.Angle)) := congrArg Neg.neg hdir
      _ = d • tangentVector θ := by rw [htangent]; module
  rw [hmass, hsupp]
  rw [mul_comm]
  exact ((segmentArea_jordan_and_frame Q P).2 θ (-c) d hQline hPline hdir').symm

theorem integral_openArc_eq_segmentArea_of_segment
    (K : ConvexBody Point) {a b t c d : ℝ} {P Q : Point}
    (hat : a < t) (htb : t < b) (hba : b < a + Real.pi)
    (hK : (K : Set Point) = segment ℝ P Q) (hPQ : P ≠ Q)
    (hPt : inner ℝ P (normalVector (t : Real.Angle)) = c)
    (hQt : inner ℝ Q (normalVector (t : Real.Angle)) = c)
    (hd : 0 < d) (hdir : Q - P = d • tangentVector (t : Real.Angle)) :
    (∫ u in (fun s : ℝ ↦ (s : Real.Angle)) '' Set.Ioo a b,
      supportValue K u ∂surfaceAreaMeasure K) / 2 = segmentArea P Q := by
  let E := (fun s : ℝ ↦ (s : Real.Angle)) '' Set.Ioo a b
  let θ : Real.Angle := (t : ℝ)
  have horth : inner ℝ (Q - P) (normalVector θ) = 0 := by
    change inner ℝ (Q - P) (normalVector (t : Real.Angle)) = 0
    rw [inner_sub_left, hQt, hPt, sub_self]
  have hpres : IsSegmentPresentation K (P, Q, θ) := ⟨hPQ, hK, horth⟩
  have htangent_norm : ‖tangentVector (t : Real.Angle)‖ = 1 := by
    have hsq : ‖tangentVector (t : Real.Angle)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_tangentVector_self]
    nlinarith only [hsq, norm_nonneg (tangentVector (t : Real.Angle))]
  have hdist : dist P Q = d := by
    rw [dist_eq_norm, show P - Q = -(Q - P) by module, norm_neg, hdir,
      norm_smul, htangent_norm, mul_one, Real.norm_eq_abs, abs_of_pos hd]
  have hE : MeasurableSet E := Real.Angle.isOpen_image_Ioo a b |>.measurableSet
  have htE : θ ∈ E := ⟨t, ⟨hat, htb⟩, rfl⟩
  have hopp : θ + (Real.pi : Real.Angle) ∉ E := by
    rintro ⟨s, hs, heq⟩
    have hsupper : s ≤ a + 2 * Real.pi := by
      have : s < a + Real.pi := hs.2.trans hba
      linarith only [Real.pi_pos, hat, htb, hba, this]
    have htupper : t + Real.pi ≤ a + 2 * Real.pi := by
      linarith only [htb, hba, Real.pi_pos]
    have hsrange : s ∈ Set.Ioc a (a + 2 * Real.pi) := ⟨hs.1, hsupper⟩
    have htrange : t + Real.pi ∈ Set.Ioc a (a + 2 * Real.pi) :=
      ⟨by linarith only [hat, Real.pi_pos], htupper⟩
    have hinj := Real.Angle.injOn_coe_Ioc (by linarith only [Real.pi_pos])
      hsrange htrange
    have hst : s = t + Real.pi := hinj (by
      change (s : Real.Angle) = ((t + Real.pi : ℝ) : Real.Angle)
      simpa only [θ, Real.Angle.coe_add] using heq)
    linarith only [hs.2, hba, hat, hst, hs]
  have hmeasure : (surfaceAreaMeasure K).restrict E =
      ENNReal.ofReal d • Measure.dirac θ := by
    classical
    rw [surfaceAreaMeasure_eq_segmentPresentation K (P, Q, θ) hpres, hdist,
      Measure.restrict_smul, Measure.restrict_add]
    simp [restrict_dirac, htE, hopp]
  change (∫ u, supportValue K u ∂(surfaceAreaMeasure K).restrict E) / 2 = _
  rw [hmeasure, MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal hd.le]
  have hPline : P ∈ normalLine θ c := hPt
  have hQline : Q ∈ normalLine θ c := hQt
  have hsupp : supportValue K θ = c := by
    have hpK : P ∈ K := by
      change P ∈ (K : Set Point)
      rw [hK]
      exact left_mem_segment ℝ P Q
    have hp : P ∈ exposedEdge K θ := by
      rw [exposedEdge_eq_segment_of_orthogonal K (P, Q, θ) hpres θ horth]
      exact hpK
    have hpEq := hp.2
    change inner ℝ P (normalVector θ) = supportValue K θ at hpEq
    exact hpEq.symm.trans hPt
  rw [hsupp]
  simp only [smul_eq_mul]
  convert ((segmentArea_jordan_and_frame P Q).2 θ c d hPline hQline hdir).symm using 1
  ring

end

section

open Set

theorem segment_fst_supportingIntersection_inter_body
    (K : ConvexBody Point) {a b : ℝ} (hab : a < b) (hba : b < a + Real.pi)
    (hne : (edgeVertices K (a : Real.Angle)).1 ≠
      (edgeVertices K (b : Real.Angle)).2) :
    segment ℝ (edgeVertices K (a : Real.Angle)).1 (supportingIntersection K a b) ∩
        (K : Set Point) = {(edgeVertices K (a : Real.Angle)).1} := by
  let P := (edgeVertices K (a : Real.Angle)).1
  let O := supportingIntersection K (a : Real.Angle) (b : Real.Angle)
  obtain ⟨d, hd, hO⟩ := supportingIntersection_eq_fst_add_pos_tangent K hab hba hne
  change O = P + d • tangentVector (a : Real.Angle) at hO
  apply Set.Subset.antisymm
  · rintro z ⟨hzseg, hzK⟩
    rw [segment_eq_image] at hzseg
    obtain ⟨r, hr, rfl⟩ := hzseg
    have hPn := (edgeVertices_fst_mem K (a : Real.Angle)).2
    have hOn := supportingIntersection_inner_left K a b
    have hzline : inner ℝ ((1 - r) • P + r • O) (normalVector (a : Real.Angle)) =
        supportValue K a := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      change (1 - r) * inner ℝ P (normalVector (a : Real.Angle)) +
        r * inner ℝ O (normalVector (a : Real.Angle)) = _
      rw [show inner ℝ P (normalVector (a : Real.Angle)) = supportValue K a from hPn,
        show inner ℝ O (normalVector (a : Real.Angle)) = supportValue K a from hOn]
      ring
    have hzedge : (1 - r) • P + r • O ∈ exposedEdge K (a : Real.Angle) :=
      ⟨hzK, hzline⟩
    have hzle : inner ℝ ((1 - r) • P + r • O) (tangentVector (a : Real.Angle)) ≤
        inner ℝ P (tangentVector (a : Real.Angle)) := by
      rw [inner_edgeVertices_fst_tangent]
      exact le_csSup ((isCompact_exposedEdge K _).image
        (continuous_id.inner continuous_const)).bddAbove ⟨_, hzedge, rfl⟩
    rw [hO, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, real_inner_smul_left, inner_tangentVector_self] at hzle
    have hr0 : r = 0 := by nlinarith only [hr, hzle, hd, hr.1]
    simp [hr0]
  · intro z hz
    have hzP : z = P := by simpa [P] using hz
    subst z
    exact ⟨left_mem_segment ℝ P O, (edgeVertices_fst_mem K _).1⟩

theorem segment_supportingIntersection_snd_inter_body
    (K : ConvexBody Point) {a b : ℝ} (hab : a < b) (hba : b < a + Real.pi)
    (hne : (edgeVertices K (a : Real.Angle)).1 ≠
      (edgeVertices K (b : Real.Angle)).2) :
    segment ℝ (supportingIntersection K a b) (edgeVertices K (b : Real.Angle)).2 ∩
        (K : Set Point) = {(edgeVertices K (b : Real.Angle)).2} := by
  let Q := (edgeVertices K (b : Real.Angle)).2
  let O := supportingIntersection K (a : Real.Angle) (b : Real.Angle)
  obtain ⟨d, hd, hO⟩ := supportingIntersection_eq_snd_sub_pos_tangent K hab hba hne
  change O = Q - d • tangentVector (b : Real.Angle) at hO
  apply Set.Subset.antisymm
  · rintro z ⟨hzseg, hzK⟩
    rw [segment_eq_image] at hzseg
    obtain ⟨r, hr, rfl⟩ := hzseg
    have hQn := (edgeVertices_snd_mem K (b : Real.Angle)).2
    have hOn := supportingIntersection_inner_right K a b
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith only [hba])).ne'
    have hzline : inner ℝ ((1 - r) • O + r • Q) (normalVector (b : Real.Angle)) =
        supportValue K b := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      change (1 - r) * inner ℝ O (normalVector (b : Real.Angle)) +
        r * inner ℝ Q (normalVector (b : Real.Angle)) = _
      rw [show inner ℝ O (normalVector (b : Real.Angle)) = supportValue K b from hOn,
        show inner ℝ Q (normalVector (b : Real.Angle)) = supportValue K b from hQn]
      ring
    have hzedge : (1 - r) • O + r • Q ∈ exposedEdge K (b : Real.Angle) :=
      ⟨hzK, hzline⟩
    have hzge : inner ℝ Q (tangentVector (b : Real.Angle)) ≤
        inner ℝ ((1 - r) • O + r • Q) (tangentVector (b : Real.Angle)) := by
      rw [inner_edgeVertices_snd_tangent]
      exact csInf_le ((isCompact_exposedEdge K _).image
        (continuous_id.inner continuous_const)).bddBelow ⟨_, hzedge, rfl⟩
    rw [hO, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, inner_tangentVector_self] at hzge
    have hr1 : r = 1 := by nlinarith only [hzge, hd, hr, hr.2]
    simp [hr1]
  · intro z hz
    have hzQ : z = Q := by simpa [Q] using hz
    subst z
    exact ⟨right_mem_segment ℝ O Q, (edgeVertices_snd_mem K _).1⟩

end

end MovingSofa.CapArcBounds
