/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs

/-!
# Interior estimates for the comparison witness

Restriction of the witness and its Riesz measure gives local Wolff bounds.
Smooth radial bumps provide the spatial cutoffs used in the energy estimate.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### Estimates for the upper bound -/

/-- A weak gradient on `Q` is a weak gradient on every open `T ⊆ Q`. -/
theorem KB2_hasWeakGradient_restrict {Q T : TopologicalSpace.Opens (Fin n → ℝ)}
    (hTQ : (T : Set (Fin n → ℝ)) ⊆ Q) {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : HasWeakGradient Q f G) : HasWeakGradient T f G := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := h i φ hφ hc (hs.trans hTQ)
  have e : ∀ g : (Fin n → ℝ) → ℝ, (∀ x ∉ tsupport φ, g x = 0) →
      ∫ x in (T : Set (Fin n → ℝ)), g x = ∫ x in (Q : Set (Fin n → ℝ)), g x := fun g hg => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x (fun h => hx (hs h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hg x (fun h => hx (hs.trans hTQ h)))]
  have hd : ∀ x ∉ tsupport φ, fderiv ℝ φ x (Pi.single i 1) = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (tsupport_fderiv_subset ℝ h)
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨h1.mono_measure (Measure.restrict_mono hTQ le_rfl),
    h2.mono_measure (Measure.restrict_mono hTQ le_rfl), ?_⟩
  rw [e _ (fun x hx => by rw [hd x hx, mul_zero]),
    e _ (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])]
  exact h3

/-- Superharmonicity passes to open subsets on which `u` is finite a.e. -/
theorem KB2_isSuperharmonic_restrict {Q T : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {w : (Fin n → ℝ) → EReal}
    (hsh : Positive.IsSuperharmonic Q p b w) (hTQ : (T : Set (Fin n → ℝ)) ⊆ Q)
    (hfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), w x ≠ ⊥ ∧ w x ≠ ⊤) :
    Positive.IsSuperharmonic T p b w := by
  obtain ⟨⟨ν', Λ', hν', hΛ', hS, hM⟩, hp, hbot, hlsc, -, hcomp⟩ := hsh
  refine ⟨⟨ν', Λ', hν', hΛ', ⟨hS.1, ⟨fun z => (hS.2.1.1 z).mono_measure
    (Measure.restrict_mono hTQ le_rfl), ae_restrict_of_ae_restrict_of_subset hTQ hS.2.1.2⟩,
    ae_restrict_of_ae_restrict_of_subset hTQ hS.2.2⟩, ae_restrict_of_ae_restrict_of_subset hTQ hM⟩,
    hp, fun x hx => hbot x (hTQ hx), hlsc.mono hTQ, fun x hx => ?_,
    fun D hDc hDT => hcomp D hDc (hDT.trans hTQ)⟩
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 T.isOpen x hx
  have hcc : Metric.ball x ε ⊆ connectedComponentIn (T : Set (Fin n → ℝ)) x :=
    (convex_ball x ε).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hε) hεT
  have h1 : ∀ᵐ y ∂(volume.restrict (Metric.ball x ε)), w y ≠ ⊥ ∧ w y ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset (hεT.trans hTQ) hfin
  have : (ae (volume.restrict (Metric.ball x ε))).NeBot := ae_neBot.2 (by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume x hε).ne')
  obtain ⟨y, hy, hyb⟩ := (h1.and (ae_restrict_mem measurableSet_ball)).exists
  exact ⟨y, hcc hyb, hy⟩

/-- The Riesz measure of `u` on `Q`, restricted to an open `T ⊆ Q` through `ℝⁿ`, is a Riesz
measure of `u` on `T`, below the original one in `ℝⁿ`. -/
theorem KB2_isRieszMeasure_restrict {Q T : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {w : (Fin n → ℝ) → EReal} {μ : Measure Q}
    (hμ : IsFiniteMeasure μ) (hri : Positive.IsRieszMeasure Q b w μ)
    (hTQ : (T : Set (Fin n → ℝ)) ⊆ Q) :
    Positive.IsRieszMeasure T b w (Measure.comap Subtype.val (μ.map Subtype.val)) ∧
      (Measure.comap Subtype.val (μ.map Subtype.val) : Measure T).map Subtype.val ≤
        μ.map Subtype.val := by
  have hemb : MeasurableEmbedding (Subtype.val : T → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe T.isOpen.measurableSet
  have hmap : (Measure.comap Subtype.val (μ.map Subtype.val) : Measure T).map Subtype.val =
      (μ.map Subtype.val).restrict (T : Set (Fin n → ℝ)) := by
    rw [hemb.map_comap, Subtype.range_coe]
  refine ⟨?_, by rw [hmap]; exact Measure.restrict_le_self⟩
  obtain ⟨hfin, -, -, G, hGS, hflux, hid⟩ := hri
  have : LocallyCompactSpace T := T.isOpen.locallyCompactSpace
  have hfT : IsFiniteMeasure (Measure.comap Subtype.val (μ.map Subtype.val) : Measure T) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
  refine ⟨ae_restrict_of_ae_restrict_of_subset hTQ hfin, inferInstance, inferInstance, G,
    ⟨fun V hVc hVT => hGS.1 V hVc (hVT.trans hTQ), fun V hVc hVT => hGS.2.1 V hVc (hVT.trans hTQ),
      KB2_hasWeakGradient_restrict hTQ hGS.2.2⟩,
    fun V hVc hVT => hflux V hVc (hVT.trans hTQ), fun φ hφ hc hs => ?_⟩
  have hd : ∀ x ∉ tsupport φ, (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (tsupport_fderiv_subset ℝ h)
    funext i
    simp [image_eq_zero_of_notMem_tsupport this]
  have e1 : ∫ x in (T : Set (Fin n → ℝ)), dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    have hg : ∀ x ∉ tsupport φ,
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := fun x hx => by
      rw [hd x hx]
      simp [dot]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x (fun h => hx (hs h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hg x (fun h => hx (hs.trans hTQ h)))]
  rw [e1, hid φ hφ hc (hs.trans hTQ),
    ← integral_map measurable_subtype_coe.aemeasurable hφ.continuous.aestronglyMeasurable,
    ← integral_map measurable_subtype_coe.aemeasurable hφ.continuous.aestronglyMeasurable, hmap,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))]

/-- The Wolff potential is monotone in the measure. -/
theorem KB2_wolff_mono {p : ℝ} (hp : 1 < p) {m m' : Measure (Fin n → ℝ)} (h : m ≤ m')
    (x : Fin n → ℝ) (r : ℝ) : wolff p hp m x r ≤ wolff p hp m' x r := by
  unfold wolff
  refine lintegral_mono fun t => ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (Measure.le_iff'.1 h _) _) (one_div_nonneg.2 (by linarith))) _

theorem KB2_volume_euclidBall (x : Fin n → ℝ) (s : ℝ) :
    volume (euclidBall x s : Set (Fin n → ℝ)) =
      volume (euclidBall (0 : Fin n → ℝ) s : Set (Fin n → ℝ)) := by
  have : (euclidBall x s : Set (Fin n → ℝ)) =
      (fun y => y + -x) ⁻¹' (euclidBall (0 : Fin n → ℝ) s : Set (Fin n → ℝ)) := by
    ext y
    change len (y - x) < s ↔ len (y + -x - 0) < s
    rw [sub_zero, ← sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

/-- Chebyshev: if `w = u` a.e. on `Ω` of finite volume with `u` real and a.e.-measurable, one
height `N` bounds the infimum of `w` over every ball of radius `s` inside `Ω`. -/
theorem KB2_inf_ball_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ)))) {w : (Fin n → ℝ) → EReal}
    (hwae : w =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => ((u x : ℝ) : EReal)))
    (hΩv : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, ∀ x : Fin n → ℝ, (euclidBall x s : Set (Fin n → ℝ)) ⊆ Ω →
      (⨅ y : (euclidBall x s : Set (Fin n → ℝ)), w y) ≤ (((N : ℝ) : ℝ) : EReal) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) := isFiniteMeasure_restrict.2 hΩv
  have hVpos : 0 < volume (euclidBall (0 : Fin n → ℝ) s : Set (Fin n → ℝ)) :=
    (euclidBall (0 : Fin n → ℝ) s).isOpen.measure_pos volume
      ⟨0, show len ((0 : Fin n → ℝ) - 0) < s by rw [sub_zero, PLaplace.len_zero]; exact hs⟩
  have htend : Tendsto (fun N : ℕ => (volume.restrict (Ω : Set (Fin n → ℝ)))
      {y | (N : ℝ) < u y}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
      (s := fun N : ℕ => {y | (N : ℝ) < u y}) (fun N => hu.nullMeasurable measurableSet_Ioi)
      (fun a b hab y (hy : (b : ℝ) < u y) => show (a : ℝ) < u y from
        lt_of_le_of_lt (Nat.cast_le.2 hab) hy) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ N : ℕ, {y | (N : ℝ) < u y}) = ∅ := by
      ext y
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact exists_nat_ge (u y)
    rwa [hempty, measure_empty] at h
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hVpos)).exists
  refine ⟨N, fun x hx => ?_⟩
  by_contra hcon
  have hall : ∀ y ∈ (euclidBall x s : Set (Fin n → ℝ)), (((N : ℝ) : ℝ) : EReal) < w y :=
    fun y hy => (not_le.1 hcon).trans_le
      (iInf_le (fun y : (euclidBall x s : Set (Fin n → ℝ)) => w y) ⟨y, hy⟩)
  have hnull : volume ({y | w y ≠ ((u y : ℝ) : EReal)} ∩ (Ω : Set (Fin n → ℝ))) = 0 := by
    rw [← Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact hwae
  have hsub : (euclidBall x s : Set (Fin n → ℝ)) ⊆
      ({y | (N : ℝ) < u y} ∩ (Ω : Set (Fin n → ℝ))) ∪
        ({y | w y ≠ ((u y : ℝ) : EReal)} ∩ (Ω : Set (Fin n → ℝ))) := fun y hy => by
    by_cases h : w y = ((u y : ℝ) : EReal)
    · left
      have := hall y hy
      rw [h] at this
      exact ⟨EReal.coe_lt_coe_iff.1 this, hx hy⟩
    · exact Or.inr ⟨h, hx hy⟩
  have hlt : volume (euclidBall x s : Set (Fin n → ℝ)) <
      volume (euclidBall (0 : Fin n → ℝ) s : Set (Fin n → ℝ)) := by
    calc volume (euclidBall x s : Set (Fin n → ℝ))
        ≤ volume ({y | (N : ℝ) < u y} ∩ (Ω : Set (Fin n → ℝ))) +
          volume ({y | w y ≠ ((u y : ℝ) : EReal)} ∩ (Ω : Set (Fin n → ℝ))) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = (volume.restrict (Ω : Set (Fin n → ℝ))) {y | (N : ℝ) < u y} := by
          rw [hnull, add_zero, Measure.restrict_apply' Ω.isOpen.measurableSet]
      _ < _ := hN
  rw [KB2_volume_euclidBall] at hlt
  exact lt_irrefl _ hlt

/-- If `u ≤ M` a.e. near `x ∈ Ω`, the envelope `⨆_ρ essinf_{Ω ∩ B(x, ρ)} u` is at most `M`. -/
theorem KB2_envelope_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {M : ℝ} {x : Fin n → ℝ} (hx : x ∈ (Ω : Set (Fin n → ℝ))) {A : Set (Fin n → ℝ)}
    (hA : A ∈ 𝓝 x) (hu : ∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))), y ∈ A → u y ≤ M) :
    (⨆ r : {r : ℝ // 0 < r}, essInf (fun y => ((u y : ℝ) : EReal))
      (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ≤ (M : EReal) := by
  refine iSup_le fun ρ => ?_
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hA
    (Filter.inter_mem (Ω.isOpen.mem_nhds hx) ((euclidBall x ρ.val).isOpen.mem_nhds
      (show len (x - x) < ρ.val by rw [sub_self, PLaplace.len_zero]; exact ρ.2))))
  have hD : Metric.ball x ε ⊆ (Ω : Set (Fin n → ℝ)) ∩ euclidBall x ρ.val := fun y hy =>
    (hεA hy).2
  refine (essInf_antitone_measure (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono hD le_rfl))).trans ?_
  have : (ae (volume.restrict (Metric.ball x ε))).NeBot := ae_neBot.2 (by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume x hε).ne')
  refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hD.trans Set.inter_subset_left) hu,
    ae_restrict_mem measurableSet_ball] with y h1 h2
  exact EReal.coe_le_coe_iff.2 (h1 (hεA h2).1)

/-- The Wolff potential at `x` over radii below `r` is bounded when the measure does not charge
the balls `B(x, t)`, `t ≤ δ`. -/
theorem KB2_wolff_bound {p : ℝ} (hp : 1 < p) (hpn : p < (n : ℝ)) {m : Measure (Fin n → ℝ)}
    {x : Fin n → ℝ} {δ r : ℝ} (h0 : ∀ t, t ≤ δ → m {y | len (y - x) < t} = 0) :
    wolff p hp m x r ≤ ((m Set.univ / ENNReal.ofReal δ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) /
      ENNReal.ofReal δ) * ENNReal.ofReal r := by
  unfold wolff
  refine (setLIntegral_mono measurable_const fun t ht => ?_).trans_eq
    (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero])
  have he : 0 ≤ 1 / (p - 1) := one_div_nonneg.2 (by linarith)
  rcases le_or_gt t δ with htδ | htδ
  · rw [h0 t htδ, ENNReal.zero_div, ENNReal.zero_rpow_of_pos (one_div_pos.2 (by linarith)),
      ENNReal.zero_div]
    exact bot_le
  · refine ENNReal.div_le_div (ENNReal.rpow_le_rpow (ENNReal.div_le_div (measure_mono
      (Set.subset_univ _)) (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htδ.le)
        (by linarith))) he) (ENNReal.ofReal_le_ofReal htδ.le)

theorem KB2_wolff_bound_lt_top {p : ℝ} (hp : 1 < p) {m : Measure (Fin n → ℝ)} [IsFiniteMeasure m]
    {δ r : ℝ} (hδ : 0 < δ) :
    ((m Set.univ / ENNReal.ofReal δ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) /
      ENNReal.ofReal δ) * ENNReal.ofReal r < ⊤ := by
  have hpos : 0 < ENNReal.ofReal δ ^ ((n : ℝ) - p) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hδ) ENNReal.ofReal_ne_top
  have h1 : m Set.univ / ENNReal.ofReal δ ^ ((n : ℝ) - p) ≠ ⊤ :=
    (ENNReal.div_lt_top (measure_ne_top _ _) hpos.ne').ne
  have h2 : (m Set.univ / ENNReal.ofReal δ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (by linarith)) h1).ne
  exact ENNReal.mul_lt_top (ENNReal.div_lt_top h2 (ENNReal.ofReal_pos.2 hδ).ne')
    ENNReal.ofReal_lt_top

/-- The smooth radial cutoff `ψ = 1` on `B̄(c, a)`, `ψ = 0` off `B(c, b)`. -/
noncomputable def KB2_bump (c : Fin n → ℝ) (a b : ℝ) (y : Fin n → ℝ) : ℝ :=
  1 - Real.smoothTransition ((dot (y - c) (y - c) - a ^ 2) / (b ^ 2 - a ^ 2))

theorem KB2_dot_self (z : Fin n → ℝ) : dot z z = len z ^ 2 := by
  unfold len
  rw [Real.sq_sqrt]
  unfold dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem KB2_continuous_len_sub (c : Fin n → ℝ) : Continuous fun y : Fin n → ℝ => len (y - c) := by
  unfold len dot
  fun_prop

theorem KB2_bump_contDiff (c : Fin n → ℝ) (a b : ℝ) : ContDiff ℝ ∞ (KB2_bump c a b) := by
  have hd : ContDiff ℝ ∞ (fun y : Fin n → ℝ => dot (y - c) (y - c)) := by
    unfold dot
    have hi : ∀ i : Fin n, ContDiff ℝ ∞ (fun y : Fin n → ℝ => (y - c) i) := fun i =>
      ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff :
        ContDiff ℝ ∞ (fun f : Fin n → ℝ => f i)).comp
        (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y - c))
    exact ContDiff.sum fun i _ => (hi i).mul (hi i)
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hd.sub contDiff_const).div_const _))

theorem KB2_bump_of_le {c : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {y : Fin n → ℝ}
    (hy : len (y - c) ≤ a) : KB2_bump c a b y = 1 := by
  unfold KB2_bump
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [KB2_dot_self]
  have h1 : len (y - c) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
  have h2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le

theorem KB2_bump_of_ge {c : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {y : Fin n → ℝ}
    (hy : b ≤ len (y - c)) : KB2_bump c a b y = 0 := by
  unfold KB2_bump
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  rw [KB2_dot_self]
  have h1 : b ^ 2 ≤ len (y - c) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
  have h2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [le_div_iff₀ h2]
  linarith

theorem KB2_bump_nonneg (c : Fin n → ℝ) (a b : ℝ) (y : Fin n → ℝ) : 0 ≤ KB2_bump c a b y :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

theorem KB2_bump_le_one (c : Fin n → ℝ) (a b : ℝ) (y : Fin n → ℝ) : KB2_bump c a b y ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem KB2_bump_hasCompactSupport (c : Fin n → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    HasCompactSupport (KB2_bump c a b) :=
  HasCompactSupport.intro (isCompact_closedBall c b) fun y hy => KB2_bump_of_ge ha hab
    (by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      exact (hy.trans_le (PLaplace.norm_le_len _)).le)

theorem KB2_tsupport_bump (c : Fin n → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tsupport (KB2_bump c a b) ⊆ {y | len (y - c) ≤ b} :=
  closure_minimal (fun y hy => by
      by_contra h
      exact hy (KB2_bump_of_ge ha hab (not_le.1 h).le))
    (isClosed_le (KB2_continuous_len_sub c) continuous_const)

theorem KB2_fderiv_bump {c : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {y : Fin n → ℝ}
    (hy : len (y - c) < a ∨ b < len (y - c)) (i : Fin n) :
    fderiv ℝ (KB2_bump c a b) y (Pi.single i 1) = 0 := by
  rcases hy with hy | hy
  · have heq : KB2_bump c a b =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(isOpen_lt (KB2_continuous_len_sub c) continuous_const).mem_nhds hy]
        with z hz
      exact KB2_bump_of_le ha hab (le_of_lt hz)
    rw [heq.fderiv_eq]
    simp
  · have heq : KB2_bump c a b =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (KB2_continuous_len_sub c)).mem_nhds hy]
        with z hz
      exact KB2_bump_of_ge ha hab (le_of_lt hz)
    rw [heq.fderiv_eq]
    simp

end PLaplace.Testing
