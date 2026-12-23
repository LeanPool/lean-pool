/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffLower.Triple
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Data.EReal.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Finite Wolff energy of compact restrictions of Riesz measures

For `2 < p < n`, a structural strictly monotone field `b` on an open `Q`, a superharmonic `u` on
`Q` with Riesz measure `μ` and a compact `K ⊆ Q` with `u ≤ k` on `K`, the restriction
`σ = (μ.map Subtype.val).restrict K` has finite Wolff energy `wolffEnergy p _ σ ρ < ⊤` at some
`ρ > 0` (`PLaplace.exists_finite_wolffEnergy_restrict_compact`).

The proof.
1. Radius and lower bound. If `K` is empty, `σ = 0`. Otherwise
   `IsCompact.exists_cthickening_subset_open` gives `δ > 0` with `L = cthickening δ K ⊆ Q`; put
   `ρ = δ / 3`. On the compact `L` the lower semicontinuous `u` attains its minimum
   (`LowerSemicontinuousOn.exists_isMinOn`), which is a real `c`: it is not `⊥` by the
   superharmonicity and not `⊤` because `u ≤ k` on `K ⊆ L`. Every Euclidean ball
   `T = B(y, 3ρ)`, `y ∈ K`, lies in `L` (the sup norm is at most the Euclidean length,
   `PLaplace.norm_le_len`).
2. Pointwise bound. On `T`, `u - c` is superharmonic (`PLaplace.PC1_isSuperharmonic_sub`: the
   field guard restricts, lower semicontinuity survives the continuous monotone shift, the ball is
   preconnected and contains `y` where `u` is finite, and a weak solution plus a constant is a weak
   solution since `∫ ∂ᵢφ = 0`), nonnegative, and has the Riesz measure
   `comap val ((μ.map val))` on `↥T` (`PLaplace.PC1_isRieszMeasure_restrict`: the gradient of `u`
   restricts and is a gradient of `u - c`, the identity on tests supported in `T` is the identity
   in `Q`, and the measure is finite on compacts, hence locally finite and, `↥T` being σ-compact
   and metrizable, regular). Its extension to `ℝⁿ` is `(μ.map val).restrict T`, which agrees with
   `μ.map val` on the balls `B(y, t)`, `t < ρ`. `PLaplace.exists_wolff_le_value` then gives
   `W^{μ ext}(y, ρ) ≤ C (u(y) - c) ≤ C (k - c)`. No uniqueness of Riesz measures is needed: the
   restricted measure is shown to be a Riesz measure directly, so Riesz representation of a
   positive flux
   (`PLaplace.Positive.existsUnique_rieszMeasure`) is not called.
3. Integration. `W^σ ≤ W^{μ ext}` (`PLaplace.PC1_wolff_mono`, `Measure.restrict_le_self`), so the
   energy is at most `ofReal (C (k - c)) · μ(val⁻¹' K)`, finite since `val⁻¹' K` is compact in
   `↥Q` (`PLaplace.PC1_isCompact_preimage`) and `μ` is locally finite.
-/

public section

section PC1_helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- The preimage in the subtype `↥Q` of a compact subset of `Q` is compact. -/
theorem PC1_isCompact_preimage {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
    IsCompact (((↑) : Q → Fin n → ℝ) ⁻¹' K) := by
  rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hKQ hx⟩, rfl⟩]
  exact hK

/-- The same over an open set containing the support. -/
theorem PC1_setIntegral_fderiv_eq_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) (v : Fin n → ℝ) :
    ∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ φ x v = 0 := by
  have h0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → fderiv ℝ φ x v = 0 := fun x hx => by
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hφΩ (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport hx']
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact PLaplace.integral_fderiv_eq_zero hφ hφc v

/-- Adding a constant keeps a weak gradient. -/
theorem PC1_hasWeakGradient_add_const {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hf : HasWeakGradient Ω f G)
    (c : ℝ) : HasWeakGradient Ω (fun x => f x + c) G := by
  intro i φ hφ hφc hφΩ
  obtain ⟨h1, h2, h3⟩ := hf i φ hφ hφc hφΩ
  have hd : Integrable (fun x => c * fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)).const_mul c).restrict
  have e : (fun x => (f x + c) * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => f x * fderiv ℝ φ x (Pi.single i 1) + c * fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    ring
  refine ⟨?_, h2, ?_⟩
  · rw [e]
    exact h1.add hd
  · rw [e, integral_add h1 hd, integral_const_mul,
      PC1_setIntegral_fderiv_eq_zero hφ hφc hφΩ, mul_zero, add_zero, h3]

/-- Adding a constant keeps local `Lʳ` membership. -/
theorem PC1_memLpLoc_add_const {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f : (Fin n → ℝ) → ℝ} (hf : MemLpLoc Ω r hr f) (c : ℝ) :
    MemLpLoc Ω r hr (fun x => f x + c) := by
  intro V hVc hVΩ
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2
      ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  exact (hf V hVc hVΩ).add (memLp_const c)

/-- Adding a constant keeps local Sobolev membership with the same gradient. -/
theorem PC1_memSobolevLoc_add_const {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemSobolevLoc Ω r hr f G) (c : ℝ) : MemSobolevLoc Ω r hr (fun x => f x + c) G :=
  ⟨PC1_memLpLoc_add_const hf.1 c, hf.2.1, PC1_hasWeakGradient_add_const hf.2.2 c⟩

/-- Local `Lʳ` membership restricts to a smaller open set. -/
theorem PC1_memLpLoc_mono {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω Ω' : TopologicalSpace.Opens (Fin n → ℝ)} (h : Ω' ≤ Ω) {r : ℝ} {hr : 1 ≤ r}
    {f : (Fin n → ℝ) → F} (hf : MemLpLoc Ω r hr f) : MemLpLoc Ω' r hr f :=
  fun V hVc hVΩ => hf V hVc (hVΩ.trans (SetLike.coe_subset_coe.2 h))

/-- A weak gradient restricts to a smaller open set. -/
theorem PC1_hasWeakGradient_mono {n : ℕ} {Ω Ω' : TopologicalSpace.Opens (Fin n → ℝ)}
    (h : Ω' ≤ Ω) {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : HasWeakGradient Ω f G) : HasWeakGradient Ω' f G := by
  have hs : (Ω' : Set (Fin n → ℝ)) ⊆ (Ω : Set (Fin n → ℝ)) := SetLike.coe_subset_coe.2 h
  intro i φ hφ hφc hφΩ
  obtain ⟨h1, h2, h3⟩ := hf i φ hφ hφc (hφΩ.trans hs)
  have z1 : ∀ x ∈ (Ω : Set (Fin n → ℝ)) \ (Ω' : Set (Fin n → ℝ)),
      f x * fderiv ℝ φ x (Pi.single i 1) = 0 := fun x hx => by
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx.2 (hφΩ (tsupport_fderiv_subset ℝ h'))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp
  have z2 : ∀ x ∈ (Ω : Set (Fin n → ℝ)) \ (Ω' : Set (Fin n → ℝ)), G x i * φ x = 0 :=
    fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h' => hx.2 (hφΩ h'), mul_zero]
  refine ⟨h1.mono_measure (Measure.restrict_mono hs le_rfl),
    h2.mono_measure (Measure.restrict_mono hs le_rfl), ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hs z1,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hs z2]
  exact h3

/-- Local Sobolev membership restricts to a smaller open set. -/
theorem PC1_memSobolevLoc_mono {n : ℕ} {Ω Ω' : TopologicalSpace.Opens (Fin n → ℝ)}
    (h : Ω' ≤ Ω) {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemSobolevLoc Ω r hr f G) : MemSobolevLoc Ω' r hr f G :=
  ⟨PC1_memLpLoc_mono h hf.1, PC1_memLpLoc_mono h hf.2.1, PC1_hasWeakGradient_mono h hf.2.2⟩

/-- Local Sobolev membership passes to an a.e. equal function. -/
theorem PC1_memSobolevLoc_congr {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f g : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hfg : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g) (hf : MemSobolevLoc Ω r hr f G) :
    MemSobolevLoc Ω r hr g G := by
  refine ⟨fun V hVc hVΩ => (hf.1 V hVc hVΩ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hfg), hf.2.1, ?_⟩
  intro i φ hφ hφc hφΩ
  obtain ⟨h1, h2, h3⟩ := hf.2.2 i φ hφ hφc hφΩ
  have e : (fun x => f x * fderiv ℝ φ x (Pi.single i 1))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => g x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hfg] with x hx
    rw [hx]
  refine ⟨h1.congr e, h2, ?_⟩
  rw [← integral_congr_ae e]
  exact h3

/-- Subtracting a real constant from a value other than `⊥` gives a value other than `⊥`. -/
theorem PC1_sub_ne_bot {z : EReal} (hz : z ≠ ⊥) (c : ℝ) : z - (c : EReal) ≠ ⊥ := by
  induction z with
  | bot => exact absurd rfl hz
  | coe a =>
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  | top =>
    rw [EReal.top_sub_coe]
    exact top_ne_bot

/-- Subtracting a real constant from a value other than `⊤` gives a value other than `⊤`. -/
theorem PC1_sub_ne_top {z : EReal} (hz : z ≠ ⊤) (c : ℝ) : z - (c : EReal) ≠ ⊤ := by
  induction z with
  | bot =>
    rw [EReal.bot_sub]
    exact bot_ne_top
  | coe a =>
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_top _
  | top => exact absurd rfl hz

/-- The restriction of a superharmonic function to a preconnected open `T ≤ Q`, minus a real
constant, is superharmonic in `T`, provided `u` is finite at some point of `T`. -/
theorem PC1_isSuperharmonic_sub {n : ℕ} {Q T : TopologicalSpace.Opens (Fin n → ℝ)}
    (hTQ : T ≤ Q) {p ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : Positive.IsSuperharmonic Q p b u) (c : ℝ)
    (hT : IsPreconnected (T : Set (Fin n → ℝ))) {y : Fin n → ℝ}
    (hyT : y ∈ (T : Set (Fin n → ℝ))) (hyt : u y ≠ ⊤) :
    Positive.IsSuperharmonic T p b (fun x => u x - (c : EReal)) := by
  have hs : (T : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := SetLike.coe_subset_coe.2 hTQ
  obtain ⟨-, hp, hbot, hlsc, -, hcmp⟩ := hu
  have hg : Continuous fun z : EReal => z - (c : EReal) := by
    have e : (fun z : EReal => z - (c : EReal)) = fun z => z + ((-c : ℝ) : EReal) := by
      funext z
      rw [EReal.coe_neg, sub_eq_add_neg]
    rw [e, continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (f := fun w : EReal => (w, ((-c : ℝ) : EReal))) (x := z)
      (EReal.continuousAt_add (p := (z, ((-c : ℝ) : EReal))) (Or.inr (EReal.coe_ne_bot _))
        (Or.inr (EReal.coe_ne_top _))) (continuous_id.prodMk continuous_const).continuousAt
  have hgm : Monotone fun z : EReal => z - (c : EReal) := fun a a' h => EReal.sub_le_sub h le_rfl
  have hle : ∀ (a : ℝ) (z : EReal), ((a : EReal) ≤ z - (c : EReal) ↔ ((a + c : ℝ) : EReal) ≤ z) :=
    fun a z => by
      rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c)),
        EReal.coe_add]
  refine ⟨⟨ν, Λ, hν, hΛ, PLaplace.structureOn_mono_opens hTQ hb,
      ae_restrict_of_ae_restrict_of_subset hs hm⟩,
    hp, fun x hx => PC1_sub_ne_bot (hbot x (hs hx)) c, hg.comp_lowerSemicontinuousOn (hlsc.mono
        hs) hgm,
    fun x hx => ⟨y, hT.subset_connectedComponentIn hx subset_rfl hyT,
      PC1_sub_ne_bot (hbot y (hs hyT)) c, PC1_sub_ne_top hyt c⟩, ?_⟩
  intro D hDc hDT h hh hsol hfr z hz
  obtain ⟨H, hsub, hsup⟩ := hsol
  have hsub' : Positive.IsSubsolution D p b (fun x => h x + c) H := by
    obtain ⟨hp1, hS, ht⟩ := hsub
    exact ⟨hp1, PC1_memSobolevLoc_add_const hS c, ht⟩
  have hsup' : Positive.IsSupersolution D p b (fun x => h x + c) H := by
    obtain ⟨hp1, hS, ht⟩ := hsup
    exact ⟨hp1, PC1_memSobolevLoc_add_const hS c, ht⟩
  have hfr' : ∀ w ∈ frontier (D : Set (Fin n → ℝ)), (((h w + c : ℝ)) : EReal) ≤ u w :=
    fun w hw => (hle (h w) (u w)).1 (hfr w hw)
  exact (hle (h z) (u z)).2
    (hcmp D hDc (hDT.trans hs) (fun x => h x + c) (hh.add continuousOn_const) ⟨H, hsub', hsup'⟩
      hfr' z hz)

/-- Extending the pull-back to an open `T` of a measure on `ℝⁿ` gives its restriction to `T`. -/
theorem PC1_map_comap_val {n : ℕ} (T : TopologicalSpace.Opens (Fin n → ℝ))
    (ν : Measure (Fin n → ℝ)) :
    (Measure.comap ((↑) : T → Fin n → ℝ) ν).map ((↑) : T → Fin n → ℝ) =
      ν.restrict (T : Set (Fin n → ℝ)) :=
  map_comap_subtype_coe T.isOpen.measurableSet ν

/-- The pull-back to an open `T` of a measure on `ℝⁿ`, evaluated on a set. -/
theorem PC1_comap_val_apply {n : ℕ} (T : TopologicalSpace.Opens (Fin n → ℝ))
    (ν : Measure (Fin n → ℝ)) (s : Set T) :
    Measure.comap ((↑) : T → Fin n → ℝ) ν s = ν (((↑) : T → Fin n → ℝ) '' s) :=
  comap_subtype_coe_apply T.isOpen.measurableSet ν s

/-- An integral over the subtype of an open `T` is the integral against the extension. -/
theorem PC1_integral_val {n : ℕ} (T : TopologicalSpace.Opens (Fin n → ℝ)) (ν : Measure T)
    (g : (Fin n → ℝ) → ℝ) :
    ∫ y : T, g y ∂ν = ∫ x, g x ∂(ν.map ((↑) : T → Fin n → ℝ)) :=
  ((MeasurableEmbedding.subtype_coe T.isOpen.measurableSet).integral_map g).symm

/-- The Riesz measure restricts: for an open `T ≤ Q`, the pull-back to `↥T` of the extension of
`μ` is a Riesz measure of `u - c` in `T`. -/
theorem PC1_isRieszMeasure_restrict {n : ℕ} {Q T : TopologicalSpace.Opens (Fin n → ℝ)}
    (hTQ : T ≤ Q) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    {μ : Measure Q} (hμ : Positive.IsRieszMeasure Q b u μ) (c : ℝ) :
    Positive.IsRieszMeasure T b (fun x => u x - (c : EReal))
      (Measure.comap ((↑) : T → Fin n → ℝ) (μ.map ((↑) : Q → Fin n → ℝ))) := by
  have hs : (T : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := SetLike.coe_subset_coe.2 hTQ
  have hQm : MeasurableSet (Q : Set (Fin n → ℝ)) := Q.isOpen.measurableSet
  obtain ⟨hfin, -, hlf, G, hG, hflux, hid⟩ := hμ
  have hmapT : (Measure.comap ((↑) : T → Fin n → ℝ) (μ.map ((↑) : Q → Fin n → ℝ))).map
      ((↑) : T → Fin n → ℝ) = (μ.map ((↑) : Q → Fin n → ℝ)).restrict (T : Set (Fin n → ℝ)) :=
    PC1_map_comap_val T _
  have : LocallyCompactSpace T := T.isOpen.locallyCompactSpace
  have hcpt : IsFiniteMeasureOnCompacts
      (Measure.comap ((↑) : T → Fin n → ℝ) (μ.map ((↑) : Q → Fin n → ℝ))) := by
    refine ⟨fun K hK => ?_⟩
    have hK' : IsCompact (((↑) : T → Fin n → ℝ) '' K) := hK.image continuous_subtype_val
    rw [PC1_comap_val_apply, Measure.map_apply continuous_subtype_val.measurable
      hK'.isClosed.measurableSet]
    refine (PC1_isCompact_preimage hK' ?_).measure_lt_top
    rintro _ ⟨z, -, rfl⟩
    exact hs z.2
  refine ⟨?_, inferInstance, inferInstance, G, ?_, PC1_memLpLoc_mono hTQ hflux, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hfin] with x hx
    exact ⟨PC1_sub_ne_bot hx.1 c, PC1_sub_ne_top hx.2 c⟩
  · refine PC1_memSobolevLoc_congr ?_
      (PC1_memSobolevLoc_add_const (PC1_memSobolevLoc_mono hTQ hG) (-c))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hfin] with x hx
    obtain ⟨a, ha⟩ : ∃ a : ℝ, u x = a := ⟨(u x).toReal, (EReal.coe_toReal hx.2 hx.1).symm⟩
    change (u x).toReal + -c = (u x - (c : EReal)).toReal
    rw [ha, ← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe]
    ring
  · intro φ hφ hφc hφT
    have z : ∀ x ∈ (Q : Set (Fin n → ℝ)) \ (T : Set (Fin n → ℝ)),
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := fun x hx => by
      have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx.2 (hφT (tsupport_fderiv_subset ℝ h'))
      rw [image_eq_zero_of_notMem_tsupport hx']
      simp [dot]
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm hs z,
      hid φ hφ hφc (hφT.trans hs),
      PC1_integral_val Q μ φ, PC1_integral_val T _ φ, hmapT,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (hφT h')]

/-- The Wolff potential is monotone in the masses of the balls it integrates. -/
theorem PC1_wolff_mono {n : ℕ} {p : ℝ} (hp : 1 < p) {m₁ m₂ : Measure (Fin n → ℝ)}
    {x : Fin n → ℝ} {R : ℝ}
    (h : ∀ t ∈ Set.Ioo 0 R, m₁ {y | len (y - x) < t} ≤ m₂ {y | len (y - x) < t}) :
    wolff p hp m₁ x R ≤ wolff p hp m₂ x R := by
  unfold wolff
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have hq : 0 ≤ 1 / (p - 1) := by
    have : 0 < p - 1 := by linarith
    positivity
  exact ENNReal.div_le_div_right
    (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (h t ht) _) hq) _

end PLaplace

end PC1_helpers

open MeasureTheory Filter Topology

namespace PLaplace

/-- For `2 < p < n`, a structural strictly monotone field on the open `Q` and a superharmonic `u`
on `Q` with Riesz measure `μ`, every compact `K ⊆ Q` on which `u ≤ k` for a real `k` carries a
restriction `σ = (ext μ)|K` of finite Wolff energy `E(p, σ, ρ)` at some `ρ > 0`. -/
theorem exists_finite_wolffEnergy_restrict_compact {n : ℕ} (p : ℝ) (hp : 2 < p)
    (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (u : (Fin n → ℝ) → EReal) (μ : Measure Q) (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ) (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) (k : ℝ) (hk : ∀ y ∈ K, u y ≤ (k : EReal)) :
    ∃ ρ : ℝ, 0 < ρ ∧ wolffEnergy p (by linarith) ((μ.map Subtype.val).restrict K) ρ < ⊤ := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, ?_⟩
    rw [hKe, Measure.restrict_empty]
    simp [wolffEnergy]
  have hlf : IsLocallyFiniteMeasure μ := hμ.2.2.1
  -- Step 1: a uniform radius and a lower bound on the closed `3ρ`-neighbourhood of `K`.
  obtain ⟨δ, hδ, hδQ⟩ := hK.exists_cthickening_subset_open Q.isOpen hKQ
  have hL : IsCompact (Metric.cthickening δ K) := hK.cthickening
  have hLne : (Metric.cthickening δ K).Nonempty := hKne.mono (Metric.self_subset_cthickening K)
  obtain ⟨a, haL, hamin⟩ := (hu.2.2.2.1.mono hδQ).exists_isMinOn hLne hL
  obtain ⟨y₀, hy₀⟩ := hKne
  have hab : u a ≠ ⊥ := hu.2.2.1 a (hδQ haL)
  have hat : u a ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top k)
    ((isMinOn_iff.1 hamin y₀ (Metric.self_subset_cthickening K hy₀)).trans (hk y₀ hy₀))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, u a = c := ⟨(u a).toReal, (EReal.coe_toReal hat hab).symm⟩
  have hcL : ∀ z ∈ Metric.cthickening δ K, (c : EReal) ≤ u z := fun z hz => by
    rw [← hc]
    exact isMinOn_iff.1 hamin z hz
  obtain ⟨ρ, hρ, h3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 3 * ρ = δ := ⟨δ / 3, by positivity, by ring⟩
  have hball : ∀ y ∈ K,
      (euclidBall y (3 * ρ) : Set (Fin n → ℝ)) ⊆ Metric.cthickening δ K := fun y hy z hz => by
    have hz' : len (z - y) < 3 * ρ := hz
    refine Metric.mem_cthickening_of_dist_le z y δ K hy ?_
    rw [dist_eq_norm]
    linarith [PLaplace.norm_le_len (z - y)]
  -- Step 2: the pointwise bound from the Wolff lower bound.
  obtain ⟨C, hC1, hW⟩ := exists_wolff_le_value (n := n) p hp hpn ν Λ hν hΛ
  have hpt : ∀ y ∈ K, wolff p (by linarith) (μ.map Subtype.val) y ρ ≤
      ENNReal.ofReal (C * (k - c)) := by
    intro y hy
    have hTL := hball y hy
    have hTQ : euclidBall y (3 * ρ) ≤ Q := SetLike.coe_subset_coe.1 (hTL.trans hδQ)
    have hyT : y ∈ (euclidBall y (3 * ρ) : Set (Fin n → ℝ)) := by
      change len (y - y) < 3 * ρ
      have h0 : len (y - y) = 0 := by simp [len, dot]
      rw [h0]
      linarith
    have hyb : u y ≠ ⊥ := hu.2.2.1 y (hKQ hy)
    have hyt : u y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top k) (hk y hy)
    have hsh := PC1_isSuperharmonic_sub hTQ hν hΛ hb hm hu c
      (PLaplace.isPreconnected_ball y (by linarith)) hyT hyt
    have hR := PC1_isRieszMeasure_restrict hTQ hμ c
    have hnn : ∀ z ∈ (euclidBall y (3 * ρ) : Set (Fin n → ℝ)), 0 ≤ u z - (c : EReal) :=
      fun z hz => (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top c))
        (Or.inr (EReal.coe_ne_bot c))).2 (hcL z (hTL hz))
    have h : ((wolff p (by linarith)
        ((Measure.comap ((↑) : euclidBall y (3 * ρ) → Fin n → ℝ)
          (μ.map ((↑) : Q → Fin n → ℝ))).map ((↑) : euclidBall y (3 * ρ) → Fin n → ℝ))
        y ρ : ENNReal) : EReal) ≤ (C : EReal) * (u y - (c : EReal)) :=
      hW Q b hb hm y ρ hρ hTQ _ _ hsh hR hnn
    obtain ⟨a', ha'⟩ : ∃ a' : ℝ, u y = a' := ⟨(u y).toReal, (EReal.coe_toReal hyt hyb).symm⟩
    have hak : a' ≤ k := by
      have := hk y hy
      rw [ha'] at this
      exact EReal.coe_le_coe_iff.1 this
    rw [ha', ← EReal.coe_sub, ← EReal.coe_mul] at h
    have hreal : C * (a' - c) ≤ C * (k - c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((wolff p (by linarith)
        ((Measure.comap ((↑) : euclidBall y (3 * ρ) → Fin n → ℝ)
          (μ.map ((↑) : Q → Fin n → ℝ))).map ((↑) : euclidBall y (3 * ρ) → Fin n → ℝ))
        y ρ : ENNReal) : EReal) ≤ ((ENNReal.ofReal (C * (k - c)) : ENNReal) : EReal) := by
      rw [EReal.coe_ennreal_ofReal]
      exact h.trans (EReal.coe_le_coe_iff.2 (hreal.trans (le_max_left _ _)))
    refine le_trans (PC1_wolff_mono _ fun t ht => ?_) (EReal.coe_ennreal_le_coe_ennreal_iff.1 h2)
    have hsub : {z | len (z - y) < t} ⊆ (euclidBall y (3 * ρ) : Set (Fin n → ℝ)) := by
      intro z hz
      have hz' : len (z - y) < t := hz
      change len (z - y) < 3 * ρ
      linarith [ht.2]
    rw [PC1_map_comap_val, Measure.restrict_eq_self _ hsub]
  -- Step 3: integrate the uniform bound against the finite measure `σ`.
  refine ⟨ρ, hρ, ?_⟩
  unfold wolffEnergy
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (C * (k - c))) ?_) ?_
  · exact ae_restrict_of_forall_mem hK.measurableSet fun y hy =>
      (PC1_wolff_mono _ fun t _ => Measure.le_iff'.1 Measure.restrict_le_self _).trans
        (hpt y (by exact hy))
  · rw [lintegral_const, Measure.restrict_apply_univ,
      Measure.map_apply continuous_subtype_val.measurable hK.measurableSet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (PC1_isCompact_preimage hK hKQ).measure_lt_top

end PLaplace

end
