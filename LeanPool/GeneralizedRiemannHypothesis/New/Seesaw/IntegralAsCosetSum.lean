/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Periods.UnfoldingStep

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Unfolded periods as finite sums with controlled denominators (see
New.Seesaw.SeesawTheorem).

This file: Finite coset cut with multiplicities dividing powers of q; period as weighted finite
sum. -/

@[expose] public section

namespace GRH

open MeasureTheory Measure Subgroup QuotientGroup MulAction Set Pointwise ProbabilityTheory


variable {H} [Group H] {S A J : Subgroup H} (T : Finset (H ⧸ J)) {E ι X} [Field E] [CMType E]
  [Fintype ι] [Fintype X] {s ε N} {V : Space E ι ε} {Y : Grading V N X s}

variable (S A) in
/-- The number of cosets r(S ∩ A) in S with t in the translate rT, counted as zero if infinite. -/
noncomputable def coverMultiplicity t := (mk (s := A.subgroupOf S) '' {r | r⁻¹ • t ∈ T}).ncard

lemma coverMultiplicity_smul (p : S) t : coverMultiplicity S A T (p • t) =
  coverMultiplicity S A T t := by rw [coverMultiplicity, ← ncard_smul_set p⁻¹,
  ← image_smul_comm] <;> simp [coverMultiplicity, ← preimage_smul, mul_smul]

/-- Let J ≤ A be levels, A ≤ B, D ⊆ B compact, W ⊆ SD; each x ∈ D has n with (xux⁻¹)^{qⁿ} ∈ A
for all u ∈ J. Some finite (S ∩ A)-stable T ⊆ B/J has `coverMultiplicity` dividing a power of
q on T and on W. -/
lemma exists_cut_coverMultiplicity_dvd {S A J : Subgroup (Gf E ι)} [k : IsLevel A] [o : IsLevel J]
  (l : J ≤ A) {D q B} (cD : IsCompact D) {W : _ → _} (b : A ≤ B) (hD : ∀ x ∈ D, x ∈ B ∧ ∃ n,
  ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A) (hW : ∀ x, W x → ∃ r ∈ S, r * x ∈ D) : ∃ T : Finset (_ ⧸ J),
  (∀ p : S, ↑p ∈ A → ∀ t, t ∈ T ↔ p • t ∈ T) ∧ (∀ ⦃x⦄, ↑x ∈ T → x ∈ B) ∧ ∀ x, ↑x ∈ T ∨ W x → ∃ j,
  coverMultiplicity S A T x ∣ q ^ j := ((mk '' D).exists_subset_bijOn (orbit S)).elim fun C ⟨hC, _,
  i, u⟩ ↦ (Finite.exists_finset (s := {t | ∃ p : S, ↑p ∈ A ∧ p⁻¹ • t ∈ C})
  ((finite_quotient_image_of_isCompact o.isOpen (k.isCompact.mul cD)).subset fun t ⟨p, h,
  a⟩ ↦ (hC a).elim fun d e ↦ ⟨_, ⟨p, h, d, e.1, rfl⟩, eq_inv_smul_iff.1 e.2⟩)).imp fun T m ↦ by
  simp_rw [m]
  use fun p _ _ ↦ (toPerm p).exists_congr (by simp_all [mul_mem_cancel_left, mul_smul]), fun x
    ⟨r, hr, h⟩ ↦ (hC h).elim fun d ⟨h, e⟩ ↦ by
    simpa [mul_mem_cancel_left, b hr, *] using b (l (QuotientGroup.eq.1 e)), fun y h ↦ ?_
  let ⟨_, ht, e⟩ := h.elim (fun ⟨r, h⟩ ↦ ⟨_, h.2, by simp⟩)
    (hW y · |>.elim fun r h ↦ u ⟨_, ⟨_, h.2, rfl⟩, orbit_smul (⟨r, h.1⟩ : S) (mk y)⟩)
  obtain ⟨⟨r, e⟩, x, hx, rfl⟩ := orbit_eq_iff.1 e.symm, hC ht
  have := FiniteIndex.mk (relIndex_comap_ne_zero S.subtype ((k.isCompact.smul (ConjAct.toConjAct
    x)).relIndex_ne_zero (K := MulAut.conj x • A) k.isOpen) ∘ relIndex_eq_zero_of_le_right
    (K := stabilizer S (mk x)) fun r h ↦ ⟨_, l (QuotientGroup.eq.1 h.symm), by simp⟩)
  erw [← e, coverMultiplicity_smul, coverMultiplicity,
    (image_subset_iff.2 fun r h ↦ ?_).antisymm (b := orbit (stabilizer S
    (mk x)) (mk 1)) fun _ ⟨r, e⟩ ↦ ⟨_, (r * 1)⁻¹.property.symm.subst ((m _).2 ⟨1, by simpa⟩), e⟩,
    ← index_stabilizer, congr(($(stabilizer_quotient (A.comap _)).subgroupOf _).index)]
  exacts [.imp (fun _ ↦ (index_dvd_of_le (normalCore_le _)).trans) (isPGroup_iff_card_dvd_pow.1
    (Quot.ind fun b ↦ (hD x hx).2.imp fun n h ↦ (eq_one_iff _).2 fun c ↦ by
    simpa using! h _ (QuotientGroup.eq.1 (c * b * c⁻¹).property.symm))), ((m _).1 h).elim fun p ⟨_,
        e⟩ ↦
      ⟨⟨_, i (by rwa [mul_smul]) ht (by simp)⟩⁻¹, QuotientGroup.eq.2 (by simpa)⟩]

/-- For a measurable subgroup J and a left invariant measure μ, the union of a finite non-empty
set s of left cosets of J has measure |s|·μ(J). -/
lemma measure_union_cosets [MeasurableSpace H] [MeasurableMul H] {μ} [IsMulLeftInvariant μ]
    (h : @MeasurableSet H _ J) {s} (f : ncard s ≠ 0) : μ (mk (s := J) ⁻¹' s) = s.ncard * μ J := by
  lift s to Finset (H ⧸ J) using finite_of_ncard_ne_zero f
  rw [← sum_measure_preimage_singleton, Finset.sum_eq_card_nsmul (b := μ J)] <;>
    simp [forall_mk, preimage, eq_class_eq_leftCoset, h.const_smul, -measurableSet_setOfPred]

/-- Let `A` and `J` be levels in the finite adelic unitary group `Gf E ι`, let `η` be a left
invariant measure on the subgroup `S` giving `S ⊓ A` mass one, and let the finite set `T` of cosets
of `J` be stable under `S ⊓ A`. Let `m x = coverMultiplicity S A T x` be the number of classes of
`r ∈ S` modulo `S ⊓ A` with `r⁻¹ • x ∈ T`. The function equal to `1 / m` on `T` and zero off `T`,
evaluated at `u⁻¹ • t` and integrated over `u` in `S` against `η`, gives one if `m t ≠ 0` and zero
otherwise. -/
private lemma lintegral_indicator_inv_coverMultiplicity {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J] {T : Finset (Gf E ι ⧸ J)} {η : Measure S} [IsMulLeftInvariant η]
    (hη : η (A.subgroupOf S) = 1)
    (hT : ∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) (t : Gf E ι ⧸ J) :
    ∫⁻ u : S, (indicator T (fun x : Gf E ι ⧸ J ↦ (coverMultiplicity S A T x : NNReal)⁻¹) (u⁻¹ • t) :
      NNReal) ∂η =
      {x : Gf E ι ⧸ J | coverMultiplicity S A T x ≠ 0}.indicator 1 t := by
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  set R : Set S := {u | u⁻¹ • t ∈ T}
  have hR_meas : MeasurableSet R := (T.finite_toSet.isClosed.preimage
    ((continuous_subtypeVal.comp continuous_inv).smul continuous_const)).measurableSet
  -- The multiplicity is constant on the orbit of `t`, so the integrand is the constant
  -- `1 / coverMultiplicity S A T t` on `R` and zero off `R`.
  trans ((coverMultiplicity S A T t : NNReal)⁻¹ : NNReal) * η R
  · rw [← lintegral_indicator_const hR_meas]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u⁻¹ • t ∈ T <;> simp [R, hu, coverMultiplicity_smul]
  by_cases h_ne : coverMultiplicity S A T t ≠ 0
  · -- `R` is a union of `coverMultiplicity S A T t` cosets of `S ⊓ A`, each of mass one.
    have hR_sat : R = QuotientGroup.mk (s := A.subgroupOf S) ⁻¹' (QuotientGroup.mk '' R) := by
      refine (subset_preimage_image _ R).antisymm fun r ⟨s, hs, hsr⟩ ↦ ?_
      have h_mem : r⁻¹ * s ∈ A.subgroupOf S := QuotientGroup.eq.mp hsr.symm
      simpa [R, mul_smul] using (hT (r⁻¹ * s) h_mem _).mp hs
    have hR_mass : η R = coverMultiplicity S A T t := by
      rw [hR_sat, measure_union_cosets hA.isOpen.preimage_val.measurableSet h_ne, hη, mul_one,
        coverMultiplicity]
    simp [hR_mass, h_ne, ENNReal.inv_mul_cancel]
  · simp [not_not.mp h_ne]

/-- Let `J` be a level in the finite adelic unitary group `Gf E ι` (an open subgroup of the group
`stdLevel E ι` of integral points, which has volume one), `T` a finite set of cosets of `J`, and
`c`, `b` functions on `Gf E ι ⧸ J`. The integral over `Gf E ι` of `c • b` cut off to `T` is its sum
over `T` divided by the index `stdLevelIndex J` of `J` in `stdLevel E ι`. -/
private lemma integral_indicator_smul_quotient {J : Subgroup (Gf E ι)} [hJ : IsLevel J]
    (T : Finset (Gf E ι ⧸ J)) (c : Gf E ι ⧸ J → NNReal) (b : Gf E ι ⧸ J → ℂ) :
    ∫ g : Gf E ι, indicator T c (g : Gf E ι ⧸ J) • b g =
      (stdLevelIndex J : ℂ)⁻¹ * ∑ t ∈ T, c t * b t := by
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  have h_index : stdLevelIndex J ≠ 0 := isCompact_Kf.relIndex_ne_zero hJ.isOpen
  -- `stdLevel E ι` has volume one, so `J` has volume one over its index.
  have h_vol : volume (J : Set (Gf E ι)) = (↑(stdLevelIndex J))⁻¹ := by
    simpa [inter_eq_left.mpr hJ.le, stdLevelIndex] using
      measure_inter_eq_inv_relIndex (H := J) isCompact_Kf hJ.isOpen volume (by simp)
  -- Push forward to `Gf E ι ⧸ J`, where each point has mass `volume J`.
  set μ : Measure (Gf E ι ⧸ J) := volume.map QuotientGroup.mk with hμ
  have h_mass (t : Gf E ι ⧸ J) : μ {t} = (↑(stdLevelIndex J))⁻¹ := by
    simp [hμ, map_apply measurable_coe, measure_union_cosets hJ.isOpen.measurableSet, h_vol]
  have h_int : IntegrableOn (fun t : Gf E ι ⧸ J ↦ c t • b t) T μ := by
    rw [← biUnion_of_singleton (T : Set (Gf E ι ⧸ J))]
    exact (integrableOn_finite_biUnion T.finite_toSet).2 fun t _ ↦
      integrableOn_singleton (hx := by simp [h_mass, h_index.pos])
  calc
    _ = ∫ t : Gf E ι ⧸ J, indicator T c t • b t ∂μ :=
      (integral_map measurable_coe.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))).symm
    _ = ∫ t in T, c t • b t ∂μ := by
      simp only [← indicator_smul_apply_left, integral_indicator T.measurableSet]
    _ = _ := by
      rw [setIntegral_finset _ h_int, T.mul_sum]
      simp [real_def, h_mass, NNReal.smul_def]

omit [Fintype X] in
/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of `G E ε`
with Haar measure `haar`, and `Y.besselFin` the group of `u ∈ Gf E ι` with `(1, u)` in
`Y.besselGroup`. Let `β` be measurable on `G E ε`, of integral one over each orbit of
`Y.besselGroup`, let `η` be a left invariant measure on `Y.besselFin`, and let `φ` be measurable on
`Gf E ι`. The integral of the weight `g ↦ (∫ u, β (g.1, u) ∂η) * φ g.2` over the orbit of `t` under
`Y.besselGroup` is the integral of `u ↦ φ (u⁻¹ * t.2)` against `η`. -/
private lemma lintegral_besselGroup_cutoff_mul {β : G E ε → ENNReal} (hβ_meas : Measurable β)
    (hβ : ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1) (η : Measure Y.besselFin)
    [SFinite η] [IsMulLeftInvariant η] {φ : Gf E ι → ENNReal} (hφ : Measurable φ) (t : G E ε) :
    ∫⁻ r : Y.besselGroup, (∫⁻ u : Y.besselFin, β ((r * t : G E ε).1, u) ∂η) * φ (r * t : G E ε).2
        ∂haar =
      ∫⁻ u : Y.besselFin, φ ((u : Gf E ι)⁻¹ * t.2) ∂η :=
  -- Substitute `r ↦ (1, u⁻¹) * r`, then `u ↦ r.2 * u`: this moves `r` from `φ` to `β`, whose orbit
  -- integral is one.
  calc
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ (r * t : G E ε).2 ∂haar ∂η := by
      rw [← lintegral_lintegral_swap (by fun_prop)]
      exact lintegral_congr fun r ↦ (lintegral_mul_const _ (by fun_prop)).symm
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ ((u : Gf E ι)⁻¹ * (r * t : G E ε).2) ∂haar ∂η := by
      refine lintegral_congr fun ⟨u, hu⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨(1, u⁻¹), Y.besselFin.inv_mem hu⟩ : Y.besselGroup)]
      simp [mul_assoc]
    _ = ∫⁻ r : Y.besselGroup, ∫⁻ u : Y.besselFin,
        β (r * (t.1, (u : Gf E ι))) * φ ((u : Gf E ι)⁻¹ * t.2) ∂η ∂haar := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun ⟨r, hr⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨r.2, Y.snd_mem_besselFin hr⟩ : Y.besselFin)]
      simp [mul_assoc, Prod.mul_def]
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun u ↦ ?_
      rw [lintegral_mul_const _ (by fun_prop), hβ, one_mul]

omit [Fintype X] in
/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of the
adelic unitary group `G E ε = GInf E ε × Gf E ι`, and `Y.ratBessel` the rational points of that
subgroup. Let `w` be a measurable weight on `G E ε` such that the integral of `r ↦ w (r * t)` over
`Y.besselGroup`, against its Haar measure `haar`, is one for `t` in the measurable set `U` and zero
otherwise. Let `f` vanish off `U` and be measurable, left invariant (`FixesLeft`) under
`Y.ratBessel` and integrable on the quotient of `G E ε` by it. Then the integral of `f` over this
quotient is the `w`-weighted integral over `t` of the period of `r ↦ f (r * t)` over `Y.besselGroup`
modulo `Y.ratBessel`. -/
private lemma integral_quotMeasure_eq_integral_withDensity {w : G E ε → ENNReal} (hw : Measurable w)
    {U : Set (G E ε)} (hU : MeasurableSet U)
    (h_orbit : ∀ t : G E ε, ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t)
    {f : G E ε → ℂ} (hf_meas : Measurable f) (hf_rat : Y.ratBessel.FixesLeft f)
    (hf_int : Integrable f Y.ratBessel.qms) (hf_supp : ∀ g : G E ε, g ∉ U → f g = 0) :
    ∫ g : G E ε, f g ∂Y.ratBessel.qms =
      ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w := by
  let _ : Fintype X := Fintype.ofInjective (Y.indexEquiv ∘ Sum.inl)
    (Y.indexEquiv.injective.comp Sum.inl_injective)
  -- The map `(t, r) ↦ r * t` carries the weighted measure times Haar measure to the measure on `U`.
  have h_push : MeasurePreserving (fun p : G E ε × Y.besselGroup ↦ (p.2 : G E ε) * p.1)
      ((volume.withDensity w).prod haar) (volume.restrict U) := by
    rw [← withDensity_indicator_one hU, ← funext h_orbit]
    simpa only [Measure.inv_eq_self, Subgroup.smul_def, smul_eq_mul] using
      measurePreserving_smul_prod (ν := (haar : Measure Y.besselGroup)) (μ := volume) hw
  have h_restrict :
      Y.ratBessel.qms.restrict U = Y.ratBessel.qms (volume.restrict U) :=
    restrict_withDensity' U _
  -- Unfold in stages along the inclusion of `Y.besselGroup`, with `h_push` as the fibration.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp, h_restrict]
  refine (integral_quotMeasure_stages _ haar id Y.besselGroup.subtype_injective h_push
    (map_subgroupOf_eq_of_le inf_le_right) hf_meas hf_rat ?_).2
  simpa only [h_restrict] using hf_int.restrict (s := U)

/-- For a product weight `α g.1 * ψ g.2` on `G E ε = GInf E ε × Gf E ι`, the weighted integral of a
product function `a g.1 * b g.2` is the product of the weighted integrals over the two factors. -/
private lemma integral_withDensity_mul_eq_mul {α : GInf E ε → ENNReal} (hα : Measurable α)
    {ψ : Gf E ι → NNReal} (hψ : Measurable ψ) (a : GInf E ε → ℂ) (b : Gf E ι → ℂ) :
    ∫ t : G E ε, a t.1 * b t.2 ∂volume.withDensity (fun g : G E ε ↦ α g.1 * ψ g.2) =
      (∫ g : GInf E ε, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g := by
  change (∫ t : G E ε, a t.1 * b t.2 ∂((volume : Measure (GInf E ε)).prod volume).withDensity
    (fun g : G E ε ↦ α g.1 * ψ g.2)) = _
  rw [← prod_withDensity hα hψ.coe_nnreal_ennreal, integral_prod_mul,
    integral_withDensity_eq_integral_smul hψ]

omit [Fintype X] in
/-- For a level A and a on G_∞, one κ gives ∫_{B(E⁺)∖G} f = κ∑_{t∈T} b(t)/mult(t),
B = `Grading.besselGroup`, for all integrable f = Py (`Grading.IsGeneric` P, y automorphic), levels
J and finite (A ∩ B_f)-stable T ⊆ G_f/J, if mult ≠ 0 where f ≠ 0 and ∫_{[B]}
f(ρt)dρ = [K₀:J]a(t_∞)b(t_f) for t_f ∈ T.

Unfolded periods as finite sums with controlled denominators. -/
lemma Grading.exists_integral_eq_sum_over_cut [WeilData E]
    A [k : IsLevel A] (a : _ → ℂ) : ∃ κ, ∀ {P y J T}
  [IsLevel J] (b : _ ⧸ J → ℂ), Y.IsGeneric P → V.IsAutomorphic y → let f :=
    P * y; Integrable f Y.ratBessel.qms → (∀ p : Y.besselFin, ↑p ∈ A → ∀ t, t ∈ T ↔ p • t ∈ T) →
    (∀ g, f g ≠ 0 → coverMultiplicity Y.besselFin A T g.2 ≠ 0) →
    (∀ t, t.2 ∈ T → ∫ r, f (r * t) ∂Y.besselMeasure = stdLevelIndex J * (a t.1 * b t.2)) →
    Y.ratBessel.qms[f] = κ * ∑ t ∈ T, (↑(coverMultiplicity Y.besselFin A T t))⁻¹ * b t := by
  let _ : Fintype X := Fintype.ofInjective (Y.indexEquiv ∘ Sum.inl)
    (Y.indexEquiv.injective.comp Sum.inl_injective)
  -- From a cutoff `β` for `Y.besselGroup` acting on `G E ε` we build a weight `α g.1 * ψ g.2`
  -- whose integral over each orbit is `1` on `U = {coverMultiplicity ≠ 0}` and `0` off it.
  -- Unfolding in stages turns the integral into the weighted integral of the period; this
  -- factors, and the finite part is a sum over `T`.
  -- `η` is the Haar measure on `Y.besselFin` that gives `Y.besselFin ⊓ A` mass one.
  let K : TopologicalSpace.PositiveCompacts Y.besselFin :=
    ⟨⟨A.subgroupOf Y.besselFin, k.isCompact.preimage_val⟩,
      ⟨1, k.isOpen.preimage_val.interior_eq.ge A.one_mem⟩⟩
  let η : Measure Y.besselFin := haarMeasure K
  obtain ⟨β, hβ_meas, hβ⟩ : ∃ β : G E ε → ENNReal, Measurable β ∧
      ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1 :=
    (hasCutoff_of_proper : HasCutoff (haar : Measure Y.besselGroup) (G E ε)).out
  let α (g : GInf E ε) : ENNReal := ∫⁻ u : Y.besselFin, β (g, u) ∂η
  refine ⟨∫ g, a g ∂volume.withDensity α, ?_⟩
  intro P y J T hJ b hp hy f hf_int hT_stable hf_supp h_period
  have hf_cont : Continuous f := hp.continuous.mul hy.continuous
  have hf_rat : Y.ratBessel.FixesLeft f := by
    intro g hg t
    change P (g * t) * y (g * t) = P t * y t
    rw [hp.rat_mul g hg t, hy.rat_mul g hg.1 t]
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  let ψ : Gf E ι ⧸ J → NNReal :=
    indicator T fun t ↦ (coverMultiplicity Y.besselFin A T t : NNReal)⁻¹
  have hψ_meas : Measurable fun g : Gf E ι ↦ ψ g := Continuous.measurable (by fun_prop)
  let w (g : G E ε) : ENNReal := α g.1 * ψ g.2
  have hw_meas : Measurable w := by fun_prop
  let U : Set (G E ε) := {g | coverMultiplicity Y.besselFin A T g.2 ≠ 0}
  have hU : MeasurableSet U := (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have h_orbit (t : G E ε) : ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t :=
    calc
      _ = ∫⁻ u : Y.besselFin, ψ (u⁻¹ • (t.2 : Gf E ι ⧸ J)) ∂η :=
        lintegral_besselGroup_cutoff_mul hβ_meas hβ η hψ_meas.coe_nnreal_ennreal t
      _ = _ := lintegral_indicator_inv_coverMultiplicity haarMeasure_self hT_stable t.2
  have h_index : stdLevelIndex J ≠ 0 := isCompact_Kf.relIndex_ne_zero hJ.isOpen
  have h_finite_part : ∫ g : Gf E ι, ψ g • b g = (stdLevelIndex J : ℂ)⁻¹ *
      ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t :=
    (integral_indicator_smul_quotient T _ b).trans (by simp)
  calc
    _ = ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w :=
      integral_quotMeasure_eq_integral_withDensity hw_meas hU h_orbit hf_cont.measurable hf_rat
        hf_int fun g hg ↦ not_imp_comm.1 (hf_supp g) hg
    -- The weight vanishes unless `t.2 ∈ T`, where `h_period` gives the period.
    _ = ∫ t : G E ε, (stdLevelIndex J : ℂ) * (a t.1 * b t.2) ∂volume.withDensity w := by
      refine integral_congr_ae ((ae_withDensity_iff hw_meas).2 (.of_forall fun t ht ↦ ?_))
      exact h_period t (by_contra fun h ↦ ht (by simp [w, ψ, h]))
    _ = stdLevelIndex J * ((∫ g, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g) := by
      rw [integral_const_mul, integral_withDensity_mul_eq_mul (by fun_prop) hψ_meas a fun g ↦ b g]
    _ = _ := by
      rw [h_finite_part]
      field_simp

end GRH
