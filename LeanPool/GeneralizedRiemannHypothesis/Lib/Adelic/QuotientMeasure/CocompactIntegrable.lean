/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.QuotientMeasure.IwasawaIntegration

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Unfolding quotient integrals in stages; pushing quotient measures along surjections.
Unfolding a sum over an orbit or block to the stabiliser quotient. Quotient integral vanishes when
averaging eigenvalue differs from modulus, or nontrivial phase. Continuous invariant functions for
cocompact subgroups are integrable; cocompactness of products. -/

@[expose] public section

namespace GRH

open ENNReal Function MeasureTheory MulAction ProbabilityTheory Topology
  MeasureTheory.Measure

variable {G H V} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Γ : Subgroup G} [DiscreteTopology Γ] (Λ : Subgroup H)
  [DiscreteTopology Λ] (μ : Measure G) [IsHaarMeasure μ] (ν : Measure H) [IsHaarMeasure ν]

section

attribute [local simp ←] map_mul mul_assoc

/-- Let π : H → G be a continuous surjective homomorphism of locally compact groups with
bi-invariant Haar measures, Λ ⊂ H, Γ ⊂ G discrete, π(Λ) ⊂ Γ. Some real c gives ∫_{Λ\H} F∘π =
c ∫_{Γ\G} F for all measurable left Γ-invariant F. -/
lemma exists_integral_quotMeasure_push [μ.IsMulRightInvariant] [ν.IsMulRightInvariant] {π : H →* G}
    (hπ : Continuous π) (hs : Surjective π) (hΛ : Λ ≤ Γ.comap π) : ∃ c :
    ℝ, ∀ F, Measurable F → Γ.FixesLeft F → ∫ r, F (π r) ∂Λ.qms ν = (c • (Γ.qms μ)[F] : V) :=
    (exists_eq_smul_haar μ ⟨hs.forall.2 fun a ↦ ext_of_lintegral _ fun f _ ↦ by
    simp (disch := fun_prop) only
      [id_eq, subgroup_smul_def, smul_eq_mul, lintegral_map, lintegral_prod, lintegral_count]
    exact .trans (by grind) (identDistrib_orbitMeasure_mul_right a fun ⟨δ, h⟩ r ↦ .trans
      (by simp [map_mul]) (Equiv.tsum_eq (.mulRight ⟨_, hΛ h⟩) _)).lintegral_eq⟩).imp'
  (·.toReal) fun _ e F hF _ ↦ (identDistrib_orbitMeasure_of_unfold (.id (@count Γ _)) ⟨by fun_prop,
  e⟩ hF (by fun_prop) (by simpa)).integral_eq.symm.trans (by simp)

/-- Unfolding in stages. Let i : H → G be injective, Λ and Γ = i(Λ) discrete, ν Haar on H, m
s-finite, (z,h) ↦ i(h)T(z) carry m × ν to μ. For measurable Γ-invariant F integrable on Γ\G,
z ↦ ∫_{Λ\H} F(i(h)T(z)) is m-integrable with integral ∫_{Γ\G} F. -/
lemma integral_quotMeasure_stages {Z} [MeasurableSpace Z] {m μ} [@SFinite Z _ m] (T : Z → G) {i :
  H →* G} (hi : Injective i) (h : MeasurePreserving (fun p ↦ i p.2 * T p.1) (m.prod ν) μ) (hΓ :
  Λ.map i = Γ) {F : G → V} (hF : Measurable F) (hi' : Γ.FixesLeft F) (hI : Integrable F (Γ.qms μ)) :
  let f x := ∫ h, F (i h * T x) ∂Λ.qms ν
  Integrable f m ∧ (Γ.qms μ)[F] = integral m f := (fun I ↦ have J := I.integrable_snd hI
  ⟨J.integral_prod_left, I.integral_eq ▸ integral_prod _ J⟩) (identDistrib_orbitMeasure_of_unfold
  (measurePreserving_count ((Λ.equivMapOfInjective _ hi).trans (.subgroupCongr hΓ)).toEquiv)
  (by simpa [subgroup_smul_def] using! h.comp (.comp (.prod (.id _) measurePreserving_orbitMeasure)
  (measurePreserving_prodAssoc ..))) hF h.measurable (by simpa))

/-- Unfolding in stages: i : L × H → G closed, L, H unimodular, Λ ⊂ H discrete, Γ = i(Λ), Re ρ ≥ 0,
nonzero near a point. Some R ≠ 0 gives ∫_{Γ\G} F = Rc for continuous integrable F whenever each g
has k in L × H with ∫_L ∫_{Λ\H} F(lakg) = ρ(g)c. -/
lemma exists_integral_stages_eq_mul {L} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [PolishSpace L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L] κ [IsHaarMeasure κ]
  [κ.IsMulRightInvariant] [ν.IsMulRightInvariant] (i : L × H →* G) (hi : IsClosedEmbedding i) {g₀}
  (ρ : _ → ℂ) (h₀ : ∀ g, 0 ≤ (ρ g).re) (h₁ : ∀ᶠ g in 𝓝 g₀, (ρ g).re ≠ 0) : let Γ := Λ.map (i.comp
  (.inr ..)); ∃ R ≠ 0, ∀ F, Continuous F → Γ.FixesLeft F → Integrable F (Γ.qms μ) → ∀ c, (∀ g,
  ∃ k, ∫ l, ∫ a, F (i (l, a) * (i k * g)) ∂Λ.qms ν ∂κ = ρ g * c) → (Γ.qms μ)[F] = R * c := by
  intro Γ
  let := compHom G i
  obtain ⟨_ : SMulInvariantMeasure (L × H) G μ, _, j⟩ := ⟨by simp [compHom_smul_def]⟩,
    properSMul_of_isClosedEmbedding (X := G) i hi (by
        tauto), hi.toIsEmbedding.comp (isEmbedding_prodMkRight 1)
  use update id 0 1 (orbitMeasure (κ.prod ν) μ)[ρ], by grind, fun F hF hΓ hI c h ↦ ?_
  obtain ⟨_ : DiscreteTopology Γ, _⟩ := (j.homeomorphImage Λ).discreteTopology, hi.measurable
  obtain ⟨I, J⟩ := integral_quotMeasure_stages _ _ (fun (g, y) ↦ i (y, 1) * g) j.injective (by
    simpa using! measurePreserving_orbitMeasure (c := hasCutoff_of_proper).comp
      (measurePreserving_prodAssoc _ κ ν)) rfl hF.measurable hΓ hI
  have K := I.integral_prod_left.div_const c
  have m u v g := (integral_mul_right_eq_self _ u).trans (congrArg _ (funext fun y ↦
    (identDistrib_orbitMeasure_mul_right v fun ⟨γ, h⟩ a ↦ .trans (by simp) (hΓ _ ⟨γ, h, rfl⟩ _)
    ).integral_eq) : _ = ∫ y, ∫ a, F (i (y, a) * g) ∂Λ.qms ν ∂κ)
  by_contra
  simp_all only [ne_eq, Subgroup.FixesLeft, ← mul_assoc, ← map_mul, Prod.exists,
    Prod.mk_mul_mk, exists_const, MonoidHom.coe_comp, comp_apply, MonoidHom.inr_apply, one_mul,
    mul_one, integral_prod, integral_mul_const, mul_eq_mul_right_iff, not_or, not_false_eq_true,
    mul_div_cancel_right₀]
  exact mem_closure_iff_frequently.1 (dense_of_ae_orbitMeasure (c :=
    hasCutoff_of_proper) (have := h <| i ·
      * ·; by aesop) ((integral_eq_zero_iff_of_nonneg h₀ K.re).1 (integral_re K ▸ by grind)) _) h₁

end

variable {Λ G : Type*} {Y} [Group Λ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MulAction Λ Y] [Countable Y] {i : Λ →* G} (hi : (⇑i).Injective) {Γ S : Subgroup G}
  [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
  (hS : S ≤ Γ) (hC : ∀ γ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S) (hD : ∀ y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C)
  {k : Y → G → ℂ} (hm : ∀ y, Measurable (k y)) (hk : ∀ γ y x, k (γ • y) (i γ * x) = k y x)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
/-- For a countable family of a.e. strongly measurable complex functions k_y with ∫ Σ_y |k_y| dν
finite, the integrals ∫ k_y dν are summable with sum ∫ Σ_y k_y dν. -/
lemma hasSum_integral_of_lintegral {ν : Measure G} (h : ∫⁻ x, tsum (‖k · x‖ₑ) ∂ν < ∞) (hm : ∀ y,
    AEStronglyMeasurable (k y) ν := by fun_prop) : HasSum (ν[k ·]) (∫ x, tsum (k · x) ∂ν) := by
  rw [lintegral_tsum (by fun_prop)] at h
  rw [integral_tsum hm h.ne, (Summable.of_eNorm (h.trans_le' _).ne).hasSum_iff]
  grw [eNorm_integral_le_lintegral_eNorm]

section

attribute [local simp] lintegral_map lintegral_prod lintegral_withDensity_eq_lintegral_mul
  subgroup_smul_def mul_smul Set.indicator mul_assoc

include hi hΓ hS hC hD hm hk in
/-- Unfolding over translates D of a block C: Λ ≅ Γ discrete, k measurable, equivariant, and for
y ∈ C, γy ∈ C iff γ ∈ S. If ∑_D|k_y| on Γ\G or ∑_C|k_y| on S\G has finite integral, ∑_C k_y
is integrable and ∫_{Γ\G}∑_D k_y = ∫_{S\G}∑_C k_y, also termwise. -/
lemma integral_tsum_block (h : ∫⁻ x, ∑' y : D, ‖k y x‖ₑ ∂Γ.qms μ < ∞ ∨ ∫⁻ x, ∑' y : C, ‖k y x‖ₑ
    ∂S.qms μ < ∞) : Integrable (∑' y : C, k y ·) (S.qms μ) ∧ ∫ x, ∑' y : D, k y x ∂Γ.qms μ = ∫ x, ∑'
    y : C, k y x ∂S.qms μ ∧ ∑' y : D, ∫ x, k y x ∂Γ.qms μ = ∫ x, ∑' y : C, k y x ∂S.qms μ := by
  let : MeasurableSpace Y := ⊤
  have := measurable_from_prod_countable_right (f := delta% k.uncurry) hm
  have I : IdentDistrib (fun (x, (y : D)) ↦ k y x) (fun (x, (y : C)) ↦ k y x) ((Γ.qms μ).prod
      count) ((S.qms μ).prod count) := ⟨by fun_prop, by fun_prop, ext_of_lintegral _ fun f _ ↦ by
    obtain ⟨⟨⟩, ⟨⟩⟩ := Classical.epsilon_spec (inf_of_le_right hS ▸ hasCutoff_count (_ ⊓ _)).out, hΓ
    simp (disch := fun_prop) only [lintegral_map, lintegral_prod, lintegral_count,
      lintegral_withDensity_eq_lintegral_mul, Pi.mul_apply,
      ← lintegral_orbitMeasure_lintegral (ν := @count i.range _) (μ := μ),
      subgroup_smul_def, smul_eq_mul]
    simp_all only [subgroup_smul_def, smul_eq_mul, lintegral_count,
      (tsum_subtype · fun y ↦ f <| k y ·), Set.indicator, ← ENNReal.tsum_mul_left, mul_ite,
      mul_zero, ← (i.ofInjective hi).tsum_eq, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      i.ofInjective_apply, ← tsum_comm.trans (tsum_congr (toPerm · |>.tsum_eq _)), toPerm_apply]
    congr!
    split
    · cases ‹_›
      rw [← ((i.ofInjective hi).symm.toEquiv.trans (.mulRight ‹_›)).tsum_eq,
        ← (S.inclusion_injective hS).tsum_eq]
      all_goals repeat aesop
    repeat aesop⟩
  have ⟨J, K⟩ := (inf_eq_sup.2 I.integrable_iff.eq).ge (by simpa (disch := fun_prop) [Integrable,
    HasFiniteIntegral, Measurable.aestronglyMeasurable])
  simpa [← integral_count_eq_tsum, ← integral_prod_symm _ J, integral_prod, *,
    K.integral_prod_left] using I.integral_eq

include hi hΓ hm hk in
/-- Unfolding over the orbit D of y, for Λ ≅ Γ discrete, S the stabiliser's image, k measurable,
equivariant. If ∫_{Γ\G} Σ_{z∈Y} |k_z| < ∞ or k_y is integrable on S\G, then it is, and
∫_{S\G} k_y = ∫_{Γ\G} Σ_{z∈D} k_z, also termwise. -/
lemma integral_tsum_orbit {y} (hy : (stabilizer Λ y).map i = S) (hD : ∀ z, z ∈ D ↔ y ∈ orbit Λ z) :
  S.FixesLeft (k y) ∧ (∫⁻ x, tsum (‖k · x‖ₑ) ∂Γ.qms μ < ∞ ∨ Integrable (k y) (S.qms μ) → Integrable
    (k y) (S.qms μ) ∧ ∫ x, ∑' z : D, k z x ∂Γ.qms μ = (S.qms μ)[k y] ∧ ∑' z : D, (Γ.qms μ)[k z] =
    (S.qms μ)[k y]) := by
  refine ⟨?_, fun hFin ↦ ?_⟩
  · subst hy
    rintro _ ⟨γ, hγ, rfl⟩ x
    rw [← hk γ y x, mem_stabilizer_iff.1 hγ]
  have stabLe : S ≤ Γ := hy ▸ hΓ ▸ (stabilizer Λ y).map_le_range i
  have block (γ : Λ) : ∀ z ∈ ({y} : Set Y), γ • z ∈ ({y} : Set Y) ↔ i γ ∈ S := by
    rw [← hy]
    simp [Subgroup.mem_map_iff_mem hi]
  have orbitBlock (z : Y) : z ∈ D ↔ ∃ γ : Λ, γ • z ∈ ({y} : Set Y) := by
    rw [hD z]
    simp [mem_orbit_iff]
  have finiteBlock : (∫⁻ x, ∑' z : D, ‖k z x‖ₑ ∂Γ.qms μ) < ∞ ∨
      (∫⁻ x, ∑' z : ({y} : Set Y), ‖k z x‖ₑ ∂S.qms μ) < ∞ := hFin.imp
    ((lintegral_mono fun x ↦ tsum_comp_le_tsum_of_injective
      Subtype.val_injective fun z ↦ ‖k z x‖ₑ).trans_lt)
    (fun hInt ↦ by simpa [HasFiniteIntegral] using hInt.hasFiniteIntegral)
  simpa using integral_tsum_block hi hΓ stabLe block orbitBlock hm hk finiteBlock

end

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] (μ : Measure G) [IsHaarMeasure μ] {Γ : Subgroup G}
  [DiscreteTopology Γ] {F : G → V} (hi : Γ.FixesLeft F) (hF : Continuous F) {H : Subgroup G}

/-- Let Γ ≤ H ≤ G, Γ discrete, H closed, μ left invariant, F continuous, left Γ-invariant. If ∫
F(s j(x,b) x) dκ(b) = aF(sx) for s in H (κ a probability, j(x,b) in H) and ∫_H f(h j(x,b))
dh = d∫_H f with d ≠ a, then ∫_{Γ\G} F dμ = 0. -/
lemma integral_quotMeasure_eq_zero_of_mean (hi : Γ.FixesLeft F) (hF :
  Continuous F) [@IsClosed G _ H] (le : Γ ≤ H)
  {C} [MeasurableSpace C] κ [@IsProbabilityMeasure C ‹_› κ] (j : G → C → H) (d : NNReal) (hd :
  ∀ x b, haar.map (· * j x b) = d • haar) {a : ℂ} (ha : a ≠ d) (h : ∀ s x, ∫ b, F (↑(s * j x b) *
  x) ∂κ = a • F (s * x)) (hj : ∀ x, Measurable (j x) := by fun_prop) : (Γ.qms μ)[F] = 0 := by
  obtain ⟨cutoff, measurableCutoff, integratesToOne⟩ : HasCutoff (H := H) haar.inv G :=
    inferInstance
  contrapose ha with nonzero
  borelize V
  let Δ : Subgroup H := Γ.subgroupOf H
  let σ : Measure H := Δ.qms haar
  have density : (fun x : G ↦ ∫⁻ s : H, cutoff (s • x) ∂(haar (G := H)).inv) =
      (fun _ ↦ (1 : ℝ≥0∞)) :=
    funext integratesToOne
  have unfoldMeasure :
      MeasurePreserving (fun p : G × H ↦ (p.2 : G) * p.1) ((μ.withDensity cutoff).prod haar) μ :=
    ⟨(measurable_subtypeVal.comp measurable_snd).mul measurable_fst, by
      have mapEq := (measurePreserving_smul_prod measurableCutoff
        (ν := haar (G := H)) (μ := μ)).map_eq
      rw [density, withDensity_const, one_smul] at mapEq
      simpa only [subgroup_smul_def, smul_eq_mul] using mapEq⟩
  have unfolded : (Γ.qms μ)[F] = ∫ x, ∫ s, F (s * x) ∂σ ∂μ.withDensity cutoff :=
    (integral_quotMeasure_stages Δ haar id Subtype.val_injective unfoldMeasure
      (Subgroup.map_subgroupOf_eq_of_le le) hF.measurable hi
      (.of_integral_ne_zero nonzero)).2
  obtain ⟨x, hx⟩ : ∃ x : G, ∫ s, F (s * x) ∂σ ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero (by rwa [← unfolded])
  have translated (b : C) : IdentDistrib (fun s : H ↦ F (↑(s * j x b) * x))
      (fun s : H ↦ F (s * x)) σ (d • σ) := by
    simpa [σ, ← coe_nnreal_smul, withDensity_smul_measure] using
      identDistrib_orbitMeasure_comp (.id (count : Measure Δ)) (F := fun s : H ↦ F (s * x))
        ⟨measurable_mul_const (j x b), hd x b⟩
        (fun γ s ↦ smul_mul_assoc γ s (j x b))
        (fun γ s ↦ by simpa [subgroup_smul_def, mul_assoc] using hi γ.val.val γ.prop (s * x))
  have productIntegrable : Integrable (Function.uncurry fun (s : H) b ↦ F (↑(s * j x b) * x))
      (σ.prod κ) := by
    have slice (b : C) : Integrable (fun s : H ↦ F (↑(s * j x b) * x)) σ :=
      (translated b).integrable_iff.2 (Integrable.of_integral_ne_zero hx).smul_measure_nnreal
    rw [integrable_prod_iff' (by fun_prop)]
    refine ⟨Filter.Eventually.of_forall fun b ↦ slice b, ?_⟩
    have integrableConstant : Integrable (fun _ : C ↦ (d : ℝ) * ∫ s : H, ‖F (s * x)‖ ∂σ) κ :=
      integrable_const _
    convert integrableConstant using 1
    funext b
    simpa [NNReal.smul_def] using (translated b).norm.integral_eq
  apply smul_left_injective ℂ hx
  calc a • ∫ s, F (s * x) ∂σ
      = ∫ s, ∫ b, F (↑(s * j x b) * x) ∂κ ∂σ := by simp [← h, ← integral_smul a]
    _ = ∫ b, ∫ s, F (↑(s * j x b) * x) ∂σ ∂κ := integral_integral_swap productIntegrable
    _ = (d : ℂ) • ∫ s, F (s * x) ∂σ := by
      have integralTranslate (b : C) :
          ∫ s : H, F (↑(s * j x b) * x) ∂σ = (d : ℂ) • ∫ s : H, F (s * x) ∂σ := by
        simpa [← coe_nnreal_smul] using (translated b).integral_eq
      rw [integral_congr_ae (Filter.Eventually.of_forall integralTranslate), integral_const]
      simp

/-- Let Γ be a discrete subgroup of G, μ left invariant, F continuous and left Γ-invariant. If
F(uy) = cF(y) for all y, for some u in G and c with |c| = 1, c ≠ 1, then ∫_{Γ\G} F dμ = 0. -/
lemma integral_quotMeasure_eq_zero_of_twist (hi : Γ.FixesLeft F) (hF :
  Continuous F) {u} {c : ℂ} (hc : ‖c‖ = 1) (hc' : c ≠ 1) (hu : ∀ y, F (u * y) = c • F y)
  : (Γ.qms μ)[F] = 0 := let ψ s y := dist (F (s * u * y)) (c • F (s * y))
  let S := (stabilizer Gᵈᵐᵃ ψ).unop.copy ((ψ <| · * ·) ⁻¹' _) rfl
  have : @IsClosed G _ S := isClosed_singleton.preimage (by fun_prop)
  let v : S := ⟨u, funext₂ (by grind [dist_smul₀])⟩
  integral_quotMeasure_eq_zero_of_mean μ hi hF (fun _ _ ↦ funext₂ (by grind [mul_assoc])) (dirac u)
    (a := c) (fun _ _ ↦ v) _ (fun _ _ ↦ isMulLeftInvariant_eq_smul ..) (fun _ ↦ by
    simp_all [← hc]) (by simpa [ψ, v, *] using congrFun₂ ·.property 1)

variable {H : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace Λ] {Γ : Subgroup Λ}

lemma integrable_of_cocompact (h : Γ.Cocpt) [MeasurableSpace Λ] [OpensMeasurableSpace Λ] {μ}
  [@IsFiniteMeasure Λ ‹_› μ] {F : Λ → ℂ} (c : Continuous F) (i : Γ.FixesLeft F) : Integrable F μ :=
  .of_bound (by fun_prop) _
  (.of_forall ((h.choose_spec.1.image c.norm).bddAbove.some_mem <| by grind [h.choose_spec.2 ·]))

lemma cocompact_prod {Δ : Subgroup H} : Γ.Cocpt → Δ.Cocpt → (Γ.prod Δ).Cocpt
  | ⟨_, c⟩, ⟨_, d⟩ => ⟨_, c.1.prod d.1, by simp_all [Γ.mem_prod, and_and_and_comm]⟩

end GRH
