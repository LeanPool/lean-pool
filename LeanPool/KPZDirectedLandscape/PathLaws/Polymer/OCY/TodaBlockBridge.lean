/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaBridgeNormalization

/-! The bond partition for the fixed-endpoint Toda block bridge. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws.Polymer.OCY

open TodaBridgeNormalization

/-- The finite-product split used in Corwin–Hammond, `RNFKeqnSpec`:
the supplied `brownianBridgeLaw` coordinate measures split into the block and
its complement, including empty factors. For zero-start Brownian input these
are bridges with the specified endpoints. -/
theorem toda_block_free_law_split (N : ℕ) {a b : ℝ} (hab : a < b)
    (x y : Fin (N + 1) → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (I : Finset (Fin (N + 1))) :
    let E := C(Set.Icc a b, ℝ)
    let F := fun i => (brownianBridgeLaw hab (x i) (y i) W : Measure E)
    (Measure.pi F).map (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin (N + 1) => E) (fun i => i ∈ I)) =
      (Measure.pi fun i : {i // i ∈ I} => F i).prod
        (Measure.pi fun i : {i // i ∉ I} => F i) := by
  -- The product measure transports along the coordinate restriction equivalence.
  intro E F
  convert (measurePreserving_piEquivPiSubtypeProd
    F
    (fun i => i ∈ I)).map_eq

/-- The bond partition in Corwin–Hammond, `RNFKeqnSpec`: for any set of
coordinates, the full Toda weight factors into the weights of bonds meeting the
set and bonds disjoint from it. All three energies are integrable, and both weights
are measurable, strictly positive and at most one. -/
theorem toda_block_weight_factorization (N : ℕ) (a b : ℝ)
    (I : Finset (Fin (N + 1))) :
    let E := C(Set.Icc a b, ℝ)
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    let V := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
      ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)
    let V₁ := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
      ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then
        Real.exp (p i.succ u - p i.castSucc u) else 0
    let V₂ := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
      ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then 0 else
        Real.exp (p i.succ u - p i.castSucc u)
    (∀ p, Integrable (V p) τ) ∧
      (∀ p, Integrable (V₁ p) τ ∧ Integrable (V₂ p) τ) ∧
      Measurable (fun p => Real.exp (-(∫ u, V₁ p u ∂τ))) ∧
      Measurable (fun p => Real.exp (-(∫ u, V₂ p u ∂τ))) ∧
      (∀ p, (0 < Real.exp (-(∫ u, V₁ p u ∂τ)) ∧
          Real.exp (-(∫ u, V₁ p u ∂τ)) ≤ 1) ∧
        (0 < Real.exp (-(∫ u, V₂ p u ∂τ)) ∧
          Real.exp (-(∫ u, V₂ p u ∂τ)) ≤ 1)) ∧
      ∀ p, Real.exp (-(∫ u, V p u ∂τ)) =
        Real.exp (-(∫ u, V₂ p u ∂τ)) * Real.exp (-(∫ u, V₁ p u ∂τ)) := by
  intro E τ V V₁ V₂
  have he (j : Fin (N + 1)) : Continuous (fun q :
      (Fin (N + 1) → E) × Set.Icc a b => q.1 j q.2) :=
    continuous_eval.comp (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)
  -- Each partition is a finite sum of continuous nonnegative bond potentials.
  have hc₁ : Continuous (Function.uncurry V₁) := by
    apply continuous_finsetSum
    intro i _
    by_cases h : i.succ ∈ I ∨ i.castSucc ∈ I
    · simpa [V₁, Function.uncurry, h] using ((he i.succ).sub (he i.castSucc)).rexp
    · simpa [V₁, Function.uncurry, h] using
        (continuous_const : Continuous (fun _ : (Fin (N + 1) → E) × Set.Icc a b => (0 : ℝ)))
  have hc₂ : Continuous (Function.uncurry V₂) := by
    apply continuous_finsetSum
    intro i _
    by_cases h : i.succ ∈ I ∨ i.castSucc ∈ I
    · simpa [V₂, Function.uncurry, h] using
        (continuous_const : Continuous (fun _ : (Fin (N + 1) → E) × Set.Icc a b => (0 : ℝ)))
    · simpa [V₂, Function.uncurry, h] using ((he i.succ).sub (he i.castSucc)).rexp
  obtain ⟨hi₁, hm₁, hb₁⟩ := weight_data V₁ hc₁ (by
    intro p u
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  obtain ⟨hi₂, hm₂, hb₂⟩ := weight_data V₂ hc₂ (by
    intro p u
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  -- Every bond occurs exactly once in the two parts.
  have hs (p) (u : Set.Icc a b) : V p u = V₂ p u + V₁ p u := by
    simp only [V, V₁, V₂, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  refine ⟨fun p => ?_, fun p => ⟨hi₁ p, hi₂ p⟩, hm₁, hm₂,
    fun p => ⟨hb₁ p, hb₂ p⟩, ?_⟩
  · -- The sum identity also gives integrability of the full potential.
    rw [funext (hs p)]
    exact (hi₂ p).add (hi₁ p)
  · -- Integrate the sum and factor the exponential.
    intro p
    simp_rw [hs p]
    rw [integral_add (hi₂ p) (hi₁ p), neg_add, Real.exp_add]

/-- Corwin–Hammond, `RNFKeqnSpec`: the weight of bonds disjoint from a block
is determined by the complementary coordinates. -/
theorem toda_disjoint_bond_weight_congr (N : ℕ) (a b : ℝ)
    (I : Finset (Fin (N + 1))) (p q : Fin (N + 1) → C(Set.Icc a b, ℝ))
    (h : ∀ i, i ∉ I → p i = q i) :
    (fun u : Set.Icc a b =>
      ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then 0 else
        Real.exp (p i.succ u - p i.castSucc u)) =
    (fun u : Set.Icc a b =>
      ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then 0 else
        Real.exp (q i.succ u - q i.castSucc u)) := by
  -- A surviving bond has both endpoints in the complement.
  funext u
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.succ ∈ I ∨ i.castSucc ∈ I
  · simp [hi]
  · have hs : i.succ ∉ I := fun hx => hi (Or.inl hx)
    have hc : i.castSucc ∉ I := fun hx => hi (Or.inr hx)
    simp [hi, h _ hs, h _ hc]

/-- Corwin–Hammond, `RNFKeqnSpec`: the Toda tilt of the supplied `brownianBridgeLaw` measures,
conditioned
on the complementary coordinates, has the block law tilted by its incident bonds.
For zero-start Brownian input the coordinate bridges have the specified endpoints. -/
theorem exists_block_bridge_disintegration (N : ℕ) {a b : ℝ} (hab : a < b)
    (x y : Fin (N + 1) → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (I : Finset (Fin (N + 1))) :
    let E := C(Set.Icc a b, ℝ)
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    let F_i := fun i => (brownianBridgeLaw hab (x i) (y i) W : Measure E)
    let F := Measure.pi F_i
    let A := {i : Fin (N + 1) // i ∉ I} → E
    let X := {i : Fin (N + 1) // i ∈ I} → E
    let e : (Fin (N + 1) → E) ≃ᵐ A × X :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => E) (fun i => i ∈ I)).trans
        MeasurableEquiv.prodComm
    let outside := fun p : Fin (N + 1) → E => (e p).1
    let block := fun p : Fin (N + 1) → E => (e p).2
    let V := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
      ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)
    let V₁ := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
      ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then
        Real.exp (p i.succ u - p i.castSucc u) else 0
    let ρ := fun p => Real.exp (-(∫ u, V p u ∂τ))
    let f := fun (ℓ : A) (z : X) => Real.exp (-(∫ u, V₁ (e.symm (ℓ, z)) u ∂τ))
    let ν := Measure.pi (fun i : {i : Fin (N + 1) // i ∈ I} => F_i i)
    let Z := fun ℓ => ∫ z, f ℓ z ∂ν
    let Q := (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (ρ p))
    (∀ p, Integrable (V p) τ) ∧ Measurable ρ ∧
      (∀ p, 0 < ρ p ∧ ρ p ≤ 1) ∧
      (∀ ℓ z, Integrable (V₁ (e.symm (ℓ, z))) τ) ∧
      Measurable (Function.uncurry f) ∧ (∀ ℓ z, 0 < f ℓ z ∧ f ℓ z ≤ 1) ∧
      Integrable ρ F ∧ 0 < ∫ p, ρ p ∂F ∧
      (∀ ℓ, Integrable (f ℓ) ν ∧ 0 < Z ℓ) ∧
      ∃ P : ProbabilityMeasure (Fin (N + 1) → E), (P : Measure _) = Q ∧
        ∃ B : Kernel A X, IsMarkovKernel B ∧
          (∀ ℓ, B ℓ = (ENNReal.ofReal (Z ℓ))⁻¹ •
            ν.withDensity (fun z => ENNReal.ofReal (f ℓ z))) ∧
          Q.map (fun p => (outside p, block p)) = (Q.map outside) ⊗ₘ B ∧
          condDistrib block outside (P : Measure _) =ᵐ[(P : Measure _).map outside] B := by
  intro E τ F_i F A X e outside block V V₁ ρ f ν Z Q
  let V₂ := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
    ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then 0 else
      Real.exp (p i.succ u - p i.castSucc u)
  let r₁ := fun p => Real.exp (-(∫ u, V₁ p u ∂τ))
  let r₂ := fun p => Real.exp (-(∫ u, V₂ p u ∂τ))
  -- Partition the energy and transfer its bounds to the two path factors.
  obtain ⟨hVi, hi, hm₁, hm₂, hb, hfac⟩ := toda_block_weight_factorization N a b I
  have hem : Measurable (fun q : A × X => e.symm q) := e.symm.measurable
  have hfm : Measurable (Function.uncurry f) := hm₁.comp hem
  have hfb (ℓ : A) (z : X) : 0 < f ℓ z ∧ f ℓ z ≤ 1 := (hb (e.symm (ℓ, z))).1
  have hmρ : Measurable ρ := by
    have heq : ρ = fun p => r₂ p * r₁ p := funext hfac
    rw [heq]
    exact hm₂.mul hm₁
  have hbρ (p) : 0 < ρ p ∧ ρ p ≤ 1 := by
    have hh : ρ p = r₂ p * r₁ p := hfac p
    rw [hh]
    exact ⟨mul_pos (hb p).2.1 (hb p).1.1,
      by nlinarith [(hb p).2.2, (hb p).1.2, (hb p).2.1, (hb p).1.1]⟩
  have hr := bounded_weight F ρ hmρ (fun p => (hbρ p).1) (fun p => (hbρ p).2)
  have hf (ℓ : A) := bounded_weight ν (f ℓ) hfm.of_uncurry_left
    (fun z => (hfb ℓ z).1) (fun z => (hfb ℓ z).2)
  refine ⟨hVi, hmρ, hbρ, fun ℓ z => (hi (e.symm (ℓ, z))).1, hfm, hfb, hr.1, hr.2.1,
    fun ℓ => ⟨(hf ℓ).1, (hf ℓ).2.1⟩, ?_⟩
  have : IsProbabilityMeasure Q := hr.2.2
  let P : ProbabilityMeasure (Fin (N + 1) → E) := ⟨Q, inferInstance⟩
  refine ⟨P, rfl, ?_⟩
  -- The disjoint-bond factor is independent of the block coordinate.
  let μ := Measure.pi (fun i : {i : Fin (N + 1) // i ∉ I} => F_i i)
  let c := fun ℓ : A => r₂ (e.symm (ℓ, 0))
  have hcm : Measurable c := hm₂.comp (hem.comp (measurable_id.prodMk measurable_const))
  have hcp (ℓ) : 0 < c ℓ := (hb (e.symm (ℓ, 0))).2.1
  have hfactor (ℓ : A) (z : X) : ρ (e.symm (ℓ, z)) = c ℓ * f ℓ z := by
    have hh : ρ (e.symm (ℓ, z)) = r₂ (e.symm (ℓ, z)) * r₁ (e.symm (ℓ, z)) := hfac _
    rw [hh]
    congr 1
    dsimp only [c, r₂]
    congr 2
    congr 1
    apply toda_disjoint_bond_weight_congr N a b I
    intro i hi
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.prodComm,
      Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  -- Transport the independent free bridges to complement and block products.
  have hmap : F.map e = μ.prod ν := by
    have hs := toda_block_free_law_split N hab x y W I
    have hswap := Measure.measurePreserving_swap (μ := ν) (ν := μ)
    have hpres : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (N + 1) => E)
          (fun i => i ∈ I)) F (ν.prod μ) := ⟨(MeasurableEquiv.piEquivPiSubtypeProd _ _).measurable,
            hs⟩
    have hcomp := hswap.comp hpres
    exact hcomp.map_eq
  -- Normalize the incident-bond weight, then transfer the density identity.
  obtain ⟨_, B, hB, hBa, hJ⟩ := normalized_product μ ν c hcm hcp f hfm
    (fun ℓ z => (hfb ℓ z).1) (fun ℓ z => (hfb ℓ z).2)
    (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹
  have : IsMarkovKernel B := hB
  have hQ : Q.map e = (μ.prod ν).withDensity
      (fun q => (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ * ENNReal.ofReal (c q.1 * f q.1 q.2)) := by
    have hs : Measurable (fun q => ENNReal.ofReal (ρ (e.symm q))) :=
      (hmρ.comp e.symm.measurable).ennreal_ofReal
    rw [Measure.map_smul,
      PathLaws.map_withDensity_equiv F e (fun p => ENNReal.ofReal (ρ p)) hmρ.ennreal_ofReal,
      hmap, ← withDensity_smul _ hs]
    · congr 1
      funext q
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [hfactor]
    · exact e.measurable.aemeasurable
  have hml : Measurable outside := measurable_fst.comp e.measurable
  have hmt : Measurable block := measurable_snd.comp e.measurable
  have hefun : (e : (Fin (N + 1) → E) → A × X) = fun p => (outside p, block p) := by
    funext p
    exact Prod.mk.eta.symm
  -- Taking the first marginal identifies the joint and conditional laws.
  have hjoint : Q.map (fun p => (outside p, block p)) = (Q.map outside) ⊗ₘ B := by
    have h := hJ
    dsimp only at h
    rw [← hQ, hefun, Measure.fst_map_prodMk hml hmt] at h
    exact h
  refine ⟨B, hB, hBa, hjoint, ?_⟩
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hml hmt hjoint

end PathLaws.Polymer.OCY
