/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Pure.Cover
public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # Separated: Prelude -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace PLaplace.Paper.propSeparated

/-- A centered recession field restricts to an open subdomain. -/
theorem restrict_recession {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hQ : Q ≤ Ω) {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b) :
    IsCenteredFieldWithRecessionRate Q p hp hpn b := by
  have hμ := Measure.restrict_mono (μ := (volume : Measure (Fin n → ℝ))) hQ le_rfl
  have carat : ∀ a, IsCaratheodory Ω a → IsCaratheodory Q a :=
    fun _ ha => ⟨fun z => (ha.1 z).mono_measure hμ, ae_mono hμ ha.2⟩
  obtain ⟨ν, Λ, hν, hνΛ, ⟨hbM, hbν, hbν1, hbΛ1, hbstr⟩,
    A, E, rate, heq, hA, hE, hAhom, hbdd, hant, hnon, herr, hint⟩ := hb
  exact ⟨ν, Λ, hν, hνΛ, ⟨carat _ hbM, hbν, hbν1, hbΛ1, ae_mono hμ hbstr⟩,
    A, E, rate, fun x hx => heq x (hQ hx), carat _ hA, carat _ hE, ae_mono hμ hAhom,
    hbdd, hant, hnon, ae_mono hμ herr, hint⟩

/-- A separated patch admits a fixed sign with diffuse or polar limiting data. -/
theorem restrict_patch_sign {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (ms : Fin 2 → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q)
    (htype : (∃ i : Fin 4,
      (∀ ι j, (if i = 0 ∨ i = 2 then (ms ι j).neg else (ms ι j).pos) = 0) ∧
      (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
      ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
        IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
      ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
        IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∨
      (m.pos = 0 ∧ m.neg = 0 ∧ ∀ᶠ j in atTop, ∀ ι, (ms ι j).pos = 0 ∧ (ms ι j).neg = 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure D.carrier) →
          closure D.carrier ⊆ Q →
        ∃ jD : ℕ, ∀ i : Fin 2, i.val < 2 → ∀ j : ℕ, jD ≤ j →
          (σ = 1 → (ms i j).neg (Subtype.val ⁻¹' D.carrier) = 0) ∧
          (σ = -1 → (ms i j).pos (Subtype.val ⁻¹' D.carrier) = 0)) ∧
      ((∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
          m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) ∨
        (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
          m.pos E = 0 ∧ m.neg E = 0)) := by
  rcases htype with ⟨i, hs, hzero, hd, hc⟩ | ⟨hpos, hneg, hev⟩
  · refine ⟨separationSign i, ?_, ?_, ?_⟩
    · unfold separationSign
      split <;> simp
    · intro D _ _
      refine ⟨0, fun ι _ j _ => ?_⟩
      have hz := hs ι j
      by_cases hi : i = 0 ∨ i = 2
      · rw [ite_eq_left hi] at hz
        norm_num [separationSign, hi, hz]
      · rw [ite_eq_right hi] at hz
        norm_num [separationSign, hi, hz]
    · fin_cases i
      · have hd₀ := hd (by decide)
        right
        norm_num at hzero hd₀
        exact fun E hE hpE => ⟨hd₀ E hE hpE, by simp [hzero]⟩
      · have hd₁ := hd (by decide)
        right
        norm_num at hzero hd₁
        exact fun E hE hpE => ⟨by simp [hzero], hd₁ E hE hpE⟩
      · obtain ⟨E, hE, hpE, hz⟩ := hc (by decide)
        left
        norm_num at hzero hz
        exact ⟨E, hE, hpE, hz, by simp [hzero]⟩
      · obtain ⟨E, hE, hpE, hz⟩ := hc (by decide)
        left
        norm_num at hzero hz
        exact ⟨E, hE, hpE, by simp [hzero], hz⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨1, Or.inl rfl, fun D _ _ => ⟨N, fun ι _ j hj => ?_⟩, Or.inr ?_⟩
    · norm_num [(hN j hj ι).2]
    · intro E _ _
      simp [hpos, hneg]

/-- Euclidean distance to a set, with infinite distance to the empty set. -/
noncomputable abbrev distanceTo {n : ℕ} (x : Fin n → ℝ) (A : Set (Fin n → ℝ)) : ENNReal :=
  ⨅ y ∈ A, ENNReal.ofReal (len (x - y))

/-- Euclidean distance to the union of the compact carriers in (S2). -/
noncomputable abbrev distanceToCarriers {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (K : Fin 4 → Set ↥(P.carrier Ω))
    (x : Fin n → ℝ) : ENNReal :=
  ⨅ (i : Fin 4) (y ∈ K i), ENNReal.ofReal (len (x - (y : Fin n → ℝ)))

/-- The parameter `δ₁` of the adapted cover. -/
noncomputable abbrev coverWidth {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K)) : ℝ :=
  (min (separationGap P Ω K hK hdisj) (min 1 (match P with
    | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i), distanceTo (y : Fin n → ℝ) (frontier (Ω : Set _))
    | .neumann => ⊤))).toReal

/-- The interior or boundary geometry of one patch and its cutoff in `lem:cover`(a). -/
def PatchGeometry {d : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (O : Set (Fin (d + 1) → ℝ)) (η : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  (∃ (x₀ : Fin (d + 1) → ℝ) (r : ℝ), 0 < r ∧ O = (euclidBall x₀ r : Set _) ∧
    closure O ⊆ Ω ∧ tsupport η ⊆ (euclidBall x₀ r : Set _)) ∨
  (P = .neumann ∧ ∃ (x₀ : Fin (d + 1) → ℝ) (r : ℝ), 0 < r ∧
    x₀ ∈ frontier (Ω : Set _) ∧ O = (euclidBall x₀ r : Set _) ∩ closure (Ω : Set _) ∧
    (∃ Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ),
      IsBoundaryChart Ω Ψ ∧ closure (euclidBall x₀ r : Set _) ⊆ Ψ.target) ∧
    tsupport η ⊆ (euclidBall x₀ r : Set _))

/-- The types of an adapted patch in `lem:cover`(b). -/
def PatchType {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K)) (O : Set (Fin n → ℝ)) : Prop :=
  (∃! i : Fin 4, O ⊆ Subtype.val '' separationNbhd P Ω K hK hdisj i) ∨
  Disjoint O {x | distanceToCarriers K x ≤ ENNReal.ofReal (coverWidth P Ω K hK hdisj / 6)}

/-- The finite collection of patches and cutoffs furnished by `lem:cover`. -/
structure AdaptedCover {d : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K)) where
  /-- Number of patches. -/
  count : ℕ
  /-- The patches. -/
  patch : Fin count → Set (Fin (d + 1) → ℝ)
  /-- The subordinate cutoffs. -/
  cutoff : Fin count → (Fin (d + 1) → ℝ) → ℝ
  /-- The patches lie in the carrier and the cutoffs are smooth, compactly supported and
  nonnegative. -/
  smooth : ∀ β, patch β ⊆ P.carrier Ω ∧ ContDiff ℝ ∞ (cutoff β) ∧
    HasCompactSupport (cutoff β) ∧ ∀ x, 0 ≤ cutoff β x
  /-- Geometry of the patches and support of the cutoffs. -/
  geometry : ∀ β, PatchGeometry P Ω (patch β) (cutoff β)
  /-- Each patch is of one type or is source-free. -/
  type : ∀ β, PatchType P Ω K hK hdisj (patch β)
  /-- The partition property in the chosen boundary problem. -/
  partition : let δ := coverWidth P Ω K hK hdisj
    match P with
    | .neumann => ∀ x ∈ closure (Ω : Set _), ∑ β, cutoff β x = 1
    | .dirichlet => (∀ x, ∑ β, cutoff β x ≤ 1) ∧
        ∀ x ∈ (Ω : Set _), ENNReal.ofReal (δ / 2) ≤
          distanceTo x (frontier (Ω : Set _)) → ∑ β, cutoff β x = 1

/-- The prescribed strong limits in the separated-data setup. -/
abbrev StrongLimits {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (U : Fin 2 → ℕ → SobolevSpace Ω p)
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ ι, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
    MemSobolev Ω s hs (u ι) (G ι) ∧
    Tendsto (fun j => eLpNorm (fun x => (U ι j).value x - u ι x) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U ι j).grad x) - G ι x) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)

/-- The a.e. convergence of the two sequences of values and gradients. -/
abbrev AELimits {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (U : Fin 2 → ℕ → SobolevSpace Ω p) (u : Fin 2 → (Fin n → ℝ) → ℝ)
    (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ ι, (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (U ι j).value x) atTop (𝓝 (u ι x))) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => WithLp.ofLp ((U ι j).grad x)) atTop (𝓝 (G ι x)))

/-- The two energy equations with the adapted densities as data. -/
abbrev EnergyEquations {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain Ω.carrier)
    (p : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin 2 → ℕ → (Fin n → ℝ) → ℝ) (U : Fin 2 → ℕ → SobolevSpace Ω p) : Prop :=
  ∀ ι j, SatisfiesEnergyEquation P Ω hΩb hΩL p b
    ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
      (fun x => f ι j (x : Fin n → ℝ))) 0 (U ι j)

/-- Common limiting trace in the Dirichlet problem and the zero means in the Neumann problem. -/
abbrev BoundaryBehavior {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain Ω.carrier)
    (p : ℝ) [Fact (1 ≤ p)] (g : PrescribedTrace P Ω hΩb hΩL p)
    (U : Fin 2 → ℕ → SobolevSpace Ω p) : Prop :=
  match P, g with
  | .dirichlet, g => ∀ ι, Tendsto (fun j => (Submodule.Quotient.mk (U ι j) :
      TraceSpace Ω hΩb hΩL p)) atTop (𝓝 g)
  | .neumann, _ => ∀ ι j, ∫ x in (Ω : Set (Fin n → ℝ)), (U ι j).value x = 0

/-- The flux difference `F₁₂` of the separated-data proof. -/
abbrev fluxDifference {n : ℕ} (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  b x (G 0 x) - b x (G 1 x)

/-- The integrand in (eq:global-comp), before multiplication by the cutoff. -/
noncomputable abbrev bandIntegrand {n : ℕ} (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (k : ℝ) (x : Fin n → ℝ) : ℝ :=
  if |u 0 x - u 1 x| < k then dot (fluxDifference b G x) (G 0 x - G 1 x) else 0

/-- The cutoff-gradient integrand in (eq:patch-ineq) and (eq:bdry-id). -/
noncomputable abbrev cutoffIntegrand {n : ℕ} (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (k : ℝ) (hk : 0 < k) (η : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  trunc k hk (u 0 x - u 1 x) * dot (fluxDifference b G x) (WithLp.ofLp (smoothGradient η x))

/-- The Jordan pair of a finite signed datum restricted to an open patch. -/
noncomputable def localDatum {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (ζ : SignedMeasure (Fin n → ℝ)) : Radon.LocalSigned Q := by
  let J := ζ.toJordanDecomposition
  have hval : MeasurableEmbedding (Subtype.val : Q → (Fin n → ℝ)) :=
    MeasurableEmbedding.subtypeVal Q.isOpen.measurableSet
  haveI := J.posPart_finite
  haveI := J.negPart_finite
  exact ⟨J.posPart.comap Subtype.val, J.negPart.comap Subtype.val, inferInstance,
    inferInstance, by
      refine ⟨Subtype.val ⁻¹' J.mutuallySingular.nullSet,
        J.mutuallySingular.measurableSet_nullSet.preimage hval.measurable, ?_, ?_⟩
      · rw [hval.comap_apply]
        refine measure_mono_null ?_ J.mutuallySingular.measure_nullSet
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      · rw [← Set.preimage_compl, hval.comap_apply]
        refine measure_mono_null ?_ J.mutuallySingular.measure_compl_nullSet
        rintro _ ⟨y, hy, rfl⟩
        exact hy⟩

private theorem limits_in_measure {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (U : Fin 2 → ℕ → SobolevSpace Ω p)
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hconv : StrongLimits Ω p hp hpn U u G) (ι : Fin 2) :
    TendstoInMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))
      (fun j x => (U ι j).value x) atTop (u ι) ∧
    TendstoInMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))
      (fun j x => WithLp.ofLp ((U ι j).grad x)) atTop (G ι) := by
  have hs : 1 < sStar n p hp hpn := by
    have := (sStar_spec n p hp hpn).1
    linarith
  refine ⟨tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_,
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_⟩
  · simpa only [ENNReal.ofReal_one, Pi.sub_def] using (hconv ι 1 le_rfl hs).2.1
  · simpa only [ENNReal.ofReal_one, Pi.sub_def] using (hconv ι 1 le_rfl hs).2.2

private theorem extract_common {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (U : Fin 2 → ℕ → SobolevSpace Ω p)
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hconv : StrongLimits Ω p hp hpn U u G) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ AELimits Ω p (fun ι j => U ι (σ j)) u G := by
  have hv ι := (limits_in_measure Ω p hp hpn U u G hconv ι).1
  have hG ι := (limits_in_measure Ω p hp hpn U u G hconv ι).2
  obtain ⟨σ₁, hσ₁, hv₀⟩ := (hv 0).exists_seq_tendsto_ae
  obtain ⟨σ₂, hσ₂, hG₀⟩ := ((hG 0).comp hσ₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨σ₃, hσ₃, hv₁⟩ := ((hv 1).comp (hσ₁.comp hσ₂).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨σ₄, hσ₄, hG₁⟩ :=
    ((hG 1).comp (((hσ₁.comp hσ₂).comp hσ₃).tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨((σ₁ ∘ σ₂) ∘ σ₃) ∘ σ₄, ((hσ₁.comp hσ₂).comp hσ₃).comp hσ₄, ?_⟩
  intro ι
  fin_cases ι
  · exact ⟨hv₀.mono fun _ hx => ((hx.comp hσ₂.tendsto_atTop).comp hσ₃.tendsto_atTop).comp
        hσ₄.tendsto_atTop,
      hG₀.mono fun _ hx => (hx.comp hσ₃.tendsto_atTop).comp hσ₄.tendsto_atTop⟩
  · exact ⟨hv₁.mono fun _ hx => hx.comp hσ₄.tendsto_atTop, hG₁⟩

/-- `prop:separated#prelude`. Choose the adapted cover and one subsequence
along which both solution values and both gradients converge a.e. to their prescribed strong
limits. The choice serves every pair of representatives of these limits, including their weak
gradients. Along this subsequence all the original strong convergences still hold. -/
theorem prelude {d : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (hΩb : Bornology.IsBounded Ω.carrier) (hΩc : IsConnected Ω.carrier)
    (hΩL : IsLipschitzDomain Ω.carrier)
    {m : ℕ} (Ψ : Fin m → OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ))
    (hΨ : ∀ a, IsBoundaryChart Ω (Ψ a))
    (hΨcover : frontier (Ω : Set _) ⊆ ⋃ a, (Ψ a).target)
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((d + 1 : ℕ) : ℝ))
    (b : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (f : Fin 2 → ℕ → (Fin (d + 1) → ℝ) → ℝ)
    (_hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι))
    (U : Fin 2 → ℕ → SobolevSpace Ω p) (_hU : EnergyEquations P Ω hΩb hΩL p b f U)
    (g : PrescribedTrace P Ω hΩb hΩL p) (_hbdry : BoundaryBehavior P Ω hΩb hΩL p g U)
    (hconv : ∃ u G, StrongLimits Ω p hp hpn U u G) (_k : ℝ) (_hk : 0 < _k) :
    ∃ _cover : AdaptedCover P Ω K hsep.compact hsep.disjoint,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ u G, StrongLimits Ω p hp hpn U u G →
        AELimits Ω p (fun ι j => U ι (σ j)) u G ∧
        StrongLimits Ω p hp hpn (fun ι j => U ι (σ j)) u G := by
  obtain ⟨N, O, η, hη, hpatch, htype, hsum⟩ :=
    lem_cover P Ω hΩb hΩc hΩL Ψ hΨ hΨcover K hsep.compact hsep.disjoint
  let cover : AdaptedCover P Ω K hsep.compact hsep.disjoint := by
    refine ⟨N, O, η, hη, fun β => (hpatch β).imp id (by
      rintro ⟨hP, x₀, r, hr, hx₀, hO, ⟨a, ha⟩, hsupp⟩
      exact ⟨hP, x₀, r, hr, hx₀, hO, ⟨Ψ a, hΨ a, ha⟩, hsupp⟩), ?_, ?_⟩
    · cases P <;> exact htype
    · cases P <;> exact hsum
  obtain ⟨u₀, G₀, hconv₀⟩ := hconv
  obtain ⟨σ, hσ, hae⟩ := extract_common Ω p hp hpn U u₀ G₀ hconv₀
  refine ⟨cover, σ, hσ, fun u G hconv => ⟨?_, ?_⟩⟩
  · intro ι
    obtain ⟨hv₀, hG₀⟩ := limits_in_measure Ω p hp hpn U u₀ G₀ hconv₀ ι
    obtain ⟨hv, hG⟩ := limits_in_measure Ω p hp hpn U u G hconv ι
    refine ⟨?_, ?_⟩
    · filter_upwards [(hae ι).1, tendstoInMeasure_ae_unique hv₀ hv] with x hx he
      rwa [← he]
    · filter_upwards [(hae ι).2, tendstoInMeasure_ae_unique hG₀ hG] with x hx he
      rwa [← he]
  · intro ι s hs hs'
    obtain ⟨hm, hv, hG⟩ := hconv ι s hs hs'
    exact ⟨hm, hv.comp hσ.tendsto_atTop, hG.comp hσ.tendsto_atTop⟩

end PLaplace.Paper.propSeparated

end
