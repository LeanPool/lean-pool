/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMarkChangeLaw
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntegral

/-!
# Composition and inversion of predictable changes of marks

Let `T₀ ≤ T₁ ≤ ⋯` be points in `[0, ∞]`, strictly increasing while finite, with marks `Zₙ`,
histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` and counting measure `ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}`. A
predictable change of marks `gₙ` (`markChange`) keeps the times and replaces the marks by
`Z'₀ = Z₀`, `Z'ₙ₊₁ = gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)`.

**The predictable mark map.** On the stratum `(Tₙ, Tₙ₊₁]` the change of marks acts on `(t, z)`
by `γ(t, z) = (t, gₙ(Yₙ, t, z))`. The index `n` of the stratum containing `t` is `mppIndex`
(the first `n` with `t ≤ Tₙ₊₁`), and `γ` is `markChangeMap`, measurable in `(t, z)` for a fixed
outcome. The counting measure of the changed process is the image `γ_# ξ`, so
`∫ f dξ' = ∫ f ∘ γ dξ`; if `gₙ(y, t, ·)` has a left inverse `g*ₙ(y, t, ·)`, then
`∫ f(γ*(s, z)) dξ'(s, z) = ∫ f dξ`. The same holds for the
compensator (written with kernels `Gₙ`): the compensator of the changed process is `γ_# ν`, and
if `γ_# ν = φ† ν`, then `γ_# (f ν) = (f ∘ γ*) φ† ν`.

**Composition.** On the sequence space, `Γ_{g'} ∘ Γ_g = Γ_{g' ⋆ g}` with
`(g' ⋆ g)ₙ(y, t, z) = g'ₙ(Y'ₙ(y), t, gₙ(y, t, z))`, where `Y'ₙ(y)` is the changed history
(`markChangeHist`). The predictable mark maps compose in the same way, which transports the
integrals against the counting measure of `Γ_{g'}(Γ_g(ω))`.

**Left inverses.** `Γ_ψ` undoes `Γ_φ` at an outcome if and only if
`ψₙ(Y'ₙ, Tₙ₊₁, φₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)) = Zₙ₊₁` for every `n`; the same holds almost surely for any
measure on the sequence space. A change of marks with a left inverse `g*ₙ(y, t, ·)` in the mark
variable has the left inverse `ψₙ(y', t, z) = g*ₙ(Y(y'), t, z)`, a change of marks predictable for
the new process.

Only changes of marks are covered: the points `Tₙ` are kept, and the time changes that a
general Girsanov transform of a marked point process may involve are not formalised.

## Main results

* `map_withDensity_eq_withDensity_mul`: if `γ*` is a measurable left inverse of `γ` and
  `γ_# ν = φ† ν`, then `γ_# (f ν) = (f ∘ γ*) φ† ν`.
* `mppCounting_markChange_eq_sum`: the counting measure of the changed process is the sum over
  the points of the images by the stratum maps `(t, z) ↦ (t, gₙ(Yₙ, t, z))`.
* `mppCounting_markChange`, `lintegral_mppCounting_markChange`: `ξ' = γ_# ξ`, and
  `∫ f dξ' = ∫ f ∘ γ dξ`.
* `map_mppCounting_markChange_inv`, `lintegral_mppCounting_markChange_inv`:
  `γ*_# ξ' = ξ` and `∫ f ∘ γ* dξ' = ∫ f dξ`.
* `mppKernelCompensator_markChangePath_eq_map`, `lintegral_mppKernelCompensator_markChangePath`:
  the compensator of the changed process is `γ_# ν`.
* `map_withDensity_mppKernelCompensator`, `mppKernelCompensator_markChangePath_eq_withDensity`:
  `γ_# (f ν) = (f ∘ γ*) φ† ν` when `γ_# ν = φ† ν`.
* `markChangeHist_markChangeComp`, `markChangePath_markChangePath`,
  `markChangeMap_markChangeComp`: the composition rule `Γ_{g'} ∘ Γ_g = Γ_{g' ⋆ g}`.
* `mppCounting_markChangePath_markChangePath`,
  `lintegral_mppCounting_markChangePath_markChangePath`: transport of the counting measure and of
  its integrals by the composition.
* `markChangePath_leftInverse_iff`, `ae_markChangePath_leftInverse_iff`: the left inverse
  criterion, everywhere and almost surely.
* `markChangePath_markChangeInv`: a change of marks with a left inverse in the mark variable has
  a left inverse which is a predictable change of marks of the new process.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Image of a weighted measure under a map with a left inverse -/

/-- **Image of a weighted measure.** If `γ*` is a measurable left inverse of a measurable map
`γ` and the image of `ν` under `γ` has density `φ†` with respect to `ν`, then the image of `f ν`
is `(f ∘ γ*) φ† ν`. -/
theorem map_withDensity_eq_withDensity_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {γ γs : X → X} {φ f : X → ℝ≥0∞} (hγ : Measurable γ) (hγs : Measurable γs)
    (hφ : Measurable φ) (hf : Measurable f) (hleft : ∀ x, γs (γ x) = x)
    (hmap : ν.map γ = ν.withDensity φ) :
    (ν.withDensity f).map γ = ν.withDensity fun u => f (γs u) * φ u := by
  ext A hA
  have hm : Measurable (A.indicator fun u => f (γs u)) := (hf.comp hγs).indicator hA
  rw [Measure.map_apply hγ hA, withDensity_apply _ (hγ hA), withDensity_apply _ hA,
    ← lintegral_indicator (hγ hA), ← lintegral_indicator hA]
  calc ∫⁻ z, (γ ⁻¹' A).indicator f z ∂ν = ∫⁻ z, A.indicator (fun u => f (γs u)) (γ z) ∂ν :=
        lintegral_congr fun z => by by_cases hz : γ z ∈ A <;> simp [hz, hleft]
    _ = ∫⁻ u, A.indicator (fun u => f (γs u)) u ∂(ν.map γ) := (lintegral_map hm hγ).symm
    _ = ∫⁻ u, φ u * A.indicator (fun u => f (γs u)) u ∂ν := by
        rw [hmap, lintegral_withDensity_eq_lintegral_mul _ hφ hm]
        rfl
    _ = _ := lintegral_congr fun u => by by_cases hu : u ∈ A <;> simp [hu, mul_comm]

/-! ### The predictable mark map -/

section MarkMap

variable {E Ω : Type*} [MeasurableSpace E] {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

omit [MeasurableSpace E] in
theorem exists_mppIndex (T : ℕ → Ω → ℝ≥0∞) (ω : Ω) (t : ℝ≥0∞) :
    ∃ n, t ≤ T (n + 1) ω ∨ ∀ k, T (k + 1) ω < t := by
  by_cases h : ∀ k, T (k + 1) ω < t
  · exact ⟨0, Or.inr h⟩
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, Or.inl (not_lt.1 hk)⟩

variable (T) in
open Classical in
/-- The index of the stratum containing `t`: the first `n` with `t ≤ Tₙ₊₁`, and `0` if there is
none. On `(Tₙ, Tₙ₊₁]` it is `n` (`mppIndex_eq_of_mem_Ioc`). -/
noncomputable def mppIndex (ω : Ω) (t : ℝ≥0∞) : ℕ :=
  Nat.find (exists_mppIndex T ω t)

open Classical in
theorem measurable_mppIndex (ω : Ω) : Measurable (mppIndex T ω) := by
  refine measurable_find (exists_mppIndex T ω) fun k => ?_
  have : {t : ℝ≥0∞ | t ≤ T (k + 1) ω ∨ ∀ j, T (j + 1) ω < t} =
      Iic (T (k + 1) ω) ∪ ⋂ j, Ioi (T (j + 1) ω) := by
    ext t
    simp
  rw [this]
  exact measurableSet_Iic.union (MeasurableSet.iInter fun _ => measurableSet_Ioi)

open Classical in
/-- On the stratum `(Tₙ, Tₙ₊₁]` the stratum index is `n`. -/
theorem mppIndex_eq_of_mem_Ioc {ω : Ω} (hω : ω ∈ mppIncreasing T) {n : ℕ} {t : ℝ≥0∞}
    (ht : T n ω < t) (ht' : t ≤ T (n + 1) ω) : mppIndex T ω t = n := by
  have hm := monotone_of_mem_mppIncreasing hω
  rw [mppIndex, Nat.find_eq_iff]
  refine ⟨Or.inl ht', fun k hk h => ?_⟩
  rcases h with h | h
  · exact absurd (h.trans (hm (show k + 1 ≤ n by omega))) (not_le.2 ht)
  · exact absurd (h n) (not_lt.2 ht')

variable (T Z) in
/-- The predictable mark map of a change of marks: `γ(t, z) = (t, gₙ(Yₙ, t, z))` with `n` the
index of the stratum `(Tₙ, Tₙ₊₁]` containing `t`. -/
noncomputable def markChangeMap (g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) (ω : Ω)
    (q : ℝ≥0∞ × E) : ℝ≥0∞ × E :=
  (q.1, g (mppIndex T ω q.1) (mppHist T Z (mppIndex T ω q.1) ω, q))

variable {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

theorem measurable_markChangeMap (hg : ∀ n, Measurable (g n)) (ω : Ω) :
    Measurable (markChangeMap T Z g ω) := by
  have h1 : Measurable fun p : (ℝ≥0∞ × E) × ℕ => g p.2 (mppHist T Z p.2 ω, p.1) :=
    measurable_from_prod_countable_left fun n => by
      dsimp only
      exact (hg n).comp measurable_prodMk_left
  exact measurable_fst.prodMk
    (h1.comp (measurable_id.prodMk ((measurable_mppIndex ω).comp measurable_fst)))

omit [MeasurableSpace E] in
/-- On the stratum `(Tₙ, Tₙ₊₁]` the mark map is `(t, z) ↦ (t, gₙ(Yₙ, t, z))`. -/
theorem markChangeMap_of_mem_Ioc {ω : Ω} (hω : ω ∈ mppIncreasing T) {n : ℕ}
    {q : ℝ≥0∞ × E} (ht : T n ω < q.1) (ht' : q.1 ≤ T (n + 1) ω) :
    markChangeMap T Z g ω q = (q.1, g n (mppHist T Z n ω, q)) := by
  rw [markChangeMap, mppIndex_eq_of_mem_Ioc hω ht ht']

omit [MeasurableSpace E] in
/-- The mark map sends each finite point of the old process to the point of the changed one. -/
theorem markChangeMap_mppNext {ω : Ω} (hω : ω ∈ mppIncreasing T) {n : ℕ}
    (hn : T (n + 1) ω ≠ ⊤) :
    markChangeMap T Z g ω (mppNext T Z n ω) = mppNext T (markChange T Z g) n ω := by
  rw [markChangeMap_of_mem_Ioc hω ((hω n).resolve_right hn) le_rfl]
  rfl

omit [MeasurableSpace E] in
/-- The mark map of a left inverse undoes the mark map, everywhere. -/
theorem markChangeMap_inv (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2) (ω : Ω)
    (q : ℝ≥0∞ × E) : markChangeMap T Z ginv ω (markChangeMap T Z g ω q) = q := by
  rw [markChangeMap, markChangeMap]
  exact Prod.ext rfl (hleft _ _ q)

/-! ### The counting measure of the changed process -/

/-- **The counting measure after a change of marks, point by point.** The counting measure of
the changed process is `∑ₙ (δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}) ∘ γₙ⁻¹` with the stratum maps
`γₙ(t, z) = (t, gₙ(Yₙ, t, z))`. -/
theorem mppCounting_markChange_eq_sum (hg : ∀ n, Measurable (g n)) (ω : Ω) :
    mppCounting T (markChange T Z g) ω = Measure.sum fun n =>
      ((Measure.dirac (mppNext T Z n ω)).restrict (Iio ⊤ ×ˢ univ)).map
        fun q => (q.1, g n (mppHist T Z n ω, q)) := by
  rw [mppCounting]
  congr 1
  funext n
  have hf : Measurable fun q : ℝ≥0∞ × E => (q.1, g n (mppHist T Z n ω, q)) :=
    measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)
  have hS : MeasurableSet (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hpre : (fun q : ℝ≥0∞ × E => (q.1, g n (mppHist T Z n ω, q))) ⁻¹' (Iio ⊤ ×ˢ univ) =
      Iio ⊤ ×ˢ univ := by
    ext q
    simp
  conv_rhs => rw [← hpre, ← Measure.restrict_map hf hS, Measure.map_dirac' hf]
  rfl

/-- **The counting measure after a change of marks**, pathwise. On an
increasing outcome, the counting measure of the changed process is the image of `ξ` under the
predictable mark map `γ`. -/
theorem mppCounting_markChange (hg : ∀ n, Measurable (g n)) {ω : Ω}
    (hω : ω ∈ mppIncreasing T) :
    mppCounting T (markChange T Z g) ω = (mppCounting T Z ω).map (markChangeMap T Z g ω) := by
  have hγ := measurable_markChangeMap (T := T) (Z := Z) hg ω
  ext s hs
  rw [Measure.map_apply hγ hs, mppCounting_apply ω hs, mppCounting_apply ω (hγ hs)]
  refine tsum_congr fun n => ?_
  by_cases hn : T (n + 1) ω = ⊤
  · rw [indicator_of_notMem, indicator_of_notMem] <;> simp [mppNext, hn]
  · have h := markChangeMap_mppNext (Z := Z) (g := g) hω hn
    have ht : T (n + 1) ω < ⊤ := lt_top_iff_ne_top.2 hn
    by_cases hm : mppNext T (markChange T Z g) n ω ∈ s
    · rw [indicator_of_mem (⟨hm, ht, trivial⟩ : mppNext T (markChange T Z g) n ω ∈
          s ∩ (Iio ⊤ ×ˢ univ)), indicator_of_mem (⟨show markChangeMap T Z g ω
          (mppNext T Z n ω) ∈ s from h ▸ hm, ht, trivial⟩ : mppNext T Z n ω ∈
          (markChangeMap T Z g ω ⁻¹' s) ∩ (Iio ⊤ ×ˢ univ))]
      rfl
    · rw [indicator_of_notMem (fun h' : mppNext T (markChange T Z g) n ω ∈
          s ∩ (Iio ⊤ ×ˢ univ) => hm h'.1), indicator_of_notMem (fun h' : mppNext T Z n ω ∈
          (markChangeMap T Z g ω ⁻¹' s) ∩ (Iio ⊤ ×ˢ univ) => hm (h ▸ h'.1))]

/-- `∫ f dξ' = ∫ f ∘ γ dξ` on an increasing outcome. -/
theorem lintegral_mppCounting_markChange (hg : ∀ n, Measurable (g n)) {ω : Ω}
    (hω : ω ∈ mppIncreasing T) {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(mppCounting T (markChange T Z g) ω) =
      ∫⁻ q, f (markChangeMap T Z g ω q) ∂(mppCounting T Z ω) := by
  rw [mppCounting_markChange hg hω, lintegral_map hf (measurable_markChangeMap hg ω)]

/-- **Undoing a change of marks, measure form.** If `g*ₙ(y, t, ·)` is a left inverse of
`gₙ(y, t, ·)`, the image of the counting measure of the changed process under the mark map `γ*` of
`g*` is `ξ`. -/
theorem map_mppCounting_markChange_inv (hg : ∀ n, Measurable (g n))
    (hginv : ∀ n, Measurable (ginv n)) (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    {ω : Ω} (hω : ω ∈ mppIncreasing T) :
    (mppCounting T (markChange T Z g) ω).map (markChangeMap T Z ginv ω) = mppCounting T Z ω := by
  rw [mppCounting_markChange hg hω,
    Measure.map_map (measurable_markChangeMap hginv ω) (measurable_markChangeMap hg ω)]
  have : markChangeMap T Z ginv ω ∘ markChangeMap T Z g ω = id :=
    funext (markChangeMap_inv hleft ω)
  rw [this, Measure.map_id]

/-- **Undoing a change of marks.** If `g*ₙ(y, t, ·)` is a left inverse of `gₙ(y, t, ·)`, then
`∫ f(s, γ*(s, z)) dξ'(s, z) = ∫ f dξ`. -/
theorem lintegral_mppCounting_markChange_inv (hg : ∀ n, Measurable (g n))
    (hginv : ∀ n, Measurable (ginv n)) (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    {ω : Ω} (hω : ω ∈ mppIncreasing T) {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f (markChangeMap T Z ginv ω q) ∂(mppCounting T (markChange T Z g) ω) =
      ∫⁻ q, f q ∂(mppCounting T Z ω) := by
  conv_rhs => rw [← map_mppCounting_markChange_inv (Z := Z) hg hginv hleft hω]
  rw [lintegral_map hf (measurable_markChangeMap hginv ω)]

end MarkMap

/-! ### The compensator of the changed process -/

section Compensator

variable {E : Type*} [MeasurableSpace E]
  {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
  {G G' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}

/-- The changed path has the counting measure `γ_# ξ`, on an increasing outcome. -/
theorem mppCounting_markChangePath (hg : ∀ n, Measurable (g n)) {ω : ℕ → ℝ≥0∞ × E}
    (hω : ω ∈ mppIncreasing seqTime) :
    mppCounting seqTime seqMark (markChangePath g ω) =
      (mppCounting seqTime seqMark ω).map (markChangeMap seqTime seqMark g ω) := by
  have h : ∀ n, mppNext seqTime seqMark n (markChangePath g ω) =
      mppNext seqTime (markChange seqTime seqMark g) n ω := fun _ => rfl
  simp only [mppCounting, h]
  exact mppCounting_markChange hg hω

/-- **Compensator of the changed process as an image.** Under the hypothesis of
`map_markChangePath_mppLaw`, on an increasing outcome the compensator of the changed process is
the image of the old compensator under the predictable mark map `γ`. -/
theorem mppKernelCompensator_markChangePath_eq_map (hg : ∀ n, Measurable (g n))
    (hG' : ∀ n y, G' n (markChangeHist g n y) = (G n y).map fun q => (q.1, g n (y, q)))
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) :
    mppKernelCompensator seqTime seqMark G' (markChangePath g ω) =
      (mppKernelCompensator seqTime seqMark G ω).map (markChangeMap seqTime seqMark g ω) := by
  rw [mppKernelCompensator_markChangePath hg hG' ω, mppKernelCompensator,
    Measure.map_sum (measurable_markChangeMap hg ω).aemeasurable]
  congr 1
  funext n
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
  exact (markChangeMap_of_mem_Ioc hω hq.1.1 hq.1.2).symm

/-- `∫ f dν' = ∫ f ∘ γ dν` for the compensators of the changed and of the old process. -/
theorem lintegral_mppKernelCompensator_markChangePath (hg : ∀ n, Measurable (g n))
    (hG' : ∀ n y, G' n (markChangeHist g n y) = (G n y).map fun q => (q.1, g n (y, q)))
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) {f : ℝ≥0∞ × E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q, f q ∂(mppKernelCompensator seqTime seqMark G' (markChangePath g ω)) =
      ∫⁻ q, f (markChangeMap seqTime seqMark g ω q)
        ∂(mppKernelCompensator seqTime seqMark G ω) := by
  rw [mppKernelCompensator_markChangePath_eq_map hg hG' hω,
    lintegral_map hf (measurable_markChangeMap hg ω)]

/-- If the image of the compensator `ν` under the mark map has density `φ†` with respect to `ν`,
the compensator of the changed process is `φ† ν`. -/
theorem mppKernelCompensator_markChangePath_eq_withDensity (hg : ∀ n, Measurable (g n))
    (hG' : ∀ n y, G' n (markChangeHist g n y) = (G n y).map fun q => (q.1, g n (y, q)))
    {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) {φd : ℝ≥0∞ × E → ℝ≥0∞}
    (hdens : (mppKernelCompensator seqTime seqMark G ω).map (markChangeMap seqTime seqMark g ω) =
      (mppKernelCompensator seqTime seqMark G ω).withDensity φd) :
    mppKernelCompensator seqTime seqMark G' (markChangePath g ω) =
      (mppKernelCompensator seqTime seqMark G ω).withDensity φd := by
  rw [mppKernelCompensator_markChangePath_eq_map hg hG' hω, hdens]

/-- **Image of a compensator with a density.** Let `g*ₙ(y, t, ·)` be a left inverse of
`gₙ(y, t, ·)`, with mark maps `γ` and `γ*`, and suppose that the image of the compensator `ν` under
`γ` has density `φ†` with respect to `ν`. Then the image of `f ν` under `γ` is
`f(s, γ*(s, z)) φ†(s, z) ν(ds, dz)`. -/
theorem map_withDensity_mppKernelCompensator (hg : ∀ n, Measurable (g n))
    (hginv : ∀ n, Measurable (ginv n)) (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (ω : ℕ → ℝ≥0∞ × E) {φd f : ℝ≥0∞ × E → ℝ≥0∞} (hφd : Measurable φd) (hf : Measurable f)
    (hdens : (mppKernelCompensator seqTime seqMark G ω).map (markChangeMap seqTime seqMark g ω) =
      (mppKernelCompensator seqTime seqMark G ω).withDensity φd) :
    ((mppKernelCompensator seqTime seqMark G ω).withDensity f).map
        (markChangeMap seqTime seqMark g ω) =
      (mppKernelCompensator seqTime seqMark G ω).withDensity
        fun u => f (markChangeMap seqTime seqMark ginv ω u) * φd u :=
  map_withDensity_eq_withDensity_mul (measurable_markChangeMap hg ω)
    (measurable_markChangeMap hginv ω) hφd hf (markChangeMap_inv hleft ω) hdens

end Compensator

/-! ### Composition of changes of marks -/

section Composition

variable {E : Type*} [MeasurableSpace E]
  {g g' : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

/-- The composition `g' ⋆ g` of two changes of marks:
`(g' ⋆ g)ₙ(y, t, z) = g'ₙ(Y'ₙ(y), t, gₙ(y, t, z))`, where `Y'ₙ(y) = markChangeHist g n y` is
the history after the first change. -/
def markChangeComp (g' g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) :
    ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E :=
  fun n p => g' n (markChangeHist g n p.1, (p.2.1, g n p))

theorem measurable_markChangeComp (hg' : ∀ n, Measurable (g' n)) (hg : ∀ n, Measurable (g n))
    (n : ℕ) : Measurable (markChangeComp g' g n) :=
  (hg' n).comp (((measurable_markChangeHist hg n).comp measurable_fst).prodMk
    (measurable_snd.fst.prodMk (hg n)))

omit [MeasurableSpace E] in
/-- **Composition rule for histories.** -/
theorem markChangeHist_markChangeComp (n : ℕ) (y : Fin (n + 1) → ℝ≥0∞ × E) :
    markChangeHist (markChangeComp g' g) n y = markChangeHist g' n (markChangeHist g n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [markChangeHist, Fin.init_snoc, Fin.snoc_last, ih, markChangeComp]

omit [MeasurableSpace E] in
/-- **Composition rule** for changes of marks: `Γ_{g'} ∘ Γ_g = Γ_{g' ⋆ g}`. -/
theorem markChangePath_markChangePath (ω : ℕ → ℝ≥0∞ × E) :
    markChangePath g' (markChangePath g ω) = markChangePath (markChangeComp g' g) ω := by
  funext n
  rcases n with _ | n
  · rfl
  · refine Prod.ext rfl ?_
    change g' n (mppHist seqTime seqMark n (markChangePath g ω),
        mppNext seqTime seqMark n (markChangePath g ω)) =
      markChangeComp g' g n (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)
    rw [mppHist_markChangePath]
    rfl

omit [MeasurableSpace E] in
/-- The predictable mark maps compose: `γ_{g'}(Γ_g ω) ∘ γ_g(ω) = γ_{g' ⋆ g}(ω)`. -/
theorem markChangeMap_markChangeComp (ω : ℕ → ℝ≥0∞ × E) (q : ℝ≥0∞ × E) :
    markChangeMap seqTime seqMark g' (markChangePath g ω) (markChangeMap seqTime seqMark g ω q) =
      markChangeMap seqTime seqMark (markChangeComp g' g) ω q := by
  change (q.1, g' (mppIndex seqTime ω q.1)
      (mppHist seqTime seqMark (mppIndex seqTime ω q.1) (markChangePath g ω),
        (q.1, g (mppIndex seqTime ω q.1) (mppHist seqTime seqMark (mppIndex seqTime ω q.1) ω, q))))
    = _
  rw [mppHist_markChangePath]
  rfl

/-- **Transport of the counting measure by a composition.** On an increasing outcome the
counting measure of `Γ_{g'}(Γ_g(ω))` is the image of `ξ(ω)` under `γ_{g'}(Γ_g ω) ∘ γ_g(ω)`. -/
theorem mppCounting_markChangePath_markChangePath (hg' : ∀ n, Measurable (g' n))
    (hg : ∀ n, Measurable (g n)) {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime) :
    mppCounting seqTime seqMark (markChangePath g' (markChangePath g ω)) =
      (mppCounting seqTime seqMark ω).map
        (markChangeMap seqTime seqMark g' (markChangePath g ω) ∘
          markChangeMap seqTime seqMark g ω) := by
  rw [markChangePath_markChangePath,
    mppCounting_markChangePath (measurable_markChangeComp hg' hg) hω]
  congr 1
  funext q
  exact (markChangeMap_markChangeComp ω q).symm

/-- **Transport of integrals by a composition** of changes of marks:
`∫ f d(Γ_{g'} ∘ Γ_g)(ξ) = ∫ f(s, γ_{g'}(Γ_g, s, γ_g(s, z))) dξ(s, z)`. -/
theorem lintegral_mppCounting_markChangePath_markChangePath (hg' : ∀ n, Measurable (g' n))
    (hg : ∀ n, Measurable (g n)) {ω : ℕ → ℝ≥0∞ × E} (hω : ω ∈ mppIncreasing seqTime)
    {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(mppCounting seqTime seqMark (markChangePath g' (markChangePath g ω))) =
      ∫⁻ q, f (markChangeMap seqTime seqMark g' (markChangePath g ω)
        (markChangeMap seqTime seqMark g ω q)) ∂(mppCounting seqTime seqMark ω) := by
  rw [mppCounting_markChangePath_markChangePath hg' hg hω,
    lintegral_map hf ((measurable_markChangeMap hg' _).comp (measurable_markChangeMap hg ω))]
  rfl

end Composition

/-! ### Left inverses -/

section LeftInverse

variable {E : Type*} [MeasurableSpace E]
  {g φ ψ ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

omit [MeasurableSpace E] in
/-- **Left inverse criterion, pointwise**, for changes of marks. `Γ_ψ` undoes
`Γ_φ` at `ω` if and only if `ψₙ(Y'ₙ, Tₙ₊₁, φₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)) = Zₙ₊₁` for every `n`, where
`Y'ₙ = markChangeHist φ n Yₙ` is the history after the first change. -/
theorem markChangePath_leftInverse_iff (ω : ℕ → ℝ≥0∞ × E) :
    markChangePath ψ (markChangePath φ ω) = ω ↔
      ∀ n, ψ n (markChangeHist φ n (mppHist seqTime seqMark n ω),
        (seqTime (n + 1) ω, φ n (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω))) =
          seqMark (n + 1) ω := by
  rw [markChangePath_markChangePath]
  constructor
  · intro h n
    exact congrArg (fun w : ℕ → ℝ≥0∞ × E => (w (n + 1)).2) h
  · intro h
    funext n
    rcases n with _ | n
    · rfl
    · exact Prod.ext rfl (h n)

omit [MeasurableSpace E] in
/-- **Left inverse criterion, almost surely**, for changes of marks. For any
measure `P` on the sequence space, `Γ_ψ ∘ Γ_φ = id` `P`-almost surely if and only if, for every
`n`, `ψₙ(Y'ₙ, Tₙ₊₁, φₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)) = Zₙ₊₁` `P`-almost surely. -/
theorem ae_markChangePath_leftInverse_iff {m : MeasurableSpace (ℕ → ℝ≥0∞ × E)}
    (P : Measure (ℕ → ℝ≥0∞ × E)) :
    (∀ᵐ ω ∂P, markChangePath ψ (markChangePath φ ω) = ω) ↔
      ∀ n, ∀ᵐ ω ∂P, ψ n (markChangeHist φ n (mppHist seqTime seqMark n ω),
        (seqTime (n + 1) ω, φ n (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω))) =
          seqMark (n + 1) ω := by
  rw [← ae_all_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun ω =>
    markChangePath_leftInverse_iff ω)

/-- The left inverse of a change of marks with a left inverse `g*` in the mark variable:
`ψₙ(y', t, z) = g*ₙ(Y(y'), t, z)` with `Y(y') = markChangeHistInv g* n y'` the old history,
a change of marks predictable for the new process. -/
def markChangeInv (ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) :
    ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E :=
  fun n p => ginv n (markChangeHistInv ginv n p.1, p.2)

theorem measurable_markChangeInv (hginv : ∀ n, Measurable (ginv n)) (n : ℕ) :
    Measurable (markChangeInv ginv n) :=
  (hginv n).comp (((measurable_markChangeHistInv hginv n).comp measurable_fst).prodMk
    measurable_snd)

omit [MeasurableSpace E] in
/-- **An invertible change of marks has a predictable left inverse.** If each `gₙ(y, t, ·)` has
the left inverse `g*ₙ(y, t, ·)`, then `Γ_ψ ∘ Γ_g = id` everywhere, with `ψ = markChangeInv g*`. -/
theorem markChangePath_markChangeInv (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (ω : ℕ → ℝ≥0∞ × E) : markChangePath (markChangeInv ginv) (markChangePath g ω) = ω :=
  (markChangePath_leftInverse_iff ω).2 fun n =>
    (congrArg (fun y => ginv n (y, ((mppNext seqTime seqMark n ω).1,
        g n (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω))))
      (markChangeHistInv_markChangeHist hleft n _)).trans
      (hleft n _ (mppNext seqTime seqMark n ω))

end LeftInverse

end ProbabilityTheory.MarkedPointProcess
