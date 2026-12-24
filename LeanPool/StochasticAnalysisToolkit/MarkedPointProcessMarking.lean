/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessProduct
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityExistence

/-!
# The marking theorem for a predictable intensity

Independent marks with a common law `ρ` are attached to the points of a marked point process with a
predictable intensity `λ` with respect to `ν`. The points with the pairs of marks have the intensity
`λ` with respect to `ν ⊗ ρ`. The filtration is defined by sections: an event is known at time `t` if
it is known for the process, for every value of the new marks, and if it does not depend on the new
marks of the points after `t`.

## Main results

* `HasPredictableIntensity.map_mark`: the image of the marks by a measurable function.
* `HasPredictableIntensity.marking`: **the marking theorem**.
* `exists_hasPredictableIntensity_one`: for every finite measure `ν ≠ 0` on a measurable space there
  is a marked point process of intensity `1` with respect to `ν`. The space need not be standard
  Borel.

## References

* J. F. C. Kingman, *Poisson Processes*, Oxford University Press 1993, Section 5.2 (the marking
  theorem for Poisson processes).
* P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer 1981, Chapter VIII,
  doi:10.1007/978-1-4684-9477-8.
-/

@[expose] public section

open MeasureTheory Set
open IsotropicVariance.Infra.EfronStein (measurePreserving_update_infinitePi)
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F]

section Agree

variable {𝓕 : Filtration ℝ≥0∞ mΩ}

/-- A predictable function takes the same value at two outcomes that agree strictly before `t`. -/
theorem predictable_eq_of_agree {ω ω' : Ω} {t : ℝ≥0∞} (h0 : ∀ A, MeasurableSet[𝓕 ⊥] A →
      (ω ∈ A ↔ ω' ∈ A)) (h : ∀ s < t, ∀ A, MeasurableSet[𝓕 s] A → (ω ∈ A ↔ ω' ∈ A))
    {H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞} (hH : Measurable[predictableMark 𝓕] H) (z : E) :
    H ((t, ω), z) = H ((t, ω'), z) := by
  have key : ∀ B, MeasurableSet[𝓕.predictable] B → ((t, ω) ∈ B ↔ (t, ω') ∈ B) := by
    intro B hB
    induction B, hB using MeasurableSpace.generateFrom_induction with
    | hC B hB _ =>
      rcases hB with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
      · simp only [mem_prod, h0 A hA]
      · simp only [mem_prod, mem_Ioi]
        exact and_congr_right fun hi => h i hi A hA
    | empty => simp
    | compl B _ ih => simp only [mem_compl_iff, ih]
    | iUnion B _ ih => simp only [mem_iUnion, ih]
  have h1 : Measurable[𝓕.predictable] fun p : ℝ≥0∞ × Ω => H (p, z) := by
    let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
    exact hH.comp (measurable_id.prodMk measurable_const)
  exact ((key _ (h1 (measurableSet_singleton (H ((t, ω), z))))).1 rfl).symm

end Agree

/-- The mean of a function of a sequence of independent variables and of its term `n`, if the
function does not depend on this term. -/
theorem lintegral_infinitePi_term (ρ : Measure F) [IsProbabilityMeasure ρ] (n : ℕ)
    {G : (ℕ → F) × F → ℝ≥0∞} (hG : Measurable G)
    (h : ∀ ζ z z', G (Function.update ζ n z, z') = G (ζ, z')) :
    ∫⁻ ζ, G (ζ, ζ n) ∂(Measure.infinitePi fun _ => ρ) =
      ∫⁻ ζ, ∫⁻ z, G (ζ, z) ∂ρ ∂(Measure.infinitePi fun _ => ρ) := by
  have hm := measurePreserving_update_infinitePi (fun _ : ℕ => ρ) n
  rw [← hm.lintegral_comp (f := fun ζ => G (ζ, ζ n))
    (hG.comp (measurable_id.prodMk (measurable_pi_apply n))), ← lintegral_prod _ hG.aemeasurable]
  exact lintegral_congr fun p => by simp [h]

/-- The events known at time `t` for the points `T` and their marks `ζ`. -/
def markFiltration (𝓕 : Filtration ℝ≥0∞ mΩ) (T : ℕ → Ω → ℝ≥0∞) :
    Filtration ℝ≥0∞ (inferInstance : MeasurableSpace (Ω × (ℕ → F))) where
  seq t :=
    { MeasurableSet' := fun A => MeasurableSet A ∧
        (∀ ζ, MeasurableSet[𝓕 t] ((fun ω => (ω, ζ)) ⁻¹' A)) ∧
        ∀ ω ζ ζ', (∀ n, T n ω ≤ t → ζ n = ζ' n) → ((ω, ζ) ∈ A ↔ (ω, ζ') ∈ A)
      measurableSet_empty := ⟨.empty, fun _ => @MeasurableSet.empty _ (𝓕 t), by simp⟩
      measurableSet_compl := fun A h => ⟨h.1.compl, fun ζ => (h.2.1 ζ).compl,
        fun ω ζ ζ' hζ => not_congr (h.2.2 ω ζ ζ' hζ)⟩
      measurableSet_iUnion := fun A h => ⟨.iUnion fun i => (h i).1,
        fun ζ => by
          rw [preimage_iUnion]
          exact @MeasurableSet.iUnion _ _ (𝓕 t) _ _ fun i => (h i).2.1 ζ,
        fun ω ζ ζ' hζ => by
          simp only [mem_iUnion]
          exact exists_congr fun i => (h i).2.2 ω ζ ζ' hζ⟩ }
  mono' := fun s t hst A h => ⟨h.1, fun ζ => 𝓕.mono hst _ (h.2.1 ζ),
    fun ω ζ ζ' hζ => h.2.2 ω ζ ζ' fun n hn => hζ n (hn.trans hst)⟩
  le' := fun _ _ h => h.1

/-- An event of `𝓕` is an event of the larger filtration. -/
theorem measurable_fst_markFiltration (𝓕 : Filtration ℝ≥0∞ mΩ) (T : ℕ → Ω → ℝ≥0∞) (t : ℝ≥0∞) :
    Measurable[markFiltration (F := F) 𝓕 T t, 𝓕 t] Prod.fst := fun _ hA =>
  ⟨measurable_fst (𝓕.le t _ hA), fun _ => hA, fun _ _ _ _ => Iff.rfl⟩

/-- A predictable function stays predictable for the larger filtration. -/
theorem measurable_comp_fst_markFiltration {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {β : Type*}
    [MeasurableSpace β] {g : (ℝ≥0∞ × Ω) × E → β} (hg : Measurable[predictableMark 𝓕] g) :
    Measurable[predictableMark (markFiltration (F := F) 𝓕 T)]
      fun x : (ℝ≥0∞ × (Ω × (ℕ → F))) × E => g ((x.1.1, x.1.2.1), x.2) :=
  hg.comp (measurable_predictableMark_map (measurable_fst_markFiltration 𝓕 T) measurable_snd)

namespace HasPredictableIntensity

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {ν : Measure E} {τ : ℝ}

/-- **The image of the marks.** If the intensity depends on the mark `z` through `π z`, then the
points with the marks `π Zₙ` have the same intensity, with respect to the image of `ν`. -/
theorem map_mark [SFinite ν] {π : E → F} (hπ : Measurable π) {lam : (ℝ≥0∞ × Ω) × F → ℝ≥0}
    (hlam : Measurable[predictableMark 𝓕] lam)
    (H : HasPredictableIntensity P 𝓕 T Z ν (fun x => lam (x.1, π x.2)) τ) :
    HasPredictableIntensity P 𝓕 T (fun n ω => π (Z n ω)) (ν.map π) lam τ := by
  refine ⟨H.pos, H.increasing, H.measurableSet_le,
    fun n t A ht hA => H.measurableSet_mark n t (π ⁻¹' A) ht (hπ hA), hlam, fun G hG => ?_⟩
  have hπ' : Measurable[predictableMark 𝓕, predictableMark 𝓕]
      fun x : (ℝ≥0∞ × Ω) × E => (x.1, π x.2) :=
    measurable_predictableMark_map (φ := id) (fun t => @measurable_id _ (𝓕 t))
      (hπ.comp measurable_snd)
  refine (H.lintegral_tsum _ (hG.comp hπ')).trans (lintegral_congr fun ω => ?_)
  have mq : Measurable fun q : ℝ × F => ((ENNReal.ofReal q.1, ω), q.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have hp : MeasurePreserving (Prod.map id π) ((volume.restrict (Ioc 0 τ)).prod ν)
      ((volume.restrict (Ioc 0 τ)).prod (ν.map π)) :=
    (MeasurePreserving.id _).prod ⟨hπ, rfl⟩
  exact hp.lintegral_comp (f := fun q : ℝ × F => G ((ENNReal.ofReal q.1, ω), q.2) *
    lam ((ENNReal.ofReal q.1, ω), q.2)) (((hG.mono (predictableMark_le _) le_rfl).comp mq).mul
      ((hlam.mono (predictableMark_le _) le_rfl).comp mq).coe_nnreal_ennreal)

/-- **The marking theorem.** Let the points `(Tₙ, Zₙ)` have the predictable intensity `λ` with
respect to `ν`, and let `ζₙ` be independent marks with law `ρ`, independent of the process. The
points with the marks `(Zₙ, ζₙ)` have the intensity `λ` with respect to `ν ⊗ ρ`. No bound on `λ` is
needed. -/
theorem marking [SFinite P] [SFinite ν] {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) (ρ : Measure F) [IsProbabilityMeasure ρ] :
    HasPredictableIntensity (P.prod (Measure.infinitePi fun _ : ℕ => ρ)) (markFiltration 𝓕 T)
      (fun n p => T n p.1) (fun n p => (Z n p.1, p.2 n)) (ν.prod ρ)
      (fun x => lam ((x.1.1, x.1.2.1), x.2.1)) τ := by
  have hfst := measurable_fst_markFiltration (F := F) 𝓕 T
  have hpt : ∀ n t, MeasurableSet[markFiltration (F := F) 𝓕 T t]
      {p : Ω × (ℕ → F) | T n p.1 ≤ t} := fun n t => hfst t (H.measurableSet_le n t)
  -- the new mark of a point is known when the point occurs
  have hnew : ∀ n t (B : Set F), MeasurableSet B → MeasurableSet[markFiltration (F := F) 𝓕 T t]
      {p : Ω × (ℕ → F) | T n p.1 ≤ t ∧ p.2 n ∈ B} := fun n t B hB => by
    refine ⟨((markFiltration 𝓕 T).le t _ (hpt n t)).inter
      (hB.preimage ((measurable_pi_apply n).comp measurable_snd)), fun ζ => ?_, fun ω ζ ζ' h => ?_⟩
    · by_cases hζ : ζ n ∈ B
      · simpa [hζ] using H.measurableSet_le n t
      · simp [hζ]
    · refine and_congr_right fun hn => ?_
      change ζ n ∈ B ↔ ζ' n ∈ B
      rw [h n hn]
  have hmk : ∀ n t (A : Set (E × F)), t ≠ ⊤ → MeasurableSet A →
      MeasurableSet[markFiltration (F := F) 𝓕 T t]
        {p : Ω × (ℕ → F) | T n p.1 ≤ t ∧ (Z n p.1, p.2 n) ∈ A} := fun n t A ht hA => by
    have h1 : Measurable[@comapOn _ _ (markFiltration (F := F) 𝓕 T t) id
        {p : Ω × (ℕ → F) | T n p.1 ≤ t}] fun p : Ω × (ℕ → F) => (Z n p.1, p.2 n) :=
      Measurable.prodMk
        (measurable_markOn (hpt n t) fun B hB => hfst t (H.measurableSet_mark n t B ht hB))
        (measurable_markOn (hpt n t) (hnew n t))
    exact (measurableSet_comapOn_id_iff (hpt n t)).1 (h1 hA)
  have hl : Measurable[predictableMark (markFiltration (F := F) 𝓕 T)]
      fun x : (ℝ≥0∞ × (Ω × (ℕ → F))) × (E × F) => lam ((x.1.1, x.1.2.1), x.2.1) :=
    H.measurable_intensity.comp (measurable_predictableMark_map hfst measurable_snd.fst)
  refine ⟨fun n p => H.pos n p.1, fun n p => H.increasing n p.1, hpt, hmk, hl, fun G hG => ?_⟩
  set Q : Measure (ℕ → F) := Measure.infinitePi fun _ => ρ
  have hG' : Measurable G := hG.mono (predictableMark_le _) le_rfl
  -- the function of `(t, ω, z)` for fixed new marks
  have hsec : ∀ ζ : ℕ → F, Measurable[predictableMark 𝓕]
      fun x : (ℝ≥0∞ × Ω) × E => ∫⁻ e, G ((x.1.1, (x.1.2, ζ)), (x.2, e)) ∂ρ := fun ζ => by
    have h1 : Measurable[(predictableMark 𝓕).prod inferInstance]
        fun y : ((ℝ≥0∞ × Ω) × E) × F => G ((y.1.1.1, (y.1.1.2, ζ)), (y.1.2, y.2)) := by
      have h2 := hG.comp (measurable_predictableMark_map (𝓕 := 𝓕) (𝓖 := markFiltration 𝓕 T)
        (φ := fun ω => (ω, ζ)) (fun t A hA => hA.2.1 ζ) (ψ := fun q : ℝ≥0∞ × (E × F) => q.2)
        measurable_snd)
      let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
      exact h2.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
    exact Measurable.lintegral_prod_right' h1
  have hterm : ∀ n, Measurable fun p : Ω × (ℕ → F) =>
      if T n p.1 ≤ ENNReal.ofReal τ then G ((T n p.1, p), (Z n p.1, p.2 n)) else 0 := fun n =>
    measurable_markedTerm (T := fun p : Ω × (ℕ → F) => T n p.1) (Z := fun p => (Z n p.1, p.2 n))
      (fun p => H.pos n p.1) (hpt n) (hmk n) hG ENNReal.ofReal_ne_top
  -- the same terms with one more variable in place of the new mark
  have hterm₁ : ∀ n, Measurable fun r : (Ω × (ℕ → F)) × F => if T n r.1.1 ≤ ENNReal.ofReal τ then
      G ((T n r.1.1, r.1), (Z n r.1.1, r.2)) else 0 := fun n => by
    have hD : MeasurableSet {ω | T n ω ≤ ENNReal.ofReal τ} := 𝓕.le _ _ (H.measurableSet_le n _)
    have hD' : MeasurableSet {r : (Ω × (ℕ → F)) × F | T n r.1.1 ≤ ENNReal.ofReal τ} :=
      hD.preimage measurable_fst.fst
    have hz : Measurable[comapOn id {ω | T n ω ≤ ENNReal.ofReal τ}] (Z n) := fun B hB =>
      (measurableSet_comapOn_id_iff hD).2
        (𝓕.le _ _ (H.measurableSet_mark n _ B ENNReal.ofReal_ne_top hB))
    have hz' : Measurable[comapOn id {r : (Ω × (ℕ → F)) × F | T n r.1.1 ≤ ENNReal.ofReal τ}]
        fun r : (Ω × (ℕ → F)) × F => Z n r.1.1 := fun B hB =>
      (measurableSet_comapOn_id_iff hD').2
        (((measurableSet_comapOn_id_iff hD).1 (hz hB)).preimage measurable_fst.fst)
    have h1 : Measurable[comapOn id {r : (Ω × (ℕ → F)) × F | T n r.1.1 ≤ ENNReal.ofReal τ}]
        fun r : (Ω × (ℕ → F)) × F => G ((T n r.1.1, r.1), (Z n r.1.1, r.2)) :=
      hG'.comp (Measurable.prodMk
        ((((H.measurable_time n).comp measurable_fst.fst).prodMk measurable_fst).mono
          (le_comapOn_id _ _) le_rfl)
        (hz'.prodMk (measurable_snd.mono (le_comapOn_id _ _) le_rfl)))
    convert measurable_indicator_of_comapOn_id hD' h1 using 1
    funext r
    simp [indicator_apply]
  have hterm₂ : ∀ n, Measurable fun p : Ω × (ℕ → F) => ∫⁻ e, (if T n p.1 ≤ ENNReal.ofReal τ then
      G ((T n p.1, p), (Z n p.1, e)) else 0) ∂ρ := fun n => (hterm₁ n).lintegral_prod_right'
  have h1 : ∀ n, ∫⁻ p, (if T n p.1 ≤ ENNReal.ofReal τ then
      G ((T n p.1, p), (Z n p.1, p.2 n)) else 0) ∂(P.prod Q) = ∫⁻ p, ∫⁻ e,
        (if T n p.1 ≤ ENNReal.ofReal τ then G ((T n p.1, p), (Z n p.1, e)) else 0) ∂ρ ∂(P.prod Q) :=
    fun n => by
      rw [lintegral_prod _ (hterm n).aemeasurable, lintegral_prod _ (hterm₂ n).aemeasurable]
      refine lintegral_congr fun ω => ?_
      refine lintegral_infinitePi_term ρ n (G := fun q : (ℕ → F) × F =>
        if T n ω ≤ ENNReal.ofReal τ then G ((T n ω, (ω, q.1)), (Z n ω, q.2)) else 0)
        ((hterm₁ n).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
        fun ζ z z' => ?_
      have hne : ∀ s < T n ω, ∀ i, T i ω ≤ s → Function.update ζ n z i = ζ i :=
        fun s hs i hi => Function.update_of_ne (fun h => absurd (h ▸ hi) (not_le.2 hs)) _ _
      simp only
      rw [predictable_eq_of_agree (𝓕 := markFiltration 𝓕 T) (ω := (ω, Function.update ζ n z))
        (ω' := (ω, ζ)) (fun A hA => hA.2.2 ω _ _ (hne _ (H.pos n ω)))
        (fun s hs A hA => hA.2.2 ω _ _ (hne s hs)) hG]
  rw [MeasureTheory.lintegral_tsum fun n => (hterm n).aemeasurable]
  simp only [h1]
  rw [← MeasureTheory.lintegral_tsum fun n => (hterm₂ n).aemeasurable,
    lintegral_prod_symm _ (Measurable.tsum hterm₂).aemeasurable]
  have mr : Measurable fun p : (Ω × (ℕ → F)) × (ℝ × (E × F)) =>
      ((ENNReal.ofReal p.2.1, p.1), p.2.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_snd.fst).prodMk measurable_fst).prodMk
      measurable_snd.snd
  have hr := (hG'.comp mr).mul
    ((hl.mono (predictableMark_le _) le_rfl).comp mr).coe_nnreal_ennreal
  refine Eq.trans ?_ (lintegral_prod_symm _ (hr.lintegral_prod_right'
    (ν := (volume.restrict (Ioc 0 τ)).prod (ν.prod ρ))).aemeasurable).symm
  refine lintegral_congr fun ζ => ?_
  refine Eq.trans (lintegral_congr fun ω => tsum_congr fun n => ?_)
    ((H.lintegral_tsum _ (hsec ζ)).trans (lintegral_congr fun ω => ?_))
  · split_ifs <;> simp
  · have hr₁ := hr.comp (measurable_prodMk_left (x := ((ω, ζ) : Ω × (ℕ → F))))
    have hp : MeasurePreserving (fun q : (ℝ × E) × F => (q.1.1, (q.1.2, q.2)))
        (((volume.restrict (Ioc 0 τ)).prod ν).prod ρ)
        ((volume.restrict (Ioc 0 τ)).prod (ν.prod ρ)) :=
      measurePreserving_prodAssoc _ _ _
    refine Eq.trans ?_ ((lintegral_prod _ (hr₁.comp hp.measurable).aemeasurable).symm.trans
      (hp.lintegral_comp hr₁))
    exact lintegral_congr fun q => (lintegral_mul_const' _ _ ENNReal.coe_ne_top).symm

end HasPredictableIntensity

/-- **Poisson points with marks in any measurable space.** For a finite measure `ν ≠ 0` there is a
marked point process of intensity `1` with respect to `ν`, on every `[0, τ]`. -/
theorem exists_hasPredictableIntensity_one (ν : Measure E) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∃ (P : Measure ((ℕ → ℝ≥0∞ × Unit) × (ℕ → E))) (𝓕 : Filtration ℝ≥0∞ inferInstance)
      (T : ℕ → (ℕ → ℝ≥0∞ × Unit) × (ℕ → E) → ℝ≥0∞) (Z : ℕ → (ℕ → ℝ≥0∞ × Unit) × (ℕ → E) → E),
      IsProbabilityMeasure P ∧
        ∀ τ, 0 ≤ τ → HasPredictableIntensity P 𝓕 T Z ν (fun _ => 1) τ := by
  let m : ℝ≥0 := (ν univ).toNNReal
  have hm : (m : ℝ≥0∞) = ν univ := ENNReal.coe_toNNReal (measure_ne_top ν _)
  have hm0 : ν univ ≠ 0 := fun h => hν (Measure.measure_univ_eq_zero.1 h)
  let ρ : Measure E := (ν univ)⁻¹ • ν
  have hρ : IsProbabilityMeasure ρ :=
    ⟨by simp [ρ, ENNReal.inv_mul_cancel hm0 (measure_ne_top ν _)]⟩
  have e : ((m • Measure.dirac ()).prod ρ).map Prod.snd = ν := by
    rw [Measure.map_snd_prod, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one, hm, smul_smul, ENNReal.mul_inv_cancel hm0 (measure_ne_top ν _), one_smul]
  obtain ⟨P, 𝓕, T, Z, lam, hP, H, -, hl, -⟩ := exists_hasPredictableIntensity
    (m • Measure.dirac ()) (y := fun _ _ => 1) (fun _ => measurable_const) (ε := 1) (C := 1)
    one_pos (fun _ _ => le_rfl) fun _ _ => le_rfl
  have hl' : lam = fun _ => 1 := funext fun x => le_antisymm (hl x).2 (hl x).1
  subst hl'
  exact ⟨P.prod (Measure.infinitePi fun _ => ρ), _, _, _, inferInstance, fun τ hτ =>
    e ▸ ((H τ hτ).marking ρ).map_mark (lam := fun _ => 1) measurable_snd
      (@measurable_const _ _ _ (predictableMark _) _)⟩

end ProbabilityTheory.MarkedPointProcess
