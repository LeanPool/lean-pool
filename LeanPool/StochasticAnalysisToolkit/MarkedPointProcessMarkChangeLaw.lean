/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMarkChange
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoisson

/-!
# Law of a marked point process after a predictable change of marks

Let `Q = mppLaw G μ₀` be the law of a marked point process `(Tₙ, Zₙ)ₙ` on the sequence space,
with conditional laws `Gₙ(Yₙ)` of the next point given the history `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`. A
predictable change of marks `gₙ` (`markChange`) keeps the times and replaces the marks by
`Z'₀ = Z₀`, `Z'ₙ₊₁ = gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)`; on the sequence space this is the path map
`markChangePath g`, and the new history is a measurable function `markChangeHist g n` of the old
one.

The conditional law of the new next point given the old history is the image of `Gₙ(Yₙ)` under
the mark map `(t, z) ↦ (t, gₙ(Yₙ, t, z))`. For this to be a kernel of the *new* history, the
image must depend on `Yₙ` only through `Y'ₙ`; this is the hypothesis of
`map_markChangePath_mppLaw`. It holds when `gₙ(y, t, ·)` has a measurable left inverse
`g*ₙ(y, t, ·)` (the case of `mppFiltration_markChange_eq_of_leftInverse`): then the old history
is a measurable function `markChangeHistInv g* n` of the new one, and the kernels of the changed
process are `markChangeKernel`.

## Main results

* `markedHazard_map`: for a measurable map `f` of `[0, ∞] × E` which keeps the time coordinate,
  the hazard measure of the image law is the image of the hazard measure, `L_{G ∘ f⁻¹} = L_G ∘ f⁻¹`.
* `map_markChangePath_mppLaw`: **law of the changed process**. If the kernels `G'ₙ` of the new
  history satisfy `G'ₙ(Y'ₙ) = Gₙ(Yₙ) ∘ (mark map)⁻¹`, the changed process has law `mppLaw G' μ₀`.
* `mppKernelCompensator_markChangePath`: its compensator is the image of the old compensator
  under the predictable mark map `(t, z) ↦ (t, gₙ(Yₙ, t, z))` on `(Tₙ, Tₙ₊₁]`.
* `map_markChangePath_mppLaw_markChangeKernel`: for a change of marks with a measurable left
  inverse, the changed process has law `mppLaw (markChangeKernel G g g*) μ₀`.
* `map_markChangePath_mppLaw_girsanovKernel_poissonMPPKernel`: **change of marks and change of
  measure for the Poisson process**. Let `P` be the Poisson process with finite mark intensity
  `ν`, `yₙ(Yₙ, t, z) ≥ 0` a measurable predictable factor and `Pʸ` the law with compensator
  `y(t, z) dt ν(dz)` (`girsanovKernel`). If on each stratum the image of
  `yₙ(Yₙ, t, z) 1{Tₙ < t} dt ν(dz)` under the mark map is `1{Tₙ < t} dt ν(dz)` (and the mark
  `z₀` at `t = ∞` is kept), then under `Pʸ` the changed process is again the Poisson process with
  mark intensity `ν`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-! ### Hazard measure of an image law -/

/-- **Hazard measure of an image law.** If `f` is measurable and keeps the time coordinate, the
hazard measure of `G ∘ f⁻¹` is the image of the hazard measure of `G` under `f`. -/
theorem markedHazard_map {f : ℝ≥0∞ × E → ℝ≥0∞ × E} (hf : Measurable f)
    (hft : ∀ q, (f q).1 = q.1) (G : Measure (ℝ≥0∞ × E)) :
    markedHazard (G.map f) = (markedHazard G).map f := by
  have hpre : ∀ A : Set ℝ≥0∞, f ⁻¹' (A ×ˢ univ) = A ×ˢ univ := fun A => by
    ext q
    simp [hft]
  have hd : markedHazardDensity (G.map f) ∘ f = markedHazardDensity G := by
    funext q
    simp only [Function.comp_apply, markedHazardDensity, indicator_apply, mem_prod, mem_Iio,
      mem_univ, and_true, hft]
    rw [Measure.map_apply hf (measurableSet_Ici.prod MeasurableSet.univ), hpre]
  rw [markedHazard, markedHazard, ← hd]
  exact (Measure.map_withDensity_comp hf (measurable_markedHazardDensity _)).symm

/-! ### The change of marks on histories and paths -/

/-- The new history as a function of the old one: `markChangeHist g n (Yₙ) = Y'ₙ`, where
`Z'₀ = Z₀` and `Z'ₖ₊₁ = gₖ(Yₖ, Tₖ₊₁, Zₖ₊₁)`. -/
def markChangeHist (g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) :
    (n : ℕ) → (Fin (n + 1) → ℝ≥0∞ × E) → Fin (n + 1) → ℝ≥0∞ × E
  | 0 => id
  | n + 1 => fun y => Fin.snoc (α := fun _ => ℝ≥0∞ × E) (markChangeHist g n (Fin.init y))
      ((y (Fin.last (n + 1))).1, g n (Fin.init y, y (Fin.last (n + 1))))

variable {g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

theorem measurable_markChangeHist (hg : ∀ n, Measurable (g n)) (n : ℕ) :
    Measurable (markChangeHist g n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have hinit : Measurable fun w : Fin (n + 1 + 1) → ℝ≥0∞ × E => Fin.init w :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact (measurable_snoc_prod n).comp ((ih.comp hinit).prodMk
      ((measurable_pi_apply _).fst.prodMk ((hg n).comp (hinit.prodMk (measurable_pi_apply _)))))

omit [MeasurableSpace E] in
/-- The change of marks keeps the last time of a history. -/
theorem markChangeHist_last_fst (n : ℕ) (y : Fin (n + 1) → ℝ≥0∞ × E) :
    (markChangeHist g n y (Fin.last n)).1 = (y (Fin.last n)).1 := by
  cases n with
  | zero => rfl
  | succ n => simp [markChangeHist]

omit [MeasurableSpace E] in
/-- The history of the changed process is `markChangeHist g n` of the old history. -/
theorem mppHist_markChange {Ω : Type*} (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    mppHist T (markChange T Z g) n ω = markChangeHist g n (mppHist T Z n ω) := by
  induction n with
  | zero =>
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ n ih =>
    rw [mppHist_succ (Z := markChange T Z g), ih, mppHist_succ (Z := Z)]
    simp only [markChangeHist, Fin.init_snoc, Fin.snoc_last]
    rfl

/-- The changed process on the sequence space: `(Tₙ, Z'ₙ)ₙ`, with `Z'` given by `markChange`. -/
def markChangePath (g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E)
    (ω : ℕ → ℝ≥0∞ × E) : ℕ → ℝ≥0∞ × E :=
  fun n => (seqTime n ω, markChange seqTime seqMark g n ω)

theorem measurable_markChangePath (hg : ∀ n, Measurable (g n)) :
    Measurable (markChangePath g) :=
  Measurable.of_eval fun n => (measurable_seqTime n).prodMk
    (measurable_markChange measurable_seqTime measurable_seqMark hg n)

omit [MeasurableSpace E] in
theorem mppHist_markChangePath (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) :
    mppHist seqTime seqMark n (markChangePath g ω) =
      markChangeHist g n (mppHist seqTime seqMark n ω) :=
  mppHist_markChange seqTime seqMark n ω

/-! ### Law of the changed process -/

variable {G G' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} {μ₀ : Measure (ℝ≥0∞ × E)}

/-- A probability measure `Q` on the sequence space is `mppLaw G μ₀` as soon as its first point
has law `μ₀` and the joint law of the history `Yₙ` and of the next point is `law(Yₙ) ⊗ Gₙ`. -/
theorem eq_mppLaw_of_map_eq_compProd [∀ n, IsMarkovKernel (G n)] [IsProbabilityMeasure μ₀]
    {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q] (h0 : Q.map (fun ω => ω 0) = μ₀)
    (hG : ∀ n, Q.map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) =
      Q.map (mppHist seqTime seqMark n) ⊗ₘ G n) :
    Q = mppLaw G μ₀ := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  have hpre : ∀ n, Q.map (mppHist seqTime seqMark n) =
      (mppLaw G μ₀).map (mppHist seqTime seqMark n) := by
    intro n
    induction n with
    | zero => rw [map_mppHist_zero_seq, map_mppHist_zero_seq, h0, map_apply_zero_mppLaw]
    | succ n ih =>
      have hsucc : ∀ M : Measure (ℕ → ℝ≥0∞ × E), M.map (mppHist seqTime seqMark (n + 1)) =
          (M.map fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)).map
            fun x => Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2 := by
        intro M
        rw [Measure.map_map (measurable_snoc_prod n) ((hY n).prodMk (hW n))]
        congr 1
        funext ω
        exact mppHist_succ n ω
      rw [hsucc, hsucc, map_mppHist_mppNext_mppLaw, ← ih, hG n]
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n => ?_
  have hc : TauCeti.Probability.prefixProj (ℝ≥0∞ × E) n =
      (fun (w : Fin (n + 1) → ℝ≥0∞ × E) (i : Fin n) => w i.castSucc) ∘
        mppHist seqTime seqMark n := rfl
  rw [hc, ← Measure.map_map (by fun_prop) (hY n), ← Measure.map_map (by fun_prop) (hY n),
    hpre n]

/-- **Law of the process after a predictable change of marks.** Let `G'ₙ` be kernels of the new
history such that `G'ₙ(Y'ₙ)` is the image of `Gₙ(Yₙ)` under the mark map
`(t, z) ↦ (t, gₙ(Yₙ, t, z))`. Then under `mppLaw G μ₀` the changed process `(Tₙ, Z'ₙ)ₙ` has law
`mppLaw G' μ₀`. -/
theorem map_markChangePath_mppLaw [∀ n, IsMarkovKernel (G n)] [∀ n, IsMarkovKernel (G' n)]
    [IsProbabilityMeasure μ₀] (hg : ∀ n, Measurable (g n))
    (hG' : ∀ n y, G' n (markChangeHist g n y) = (G n y).map fun q => (q.1, g n (y, q))) :
    (mppLaw G μ₀).map (markChangePath g) = mppLaw G' μ₀ := by
  have hΦ := measurable_markChangePath hg
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  refine eq_mppLaw_of_map_eq_compProd ?_ fun n => ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hΦ]
    exact map_apply_zero_mppLaw
  · have hH := measurable_markChangeHist hg n
    set ψ : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) :=
      fun p => (markChangeHist g n p.1, (p.2.1, g n p)) with hψ
    have hψm : Measurable ψ :=
      (hH.comp measurable_fst).prodMk (measurable_snd.fst.prodMk (hg n))
    have h1 : (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) ∘
        markChangePath g =
        ψ ∘ fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) := by
      funext ω
      simp only [Function.comp_apply, hψ, mppHist_markChangePath]
      rfl
    have h2 : mppHist seqTime seqMark n ∘ markChangePath g =
        markChangeHist g n ∘ mppHist seqTime seqMark n := by
      funext ω
      exact mppHist_markChangePath n ω
    rw [Measure.map_map ((hY n).prodMk (hW n)) hΦ, h1,
      ← Measure.map_map hψm ((hY n).prodMk (hW n)), map_mppHist_mppNext_mppLaw,
      Measure.map_map (hY n) hΦ, h2, ← Measure.map_map hH (hY n)]
    ext s hs
    rw [Measure.map_apply hψm hs, Measure.compProd_apply (hψm hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hH]
    refine lintegral_congr fun y => ?_
    have hf : Measurable fun q : ℝ≥0∞ × E => (q.1, g n (y, q)) :=
      measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)
    rw [hG', Measure.map_apply hf (measurable_prodMk_left hs)]
    rfl

/-- **Compensator of the changed process.** Under the hypothesis of `map_markChangePath_mppLaw`,
the compensator of the changed process, written with the kernels `G'ₙ`, is the image of the
compensator `∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} L_{Gₙ(Yₙ)}(dt, dz)` of the old process under the predictable mark
map `(t, z) ↦ (t, gₙ(Yₙ, t, z))` on `(Tₙ, Tₙ₊₁]`. -/
theorem mppKernelCompensator_markChangePath (hg : ∀ n, Measurable (g n))
    (hG' : ∀ n y, G' n (markChangeHist g n y) = (G n y).map fun q => (q.1, g n (y, q)))
    (ω : ℕ → ℝ≥0∞ × E) :
    mppKernelCompensator seqTime seqMark G' (markChangePath g ω) =
      Measure.sum fun n => ((markedHazard (G n (mppHist seqTime seqMark n ω))).restrict
        (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ)).map
          fun q => (q.1, g n (mppHist seqTime seqMark n ω, q)) := by
  simp only [mppKernelCompensator]
  congr 1
  funext n
  have hf : Measurable fun q : ℝ≥0∞ × E => (q.1, g n (mppHist seqTime seqMark n ω, q)) :=
    measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)
  rw [mppHist_markChangePath, hG', markedHazard_map hf (fun _ => rfl),
    Measure.restrict_map hf (measurableSet_Ioc.prod MeasurableSet.univ)]
  rfl

/-! ### Changes of marks with a measurable left inverse -/

/-- The old history as a function of the new one, for a left inverse `g*` of the change of
marks: `Z₀ = Z'₀` and `Zₖ₊₁ = g*ₖ(Yₖ, Tₖ₊₁, Z'ₖ₊₁)`. -/
def markChangeHistInv (ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) :
    (n : ℕ) → (Fin (n + 1) → ℝ≥0∞ × E) → Fin (n + 1) → ℝ≥0∞ × E
  | 0 => id
  | n + 1 => fun y => Fin.snoc (α := fun _ => ℝ≥0∞ × E) (markChangeHistInv ginv n (Fin.init y))
      ((y (Fin.last (n + 1))).1,
        ginv n (markChangeHistInv ginv n (Fin.init y), y (Fin.last (n + 1))))

variable {ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

theorem measurable_markChangeHistInv (hginv : ∀ n, Measurable (ginv n)) (n : ℕ) :
    Measurable (markChangeHistInv ginv n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have hinit : Measurable fun w : Fin (n + 1 + 1) → ℝ≥0∞ × E => Fin.init w :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact (measurable_snoc_prod n).comp ((ih.comp hinit).prodMk
      ((measurable_pi_apply _).fst.prodMk
        ((hginv n).comp ((ih.comp hinit).prodMk (measurable_pi_apply _)))))

omit [MeasurableSpace E] in
/-- The old history is recovered from the new one. -/
theorem markChangeHistInv_markChangeHist (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (n : ℕ) (y : Fin (n + 1) → ℝ≥0∞ × E) :
    markChangeHistInv ginv n (markChangeHist g n y) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [markChangeHist, markChangeHistInv, Fin.init_snoc, Fin.snoc_last, ih, hleft]
    exact Fin.snoc_init_self y

/-- The kernels of the changed process, for a change of marks with a measurable left inverse:
`G'ₙ(y') = Gₙ(y) ∘ (mark map)⁻¹` with `y = markChangeHistInv g* n y'` the old history. -/
noncomputable def markChangeKernel (G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E))
    (g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E)
    (hginv : ∀ n, Measurable (ginv n)) (n : ℕ) : Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E) :=
  ((Kernel.id ×ₖ G n).map fun p => (p.2.1, g n p)).comap (markChangeHistInv ginv n)
    (measurable_markChangeHistInv hginv n)

theorem isMarkovKernel_markChangeKernel [∀ n, IsMarkovKernel (G n)]
    (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n)) (n : ℕ) :
    IsMarkovKernel (markChangeKernel G g ginv hginv n) := by
  have := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ G n)
    (f := fun p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => (p.2.1, g n p))
    (measurable_snd.fst.prodMk (hg n))
  unfold markChangeKernel
  infer_instance

theorem markChangeKernel_markChangeHist [∀ n, IsSFiniteKernel (G n)]
    (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2) (n : ℕ)
    (y : Fin (n + 1) → ℝ≥0∞ × E) :
    markChangeKernel G g ginv hginv n (markChangeHist g n y) =
      (G n y).map fun q => (q.1, g n (y, q)) := by
  rw [markChangeKernel, Kernel.comap_apply, markChangeHistInv_markChangeHist hleft,
    Kernel.map_apply _ (measurable_snd.fst.prodMk (hg n)), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (measurable_snd.fst.prodMk (hg n)) measurable_prodMk_left]
  rfl

/-- **Law of the process after an invertible predictable change of marks** (the setting of
`mppFiltration_markChange_eq_of_leftInverse`). If each `gₙ(y, t, ·)` has a left inverse
`g*ₙ(y, t, ·)`, jointly measurable, then under `mppLaw G μ₀` the changed process has law
`mppLaw G' μ₀` with `G' = markChangeKernel G g g*`, and `G'ₙ(Y'ₙ)` is the image of `Gₙ(Yₙ)`
under the mark map (`markChangeKernel_markChangeHist`). -/
theorem map_markChangePath_mppLaw_markChangeKernel [∀ n, IsMarkovKernel (G n)]
    [IsProbabilityMeasure μ₀] (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2) :
    letI := isMarkovKernel_markChangeKernel (G := G) hg hginv
    (mppLaw G μ₀).map (markChangePath g) = mppLaw (markChangeKernel G g ginv hginv) μ₀ := by
  have := isMarkovKernel_markChangeKernel (G := G) hg hginv
  exact map_markChangePath_mppLaw hg (markChangeKernel_markChangeHist hg hginv hleft)

/-! ### Change of marks and change of measure for the Poisson process -/

section Poisson

variable {ν : Measure E}

/-- If the image of `y(t, z) 1{s < t} dt ν(dz)` under a map keeping the time coordinate is
`1{s < t} dt ν(dz)`, both measures give the same mass to every time set `A × E`. -/
theorem withDensity_poissonHazard_prod_univ_of_map_eq {s : ℝ≥0∞}
    {y : ℝ≥0∞ × E → ℝ≥0∞} {f : ℝ≥0∞ × E → ℝ≥0∞ × E} (hf : Measurable f)
    (hft : ∀ q, (f q).1 = q.1) (h : ((poissonHazard ν s).withDensity y).map f = poissonHazard ν s)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    (poissonHazard ν s).withDensity y (A ×ˢ univ) = poissonHazard ν s (A ×ˢ univ) := by
  conv_rhs => rw [← h]
  rw [Measure.map_apply hf (hA.prod MeasurableSet.univ)]
  congr 1
  ext q
  simp [hft]

/-- A factor `y` whose weighted Poisson hazard is carried to the Poisson hazard by a map
keeping the time coordinate satisfies the hypotheses of Girsanov's theorem; no bound on `y` is
needed. -/
theorem girsanovAdmissible_poissonNextKernel_of_map_eq [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) {s : ℝ≥0∞} {y : ℝ≥0∞ × E → ℝ≥0∞}
    {f : ℝ≥0∞ × E → ℝ≥0∞ × E} (hf : Measurable f) (hft : ∀ q, (f q).1 = q.1)
    (h : ((poissonHazard ν s).withDensity y).map f = poissonHazard ν s) :
    GirsanovAdmissible (poissonNextKernel ν z₀ s) y z₀ := by
  have hA := fun {A : Set ℝ≥0∞} (hA : MeasurableSet A) =>
    withDensity_poissonHazard_prod_univ_of_map_eq hf hft h hA
  refine ⟨fun t => ?_, fun t ht _ => ⟨t + 1, ENNReal.lt_add_right ht.ne one_ne_zero, ?_⟩,
    fun h0 => ?_, ae_poissonNextKernel_mark z₀ s⟩
  · rw [markedHazard_poissonNextKernel]
    exact poissonHazard_singleton_prod s t
  · rw [markedHazard_poissonNextKernel, hA measurableSet_Iio]
    exact poissonHazard_Iio_prod_lt_top s (ENNReal.add_lt_top.2 ⟨ht, ENNReal.one_lt_top⟩)
  · rw [← Ici_top, poissonNextKernel_Ici_prod, ENNReal.coe_eq_zero,
      ENNReal.expNeg_eq_zero_iff] at h0
    rw [markedHazard_poissonNextKernel, hA measurableSet_Iio, poissonHazard_Iio_prod, h0]

variable (ν) in
/-- **Change of marks after a change of measure: the Poisson case.** Let `ν` be a finite measure
on `E`, `yₙ ≥ 0` a measurable predictable factor and `gₙ` a measurable predictable change of
marks. Suppose that on each stratum the image of `yₙ(y, t, z) 1{Tₙ < t} dt ν(dz)` under the mark
map `(t, z) ↦ (t, gₙ(y, t, z))` is `1{Tₙ < t} dt ν(dz)`, and that the mark `z₀` at `t = ∞` is
kept. Then, under the law `Pʸ` with compensator `y(t, z) dt ν(dz)` (Jacod's Girsanov kernels of
the Poisson kernels), the changed process `(Tₙ, Z'ₙ)ₙ` is the Poisson process with mark
intensity `ν`: its law is `mppLaw (poissonMPPKernel ν z₀) μ₀`. -/
theorem map_markChangePath_mppLaw_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E)
    {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hy : ∀ n, Measurable (y n))
    (hg : ∀ n, Measurable (g n))
    (hyg : ∀ n x, ((poissonHazard ν (x (Fin.last n)).1).withDensity fun q => y n (x, q)).map
      (fun q => (q.1, g n (x, q))) = poissonHazard ν (x (Fin.last n)).1)
    (hgtop : ∀ n x, g n (x, (⊤, z₀)) = z₀) [IsProbabilityMeasure μ₀] :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel_of_map_eq z₀
        (measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)) (fun _ => rfl) (hyg n x)
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).map (markChangePath g) =
      mppLaw (poissonMPPKernel ν z₀) μ₀ := by
  have hfm : ∀ n x, Measurable fun q : ℝ≥0∞ × E => (q.1, g n (x, q)) := fun n x =>
    measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)
  have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ :=
    fun n x => girsanovAdmissible_poissonNextKernel_of_map_eq z₀ (hfm n x) (fun _ => rfl) (hyg n x)
  have _ : ∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) := fun n =>
    isMarkovKernel_girsanovKernel _ (hy n) (hadm n)
  refine map_markChangePath_mppLaw hg fun n x => ?_
  set K := girsanovKernel (poissonMPPKernel ν z₀ n) (y n) x with hK
  have hfin : ∀ t < ⊤, (markedHazard (poissonMPPKernel ν z₀ n x)).withDensity
      (fun q => y n (x, q)) (Iio t ×ˢ univ) < ⊤ := fun t ht => by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel,
      withDensity_poissonHazard_prod_univ_of_map_eq (hfm n x) (fun _ => rfl) (hyg n x)
        measurableSet_Iio]
    exact poissonHazard_Iio_prod_lt_top _ ht
  have hL : markedHazard (K.map fun q => (q.1, g n (x, q))) =
      poissonHazard ν (x (Fin.last n)).1 := by
    rw [markedHazard_map (hfm n x) (fun _ => rfl), hK,
      markedHazard_girsanovKernel_apply _ (hy n) (hadm n x) hfin, poissonMPPKernel_apply,
      markedHazard_poissonNextKernel, hyg]
  have hmeas : MeasurableSet {q : ℝ≥0∞ × E | q.1 = ⊤ → q.2 = z₀} :=
    (measurableSet_eq_fun measurable_fst measurable_const).imp
      (measurable_snd (measurableSet_singleton z₀))
  have hKz : ∀ᵐ q ∂K, q.1 = ⊤ → q.2 = z₀ :=
    (girsanovKernel_apply_absolutelyContinuous _ (hy n) x).ae_le (hadm n x).mark_top
  rw [poissonMPPKernel_apply, markChangeHist_last_fst]
  refine eq_of_restrict_eq_of_ae_top z₀ (by simp)
    (restrict_eq_of_markedHazard_eq (by simp) (by rw [markedHazard_poissonNextKernel, hL]))
    (ae_poissonNextKernel_mark z₀ _) ?_
  rw [ae_map_iff (hfm n x).aemeasurable hmeas]
  filter_upwards [hKz] with q hq hq1
  have hq' : q = (⊤, z₀) := Prod.ext hq1 (hq hq1)
  rw [hq']
  exact hgtop n x

end Poisson

end ProbabilityTheory.MarkedPointProcess
