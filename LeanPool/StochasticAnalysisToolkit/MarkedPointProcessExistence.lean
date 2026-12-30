/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessCompensator
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Marked point process laws from conditional kernels

Let `E` be a standard Borel space of marks. A *law of a marked point process* is here a
probability measure `Q` on the sequence space `ℕ → [0, ∞] × E`, read through the coordinates
`Tₙ(ω) = (ω n).1` (`seqTime`) and `Zₙ(ω) = (ω n).2` (`seqMark`). Given an initial law `μ₀` of
`(T₀, Z₀)` and Markov kernels `Gₙ` from histories `(Tᵢ, Zᵢ)_{i ≤ n}` to `[0, ∞] × E` (the law of
the next point), the Ionescu-Tulcea theorem (Mathlib's `ProbabilityTheory.Kernel.trajMeasure`)
gives the law `mppLaw μ₀ G`.

## Main results

* `map_mppHist_mppNext_mppLaw`, `condDistrib_mppLaw`: under `mppLaw μ₀ G`, the conditional law of
  `(Tₙ₊₁, Zₙ₊₁)` given the history `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` is `Gₙ(Yₙ)`.
* `map_apply_zero_mppLaw`: `(T₀, Z₀)` has law `μ₀`.
* `ae_mppLaw_lt_or_eq_top`: if each `Gₙ(y)` is carried by `{T > Tₙ(y)} ∪ {T = ∞}`, the times are
  strictly increasing while finite, almost surely: `mppLaw μ₀ G` is a marked point process.
* `lintegral_mppCounting_eq_lintegral_mppKernelCompensator_mppLaw`: its compensator is
  `ν(dt, dz) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} L_{Gₙ(Yₙ)}(dt, dz)`, `L` the hazard measure (`markedHazard`).
* `eq_mppLaw_iff`: a law `Q` equals `mppLaw μ₀ G` iff its initial law is `μ₀` and its conditional
  laws of the next point are the `Gₙ`.
* `existsUnique_mpp_condDistrib`: existence and uniqueness of the law of a marked point process
  with given initial law and conditional laws `Gₙ` of the next point.
* `eq_mppLaw_iff_markedHazard`: with the convention `Zₙ₊₁ = z₀` when `Tₙ₊₁ = ∞`, a law `Q` equals
  `mppLaw μ₀ G` iff its initial law is `μ₀` and the hazard measures of its conditional laws are
  those of the `Gₙ`.
* `existsUnique_mpp_markedHazard`: given an initial law and hazards `L_{Gₙ}` of next-point kernels
  `Gₙ` as above, there is exactly one marked point process law with these data and with
  `Zₙ₊₁ = z₀` when `Tₙ₊₁ = ∞`. The uniqueness statement is a form of Jacod's Theorem 3.4.
* `markedHazard_singleton_prod_le_one`: a hazard measure gives mass at most `1` to every time.

The existence statement takes the hazards from the kernels `Gₙ`. Jacod's Theorem 3.6 treats
existence from conditions on a predictable random measure.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 3.4).
* C. T. Ionescu Tulcea, *Mesures dans les espaces produits*, Atti Accad. Naz. Lincei Rend. 7
  (1949), 208–211.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-! ### The canonical space -/

/-- The time coordinates `Tₙ(ω) = (ω n).1` of the sequence space. -/
def seqTime (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) : ℝ≥0∞ := (ω n).1

/-- The mark coordinates `Zₙ(ω) = (ω n).2` of the sequence space. -/
def seqMark (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) : E := (ω n).2

theorem measurable_seqTime (n : ℕ) : Measurable (seqTime (E := E) n) :=
  (measurable_pi_apply n).fst

theorem measurable_seqMark (n : ℕ) : Measurable (seqMark (E := E) n) :=
  (measurable_pi_apply n).snd

/-- Reading a path indexed by `Finset.Iic n` as a history `Fin (n + 1) → [0, ∞] × E`. -/
def iicToFin (n : ℕ) (u : (i : Finset.Iic n) → ℝ≥0∞ × E) : Fin (n + 1) → ℝ≥0∞ × E :=
  fun i => u ⟨i, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.isLt)⟩

theorem measurable_iicToFin (n : ℕ) : Measurable (iicToFin (E := E) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [MeasurableSpace E] in
/-- The history at step `0` is the first point. -/
theorem mppHist_zero_seq :
    mppHist (seqTime (E := E)) seqMark 0 = (fun p (_ : Fin 1) => p) ∘ fun ω => ω 0 := by
  funext ω i
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- The law of the history at step `0` is the image of the law of the first point. -/
theorem map_mppHist_zero_seq (Q : Measure (ℕ → ℝ≥0∞ × E)) :
    Q.map (mppHist seqTime seqMark 0) = (Q.map fun ω => ω 0).map fun p (_ : Fin 1) => p := by
  rw [Measure.map_map (g := fun p (_ : Fin 1) => p) (f := fun ω : ℕ → ℝ≥0∞ × E => ω 0)
    (Measurable.of_eval fun _ => measurable_id) (measurable_pi_apply 0),
    mppHist_zero_seq]

/-! ### The Ionescu-Tulcea law -/

variable (G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E))

/-- The kernels `Gₙ` read on paths indexed by `Finset.Iic n`. -/
noncomputable def mppKernel (n : ℕ) : Kernel ((i : Finset.Iic n) → ℝ≥0∞ × E) (ℝ≥0∞ × E) :=
  (G n).comap (iicToFin n) (measurable_iicToFin n)

instance [∀ n, IsMarkovKernel (G n)] (n : ℕ) : IsMarkovKernel (mppKernel G n) :=
  inferInstanceAs (IsMarkovKernel ((G n).comap _ _))

/-- **The law of the marked point process with initial law `μ₀` and conditional laws `Gₙ` of
the next point**, built by the Ionescu-Tulcea theorem. -/
noncomputable def mppLaw (μ₀ : Measure (ℝ≥0∞ × E)) [∀ n, IsMarkovKernel (G n)] :
    Measure (ℕ → ℝ≥0∞ × E) :=
  Kernel.trajMeasure (X := fun _ => ℝ≥0∞ × E) μ₀ (mppKernel G)

variable {G} [∀ n, IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)}

instance [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (mppLaw G μ₀) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))

/-- Under `mppLaw G μ₀`, the joint law of the history `Yₙ` and of the next point is
`law(Yₙ) ⊗ Gₙ`. -/
theorem map_mppHist_mppNext_mppLaw [IsProbabilityMeasure μ₀] (n : ℕ) :
    (mppLaw G μ₀).map (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) =
      (mppLaw G μ₀).map (mppHist seqTime seqMark n) ⊗ₘ G n := by
  have hf := measurable_iicToFin (E := E) n
  have h1 : (fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)) =
      Prod.map (iicToFin n) id ∘
        fun x : ℕ → ℝ≥0∞ × E => (frestrictLe (π := fun _ => ℝ≥0∞ × E) n x, x (n + 1)) := rfl
  have h2 : mppHist (seqTime (E := E)) seqMark n =
      iicToFin n ∘ frestrictLe (π := fun _ => ℝ≥0∞ × E) n := rfl
  rw [h1, h2, ← Measure.map_map (hf.prodMap measurable_id) (by fun_prop),
    ← Measure.map_map hf (measurable_frestrictLe n), mppLaw,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  exact Measure.map_prodMap_compProd_comap _ _ hf

/-- Under `mppLaw G μ₀`, the conditional law of the next point given the history `Yₙ` is
`Gₙ(Yₙ)`. -/
theorem condDistrib_mppLaw [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure μ₀]
    (n : ℕ) :
    condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) (mppLaw G μ₀)
      =ᵐ[(mppLaw G μ₀).map (mppHist seqTime seqMark n)] G n :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_mppHist measurable_seqTime measurable_seqMark n)
    (measurable_mppNext measurable_seqTime measurable_seqMark n) (map_mppHist_mppNext_mppLaw n)

/-- Under `mppLaw G μ₀`, the first point `(T₀, Z₀)` has law `μ₀`. -/
theorem map_apply_zero_mppLaw :
    (mppLaw G μ₀).map (fun ω => ω 0) = μ₀ := by
  have hcomp : (fun x : ℕ → ℝ≥0∞ × E => x 0) =
      (fun u : (i : Finset.Iic 0) → ℝ≥0∞ × E => u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        frestrictLe (π := fun _ => ℝ≥0∞ × E) 0 := rfl
  have hid : (fun u : (i : Finset.Iic 0) → ℝ≥0∞ × E => u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 => ℝ≥0∞ × E).symm = id := by
    funext a
    simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  rw [hcomp, ← Measure.map_map (measurable_pi_apply _)
    (measurable_frestrictLe (X := fun _ => ℝ≥0∞ × E) 0), mppLaw,
    Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

/-- A property of the history and the next point which holds `Gₙ(y)`-almost surely for every
history `y` holds `mppLaw G μ₀`-almost surely. -/
theorem ae_mppLaw_of_forall [IsProbabilityMeasure μ₀] {n : ℕ}
    {p : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ y, ∀ᵐ q ∂(G n y), p (y, q)) :
    ∀ᵐ ω ∂(mppLaw G μ₀), p (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω) := by
  have h' := Measure.ae_compProd_of_ae_ae (μ := (mppLaw G μ₀).map (mppHist seqTime seqMark n))
    (κ := G n) hp (ae_of_all _ h)
  rw [← map_mppHist_mppNext_mppLaw] at h'
  exact ae_of_ae_map ((measurable_mppHist measurable_seqTime measurable_seqMark n).prodMk
    (measurable_mppNext measurable_seqTime measurable_seqMark n)).aemeasurable h'

/-- **`mppLaw G μ₀` is a marked point process**: if every `Gₙ(y)` is carried by
`{T > Tₙ(y)} ∪ {T = ∞}`, then almost surely `Tₙ < Tₙ₊₁` or `Tₙ₊₁ = ∞` for every `n`. -/
theorem ae_mppLaw_lt_or_eq_top [IsProbabilityMeasure μ₀]
    (hG : ∀ n y, ∀ᵐ q ∂(G n y), (y (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) :
    ∀ᵐ ω ∂(mppLaw G μ₀), ∀ n, seqTime n ω < seqTime (n + 1) ω ∨ seqTime (n + 1) ω = ⊤ := by
  refine ae_all_iff.2 fun n => ?_
  refine ae_mppLaw_of_forall (p := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
    (x.1 (Fin.last n)).1 < x.2.1 ∨ x.2.1 = ⊤) ?_ (hG n)
  exact (measurableSet_lt (Measurable.fst ((measurable_pi_apply (Fin.last n)).comp measurable_fst))
    measurable_snd.fst).union (measurableSet_eq_fun measurable_snd.fst measurable_const)

/-- If every `Gₙ(y)` puts the mark `z₀` at `T = ∞`, so does `mppLaw G μ₀`. -/
theorem ae_mppLaw_mark_eq [MeasurableSingletonClass E] [IsProbabilityMeasure μ₀] (z₀ : E)
    (hG : ∀ n y, ∀ᵐ q ∂(G n y), q.1 = ⊤ → q.2 = z₀) (n : ℕ) :
    ∀ᵐ ω ∂(mppLaw G μ₀), seqTime (n + 1) ω = ⊤ → seqMark (n + 1) ω = z₀ := by
  refine ae_mppLaw_of_forall (p := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
    x.2.1 = ⊤ → x.2.2 = z₀) ?_ (hG n)
  have : {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 = ⊤ → x.2.2 = z₀} =
      {x | x.2.1 = ⊤}ᶜ ∪ (fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.2) ⁻¹' {z₀} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
    tauto
  rw [this]
  exact (measurableSet_eq_fun measurable_snd.fst measurable_const).compl.union
    ((measurable_snd.comp measurable_snd) (measurableSet_singleton z₀))

/-! ### The compensator of `mppLaw G μ₀` -/

section Compensator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E)

/-- The compensator `ν(dt, dz) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} L_{Gₙ(Yₙ)}(dt, dz)` written with given
kernels `Gₙ` in place of the conditional laws. -/
noncomputable def mppKernelCompensator (G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E))
    (ω : Ω) : Measure (ℝ≥0∞ × E) :=
  Measure.sum fun n => (markedHazard (G n (mppHist T Z n ω))).restrict
    (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ)

variable {T Z}

/-- If the conditional laws of the next points are the kernels `Gₙ`, then Jacod's compensator is
almost surely `mppKernelCompensator T Z G`. -/
theorem ae_mppCompensator_eq_mppKernelCompensator [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
    (hG : ∀ n, condDistrib (mppNext T Z n) (mppHist T Z n) P =ᵐ[P.map (mppHist T Z n)] G n) :
    ∀ᵐ ω ∂P, mppCompensator T Z P ω = mppKernelCompensator T Z G ω := by
  have h : ∀ᵐ ω ∂P, ∀ n, condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) =
      G n (mppHist T Z n ω) :=
    ae_all_iff.2 fun n => ae_of_ae_map (measurable_mppHist hT hZ n).aemeasurable (hG n)
  filter_upwards [h] with ω hω
  simp only [mppCompensator, mppKernelCompensator, hω]

end Compensator

/-- **Compensator identity for the law constructed from next-point kernels.**
If every `Gₙ(y)` is carried by `{T > Tₙ(y)} ∪ {T = ∞}`, then under `mppLaw G μ₀` the counting
measure `ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}` has compensator
`ν(dt, dz) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} L_{Gₙ(Yₙ)}(dt, dz)`: `E ∫ H dξ = E ∫ H dν` for every
`H(ω, t, z) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} hₙ(Yₙ(ω), t, z)` with `hₙ ≥ 0` measurable. -/
theorem lintegral_mppCounting_eq_lintegral_mppKernelCompensator_mppLaw [StandardBorelSpace E]
    [Nonempty E] [IsProbabilityMeasure μ₀]
    (hG : ∀ n y, ∀ᵐ q ∂(G n y), (y (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    {h : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : ∀ n, Measurable (h n)) :
    ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q ∂(mppCounting seqTime seqMark ω)
        ∂(mppLaw G μ₀) =
      ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist seqTime seqMark n ω, q)) q
        ∂(mppKernelCompensator seqTime seqMark G ω) ∂(mppLaw G μ₀) := by
  rw [lintegral_mppCounting_eq_lintegral_mppCompensator measurable_seqTime measurable_seqMark
    (ae_mppLaw_lt_or_eq_top hG) hh]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mppCompensator_eq_mppKernelCompensator measurable_seqTime
    measurable_seqMark condDistrib_mppLaw] with ω hω
  rw [hω]

/-! ### Characterisation of `mppLaw G μ₀` -/

/-- A probability measure `Q` on the sequence space is `mppLaw G μ₀` as soon as its first point
has law `μ₀` and the joint law of the history `Yₙ` and of the next point is `law(Yₙ) ⊗ Gₙ`. -/
theorem eq_mppLaw_of_map_eq_compProd [IsProbabilityMeasure μ₀]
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
      have hYW := (hY n).prodMk (hW n)
      rw [map_mppHist_succ (P := Q) hYW, map_mppHist_succ (P := mppLaw G μ₀) hYW,
        map_mppHist_mppNext_mppLaw, ← ih, hG n]
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n => ?_
  have hc : TauCeti.Probability.prefixProj (ℝ≥0∞ × E) n =
      (fun (w : Fin (n + 1) → ℝ≥0∞ × E) (i : Fin n) => w i.castSucc) ∘
        mppHist seqTime seqMark n := rfl
  rw [hc, ← Measure.map_map (by fun_prop) (hY n), ← Measure.map_map (by fun_prop) (hY n),
    hpre n]

/-- **The conditional laws determine the law.** A probability measure `Q` on the sequence space
is `mppLaw G μ₀` iff its first point has law `μ₀` and the conditional law of the next point given
the history `Yₙ` is `Gₙ(Yₙ)` for every `n`. -/
theorem eq_mppLaw_iff [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure μ₀]
    {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q] :
    Q = mppLaw G μ₀ ↔ Q.map (fun ω => ω 0) = μ₀ ∧
      ∀ n, condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) Q
        =ᵐ[Q.map (mppHist seqTime seqMark n)] G n := by
  constructor
  · rintro rfl
    exact ⟨map_apply_zero_mppLaw, condDistrib_mppLaw⟩
  rintro ⟨h0, hG⟩
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  exact eq_mppLaw_of_map_eq_compProd h0 fun n =>
    (condDistrib_ae_eq_iff_measure_eq_compProd (hY n).aemeasurable (hW n).aemeasurable (G n)).1
      (hG n)

/-- **Existence and uniqueness of a marked point process with given conditional laws.**
If every `Gₙ(y)` is carried by `{T > Tₙ(y)} ∪ {T = ∞}`, there is exactly one probability law on
sequences `(Tₙ, Zₙ)ₙ` whose times increase strictly while finite, whose first point has law `μ₀`,
and whose conditional law of the next point given `Yₙ` is `Gₙ(Yₙ)` almost surely. -/
theorem existsUnique_mpp_condDistrib [StandardBorelSpace E] [Nonempty E]
    [IsProbabilityMeasure μ₀] (hG : ∀ n y, ∀ᵐ q ∂(G n y), (y (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) :
    ∃! Q : ProbabilityMeasure (ℕ → ℝ≥0∞ × E),
      (∀ᵐ ω ∂(Q : Measure (ℕ → ℝ≥0∞ × E)),
        ∀ n, seqTime n ω < seqTime (n + 1) ω ∨ seqTime (n + 1) ω = ⊤) ∧
      (Q : Measure (ℕ → ℝ≥0∞ × E)).map (fun ω => ω 0) = μ₀ ∧
      ∀ n, condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n)
        (Q : Measure (ℕ → ℝ≥0∞ × E))
        =ᵐ[(Q : Measure (ℕ → ℝ≥0∞ × E)).map (mppHist seqTime seqMark n)] G n := by
  refine ⟨⟨mppLaw G μ₀, inferInstance⟩, ⟨ae_mppLaw_lt_or_eq_top hG,
    (eq_mppLaw_iff (Q := mppLaw G μ₀)).1 rfl⟩, ?_⟩
  rintro Q ⟨-, h⟩
  have := Q.prop
  exact Subtype.ext (eq_mppLaw_iff.2 h)

/-- **The hazard kernels determine the law.** With the convention that the mark is `z₀` at
`T = ∞`, both for `Q` and for the kernels `Gₙ`, a probability measure `Q` on the sequence space is
`mppLaw G μ₀` iff its first point has law `μ₀` and the hazard measures of its conditional laws of
the next point are those of the `Gₙ`, `L_{Q(· | Yₙ = y)} = L_{Gₙ(y)}` for almost every `y`. -/
theorem eq_mppLaw_iff_markedHazard [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure μ₀]
    (z₀ : E) (hGz : ∀ n y, ∀ᵐ q ∂(G n y), q.1 = ⊤ → q.2 = z₀) {Q : Measure (ℕ → ℝ≥0∞ × E)}
    [IsProbabilityMeasure Q] (hQz : ∀ n, ∀ᵐ ω ∂Q, seqTime (n + 1) ω = ⊤ → seqMark (n + 1) ω = z₀) :
    Q = mppLaw G μ₀ ↔ Q.map (fun ω => ω 0) = μ₀ ∧
      ∀ n, ∀ᵐ y ∂(Q.map (mppHist seqTime seqMark n)),
        markedHazard (condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) Q y) =
          markedHazard (G n y) := by
  rw [eq_mppLaw_iff]
  refine and_congr_right fun _ => forall_congr' fun n => ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with y hy
    rw [hy]
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark n
  have hmeas : MeasurableSet {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
      x.2.1 = ⊤ → x.2.2 = z₀} := by
    have : {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 = ⊤ → x.2.2 = z₀} =
        {x | x.2.1 = ⊤}ᶜ ∪ (fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.2) ⁻¹'
          {z₀} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
      tauto
    rw [this]
    exact (measurableSet_eq_fun measurable_snd.fst measurable_const).compl.union
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton z₀))
  have hzQ : ∀ᵐ y ∂(Q.map (mppHist seqTime seqMark n)),
      ∀ᵐ q ∂(condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) Q y),
        q.1 = ⊤ → q.2 = z₀ := by
    refine Measure.ae_ae_of_ae_compProd
      (p := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.1 = ⊤ → x.2.2 = z₀) ?_
    rw [compProd_map_condDistrib hY.aemeasurable hW.aemeasurable]
    exact (ae_map_iff (hY.prodMk hW).aemeasurable hmeas).2 (hQz n)
  filter_upwards [h, hzQ] with y hy hzy
  exact eq_of_restrict_eq_of_ae_top z₀ (by simp) (restrict_eq_of_markedHazard_eq (by simp) hy)
    hzy (hGz n y)

/-- **Existence and uniqueness from the hazards of given next-point kernels.**
Let `μ₀` be a probability law and `Gₙ` Markov kernels from histories to `[0, ∞] × E`.
Assume each `Gₙ(y)` is carried by `{T > Tₙ(y)} ∪ {T = ∞}` and puts mark `z₀` at `T = ∞`.
There is exactly one probability law `Q` with initial law `μ₀` whose times increase strictly
while finite, with `Zₙ₊₁ = z₀` whenever `Tₙ₊₁ = ∞`, almost surely, and whose conditional law of
the next point has hazard `L_{Gₙ}` for almost every history.

Existence uses the Ionescu–Tulcea law built from the `Gₙ`. The uniqueness result is a kernel-based
version of Jacod's Theorem 3.4, which identifies a law from its initial law and predictable
projection. Jacod's Theorem 3.6 constructs a law directly from a predictable random measure
under its own hypotheses. -/
theorem existsUnique_mpp_markedHazard [StandardBorelSpace E] [Nonempty E]
    [IsProbabilityMeasure μ₀] (z₀ : E)
    (hG : ∀ n y, ∀ᵐ q ∂(G n y), (y (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hGz : ∀ n y, ∀ᵐ q ∂(G n y), q.1 = ⊤ → q.2 = z₀) :
    ∃! Q : ProbabilityMeasure (ℕ → ℝ≥0∞ × E),
      (∀ᵐ ω ∂(Q : Measure (ℕ → ℝ≥0∞ × E)),
        ∀ n, seqTime n ω < seqTime (n + 1) ω ∨ seqTime (n + 1) ω = ⊤) ∧
      (∀ n, ∀ᵐ ω ∂(Q : Measure (ℕ → ℝ≥0∞ × E)),
        seqTime (n + 1) ω = ⊤ → seqMark (n + 1) ω = z₀) ∧
      (Q : Measure (ℕ → ℝ≥0∞ × E)).map (fun ω => ω 0) = μ₀ ∧
      ∀ n, ∀ᵐ y ∂((Q : Measure (ℕ → ℝ≥0∞ × E)).map (mppHist seqTime seqMark n)),
        markedHazard (condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n)
          (Q : Measure (ℕ → ℝ≥0∞ × E)) y) = markedHazard (G n y) := by
  refine ⟨⟨mppLaw G μ₀, inferInstance⟩, ⟨ae_mppLaw_lt_or_eq_top hG, ae_mppLaw_mark_eq z₀ hGz,
    (eq_mppLaw_iff_markedHazard z₀ hGz (ae_mppLaw_mark_eq z₀ hGz)).1 rfl⟩, ?_⟩
  rintro Q ⟨-, hQz, h0, hL⟩
  exact Subtype.ext ((eq_mppLaw_iff_markedHazard z₀ hGz hQz).2 ⟨h0, hL⟩)

/-! ### Hazard measures put mass at most one at each time -/

/-- A hazard measure gives mass at most `1` to `{t} × E`: `L_G({t} × E) ≤ 1`. -/
theorem markedHazard_singleton_prod_le_one (G : Measure (ℝ≥0∞ × E)) [IsFiniteMeasure G]
    (t : ℝ≥0∞) : markedHazard G ({t} ×ˢ univ) ≤ 1 := by
  have hm : MeasurableSet ({t} ×ˢ (univ : Set E)) :=
    (measurableSet_singleton t).prod MeasurableSet.univ
  rw [markedHazard, withDensity_apply _ hm]
  calc ∫⁻ q in {t} ×ˢ univ, markedHazardDensity G q ∂G
      ≤ ∫⁻ _ in {t} ×ˢ univ, (G (Ici t ×ˢ univ))⁻¹ ∂G := by
        refine setLIntegral_mono measurable_const fun q hq => ?_
        rw [mem_prod, mem_singleton_iff] at hq
        simp only [markedHazardDensity, indicator_apply, hq.1]
        split_ifs
        · exact le_rfl
        · exact zero_le
    _ = (G (Ici t ×ˢ univ))⁻¹ * G ({t} ×ˢ univ) := by
        rw [setLIntegral_const]
    _ ≤ (G (Ici t ×ˢ univ))⁻¹ * G (Ici t ×ˢ univ) :=
        mul_le_mul_right (measure_mono (prod_mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl))
          subset_rfl)) _
    _ ≤ 1 := by
        rcases eq_or_ne (G (Ici t ×ˢ univ)) 0 with h | h
        · rw [h, mul_zero]
          exact zero_le
        · exact (ENNReal.inv_mul_cancel h (measure_ne_top _ _)).le

end ProbabilityTheory.MarkedPointProcess
