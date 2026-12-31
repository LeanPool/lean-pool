/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMartingale

/-!
# Natural filtration after a predictable change of marks

Let `T₀ ≤ T₁ ≤ ⋯` be points in `[0, ∞]`, strictly increasing while finite, with marks `Zₙ` and
histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`. A *predictable change of marks* is a family of measurable maps
`gₙ : (Fin (n + 1) → [0, ∞] × E) × ([0, ∞] × E) → E`; the changed process keeps the times and
has marks `Z'₀ = Z₀`, `Z'ₙ₊₁ = gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)` (`markChange`). Its counting measure is
`∑ₙ δ_{(Tₙ₊₁, gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁))} 1{Tₙ₊₁ < ∞}`, the image of `ξ` under the predictable map
`(t, z) ↦ γ(t, z)` with `γ = gₙ(Yₙ, ·)` on `(Tₙ, Tₙ₊₁]`.

The general comparison result is `mppFiltration_le_iff`: for two mark sequences `Z`, `Z'` with
the same points and the same initial mark, `𝓕^Z_t ≤ 𝓕^{Z'}_t` for every `t` if and only if every
mark `Zₙ₊₁` with `Tₙ₊₁ < ∞` is a measurable function of the history `(Y'ₙ, Tₙ₊₁, Z'ₙ₊₁)` of `Z'`.
The "if" direction uses measurability of finite histories on their active intervals
(`measurableSet_mppHist_mem`). The "only if" direction uses a fixed-time filtration trace
inclusion related to Jacod's Lemma 3.3 (`mppFiltration_le_comapOn`) at rational times and the
Doob–Dynkin lemma (`exists_measurable_eq_of_measurable_comapOn`).

## Main results

* `mppFiltration_markChange_le`: `𝓕^{Z'}_t ≤ 𝓕^Z_t` for every measurable change of marks.
* `mppFiltration_markChange_eq_of_leftInverse`: if each `gₙ(y, s, ·)` has a left inverse
  `g*ₙ(y, s, ·)` jointly measurable in `(y, s, z)`, then `𝓕^{Z'}_t = 𝓕^Z_t` for every `t`; no
  further information on the inverse is needed.
* `mppFiltration_markChange_eq_iff`: `𝓕^{Z'}_t = 𝓕^Z_t` for every `t` if and only if the change
  of marks has a left inverse predictable for the new process, that is,
  `Zₙ₊₁ = hₙ(Y'ₙ, Tₙ₊₁, Z'ₙ₊₁)` on `{Tₙ₊₁ < ∞}` for measurable `hₙ`.
* `mppFiltration_markChange_const_lt`: with a constant change of marks the natural filtration
  can become strictly smaller.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Lemma 3.3).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

section MPP

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z Z' : ℕ → Ω → E}

/-! ### Comparison of the natural filtrations of two mark sequences -/

/-- **Easy inclusion.** If `Z'₀ = Z₀` and every mark `Z'ₙ₊₁` with `Tₙ₊₁ < ∞` is a measurable
function of `(Yₙ, Tₙ₊₁, Zₙ₊₁)`, then the natural filtration of `(T, Z')` is contained in that of
`(T, Z)`. -/
theorem mppFiltration_le_of_eq_comp (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hZ' : ∀ n, Measurable (Z' n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (h0 : ∀ ω, Z' 0 ω = Z 0 ω)
    (hf : ∀ n, ∃ f : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E, Measurable f ∧
      ∀ ω, T (n + 1) ω ≠ ⊤ → Z' (n + 1) ω = f (mppHist T Z n ω, mppNext T Z n ω))
    (t : ℝ≥0∞) : mppFiltration hT hZ' t ≤ mppFiltration hT hZ t := by
  refine sup_le ?_ ?_
  · rw [← measurable_iff_comap_le]
    have : mppHist T Z' 0 = mppHist T Z 0 := by
      funext ω i
      have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.isLt
      simp only [mppHist, hi, h0]
    rw [this]
    exact measurable_mppHist_zero hT hZ t
  · rw [← measurable_iff_comap_le]
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    set S : Set (ℝ≥0∞ × E) := (s ∩ (Iic t ×ˢ univ)) ∩ (Iio ⊤ ×ˢ univ) with hSdef
    have hS : MeasurableSet S := (hs.inter (measurableSet_Iic.prod MeasurableSet.univ)).inter
      (measurableSet_Iio.prod MeasurableSet.univ)
    choose f hfm hZf using hf
    set φ : ∀ n, (Fin (n + 2) → ℝ≥0∞ × E) → ℝ≥0∞ := fun n y =>
      S.indicator 1 ((y (Fin.last (n + 1))).1,
        f n (fun i => y i.castSucc, y (Fin.last (n + 1)))) with hφdef
    have hφ : ∀ n, Measurable (φ n) := fun n =>
      (measurable_one.indicator hS).comp (((measurable_pi_apply _).fst).prodMk
        ((hfm n).comp ((Measurable.of_eval fun i => measurable_pi_apply _).prodMk
          (measurable_pi_apply _))))
    have key : (fun ω => (mppCounting T Z' ω).restrict (Iic t ×ˢ univ) s) = fun ω =>
        ∑' n, {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤}.indicator
          (fun ω => φ n (mppHist T Z (n + 1) ω)) ω := by
      funext ω
      rw [Measure.restrict_apply hs,
        mppCounting_apply ω (hs.inter (measurableSet_Iic.prod MeasurableSet.univ))]
      refine tsum_congr fun n => ?_
      by_cases hD : T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤
      · rw [indicator_of_mem (show ω ∈ {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤} from hD)]
        have hhist : (fun i : Fin (n + 1) => mppHist T Z (n + 1) ω i.castSucc) =
            mppHist T Z n ω := by
          funext i
          simp [mppHist]
        have hlast : mppHist T Z (n + 1) ω (Fin.last (n + 1)) = mppNext T Z n ω := by
          simp [mppHist, mppNext]
        simp only [hφdef, hhist, hlast]
        rw [← hZf n ω hD.2]
        rfl
      · rw [indicator_of_notMem (show ω ∉ {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤} from hD)]
        exact indicator_of_notMem (fun (hmem : mppNext T Z' n ω ∈
          (s ∩ (Iic t ×ˢ univ)) ∩ (Iio ⊤ ×ˢ univ)) => hD ⟨hmem.1.2.1, hmem.2.1.ne⟩) _
    have hmeas : ∀ n, Measurable[mppFiltration hT hZ t] fun ω =>
        {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤}.indicator
          (fun ω => φ n (mppHist T Z (n + 1) ω)) ω := fun n =>
      measurable_indicator_of_comapOn_id
        (measurableSet_mppFiltration_le_ne_top hT hZ hinc (n + 1) le_rfl)
        ((hφ n).comp (measurable_comapOn_mppFiltration_mppHist hT hZ hinc (n + 1) t))
    rw [key]
    exact
      let _ : MeasurableSpace Ω := mppFiltration hT hZ t
      Measurable.tsum hmeas

/-- **Doob–Dynkin for natural filtrations.** If the natural filtration of `(T, Z)` is contained
in that of `(T, Z')` at every time, then every mark `Zₙ₊₁` with `Tₙ₊₁ < ∞` is a measurable
function of the history `(Y'ₙ, Tₙ₊₁, Z'ₙ₊₁)` of `(T, Z')`. Only rational times are used. -/
theorem exists_measurable_eq_of_mppFiltration_le [StandardBorelSpace E] [Nonempty E]
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n)) (hZ' : ∀ n, Measurable (Z' n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hle : ∀ t, mppFiltration hT hZ t ≤ mppFiltration hT hZ' t) (n : ℕ) :
    ∃ h : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E, Measurable h ∧
      ∀ ω, T (n + 1) ω ≠ ⊤ → Z (n + 1) ω = h (mppHist T Z' n ω, mppNext T Z' n ω) := by
  set q : ℚ → ℝ≥0∞ := fun p => ((Real.toNNReal p : ℝ≥0) : ℝ≥0∞) with hq
  set W : Set Ω := {ω | T (n + 1) ω ≠ ⊤} with hW
  set L : (Fin (n + 2) → ℝ≥0∞ × E) → ℝ≥0∞ × E := fun y => y (Fin.last (n + 1)) with hL
  have hLm : Measurable L := measurable_pi_apply _
  have hLY : ∀ {Z₀ : ℕ → Ω → E} ω, L (mppHist T Z₀ (n + 1) ω) = (T (n + 1) ω, Z₀ (n + 1) ω) :=
    fun ω => by simp [hL, mppHist]
  suffices hmeas : Measurable[comapOn (mppHist T Z' (n + 1)) W] (Z (n + 1)) by
    obtain ⟨H, hH, hZH⟩ := exists_measurable_eq_of_measurable_comapOn hmeas
    refine ⟨fun x => H (Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2),
      hH.comp (measurable_snoc_prod n), fun ω hω => ?_⟩
    rw [hZH ω hω, mppHist_succ]
  intro C hC
  have hA : ∀ p : ℚ, MeasurableSet[mppFiltration hT hZ' (q p)]
      {ω | T (n + 1) ω ≤ q p ∧ T (n + 1) ω ≠ ⊤ ∧
        mppHist T Z (n + 1) ω ∈ (fun y => (L y).2) ⁻¹' C} := fun p =>
    hle (q p) _ (measurableSet_mppHist_mem hT hZ hinc (n + 1) (q p)
      ((measurable_snd.comp hLm) hC))
  choose C' hC' hAC using fun p => mppFiltration_le_comapOn hT hZ' (n + 1) (q p) _ (hA p)
  refine ⟨⋃ r : ℚ, ⋂ p : ℚ, {y | (L y).1 < q r ∧ ((L y).1 ≤ q p → q p < q r → y ∈ C' p)},
    MeasurableSet.iUnion fun r => MeasurableSet.iInter fun p => ?_, ?_⟩
  · have hT' : Measurable fun y => (L y).1 := measurable_fst.comp hLm
    exact measurableSet_setOfPred.2 (Measurable.and
      (measurableSet_setOfPred.1 (measurableSet_lt hT' measurable_const))
      (Measurable.imp (measurableSet_setOfPred.1 (measurableSet_le hT' measurable_const))
        (Measurable.imp measurable_const (measurableSet_setOfPred.1 (hC' p)))))
  · ext ω
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq, hW,
      hLY]
    refine and_congr_left fun hω => ?_
    have hlt : T (n + 1) ω < T (n + 1 + 1) ω :=
      (hinc ω (n + 1)).elim id fun h => h ▸ lt_top_iff_ne_top.2 hω
    have hstr : ∀ p : ℚ, T (n + 1) ω ≤ q p → q p < T (n + 1 + 1) ω →
        ω ∈ mppStratum T (n + 1) (q p) := fun p h1 h2 => ⟨hinc ω, Or.inr h1, h2⟩
    have hiff : ∀ p : ℚ, T (n + 1) ω ≤ q p → q p < T (n + 1 + 1) ω →
        (Z (n + 1) ω ∈ C ↔ mppHist T Z' (n + 1) ω ∈ C' p) := by
      intro p h1 h2
      have h := Set.ext_iff.1 (hAC p) ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hLY] at h
      have hs := hstr p h1 h2
      constructor
      · intro hZC
        exact (h.1 ⟨⟨h1, hω, hZC⟩, hs⟩).1
      · intro hY
        exact (h.2 ⟨hY, hs⟩).1.2.2
    constructor
    · intro hZC
      obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      exact ⟨r, fun p => ⟨hr1, fun h1 h2 => (hiff p h1 (h2.trans hr2)).1 hZC⟩⟩
    · rintro ⟨r, hr⟩
      obtain ⟨p, -, hp1, hp2⟩ :=
        ENNReal.lt_iff_exists_rat_btwn.1 (lt_min (hr 0).1 hlt)
      exact (hiff p hp1.le (hp2.trans_le (min_le_right _ _))).2
        ((hr p).2 hp1.le (hp2.trans_le (min_le_left _ _)))

/-- **Comparison of natural filtrations.** For two mark sequences `Z`, `Z'` on the same points
with the same initial mark, `𝓕^Z_t ≤ 𝓕^{Z'}_t` for every `t` if and only if every mark `Zₙ₊₁`
with `Tₙ₊₁ < ∞` is a measurable function of the history `(Y'ₙ, Tₙ₊₁, Z'ₙ₊₁)` of `Z'`. -/
theorem mppFiltration_le_iff [StandardBorelSpace E] [Nonempty E] (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hZ' : ∀ n, Measurable (Z' n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (h0 : ∀ ω, Z 0 ω = Z' 0 ω) :
    (∀ t, mppFiltration hT hZ t ≤ mppFiltration hT hZ' t) ↔
      ∀ n, ∃ h : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E, Measurable h ∧
        ∀ ω, T (n + 1) ω ≠ ⊤ → Z (n + 1) ω = h (mppHist T Z' n ω, mppNext T Z' n ω) :=
  ⟨fun hle => exists_measurable_eq_of_mppFiltration_le hT hZ hZ' hinc hle,
    fun hf => mppFiltration_le_of_eq_comp hT hZ' hZ hinc h0 hf⟩

/-! ### Predictable change of marks -/

variable (T Z) in
/-- The marks after a change of marks `gₙ` predictable for the original history:
`Z'₀ = Z₀` and `Z'ₙ₊₁ = gₙ(Yₙ, Tₙ₊₁, Zₙ₊₁)`. The points `Tₙ` are unchanged. -/
def markChange (g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) : ℕ → Ω → E
  | 0 => Z 0
  | n + 1 => fun ω => g n (mppHist T Z n ω, mppNext T Z n ω)

variable {g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

omit [MeasurableSpace E] in
@[simp]
theorem markChange_zero : markChange T Z g 0 = Z 0 := rfl

omit [MeasurableSpace E] in
theorem markChange_succ (n : ℕ) (ω : Ω) :
    markChange T Z g (n + 1) ω = g n (mppHist T Z n ω, mppNext T Z n ω) := rfl

theorem measurable_markChange (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hg : ∀ n, Measurable (g n)) (n : ℕ) : Measurable (markChange T Z g n) := by
  rcases n with _ | n
  · exact hZ 0
  · exact (hg n).comp ((measurable_mppHist hT hZ n).prodMk (measurable_mppNext hT hZ n))

/-- **The changed process has a smaller natural filtration.** For a measurable change of marks
predictable for the original history, `𝓕^{Z'}_t ≤ 𝓕^Z_t` for every `t`. -/
theorem mppFiltration_markChange_le (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (hg : ∀ n, Measurable (g n))
    (t : ℝ≥0∞) :
    mppFiltration hT (measurable_markChange hT hZ hg) t ≤ mppFiltration hT hZ t :=
  mppFiltration_le_of_eq_comp (Z' := markChange T Z g) hT hZ _ hinc (fun _ => rfl)
    (fun n => ⟨g n, hg n, fun _ _ => rfl⟩) t

/-- **Equality of filtrations from a left inverse predictable for the new process.** If every
mark `Zₙ₊₁` with `Tₙ₊₁ < ∞` is a measurable function `hₙ(Y'ₙ, Tₙ₊₁, Z'ₙ₊₁)` of the history of
the changed process, then the two natural filtrations coincide. -/
theorem mppFiltration_markChange_eq_of_eq_comp (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hg : ∀ n, Measurable (g n))
    (hf : ∀ n, ∃ h : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E, Measurable h ∧
      ∀ ω, T (n + 1) ω ≠ ⊤ →
        Z (n + 1) ω = h (mppHist T (markChange T Z g) n ω, mppNext T (markChange T Z g) n ω))
    (t : ℝ≥0∞) :
    mppFiltration hT (measurable_markChange hT hZ hg) t = mppFiltration hT hZ t :=
  le_antisymm (mppFiltration_markChange_le hT hZ hinc hg t)
    (mppFiltration_le_of_eq_comp (Z := markChange T Z g) hT _ hZ hinc (fun _ => rfl) hf t)

/-- The old history as a function of the new one, for a left inverse `g*` of the change of
marks: `Z₀ = Z'₀` and `Zₖ₊₁ = g*ₖ(Yₖ, Tₖ₊₁, Z'ₖ₊₁)`. -/
def markChangeHistInv (ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) :
    (n : ℕ) → (Fin (n + 1) → ℝ≥0∞ × E) → Fin (n + 1) → ℝ≥0∞ × E
  | 0 => id
  | n + 1 => fun y => Fin.snoc (α := fun _ => ℝ≥0∞ × E) (markChangeHistInv ginv n (Fin.init y))
      ((y (Fin.last (n + 1))).1,
        ginv n (markChangeHistInv ginv n (Fin.init y), y (Fin.last (n + 1))))

theorem measurable_markChangeHistInv {ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
    (hginv : ∀ n, Measurable (ginv n)) (n : ℕ) :
    Measurable (markChangeHistInv ginv n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have hinit : Measurable fun w : Fin (n + 1 + 1) → ℝ≥0∞ × E => Fin.init w :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact (measurable_snoc_prod n).comp ((ih.comp hinit).prodMk
      ((measurable_pi_apply _).fst.prodMk
        ((hginv n).comp ((ih.comp hinit).prodMk (measurable_pi_apply _)))))

/-- **Equality of filtrations from a left inverse in the mark variable.** Suppose that the change
of marks can be undone along the points with `Tₙ₊₁ < ∞` by a jointly measurable map
`g*ₙ(Yₙ, Tₙ₊₁, ·)` evaluated at the new mark: `Zₙ₊₁ = g*ₙ(Yₙ, Tₙ₊₁, Z'ₙ₊₁)`. Then the history
`Yₙ` is recovered from `Y'ₙ` by induction, and the natural filtrations coincide. -/
theorem mppFiltration_markChange_eq_of_comp_eq (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hg : ∀ n, Measurable (g n)) {ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
    (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n ω, T (n + 1) ω ≠ ⊤ →
      ginv n (mppHist T Z n ω, mppNext T (markChange T Z g) n ω) = Z (n + 1) ω)
    (t : ℝ≥0∞) :
    mppFiltration hT (measurable_markChange hT hZ hg) t = mppFiltration hT hZ t := by
  have recover : ∀ n ω, T n ω ≠ ⊤ →
      markChangeHistInv ginv n (mppHist T (markChange T Z g) n ω) = mppHist T Z n ω := by
    intro n
    induction n with
    | zero =>
      intro ω _
      funext i
      have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.isLt
      simp only [markChangeHistInv, mppHist, hi, id, markChange_zero]
    | succ n ih =>
      intro ω hω
      have hωn : T n ω ≠ ⊤ :=
        ne_top_of_le_ne_top hω ((hinc ω n).elim le_of_lt fun h => h ▸ le_top)
      simp only [mppHist_succ (Z := markChange T Z g), markChangeHistInv, Fin.init_snoc,
        Fin.snoc_last, ih ω hωn, hleft n ω hω, mppHist_succ (Z := Z)]
      rfl
  refine mppFiltration_markChange_eq_of_eq_comp hT hZ hinc hg (fun n => ?_) t
  refine ⟨fun x => ginv n (markChangeHistInv ginv n x.1, x.2),
    (hginv n).comp (((measurable_markChangeHistInv hginv n).comp measurable_fst).prodMk
      measurable_snd), fun ω hω => ?_⟩
  have hωn : T n ω ≠ ⊤ :=
    ne_top_of_le_ne_top hω ((hinc ω n).elim le_of_lt fun h => h ▸ le_top)
  change Z (n + 1) ω =
    ginv n (markChangeHistInv ginv n (mppHist T (markChange T Z g) n ω),
      mppNext T (markChange T Z g) n ω)
  rw [recover n ω hωn, hleft n ω hω]

/-- **Equality of filtrations for an invertible change of marks.** If each map `gₙ(y, s, ·)` has
a left inverse `g*ₙ(y, s, ·)`, jointly measurable in `(y, s, z)`, then the change of marks does
not change the natural filtration: `𝓕^{Z'}_t = 𝓕^Z_t` for every `t`. -/
theorem mppFiltration_markChange_eq_of_leftInverse (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hg : ∀ n, Measurable (g n)) {ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
    (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y s z, ginv n (y, (s, g n (y, (s, z)))) = z) (t : ℝ≥0∞) :
    mppFiltration hT (measurable_markChange hT hZ hg) t = mppFiltration hT hZ t :=
  mppFiltration_markChange_eq_of_comp_eq hT hZ hinc hg hginv
    (fun n ω _ => hleft n (mppHist T Z n ω) (T (n + 1) ω) (Z (n + 1) ω)) t

/-- **Characterisation of the changes of marks that keep the filtration.** For a measurable
change of marks predictable for the original history, `𝓕^{Z'}_t = 𝓕^Z_t` for every `t` if and
only if it has a left inverse predictable for the new process: every mark `Zₙ₊₁` with
`Tₙ₊₁ < ∞` is `hₙ(Y'ₙ, Tₙ₊₁, Z'ₙ₊₁)` for a measurable `hₙ`. -/
theorem mppFiltration_markChange_eq_iff [StandardBorelSpace E] [Nonempty E]
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (hg : ∀ n, Measurable (g n)) :
    (∀ t, mppFiltration hT (measurable_markChange hT hZ hg) t = mppFiltration hT hZ t) ↔
      ∀ n, ∃ h : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E, Measurable h ∧
        ∀ ω, T (n + 1) ω ≠ ⊤ →
          Z (n + 1) ω = h (mppHist T (markChange T Z g) n ω, mppNext T (markChange T Z g) n ω) :=
  ⟨fun heq => exists_measurable_eq_of_mppFiltration_le hT hZ _ hinc fun t => (heq t).ge,
    fun hf t => mppFiltration_markChange_eq_of_eq_comp hT hZ hinc hg hf t⟩

end MPP

/-! ### A non-injective change of marks -/

section Counterexample

/-- The points `T₀ = 0`, `T₁ = 1`, `Tₙ = ∞` for `n ≥ 2`, on the outcome space `Bool`. -/
def markChangeExampleTime (n : ℕ) (_ : Bool) : ℝ≥0∞ :=
  if n = 0 then 0 else if n = 1 then 1 else ⊤

/-- The marks `Z₀ = false` and `Zₙ₊₁ = ω`. -/
def markChangeExampleMark : ℕ → Bool → Bool
  | 0 => fun _ => false
  | _ + 1 => id

theorem measurable_markChangeExampleTime (n : ℕ) : Measurable (markChangeExampleTime n) :=
  measurable_const (a := markChangeExampleTime n false)

theorem measurable_markChangeExampleMark (n : ℕ) : Measurable (markChangeExampleMark n) :=
  measurable_of_countable _

theorem markChangeExampleTime_inc (ω : Bool) (n : ℕ) :
    markChangeExampleTime n ω < markChangeExampleTime (n + 1) ω ∨
      markChangeExampleTime (n + 1) ω = ⊤ := by
  rcases n with _ | _ | n <;> simp [markChangeExampleTime]

/-- **A constant change of marks loses information.** With the points `0, 1, ∞, ∞, …`, marks
`Zₙ₊₁ = ω ∈ Bool` and the constant change of marks `gₙ ≡ false`, the natural filtration of the
changed process at time `1` is strictly smaller than that of the original process. -/
theorem mppFiltration_markChange_const_lt :
    mppFiltration measurable_markChangeExampleTime
        (measurable_markChange (g := fun _ _ => false) measurable_markChangeExampleTime
          measurable_markChangeExampleMark fun _ => measurable_const) 1 <
      mppFiltration measurable_markChangeExampleTime measurable_markChangeExampleMark 1 := by
  set hT := measurable_markChangeExampleTime
  set hZ := measurable_markChangeExampleMark
  refine lt_of_le_not_ge (mppFiltration_markChange_le hT hZ markChangeExampleTime_inc
    (fun _ => measurable_const) 1) fun hle => ?_
  have hmem : MeasurableSet[mppFiltration hT hZ 1] {true} := by
    have h := measurableSet_mppHist_mem hT hZ markChangeExampleTime_inc 1 1
      (C := {y | (y 1).2 = true}) (measurableSet_eq_fun (by fun_prop) measurable_const)
    convert h using 1
    ext ω
    simp [markChangeExampleTime, mppHist, markChangeExampleMark]
  have hbot : mppFiltration hT (measurable_markChange hT hZ
      (g := fun _ _ => false) fun _ => measurable_const) 1 = ⊥ := by
    set Z' := markChange markChangeExampleTime markChangeExampleMark fun _ _ => false
      with hZ'
    have h1 : mppHist markChangeExampleTime Z' 0 =
        fun _ => mppHist markChangeExampleTime Z' 0 false := by
      funext ω i
      simp [hZ', mppHist, markChangeExampleTime, markChangeExampleMark]
    have h2 : mppCounting markChangeExampleTime Z' =
        fun _ => mppCounting markChangeExampleTime Z' false := by
      funext ω
      simp only [mppCounting, mppNext]
      congr 1
    change MeasurableSpace.comap _ _ ⊔ MeasurableSpace.comap _ _ = ⊥
    rw [h1, h2, MeasurableSpace.comap_const, MeasurableSpace.comap_const, sup_bot_eq]
  have h : MeasurableSet[⊥] ({true} : Set Bool) := by
    rw [← hbot]
    exact hle _ hmem
  rcases MeasurableSpace.measurableSet_bot_iff.1 h with h | h
  · exact (Set.singleton_nonempty true).ne_empty h
  · have : false ∈ ({true} : Set Bool) := h ▸ mem_univ false
    simp at this

end Counterexample

end ProbabilityTheory.MarkedPointProcess
