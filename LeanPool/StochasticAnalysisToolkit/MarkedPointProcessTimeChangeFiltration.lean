/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityTimeChange
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityExistence
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMartingale

/-!
# The natural filtration of a time-changed marked point process

Let `N = (Tₙ, Zₙ)ₙ` be a marked point process with its natural filtration `𝓕 = 𝓕^N`, let `θ` be
a clock adapted to `𝓕` (the setting of `MarkedPointProcessIntensityTimeChange`), and let
`Y = (θ(Tₙ), Zₙ)ₙ` be the time-changed points. The time-changed filtration is
`𝒢_s = 𝓕_{θ*(s)}` (`timeChangeFiltration`). This file proves that the natural filtration `𝓕^Y`
of `Y` is `𝒢`.

## Main results

* `mppFiltration_clock_le_timeChangeFiltration`: `𝓕^Y ≤ 𝒢`, for any marked point process whose
  points start at `T₀ = 0` and increase.
* `timeChangeFiltration_le_mppFiltration_clock`: `𝒢 ≤ 𝓕^Y` on lean-pool's canonical space, for
  every adapted clock.
* `mppFiltration_clock_eq_timeChangeFiltration`: **`𝓕^Y = 𝒢`**, with no hypothesis beyond the
  adaptedness of `θ` needed to define `𝒢`. At time `∞`, `mppFiltration_clock_top` gives
  `𝓕^Y_∞ = 𝓕^N_∞` (`timeChangeFiltration_top`: `𝒢_∞ = 𝓕_∞`), and `θ*` is predictable for `𝓕^Y`
  (`measurable_clock_symm_predictable_mppFiltration_clock`).

## The proof

The inclusion `𝓕^Y ≤ 𝒢` checks the generators: `{θ(Tₙ) ≤ r, θ(Tₙ) < ∞, Zₙ ∈ A}` is in `𝒢_r`
(`measurableSet_timeChangeFiltration_clock_le_ne_top`), and `Y` stopped at `s` has the same
counting measure on `[0, s] × E` as `Y` (`mppCounting_restrict_Iic_congr`).

The inclusion `𝒢 ≤ 𝓕^Y` replaces Jacod's description of `𝓕^N_σ` (Prop. 3.40(b)) by the easy half
of Galmarino's test, on the canonical space `ℕ → [0, ∞] × E`, whose points are lean-pool's
`cutTime`, `seqMark`:
* `mppStoppedPath z₀ r ω`, the path stopped at `r` (its points after `r` sent to `(∞, z₀)`), has
  the same `𝓕_t`-events as `ω` for `t ≤ r` (`mem_iff_mppStoppedPath_mem`, from the saturation
  lemma `mem_iff_mem_of_measurableSet_mppFiltration`);
* for a stopping time `σ` and `A ∈ 𝓕_σ`, `ω ∈ A ↔ mppStoppedPath z₀ (σ ω) ω ∈ A`
  (`mem_iff_mppStoppedPath_stoppingTime_mem`);
* **the recovery of old time from new time**: before the next point, the clock of `ω` is the
  clock of the path `mppPrefixPath z₀ n ω` that has no point after `Tₙ` (`clock_mppPrefixPath`, by
  Galmarino and the left continuity of an order isomorphism, `orderIso_apply_eq_of_forall_lt`).
  Hence `Tₙ₊₁ = θ(N^{≤n})*(Sₙ₊₁)`, and `mppClockRecover` rebuilds the points of `N` from those of
  `Y` by this recursion (`mppClockRecover_clockPath`, measurable by `measurable_mppClockRecover`,
  from the joint measurability of `θ*`, `measurable_clock_symm_predictable`).
Then `ω ↦ N` stopped at `θ*(s)` is an `𝓕^Y_s`-measurable function of `Y` stopped at `s`, and every
`A ∈ 𝒢_s` is its preimage of `A`.

## Remarks

* For one clock adapted to `𝓕^N` the natural filtration of `Y` is `𝒢`, identically (on every
  path, not only almost surely), at every time of `[0, ∞]`. The predictability of `θ` for `𝒢` is
  not needed: an adapted clock is `𝓕`-predictable and its inverse is `𝒢`-predictable
  (`MarkedPointProcessIntensityTimeChange`). Several clocks are not covered.
* A clock that reads information the points do not reveal is not adapted to `𝓕^N`, and then
  `𝓕^N_{θ*(s)}` is not defined (`θ*(s)` is not a stopping time). For a clock adapted to a larger
  filtration `𝓕 ⊋ 𝓕^N`, `𝓕_{θ*}` is larger than `𝓕^Y` already for `θ = id`.
* **Setting.** Time is `[0, ∞]`. The clock is an order isomorphism of `[0, ∞]` for each path. The
  marks of the points at `∞` are not observed by `mppFiltration`, so the stopped paths send them
  to a fixed mark `z₀`. The hard inclusion is on lean-pool's canonical space, where the natural
  filtration of `N = (cutTime, seqMark)` is `mppFiltration`; an abstract `Ω` has no stopped paths.
  No measure and no finiteness of the points are used.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer 1979, doi:10.1007/BFb0064907: Def. 10.1 and the time-changed filtration `𝒢_t = 𝓕_{τ_t}`
  of §X.1; Prop. 3.39 and 3.40 (the natural filtration of a multivariate point process and its
  stopping-time σ-algebras), which the stopped path bypasses.
* C. Dellacherie and P.-A. Meyer, *Probabilités et potentiel*, Chapitres I à IV, Hermann 1975,
  Chapter IV (Galmarino's test), of which the easy half is used.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-! ### Tools -/

section Tools

/-- A function measurable for the trace on `{p}` of a σ-algebra `m`, glued to an `m`-measurable
function off `{p}`, is `m`-measurable. -/
theorem measurable_ite_of_comapOn {β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω}) {f g : Ω → β}
    (hf : Measurable[@comapOn Ω Ω m id {ω | p ω}] f) (hg : Measurable[m] g) :
    Measurable[m] fun ω => if p ω then f ω else g ω := by
  intro U hU
  have e : (fun ω => if p ω then f ω else g ω) ⁻¹' U =
      (f ⁻¹' U ∩ {ω | p ω}) ∪ ({ω | p ω}ᶜ ∩ g ⁻¹' U) := by
    ext ω
    by_cases h : p ω <;> simp [h]
  rw [e]
  exact (measurableSet_inter_of_comapOn_id hp (hf hU)).union (hp.compl.inter (hg hU))

/-- **Left continuity of an order isomorphism of `[0, ∞]`**: two order isomorphisms that agree
before `a` agree at `a`. -/
theorem orderIso_apply_eq_of_forall_lt {f g : ℝ≥0∞ ≃o ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ t < a, f t = g t) : f a = g a := by
  have key : ∀ f g : ℝ≥0∞ ≃o ℝ≥0∞, (∀ t < a, f t = g t) → f a ≤ g a := by
    intro f g h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, h1, h2⟩ := exists_between ((f.symm.lt_iff_lt.2 hlt).trans_eq (f.symm_apply_apply a))
    have h3 := f.strictMono h1
    rw [f.apply_symm_apply, h t h2] at h3
    exact lt_asymm (g.strictMono h2) h3
  exact le_antisymm (key f g h) (key g f fun t ht => (h t ht).symm)

/-- **The counting measure on `[0, t] × E` sees only the finite points of `[0, t]`**: two marked
point processes whose finite points of `[0, t]` agree have the same counting measure there. -/
theorem mppCounting_restrict_Iic_congr {T T' : ℕ → Ω → ℝ≥0∞} {Z Z' : ℕ → Ω → E} {ω ω' : Ω}
    {t : ℝ≥0∞} (h : ∀ n, (T n ω ≤ t ∧ T n ω ≠ ⊤) ∨ (T' n ω' ≤ t ∧ T' n ω' ≠ ⊤) →
      T n ω = T' n ω' ∧ Z n ω = Z' n ω') :
    (mppCounting T Z ω).restrict (Iic t ×ˢ univ) =
      (mppCounting T' Z' ω').restrict (Iic t ×ˢ univ) := by
  ext B hB
  have hI : MeasurableSet (B ∩ Iic t ×ˢ (univ : Set E)) :=
    hB.inter (measurableSet_Iic.prod MeasurableSet.univ)
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB, mppCounting_apply ω hI,
    mppCounting_apply ω' hI]
  refine tsum_congr fun n => ?_
  by_cases h1 : T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤
  · obtain ⟨e1, e2⟩ := h (n + 1) (Or.inl h1)
    simp only [mppNext, e1, e2]
  by_cases h2 : T' (n + 1) ω' ≤ t ∧ T' (n + 1) ω' ≠ ⊤
  · obtain ⟨e1, e2⟩ := h (n + 1) (Or.inr h2)
    simp only [mppNext, e1, e2]
  rw [indicator_of_notMem, indicator_of_notMem]
  · rintro ⟨⟨-, ht, -⟩, htop, -⟩
    exact h2 ⟨ht, htop.ne⟩
  · rintro ⟨⟨-, ht, -⟩, htop, -⟩
    exact h1 ⟨ht, htop.ne⟩

/-- **Saturation of the natural filtration**: two outcomes with the same initial point and the
same counting measure on `[0, t] × E` lie in the same events of `𝓕_t`. -/
theorem mem_iff_mem_of_measurableSet_mppFiltration {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n)) {t : ℝ≥0∞} {A : Set Ω}
    (hA : MeasurableSet[mppFiltration hT hZ t] A) {ω ω' : Ω}
    (h0 : mppHist T Z 0 ω = mppHist T Z 0 ω')
    (h1 : (mppCounting T Z ω).restrict (Iic t ×ˢ univ) =
      (mppCounting T Z ω').restrict (Iic t ×ˢ univ)) :
    ω ∈ A ↔ ω' ∈ A := by
  change MeasurableSet[MeasurableSpace.comap (mppHist T Z 0) inferInstance ⊔
    MeasurableSpace.comap (fun ω => (mppCounting T Z ω).restrict (Iic t ×ˢ univ))
      inferInstance] A at hA
  rw [← MeasurableSpace.comap_prodMk] at hA
  obtain ⟨C, -, rfl⟩ := hA
  simp only [mem_preimage, h0, h1]

end Tools

/-! ### `𝓕^Y ≤ 𝒢` -/

section Inclusion

variable {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} (hT : ∀ n, Measurable (T n))
  (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
  {θ : Ω → ℝ≥0∞ ≃o ℝ≥0∞} (hθ : ∀ t, Measurable[mppFiltration hT hZ t] fun ω => θ ω t)
include hinc

/-- **The changed points are observed in new time**: `{θ(Tₙ) ≤ r, θ(Tₙ) < ∞, Zₙ ∈ A}` is in
`𝒢_r = 𝓕_{θ*(r)}`, for the natural filtration `𝓕` of the points and every `r ∈ [0, ∞]`. -/
theorem measurableSet_timeChangeFiltration_clock_le_ne_top (n : ℕ) (r : ℝ≥0∞) {A : Set E}
    (hA : MeasurableSet A) :
    MeasurableSet[timeChangeFiltration (mppFiltration hT hZ) θ hθ r]
      {ω | θ ω (T n ω) ≤ r ∧ θ ω (T n ω) ≠ ⊤ ∧ Z n ω ∈ A} := by
  rw [measurableSet_timeChangeFiltration_iff]
  intro t
  have e : {ω | θ ω (T n ω) ≤ r ∧ θ ω (T n ω) ≠ ⊤ ∧ Z n ω ∈ A} ∩ {ω | (θ ω).symm r ≤ t} =
      ({ω | T n ω ≤ t ∧ T n ω ≠ ⊤ ∧ mppHist T Z n ω ∈ {h | (h (Fin.last n)).2 ∈ A}} ∩
        (fun ω => θ ω t) ⁻¹' Ici r) ∩ {ω | min (T n ω) t ≤ min ((θ ω).symm r) t} := by
    ext ω
    have h1 : θ ω (T n ω) ≤ r ↔ T n ω ≤ (θ ω).symm r := (θ ω).le_symm_apply.symm
    have h2 : θ ω (T n ω) ≠ ⊤ ↔ T n ω ≠ ⊤ := by
      refine not_congr ⟨fun h => (θ ω).injective (h.trans (θ ω).map_top.symm), fun h => ?_⟩
      rw [h, OrderIso.map_top]
    have h3 : (θ ω).symm r ≤ t ↔ r ≤ θ ω t := (θ ω).symm_apply_le
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, mppHist, Fin.val_last, h1, h2,
      h3]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hd⟩
      have hσt := h3.2 hd
      have hTt : T n ω ≤ t := ha.trans hσt
      refine ⟨⟨⟨hTt, hb, hc⟩, hd⟩, ?_⟩
      rw [min_eq_left hTt, min_eq_left hσt]
      exact ha
    · rintro ⟨⟨⟨ha, hb, hc⟩, hd⟩, he⟩
      rw [min_eq_left ha, min_eq_left (h3.2 hd)] at he
      exact ⟨⟨he, hb, hc⟩, hd⟩
  rw [e]
  have hσ : Measurable[mppFiltration hT hZ t] fun ω => min ((θ ω).symm r) t := by
    refine measurable_of_Iic fun u => ?_
    by_cases htu : t ≤ u
    · have : (fun ω => min ((θ ω).symm r) t) ⁻¹' Iic u = univ :=
        eq_univ_of_forall fun ω => (min_le_right _ _).trans htu
      rw [this]
      exact MeasurableSet.univ
    · have : (fun ω => min ((θ ω).symm r) t) ⁻¹' Iic u = (fun ω => θ ω u) ⁻¹' Ici r := by
        ext ω
        simp only [mem_preimage, mem_Iic, min_le_iff, htu, or_false, mem_Ici,
          OrderIso.symm_apply_le]
      rw [this]
      exact (mppFiltration hT hZ).mono (not_le.1 htu).le _ (hθ u measurableSet_Ici)
  refine ((measurableSet_mppHist_mem hT hZ hinc n t ?_).inter (hθ t measurableSet_Ici)).inter
    (measurableSet_le (measurable_min_mppFiltration hT hZ hinc n t) hσ)
  exact (measurable_pi_apply (Fin.last n)).snd hA

variable (hT0 : ∀ ω, T 0 ω = 0)
include hT0

/-- **`𝓕^Y ≤ 𝒢`**, for one clock, in new time.
For a marked point process started at `T₀ = 0` with increasing points, its natural filtration
`𝓕`, and a clock `θ` adapted to `𝓕`, the natural filtration of the time-changed points
`(θ(Tₙ), Zₙ)` is smaller than the time-changed filtration `𝒢_s = 𝓕_{θ*(s)}`. -/
theorem mppFiltration_clock_le_timeChangeFiltration :
    mppFiltration (fun n => measurable_clock_comp hθ (hT n)) hZ ≤
      timeChangeFiltration (mppFiltration hT hZ) θ hθ := by
  intro s
  set 𝒢 := timeChangeFiltration (mppFiltration hT hZ) θ hθ
  have key := measurableSet_timeChangeFiltration_clock_le_ne_top hT hZ hinc hθ
  -- the first mark is known at time `0`
  have hZ0 : Measurable[𝒢 s] (Z 0) := fun B hB => by
    have h := key 0 0 hB
    have e : {ω | θ ω (T 0 ω) ≤ 0 ∧ θ ω (T 0 ω) ≠ ⊤ ∧ Z 0 ω ∈ B} = Z 0 ⁻¹' B := by
      ext ω
      simp [hT0 ω, show θ ω 0 = 0 from (θ ω).map_bot]
    rw [e] at h
    exact 𝒢.mono zero_le _ h
  -- `Y` stopped at `s`, with the mark `Z₀` after `s`
  set D : ℕ → Ω → Prop := fun n ω => θ ω (T n ω) ≤ s ∧ θ ω (T n ω) ≠ ⊤
  have hD : ∀ n, MeasurableSet[𝒢 s] {ω | D n ω} := fun n => by
    simpa only [mem_univ, and_true] using key n s MeasurableSet.univ
  have hYs : ∀ n, Measurable[𝒢 s]
      fun ω => if D n ω then (θ ω (T n ω), Z n ω) else ((⊤ : ℝ≥0∞), Z 0 ω) := by
    intro n
    refine measurable_ite_of_comapOn (hD n) (Measurable.prodMk ?_ ?_)
      (measurable_const.prodMk hZ0)
    · refine measurable_of_Iic fun u => ⟨{ω | θ ω (T n ω) ≤ min u s ∧ θ ω (T n ω) ≠ ⊤ ∧
          Z n ω ∈ univ}, 𝒢.mono (min_le_right u s) _ (key n _ MeasurableSet.univ), ?_⟩
      ext ω
      simp only [D, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, mem_univ, and_true,
        id, le_min_iff]
      tauto
    · intro B hB
      refine ⟨{ω | θ ω (T n ω) ≤ s ∧ θ ω (T n ω) ≠ ⊤ ∧ Z n ω ∈ B}, key n s hB, ?_⟩
      ext ω
      simp only [D, mem_inter_iff, mem_preimage, mem_ofPred_eq, id]
      tauto
  refine sup_le ?_ ?_
  · rw [← measurable_iff_comap_le]
    refine @Measurable.of_eval _ _ _ (𝒢 s) _ _ fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    have e : (fun ω => mppHist (fun n ω => θ ω (T n ω)) Z 0 ω 0) = fun ω => ((0 : ℝ≥0∞), Z 0 ω) :=
      funext fun ω => by
        simp only [mppHist, Fin.val_zero, hT0 ω, show θ ω 0 = 0 from (θ ω).map_bot]
    rw [e]
    exact measurable_const.prodMk hZ0
  · rw [← measurable_iff_comap_le]
    have e : (fun ω => (mppCounting (fun n ω => θ ω (T n ω)) Z ω).restrict (Iic s ×ˢ univ)) =
        fun ω => (mppCounting
          (fun n ω => (if D n ω then (θ ω (T n ω), Z n ω) else ((⊤ : ℝ≥0∞), Z 0 ω)).1)
          (fun n ω => (if D n ω then (θ ω (T n ω), Z n ω) else ((⊤ : ℝ≥0∞), Z 0 ω)).2)
          ω).restrict (Iic s ×ˢ univ) := by
      funext ω
      refine mppCounting_restrict_Iic_congr fun n hn => ?_
      by_cases hk : D n ω
      · simp only [hk, ite_true, and_self]
      · simp only [hk, ite_false, ne_eq, not_true_eq_false, and_false, or_false] at hn ⊢
        exact absurd hn hk
    rw [e]
    exact (Measure.measurable_restrict (measurableSet_Iic.prod MeasurableSet.univ)).comp
      (measurable_mppCounting (mΩ := 𝒢 s) (fun n => (hYs n).fst) fun n => (hYs n).snd)

end Inclusion

/-! ### Stopped paths on the canonical space and Galmarino's test -/

section Canonical

/-- **The path stopped at `r`**, on lean-pool's canonical space: the finite points of `[0, r]` of
`N = (cutTime, seqMark)` are kept, the others are sent to `(∞, z₀)`. -/
noncomputable def mppStoppedPath (z₀ : E) (r : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) : ℕ → ℝ≥0∞ × E :=
  fun n => if cutTime n ω ≤ r ∧ cutTime n ω ≠ ⊤ then (cutTime n ω, seqMark n ω) else (⊤, z₀)

omit [MeasurableSpace E] in
theorem mppStoppedPath_apply (z₀ : E) (r : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) (n : ℕ) :
    mppStoppedPath z₀ r ω n =
      if cutTime n ω ≤ r ∧ cutTime n ω ≠ ⊤ then (cutTime n ω, seqMark n ω) else (⊤, z₀) :=
  rfl

omit [MeasurableSpace E] in
/-- The stopped path increases from `0`. -/
theorem mppStoppedPath_mem_mppIncreasing (z₀ : E) (r : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) :
    mppStoppedPath z₀ r ω ∈ mppIncreasing seqTime ∧ seqTime 0 (mppStoppedPath z₀ r ω) = 0 := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [seqTime, mppStoppedPath_apply]
    by_cases hk : cutTime (k + 1) ω ≤ r ∧ cutTime (k + 1) ω ≠ ⊤
    · have hlt := (cutTime_increasing ω k).resolve_right hk.2
      have hk' : cutTime k ω ≤ r ∧ cutTime k ω ≠ ⊤ := ⟨hlt.le.trans hk.1, (hlt.trans_le le_top).ne⟩
      rw [ite_eq_left hk, ite_eq_left hk']
      exact Or.inl hlt
    · rw [ite_eq_right hk]
      exact Or.inr rfl
  · simp [seqTime, mppStoppedPath_apply, show cutTime 0 ω = 0 by simp [cutTime]]

omit [MeasurableSpace E] in
/-- The points of the stopped path. -/
theorem cutTime_mppStoppedPath (z₀ : E) (r : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) (n : ℕ) :
    cutTime n (mppStoppedPath z₀ r ω) =
      if cutTime n ω ≤ r ∧ cutTime n ω ≠ ⊤ then cutTime n ω else ⊤ := by
  obtain ⟨h1, h2⟩ := mppStoppedPath_mem_mppIncreasing z₀ r ω
  rw [cutTime_eq h1 h2]
  simp only [seqTime, mppStoppedPath_apply]
  split_ifs <;> rfl

omit [MeasurableSpace E] in
/-- The marks of the stopped path. -/
theorem seqMark_mppStoppedPath (z₀ : E) (r : ℝ≥0∞) (ω : ℕ → ℝ≥0∞ × E) (n : ℕ) :
    seqMark n (mppStoppedPath z₀ r ω) =
      if cutTime n ω ≤ r ∧ cutTime n ω ≠ ⊤ then seqMark n ω else z₀ := by
  simp only [seqMark, mppStoppedPath_apply]
  split_ifs <;> rfl

/-- **Galmarino's test, easy half, at a fixed time**: an event of `𝓕_t` contains `ω` iff it
contains the path stopped at `t`. -/
theorem mem_iff_mppStoppedPath_mem (z₀ : E) {t : ℝ≥0∞} {A : Set (ℕ → ℝ≥0∞ × E)}
    (hA : MeasurableSet[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t] A)
    (ω : ℕ → ℝ≥0∞ × E) : mppStoppedPath z₀ t ω ∈ A ↔ ω ∈ A := by
  refine mem_iff_mem_of_measurableSet_mppFiltration _ _ hA ?_ ?_
  · funext i
    rw [Fin.fin_one_eq_zero i]
    simp only [mppHist, Fin.val_zero, seqMark_mppStoppedPath,
      show ∀ y : ℕ → ℝ≥0∞ × E, cutTime 0 y = 0 from fun y => by simp [cutTime]]
    simp
  · refine mppCounting_restrict_Iic_congr fun n hn => ?_
    rw [cutTime_mppStoppedPath] at hn ⊢
    rw [seqMark_mppStoppedPath]
    by_cases h : cutTime n ω ≤ t ∧ cutTime n ω ≠ ⊤
    · rw [ite_eq_left h, ite_eq_left h]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h] at hn
      exact absurd (hn.resolve_left fun h' => h'.2 rfl) h

omit [MeasurableSpace E] in
/-- Stopping twice is stopping at the smaller time. -/
theorem mppStoppedPath_mppStoppedPath (z₀ : E) {t r : ℝ≥0∞} (htr : t ≤ r)
    (ω : ℕ → ℝ≥0∞ × E) :
    mppStoppedPath z₀ t (mppStoppedPath z₀ r ω) = mppStoppedPath z₀ t ω := by
  funext n
  rw [mppStoppedPath_apply, mppStoppedPath_apply, cutTime_mppStoppedPath, seqMark_mppStoppedPath]
  by_cases h : cutTime n ω ≤ r ∧ cutTime n ω ≠ ⊤
  · rw [ite_eq_left h, ite_eq_left h]
  · have h' : ¬(cutTime n ω ≤ t ∧ cutTime n ω ≠ ⊤) := fun h' => h ⟨h'.1.trans htr, h'.2⟩
    simp only [h, h', ite_false, ne_eq, not_true_eq_false, and_false]

variable {σ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞}
  (hσ : ∀ t, MeasurableSet[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
    {ω | σ ω ≤ t})
include hσ

/-- **A stopping time is unchanged by stopping the path at it.** -/
theorem stoppingTime_mppStoppedPath (z₀ : E) (ω : ℕ → ℝ≥0∞ × E) :
    σ (mppStoppedPath z₀ (σ ω) ω) = σ ω := by
  have h1 : σ (mppStoppedPath z₀ (σ ω) ω) ≤ σ ω :=
    (mem_iff_mppStoppedPath_mem z₀ (hσ (σ ω)) ω).2 (le_refl (σ ω))
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h2 := (mem_iff_mppStoppedPath_mem z₀ (hσ _) (mppStoppedPath z₀ (σ ω) ω)).2
    (le_refl (σ (mppStoppedPath z₀ (σ ω) ω)))
  rw [mppStoppedPath_mppStoppedPath z₀ hlt.le] at h2
  exact absurd ((mem_iff_mppStoppedPath_mem z₀ (hσ _) ω).1 h2) (not_le.2 hlt)

/-- **Galmarino's test, easy half, at a stopping time**: an event `A` of `𝓕_σ` contains `ω` iff
it contains the path stopped at `σ(ω)`. -/
theorem mem_iff_mppStoppedPath_stoppingTime_mem (z₀ : E) {A : Set (ℕ → ℝ≥0∞ × E)}
    (hA : ∀ t, MeasurableSet[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      (A ∩ {ω | σ ω ≤ t})) (ω : ℕ → ℝ≥0∞ × E) :
    mppStoppedPath z₀ (σ ω) ω ∈ A ↔ ω ∈ A := by
  have h := mem_iff_mppStoppedPath_mem z₀ (hA (σ ω)) ω
  simp only [mem_inter_iff, mem_ofPred_eq, stoppingTime_mppStoppedPath hσ z₀ ω, le_refl,
    and_true] at h
  exact h

end Canonical

/-! ### Recovering old time from new time -/

section Recovery

variable {θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞}

/-- **The path with no point after `Tₙ`**: the first `n + 1` points of `N = (cutTime, seqMark)`,
the others sent to `(∞, z₀)`. -/
noncomputable def mppPrefixPath (z₀ : E) (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) : ℕ → ℝ≥0∞ × E :=
  fun i => if i ≤ n then (cutTime i ω, seqMark i ω) else (⊤, z₀)

omit [MeasurableSpace E] in
theorem mppPrefixPath_apply (z₀ : E) (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) (i : ℕ) :
    mppPrefixPath z₀ n ω i = if i ≤ n then (cutTime i ω, seqMark i ω) else (⊤, z₀) :=
  rfl

omit [MeasurableSpace E] in
/-- The points of the path with no point after `Tₙ`. -/
theorem cutTime_mppPrefixPath (z₀ : E) (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) (i : ℕ) :
    cutTime i (mppPrefixPath z₀ n ω) = if i ≤ n then cutTime i ω else ⊤ := by
  have h1 : mppPrefixPath z₀ n ω ∈ mppIncreasing seqTime := fun k => by
    simp only [seqTime, mppPrefixPath_apply]
    by_cases hk : k + 1 ≤ n
    · rw [ite_eq_left hk, ite_eq_left (by omega)]
      exact cutTime_increasing ω k
    · rw [ite_eq_right hk]
      exact Or.inr rfl
  have h2 : seqTime 0 (mppPrefixPath z₀ n ω) = 0 := by
    simp [seqTime, mppPrefixPath_apply, cutTime]
  rw [cutTime_eq h1 h2]
  simp only [seqTime, mppPrefixPath_apply]
  split_ifs <;> rfl

omit [MeasurableSpace E] in
/-- Before `Tₙ₊₁`, the path with no point after `Tₙ` and `ω` have the same stopped paths. -/
theorem mppStoppedPath_mppPrefixPath (z₀ : E) {n : ℕ} {ω : ℕ → ℝ≥0∞ × E} {t : ℝ≥0∞}
    (ht : t < cutTime (n + 1) ω) :
    mppStoppedPath z₀ t (mppPrefixPath z₀ n ω) = mppStoppedPath z₀ t ω := by
  funext i
  rw [mppStoppedPath_apply, mppStoppedPath_apply, cutTime_mppPrefixPath]
  by_cases hi : i ≤ n
  · simp only [hi, ite_true, seqMark, mppPrefixPath_apply]
  · have hmono : Monotone fun k => cutTime k ω :=
      monotone_of_mem_mppIncreasing (T := cutTime) fun k => cutTime_increasing ω k
    have hlt : t < cutTime i ω := ht.trans_le (hmono (by omega))
    simp only [hi, ite_false, ne_eq, not_true_eq_false, and_false, not_le.2 hlt,
      false_and]

/-- **The clock before the next point** (read in old time): at `Tₙ₊₁`, an adapted clock is the clock
of the path with no point after `Tₙ`. -/
theorem clock_mppPrefixPath
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (z₀ : E) (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) :
    θ (mppPrefixPath z₀ n ω) (cutTime (n + 1) ω) = θ ω (cutTime (n + 1) ω) := by
  refine orderIso_apply_eq_of_forall_lt fun t ht => ?_
  have hB : MeasurableSet[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      {ω' | θ ω' t = θ ω t} := hθ t (measurableSet_singleton _)
  have h1 := (mem_iff_mppStoppedPath_mem z₀ hB ω).2 rfl
  rw [← mppStoppedPath_mppPrefixPath z₀ ht] at h1
  exact (mem_iff_mppStoppedPath_mem z₀ hB _).1 h1

/-- **The recovery of `N` from `Y = (θ(Tₙ), Zₙ)`**: `mppClockRecover θ z₀ n y` is the path with no
point after `Tₙ`, built from the first `n + 1` points of `y` by
`Tₙ₊₁ = θ(N^{≤ n})*(Sₙ₊₁)`, `Zₙ₊₁ = Wₙ₊₁`, `T₀ = 0`. -/
noncomputable def mppClockRecover (θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞) (z₀ : E) :
    ℕ → (ℕ → ℝ≥0∞ × E) → ℕ → ℝ≥0∞ × E
  | 0, y => fun i => if i = 0 then (0, (y 0).2) else (⊤, z₀)
  | n + 1, y => fun i => if i = n + 1 then
      ((θ (mppClockRecover θ z₀ n y)).symm (y (n + 1)).1, (y (n + 1)).2)
      else mppClockRecover θ z₀ n y i

omit [MeasurableSpace E] in
/-- The recovery reads only the first `n + 1` points. -/
theorem mppClockRecover_congr (z₀ : E) {n : ℕ} {y y' : ℕ → ℝ≥0∞ × E}
    (h : ∀ i ≤ n, y i = y' i) : mppClockRecover θ z₀ n y = mppClockRecover θ z₀ n y' := by
  induction n with
  | zero => simp only [mppClockRecover, h 0 le_rfl]
  | succ n ih =>
    simp only [mppClockRecover, ih fun i hi => h i (hi.trans n.le_succ), h (n + 1) le_rfl]

/-- **The recovery is exact**: from the time-changed points of `ω` it returns the path of `ω` with
no point after `Tₙ`. -/
theorem mppClockRecover_clockPath
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (z₀ : E) (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) :
    mppClockRecover θ z₀ n (fun k => (θ ω (cutTime k ω), seqMark k ω)) = mppPrefixPath z₀ n ω := by
  induction n with
  | zero =>
    funext i
    simp only [mppClockRecover, mppPrefixPath_apply, Nat.le_zero]
    by_cases hi : i = 0
    · subst hi
      simp [cutTime]
    · simp only [hi, ite_false]
  | succ n ih =>
    funext i
    simp only [mppClockRecover, ih]
    by_cases hi : i = n + 1
    · subst hi
      rw [ite_eq_left rfl, mppPrefixPath_apply, ite_eq_left le_rfl, ← clock_mppPrefixPath hθ z₀ n ω,
        OrderIso.symm_apply_apply]
    · rw [ite_eq_right hi, mppPrefixPath_apply, mppPrefixPath_apply]
      by_cases hin : i ≤ n
      · rw [ite_eq_left hin, ite_eq_left (by omega)]
      · rw [ite_eq_right hin, ite_eq_right (by omega)]

/-- The recovery is measurable. -/
theorem measurable_mppClockRecover
    (hθs : Measurable fun p : ℝ≥0∞ × (ℕ → ℝ≥0∞ × E) => (θ p.2).symm p.1) (z₀ : E) (n : ℕ) :
    Measurable (mppClockRecover θ z₀ n) := by
  induction n with
  | zero =>
    refine Measurable.of_eval fun i => ?_
    simp only [mppClockRecover]
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact measurable_const.prodMk (measurable_pi_apply 0).snd
    · simp only [ite_eq_right hi]
      exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun i => ?_
    simp only [mppClockRecover]
    by_cases hi : i = n + 1
    · simp only [ite_eq_left hi]
      exact (hθs.comp ((measurable_pi_apply (n + 1)).fst.prodMk ih)).prodMk
        (measurable_pi_apply (n + 1)).snd
    · simp only [ite_eq_right hi]
      exact (measurable_pi_apply i).comp ih

end Recovery

/-! ### `𝒢 ≤ 𝓕^Y` and the equality -/

section Equality

variable {θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞}
  (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
    fun ω => θ ω t)

/-- **`𝒢 ≤ 𝓕^Y`**, on lean-pool's
canonical space with the natural filtration `𝓕` of `N = (cutTime, seqMark)`: every event of
`𝒢_s = 𝓕_{θ*(s)}` is observed by the time-changed points `(θ(Tₙ), Zₙ)` up to time `s`, for every
clock `θ` adapted to `𝓕`. -/
theorem timeChangeFiltration_le_mppFiltration_clock :
    timeChangeFiltration _ θ hθ ≤
      mppFiltration (fun n => measurable_clock_comp hθ (measurable_cutTime n))
        measurable_seqMark := by
  intro s A hA
  rcases isEmpty_or_nonempty E with hE | ⟨⟨z₀⟩⟩
  · have : IsEmpty (ℕ → ℝ≥0∞ × E) := ⟨fun ω => hE.elim (ω 0).2⟩
    rw [eq_empty_of_isEmpty A]
    exact @MeasurableSet.empty _ (mppFiltration _ _ s)
  set 𝓕 := mppFiltration (measurable_cutTime (E := E)) measurable_seqMark
  have hTY : ∀ n, Measurable fun ω => θ ω (cutTime n ω) :=
    fun n => measurable_clock_comp hθ (measurable_cutTime n)
  set 𝓕Y := mppFiltration hTY measurable_seqMark
  have hincY : ∀ ω n, θ ω (cutTime n ω) < θ ω (cutTime (n + 1) ω) ∨
      θ ω (cutTime (n + 1) ω) = ⊤ := fun ω n =>
    (cutTime_increasing ω n).imp (fun h => (θ ω).strictMono h)
      fun h => by rw [h, OrderIso.map_top]
  have hσ : ∀ t, MeasurableSet[𝓕 t] {ω | (θ ω).symm s ≤ t} := fun t => by
    have e : {ω | (θ ω).symm s ≤ t} = (fun ω => θ ω t) ⁻¹' Ici s := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_Ici, OrderIso.symm_apply_le]
    rw [e]
    exact hθ t measurableSet_Ici
  have hA' := measurableSet_timeChangeFiltration_iff.1 hA
  have hAm : MeasurableSet A := by
    have h := hA' ⊤
    simp only [le_top, ofPred_true, inter_univ] at h
    exact 𝓕.le ⊤ _ h
  -- `Y` stopped at `s`
  set Ys : (ℕ → ℝ≥0∞ × E) → ℕ → ℝ≥0∞ × E := fun ω n =>
    if θ ω (cutTime n ω) ≤ s ∧ θ ω (cutTime n ω) ≠ ⊤ then (θ ω (cutTime n ω), seqMark n ω)
      else (⊤, z₀) with hYsdef
  have hYs : Measurable[𝓕Y s] Ys := by
    refine @Measurable.of_eval _ _ _ (𝓕Y s) _ _ fun n => ?_
    refine measurable_ite_of_comapOn
      (measurableSet_mppFiltration_le_ne_top hTY measurable_seqMark hincY n le_rfl) ?_
      measurable_const
    exact (measurable_pi_apply (Fin.last n)).comp
      (measurable_comapOn_mppFiltration_mppHist hTY measurable_seqMark hincY n s)
  -- `N` stopped at `θ*(s)`, recovered from `Y` stopped at `s`
  set Ψ : (ℕ → ℝ≥0∞ × E) → ℕ → ℝ≥0∞ × E := fun y n =>
    if (y n).1 ≤ s ∧ (y n).1 ≠ ⊤ then mppClockRecover θ z₀ n y n else (⊤, z₀) with hΨdef
  have hθs : Measurable fun p : ℝ≥0∞ × (ℕ → ℝ≥0∞ × E) => (θ p.2).symm p.1 :=
    (measurable_clock_symm_predictable (hθ := hθ)).mono (predictable_le _) le_rfl
  have hΨ : Measurable Ψ := by
    refine Measurable.of_eval fun n => Measurable.ite ?_
      ((measurable_pi_apply n).comp (measurable_mppClockRecover hθs z₀ n)) measurable_const
    have h1 : Measurable fun y : ℕ → ℝ≥0∞ × E => (y n).1 :=
      measurable_fst.comp (measurable_pi_apply n)
    exact (measurableSet_le h1 measurable_const).inter (h1 (measurableSet_singleton ⊤)).compl
  have hmono : ∀ ω, Monotone fun k => θ ω (cutTime k ω) := fun ω =>
    (θ ω).monotone.comp (monotone_of_mem_mppIncreasing (T := cutTime)
      fun k => cutTime_increasing ω k)
  have heq : ∀ ω, Ψ (Ys ω) = mppStoppedPath z₀ ((θ ω).symm s) ω := by
    intro ω
    funext n
    have hiff : (cutTime n ω ≤ (θ ω).symm s ∧ cutTime n ω ≠ ⊤) ↔
        (θ ω (cutTime n ω) ≤ s ∧ θ ω (cutTime n ω) ≠ ⊤) :=
      and_congr (θ ω).le_symm_apply (not_congr ⟨fun h => by rw [h, OrderIso.map_top],
        fun h => (θ ω).injective (h.trans (θ ω).map_top.symm)⟩)
    have hYn : Ys ω n = if θ ω (cutTime n ω) ≤ s ∧ θ ω (cutTime n ω) ≠ ⊤ then
        (θ ω (cutTime n ω), seqMark n ω) else (⊤, z₀) := rfl
    change (if (Ys ω n).1 ≤ s ∧ (Ys ω n).1 ≠ ⊤ then mppClockRecover θ z₀ n (Ys ω) n
      else (⊤, z₀)) = mppStoppedPath z₀ ((θ ω).symm s) ω n
    rw [mppStoppedPath_apply]
    by_cases hk : θ ω (cutTime n ω) ≤ s ∧ θ ω (cutTime n ω) ≠ ⊤
    · have h1 : Ys ω n = (θ ω (cutTime n ω), seqMark n ω) := by rw [hYn, ite_eq_left hk]
      have h2 : mppClockRecover θ z₀ n (Ys ω) = mppPrefixPath z₀ n ω := by
        rw [← mppClockRecover_clockPath hθ z₀ n ω]
        refine mppClockRecover_congr z₀ fun i hi => ?_
        have hi' : θ ω (cutTime i ω) ≤ s ∧ θ ω (cutTime i ω) ≠ ⊤ :=
          ⟨(hmono ω hi).trans hk.1, ne_top_of_le_ne_top hk.2 (hmono ω hi)⟩
        exact ite_eq_left hi'
      have h3 : (Ys ω n).1 ≤ s ∧ (Ys ω n).1 ≠ ⊤ := by
        rw [h1]
        exact hk
      rw [ite_eq_left h3, h2, mppPrefixPath_apply, ite_eq_left le_rfl, ite_eq_left (hiff.2 hk)]
    · have h3 : ¬((Ys ω n).1 ≤ s ∧ (Ys ω n).1 ≠ ⊤) := by
        rw [hYn, ite_eq_right hk]
        exact fun h => h.2 rfl
      rw [ite_eq_right h3, ite_eq_right fun h => hk (hiff.1 h)]
  have e : A = (Ψ ∘ Ys) ⁻¹' A := by
    ext ω
    rw [mem_preimage, Function.comp_apply, heq ω]
    exact (mem_iff_mppStoppedPath_stoppingTime_mem hσ z₀ hA' ω).symm
  rw [e]
  exact (hΨ.comp hYs) hAm

/-- **The natural filtration of one time change: `𝓕^Y = 𝒢`.** On lean-pool's canonical space,
for the natural filtration `𝓕` of `N = (cutTime, seqMark)` and every clock `θ` adapted to `𝓕`, the
natural filtration of the time-changed points `Y = (θ(Tₙ), Zₙ)ₙ` is the time-changed filtration
`𝒢_s = 𝓕_{θ*(s)}`, at every time. -/
theorem mppFiltration_clock_eq_timeChangeFiltration :
    mppFiltration (fun n => measurable_clock_comp hθ (measurable_cutTime n)) measurable_seqMark =
      timeChangeFiltration _ θ hθ :=
  le_antisymm (mppFiltration_clock_le_timeChangeFiltration _ _ (fun ω n => cutTime_increasing ω n)
    hθ fun ω => by simp [cutTime]) (timeChangeFiltration_le_mppFiltration_clock hθ)

/-- **The inverse clock is predictable for `𝓕^Y`**: the inverse clock `θ*` is predictable for the
natural filtration of the time-changed points, that is, it is determined by the past of `Y`. -/
theorem measurable_clock_symm_predictable_mppFiltration_clock :
    Measurable[(mppFiltration (fun n => measurable_clock_comp hθ (measurable_cutTime n))
      measurable_seqMark).predictable] fun p : ℝ≥0∞ × (ℕ → ℝ≥0∞ × E) => (θ p.2).symm p.1 := by
  rw [mppFiltration_clock_eq_timeChangeFiltration hθ]
  exact measurable_clock_symm_predictable

omit [MeasurableSpace E] in
/-- **The time-changed filtration at time `∞`** is the filtration at time `∞`: `𝒢_∞ = 𝓕_∞`. -/
theorem timeChangeFiltration_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0∞ mΩ}
    {θ : Ω → ℝ≥0∞ ≃o ℝ≥0∞} (hθ : ∀ t, Measurable[𝓕 t] fun ω => θ ω t) :
    timeChangeFiltration 𝓕 θ hθ ⊤ = 𝓕 ⊤ := by
  ext A
  rw [measurableSet_timeChangeFiltration_iff]
  simp only [OrderIso.map_top, top_le_iff]
  refine ⟨fun h => by simpa using h ⊤, fun h t => ?_⟩
  rcases eq_or_ne t ⊤ with rfl | ht
  · simpa using h
  · have e : A ∩ {_ω | t = ⊤} = ∅ := by
      ext ω
      simp [ht]
    rw [e]
    exact @MeasurableSet.empty _ (𝓕 t)

/-- **The terminal equality** `𝓕^Y_∞ = 𝓕^N_∞`, for one
clock adapted to the natural filtration, on lean-pool's canonical space: the time-changed points
determine the points. -/
theorem mppFiltration_clock_top :
    mppFiltration (fun n => measurable_clock_comp hθ (measurable_cutTime n)) measurable_seqMark ⊤ =
      mppFiltration (measurable_cutTime (E := E)) measurable_seqMark ⊤ := by
  rw [mppFiltration_clock_eq_timeChangeFiltration hθ, timeChangeFiltration_top]

end Equality

end ProbabilityTheory.MarkedPointProcess
