/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessTimeChangeFiltration

/-!
# Inverting one clock and a change of marks, path by path

Left and right inverses, and pathwise uniqueness, for the image of a marked point process under
one clock and a change of marks, in finite activity.

On lean-pool's canonical space `ℕ → [0, ∞] × E`, with the points `N = (Tₙ, Zₙ)ₙ` given by
`cutTime` and `seqMark`, let `θ` be a clock adapted to the natural filtration of `N` (the setting
of `MarkedPointProcessIntensityTimeChange` and `MarkedPointProcessTimeChangeFiltration`) and `gₙ`
a change of marks read on the old history: the image of `N` is

  `clockMarkPath θ g N = (θ(Tₙ), Z'ₙ)ₙ`, `Z'₀ = Z₀`, `Z'ₙ₊₁ = gₙ(N^{≤ n}, Tₙ₊₁, Zₙ₊₁)`.

With `gₙ(x, t, z) = z` this is the time change of one clock, `Y = (θ(Tₙ), Zₙ)ₙ`.

## Main results

* `mppGaugeRecover`: the recursion `Tₙ₊₁ = θ(N^{≤ n})*(Sₙ₊₁)`, `Zₙ₊₁ = g*ₙ(N^{≤ n}, Tₙ₊₁, Wₙ₊₁)`
  that rebuilds the points of `N` from those of `Y = (Sₙ, Wₙ)ₙ`, for a left inverse `g*` of the
  change of marks in the mark variable. It extends `mppClockRecover`
  (`MarkedPointProcessTimeChangeFiltration`, the case `g* = id`) by the mark inverse.
* `clockMarkInverse`: the inverse map `y ↦ (mppGaugeRecover θ g* z₀ n y n)ₙ`, measurable
  (`measurable_clockMarkInverse`) and causal: its `n`-th point reads only the first `n + 1` points
  of `y` (`clockMarkInverse_congr`).
* **Left inverse**: `clockMarkInverse_clockMarkPath_of_mem`,
  `clockMarkInverse θ g* z₀ (clockMarkPath θ g ω) = ω` on every path that increases from `0`, for
  every adapted clock and every change of marks with a jointly measurable left inverse;
  `ae_clockMarkInverse_clockMarkPath` under every law of such paths.
* **Right inverse** (a strong solution): `clockMarkPath_clockMarkInverse`,
  `clockMarkPath θ g (clockMarkInverse θ g* z₀ y) = y` on every path `y` that increases from
  `0`, when `g*` is also a right inverse of `g` in the mark variable; the solution increases from
  `0` (`clockMarkInverse_mem_mppIncreasing`).
* **Pathwise uniqueness**: `eq_clockMarkInverse_of_clockMarkPath_eq`, every path `x` increasing
  from `0` with `clockMarkPath θ g x = y` is `clockMarkInverse θ g* z₀ y`.

## Remarks

* **One adapted clock is always invertible, path by path.** The left and the right inverse are
  the same explicit recursion. At each outcome, the adapted clock is an order isomorphism of
  `[0, ∞]`. The inverse is defined on paths that increase from `0`. With a change of marks, a left
  inverse in the mark
  variable gives the left inverse, and a two-sided one gives both. So, in finite activity and in
  the natural filtration, non-invertibility can only come from a mark map that is not injective
  on a fibre (or has no jointly measurable left inverse), or from a condition of absolute
  continuity added to the definition of invertibility.
* **The horizon moves with the clock.** The recursion reads `θ` along the path it rebuilds:
  the points of `N` in `[0, θ*(s)]` are functions of the points of `Y` in `[0, s]`
  (`timeChangeFiltration_le_mppFiltration_clock`), not of those in `[0, s]` of `N`. So the
  strong solution `clockMarkInverse θ g* z₀ N` is adapted to the time-changed filtration; it is
  adapted to `𝓕^N` only when `θ(t) ≤ t` (not stated here).
* **Setting.** Time is `[0, ∞]`; the clock is an order isomorphism of `[0, ∞]` for each path;
  the absent points of the rebuilt path are `(∞, z₀)`. The marks are read in old time on the old
  history (lean-pool's `markChange` on `cutTime`). The hypothesis of the recursion is
  `clock_mppPrefixPath` (the clock before the next point is the clock of the path stopped there)
  and the left inverse of the mark map.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714,
  Springer 1979, doi:10.1007/BFb0064907: §X.1 (time changes), Prop. 3.39–3.40 (the natural
  filtration of a multivariate point process), bypassed by the recursion.
* L. Coutin and L. Decreusefond, *Invertibility of functionals of the Poisson process and
  applications*, arXiv:2307.02887v2, §3, gives related law-based results for unmarked Poisson
  processes. Lemma 3.2 characterizes an inverse by an almost-sure clock identity, and Theorem
  3.3 relates left invertibility to filtration equality under absolute continuity of the image
  law. The construction here inverts the clock and mark change on individual increasing paths.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-! ### The image of the points under one clock and a change of marks -/

section Path

/-- **The image of the points under one clock and a change of marks read in old time**:
`(θ(Tₙ), Z'ₙ)ₙ` with `Z'₀ = Z₀` and `Z'ₙ₊₁ = gₙ(N^{≤ n}, Tₙ₊₁, Zₙ₊₁)`, for the points
`N = (cutTime, seqMark)` of lean-pool's canonical space. -/
noncomputable def clockMarkPath (θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞)
    (g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) (ω : ℕ → ℝ≥0∞ × E) :
    ℕ → ℝ≥0∞ × E :=
  fun n => (θ ω (cutTime n ω), markChange cutTime seqMark g n ω)

omit [MeasurableSpace E] in
/-- With the marks kept, the image is the time change of one clock, `(θ(Tₙ), Zₙ)ₙ`. -/
theorem clockMarkPath_keepMark (θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞) :
    clockMarkPath θ (fun _ p => p.2.2) = fun ω n => (θ ω (cutTime n ω), seqMark n ω) := by
  funext ω n
  rcases n with _ | n <;> rfl

/-- The image of the points is measurable. -/
theorem measurable_clockMarkPath {θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞}
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) {g : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}
    (hg : ∀ n, Measurable (g n)) : Measurable (clockMarkPath θ g) :=
  Measurable.of_eval fun n => (measurable_clock_comp hθ (measurable_cutTime n)).prodMk
    (measurable_markChange measurable_cutTime measurable_seqMark hg n)

omit [MeasurableSpace E] in
/-- The marks of the path with no point after `Tₙ`. -/
theorem seqMark_mppPrefixPath (z₀ : E) (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) (i : ℕ) :
    seqMark i (mppPrefixPath z₀ n ω) = if i ≤ n then seqMark i ω else z₀ := by
  simp only [seqMark, mppPrefixPath_apply]
  split_ifs <;> rfl

omit [MeasurableSpace E] in
/-- The path with no point after `Tₙ` has the history of `ω` up to `Tₙ`. -/
theorem mppHist_mppPrefixPath (z₀ : E) (n : ℕ) (ω : ℕ → ℝ≥0∞ × E) :
    mppHist cutTime seqMark n (mppPrefixPath z₀ n ω) = mppHist cutTime seqMark n ω := by
  funext i
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.isLt
  simp only [mppHist, cutTime_mppPrefixPath, seqMark_mppPrefixPath, hi, ite_true]

end Path

/-! ### The recursion -/

section Recursion

variable {θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞}
  {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

/-- **The recovery of `N` from `Y = (Sₙ, Wₙ)ₙ`**, for one clock and a change of marks with the
left inverse `g*` in the mark variable: `mppGaugeRecover θ g* z₀ n y` is the path with no point
after `Tₙ`, built from the first `n + 1` points of `y` by `T₀ = 0`, `Z₀ = W₀`,
`Tₙ₊₁ = θ(N^{≤ n})*(Sₙ₊₁)` and `Zₙ₊₁ = g*ₙ(N^{≤ n}, Tₙ₊₁, Wₙ₊₁)`. -/
noncomputable def mppGaugeRecover (θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞)
    (ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) (z₀ : E) :
    ℕ → (ℕ → ℝ≥0∞ × E) → ℕ → ℝ≥0∞ × E
  | 0, y => fun i => if i = 0 then (0, (y 0).2) else (⊤, z₀)
  | n + 1, y => fun i => if i = n + 1 then
      ((θ (mppGaugeRecover θ ginv z₀ n y)).symm (y (n + 1)).1,
        ginv n (mppHist cutTime seqMark n (mppGaugeRecover θ ginv z₀ n y),
          ((θ (mppGaugeRecover θ ginv z₀ n y)).symm (y (n + 1)).1, (y (n + 1)).2)))
      else mppGaugeRecover θ ginv z₀ n y i

omit [MeasurableSpace E] in
theorem mppGaugeRecover_succ_self (z₀ : E) (n : ℕ) (y : ℕ → ℝ≥0∞ × E) :
    mppGaugeRecover θ ginv z₀ (n + 1) y (n + 1) =
      ((θ (mppGaugeRecover θ ginv z₀ n y)).symm (y (n + 1)).1,
        ginv n (mppHist cutTime seqMark n (mppGaugeRecover θ ginv z₀ n y),
          ((θ (mppGaugeRecover θ ginv z₀ n y)).symm (y (n + 1)).1, (y (n + 1)).2))) := by
  simp only [mppGaugeRecover, ite_true]

omit [MeasurableSpace E] in
/-- The recovery reads only the first `n + 1` points. -/
theorem mppGaugeRecover_congr (z₀ : E) {n : ℕ} {y y' : ℕ → ℝ≥0∞ × E}
    (h : ∀ i ≤ n, y i = y' i) :
    mppGaugeRecover θ ginv z₀ n y = mppGaugeRecover θ ginv z₀ n y' := by
  induction n with
  | zero => simp only [mppGaugeRecover, h 0 le_rfl]
  | succ n ih =>
    simp only [mppGaugeRecover, ih fun i hi => h i (hi.trans n.le_succ), h (n + 1) le_rfl]

omit [MeasurableSpace E] in
/-- The recovered path has no point after `Tₙ`. -/
theorem mppGaugeRecover_of_lt (z₀ : E) {n i : ℕ} (hi : n < i) (y : ℕ → ℝ≥0∞ × E) :
    mppGaugeRecover θ ginv z₀ n y i = (⊤, z₀) := by
  induction n with
  | zero => simp only [mppGaugeRecover, (Nat.pos_iff_ne_zero.1 hi), ite_false]
  | succ n ih => simp only [mppGaugeRecover, hi.ne', ite_false, ih (Nat.lt_of_succ_lt hi)]

omit [MeasurableSpace E] in
/-- The recovered points do not change once they are recovered. -/
theorem mppGaugeRecover_of_le (z₀ : E) {n i : ℕ} (hi : i ≤ n) (y : ℕ → ℝ≥0∞ × E) :
    mppGaugeRecover θ ginv z₀ n y i = mppGaugeRecover θ ginv z₀ i y i := by
  induction n with
  | zero => rw [Nat.le_zero.1 hi]
  | succ n ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · simp only [mppGaugeRecover, hlt.ne, ite_false, ih (Nat.lt_succ_iff.1 hlt)]

/-- **The recovery is exact**: from the image of `ω` under one adapted clock and a change of marks
with a left inverse in the mark variable, it returns the path of `ω` with no point after `Tₙ`. -/
theorem mppGaugeRecover_clockMarkPath
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (hleft : ∀ n x q, ginv n (x, (q.1, g n (x, q))) = q.2) (z₀ : E) (n : ℕ)
    (ω : ℕ → ℝ≥0∞ × E) :
    mppGaugeRecover θ ginv z₀ n (clockMarkPath θ g ω) = mppPrefixPath z₀ n ω := by
  induction n with
  | zero =>
    funext i
    simp only [mppGaugeRecover, mppPrefixPath_apply, Nat.le_zero]
    by_cases hi : i = 0
    · subst hi
      simp [clockMarkPath, cutTime]
    · simp only [hi, ite_false]
  | succ n ih =>
    funext i
    by_cases hi : i = n + 1
    · subst hi
      rw [mppGaugeRecover_succ_self, ih, mppHist_mppPrefixPath, mppPrefixPath_apply,
        ite_eq_left le_rfl]
      have ht : (θ (mppPrefixPath z₀ n ω)).symm (clockMarkPath θ g ω (n + 1)).1 =
          cutTime (n + 1) ω := by
        change (θ (mppPrefixPath z₀ n ω)).symm (θ ω (cutTime (n + 1) ω)) = _
        rw [← clock_mppPrefixPath hθ z₀ n ω, OrderIso.symm_apply_apply]
      rw [ht]
      exact Prod.ext rfl (hleft n _ (mppNext cutTime seqMark n ω))
    · simp only [mppGaugeRecover, hi, ite_false, ih, mppPrefixPath_apply]
      by_cases hin : i ≤ n
      · rw [ite_eq_left hin, ite_eq_left (by omega)]
      · rw [ite_eq_right hin, ite_eq_right (by omega)]

/-- The recovery is measurable. -/
theorem measurable_mppGaugeRecover
    (hθs : Measurable fun p : ℝ≥0∞ × (ℕ → ℝ≥0∞ × E) => (θ p.2).symm p.1)
    (hginv : ∀ n, Measurable (ginv n)) (z₀ : E) (n : ℕ) :
    Measurable (mppGaugeRecover θ ginv z₀ n) := by
  induction n with
  | zero =>
    refine Measurable.of_eval fun i => ?_
    simp only [mppGaugeRecover]
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact measurable_const.prodMk (measurable_pi_apply 0).snd
    · simp only [ite_eq_right hi]
      exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun i => ?_
    simp only [mppGaugeRecover]
    by_cases hi : i = n + 1
    · simp only [ite_eq_left hi]
      have hs : Measurable fun y : ℕ → ℝ≥0∞ × E =>
          (θ (mppGaugeRecover θ ginv z₀ n y)).symm (y (n + 1)).1 :=
        hθs.comp ((measurable_pi_apply (n + 1)).fst.prodMk ih)
      exact hs.prodMk ((hginv n).comp
        (((measurable_mppHist measurable_cutTime measurable_seqMark n).comp ih).prodMk
          (hs.prodMk (measurable_pi_apply (n + 1)).snd)))
    · simp only [ite_eq_right hi]
      exact (measurable_pi_apply i).comp ih

end Recursion

/-! ### The inverse map -/

section Inverse

variable {θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞}
  {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

/-- **The inverse of one clock and a change of marks**: the `n`-th point of `clockMarkInverse y`
is the `n`-th point recovered by `mppGaugeRecover` from the first `n + 1` points of `y`. -/
noncomputable def clockMarkInverse (θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞)
    (ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E) (z₀ : E)
    (y : ℕ → ℝ≥0∞ × E) : ℕ → ℝ≥0∞ × E :=
  fun n => mppGaugeRecover θ ginv z₀ n y n

/-- The inverse map is measurable. -/
theorem measurable_clockMarkInverse
    (hθs : Measurable fun p : ℝ≥0∞ × (ℕ → ℝ≥0∞ × E) => (θ p.2).symm p.1)
    (hginv : ∀ n, Measurable (ginv n)) (z₀ : E) : Measurable (clockMarkInverse θ ginv z₀) :=
  Measurable.of_eval fun n =>
    (measurable_pi_apply n).comp (measurable_mppGaugeRecover hθs hginv z₀ n)

/-- For an adapted clock, the inverse clock is jointly measurable, so the inverse map of an
adapted clock and a measurable mark inverse is measurable. -/
theorem measurable_clockMarkInverse_of_adapted
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (hginv : ∀ n, Measurable (ginv n)) (z₀ : E) :
    Measurable (clockMarkInverse θ ginv z₀) :=
  measurable_clockMarkInverse ((measurable_clock_symm_predictable (hθ := hθ)).mono
    (predictable_le _) le_rfl) hginv z₀

omit [MeasurableSpace E] in
/-- **The inverse map is causal**: its `n`-th point reads only the first `n + 1` points. -/
theorem clockMarkInverse_congr (z₀ : E) {n : ℕ} {y y' : ℕ → ℝ≥0∞ × E}
    (h : ∀ i ≤ n, y i = y' i) : clockMarkInverse θ ginv z₀ y n = clockMarkInverse θ ginv z₀ y' n :=
  congrFun (mppGaugeRecover_congr z₀ h) n

omit [MeasurableSpace E] in
/-- The recovered path with no point after `Tₙ` agrees with the inverse map up to `n`. -/
theorem mppGaugeRecover_eq_clockMarkInverse (z₀ : E) {n i : ℕ} (hi : i ≤ n)
    (y : ℕ → ℝ≥0∞ × E) :
    mppGaugeRecover θ ginv z₀ n y i = clockMarkInverse θ ginv z₀ y i :=
  mppGaugeRecover_of_le z₀ hi y

/-- **The left inverse, on every path**: the inverse map applied to the image of `ω` returns the
points `(cutTime, seqMark)` of `ω`. -/
theorem clockMarkInverse_clockMarkPath
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (hleft : ∀ n x q, ginv n (x, (q.1, g n (x, q))) = q.2) (z₀ : E)
    (ω : ℕ → ℝ≥0∞ × E) :
    clockMarkInverse θ ginv z₀ (clockMarkPath θ g ω) = fun n => (cutTime n ω, seqMark n ω) := by
  funext n
  rw [clockMarkInverse, mppGaugeRecover_clockMarkPath hθ hleft z₀ n ω, mppPrefixPath_apply,
    ite_eq_left le_rfl]

/-- **The left inverse**: on every path that increases from `0`, the
inverse map undoes one adapted clock and a change of marks with a left inverse in the mark
variable. -/
theorem clockMarkInverse_clockMarkPath_of_mem
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (hleft : ∀ n x q, ginv n (x, (q.1, g n (x, q))) = q.2) (z₀ : E)
    {ω : ℕ → ℝ≥0∞ × E} (h1 : ω ∈ mppIncreasing seqTime) (h2 : seqTime 0 ω = 0) :
    clockMarkInverse θ ginv z₀ (clockMarkPath θ g ω) = ω := by
  rw [clockMarkInverse_clockMarkPath hθ hleft z₀ ω]
  funext n
  rw [cutTime_eq h1 h2]
  rfl

/-- **The left inverse, almost surely**, under every law of paths that increase from `0` (the
Poisson law and its Girsanov transforms, started at time `0`). -/
theorem ae_clockMarkInverse_clockMarkPath
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (hleft : ∀ n x q, ginv n (x, (q.1, g n (x, q))) = q.2) (z₀ : E)
    {P : Measure (ℕ → ℝ≥0∞ × E)} (hP : ∀ᵐ ω ∂P, ω ∈ mppIncreasing seqTime ∧ seqTime 0 ω = 0) :
    ∀ᵐ ω ∂P, clockMarkInverse θ ginv z₀ (clockMarkPath θ g ω) = ω := by
  filter_upwards [hP] with ω hω using clockMarkInverse_clockMarkPath_of_mem hθ hleft z₀ hω.1 hω.2

/-- **Pathwise uniqueness**: a path that increases from `0` and is sent to `y` by
one adapted clock and a change of marks with a left inverse is the inverse map at `y`. -/
theorem eq_clockMarkInverse_of_clockMarkPath_eq
    (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
      fun ω => θ ω t) (hleft : ∀ n x q, ginv n (x, (q.1, g n (x, q))) = q.2) (z₀ : E)
    {x y : ℕ → ℝ≥0∞ × E} (h1 : x ∈ mppIncreasing seqTime) (h2 : seqTime 0 x = 0)
    (h : clockMarkPath θ g x = y) : x = clockMarkInverse θ ginv z₀ y := by
  rw [← h, clockMarkInverse_clockMarkPath_of_mem hθ hleft z₀ h1 h2]

end Inverse

/-! ### The right inverse: the strong solution -/

section RightInverse

variable {θ : (ℕ → ℝ≥0∞ × E) → ℝ≥0∞ ≃o ℝ≥0∞}
  (hθ : ∀ t, Measurable[mppFiltration (measurable_cutTime (E := E)) measurable_seqMark t]
    fun ω => θ ω t)
  {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E} (z₀ : E) {y : ℕ → ℝ≥0∞ × E}
  (hy1 : y ∈ mppIncreasing seqTime) (hy0 : seqTime 0 y = 0)

omit [MeasurableSpace E] in
/-- The first recovered point is `(0, W₀)`. -/
theorem clockMarkInverse_zero (y : ℕ → ℝ≥0∞ × E) :
    clockMarkInverse θ ginv z₀ y 0 = (0, (y 0).2) := by
  simp only [clockMarkInverse, mppGaugeRecover, ite_true]

omit [MeasurableSpace E] in
/-- The recovered point `n + 1` is at `θ(N^{≤ n})*(Sₙ₊₁)`. -/
theorem clockMarkInverse_succ_fst (n : ℕ) (y : ℕ → ℝ≥0∞ × E) :
    (clockMarkInverse θ ginv z₀ y (n + 1)).1 =
      (θ (mppGaugeRecover θ ginv z₀ n y)).symm (y (n + 1)).1 := by
  rw [clockMarkInverse, mppGaugeRecover_succ_self]

omit [MeasurableSpace E] in
/-- If the first `n + 1` recovered points increase from `0`, so does the recovered path with no
point after `Tₙ`. -/
theorem mppGaugeRecover_mem_mppIncreasing {n : ℕ} (y : ℕ → ℝ≥0∞ × E)
    (h : ∀ k < n, (clockMarkInverse θ ginv z₀ y k).1 < (clockMarkInverse θ ginv z₀ y (k + 1)).1 ∨
      (clockMarkInverse θ ginv z₀ y (k + 1)).1 = ⊤) :
    mppGaugeRecover θ ginv z₀ n y ∈ mppIncreasing seqTime ∧
      seqTime 0 (mppGaugeRecover θ ginv z₀ n y) = 0 := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [seqTime]
    by_cases hk : k < n
    · rw [mppGaugeRecover_eq_clockMarkInverse z₀ hk.le,
        mppGaugeRecover_eq_clockMarkInverse z₀ (Nat.succ_le_of_lt hk)]
      exact h k hk
    · rw [mppGaugeRecover_of_lt (i := k + 1) z₀ (by omega)]
      exact Or.inr rfl
  · rw [seqTime, mppGaugeRecover_eq_clockMarkInverse z₀ (Nat.zero_le n), clockMarkInverse_zero]

omit [MeasurableSpace E] in
/-- On a recovered path that increases from `0`, stopping before the point `m + 1` gives the
recovered path with no point after `Tₘ`. -/
theorem mppPrefixPath_mppGaugeRecover {n m : ℕ} (hmn : m ≤ n) (y : ℕ → ℝ≥0∞ × E)
    (h1 : mppGaugeRecover θ ginv z₀ n y ∈ mppIncreasing seqTime)
    (h2 : seqTime 0 (mppGaugeRecover θ ginv z₀ n y) = 0) :
    mppPrefixPath z₀ m (mppGaugeRecover θ ginv z₀ n y) = mppGaugeRecover θ ginv z₀ m y := by
  funext i
  rw [mppPrefixPath_apply]
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, cutTime_eq h1 h2]
    change ((mppGaugeRecover θ ginv z₀ n y i).1, (mppGaugeRecover θ ginv z₀ n y i).2) = _
    rw [mppGaugeRecover_of_le z₀ (hi.trans hmn), mppGaugeRecover_of_le z₀ hi]
  · rw [ite_eq_right hi, mppGaugeRecover_of_lt z₀ (not_le.1 hi)]

include hθ hy1 hy0 in
/-- **The recovered times are those of the clock**: for a path `y` that increases from `0`, the
recovered points increase, and the clock of the recovered path sends the recovered `n`-th time to
`Sₙ`. -/
theorem clockMarkInverse_fst_increasing (n : ℕ) :
    (∀ k < n, (clockMarkInverse θ ginv z₀ y k).1 < (clockMarkInverse θ ginv z₀ y (k + 1)).1 ∨
      (clockMarkInverse θ ginv z₀ y (k + 1)).1 = ⊤) ∧
    θ (mppGaugeRecover θ ginv z₀ n y) (clockMarkInverse θ ginv z₀ y n).1 = (y n).1 := by
  induction n with
  | zero =>
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    rw [clockMarkInverse_zero]
    exact ((θ _).map_bot).trans hy0.symm
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsymm : (clockMarkInverse θ ginv z₀ y n).1 =
        (θ (mppGaugeRecover θ ginv z₀ n y)).symm (y n).1 := by
      rw [← ih2, OrderIso.symm_apply_apply]
    have h1 : ∀ k < n + 1, (clockMarkInverse θ ginv z₀ y k).1 <
        (clockMarkInverse θ ginv z₀ y (k + 1)).1 ∨
          (clockMarkInverse θ ginv z₀ y (k + 1)).1 = ⊤ := by
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact ih1 k hk
      · rw [clockMarkInverse_succ_fst, hsymm]
        exact (hy1 k).imp (fun h => (θ _).symm.strictMono h)
          fun h => by simp only [seqTime] at h; rw [h, OrderIso.map_top]
    refine ⟨h1, ?_⟩
    obtain ⟨hR1, hR2⟩ := mppGaugeRecover_mem_mppIncreasing z₀ y h1
    have hc := clock_mppPrefixPath hθ z₀ n (mppGaugeRecover θ ginv z₀ (n + 1) y)
    rw [mppPrefixPath_mppGaugeRecover z₀ n.le_succ y hR1 hR2, cutTime_eq hR1 hR2] at hc
    change θ _ (seqTime (n + 1) (mppGaugeRecover θ ginv z₀ (n + 1) y)) = _
    rw [← hc]
    change θ _ (clockMarkInverse θ ginv z₀ y (n + 1)).1 = _
    rw [clockMarkInverse_succ_fst, OrderIso.apply_symm_apply]

include hθ hy1 hy0 in
/-- **The strong solution increases from `0`**: for a path `y` that increases from `0`, so does
the inverse map at `y`. -/
theorem clockMarkInverse_mem_mppIncreasing :
    clockMarkInverse θ ginv z₀ y ∈ mppIncreasing seqTime ∧
      seqTime 0 (clockMarkInverse θ ginv z₀ y) = 0 := by
  refine ⟨fun k => (clockMarkInverse_fst_increasing hθ z₀ hy1 hy0 (k + 1)).1 k k.lt_succ_self, ?_⟩
  rw [seqTime, clockMarkInverse_zero]

include hθ hy1 hy0 in
/-- On the strong solution, stopping before the point `n + 1` gives the recovered path. -/
theorem mppPrefixPath_clockMarkInverse (n : ℕ) :
    mppPrefixPath z₀ n (clockMarkInverse θ ginv z₀ y) = mppGaugeRecover θ ginv z₀ n y := by
  obtain ⟨h1, h2⟩ := clockMarkInverse_mem_mppIncreasing hθ z₀ hy1 hy0 (ginv := ginv)
  funext i
  rw [mppPrefixPath_apply]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, cutTime_eq h1 h2, mppGaugeRecover_eq_clockMarkInverse z₀ hi]
    rfl
  · rw [ite_eq_right hi, mppGaugeRecover_of_lt z₀ (not_le.1 hi)]

include hθ hy1 hy0 in
/-- **The right inverse: the strong solution.** If `g*` is a two-sided inverse of
the change of marks in the mark variable, then for every path `y` that increases from `0`, the
inverse map at `y` solves `clockMarkPath θ g x = y`. -/
theorem clockMarkPath_clockMarkInverse (hright : ∀ n x q, g n (x, (q.1, ginv n (x, q))) = q.2) :
    clockMarkPath θ g (clockMarkInverse θ ginv z₀ y) = y := by
  obtain ⟨h1, h2⟩ := clockMarkInverse_mem_mppIncreasing hθ z₀ hy1 hy0 (ginv := ginv)
  funext n
  rcases n with _ | n
  · have h0 : θ (clockMarkInverse θ ginv z₀ y) 0 = 0 := (θ _).map_bot
    simp only [clockMarkPath, show cutTime 0 (clockMarkInverse θ ginv z₀ y) = 0 by
      simp [cutTime], h0, markChange_zero, seqMark, clockMarkInverse_zero]
    exact Prod.ext hy0.symm rfl
  · have hc := clock_mppPrefixPath hθ z₀ n (clockMarkInverse θ ginv z₀ y)
    rw [mppPrefixPath_clockMarkInverse hθ z₀ hy1 hy0, cutTime_eq h1 h2] at hc
    have hhist : mppHist cutTime seqMark n (clockMarkInverse θ ginv z₀ y) =
        mppHist cutTime seqMark n (mppGaugeRecover θ ginv z₀ n y) := by
      rw [← mppPrefixPath_clockMarkInverse hθ z₀ hy1 hy0 n, mppHist_mppPrefixPath]
    refine Prod.ext ?_ ?_
    · change θ _ (cutTime (n + 1) _) = _
      rw [cutTime_eq h1 h2, ← hc]
      change θ _ (clockMarkInverse θ ginv z₀ y (n + 1)).1 = _
      rw [clockMarkInverse_succ_fst, OrderIso.apply_symm_apply]
    · change g n (mppHist cutTime seqMark n (clockMarkInverse θ ginv z₀ y),
        (cutTime (n + 1) (clockMarkInverse θ ginv z₀ y),
          seqMark (n + 1) (clockMarkInverse θ ginv z₀ y))) = _
      rw [hhist, cutTime_eq h1 h2]
      change g n (_, ((clockMarkInverse θ ginv z₀ y (n + 1)).1,
        (clockMarkInverse θ ginv z₀ y (n + 1)).2)) = _
      rw [clockMarkInverse_succ_fst]
      simp only [clockMarkInverse, mppGaugeRecover_succ_self]
      exact hright n _ (_, (y (n + 1)).2)

include hθ hy1 hy0 in
/-- **The absent points of the strong solution carry `z₀`**: if the absent points of `y` carry
`z₀` and `g*ₙ(x, ∞, z₀) = z₀`, so do those of the inverse map at `y`. -/
theorem seqMark_clockMarkInverse_of_cutTime_eq_top (hinvtop : ∀ n x, ginv n (x, (⊤, z₀)) = z₀)
    (hytop : ∀ n, cutTime (n + 1) y = ⊤ → seqMark (n + 1) y = z₀) (n : ℕ)
    (h : cutTime (n + 1) (clockMarkInverse θ ginv z₀ y) = ⊤) :
    seqMark (n + 1) (clockMarkInverse θ ginv z₀ y) = z₀ := by
  obtain ⟨h1, h2⟩ := clockMarkInverse_mem_mppIncreasing hθ z₀ hy1 hy0 (ginv := ginv)
  rw [cutTime_eq h1 h2, seqTime, clockMarkInverse_succ_fst] at h
  have hyt : (y (n + 1)).1 = ⊤ := by
    rw [← (θ (mppGaugeRecover θ ginv z₀ n y)).apply_symm_apply (y (n + 1)).1, h,
      OrderIso.map_top]
  have hym : (y (n + 1)).2 = z₀ := hytop n (by rw [cutTime_eq hy1 hy0]; exact hyt)
  change (mppGaugeRecover θ ginv z₀ (n + 1) y (n + 1)).2 = z₀
  rw [mppGaugeRecover_succ_self, hyt, hym, OrderIso.map_top]
  exact hinvtop n _

end RightInverse

/-! ### Laws of paths that increase from `0` -/

section Law

/-- **The laws of marked point processes started at `0`**: if the kernels put the next point
after the last one (or at `∞`) and the mark `z₀` at `∞`, then almost surely the points increase
from `0` and the absent points carry `z₀`. This covers the Poisson law and its Girsanov
transforms. -/
theorem ae_regular_mppLaw [MeasurableSingletonClass E]
    {G : ∀ n, ProbabilityTheory.Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
    [∀ n, ProbabilityTheory.IsMarkovKernel (G n)] {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 = 0) (z₀ : E)
    (hlt : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤)
    (hmark : ∀ n x, ∀ᵐ q ∂(G n x), q.1 = ⊤ → q.2 = z₀) :
    ∀ᵐ ω ∂(mppLaw G μ₀), (ω ∈ mppIncreasing seqTime ∧ seqTime 0 ω = 0) ∧
      ∀ n, cutTime (n + 1) ω = ⊤ → seqMark (n + 1) ω = z₀ := by
  have h0 : ∀ᵐ ω ∂(mppLaw G μ₀), seqTime 0 ω = 0 :=
    ae_of_ae_map (p := fun q : ℝ≥0∞ × E => q.1 = 0) (measurable_pi_apply 0).aemeasurable
      (by rwa [map_apply_zero_mppLaw (G := G)])
  filter_upwards [ae_mppLaw_lt_or_eq_top hlt, h0,
    ae_all_iff.2 fun n => ae_mppLaw_mark_eq z₀ hmark n] with ω h1 h2 h3
  refine ⟨⟨h1, h2⟩, fun n hn => h3 n ?_⟩
  rwa [cutTime_eq h1 h2] at hn

end Law

end ProbabilityTheory.MarkedPointProcess
