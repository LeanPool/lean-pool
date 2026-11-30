/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-!
# Local exclusion of finite return cycles

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, the final sentence
of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_LocalReturnCycles`.

This is the scalar order argument in the source's passage from hyperbolic first-return
fixed points to isolated periodic orbits. The geometric capture of nearby periodic
orbits remains the separate `G14C_PeriodicTubeCapture` obligation. The map is defined
on the real line but only constrained on an open set; a finite return chain records
its own domain membership, without requiring an invariant interval.
-/

@[expose] public section

namespace Hilbert16

/-- Near a fixed point with positive derivative different from one, a `C¹` real map
is strictly increasing, has no other fixed point, and has no nonconstant finite closed
return chain whose entries all remain in the selected interval.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280,
the final assertion of `thm:host`; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_LocalReturnCycles`. The following proof expands the scalar step
omitted by the source; it does not assert any geometric orbit-capture property.

`V` is an arbitrary open set, and all derivatives are ordinary ambient derivatives.
The closed interval of radius `r` lies in `V`. Strict increase and uniqueness of the
fixed point are asserted on its open interior. The chain is a total sequence, but
membership is required only for indices `k ≤ m`, and the return equation only for
`k < m`. The final equality includes both endpoints. Its length must be positive.

Proof, following the six steps of the DAG node:

1. Write `p = deriv P a`. Since `p > 0` and `p ≠ 1`, the number
   `ε = min p |p - 1| / 2` is positive, at most `p / 2`, and at most `|p - 1| / 2`.
   `ContDiffOn.continuousOn` gives continuity of `P` on `V`.
   `ContDiffOn.continuousOn_deriv_of_isOpen` gives continuity of `deriv P` on `V`.
   Apply `Metric.continuousWithinAt_iff` at `a ∈ V` with tolerance `ε` to obtain
   `δ₁ > 0` such that `x ∈ V` and `|x - a| < δ₁` imply `|deriv P x - p| < ε`.

2. Openness gives `δ₀ > 0` with `Metric.ball a δ₀ ⊆ V`. Set
   `r = min δ₀ δ₁ / 2`, `K = [a-r,a+r]`, and `J = (a-r,a+r)`. Then `r > 0`,
   `r < δ₀`, and `r < δ₁`. Every `x ∈ K` satisfies `|x - a| ≤ r`, so it lies
   in `V` and satisfies the derivative estimate of step 1. Consequently
   `deriv P x > p - ε ≥ p / 2 > 0`. If `p > 1`, then
   `deriv P x - 1 > (p - 1) - ε ≥ (p - 1) / 2 > 0`. If `p < 1`, then
   `deriv P x - 1 < (p - 1) + ε ≤ (p - 1) / 2 < 0`. These estimates hold on
   the whole closed interval, including its endpoints. Also `a ∈ J ⊆ K ⊆ V`.

3. Restrict continuity of `P` to the convex interval `K`. The derivative is positive
   throughout `K`, hence on its interior. `strictMonoOn_of_deriv_pos` gives strict
   increase of `P` on `K`; restricting to `J` proves the required monotonicity.

4. Put `g x = P x - x`. It is continuous on `K`. For `x ∈ K`, the positivity of
   `deriv P x` implies differentiability of `P` at `x`, by
   `differentiableAt_of_deriv_ne_zero`. The identity has derivative one, as follows
   from `hasDerivAt_const_mul` with coefficient one. Thus `deriv_fun_sub` gives
   `deriv g x = deriv P x - 1`, with both differentiability premises supplied.
   According to the two sign cases of step 2, `strictMonoOn_of_deriv_pos` or
   `strictAntiOn_of_deriv_neg` makes `g` strictly monotone or strictly antitone on
   `K`, so it is injective there. Since `P a = a`, we have `g a = 0`. Therefore
   any `y ∈ J` with `P y = y` satisfies `g y = g a` and hence `y = a`.
   The converse follows from the given fixed-point equation.

5. Fix a positive length `m` and a closed chain `x` as in the conclusion. Both
   `x 0` and `x 1` lie in `J`. If `x 0 < x 1`, prove `x k < x (k+1)` for
   all `k < m` by induction. For the induction step `k+1 < m`, strict increase
   of `P` applied to the two entries in `J` gives `P (x k) < P (x (k+1))`.
   The transition equations at `k` and `k+1` give `x (k+1) < x (k+2)`.
   Chaining these inequalities gives `x 0 < x m`, contradicting closure. If
   `x 1 < x 0`, the reversed inequalities give `x m < x 0`, also impossible.
   Thus `x 1 = x 0`. When `m = 1`, the initial strict inequality already
   contradicts closure; no transition at index `m` is ever used.

6. The transition at zero and step 5 yield `P (x 0) = x 0`. By membership in
   `J` and step 4, `x 0 = a`. Induct on `k ≤ m`: when `k+1 ≤ m`, the transition
   at `k < m` gives `x (k+1) = P (x k) = P a = a`. This proves the final
   conclusion for every entry through `m` and completes the construction of `r`.

Edge cases: `P x = x / 2` and `P x = 2 * x` at `a = 0` cover the attracting
and repelling cases. The latter need not preserve a bounded interval about zero.
The map `P x = -x` has arbitrarily small two-cycles and fails the positivity
hypothesis; `P x = x` fails the derivative-unequal-to-one hypothesis. Allowing
`m = 0` would impose no transition equation and would make the conclusion false.
Disconnected `V`, arbitrary real `a`, and repeated traversals of a chain are allowed.
-/
theorem localReturnCycles
    (V : Set ℝ) (hV_open : IsOpen V) (a : ℝ) (ha : a ∈ V)
    (P : ℝ → ℝ) (hP : ContDiffOn ℝ 1 P V)
    (hfixed : P a = a) (hderiv_pos : 0 < deriv P a) (hderiv_ne : deriv P a ≠ 1) :
    ∃ r : ℝ, 0 < r ∧
      Set.Icc (a - r) (a + r) ⊆ V ∧
      StrictMonoOn P (Set.Ioo (a - r) (a + r)) ∧
      (∀ y ∈ Set.Ioo (a - r) (a + r), P y = y ↔ y = a) ∧
      (∀ (m : ℕ) (x : ℕ → ℝ), 0 < m →
        (∀ k ≤ m, x k ∈ Set.Ioo (a - r) (a + r)) →
        x m = x 0 →
        (∀ k < m, x (k + 1) = P (x k)) →
        ∀ k ≤ m, x k = a) := by
  let ε : ℝ := min (deriv P a) |deriv P a - 1| / 2
  have hε : 0 < ε :=
    half_pos (lt_min hderiv_pos (abs_pos.mpr (sub_ne_zero.mpr hderiv_ne)))
  have hεp : ε ≤ deriv P a / 2 := by
    dsimp [ε]
    linarith [min_le_left (deriv P a) |deriv P a - 1|]
  have hεone : ε ≤ |deriv P a - 1| / 2 := by
    dsimp [ε]
    linarith [min_le_right (deriv P a) |deriv P a - 1|]
  obtain ⟨δ₁, hδ₁, hcontrol⟩ := Metric.continuousWithinAt_iff.mp
    ((hP.continuousOn_deriv_of_isOpen hV_open le_rfl) a ha) ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hV_open a ha
  let r : ℝ := min δ₀ δ₁ / 2
  have hr : 0 < r := half_pos (lt_min hδ₀ hδ₁)
  have hr₀ : r < δ₀ :=
    (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_left _ _)
  have hr₁ : r < δ₁ :=
    (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_right _ _)
  have hnear (y : ℝ) (hy : y ∈ Set.Icc (a - r) (a + r)) : |y - a| ≤ r :=
    abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub : Set.Icc (a - r) (a + r) ⊆ V := by
    intro y hy
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq] using (hnear y hy).trans_lt hr₀
  have hmargin (y : ℝ) (hy : y ∈ Set.Icc (a - r) (a + r)) :
      |deriv P y - deriv P a| < ε := by
    have hd : dist y a < δ₁ := by
      simpa only [Real.dist_eq] using (hnear y hy).trans_lt hr₁
    simpa only [Real.dist_eq] using hcontrol (hsub hy) hd
  have hpos (y : ℝ) (hy : y ∈ Set.Icc (a - r) (a + r)) : 0 < deriv P y := by
    have hh := (abs_lt.mp (hmargin y hy)).1
    linarith
  have hcont : ContinuousOn P (Set.Icc (a - r) (a + r)) := hP.continuousOn.mono hsub
  have hmono : StrictMonoOn P (Set.Icc (a - r) (a + r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
      (fun y hy ↦ hpos y (interior_subset hy))
  have hmonoJ : StrictMonoOn P (Set.Ioo (a - r) (a + r)) :=
    hmono.mono Set.Ioo_subset_Icc_self
  have hid (y : ℝ) : HasDerivAt (fun z : ℝ ↦ z) 1 y := by
    simpa only [one_mul] using (hasDerivAt_const_mul (x := y) (1 : ℝ))
  have hdiff (y : ℝ) (hy : y ∈ Set.Icc (a - r) (a + r)) :
      deriv (fun z ↦ P z - z) y = deriv P y - 1 := by
    rw [deriv_fun_sub (differentiableAt_of_deriv_ne_zero (hpos y hy).ne')
      (hid y).differentiableAt, (hid y).deriv]
  have hgcont : ContinuousOn (fun y ↦ P y - y) (Set.Icc (a - r) (a + r)) :=
    hcont.sub continuousOn_id
  have hginj : Set.InjOn (fun y ↦ P y - y) (Set.Icc (a - r) (a + r)) := by
    rcases lt_or_gt_of_ne hderiv_ne with hlt | hgt
    · apply (strictAntiOn_of_deriv_neg (convex_Icc _ _) hgcont ?_).injOn
      intro y hy
      have hyK := interior_subset hy
      rw [hdiff y hyK]
      have hh := (abs_lt.mp (hmargin y hyK)).2
      have he := hεone
      rw [abs_of_neg (sub_neg.mpr hlt)] at he
      linarith
    · apply (strictMonoOn_of_deriv_pos (convex_Icc _ _) hgcont ?_).injOn
      intro y hy
      have hyK := interior_subset hy
      rw [hdiff y hyK]
      have hh := (abs_lt.mp (hmargin y hyK)).1
      have he := hεone
      rw [abs_of_pos (sub_pos.mpr hgt)] at he
      linarith
  have haK : a ∈ Set.Icc (a - r) (a + r) := ⟨by linarith, by linarith⟩
  have huniq (y : ℝ) (hy : y ∈ Set.Ioo (a - r) (a + r)) : P y = y ↔ y = a := by
    constructor
    · intro hfix
      apply hginj (Set.Ioo_subset_Icc_self hy) haK
      simp only [hfix, hfixed, sub_self]
    · rintro rfl
      exact hfixed
  refine ⟨r, hr, hsub, hmonoJ, huniq, ?_⟩
  intro m x hm hx hclosed hstep
  have hfirst : x 1 = x 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hdown | hup
    · have hdec : ∀ k, k < m → x (k + 1) < x k := by
        intro k
        induction k with
        | zero =>
          intro _
          exact hdown
        | succ k ih =>
          intro hk
          have hk' : k < m := by omega
          have hh := hmonoJ (hx (k + 1) (by omega)) (hx k (by omega)) (ih hk')
          rw [← hstep (k + 1) hk, ← hstep k hk'] at hh
          exact hh
      have hbound : ∀ k, k ≤ m → x k ≤ x 0 := by
        intro k
        induction k with
        | zero => exact fun _ ↦ le_rfl
        | succ k ih =>
          intro hk
          exact (hdec k (by omega)).le.trans (ih (by omega))
      have hlast := hdec (m - 1) (by omega)
      have hindex : m - 1 + 1 = m := by omega
      rw [hindex] at hlast
      have hh := hlast.trans_le (hbound (m - 1) (by omega))
      rw [hclosed] at hh
      exact (lt_irrefl _ hh)
    · have hinc : ∀ k, k < m → x k < x (k + 1) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact hup
        | succ k ih =>
          intro hk
          have hk' : k < m := by omega
          have hh := hmonoJ (hx k (by omega)) (hx (k + 1) (by omega)) (ih hk')
          rw [← hstep k hk', ← hstep (k + 1) hk] at hh
          exact hh
      have hbound : ∀ k, k ≤ m → x 0 ≤ x k := by
        intro k
        induction k with
        | zero => exact fun _ ↦ le_rfl
        | succ k ih =>
          intro hk
          exact (ih (by omega)).trans (hinc k (by omega)).le
      have hlast := hinc (m - 1) (by omega)
      have hindex : m - 1 + 1 = m := by omega
      rw [hindex] at hlast
      have hh := (hbound (m - 1) (by omega)).trans_lt hlast
      rw [hclosed] at hh
      exact (lt_irrefl _ hh)
  have hxzero : x 0 = a := (huniq (x 0) (hx 0 (by omega))).mp
    ((hstep 0 hm).symm.trans hfirst)
  intro k
  induction k with
  | zero => exact fun _ ↦ hxzero
  | succ k ih =>
    intro hk
    rw [hstep k (by omega), ih (by omega), hfixed]

end Hilbert16
