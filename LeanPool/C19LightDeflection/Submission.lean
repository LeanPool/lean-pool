/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.Persistence
public import LeanPool.C19LightDeflection.ObserverLensing
meta import LeanPoolLinters.Challenge

/-! # Finite transfer and criteria for persistence -/

challenge_pair

open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology LightDeflection.Dynamic
open LightDeflection

public theorem problem_behindTip :
    ∀ (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (_h : isolated A j) (_hj : 2 ≤ lateral j),
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let q := runHead a e A j s
      reading q 0 0 (lead j) sideways = 0 ∧ 0 < reading q 0 0 (lead j) forward ∧
      0 < emitted q j rise ∧ emitted q j skew < 0 ∧
      emitted q j skew = monitor a e A j sideways s :=
  _root_.LightDeflection.Dynamic.behindTip

public theorem problem_allSitesTest :
    ∀ (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) (b : ℤ)
    {D : Patch} {N : ℕ} (_cover : reach A N ⊆ D),
    let R := reach A N
    let q := packet a e A c s
    window q D N 0 sideways < 0 ↔
      adjusted q b R N - adjusted q b R 0 < accumulatedRest q b R N :=
  _root_.LightDeflection.Dynamic.allSitesTest

public theorem problem_noUniversalLimit :
    ∀ (j : CubicSite),
    ∃ q : History, Stage1.FreelyEvolves Wave.tick q ∧ (∀ n, q (n+3) = q n) ∧
      (∃ p : CubicSite, ∀ n i, (q n).chi i = 0 ∧ (i ≠ p → (q n).psi i = 0)) ∧
      (∀ n i d, current q n 0 i d = 0) ∧
      (∀ N, window q (screen j) N 0 sideways = 0) ∧
      ¬∃ z, Tendsto (changeSum q j) atTop (𝓝 z) :=
  _root_.LightDeflection.Dynamic.noUniversalLimit

public theorem problem_cannotReverseAlone :
    ∀ (a : Launch) (e : ℝ) {j : CubicSite}
    (_hj : 2 ≤ lateral j) (N : ℕ),
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      penalty a e j s N < -earlyTurn (along a e j s) j / 2 ∧
      (0 ≤ window (along a e j s) (screen j) (N+2) 0 sideways →
        (-earlyTurn (along a e j s) j)/2 < correction a e j s N) :=
  _root_.LightDeflection.Dynamic.cannotReverseAlone

public theorem problem_weakPassage :
    ∀ (a : Launch) (e : ℝ) {j : CubicSite} {C R : ℝ}
    (_hj : 2 ≤ lateral j)
    (_base : ∀ N, referenceTotal (along a e j 0) j N ≤ R)
    (_cost : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N, penalty a e j s N ≤ C*s^2)
    (_small : 2 * Real.sqrt (C*R) < margin a j),
    ∀ᶠ s : ℝ in 𝓝[>] 0, persistentSide (along a e j s) j :=
  _root_.LightDeflection.Dynamic.weakPassage

public theorem problem_observerBridge_closes :
    ∀ {mass impact : ℝ}, 0 < mass → 0 < impact →
    inferredBendingCoefficient = 4 ∧
      signedWeakDeflection mass impact = -4 * mass / impact ∧
      0 < inwardWeakDeflectionMagnitude mass impact :=
  _root_.LightDeflection.observerBridge_closes

public theorem problem_chiIndexSq_response : HasDerivAt chiIndexSq 4 0 :=
  _root_.LightDeflection.chiIndexSq_response

public theorem problem_radarRuler_response : HasDerivAt radarRulerSq 2 0 :=
  _root_.LightDeflection.radarRuler_response

public theorem problem_chiObserverMetric_null_iff :
    ∀ {x : ℝ}, 0 < x → ∀ (t u v w : ℝ),
    metricForm (chiObserverMetric x) t u v w = 0 ↔
      u^2 + v^2 + w^2 = x^2 * t^2 :=
  _root_.LightDeflection.chiObserverMetric_null_iff

public theorem problem_signedWeakDeflection_law :
    ∀ {mass impact : ℝ}, 0 < impact →
    signedWeakDeflection mass impact = -4 * mass / impact :=
  _root_.LightDeflection.signedWeakDeflection_law

public theorem problem_unchangedAction_no_einstein :
    ∀ {eta : ℝ}, eta < 0 →
    ¬ HasDerivAt (unchangedActionIndex eta) 4 0 :=
  _root_.LightDeflection.unchangedAction_no_einstein
