/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicLowerCut
public import LeanPool.LPPCommonDirection.Busemann.Process.ShiftCovariantCoalescingGeodesicSystem
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.EnvironmentLaw
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Coalescence
import LeanPool.LPPCommonDirection.Busemann.Geometry.HalfPlaneGeodesicOrder
import LeanPool.LPPCommonDirection.Busemann.Geometry.HalfPlaneGeodesicLocality
import LeanPool.LPPCommonDirection.Busemann.Geometry.CrossedGeodesicCoalescence
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicMeasurability
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentHalfPlaneCouplingErgodic
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentHalfPlaneCouplingSymmetry
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.ErgodicPositiveEventReturns
import Mathlib.MeasureTheory.Measure.Prod
import Lean.Elab.Tactic.Omega

/-! A generic measurable shift-covariant family of locally rightmost
geodesics has the same zero-root path after resampling below the horizontal
axis, almost surely under the horizontal half-plane coupling. -/

@[expose] public section
open MeasureTheory LPPDifferentiability Filter
namespace LPP.Busemann

private theorem horizontal_pair_shift_iterate (n : ℕ) (p : Environment × Environment) :
    let T : Environment × Environment → Environment × Environment :=
      fun p => (fun z => p.1 ((1, 0) + z), fun z => p.2 ((1, 0) + z))
    T^[n] p =
      (environmentTranslationEquiv ((n : ℤ), 0) p.1,
       environmentTranslationEquiv ((n : ℤ), 0) p.2) := by
  intro T
  induction n with
  | zero =>
      apply Prod.ext
      · funext z
        change p.1 z = p.1 ((0 : Lattice) + z)
        simp
      · funext z
        change p.2 z = p.2 ((0 : Lattice) + z)
        simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Prod.ext
      · funext z
        change p.1 (((n : ℤ), 0) + ((1, 0) + z)) =
          p.1 ((((n + 1 : ℕ) : ℤ), 0) + z)
        apply congrArg p.1
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> omega
      · funext z
        change p.2 (((n : ℤ), 0) + ((1, 0) + z)) =
          p.2 ((((n + 1 : ℕ) : ℤ), 0) + z)
        apply congrArg p.2
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> omega

/-- For a symmetric law, recurrent visits realize both strict orders of comparable rays
whenever the rays disagree on a set of positive measure. -/
theorem recurrent_opposite_orders
    (Q : Measure (Environment × Environment)) [IsFiniteMeasure Q]
    (T : Environment × Environment → Environment × Environment) (hErgodic : Ergodic T Q)
    (ray : Environment → Lattice → ℕ → Lattice)
    (hMeas : ∀ u, Measurable (fun ω => ray ω u))
    (hComparable : ∀ᵐ p ∂Q,
      pathSoutheastLE (ray p.1 (0, 0)) (ray p.2 (0, 0)) ∨
        pathSoutheastLE (ray p.2 (0, 0)) (ray p.1 (0, 0)))
    (hSwap : Q = Q.map Prod.swap)
    (hNotEqual : ¬ ∀ᵐ p ∂Q, ray p.1 (0, 0) = ray p.2 (0, 0)) :
    let A : Set (Environment × Environment) :=
      {p | pathSoutheastLE (ray p.1 (0, 0)) (ray p.2 (0, 0)) ∧
        ray p.1 (0, 0) ≠ ray p.2 (0, 0)}
    let A' : Set (Environment × Environment) :=
      {p | pathSoutheastLE (ray p.2 (0, 0)) (ray p.1 (0, 0)) ∧
        ray p.2 (0, 0) ≠ ray p.1 (0, 0)}
    (∀ᵐ p ∂Q, ∃ᶠ n in atTop, T^[n] p ∈ A) ∧
      (∀ᵐ p ∂Q, ∃ᶠ n in atTop, T^[n] p ∈ A') := by
  intro A A'
  -- Family measurability makes the two opposite strict comparisons measurable.
  have hRayMeas (u : Lattice) : Measurable (fun ω : Environment => ray ω u) :=
    hMeas u
  have hPairMeas : Measurable (fun p : Environment × Environment =>
      (ray p.1 (0, 0), ray p.2 (0, 0))) :=
    (hRayMeas (0, 0)).comp measurable_fst |>.prodMk
      ((hRayMeas (0, 0)).comp measurable_snd)
  have hEqMeas : MeasurableSet
      {p : Environment × Environment | ray p.1 (0, 0) = ray p.2 (0, 0)} := by
    have hf : Measurable (fun p : Environment × Environment => ray p.1 (0, 0)) :=
      (hRayMeas (0, 0)).comp measurable_fst
    have hg : Measurable (fun p : Environment × Environment => ray p.2 (0, 0)) :=
      (hRayMeas (0, 0)).comp measurable_snd
    exact measurableSet_eq_fun hf hg
  have hAMeas : MeasurableSet A :=
    (measurableSet_pathSoutheastLE.preimage hPairMeas).inter hEqMeas.compl
  have hA'Meas : MeasurableSet A' := by
    have hSwapPair : Measurable (fun p : Environment × Environment =>
        (ray p.2 (0, 0), ray p.1 (0, 0))) := hPairMeas.comp measurable_swap
    have hReverseEq : MeasurableSet
        {p : Environment × Environment | ray p.2 (0, 0) = ray p.1 (0, 0)} := by
      simpa only [eq_comm] using hEqMeas
    exact (measurableSet_pathSoutheastLE.preimage hSwapPair).inter hReverseEq.compl
  have hAeq : Q A = Q A' := by
    calc
      Q A = (Q.map Prod.swap) A := by rw [← hSwap]
      _ = Q A' := by
        rw [Measure.map_apply measurable_swap hAMeas]
        rfl
  have hAPos : 0 < Q A := by
    by_contra hNotPos
    have hZero : Q A = 0 := le_antisymm (le_of_not_gt hNotPos) zero_le
    have hZero' : Q A' = 0 := hAeq.symm.trans hZero
    have hAE_A : ∀ᵐ p ∂Q, p ∉ A := measure_eq_zero_iff_ae_notMem.mp hZero
    have hAE_A' : ∀ᵐ p ∂Q, p ∉ A' := measure_eq_zero_iff_ae_notMem.mp hZero'
    have hEqual : ∀ᵐ p ∂Q, ray p.1 (0, 0) = ray p.2 (0, 0) := by
      filter_upwards [hAE_A, hAE_A', hComparable] with p hna hna' hcomp
      rcases hcomp with h12 | h21
      · by_contra hne
        exact hna ⟨h12, hne⟩
      · by_contra hne
        exact hna' ⟨h21, Ne.symm hne⟩
    exact hNotEqual hEqual
  have hA'Pos : 0 < Q A' := hAeq ▸ hAPos
  -- Ergodic recurrence supplies a first visit and a later opposite visit.
  have hVisitA : ∀ᵐ p ∂Q, ∃ᶠ n in atTop, T^[n] p ∈ A :=
    ProbabilityBasics.ergodic_ae_frequently_iterate_mem Q hErgodic A hAMeas hAPos
  have hVisitA' : ∀ᵐ p ∂Q, ∃ᶠ n in atTop, T^[n] p ∈ A' :=
    ProbabilityBasics.ergodic_ae_frequently_iterate_mem Q hErgodic A' hA'Meas hA'Pos
  exact ⟨hVisitA, hVisitA'⟩

/-- Agreement on a set of lattice sites passes to the image measure of a measurable coupling. -/
theorem ae_agreement_of_map
    (input : Measure (Environment × Environment))
    {couple : Environment × Environment → Environment × Environment} (hm : Measurable couple)
    (keep : Lattice → Prop)
    (h : ∀ q z, keep z → (couple q).1 z = (couple q).2 z) :
    ∀ᵐ p ∂input.map couple, ∀ z, keep z → p.1 z = p.2 z := by
  have hmset : MeasurableSet
      {p : Environment × Environment | ∀ z, keep z → p.1 z = p.2 z} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro z
    exact MeasurableSet.iInter fun _ : keep z =>
      measurableSet_eq_fun ((measurable_environment_eval z).comp measurable_fst)
        ((measurable_environment_eval z).comp measurable_snd)
  exact (ae_map_iff hm.aemeasurable hmset).2 (Filter.Eventually.of_forall h)

/-- Pull an almost-sure property back along an identified pushforward measure. -/
theorem ae_of_mapped_environment {Q : Measure (Environment × Environment)}
    {P : Measure Environment} {f : Environment × Environment → Environment}
    (hf : Measurable f) (hmap : Q.map f = P) {R : Environment → Prop}
    (hae : ∀ᵐ ω ∂P, R ω) : ∀ᵐ p ∂Q, R (f p) := by
  apply ae_of_ae_map hf.aemeasurable
  rwa [hmap]

/-- The zero-root path of a shift-covariant coalescing geodesic system is
unchanged almost surely by independent resampling below the horizontal axis.
Strong Existence, `lm:pi-forward`, public source lines 985–999. -/
theorem IsShiftCovariantCoalescingGeodesicSystem.ae_eq_horizontal_halfPlane_resample
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Lattice → Environment → (ℕ → Lattice)}
    (hSystem : IsShiftCovariantCoalescingGeodesicSystem μ π) :
    ∀ᵐ p : Environment × Environment ∂
      (((environmentLaw μ).prod (environmentLaw μ)).map
        (fun q : Environment × Environment =>
          (q.1, fun z : Lattice => if 0 ≤ z.2 then q.1 z else q.2 z))),
      π 0 p.1 = π 0 p.2 := by
  classical
  unfold IsShiftCovariantCoalescingGeodesicSystem at hSystem
  obtain ⟨hMeas, hGeo, hShift, hCoal⟩ := hSystem
  let P : Measure Environment := environmentLaw μ
  let input : Measure (Environment × Environment) := P.prod P
  let C : Environment × Environment → Environment × Environment :=
    fun q => (q.1, fun z => if 0 ≤ z.2 then q.1 z else q.2 z)
  let Q : Measure (Environment × Environment) := input.map C
  let T : Environment × Environment → Environment × Environment :=
    fun p => (fun z => p.1 ((1, 0) + z), fun z => p.2 ((1, 0) + z))
  let ray (ω : Environment) (u : Lattice) : ℕ → Lattice := π u ω
  change ∀ᵐ p ∂Q, ray p.1 (0, 0) = ray p.2 (0, 0)
  -- Both correlated outputs have the original iid marginal law.
  have hC : Measurable C := by
    exact measurable_fst.prodMk measurable_horizontal_halfPlane_resample
  have hFirstMap : Q.map Prod.fst = P := by
    dsimp [Q, input]
    rw [Measure.map_map measurable_fst hC]
    change (P.prod P).map Prod.fst = P
    simp
  have hSecondMap : Q.map Prod.snd = P := by
    dsimp [Q, input]
    rw [Measure.map_map measurable_snd hC]
    change input.map
      (fun q : Environment × Environment =>
        fun z : Lattice => if 0 ≤ z.2 then q.1 z else q.2 z) = P
    exact environmentLaw_map_horizontal_halfPlane_resample μ
  -- Countability makes the supplied geodesic, shift, and coalescence facts
  -- simultaneous over all signed roots of one environment.
  have hGeoAll : ∀ᵐ ω ∂P, ∀ u : Lattice,
      IsLocallyRightmostGeodesic ω u (π u ω) := by
    exact ae_all_iff.mpr fun u => hGeo u
  have hShiftAll : ∀ᵐ ω ∂P, ∀ u : Lattice,
      π u ω = (fun n : ℕ => π 0 (environmentTranslationEquiv u ω) n + u) := by
    exact ae_all_iff.mpr fun u => hShift u
  have hCoalAll : ∀ᵐ ω ∂P, ∀ u v : Lattice,
      pathsCoalesce u v (π u ω) (π v ω) := by
    exact ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => hCoal u v
  have hFirstGeo := ae_of_mapped_environment measurable_fst hFirstMap hGeoAll
  have hSecondGeo := ae_of_mapped_environment measurable_snd hSecondMap hGeoAll
  have hFirstShift := ae_of_mapped_environment measurable_fst hFirstMap hShiftAll
  have hSecondShift := ae_of_mapped_environment measurable_snd hSecondMap hShiftAll
  have hFirstCoal := ae_of_mapped_environment measurable_fst hFirstMap hCoalAll
  have hSecondCoal := ae_of_mapped_environment measurable_snd hSecondMap hCoalAll
  have hUpperAE : ∀ᵐ p ∂Q, ∀ z : Lattice, 0 ≤ z.2 → p.1 z = p.2 z :=
    ae_agreement_of_map input hC (fun z => 0 ≤ z.2) (fun q z hz => by simp [C, hz])
  let A : Set (Environment × Environment) :=
    {p | pathSoutheastLE (ray p.1 (0, 0)) (ray p.2 (0, 0)) ∧
      ray p.1 (0, 0) ≠ ray p.2 (0, 0)}
  let A' : Set (Environment × Environment) :=
    {p | pathSoutheastLE (ray p.2 (0, 0)) (ray p.1 (0, 0)) ∧
      ray p.2 (0, 0) ≠ ray p.1 (0, 0)}
  have hComparable : ∀ᵐ p ∂Q,
      pathSoutheastLE (ray p.1 (0, 0)) (ray p.2 (0, 0)) ∨
        pathSoutheastLE (ray p.2 (0, 0)) (ray p.1 (0, 0)) := by
    filter_upwards [hFirstGeo, hSecondGeo, hUpperAE] with p hfirst hsecond hu
    exact pathSoutheastLE_total_of_nonnegative_height_agreement
      p.1 p.2 hu _ _ (hfirst (0, 0)) (hsecond (0, 0))
  -- Positive disagreement gives positive mass to both directions by exchangeability.
  have hSwap : Q = Q.map Prod.swap := by
    exact environmentLaw_horizontal_halfPlane_coupling_swap μ
  by_contra hNotEqual
  have hErgodic : Ergodic T Q := by
    exact ergodic_environmentLaw_horizontal_halfPlane_coupling μ
  obtain ⟨hVisitA, hVisitA'⟩ :=
    recurrent_opposite_orders Q T hErgodic ray hMeas hComparable hSwap hNotEqual
  have hIterate := horizontal_pair_shift_iterate
  -- The full marginal events and recurrence events have a common witness.
  have hEqual : ∀ᵐ p ∂Q, ray p.1 (0, 0) = ray p.2 (0, 0) := by
    filter_upwards [hFirstGeo, hSecondGeo, hFirstShift, hSecondShift,
      hFirstCoal, hSecondCoal, hVisitA, hVisitA', hUpperAE]
      with p hfirstGeo hsecondGeo hfirstShift hsecondShift
        hfirstCoal hsecondCoal hreturnsA hreturnsA' hu
    obtain ⟨k, _hk, hkA⟩ := (frequently_atTop'.1 hreturnsA) 0
    obtain ⟨ell, hkell, hellA⟩ := (frequently_atTop'.1 hreturnsA') (k + 1)
    have hkell' : k < ell := by omega
    let zk : Lattice := ((k : ℤ), 0)
    let zell : Lattice := ((ell : ℤ), 0)
    have hzkell : (k : ℤ) < (ell : ℤ) := by exact_mod_cast hkell'
    have hPathTranslateFirst (n m : ℕ) :
      ray ((T^[n] p).1) (0, 0) m + ((n : ℤ), 0) =
        ray p.1 ((n : ℤ), 0) m := by
      rw [hIterate n p]
      exact (congrFun (hfirstShift ((n : ℤ), 0)) m).symm
    have hPathTranslateSecond (n m : ℕ) :
      ray ((T^[n] p).2) (0, 0) m + ((n : ℤ), 0) =
        ray p.2 ((n : ℤ), 0) m := by
      rw [hIterate n p]
      exact (congrFun (hsecondShift ((n : ℤ), 0)) m).symm
    have hRootShiftFirst (n : ℕ) :
        ray ((T^[n] p).1) (0, 0) 0 = (0, 0) := by
      let z : Lattice := ((n : ℤ), 0)
      have hAtRoot := hPathTranslateFirst n 0
      have hGeoRoot : ray p.1 z 0 = z := by
        simpa [ray] using (hfirstGeo z).1
      rw [hGeoRoot] at hAtRoot
      have hCancel : ray ((T^[n] p).1) (0, 0) 0 + z = (0 : Lattice) + z := by
        simpa only [zero_add] using hAtRoot
      exact add_right_cancel hCancel
    have hRootShiftSecond (n : ℕ) :
        ray ((T^[n] p).2) (0, 0) 0 = (0, 0) := by
      let z : Lattice := ((n : ℤ), 0)
      have hAtRoot := hPathTranslateSecond n 0
      have hGeoRoot : ray p.2 z 0 = z := by
        simpa [ray] using (hsecondGeo z).1
      rw [hGeoRoot] at hAtRoot
      have hCancel : ray ((T^[n] p).2) (0, 0) 0 + z = (0 : Lattice) + z := by
        simpa only [zero_add] using hAtRoot
      exact add_right_cancel hCancel
    have hRootAtFirst (n : ℕ) :
        ray p.1 ((n : ℤ), 0) 0 = ((n : ℤ), 0) := by
      simpa [ray] using (hfirstGeo ((n : ℤ), 0)).1
    have hRootAtSecond (n : ℕ) :
        ray p.2 ((n : ℤ), 0) 0 = ((n : ℤ), 0) := by
      simpa [ray] using (hsecondGeo ((n : ℤ), 0)).1
    have hOrderTransport (n : ℕ)
      (h : pathSoutheastLE (ray (T^[n] p).1 (0, 0))
        (ray (T^[n] p).2 (0, 0))) :
      pathSoutheastLE (ray p.1 ((n : ℤ), 0))
        (ray p.2 ((n : ℤ), 0)) := by
      intro m r hlevel
      have hmr : m = r := by
        have hcast : (m : ℤ) = (r : ℤ) := by
          rw [hRootAtFirst n, hRootAtSecond n] at hlevel
          exact add_left_cancel hlevel
        exact_mod_cast hcast
      subst r
      have hshiftOrder := h m m (by
        simp only [hRootShiftFirst n, hRootShiftSecond n, zero_add])
      have htr1 := hPathTranslateFirst n m
      have htr2 := hPathTranslateSecond n m
      rcases hshiftOrder with ⟨hfst, hsnd⟩
      have hfst1 := congrArg Prod.fst htr1
      have hfst2 := congrArg Prod.fst htr2
      have hsnd1 := congrArg Prod.snd htr1
      have hsnd2 := congrArg Prod.snd htr2
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at hfst1 hfst2 hsnd1 hsnd2
      constructor <;> omega
    have hReverseOrderTransport (n : ℕ)
      (h : pathSoutheastLE (ray (T^[n] p).2 (0, 0))
        (ray (T^[n] p).1 (0, 0))) :
      pathSoutheastLE (ray p.2 ((n : ℤ), 0))
        (ray p.1 ((n : ℤ), 0)) := by
      intro m r hlevel
      have hmr : m = r := by
        have hcast : (m : ℤ) = (r : ℤ) := by
          rw [hRootAtSecond n, hRootAtFirst n] at hlevel
          exact add_left_cancel hlevel
        exact_mod_cast hcast
      subst r
      have hshiftOrder := h m m (by
        simp only [hRootShiftFirst n, hRootShiftSecond n, zero_add])
      have htr1 := hPathTranslateFirst n m
      have htr2 := hPathTranslateSecond n m
      rcases hshiftOrder with ⟨hfst, hsnd⟩
      have hfst1 := congrArg Prod.fst htr1
      have hfst2 := congrArg Prod.fst htr2
      have hsnd1 := congrArg Prod.snd htr1
      have hsnd2 := congrArg Prod.snd htr2
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at hfst1 hfst2 hsnd1 hsnd2
      constructor <;> omega
    have hDifferentTransport (n : ℕ)
      (h : ray (T^[n] p).1 (0, 0) ≠ ray (T^[n] p).2 (0, 0)) :
      ray p.1 ((n : ℤ), 0) ≠ ray p.2 ((n : ℤ), 0) := by
      intro heq
      apply h
      funext m
      have htr1 := hPathTranslateFirst n m
      have htr2 := hPathTranslateSecond n m
      rw [heq] at htr1
      exact add_right_cancel (htr1.trans htr2.symm)
    have hkOrder : pathSoutheastLE (ray p.1 zk) (ray p.2 zk) ∧
      ray p.1 zk ≠ ray p.2 zk := by
      exact ⟨hOrderTransport k hkA.1, hDifferentTransport k hkA.2⟩
    have hellOrder : pathSoutheastLE (ray p.2 zell) (ray p.1 zell) ∧
      ray p.2 zell ≠ ray p.1 zell := by
      exact ⟨hReverseOrderTransport ell hellA.1,
        (hDifferentTransport ell hellA.2.symm).symm⟩
  -- The full geodesic set transfers from the second output to the first.
    have hGeoFirst (u : Lattice) :
      IsLocallyRightmostGeodesic p.1 u (ray p.1 u) :=
      hfirstGeo u
    have hGeoSecond (u : Lattice) :
      IsLocallyRightmostGeodesic p.2 u (ray p.2 u) :=
      hsecondGeo u
    have hGeoTransferred (n : ℕ) :
      IsLocallyRightmostGeodesic p.1 ((n : ℤ), 0)
        (ray p.2 ((n : ℤ), 0)) := by
      have hSets := locallyRightmostGeodesic_set_eq_of_nonnegative_height_agreement
        p.1 p.2 hu (n : ℤ)
      exact hSets.symm.subset (hGeoSecond ((n : ℤ), 0))
  -- Opposite orders and the middle coalescence contradict outer coalescence.
    have hMiddle := hsecondCoal zk zell
    have hOuter := hfirstCoal zk zell
    have hNoOuter := no_outer_coalescence_of_crossed_locallyRightmost_rays
      p.1 (k : ℤ) (ell : ℤ) hzkell
      (ray p.1 zk) (ray p.2 zk) (ray p.2 zell) (ray p.1 zell)
      (hGeoFirst zk) (hGeoTransferred k) (hGeoTransferred ell)
      (hGeoFirst zell) hkOrder hellOrder hMiddle
    exact False.elim (hNoOuter hOuter)
  exact hNotEqual hEqual

/-- A measurable shift-covariant coalescing family of locally rightmost
geodesics has the same zero-root path after independent resampling below the
horizontal axis. Public Strong Existence, lines 985–999. -/
theorem ae_geodesic_family_eq_horizontal_halfPlane_resample
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (π : Lattice → Environment → (ℕ → Lattice))
    (hMeas : ∀ u : Lattice, Measurable (π u))
    (hGeo : ∀ u : Lattice, ∀ᵐ ω ∂environmentLaw μ,
      IsLocallyRightmostGeodesic ω u (π u ω))
    (hShift : ∀ u : Lattice, ∀ᵐ ω ∂environmentLaw μ,
      π u ω = (fun n : ℕ => π 0 (environmentTranslationEquiv u ω) n + u))
    (hCoal : ∀ u v : Lattice, ∀ᵐ ω ∂environmentLaw μ,
      pathsCoalesce u v (π u ω) (π v ω)) :
    ∀ᵐ p : Environment × Environment ∂
      (((environmentLaw μ).prod (environmentLaw μ)).map
        (fun q : Environment × Environment =>
          (q.1, fun z : Lattice => if 0 ≤ z.2 then q.1 z else q.2 z))),
      π 0 p.1 = π 0 p.2 :=
  IsShiftCovariantCoalescingGeodesicSystem.ae_eq_horizontal_halfPlane_resample
    (μ := μ) (π := π) ⟨hMeas, hGeo, hShift, hCoal⟩

end LPP.Busemann
