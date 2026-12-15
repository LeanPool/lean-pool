/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicLowerCut
public import LeanPool.LPPCommonDirection.Busemann.Process.ShiftCovariantCoalescingGeodesicSystem
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.EnvironmentLaw
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Coalescence
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicConeLocality
import LeanPool.LPPCommonDirection.Busemann.Geometry.CrossedGeodesicCoalescenceAtRoots
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicOrder
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicMeasurability
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentVerticalHalfPlaneCoupling
import LeanPool.LPPCommonDirection.Busemann.Process.GeodesicFamilyHorizontalResampling
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

/-! A coalescing family of original-space rays survives vertical half-plane resampling. -/

@[expose] public section
open MeasureTheory LPPDifferentiability Filter

namespace LPP.Busemann

private theorem vertical_pair_shift_iterate (n : ℕ) (p : Environment × Environment) :
    let T : Environment × Environment → Environment × Environment :=
      fun p => (fun z => p.1 ((0, 1) + z), fun z => p.2 ((0, 1) + z))
    T^[n] p =
      (environmentTranslationEquiv ((0 : ℤ), (n : ℤ)) p.1,
       environmentTranslationEquiv ((0 : ℤ), (n : ℤ)) p.2) := by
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
        change p.1 (((0 : ℤ), (n : ℤ)) + (((0 : ℤ), (1 : ℤ)) + z)) =
          p.1 (((0 : ℤ), ((n + 1 : ℕ) : ℤ)) + z)
        apply congrArg p.1
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> omega
      · funext z
        change p.2 (((0 : ℤ), (n : ℤ)) + (((0 : ℤ), (1 : ℤ)) + z)) =
          p.2 (((0 : ℤ), ((n + 1 : ℕ) : ℤ)) + z)
        apply congrArg p.2
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> omega

/-- The zero-root path of a shift-covariant coalescing geodesic system is
unchanged almost surely by independent resampling left of the vertical axis.
Strong Existence, `lm:pi-forward`, public source lines 985–999. -/
theorem IsShiftCovariantCoalescingGeodesicSystem.ae_eq_vertical_halfPlane_resample
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Lattice → Environment → (ℕ → Lattice)}
    (hSystem : IsShiftCovariantCoalescingGeodesicSystem μ π) :
    ∀ᵐ p : Environment × Environment ∂
      (((environmentLaw μ).prod (environmentLaw μ)).map
        (fun q : Environment × Environment =>
          (q.1, fun z : Lattice => if 0 ≤ z.1 then q.1 z else q.2 z))),
      π 0 p.1 = π 0 p.2 := by
  classical
  unfold IsShiftCovariantCoalescingGeodesicSystem at hSystem
  obtain ⟨hMeas, hGeo, hShift, hCoal⟩ := hSystem
  let P : Measure Environment := environmentLaw μ
  let input : Measure (Environment × Environment) := P.prod P
  let C : Environment × Environment → Environment × Environment :=
    fun q => (q.1, fun z => if 0 ≤ z.1 then q.1 z else q.2 z)
  let Q : Measure (Environment × Environment) := input.map C
  let T : Environment × Environment → Environment × Environment :=
    fun p =>
      (fun z => p.1 (((0 : ℤ), (1 : ℤ)) + z),
       fun z => p.2 (((0 : ℤ), (1 : ℤ)) + z))
  let ray (ω : Environment) (u : Lattice) : ℕ → Lattice := π u ω
  change ∀ᵐ p ∂Q, ray p.1 (0, 0) = ray p.2 (0, 0)
  -- Both correlated outputs have the original iid marginal law.
  have hC : Measurable C := by
    exact measurable_fst.prodMk measurable_vertical_halfPlane_resample
  have hFirstMap : Q.map Prod.fst = P := by
    dsimp [Q, input]
    rw [Measure.map_map measurable_fst hC]
    change (P.prod P).map Prod.fst = P
    simp
  have hSecondMap : Q.map Prod.snd = P := by
    change ((P.prod P).map C).map Prod.snd = P
    exact environmentLaw_vertical_halfPlane_coupling_snd μ
  -- The original assumptions hold simultaneously at all signed roots.
  have hOriginal : ∀ᵐ ω ∂P,
      (∀ u : Lattice, IsLocallyRightmostGeodesic ω u (ray ω u)) ∧
      (∀ u v : Lattice, pathsCoalesce u v (ray ω u) (ray ω v)) ∧
      (∀ u : Lattice,
        ray ω u = (fun n : ℕ => ray (environmentTranslationEquiv u ω) 0 n + u)) := by
    have hGeoAll : ∀ᵐ ω ∂P, ∀ u : Lattice,
        IsLocallyRightmostGeodesic ω u (ray ω u) :=
      ae_all_iff.mpr (fun u => hGeo u)
    have hCoalAll : ∀ᵐ ω ∂P, ∀ u v : Lattice,
        pathsCoalesce u v (ray ω u) (ray ω v) :=
      ae_all_iff.mpr (fun u => ae_all_iff.mpr (fun v => hCoal u v))
    have hShiftAll : ∀ᵐ ω ∂P, ∀ u : Lattice,
        ray ω u = (fun n : ℕ => ray (environmentTranslationEquiv u ω) 0 n + u) :=
      ae_all_iff.mpr (fun u => hShift u)
    filter_upwards [hGeoAll, hCoalAll, hShiftAll] with ω hg hc hs
    exact ⟨hg, hc, hs⟩
  have hFirstOriginal := ae_of_mapped_environment measurable_fst hFirstMap hOriginal
  have hSecondOriginal := ae_of_mapped_environment measurable_snd hSecondMap hOriginal
  -- The two outputs agree at every site in the retained vertical half-plane.
  have hUpperAE : ∀ᵐ p ∂Q, ∀ z : Lattice, 0 ≤ z.1 → p.1 z = p.2 z :=
    ae_agreement_of_map input hC (fun z => 0 ≤ z.1) (fun q z hz => by simp [C, hz])
  let A : Set (Environment × Environment) :=
    {p | pathSoutheastLE (ray p.1 (0, 0)) (ray p.2 (0, 0)) ∧
      ray p.1 (0, 0) ≠ ray p.2 (0, 0)}
  let A' : Set (Environment × Environment) :=
    {p | pathSoutheastLE (ray p.2 (0, 0)) (ray p.1 (0, 0)) ∧
      ray p.2 (0, 0) ≠ ray p.1 (0, 0)}
  have hComparable : ∀ᵐ p ∂Q,
      pathSoutheastLE (ray p.1 (0, 0)) (ray p.2 (0, 0)) ∨
        pathSoutheastLE (ray p.2 (0, 0)) (ray p.1 (0, 0)) := by
    filter_upwards [hFirstOriginal, hSecondOriginal, hUpperAE] with p hfirst hsecond hu
    have hgeo1 := hfirst.1 (0, 0)
    have hgeo2 := hsecond.1 (0, 0)
    have hAgreement : Set.EqOn p.1 p.2 (Set.Ici (0, 0)) := by
      intro z hz
      exact hu z hz.1
    have hSets := locallyRightmostGeodesic_set_eq_of_eqOn_Ici
      p.1 p.2 (0, 0) hAgreement
    have hgeo2' : IsLocallyRightmostGeodesic p.1 (0, 0) (ray p.2 (0, 0)) :=
      hSets.symm.subset hgeo2
    exact pathSoutheastLE_total_of_isLocallyRightmostGeodesic
      p.1 (0, 0) (ray p.1 (0, 0)) (ray p.2 (0, 0)) hgeo1 hgeo2'
  have hSwap : Q = Q.map Prod.swap :=
    environmentLaw_vertical_halfPlane_coupling_swap μ
  by_contra hNotEqual
  have hErgodic : Ergodic T Q := ergodic_environmentLaw_vertical_halfPlane_coupling μ
  obtain ⟨hVisitA, hVisitA'⟩ :=
    recurrent_opposite_orders Q T hErgodic ray hMeas hComparable hSwap hNotEqual
  have hIterate := vertical_pair_shift_iterate
  -- Recurrence and coalescence yield incompatible orders at two signed roots.
  have hEqual : ∀ᵐ p ∂Q, ray p.1 (0, 0) = ray p.2 (0, 0) := by
    filter_upwards [hFirstOriginal, hSecondOriginal, hVisitA, hVisitA', hUpperAE]
      with p hfirst hsecond hreturnsA hreturnsA' hu
    obtain ⟨k, _hk, hkA⟩ := (frequently_atTop'.1 hreturnsA) 0
    obtain ⟨ell, _hkell, hellA⟩ := (frequently_atTop'.1 hreturnsA') (k + 1)
    let zk : Lattice := ((0 : ℤ), (k : ℤ))
    let zell : Lattice := ((0 : ℤ), (ell : ℤ))
    -- The supplied shift law translates zero-root rays to signed roots.
    have hPathTranslateFirst (n m : ℕ) :
        ray ((T^[n] p).1) (0, 0) m + ((0 : ℤ), (n : ℤ)) =
          ray p.1 ((0 : ℤ), (n : ℤ)) m := by
      rw [hIterate n p]
      exact (congrFun (hfirst.2.2 ((0 : ℤ), (n : ℤ))) m).symm
    have hPathTranslateSecond (n m : ℕ) :
        ray ((T^[n] p).2) (0, 0) m + ((0 : ℤ), (n : ℤ)) =
          ray p.2 ((0 : ℤ), (n : ℤ)) m := by
      rw [hIterate n p]
      exact (congrFun (hsecond.2.2 ((0 : ℤ), (n : ℤ))) m).symm
    have hShiftRootFirst (n : ℕ) :
        ray ((T^[n] p).1) (0, 0) 0 = (0, 0) := by
      have ht := hPathTranslateFirst n 0
      rw [(hfirst.1 ((0 : ℤ), (n : ℤ))).1] at ht
      have ht' : ray ((T^[n] p).1) (0, 0) 0 + ((0 : ℤ), (n : ℤ)) =
          (0 : Lattice) + ((0 : ℤ), (n : ℤ)) := by
        simpa only [zero_add] using ht
      exact add_right_cancel ht'
    have hShiftRootSecond (n : ℕ) :
        ray ((T^[n] p).2) (0, 0) 0 = (0, 0) := by
      have ht := hPathTranslateSecond n 0
      rw [(hsecond.1 ((0 : ℤ), (n : ℤ))).1] at ht
      have ht' : ray ((T^[n] p).2) (0, 0) 0 + ((0 : ℤ), (n : ℤ)) =
          (0 : Lattice) + ((0 : ℤ), (n : ℤ)) := by
        simpa only [zero_add] using ht
      exact add_right_cancel ht'
    have hOrderTransport (n : ℕ)
        (h : pathSoutheastLE (ray (T^[n] p).1 (0, 0))
          (ray (T^[n] p).2 (0, 0))) :
        pathSoutheastLE (ray p.1 ((0 : ℤ), (n : ℤ)))
          (ray p.2 ((0 : ℤ), (n : ℤ))) := by
      intro m r hlevel
      have hmr : m = r := by
        have hcast : (m : ℤ) = (r : ℤ) := by
          have hroot1 := (hfirst.1 ((0 : ℤ), (n : ℤ))).1
          have hroot2 := (hsecond.1 ((0 : ℤ), (n : ℤ))).1
          rw [hroot1, hroot2] at hlevel
          simpa using hlevel
        exact_mod_cast hcast
      subst r
      have hshiftOrder := h m m (by
        rw [hShiftRootFirst n, hShiftRootSecond n])
      have htr1 := hPathTranslateFirst n m
      have htr2 := hPathTranslateSecond n m
      rcases hshiftOrder with ⟨hfst, hsnd⟩
      have hfst1 := congrArg Prod.fst htr1
      have hfst2 := congrArg Prod.fst htr2
      have hsnd1 := congrArg Prod.snd htr1
      have hsnd2 := congrArg Prod.snd htr2
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
        at hfst1 hfst2 hsnd1 hsnd2
      constructor <;> omega
    have hReverseOrderTransport (n : ℕ)
        (h : pathSoutheastLE (ray (T^[n] p).2 (0, 0))
          (ray (T^[n] p).1 (0, 0))) :
        pathSoutheastLE (ray p.2 ((0 : ℤ), (n : ℤ)))
          (ray p.1 ((0 : ℤ), (n : ℤ))) := by
      intro m r hlevel
      have hmr : m = r := by
        have hcast : (m : ℤ) = (r : ℤ) := by
          have hroot1 := (hfirst.1 ((0 : ℤ), (n : ℤ))).1
          have hroot2 := (hsecond.1 ((0 : ℤ), (n : ℤ))).1
          rw [hroot1, hroot2] at hlevel
          simpa using hlevel
        exact_mod_cast hcast
      subst r
      have hshiftOrder := h m m (by
        rw [hShiftRootSecond n, hShiftRootFirst n])
      have htr1 := hPathTranslateFirst n m
      have htr2 := hPathTranslateSecond n m
      rcases hshiftOrder with ⟨hfst, hsnd⟩
      have hfst1 := congrArg Prod.fst htr1
      have hfst2 := congrArg Prod.fst htr2
      have hsnd1 := congrArg Prod.snd htr1
      have hsnd2 := congrArg Prod.snd htr2
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
        at hfst1 hfst2 hsnd1 hsnd2
      constructor <;> omega
    have hDifferentTransport (n : ℕ)
        (h : ray (T^[n] p).1 (0, 0) ≠ ray (T^[n] p).2 (0, 0)) :
        ray p.1 ((0 : ℤ), (n : ℤ)) ≠ ray p.2 ((0 : ℤ), (n : ℤ)) := by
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
    -- The vertical cone transfers the second output's actual rays into the first.
    have hGeoFirst (u : Lattice) :
        IsLocallyRightmostGeodesic p.1 u (ray p.1 u) :=
      hfirst.1 u
    have hGeoSecond (u : Lattice) :
        IsLocallyRightmostGeodesic p.2 u (ray p.2 u) :=
      hsecond.1 u
    have hGeoTransferred (n : ℕ) :
        IsLocallyRightmostGeodesic p.1 ((0 : ℤ), (n : ℤ))
          (ray p.2 ((0 : ℤ), (n : ℤ))) := by
      have hAgreement :
          Set.EqOn p.1 p.2 (Set.Ici ((0 : ℤ), (n : ℤ))) := by
        intro z hz
        exact hu z hz.1
      have hSets := locallyRightmostGeodesic_set_eq_of_eqOn_Ici
        p.1 p.2 ((0 : ℤ), (n : ℤ)) hAgreement
      exact hSets.symm.subset (hGeoSecond ((0 : ℤ), (n : ℤ)))
    -- Opposite orders and the middle coalescence contradict outer coalescence.
    have hMiddle := hsecond.2.1 zk zell
    have hOuter := hfirst.2.1 zk zell
    have hNoOuter := no_outer_coalescence_of_crossed_locallyRightmost_rays_at_roots
      p.1 zk zell
      (ray p.1 zk) (ray p.2 zk) (ray p.2 zell) (ray p.1 zell)
      (hGeoFirst zk) (hGeoTransferred k) (hGeoTransferred ell)
      (hGeoFirst zell) hkOrder hellOrder hMiddle
    exact False.elim (hNoOuter hOuter)
  exact hNotEqual hEqual

/-- A measurable shift-covariant coalescing family of locally rightmost
geodesics has the same zero-root path after independent resampling left of the
vertical axis, almost surely under the vertical half-plane coupling.
Public Strong Existence, lm:pi-forward, lines 985–999. -/
theorem ae_geodesic_family_eq_vertical_halfPlane_resample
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
          (q.1, fun z : Lattice => if 0 ≤ z.1 then q.1 z else q.2 z))),
      π 0 p.1 = π 0 p.2 :=
  IsShiftCovariantCoalescingGeodesicSystem.ae_eq_vertical_halfPlane_resample
    (μ := μ) (π := π) ⟨hMeas, hGeo, hShift, hCoal⟩

end LPP.Busemann
