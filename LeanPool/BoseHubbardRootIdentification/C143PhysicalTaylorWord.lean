/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143WordTaylor
public import LeanPool.BoseHubbardRootIdentification.C143CappedTaylor
public import LeanPool.BoseHubbardRootIdentification.C143PhysicalHistory
public import LeanPool.BoseHubbardRootIdentification.C143MarkedCutoffTransfer
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-! Taylor comparison for the actual driven and fixed-cap chronological histories. -/

@[expose] public section

open Asymptotics Filter Finset Set
open scoped BigOperators Topology Nat

noncomputable section
namespace AbPhLean.C143PhysicalHistory

open C143ActualPermittedAdjointWords C143UncappedLadderCore C143OccupationHilbert
open C143DrivenDomain C143WordTaylor C143MarkedCutoffTransfer

variable {V : Type*} [Fintype V]

/-- One normalized Taylor coefficient before embedding in the occupation Hilbert space. -/
def activeCoefficient (G : SimpleGraph (Option V)) (J U : ℝ) (β : ℂ)
    (n : ℕ) (x : Core V) : Core V :=
  ((n ! : ℝ)⁻¹) • ((schrodingerCoreGenerator G J U β ^ n) x)

/-- At an omitted interval the order-zero coefficient is the identity. -/
def cornerCoefficient (G : SimpleGraph (Option V)) (J U : ℝ) (s : Setting × Bool)
    (n : ℕ) (x : Core V) : Core V :=
  if s.2 then activeCoefficient G J U (amplitude J s.1) n x
  else initialCoefficients x n

private theorem cornerCoefficient_supported (G : SimpleGraph (Option V))
    (J U : ℝ) (s : Setting × Bool) (k n : ℕ) (x : Core V)
    (hx : supportedThrough k (embedCore x)) :
    supportedThrough (k + n) (embedCore (cornerCoefficient G J U s n x)) := by
  cases hb : s.2
  · intro a ha
    by_cases hn : n = 0
    · subst n
      simpa [cornerCoefficient, hb, initialCoefficients] using hx a (by omega)
    · simp [cornerCoefficient, hb, initialCoefficients, hn]
  · intro a ha
    have hp := drivenCoreAction_pow_supportedThrough G J U k (amplitude J s.1) x hx n
    have hz : ((drivenCoreAction G J U (amplitude J s.1) ^ n) x) a = 0 := hp a ha
    change cornerCoefficient G J U s n x a = 0
    rw [cornerCoefficient, ite_eq_left hb, activeCoefficient,
      schrodingerCoreGenerator_eq_drivenCoreAction, smul_pow, LinearMap.smul_apply]
    simp only [Finsupp.smul_apply, hz, smul_zero]

/-- A prefix coefficient of total order `n` can reach only sector `k+n`. -/
theorem cornerCoefficients_supported (G : SimpleGraph (Option V))
    (J U : ℝ) (k : ℕ) (x : Core V) (hx : supportedThrough k (embedCore x))
    (letters : List (Setting × Bool)) (n : ℕ) :
    supportedThrough (k + n) (embedCore (coefficients (cornerCoefficient G J U) x letters n)) := by
  induction letters using List.reverseRecOn generalizing n with
  | nil =>
    intro a ha
    by_cases hn : n = 0
    · subst n
      simpa [coefficients, initialCoefficients] using hx a (by omega)
    · simp [coefficients, initialCoefficients, hn]
  | append_singleton pref s ih =>
    simp only [coefficients, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change supportedThrough (k + n) (embedCore
      (∑ j ∈ range (n + 1), cornerCoefficient G J U s (n - j)
        (coefficients (cornerCoefficient G J U) x pref j)))
    intro a ha
    simp only [map_sum, lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact cornerCoefficient_supported G J U s (k + j) (n - j) _ (ih j) a (by omega)

private theorem active_polynomial (G : SimpleGraph (Option V)) (J U : ℝ) (β : ℂ)
    (x : Core V) (n : ℕ) (h : ℝ) :
    polynomial n (fun j => embedCore (activeCoefficient G J U β j x)) h =
      ∑ j ∈ range (n + 1), ((j ! : ℝ)⁻¹ * h ^ j) •
        embedCore ((schrodingerCoreGenerator G J U β ^ j) x) := by
  unfold polynomial
  apply Finset.sum_congr rfl
  intro j _
  let e : Core V →ₗ[ℝ] Hilbert V := (embedCore (V := V)).restrictScalars ℝ
  change h ^ j • e (((j ! : ℝ)⁻¹) • ((schrodingerCoreGenerator G J U β ^ j) x)) =
    ((j ! : ℝ)⁻¹ * h ^ j) • e ((schrodingerCoreGenerator G J U β ^ j) x)
  rw [map_smul, smul_smul, mul_comm (h ^ j)]

omit [Fintype V] in
private theorem inactive_polynomial (x : Core V) (n : ℕ) (h : ℝ) :
    polynomial n (fun j => embedCore (initialCoefficients x j)) h = embedCore x := by
  unfold polynomial
  rw [Finset.sum_eq_single 0]
  · simp [initialCoefficients]
  · intro j _ hj
    simp [initialCoefficients, hj]
  · simp

/-- The corner duration of one drive segment, with zero time for an omitted segment. -/
def letterTime (b : Bool) (h : ℝ) : ℝ := if b then h else 0

/-- The chronology of settings with durations assigned by the chosen corner. -/
def letterSchedule (letters : List (Setting × Bool)) (h : ℝ) :
    List (Setting × ℝ) :=
  letters.map fun s => (s.1, letterTime s.2 h)

private def fullLetter (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (s : Setting × Bool) (h : ℝ) : Hilbert V →L[ℝ] Hilbert V :=
  let W := settingPropagator G J U hJ hU (amplitude J s.1) (letterTime s.2 h)
  W.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private def capLetter (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ)
    (s : Setting × Bool) (h : ℝ) : Hilbert V →L[ℝ] Hilbert V :=
  let W := cappedSettingPropagator G J U Q (amplitude J s.1) (letterTime s.2 h)
  W.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem fullLetter_expansion (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (s : Setting × Bool) (x : Core V) (m : ℕ) :
    (fun h => fullLetter G J U hJ hU s h (embedCore x) -
      polynomial m (fun n => embedCore (cornerCoefficient G J U s n x)) h)
      =o[𝓝[>] 0] fun h => h ^ m := by
  rcases s with ⟨k, b⟩
  cases b
  · change (fun h => settingPropagator G J U hJ hU (amplitude J k) 0 (embedCore x) -
      polynomial m (fun n => embedCore (initialCoefficients x n)) h)
      =o[𝓝[>] 0] fun h => h ^ m
    simp only [settingPropagator_zero G J U hJ hU (amplitude J k),
      inactive_polynomial, sub_self]
    exact isLittleO_zero _ _
  · change (fun h => settingPropagator G J U hJ hU (amplitude J k) h (embedCore x) -
      polynomial m (fun n => embedCore (activeCoefficient G J U (amplitude J k) n x)) h)
      =o[𝓝[>] 0] fun h => h ^ m
    simp only [active_polynomial]
    exact (settingPropagator_taylor_jet G J U hJ hU (amplitude J k) x m).mono
      nhdsWithin_le_nhds

private theorem capLetter_expansion (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (Q k m : ℕ) (hQ : k + m ≤ Q)
    (s : Setting × Bool) (x : Core V) (hx : supportedThrough k (embedCore x)) :
    (fun h => capLetter G J U Q s h (embedCore x) -
      polynomial m (fun n => embedCore (cornerCoefficient G J U s n x)) h)
      =o[𝓝[>] 0] fun h => h ^ m := by
  rcases s with ⟨l, b⟩
  cases b
  · change (fun h => cappedSettingPropagator G J U Q (amplitude J l) 0 (embedCore x) -
      polynomial m (fun n => embedCore (initialCoefficients x n)) h)
      =o[𝓝[>] 0] fun h => h ^ m
    simp only [cappedSettingPropagator_zero G J U Q (amplitude J l),
      inactive_polynomial, sub_self]
    exact isLittleO_zero _ _
  · change (fun h => cappedSettingPropagator G J U Q (amplitude J l) h (embedCore x) -
      polynomial m (fun n => embedCore (activeCoefficient G J U (amplitude J l) n x)) h)
      =o[𝓝[>] 0] fun h => h ^ m
    simp only [active_polynomial]
    exact (cappedSettingPropagator_taylor_jet G J U hJ hU Q k m hQ (amplitude J l) x hx).mono
      nhdsWithin_le_nhds

/-- Full and fixed-cap histories agree through Taylor order `m` on a
core vector supported through sector `k`, whenever `Q ≥ k+m`. -/
theorem state_sub_cappedState_of_Taylor (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (Q k m : ℕ) (hQ : k + m ≤ Q)
    (letters : List (Setting × Bool)) (x : Core V) (hx : supportedThrough k (embedCore x)) :
    (fun h => state G J U hJ hU (letterSchedule letters h) (embedCore x) -
      cappedState G J U Q (letterSchedule letters h) (embedCore x))
      =o[𝓝[>] 0] fun h => h ^ m := by
  let e : Core V →ₗ[ℝ] Hilbert V := (embedCore (V := V)).restrictScalars ℝ
  let L := fullLetter G J U hJ hU
  let R := capLetter G J U Q
  have hL : ∀ s h y, ‖L s h y‖ ≤ ‖y‖ := by
    intro s h y
    let W := settingPropagator G J U hJ hU (amplitude J s.1) (letterTime s.2 h)
    change ‖W y‖ ≤ ‖y‖
    exact (W.norm_map y).le
  have hR : ∀ s h y, ‖R s h y‖ ≤ ‖y‖ := by
    intro s h y
    let W := cappedSettingPropagator G J U Q (amplitude J s.1) (letterTime s.2 h)
    change ‖W y‖ ≤ ‖y‖
    exact (W.norm_map y).le
  have h := state_sub_state_of_shared_coefficients m e L R (cornerCoefficient G J U) x
    letters hL hR (by
      intro T hT p s _ j hj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl
      · exact fullLetter_expansion G J U hJ hU s _ (m - j)
      · exact capLetter_expansion G J U hJ hU Q (k + j) (m - j) (by omega) s _
          (cornerCoefficients_supported G J U k x hx p j))
  simp only [C143WordTaylor.state] at h
  simp only [C143PhysicalHistory.state, cappedState, letterSchedule, List.foldr_reverse,
    List.foldl_map]
  exact h

/-- The actual vacuum histories at each Boolean corner satisfy the
order-`w.length` comparison at the fixed reconstruction cap. -/
theorem vacuum_state_sub_cappedState_corner (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (Q : ℕ) (w : Word) (hQ : w.length ≤ Q)
    (b : Fin w.length → Bool) :
    (fun h => state G J U hJ hU (history w (corner h b)) (vacuum (V := V)) -
      cappedState G J U Q (history w (corner h b)) (vacuum (V := V)))
      =o[𝓝[>] 0] fun h => h ^ w.length := by
  let x : Core V := Finsupp.single 0 1
  have hx : supportedThrough 0 (embedCore x) := by
    intro a ha
    have ha' : a ≠ 0 := by
      intro h
      subst a
      simp [total] at ha
    change (Finsupp.single (0 : Occupation V) (1 : ℂ)) a = 0
    exact Finsupp.single_eq_of_ne ha'
  let letters := List.ofFn fun i : Fin w.length => (w.get i, b i)
  have hhistory (h : ℝ) : letterSchedule letters h = history w (corner h b) := by
    rw [letterSchedule, List.map_ofFn]
    rfl
  simpa only [hhistory, x, vacuum] using
    state_sub_cappedState_of_Taylor G J U hJ hU Q 0 w.length (by omega) letters x hx

end AbPhLean.C143PhysicalHistory
