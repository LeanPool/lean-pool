/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Basic

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PF.Menu
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Sector

/-! # Inner price -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology NumberField PF

open scoped Classical in
/-- Cold or finite. -/
structure Inner (K L : Type) [Field K] [Field L] where
  /-- The ring homomorphism from `K` into the field `L`. -/
  σ : K →+* L
  /-- The real absolute value on the field `L`. -/
  v : AbsoluteValue L ℝ
  /-- The real parameter `k` of the inner price. -/
  k : ℝ
  mode : Mode σ v true k

namespace Inner

variable {S : Scene} {K L : Type} [Field K] [Field L]
variable (d : Inner K L)

open scoped Classical in
/-- The inner place given by the archimedean embedding `σ` with the trivial absolute value. -/
def cold (σ : Arch K) : Inner K ℂ := ⟨σ,trivAV ℂ,0,.cold σ⟩
open scoped Classical in
/-- The inner place given by a finite-place embedding into `Cp p` with its norm. -/
def fin {p} (v : FinEmb K p) : Inner K (Cp p) :=
  ⟨v,NormedField.toAbsoluteValue _,1,.fin v 1 zero_lt_one⟩

open scoped Classical in
lemma k_nn : 0 ≤ d.k := by
    cases d with | mk _ _ _ h => cases h <;> first | exact le_rfl |
      exact le_of_lt ‹_›

open scoped Classical in
include d in
lemma algClosed : IsAlgClosed L := by
  cases d with | mk _ _ _ h => cases h <;> infer_instance

open scoped Classical in
lemma ultra : IsNonarchimedean d.v := by
  cases d with | mk _ _ _ h =>
  cases h
  · exact trivAV_ultra _
  · exact fun x y => IsUltrametricDist.norm_add_le_max x y

open scoped Classical in
lemma small (x : 𝓞 K) : d.v (d.σ x) ≤ 1 := by
  cases d with | mk _ _ _ h =>
  cases h
  · rename_i σ
    by_cases h : σ x = 0 <;> simp [trivAV, h]
  · rename_i _ _ v _
    exact finEmb_norm_le_one v x

open scoped Classical in
/-- PF states for the absolute value and constant of the inner place. -/
abbrev State (S : Scene) := PF.State S d.v true d.k
open scoped Classical in
/-- PF representatives for the absolute value and constant of the inner place. -/
abbrev Rep (S : Scene) := PF.Rep S d.v true d.k

variable (i : d.State S)

open scoped Classical in
lemma kt : 0 ≤ d.k / i.t := div_nonneg d.k_nn (by positivity)

open scoped Classical in
/-- A chosen target value for the state, supplied by `QPrice.exists_target`. -/
def w := (QPrice.exists_target d.ultra (d.kt i)).choose

open scoped Classical in
lemma w_spec : IsNonarchimedean (d.w i) ∧
    ∀ c, scaleBot (d.k/i.t) (logBot (d.v c)) = logBot (d.w i c) :=
  (QPrice.exists_target d.ultra (d.kt i)).choose_spec

open scoped Classical in
/-- The price obtained from the state's price with the chosen target. -/
def price := i.price.toPrice (w_spec d i).1 (w_spec d i).2

open scoped Classical in
lemma log_w (x : L) :
    Real.log (d.w i x) = d.k * Real.log (d.v x) / i.t := by
  by_cases hx : x = 0
  · simp [hx]
  have h := (d.w_spec i).2 x
  rw [logBot_of_ne_zero (by simpa),logBot_of_ne_zero (by simpa),scaleBot_coe,
    WithBot.coe_eq_coe] at h
  rw [← h]
  ring

open scoped Classical in
lemma integral (x : 𝓞 K) : d.w i (d.σ x) ≤ 1 := by
  rw [← logBot_le_logBot ((d.w i).nonneg _) zero_le_one, ← (d.w_spec i).2]
  simpa using scaleBot_mono (d.kt i) (logBot_mono (d.v.nonneg _) (d.small x))

open scoped Classical in
/-- The sector market of the price of a state. -/
abbrev market := sectorMarket (d.price i)

open scoped Classical in
lemma width {s : Finset S.Site} (hs : s.Nonempty) : (d.market i).q.width s = i.price.width s :=
  sector_width _ hs

open scoped Classical in
@[simp] lemma dist_market (p q : S.Site) : (d.market i).q.dist p q = i.price.dist p q := by
  unfold QPrice.dist
  exact d.width i (by simp)

end Inner
end OAI.NumberTheory.RankCircuits.Aero
