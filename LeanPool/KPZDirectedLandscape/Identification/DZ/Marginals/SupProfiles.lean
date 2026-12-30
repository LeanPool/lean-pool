/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.ERealLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Monotone limits of finite wedges: suprema over countable and open sets (A-K4 node U2)

Dauvergne–Zhang (arXiv:2412.13032, Proposition 3.1 and (25)) use `F ◇ K_{s,t}` for functions
`F` that are continuous on a finite union of open intervals and `-∞` elsewhere; such `F` is not
upper semicontinuous, so it is not covered by the finite-wedge clause directly. Here:

* `fwdSup D f s t hst K y = ⨆_{x ∈ D} f x + K(x, s; y, t)` and
  `bwdSup E g s t hst K x = ⨆_{y ∈ E} K(x, s; y, t) + g y`, valued in `EReal`;
* for countable `D` (resp. `E`) and any family of evaluation points, the joint law of these
  suprema is the same under two `IsDLLaw` laws (monotone limits of finite wedges);
* for an open `U` and `f` continuous on `U`, the supremum over `U` equals the supremum over the
  rational points of `U`, so the same holds for open `U` (in particular for DZ's `F`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZIdentification.DZ

open KPZDirectedLandscape

/-- DZ's forward metric composition `f ◇ K_{s,t}` for `f` equal to `-∞` off `D`. -/
@[expose] noncomputable def fwdSup (D : Set ℝ) (f : ℝ → ℝ) (s t : ℝ) (hst : s < t) (K : Field)
    (y : ℝ) : EReal :=
  ⨆ x ∈ D, ((f x + fieldAt K s t hst x y : ℝ) : EReal)

/-- DZ's backward metric composition `K_{s,t} ◇ g` for `g` equal to `-∞` off `E`. -/
@[expose] noncomputable def bwdSup (E : Set ℝ) (g : ℝ → ℝ) (s t : ℝ) (hst : s < t) (K : Field)
    (x : ℝ) : EReal :=
  ⨆ y ∈ E, ((fieldAt K s t hst x y + g y : ℝ) : EReal)

theorem fwdSup_le_coe_iff (D : Set ℝ) (f : ℝ → ℝ) (s t : ℝ) (hst : s < t) (K : Field)
    (y c : ℝ) : fwdSup D f s t hst K y ≤ c ↔ ∀ x ∈ D, f x + fieldAt K s t hst x y ≤ c := by
  simp only [fwdSup, iSup₂_le_iff, EReal.coe_le_coe_iff]

theorem bwdSup_le_coe_iff (E : Set ℝ) (g : ℝ → ℝ) (s t : ℝ) (hst : s < t) (K : Field)
    (x c : ℝ) : bwdSup E g s t hst K x ≤ c ↔ ∀ y ∈ E, fieldAt K s t hst x y + g y ≤ c := by
  simp only [bwdSup, iSup₂_le_iff, EReal.coe_le_coe_iff]

theorem measurable_fwdSup {D : Set ℝ} (hD : D.Countable) (f : ℝ → ℝ) (s t : ℝ) (hst : s < t)
    (y : ℝ) : Measurable fun K => fwdSup D f s t hst K y := by
  have : Countable D := hD.to_subtype
  have h : (fun K => fwdSup D f s t hst K y) =
      fun K => ⨆ x : D, ((f x + fieldAt K s t hst x y : ℝ) : EReal) := by
    funext K
    simp only [fwdSup, iSup_subtype']
  rw [h]
  exact Measurable.iSup fun x => (continuous_coe_real_ereal.comp
    (continuous_const.add (continuous_eval_const _))).measurable

theorem measurable_bwdSup {E : Set ℝ} (hE : E.Countable) (g : ℝ → ℝ) (s t : ℝ) (hst : s < t)
    (x : ℝ) : Measurable fun K => bwdSup E g s t hst K x := by
  have : Countable E := hE.to_subtype
  have h : (fun K => bwdSup E g s t hst K x) =
      fun K => ⨆ y : E, ((fieldAt K s t hst x y + g y : ℝ) : EReal) := by
    funext K
    simp only [bwdSup, iSup_subtype']
  rw [h]
  exact Measurable.iSup fun y => (continuous_coe_real_ereal.comp
    ((continuous_eval_const _).add continuous_const)).measurable

/-- An `EReal` distribution-function event with thresholds `≠ ⊥` only constrains the coordinates
with real thresholds. -/
theorem forall_le_ereal_iff {κ : Type*} (G : κ → EReal) (b : κ → EReal) (hb : ∀ k, b k ≠ ⊥) :
    (∀ k, G k ≤ b k) ↔ ∀ k : {k // b k ≠ ⊤}, G k ≤ ((b k).toReal : EReal) := by
  constructor
  · intro h k
    rw [EReal.coe_toReal k.property (hb k)]
    exact h k
  · intro h k
    by_cases hk : b k = ⊤
    · rw [hk]
      exact le_top
    · have := h ⟨k, hk⟩
      rwa [EReal.coe_toReal hk (hb k)] at this

/-- **Forward suprema over countable sets.** For countable `D` and any evaluation points
`y : ι → ℝ`, the law of `(⨆_{x ∈ D} f x + K(x, s; y i, t))_i` is the same under two `IsDLLaw`
laws. -/
theorem map_fwdSup_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ} (hst : s < t)
    {D : Set ℝ} (hD : D.Countable) (f : ℝ → ℝ) {ι : Type*} (y : ι → ℝ) :
    (μ : Measure Field).map (fun K i => fwdSup D f s t hst K (y i)) =
      (ν : Measure Field).map (fun K i => fwdSup D f s t hst K (y i)) := by
  refine map_eq_of_ereal_cdf _ _ (Measurable.of_eval fun i => measurable_fwdSup hD f s t hst _)
    fun J b hb => ?_
  set a : {j : J // b j ≠ ⊤} → ℝ := fun j => y j.val
  set c : {j : J // b j ≠ ⊤} → ℝ := fun j => (b j.val).toReal
  have hset : {K : Field | ∀ j : J, fwdSup D f s t hst K (y j) ≤ b j} =
      sepEvent s t hst D (range a) f (fiberMin a c) := by
    ext K
    rw [mem_ofPred_eq, forall_le_ereal_iff (fun j : J => fwdSup D f s t hst K (y j)) b hb]
    rw [forall_iff_fiberMin a c (fun z r => fwdSup D f s t hst K z ≤ r)
      (fun _ _ _ hc hz => hz.trans (EReal.coe_le_coe_iff.mpr hc))]
    simp only [sepEvent, mem_ofPred_eq, fwdSup_le_coe_iff]
    exact ⟨fun hK x hx z hz => hK z hz x hx, fun hK z hz x hx => hK x hx z hz⟩
  rw [hset]
  have hfin : (range a).Countable := (finite_range a).countable
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (measureReal_sepEvent_eq hμ hν hst hD hfin f _)

/-- **Backward suprema over countable sets.** For countable `E` and any evaluation points
`x : ι → ℝ`, the law of `(⨆_{y ∈ E} K(x i, s; y, t) + g y)_i` is the same under two `IsDLLaw`
laws. -/
theorem map_bwdSup_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ} (hst : s < t)
    {E : Set ℝ} (hE : E.Countable) (g : ℝ → ℝ) {ι : Type*} (x : ι → ℝ) :
    (μ : Measure Field).map (fun K i => bwdSup E g s t hst K (x i)) =
      (ν : Measure Field).map (fun K i => bwdSup E g s t hst K (x i)) := by
  refine map_eq_of_ereal_cdf _ _ (Measurable.of_eval fun i => measurable_bwdSup hE g s t hst _)
    fun J b hb => ?_
  set a : {j : J // b j ≠ ⊤} → ℝ := fun j => x j.val
  set c : {j : J // b j ≠ ⊤} → ℝ := fun j => (b j.val).toReal
  have hset : {K : Field | ∀ j : J, bwdSup E g s t hst K (x j) ≤ b j} =
      sepEvent s t hst (range a) E (fun z => -fiberMin a c z) (fun w => -g w) := by
    ext K
    rw [mem_ofPred_eq, forall_le_ereal_iff (fun j : J => bwdSup E g s t hst K (x j)) b hb]
    rw [forall_iff_fiberMin a c (fun z r => bwdSup E g s t hst K z ≤ r)
      (fun _ _ _ hc hz => hz.trans (EReal.coe_le_coe_iff.mpr hc))]
    simp only [sepEvent, mem_ofPred_eq, bwdSup_le_coe_iff]
    refine forall₂_congr fun z _ => forall₂_congr fun w _ => ?_
    constructor <;> intro H <;> linarith
  rw [hset]
  have hfin : (range a).Countable := (finite_range a).countable
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (measureReal_sepEvent_eq hμ hν hst hfin hE _ _)

/-- A supremum over `U` of a function continuous on `U` is the supremum over any `D ⊆ U` whose
closure contains `U`. -/
theorem biSup_eq_of_subset_closure {U D : Set ℝ} (hDU : D ⊆ U) (hUD : U ⊆ closure D)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ U) :
    ⨆ x ∈ U, (φ x : EReal) = ⨆ x ∈ D, (φ x : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (biSup_mono hDU)
  have hne : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hUD hx)
  have hlim : Tendsto (fun z => (φ z : EReal)) (𝓝[D] x) (𝓝 (φ x : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((hφ x hx).tendsto.mono_left (nhdsWithin_mono x hDU))
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun z hz => le_iSup₂ (f := fun z _ =>
    (φ z : EReal)) z hz)

/-- The rational points of an open set of reals: countable and dense in it. -/
theorem countable_inter_range_ratCast (U : Set ℝ) : (U ∩ range ((↑) : ℚ → ℝ)).Countable :=
  (countable_range _).mono inter_subset_right

theorem subset_closure_inter_range_ratCast {U : Set ℝ} (hU : IsOpen U) :
    U ⊆ closure (U ∩ range ((↑) : ℚ → ℝ)) :=
  Rat.denseRange_cast.open_subset_closure_inter hU

/-- On an open set where `f` is continuous, `fwdSup` only sees the rational points. -/
theorem fwdSup_eq_rat {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContinuousOn f U)
    (s t : ℝ) (hst : s < t) (K : Field) (y : ℝ) :
    fwdSup U f s t hst K y = fwdSup (U ∩ range ((↑) : ℚ → ℝ)) f s t hst K y :=
  biSup_eq_of_subset_closure inter_subset_left (subset_closure_inter_range_ratCast hU)
    (hf.add (show Continuous fun x => fieldAt K s t hst x y from
      (fieldColumn s t hst y K).continuous).continuousOn)

/-- On an open set where `g` is continuous, `bwdSup` only sees the rational points. -/
theorem bwdSup_eq_rat {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ} (hg : ContinuousOn g U)
    (s t : ℝ) (hst : s < t) (K : Field) (x : ℝ) :
    bwdSup U g s t hst K x = bwdSup (U ∩ range ((↑) : ℚ → ℝ)) g s t hst K x :=
  biSup_eq_of_subset_closure inter_subset_left (subset_closure_inter_range_ratCast hU)
    ((show Continuous fun y => fieldAt K s t hst x y from
      (fieldRow s t hst x K).continuous).continuousOn.add hg)

/-- **DZ (25), forward.** For `f` continuous on an open set `U` and `-∞` off `U` (e.g. a finite
union of open intervals), `f ◇ K_{s,t}` has the same law (jointly at any family of points) under
two `IsDLLaw` laws. -/
theorem map_fwdSup_open_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContinuousOn f U) {ι : Type*}
    (y : ι → ℝ) :
    (μ : Measure Field).map (fun K i => fwdSup U f s t hst K (y i)) =
      (ν : Measure Field).map (fun K i => fwdSup U f s t hst K (y i)) := by
  simp only [fwdSup_eq_rat hU hf]
  exact map_fwdSup_eq hμ hν hst (countable_inter_range_ratCast U) f y

/-- **DZ (25), backward.** -/
theorem map_bwdSup_open_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ} (hg : ContinuousOn g U) {ι : Type*}
    (x : ι → ℝ) :
    (μ : Measure Field).map (fun K i => bwdSup U g s t hst K (x i)) =
      (ν : Measure Field).map (fun K i => bwdSup U g s t hst K (x i)) := by
  simp only [bwdSup_eq_rat hU hg]
  exact map_bwdSup_eq hμ hν hst (countable_inter_range_ratCast U) g x

end KPZIdentification.DZ

end
