/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Asset
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PF.Menu

/-! # Two-level limits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology PF

variable {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}
  (m : Mean (Rep S v na k))

open scoped Classical in
/-- The limit of `f` along the filter of the representative `p`. -/
def resolve (f : State S v na k → ℝ) (p : Rep S v na k) : ℝ :=
  limUnder p.f f

open scoped Classical in
/-- The average under `m` of the resolved values of `f`. -/
def rate (f : State S v na k → ℝ) : ℝ := m.avg (resolve f)

open scoped Classical in
/-- `f` converges to its resolved value along the filter of every representative. -/
def Stable (f : State S v na k → ℝ) : Prop :=
  ∀ p : Rep S v na k, Tendsto f p.f (𝓝 (resolve f p))

open scoped Classical in
/-- Quote: averaging the limits. -/
structure Quote (f : State S v na k → ℝ) (a : ℝ) : Prop where
  stable : Stable f
  rate : rate m f = a

variable {f g : State S v na k → ℝ} {a b : ℝ}

open scoped Classical in
lemma Stable.bounded (h : Stable f) : Mean.Bounded (resolve f) := by
  obtain ⟨c,hc⟩ := ((Rep.range_compact h).image continuous_abs).bddAbove
  exact ⟨c, fun p => hc ⟨_, Set.mem_range_self p, rfl⟩⟩

open scoped Classical in
lemma stable_of_bounded (h : ∀ p : Rep S v na k, ∃ a b, ∀ᶠ i in p.f, f i ∈ Set.Icc a b) :
    Stable f := by
  intro p
  obtain ⟨a,b,h⟩ := h p
  obtain ⟨c,-,hc⟩ := isCompact_Icc.ultrafilter_le_nhds (p.u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨c,hc⟩

open scoped Classical in
lemma Stable.quote (h : Stable f) : Quote m f (rate m f) := ⟨h,rfl⟩

open scoped Classical in
lemma give {r : Rep S v na k → ℝ}
    (h : ∀ p, Tendsto f p.f (𝓝 (r p))) (e : m.avg r = a) : Quote m f a := by
  have : resolve f = r := funext fun p => (h p).limUnder_eq
  subst r
  exact ⟨h,e⟩

open scoped Classical in
lemma quote (h : ∀ p : Rep S v na k, Tendsto f p.f (𝓝 a)) : Quote m f a :=
  give m h (m.const _)

open scoped Classical in
lemma quote_const (a : ℝ) : Quote m (fun _ => a) a := quote m fun _ => tendsto_const_nhds

open scoped Classical in
lemma menu_quote {K : Type} [Field K] {σ : K →+* L} (h : Mode σ v na k) (M : Menu S K) :
    Quote m (M.play σ) (m.avg (M.eval σ)) := give m (fun p => M.tendsto σ p h) rfl

open scoped Classical in
lemma step_quote {x y : S.Site} {d : ℝ} (h : Scene.Step x y d) :
    Quote m (fun i => i.price.dist x y) d := quote m fun p => p.good.step h

variable {m}

open scoped Classical in
lemma Quote.congr' (hf : Quote m f a) (h : ∀ p : Rep S v na k, f =ᶠ[p.f] g) : Quote m g a :=
  give m (fun p => (hf.stable p).congr' (h p)) hf.rate

open scoped Classical in
lemma Quote.congr (hf : Quote m f a) (h : ∀ i, f i = g i) : Quote m g a :=
  funext h ▸ hf

open scoped Classical in
lemma Quote.add (hf : Quote m f a) (hg : Quote m g b) :
    Quote m (fun i => f i + g i) (a + b) :=
  give m (fun p => (hf.stable p).add (hg.stable p)) (by rw [m.add,←hf.rate,←hg.rate];rfl)

open scoped Classical in
lemma Quote.const_mul (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => b * f i) (b * a) :=
  give m (fun p => (hf.stable p).const_mul b)
    ((m.const_mul ..).trans (congrArg _ hf.rate))

open scoped Classical in
lemma Quote.mul_const (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => f i * b) (a * b) := by simpa only [mul_comm _ b] using hf.const_mul b

open scoped Classical in
lemma Quote.neg (hf : Quote m f a) :
    Quote m (fun i => -f i) (-a) := by simpa using hf.const_mul (-1)

open scoped Classical in
lemma Quote.sub (hf : Quote m f a) (hg : Quote m g b) :
    Quote m (fun i => f i - g i) (a - b) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

open scoped Classical in
lemma Quote.div_const (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => f i / b) (a / b) := by
  simpa only [div_eq_mul_inv] using hf.mul_const b⁻¹

open scoped Classical in
lemma Quote.le' (hf : Quote m f a) (hg : Quote m g b)
    (h : ∀ p : Rep S v na k, f ≤ᶠ[p.f] g) : a ≤ b := by
  rw [← hf.rate,← hg.rate]
  exact m.mono hf.stable.bounded hg.stable.bounded fun p =>
    le_of_tendsto_of_tendsto (hf.stable p) (hg.stable p) (h p)

open scoped Classical in
lemma Quote.le (hf : Quote m f a) (hg : Quote m g b) (h : ∀ i, f i ≤ g i) : a ≤ b :=
  hf.le' hg (fun _ => .of_forall h)

open scoped Classical in
lemma Quote.eq (hf : Quote m f a) (hg : Quote m g b) (h : ∀ i, f i = g i) : a = b :=
  (hf.congr h).rate.symm.trans hg.rate

end OAI.NumberTheory.RankCircuits.Aero
