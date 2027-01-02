/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Relay.Station
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Studio
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Gain
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Bid

/-! # Legal cabins and relay -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

namespace Beacon
variable [Fintype A.Wire] {v : FinEmb E.K two}

open scoped Classical in
/-- The mode `some ⟨two, v⟩` of the studio lexicon for the embedding `v`. -/
abbrev mode (v : FinEmb E.K two) : E.lex.Mode := some ⟨two,v⟩

namespace Cabin

variable (P : Cabin C E.Ω)

open scoped Classical in
/-- Base: read input and exterior bits at zero. -/
def shore : Exact E.Ω := ∑ q, tap (P.send q)

open scoped Classical in
/-- Out (raw-minus-exterior taps). -/
def near : Exact E.Ω := ∑ j, tap (P.air j) (beat / E.D)

open scoped Classical in
/-- In (deeper input taps). -/
def far : Exact E.Ω := ∑ i, tap (P.wire i) (B.depth i / E.D)

open scoped Classical in
/-- The predicate that the signal at every port `q` is typed by the sector `C.color q`. -/
def Legal : Prop := ∀ q, ANG.Typed (C.color q) (P.send q)

open scoped Classical in
private def report (c : E.lex.Chart) (u : ℝ) :
    Exact E.Ω →+ Config E.S E.K c.ctx.Ω where
  toFun := c.manifestAt u
  map_zero' := by simp [Chart.manifestAt]
  map_add' := by simp [Chart.manifestAt]

section
variable (c : E.lex.Chart) (u : ℝ)
open scoped Classical in
local notation "m" => -(E.D * u)

open scoped Classical in
private lemma report_tap {α : Type} (f : E.Ω → α) (d) :
    report c u (tap f (d / E.D)) = Config.record (E.S.core (d+m)) (f ∘ c.emb) := by
  simp only [report, tap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Chart.manifestAt, Test.exact_dil,
      Test.exact_pull, Test.exact_shift, manifest_exact]
  rw [mul_div_cancel₀ _ E.D_pos.ne']

open scoped Classical in
private lemma report_near :
    report c u P.near = Config.shift (m) ((P.comp c.emb).Out E.K) := by
  simp [near,Out,report_tap,air_comp]

open scoped Classical in
private lemma report_far :
    report c u P.far = Config.shift (m) ((P.comp c.emb).In E.K) := by
  simp [far,In,report_tap,comp]

open scoped Classical in
private lemma report_held (q) :
    (report c u P.shore).Holds (E.S.core (m)) ((P.comp c.emb).send q) := by
  rw [shore,map_sum,send_comp]
  apply Config.holds_sum (Finset.mem_univ q)
  have h := report_tap c u (P.send q) 0
  rw [zero_div,zero_add] at h
  rw [h]; exact Config.holds_record

open scoped Classical in
/-- Comparison up to charts. -/
private lemma raw_relay (r : Radar E.C v C)
    (col : ∀ q, ANG.Hue E.a (ANG.gallery c) (C.color q) ((P.comp c.emb).send q))
    (X : Exact E.Ω) :
    c.q (mode v) u (widen (X + (P.shore + P.far))) + (B.J.credit - B.toll) / E.Z ≤
    c.q (mode v) u (widen (X + (P.shore + P.near))) := by
  rw [c.up,c.up]
  change c.reel.up (fl v) (report c u _) / E.Z + _ ≤ c.reel.up (fl v) (report c u _) / E.Z
  rw [← add_div, div_le_div_iff_of_pos_right E.Z_pos,
    Reel.up, Reel.up, sub_add_eq_add_sub, sub_le_sub_iff_right,
    ← add_assoc X, ← add_assoc X,
    map_add _ (X + _),map_add _ (X + _),report_far,report_near]
  exact station_price r E.kit _ _ col _ (x := report c u (X + P.shore))
    (good_manifest _ _ _) (fun q => by rw [map_add]; exact (P.report_held c u q).add_left)
end

open scoped Classical in
/-- Warm bid transfer, retaining shore data. -/
lemma relay (r : Radar E.C v C) {P : Cabin C E.Ω} (ok : P.Legal)
    {τ : E.lex.Trace} {x : ℝ} (b : τ.Bid (mode v) (widen (P.shore + P.near)) x) :
    τ.Bid (mode v) (widen (P.shore + P.far)) (x - (B.J.credit - B.toll) / E.Z) := by
  intro y lt
  filter_upwards [b _ (sub_lt_iff_lt_add.mp lt),
    eventually_all.mpr (fun q => (ok q).hue)] with c bid hue
  filter_upwards [bid] with κ k
  rw [τ.bill_eq,← map_add] at k ⊢
  linarith only [k, P.raw_relay c (τ.origin κ) r
    (fun q => by rw [send_comp]; exact hue q) (τ.prolog c κ)]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
