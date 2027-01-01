/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burn.Board
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Gas.Element
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Rise

/-! # Limits and bounds of venting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

open Aero Bose Device Spool
namespace Cage
variable (c : Cage D)
variable (d : Aero.Inner K L) (r : d.Rep S) (n : ℕ) (i : d.State S)

open scoped Classical in
/-- Total rent increment from slot taps (not quadratics). -/
def vent (b : F.Slot → ℝ) :=
  ∑ s, d.rise i (c.logbook n s) ((center C (b s)).map C.site)

open scoped Classical in
/-- Desired limit. -/
def target (D : F.Slot → Set C.M) (b : F.Slot → ℝ) :=
  ∑ s, b s * C.mass (D s)

open scoped Classical in
/-- Baseline gas price. -/
def base (b : F.Slot → ℝ) := (c.gas d n i).baseline (d.price i) (fun s => b s / i.t)

open scoped Classical in
/-- Exactly sum of incremented rents (center scores low enough). -/
lemma base_eq (b : F.Slot → ℝ) (le : ∀ s, b s ≤ n) :
    c.base d n i b = ↑(c.fee d n i + c.vent d n i b) := by
  have cast (u : F.Slot → ℝ) : (↑(∑ s, u s) : EReal) = ∑ s, (u s : EReal) :=
    map_sum (⟨⟨_,EReal.coe_zero⟩,EReal.coe_add⟩ : ℝ →+ EReal) _ _
  rw [base,Gas.baseline,Gas.clean,fee,vent,←Finset.sum_add_distrib,cast]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Inner.rise,add_sub_cancel,←d.rentUp_eq i ((le s).trans_lt (c.high n)),
    Finset.union_singleton]
  have zero : C.site 0 = S.core 0 := by simp
  simp only [Inner.heat,billPair,center,Pair.map,id_eq,zero]
  rfl

open scoped Classical in
/-- Steep after hot. -/
abbrev turn := (atTop : Filter ℕ).curry r.f

open scoped Classical in
lemma heat : Tendsto (fun x => (x.2.t : ℝ)) (turn d r) atTop :=
  Tendsto.curry (.of_forall fun _ => Aero.high r)

open scoped Classical in
/-- Vent converges to target (`rise_limit` and `bill`). -/
lemma limit (b : F.Slot → ℝ) (nn : ∀ s, 0 ≤ b s) :
    Tendsto (fun x => c.vent d x.1 x.2 b) (turn d r) (𝓝 (target D b)) := by
  unfold vent target
  refine tendsto_finsetSum _ (fun s _ => ?_)
  intro A hA
  refine eventually_curry_iff.mpr ?_
  filter_upwards [(c.bill s _ (nn s)).eventually (eventually_eventually_nhds.mpr hA),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b s))]
    with m hm le
  exact (d.rise_limit r C (c.good m s _ le)).eventually hm

open scoped Classical in
/-- Thus baseline minus fee converges too. -/
lemma bounds (b : F.Slot → ℝ) (nn : ∀ s, 0 ≤ b s) {e : ℝ} (ep : 0 < e) :
    ∀ᶠ x in turn d r,
      c.base d x.1 x.2 b ∈ Ioo (↑(c.fee d x.1 x.2 + (target D b-e)))
          (↑(c.fee d x.1 x.2 + (target D b+e))) := by
  have high : ∀ᶠ x in turn d r, ∀ s, b s ≤ x.1 :=
    eventually_all.mpr fun s => eventually_curry_iff.mpr
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b s))).mono
        fun _ h => .of_forall fun _ => h)
  filter_upwards [high,(c.limit d r _ nn).eventually
    (Ioo_mem_nhds (sub_lt_self _ ep) (lt_add_of_pos_right _ ep))] with x hi est
  rw [base_eq _ _ _ _ _ hi,mem_Ioo,EReal.coe_lt_coe_iff,EReal.coe_lt_coe_iff,
    add_lt_add_iff_left,add_lt_add_iff_left]
  exact est

open scoped Classical in
/-- Perturb one slot's center score; slope in limit is window mass. -/
lemma upper_shift (a : ℝ) (s : F.Slot) (b : ℝ) (hn : 0 ≤ a) (hb : 0 ≤ a + b)
    {e : ℝ} (ep : 0 < e) :
    ∀ᶠ x in turn d r, (c.gas d x.1 x.2).baseline (d.price x.2)
      (Gas.shift (a/x.2.t) s (b/x.2.t)) ≤
      ↑(c.fee d x.1 x.2 + ((target D (fun _ => a) + b*C.mass (D s))+e)) := by
  filter_upwards [c.bounds d r (Gas.shift a s b) (fun j => by
    unfold Gas.shift; split <;> simp [*]) ep] with x hx
  rw [show Gas.shift (a/x.2.t) s (b/x.2.t) =
      fun j => Gas.shift a s b j / x.2.t from funext fun _ => by
        unfold Gas.shift; split <;> simp [add_div]]
  refine hx.2.le.trans (EReal.coe_le_coe ?_)
  simp [target,Gas.shift,add_mul,Finset.sum_add_distrib]

end Cage
end OAI.NumberTheory.EllipticRank.Apex
