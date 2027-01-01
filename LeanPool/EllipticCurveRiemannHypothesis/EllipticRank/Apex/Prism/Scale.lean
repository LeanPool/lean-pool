/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.Beacon
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.Bins
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.Height
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Momentum.Homogeneous

/-! # Scaled zones of a spot -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Laser

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

variable (i : T.Bin) {p : Space ι} {γ : Type} {X : Spot ι γ}

open scoped Classical in
/-- Undilated coordinates. -/
def u (p : Space ι) := (T.c i)⁻¹ • mom ι p

open scoped Classical in
@[fun_prop] lemma continuous_u : Continuous (u (ι := ι) i) := by unfold u; fun_prop

open scoped Classical in
lemma c_u (p : Space ι) : T.c i • u i p = mom ι p :=
  smul_inv_smul₀ (T.c_pos i).ne' _

open scoped Classical in
lemma fst_u (p : Space ι) : T.c i * u i p none = p.fst :=
  congrFun (c_u i p) none

open scoped Classical in
lemma u_add (p q : Space ι) : u i (p+q) = u i p + u i q := by simp [u,smul_add]

open scoped Classical in
/-- The preimage `u i ⁻¹' interior X.D` of the interior of the region of the spot `X`. -/
def zone (X : Spot ι γ) := u i ⁻¹' interior X.D

open scoped Classical in
lemma zone_scale : zone i X = T.c i • (mom ι ⁻¹' interior X.D) := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ (T.c_pos i).ne', mem_preimage,map_smul]
  rfl

open scoped Classical in
lemma home (h : X.Good) : closure (zone i X) ⊆ u i ⁻¹' X.D :=
  closure_minimal (preimage_mono interior_subset)
    (h.compact.isClosed.preimage (continuous_u i))

open scoped Classical in
lemma compact_zone (h : X.Good) : IsCompact (closure (zone i X)) := by
  let e := (mom ι).toHomeomorph.trans
    (Homeomorph.smulOfNeZero _ (inv_ne_zero (T.c_pos i).ne'))
  exact (e.isCompact_preimage.mpr h.compact).of_isClosed_subset isClosed_closure (home i h)

open scoped Classical in
lemma zone_cell (h : X.Good) : IsCell (zone i X) :=
  zone_scale (X := X) i ▸ h.cell.smul (T.c_pos i)

open MeasureTheory Momentum

open scoped Classical in
/-- Rates scale inversely by momentum homogeneity. -/
lemma rate_zone {r : ℝ} (w : (frame a).Window (zone i X))
    (money : X.Offers r) :
    r / T.c i < (frame a).mass (zone i X) := by
  have fin : Λ (Space ι) (zone i X) < ⊤ := by
    obtain ⟨b,hb⟩ := w.bounded
    refine (measure_mono ?_).trans_lt (Λ_tail_lt_top _ b.pos)
    intro p hp
    rw [mem_ofPred_eq,← radius_mom]
    exact (hb hp).1.trans_le ((le_abs_self _).trans (abs_le_radius (mom ι p) none))
  have scale : (fun p : Space ι => T.c i • p) ⁻¹' zone i X = mom ι ⁻¹' interior X.D := by
    ext p
    rw [zone_scale,mem_preimage,smul_mem_smul_set_iff₀ (T.c_pos i).ne']
  have meas : MeasurableSet (zone i X) := w.cell.isOpen.measurableSet
  rw [Spot.Offers,← scale,
    ← Measure.map_apply (by fun_prop) meas,
    map_Λ _ (T.c_pos i),smul_apply,smul_eq_mul,
    ← ofReal_measureReal fin.ne,← ENNReal.ofReal_mul (T.c_pos i).le] at money
  rw [div_lt_iff₀' (T.c_pos i)]
  exact lt_of_not_ge fun e => money.not_ge (ENNReal.ofReal_le_ofReal e)

end Laser
end OAI.NumberTheory.EllipticRank.Apex
