/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

import LeanPool.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula
import LeanPool.ExtendedRiemannHypothesis.Pressure.Theorem
import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import LeanPool.ExtendedRiemannHypothesis.Activation.Gain.Thermal
public import LeanPool.ExtendedRiemannHypothesis.Pressure.Exchange.Law
public import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Law
import LeanPool.ExtendedRiemannHypothesis.Activation.Gain.PathPressure
import LeanPool.ExtendedRiemannHypothesis.Activation.Gain.VTagLift
import LeanPool.ExtendedRiemannHypothesis.Activation.Gain.Global
import LeanPool.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic
import LeanPool.ExtendedRiemannHypothesis.Activation.MaskPrice.Change
import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Reindex

/-!
# Thermal comparison and conclusion of activation

Given the local cover condition on sensors, price them in two ways: at a
thermal sample and at the cold price in the same field. Concatenate the cheap
auxiliary programs realizing all required virtual tags; apply the local envelope
law, then return along the program path. As the program cost can be made
arbitrarily small this yields the required asymptotic inequality, uniform in
the choice of thermal sample.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

attribute [local instance] Sensors.law

attribute [local instance] OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.envelope

attribute [local instance] Mask.law

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter

/-- Applying new sensors to the old system, after any coefficient-ring map:
this normalizes only the new ones, so collect dummies of old sensors. -/
private lemma balance
    {R R' A L : Type} [CommRing R] [CommRing R'] [Field A] [Finite L] [Nonempty L]
    (S T : Sensors R L) (V : View Plane L) (φ : R →+* R') (P : Pricing R' A)
    {t : ℝ} (ht : 0 < t) :
    ((S.map φ).bose V).normPress P t T.masks (fun j => Signal.C (φ ∘ T.z j)) =
      (↑((S ++ T).price V (P.comp φ) t + S.dummy t) : EReal) := by
  let x : S.I → Signal R' L Empty := fun i => Signal.C (φ ∘ S.z i)
  let y : T.I → Signal R' L Empty := fun i => Signal.C (φ ∘ T.z i)
  have hm : (S ++ T).masks = Sum.elim S.masks T.masks := by
    funext i
    cases i <;> rfl
  have hsig : (fun i => Signal.C (φ ∘ (S ++ T).z i)) = Sum.elim x y := by
    funext i
    cases i <;> rfl
  rw [Sensors.price, ← P.maskPrice_map, EReal.coe_add,
    P.coe_maskPrice ht V (S ++ T).neg, hm, hsig]
  change _ = (Bose.empty R' V).normPress P t (Sum.elim S.masks T.masks) (Sum.elim x y) + _
  rw [Bose.normPress_sum _ _ ht, map_one, finsum_eq_sum_of_fintype]
  simp only [y, Signal.rename_C, Sensors.dummy, EReal.sub_add_cancel]
  rfl

variable {K A : Type} [Field K] [NumberField K] [Field A]

/-- Fixed roots and pricing data for a place and thermal coefficient. -/
private lemma datum [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (v : FinPlace K) {c : ℝ} (hc : 0 < c) :
    ∃ D : LocalData v.whole A v.resPrime.val,
      D.beta = c * dLog v.resPrime ∧
      ∀ t > 0, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
        D.Admissible t (p.atWhole ht) (H.pricing.comp (i.comp v.whole.subtype)) := by
  have hp := v.resPrime.property
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(v.resPrime.val : A)) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((v.resPrime.val : A)⁻¹ ^ (v.resPrime.val - 1)) (sq_pos_of_pos hp.pos)
  let D : LocalData v.whole A v.resPrime.val :=
    ⟨c, hc, i.comp v.whole.subtype, π, hπ, s, hs⟩
  refine ⟨D, mul_assoc .., fun t ht p ht' => ?_⟩
  refine ⟨ht, rfl, rfl, rfl, ?_, fun l _ h => p.upper l h⟩
  change Real.log (p.av _) = -(c * _) / _
  have h := p.av_map v.resPrime.val
  rw [map_natCast, FinPlace.abv_resPrime] at h
  rw [h, Real.log_rpow (inv_pos.mpr (by exact_mod_cast hp.pos)), Real.log_inv]
  ring

/-- Virtual covers suffice in the envelope comparison. -/
private lemma comparison
    [CharZero A] {L : Type} [Finite L]
    (V : View Plane L) (S T : Sensors (𝓞 K) L)
    (minus : T.I → Tent) (v : FinPlace K) (c : ℝ)
    (D : LocalData v.whole A v.resPrime.val) (hβ : D.beta = c * dLog v.resPrime)
    (cov : ∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) :
    D.Rel
      (fun P t => ((S.map v.toWhole).bose V).normPress P t T.masks
        (fun j => Signal.C (v.toWhole ∘ T.z j)))
      (fun P t => ((S.map v.toWhole).bose V).normPress P t (fun j => (minus j).mask)
        (fun j => Signal.C (v.toWhole ∘ T.z j))) := by
  intro ε hε
  choose α fin hs using cov
  choose n req δ pos cert geom using hs
  obtain ⟨Y, U, e, path, tags⟩ := Bose.VTag.realize
    (fun i : Σ j, α j => (cert i.1 i.2).2) (half_pos hε)
  have := path.finite
  have cover (j : T.I) :
      D.TagCover U (Signal.C (v.toWhole ∘ T.z j))
        (T.masks j).profile (minus j).mask.profile := by
    choose g htag hr using fun a => tags ⟨j, a⟩
    refine ⟨α j, fin j, n j, g, fun _ => δ j,
      fun a => ⟨(cert j a).1, htag a, pos j⟩, fun P => ?_⟩
    simp only [Sensors.masks, Tent.mask_profile]
    intro hp
    obtain ⟨a, hloss, hgt⟩ := geom j P hp
    refine ⟨a, ?_, hgt _ (hr a)⟩
    rw [hβ, mul_left_comm]
    exact hloss
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have rel := LocalData.EnvelopeLaw.compare D U T.masks (fun j => (minus j).mask)
    (fun j => Signal.C (v.toWhole ∘ T.z j)) (fun _ => .center _) T.neg cover
  filter_upwards [rel (ε / 2) (half_pos hε)] with t h P Q hadm
  rw [← add_halves ε, EReal.coe_add]
  apply Bose.Path.compare path hadm.pos
  simpa using h P Q hadm

/-- Thermal comparison via virtual covers and the local envelope law. -/
public theorem thermal : Thermal := by
  intro K A L _ _ _ _ _ _ H i V S T minus v c hpos cover ε hε
  let T' := { T with tent := minus }
  let Q := H.pricing.comp (i.comp v.whole.subtype)
  obtain ⟨D, hβ, adm⟩ := datum H i v hpos
  have : CharZero A := charZero_of_injective_ringHom i.injective
  have rel := comparison V S T minus v c D hβ cover
  have lim := Sensors.Law.tendsto (S ++ T') V (H.global i)
  filter_upwards [barFilter_pos, (rel (ε / 2) (half_pos hε)).filter_mono barFilter_le,
    lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with t ht cmp hlim p ht'
  have h := cmp (p.atWhole ht') Q (adm t ht p ht')
  rw [balance S T V v.toWhole _ ht] at h
  erw [balance S T' V v.toWhole Q ht] at h
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  change (S ++ T).price V (p.pricing ht') t + S.dummy t ≤
    (S ++ T').price V (H.global i) t + S.dummy t + ε / 2 at h
  change (S ++ T').price V (H.global i) t ≤ _ + _ at hlim
  change _ ≤ (S ++ T').bar V (H.global i) + ε
  linarith only [h, hlim]

/-- Activation inequality, given the sensor, mask, and local comparison laws. -/
public theorem law : Law :=
  law_of_thermal thermal

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
