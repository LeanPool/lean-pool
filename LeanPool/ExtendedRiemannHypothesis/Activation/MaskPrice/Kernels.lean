/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

import LeanPool.ExtendedRiemannHypothesis.Pressure.Sector.Proof
import LeanPool.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import LeanPool.ExtendedRiemannHypothesis.Activation.MaskPrice.Product
import LeanPool.ExtendedRiemannHypothesis.Activation.Extraction.Decode
import LeanPool.ExtendedRiemannHypothesis.Pressure.Bose.Coeff
import LeanPool.ExtendedRiemannHypothesis.Label.CenteredPrice
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Flat.Geometry

/-!
# Copying and decoding in the presence of masks

The pressure kernel calculation handles a label contraction which
gets rid of a hub label and produces a new copy, without changing
any other Bose data.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

attribute [local instance] Graded.law

attribute [local instance] Mask.law

variable {R K L C J : Type} [CommRing R] [Field K] [Finite L] [Fintype C]
    (P : Pricing R K) (hp : ∀ x, P.v x ≤ 1)

include hp

open scoped Classical in
private lemma press_decode {X : Type} [Finite X]
    (T : Bose R L X) (t : ℝ)
    (V : View Plane L) (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (hV : T.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    T.press P t ≤ ((T.comap Prod.fst).setLabel W).press P t := by
  refine Graded.pressure_decode P.price hp _ _ rfl rfl rfl ?_ V s g hW hV A D hD hdecode
  intro l c
  have h := (T.map P.map).powers_comap (Prod.fst : L × C → L)
  ext d
  dsimp [Bose.graded]
  congr 3
  exact congrFun (h d.2) (l, c)

variable [Nonempty L] {t : ℝ} (ht : 0 < t) (V : View Plane L)
    {α : Type} [Finite α] {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)

include ht hM

open scoped Classical in
public lemma Pricing.maskPrice_decode [Nonempty C]
    (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    P.maskPrice t (V ⊔ View.copy s g) M x ≤
      P.maskPrice t W M (fun i => x i ∘ Prod.fst) := by
  let := Fintype.ofFinite α
  let U := V ⊔ View.copy s g
  have h := press_decode P hp (U.maskBose M x) t V W s g hW le_rfl A D hD hdecode
  rw [View.comap_maskBose] at h
  change _ ≤ (W.maskBose M (fun i => x i ∘ Prod.fst)).press P t at h
  rwa [P.press_maskBose ht U hM, P.press_maskBose ht W hM, EReal.coe_le_coe_iff,
    add_le_add_iff_right] at h

open scoped Classical in
omit hp ht hM in
public lemma Price.center_atom {v : AbsoluteValue K ℝ}
    (p : PlanePrice v) (s : Plane) (J : Type) [Finite J] :
    p.center (View.atom s J) = ‖s‖ * Real.log (Nat.card J) := by
  rw [View.atom, ← View.copies_singleton, p.center_copies,
    Flat.Cap.width_pair, dist_zero_left]

open scoped Classical in
/-- Adding a copy at worst adds a wire, independently of masks. -/
public lemma Pricing.maskPrice_copy [Finite J] (s : Plane) (g : L → J) :
    P.maskPrice t (V ⊔ View.copy s g) M x ≤
      P.maskPrice t V M x + ‖s‖ * Real.log (Nat.card J) := by
  let := Fintype.ofFinite J
  have : Nonempty J := Nonempty.map g inferInstance
  rw [← P.price.center_atom, ← P.maskPrice_prod_labels ht V _ hM x]
  refine P.maskPrice_decode hp ht V hM x _ s g le_sup_left
    (fun (l, c) => if g l = c then 1 else 0)
    (fun (_, c) j => if c = j then 1 else 0) ?_ ?_
  · intro _ _ h
    exact congrArg (fun c : J => fun j => if c = j then (1 : K) else 0) (h.2 rfl)
  · intro l j
    simp

end OAI.NumberTheory.ExtendedRiemannHypothesis
