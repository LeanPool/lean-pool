/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Stamp.Public

/-!
# A ternary network on a given stock
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Tensor

variable {S D : Type}

open scoped Classical in
/-- The layout with wire endpoints' pins at sites prescribed by e. -/
def rim (e : D → Bool → S) (q : D → ℕ) : Layout S (Pins q) :=
  Layout.pi fun i => Layout.pi fun t => Layout.atom (e i t) _

open scoped Classical in
/-- Demand layout. -/
def Request.layout (r : Request S D) := rim r.edge r.width

open scoped Classical in
lemma Request.rel (r : Request S D) (s : S) (x y : Pins r.width) :
    r.layout.rel s x y ↔ ∀ i t, r.edge i t = s → x i t = y i t := by
  simp [layout, rim, eq_comm]

open scoped Classical in
/-- Local signs contracting stock against demand pins. -/
structure Term (M : Market) (r : Request M.S D) where
  /-- The stock width assigned to each supply of the market. -/
  width : M.A → ℕ
  /-- The local sign at each site, depending on demand pins and stock. -/
  sign : M.S → Pins r.width → Stock width → SignType
  local_sign (s) {x x' y y'} : r.layout.rel s x x' → M.Sees s y y' →
    sign s x y = sign s x' y'

namespace Term

variable {M : Market} {r : Request M.S D} (T : Term M r)

open scoped Classical in
/-- Entry, unscaled. -/
def core (x : Pins r.width) : ℚ := ∑ y, ∏ s, (T.sign s x y : ℚ)

open scoped Classical in
lemma core_coeff (x) : Coeff (qty T.width) (T.core x) :=
  Coeff.sum (fun _ => Coeff.prod_zero (fun _ => Coeff.sign _)) (by
    rw [Nat.card_eq_fintype_card, stock_card, add_zero, Nat.clog_pow]; decide)

open scoped Classical in
/-- Scale all entries. -/
def mul (a : SignType) : Term M r where
  width := T.width
  sign s x y := M.here a s * T.sign s x y
  local_sign s _ _ _ _ h g := congrArg _ (T.local_sign s h g)

open scoped Classical in
lemma core_mul (a : SignType) (x) : (T.mul a).core x = (a : ℚ) * T.core x := by
  simp [core, mul, Finset.prod_mul_distrib, M.here_cast, Finset.mul_sum]
  rfl

open Market

variable [Fintype D]

open scoped Classical in
/-- Index the demand pins by a bitstring. -/
def index (r : Request S D) : Bits (2 * qty r.width) ≃ Pins r.width :=
  Fintype.equivOfCardEq (by rw [bits_card, pins_card])

open scoped Classical in
/-- An arbitrary ternary digit table broadcast on live wires. -/
def fallback (M : Market) (r : Request M.S D) (f : Pins r.width → SignType) : Term M r where
  width := M.publicLen (2 * qty r.width)
  sign s x y :=
    keep (audible s y)
      (let z := index r (hear s y); keep (r.layout.rel s x z) (M.here (f z) s))
  local_sign s _ _ _ _ h g := by
    rw [g.audible_eq, g.hear_eq]
    congr 1
    dsimp only
    congr 1
    exact propext ⟨fun j => r.layout.trans (r.layout.symm h) j,
      fun j => r.layout.trans h j⟩

open scoped Classical in
lemma core_fallback (f : Pins r.width → SignType) (x) :
    (fallback M r f).core x = (f x : ℚ) := by
  let F s z := keep (r.layout.rel s x z) (M.here (f z) s)
  refine (sum_broadcast (fun s b => F s (index r b))).trans ?_
  rw [Equiv.sum_comp (index r) (fun z => ∏ s, (F s z : ℚ)), Fintype.sum_eq_single x]
  · simp [F, keep, M.here_cast]
  · intro z ne
    obtain ⟨s, h⟩ := not_forall.mp (mt r.layout.separate (Ne.symm ne))
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [F, keep, h])

end Term

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
