/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Folio
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Pay
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.ExtendPay
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowProviders
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowAPI.Consequences

/-! # Consequences of `PayAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace
open Witt

variable {p : Nat.Primes} {D D' : Type} [AddCommGroup D] [AddCommGroup D']

section
variable {S : Scene} (F : Frame S) {α : Type} [Finite α] [Nonempty α]
variable (x : F.M) (f : α → D)
variable {l k : Folio p D F.M}

lemma ask_weaken (hl : l.OK) (hk : k.OK)
    (e : ∀ᵐ u ∂Λ F.M, (l.eval u).ker ≤ (k.eval u).ker) :
    ask F x f k ≤ ask F x f l := by
  refine (le_add_of_nonneg_left (token_nn _)).trans ((PayAPI.pay F x f hl hk).trans ?_)
  rw [integral_eq_zero_of_ae,map_zero,add_zero]
  filter_upwards [e] with u hu
  simp [Rows.len, Rows.ker_append,inf_eq_left.mpr hu]

lemma ask_eq (hl : l.OK) (hk : k.OK)
    (e : ∀ᵐ u ∂Λ F.M, (l.eval u).ker = (k.eval u).ker) :
    ask F x f l = ask F x f k :=
  le_antisymm (ask_weaken F x f hk hl (e.mono fun _ => Eq.ge))
    (ask_weaken F x f hl hk (e.mono fun _ => Eq.le))

/-- Pay difference for a kernel inclusion. -/
lemma ask_raise (hl : l.OK) (hk : k.OK)
    (e : ∀ᵐ u ∂Λ F.M, (k.eval u).ker ≤ (l.eval u).ker) :
    ask F x f l + ask F x f k ≤ ask F x f l +
      cash ((∫ u, (k.eval u).len ∂Λ _) - ∫ u, (l.eval u).len ∂Λ _) := by
  rw [← integral_sub hk.len_integrable hl.len_integrable]
  apply (PayAPI.pay F x f hl hk).trans
  apply le_of_eq
  congr 2
  apply integral_congr_ae
  filter_upwards [e] with u hu
  simp [Rows.len, Rows.ker_append,inf_eq_right.mpr hu]

end

end OAI.NumberTheory.BSD.RADCOM.Dusk
