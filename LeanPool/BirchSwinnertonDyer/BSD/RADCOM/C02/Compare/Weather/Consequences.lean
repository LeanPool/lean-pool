/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Wind
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Hit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Weather
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Double
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Drift

/-! # Consequences of `DoubleAPI`, `WeatherAPI` -/

public section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

private lemma double_ctrl (D : Deck) (p : Nat.Primes) [Finite ξ] [Nonempty ξ]
    [Finite β] [Nonempty β] (o d e : Base) (x : ξ → β) (k : ℝ) :
    ∃ B, ∀ t : ℝ, 0 < t →
      double D p o d e x 1 t ≤ double D p o d e x 1 k + cash B := by
  let a := dist ((1:ℝ) • (o + k • d)) o * Real.log (Nat.card (Set.range x))
  refine ⟨1 * k * Play.bias β d e + a, fun t ht => le_trans (b := badge D p o x) ?_ ?_⟩
  · rw [← Function.id_comp x, ← grab_double, ← grab_badge]
    exact (grab x).monotone' (DoubleAPI.copy D p β o d e ht)
  · rw [double, add_assoc (_+_), ← map_add, neg_add_cancel_left]
    exact (badge_move _ _ x).trans
      (add_le_add (le_add_of_nonneg_right Token.nonneg) le_rfl)

private lemma build_ward {v : FinPlace F} {g : Day D.S v.1}
    (w : Weather v g) : Ward v g where
  stamps := w.stamps
  double_price := DoubleAPI.price g
  double_cut o d e x k hk := by
    obtain ⟨B,h⟩ := double_ctrl D v.1 o d e x k
    exact fade_day g _ (w.move_double o d e x) hk B h
  thump_cut {ξ} _ _ {q} hq x o d hd k hk :=
    fade_day g _ (w.move_thump q x o d) hk _ fun t ht =>
      (thump_ctrl v hq x o d hd ht).2.trans
        (add_le_add (thump_ctrl v hq x o d hd hk.1).1 le_rfl)

instance wardAPI : WardAPI where
  day G v j := build_ward (WeatherAPI.day G v j)

end OAI.NumberTheory.BSD.RADCOM.CT
