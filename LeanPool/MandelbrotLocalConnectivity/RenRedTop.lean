/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NoSizeB

/-! # The top theorem with fewer citations for `LitRen`

Compared with `mlc₄₂` (`MLC/TopHyp.lean`):
* `LitRen.Mil00bP` is replaced by `LitRen.Mil00bQ`: the field `rayPeriod` is proved
  (`LitRen.rayPeriod`);
* `LitRen.PortCopies` (`word`, `attached`) is replaced by `LitRen.AllCenters T` ([Lyu99, §5.1]:
  every superattracting parameter is the center of a copy of `T`) and `LitRen.WakeConv Φ R` (the
  "if" half of [Mil00b, Theorem 1.2] for a repelling orbit; the "only if" half is the field
  `wake`).

That each pair of periodic parameter rays with a common landing point belongs to a parabolic orbit
([Mil00b, Theorem 1.5, Corollaries 5.4, 5.5]) is proved from `AllCenters`
(`LitRen.Hyps.rootConv`), by the count of [Mil00b, Section 5]. -/

public section

open Set Filter Topology Metric Complex

namespace MLC
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize

section
variable {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} {𝒦 : List T.P → M → Set ℂ}

/--
the small Julia sets and the tuning maps for words whose last letter is not a satellite; as in
`NoSize.PrimCopySep.lit`, without its field `renorm` (which uses `LitRen`)
-/
lemma small_tuning (S : SmallP T 𝒦) (hC : CardSat T) (hT : TuningClassP T 𝒦)
    (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (hd : ∀ i x, ((T.τ i x : M) : ℂ) ∉ Card) :
    SmallJuliaSets T 𝒦 ∧ TuningClass T 𝒦 :=
  by
  have na : ∀ w i, ¬T.satellite i → ¬Attached T (w ++ [i]) := fun w _ hi =>
    not_attached hC hq hd w hi
  have off : ∀ {v y}, OffRoot T v y → OffRootP T v y := fun {v y} ho =>
    by
    rcases ho with ho | ho | ⟨w, i, rfl, hi⟩
    · exact .inl ho
    · exact .inr (.inl ho)
    · exact .inr (.inr (na w i hi))
  exact
    ⟨{  compact := fun v y ho => S.compact v y (off ho)
        conn := fun v y ho => S.conn v y (off ho)
        full := fun v y ho => S.full v y (off ho)
        zero_mem := fun v y ho => S.zero_mem v y (off ho)
        cyc := fun v y ho => S.cyc v y (off ho)
        meet := fun v y ho => S.meet v y (off ho)
        nested := fun w i y ho => S.nested w i y (off ho)
        conj := fun w y ho =>
          by
          obtain ⟨g, h1, h2, h3⟩ := S.conj w y (off ho)
          exact ⟨g, h1, h2, fun i x e ho' => h3 i x e (off ho')⟩
        prime := fun i hi => S.prime i (na [] i hi) }, fun w i hi => hT w i (na w i hi)⟩

end

end MLC
