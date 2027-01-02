/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.IntegralAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Arrow
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enhanced
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.ProveEnhanced
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveIntegral

/-! # Consequences of `Enhanced` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

open OAI.NumberTheory.BSD.RADCOM.First

variable {f : Value A B}

namespace Sys
variable
    {ι : Type} {ν : ι → ℝ} (S : Sys s ν) [S.FullEA]

/-- The arrow associated to a quasi-additive label map. Pull on cuts acts
contravariantly. -/
def quasiArrow (hf : Quasi f) : Arrow (S.arith B) (S.arith A) where
  map := pullObj f
  comap := pushObj f
  gap_map := hf.gap_pullObj_pushObj
  pay x y := by
    simpa only [Finset.sum_empty, ENNReal.ofReal_zero, add_zero] using
      S.enhanced hf x y ∅ (fun _ => 0) (fun _ _ => le_rfl)
  loc _ := hf.winPull
  loc_widen _ _ _ _ _ := Win.ext rfl
  loc_red v t x := by
    change pull 0 f ((S.arith B).spec v x t) ≤ (S.arith A).spec v (pullObj f x) t
    rcases le_total 0 t with ht | ht
    · exact S.include_spec hf _ _ ht
    rw [((S.arith B).isSpec v).nonpos _ ht, ((S.arith A).isSpec v).nonpos _ ht]
    simpa using (hf.pull_anchor (G := S.L v) 0).le
  det := S.enhanced hf

lemma quasiArrow_map (hf : Quasi f) (x : (S.arith B).L) :
    (S.quasiArrow hf).map x = pullObj f x :=
  rfl

lemma quasiArrow_comap (hf : Quasi f) (y : (S.arith A).L) :
    (S.quasiArrow hf).comap y = pushObj f y :=
  rfl

lemma quasiArrow_loc (hf : Quasi f) (v t) :
    (S.quasiArrow hf).loc v t = hf.winPull t :=
  rfl

end Sys
end OAI.NumberTheory.HeckeWeil.Ent
