/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Lift
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.TailSupport
import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Spike
import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Flat
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Displ
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ScoreProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Strike

/-! # Basic invariance properties of lifts -/

public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift

open OAI.NumberTheory.HeckeWeil AR Ent G

variable {s : Scale} {P : Type} {ν : P → ℝ} {S : Sys s ν} {T : Stage ν}
  {A : Reg s} (g : GaussianLift S T)

lemma gen_size (x : S.G A) : size (g.gen x) = size x := by
  rw [size, ← g.gen.zero, g.gen.dist]; rfl

lemma loc_size (v) (x : S.L v A) : size (g.loc v x) = size x := by
  rw [size, ← (g.loc v).zero, (g.loc v).dist]; rfl

lemma gen_pair (x y : S.G A) : pair (g.gen x) (g.gen y) = pair x y := by
  rw [pair, gen_size, gen_size, g.gen.dist]; rfl

lemma gen_dil (t : ℝ) (x : S.G A) : g.gen (dil t x) = dil t (g.gen x) :=
  similarity_dil (c := 1) g.gen.zero (by simp) ..

lemma gen_chord (x y : S.G A) (t) :
    g.gen (chord x y t) = chord (g.gen x) (g.gen y) t :=
  similarity_chord (c := 1) (by simp) ..

lemma gen_charge (v) (x : S.G A) (z : S.L v A) :
    charge (T.R v) (g.gen x) (g.loc v z) = charge (S.R v) x z := by
  simp only [charge, rayPair, ← gen_dil, ← g.solar, loc_size, Site.dist]

private lemma normal_prox (x : S.G A) (t : ℝ) (ht : 0 < t) :
    Normal (Spike.prox T.h (g.gen x) t) := by
  have e := g.hn ν (fun v => (T.pos v).le) le_rfl ∅ (fun _ => 0) (dil t⁻¹ x)
  rw [gen_dil, aug_pair ν T.R, aug_empty] at e
  rw [Spike.prox_eq T.arith.btCost ht, ← e, ← gen_dil]
  exact g.normal _

open M.Gauss

lemma spike {x : S.G A} (hx : 0 < size x) (z : ℝ) :
    T.h (ind (cut (g.gen x) (z * size x))) =
      ↑(dens z / size x : ℝ) * S.h x := by
  rw [← g.gen_size] at hx ⊢
  rw [Spike.spike T.arith.btCost T.arith.nonneg (g.normal _) (normal_prox g _) hx,
    g.height_eq]

end OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift
