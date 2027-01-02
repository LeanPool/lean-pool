/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Alias.BaseInverse
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strict.Proof

/-!
# Raw coherent base change

Given strict generic p and strict section q preserving length, form raw
coherent category keeping C and taking generic functor qη. Present anew
by Strictifier, and construct map back over p.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet Ob Arr

variable {W : Coh} [W.Strict]
variable {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
  [G.Tag] [G.Length] [G.Ranked] [G.ProductLength]

section
variable (q : W.G.Map G) [q.Total] [q.PP] [q.Sym] [q.LengthPreserving]

/-- The raw coherent category over `G` with the same coherent category `C` as `W` and generic
functor `q.comp W.η`. -/
def raw : Over G where
  C := W.C
  η := q.comp W.η
  charge := W.charge
  Bundle := W.Bundle
  bundle_iff A := by
    have := q.reflects_of_length
    rw [W.bundle_iff]
    apply forall_congr' fun U => forall_congr' fun u => ?_
    rw [Map.comp_cut, ← q.cut_bot, q.cut_injT (W.η.cut_le_fullT u) bot_le]
  pos A := by
    rwₒ [Map.comp_ob, q.rk_ob]
    exact W.over.pos A
  torsion A := by
    obtain ⟨_, u, e, b⟩ := W.exists_torsion A
    exact ⟨_, u, by rw [Map.comp_cut, e, Map.cut_bot], b⟩
  cover := W.exists_cover
  one := W.bundle_one
  mul := Bundle.mul
  flat := Bundle.flat
  d_mul h B := by
    rwₒ [Map.comp_ob, Map.comp_ob, q.rk_ob, q.rk_ob]
    exact W.d_mul h B
end

theorem raw_base
    (p : G.Map W.G) [p.Total] [p.PP] [p.Sym] [p.Strict] [p.LengthPreserving]
    (q : W.G.Map G) [q.Total] [q.PP] [q.Sym] [q.Strict]
    (e : p.comp q = W.G.idMap) :
    ∃ (O : Over G) (_ : O.coh.Strict) (F : Map O.coh W), F.Over p ∧ F.c.IsEquiv := by
  have obj (X) : p.ob (q.ob X) = X := congrArg (fun f => f.ob X) e
  have arr (f) : p.arr (q.arr f) = f := congrArg (fun t => t.arr f) e
  have : q.LengthPreserving :=
    .of_rk fun X _ => by rwₒ [← p.rk_ob (X := q.ob X), obj]
  obtain ⟨R⟩ := Strictifier.present (raw q).coh
  refine ⟨R.o, R.strict, ?_⟩
  let := R.strict
  let J : W.C.Map R.o.coh.C := R.c
  let : J.Total := R.ct
  let : J.PP := R.cp
  let : J.Sym := R.cs
  have : J.IsEquiv := R.ce
  refine Forward.inverse (J := J) {
    rk := fun X => p.rk_ob (by wt)
    bun := R.bundle
    deg := R.d
    ob := fun A => (congrArg p.ob (R.eta_ob A)).trans (obj (W.η.ob A))
    arr := fun f => (congrArg p.arr (R.eta_arr f)).trans (arr (W.η.arr f))
    unit := ?_
    split := ?_
  }
  · refine (congrArg p.arr R.eta_unit).trans ?_
    change p.arr (q.comp W.η).unit = 1
    rwₒ [Map.unit_eq_one, Map.arr_one]
  · intro A B
    refine (congrArg p.arr (R.eta_split A B)).trans ?_
    change p.arr ((q.comp W.η).split A B) = _
    rwₒ [Map.split_id, Map.arr_id, Map.ob_mul, Map.comp_ob, Map.comp_ob, obj, obj]

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
