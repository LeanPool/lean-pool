/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Batch
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.API.Mix

/-! # Parcels of selected keys -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

open FiniteEnum

namespace Parcel
variable {F : Frame} (s : Finset (letters F).Key)

open scoped Classical in
/-- The product shape of the target shapes of the keys indexed by `s`. -/
abbrev src := Shape.pi fun i => (emb s i).tag.a

open scoped Classical in
/-- The product bundle of the lots of the keys indexed by `s`. -/
@[implicit_reducible] def load : Bundle F.C.tokens (src s) :=
  letI := Fintype.ofFinite (Seq s)
  .pi fun i => (emb s i).tag.lot

open scoped Classical in
/-- The reindexing of the stockroom context to the context of `load s`, from the product view. -/
@[implicit_reducible] def view : (stockroom none s).c.Reindex (load s).ctx :=
  letI := Fintype.ofFinite (Seq s)
  (Bundle.piView fun i => (emb s i).tag.lot).symm

open scoped Classical in
/-- The family of projections from `src s` to the shape of each key, zero off the range of the
embedding. -/
def select : (j : (letters F).Key) → (src s).Hom j.tag.a :=
  scatter (emb s) fun i => LinearMap.proj i

open scoped Classical in
/-- The additive map from expressions to homomorphisms out of `src s`, summing each coefficient
composed with `select s j`. -/
def dataMap {t : (letters F).Target} : (letters F).Expr t →+ (src s).Hom t.a :=
  DFinsupp.sumAddHom fun j => {
    toFun c := c.1.comp (select s j)
    map_zero' := rfl
    map_add' _ _ := rfl }

variable {t : (letters F).Target} (x : (letters F).Expr t)

open scoped Classical in
theorem take (j : (letters F).Key) (u : (stockroom none s).c.Ω) (r) :
    j.tag.r.cast (racked none s j ((stockroom none s).code u)) r =
      select s j ((view s).b u r) := by
  by_cases m : j ∈ s
  · obtain ⟨i,rfl⟩ := hits s m
    rw [racked_at,select,scatter_range]
    exact congrFun ((emb s i).tag.r.cast_code (u i)) r
  · rw [racked_off _ _ m,select,scatter_off]
    · simp
    · rintro ⟨i,rfl⟩; exact m (emb_mem ..)

open scoped Classical in
@[simp] theorem label (u : (stockroom none s).c.Ω) :
    ((racked none s).render x ((stockroom none s).code u)).1 =
      liftHom (dataMap s x) ((view s).b u) := by
  funext r; rw [liftHom_apply]
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i c x _ _ ih =>
    have e : dataMap s (DFinsupp.single i c : (letters F).Expr t) = c.1.comp (select s i) := by
      rw [dataMap,DFinsupp.sumAddHom_single]
      rfl
    simp only [map_add, Assign.render_single, AddMonoidHom.add_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, Prod.fst_add, Pi.add_apply, ih, e, LinearMap.add_apply,
        LinearMap.coe_comp, add_left_inj]
    exact congrArg c.1 (take s i u r)

variable (g : (letters F).Guard)

open scoped Classical in
/-- The product shape of the target shapes of the claims indexed by `g`. -/
abbrev testSrc := Shape.pi fun i => (emb g i).target.a

open scoped Classical in
/-- Wiring stacking all guard expressions (cold label channels). -/
def testMap : (src s).Hom (testSrc g) :=
  LinearMap.pi fun i => dataMap s (emb g i).expr

open scoped Classical in
/-- The event of the claim `c` at `u`: the data map of its expression, lifted and read through the
view. -/
def event (c : (letters F).Claim) (u : (stockroom none s).c.Ω) :=
  liftHom (dataMap s c.expr) ((view s).b u)

open scoped Classical in
/-- The result at `u`: the test map of `g`, lifted and read through the view. -/
def result (u : (stockroom none s).c.Ω) := liftHom (testMap s g) ((view s).b u)

open scoped Classical in
theorem ties :
    Ties (((racked none s).panel none g).pull (stockroom none s).code)
      (Test.exact 1 (result s g)) := by
  simp only [Assign.panel,Test.sum_pull,Assign.probe,ping_none,
    Test.exact_pull,Function.comp_def,label]
  change Ties (∑ c ∈ g, Test.exact 1 (event s c)) _
  apply Ties.both
  · apply Test.sum_le.mpr; intro c m
    obtain ⟨i,rfl⟩ := hits g m
    refine Test.exact_le.mpr fun _ _ h => funext fun r =>
      congrFun (congrFun (h.eq (f:=result s g) le_rfl) r) i
  · refine Test.exact_le.mpr fun _ _ h => funext fun r => funext fun i =>
      congrFun (h.eq (f:=event s (emb g i))
          (Test.le_sum (T:=fun c => Test.exact 1 (event s c)) (emb_mem g i))) r

open scoped Classical in
theorem represent {a : Shape F.g} (x : (letters F).Expr (port F a)) :
    ((racked none s).mold none g x).Same
      (((Kiln.glass (load s) none 0).ker (testMap s g)).map (dataMap s x)) := by
  refine ⟨view s,fun i => rfl,?_,fun u => label s x u⟩
  simp only [Assign.mold,Mold.map,Mold.ker,Mold.stamp,Kiln.glass,zero_add,Test.pull_id]
  exact ties s g

end Parcel
end OAI.NumberTheory.EllipticRank.Forge
