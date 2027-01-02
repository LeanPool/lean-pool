/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Unique

/-! # Sparks and their panels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

open scoped Classical in
/-- The assignment on the bed of `j` that is the identity at `j` and zero elsewhere. -/
def spark {F : Frame} (v : V F) (j : (letters F).Key) : Assign (temper v j) :=
  Pi.single j (.id _)

open scoped Classical in
@[simp] theorem spark_self {F : Frame} (v : V F) (j : (letters F).Key) :
    spark v j j = .id _ := by simp [spark]

variable {z : Input} {ω : Oracle.Eye}

open scoped Classical in
/-- Free assignment on one variable. -/
@[internal] def coal (v : Mode z) (j : Key (abc z)) : Firing (fuel v j) := ★(spark v j)

open scoped Classical in
theorem free_coal (ω : Oracle.Eye) (v : Mode z) {j} (h : (stock z).OpenKey j) :
    (coal v j).Free ω v {j} := by
  have a := mirror_fuel ω v h
  refine ⟨a,⟨a.ready,fun i k => ?_⟩,fun q b => ?_⟩
  · by_cases e : i = j
    · subst i
      rw [show (coal v j).send v j = Link.refl _ from by standardize; simp]
      exact a
    · rw [show (coal v j).send v i = 0 from by standardize with e; exact Pi.single_eq_of_ne e _]
      exact Link.sink_zero a.ready (mirror_fuel ω v k).ready
  · refine ⟨_,b.2 j h,?_⟩
    standardize; intro k m; obtain rfl := Finset.mem_singleton.mp m
    simp [Assign.pre]

open scoped Classical in
theorem single_support {a : Target (abc z)} {j : Key (abc z)} {x : Expr a}
    (h : ★(∃ c, x = DFinsupp.single j c)) :
    x.support ≤ {j} := by
  standardize with h; obtain ⟨_,rfl⟩ := h
  intro i
  by_cases e : i = j <;> simp only [e, DFinsupp.mem_support_toFun, DFinsupp.single_apply,
      ↓reduceDIte, ne_eq, Finset.mem_singleton, implies_true, dite_eq_right_iff, not_forall,
      imp_false, not_exists, Decidable.not_not]; exact fun h => (e h.symm).elim

open scoped Classical in
theorem good_single {a : Target (abc z)} {j} (h : (stock z).OpenKey j) {x : Expr a}
    (l : x.support ≤ {j}) : (stock z).Good x :=
  ⟨(stock z).fits_down ⟨inferInstance,by simpa⟩ l,fun _ _ _ => trivial⟩

open scoped Classical in
/-- The panel of `g` at the spark of `j` dominates the panel of `k` at the spark of `j`, pulled back
along the code. -/
@[internal] def sparks (v : Mode z) (j : Key (abc z)) (g k : Guard (abc z)) :=
  ★((((spark v j).panel v k).pull j.tag.r.code) ≤ ((spark v j).panel v g).pull j.tag.r.code)

open scoped Classical in
/-- Recoverability on variable's own source implies knowledge. -/
theorem sparks_knows {j} (h : (stock z).OpenKey j) {v : Mode z} {g k}
    (hg : (stock z).Ok g) (sg : root g ≤ {j})
    (hk : (stock z).Ok k) (sk : root k ≤ {j}) (l : sparks v j g k) {o} :
    (Slice ω v).motor.Knows o g k := by
  apply Market.Knows.free hg hk
  change Firing.charge ω v (g ⊔ k) ≤ Firing.charge ω v g
  have a := free_coal ω v h
  have b := a.ok.1
  rw [a.charge_eq (hg.sup hk) (by simp [sg,sk]), a.charge_eq hg sg]
  refine sub_le_sub ?_ le_rfl
  exact (((coal v j).good_panel _ b (hg.sup hk)).record ω).mono
    (((coal v j).good_panel _ b hg).record ω) (by
      standardize with l
      rw [Slab.scene_play,Slab.scene_play]
      refine add_le_add le_rfl ((Test.pull_mono (Assign.panel_union _ _ _ _).le _).trans ?_)
      rw [Test.add_pull]
      exact Test.add_le.mpr ⟨le_rfl,l⟩)

end OAI.NumberTheory.EllipticRank.Forge
