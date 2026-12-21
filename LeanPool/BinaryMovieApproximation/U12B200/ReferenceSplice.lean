/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B169.IntegratedAffinity

/-! Chronological finite fibers of the exact CP38 common reference.
Joining retained state/hold pairs preserves the product reference,
and carries the actual edge across each join explicitly. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory U12B169
open scoped ENNReal
noncomputable section



variable {X : Type*} [MeasurableSpace X]

open scoped Classical in
/-- Length index for appending two nonempty traces without identifying their adjacent entries. -/
abbrev joined (a b : ℕ) := a+1+b

open scoped Classical in
/-- Concatenate traces in chronological order, retaining both states at the join. -/
def join {a b : ℕ} (z : Trace X a) (w : Trace X b) : Trace X (joined a b) :=
  Fin.append (m:=a+1) (n:=b+1) z w

open scoped Classical in
omit [MeasurableSpace X] in
theorem join_left {a b : ℕ} (z : Trace X a) (w : Trace X b) (i : Fin (a + 1)) :
    join z w (Fin.castAdd (b+1) i)=z i := Fin.append_left (m:=a+1) (n:=b+1) z w i

open scoped Classical in
omit [MeasurableSpace X] in
theorem join_right {a b : ℕ} (z : Trace X a) (w : Trace X b) (i : Fin (b + 1)) :
    join z w (Fin.natAdd (a+1) i)=w i := Fin.append_right (m:=a+1) (n:=b+1) z w i

open scoped Classical in
omit [MeasurableSpace X] in
theorem join_head {a b : ℕ} (z : Trace X a) (w : Trace X b) :
    join z w 0=z 0 := join_left z w 0

open scoped Classical in
omit [MeasurableSpace X] in
theorem join_last {a b : ℕ} (z : Trace X a) (w : Trace X b) :
    join z w (Fin.last (joined a b))=w (Fin.last b) := join_right z w (Fin.last b)

open scoped Classical in
/-- Measurable equivalence between a pair of fixed-length traces and their concatenation. -/
def joinE (a b : ℕ) : Trace X a×Trace X b ≃ᵐ Trace X (joined a b) where
  toEquiv := Fin.appendEquiv (a+1) (b+1)
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun p : Trace X a×Trace X b=>join p.1 p.2 i)
    refine Fin.addCases (m:=a+1) (n:=b+1) (fun j=>?_) (fun j=>?_) i
    · simpa only [join_left,Function.comp_def] using
        ((measurable_pi_apply j).comp measurable_fst : Measurable (fun p :
          Trace X a×Trace X b=>p.1 j))
    · simpa only [join_right,Function.comp_def] using
        ((measurable_pi_apply j).comp measurable_snd : Measurable (fun p :
          Trace X a×Trace X b=>p.2 j))
  measurable_invFun :=
    (Measurable.of_eval fun j=>measurable_pi_apply (Fin.castAdd (b+1) j)).prodMk
      (Measurable.of_eval fun j=>measurable_pi_apply (Fin.natAdd (a+1) j))

open scoped Classical in
theorem join_equiv_apply {a b : ℕ} (z : Trace X a) (w : Trace X b) :
    joinE a b (z,w)=join z w := rfl

variable [Fintype X] [MeasurableSingletonClass X]

omit [Fintype X] in
open scoped Classical in
/-- Exact reference splitting at a known chronological cut.
This only factors counting/Lebesgue, not the actual path law. -/
theorem join_preserving [Finite X] (a b : ℕ) :
    MeasurePreserving (joinE (X:=X) a b) ((ref a).prod (ref b)) (ref (joined a b)) := by
  classical
  let := Fintype.ofFinite X
  refine ⟨(joinE a b).measurable,?_⟩
  unfold ref
  have h : SigmaFinite (holdBase (X:=X)) := by unfold holdBase;infer_instance
  refine (Measure.pi_eq fun S mS=>?_).symm
  rw [Measure.map_apply (joinE a b).measurable (MeasurableSet.univ_pi mS)]
  have e : (joinE (X:=X) a b) ⁻¹' (univ.pi S)=
      (univ.pi fun j=>S (Fin.castAdd (b+1) j))×ˢ
      (univ.pi fun j=>S (Fin.natAdd (a+1) j)) := by
    ext p
    rcases p with ⟨v,w⟩
    change join v w∈univ.pi S ↔ _
    simp only [mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · intro g
      exact ⟨fun i=>by simpa [join_left] using g (Fin.castAdd (b+1) i),
        fun i=>by simpa [join_right] using g (Fin.natAdd (a+1) i)⟩
    · rintro ⟨u,v'⟩ i
      exact Fin.addCases (m:=a+1) (n:=b+1) (fun j=>by simpa [join_left] using u j)
        (fun j=>by simpa [join_right] using v' j) i
  rw [e,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi]
  exact (Fin.prod_univ_add (a:=a+1) (b:=b+1) (fun i=>holdBase (S i))).symm

open scoped Classical in
/-- Concatenate the left, middle, and right trace segments in order. -/
def joinThree {a m b : ℕ} (z : Trace X a) (v : Trace X m) (w : Trace X b) :
    Trace X (joined (joined a m) b) :=
  join (join z v) w

omit [Fintype X] in
open scoped Classical in
/-- Equality for every measurable nonnegative test of the joined
chronological record, with three complete reference factors. -/
theorem three_ref_integral [Finite X] {a m b : ℕ}
    {F : Trace X (joined (joined a m) b) → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ z,F z ∂ref (joined (joined a m) b))=
      ∫⁻ l,∫⁻ c,∫⁻ r,F (joinThree l c r) ∂ref b ∂ref m ∂ref a := by
  classical
  let := Fintype.ofFinite X
  let e := joinE (X:=X) (joined a m) b
  rw [←(join_preserving (X:=X) (joined a m) b).map_eq,
    lintegral_map mf e.measurable]
  have h1 : Measurable (fun p : Trace X (joined a m)×Trace X b=>F (e p)) := mf.comp e.measurable
  rw [lintegral_prod _ h1.aemeasurable]
  let f := joinE (X:=X) a m
  have mm : Measurable (fun v : Trace X (joined a m)=>∫⁻ r,F (join v r) ∂ref b) :=
    (mf.comp e.measurable).lintegral_prod_right'
  change (∫⁻ v : Trace X (joined a m),∫⁻ r,F (join v r) ∂ref b ∂ref (joined a m))=_
  rw [←(join_preserving (X:=X) a m).map_eq]
  change (∫⁻ v : Trace X (joined a m),∫⁻ r,F (join v r) ∂ref b ∂Measure.map f ((ref a).prod
    (ref m)))=_
  rw [lintegral_map mm f.measurable]
  have mq : Measurable (fun p : Trace X a×Trace X m=>∫⁻ r,F (join (join p.1 p.2) r) ∂ref b) :=
    mm.comp f.measurable
  exact lintegral_prod _ mq.aemeasurable

end
end U12B200
