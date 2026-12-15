/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.ProbeAngular
public import LeanPool.BealConjecture.Cone.Costs

/-! # Probe Splice in the Probe Calculus development -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable {P Q R : Probe L I X}
namespace Probe

open World

open scoped Classical in
theorem patch_le (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) : P.patch Q ≤ Q :=
  fun _ _ hx => (has_patch h).mpr ⟨0,has_zero, by simpa using hx⟩

open scoped Classical in
theorem res_patch (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    (P.patch Q).res J = P ⊓ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_patch h, has_inf]
  simp only [has_res h]
  constructor
  · rintro ⟨ht,y,hp,hq⟩
    exact ⟨y,hp,ht.sub hp.typed,hq⟩
  · rintro ⟨y,hp,ht,hq⟩
    exact ⟨by simpa using ht.add hp.typed, y,hp,hq⟩

open scoped Classical in
theorem len_patch (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    (P.patch Q).len = Q.len - (Q.res J).len + ((P.patch Q).res J).len := by
  have ha : P.ask Q (fun _ => .id _) = P ⊔ Q.res J := by
    refine ext fun W x => ?_
    rw [has_ask_id h, has_sup, has_res h]
    exact ⟨fun hx => ⟨hx.1,hx.1.typed,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩
  rw [res_patch _ _ h]
  have add : (P ⊔ Q.res J).len + (P.patch Q).len = P.len + Q.len := by
    rw [← ha]
    exact len_ask_add_tr _ _ _ h
  linear_combination (norm := abel) add - len_sup_add_len_inf P (Q.res J)

open scoped Classical in
theorem res_patch_bisect (P : Probe L J X) (Q : Probe L I X) (h : I.Bisect J K) :
    (P.patch Q).res K = Q.res K := by
  apply eq_of_len (res_mono h.right_le (patch_le _ _ h.left_le))
  have e := len_patch P Q h.left_le
  rw [len_bisect _ h, len_bisect Q h, add_sub_cancel_left, add_comm] at e
  exact add_right_cancel e

theorem res_surjective (h : J ≤ I) :
    Function.Surjective (fun P : Probe L I X => P.res J) :=
  fun P => ⟨mk I P.rep, (mk_res _ h).symm.trans (mk_rep P)⟩

open scoped Classical in
theorem splice (P : Probe L J X) (Q : Probe L K X) (h : I.Bisect J K) :
    ∃ R : Probe L I X, R.res J = P ∧ R.res K = Q := by
  obtain ⟨P,rfl⟩ := res_surjective h.left_le P
  obtain ⟨Q,rfl⟩ := res_surjective h.right_le Q
  refine ⟨(P.res J).patch ((Q.res K).patch (P ⊔ Q)), ?_, ?_⟩
  · rw [res_patch _ _ h.left_le, res_patch_bisect _ _ h.symm]
    exact inf_eq_left.mpr (res_mono h.left_le le_sup_left)
  · rw [res_patch_bisect _ _ h, res_patch _ _ h.right_le]
    exact inf_eq_left.mpr (res_mono h.right_le le_sup_right)

open scoped Classical in
/-- Surgery on an arbitrary subsector. -/
theorem surgery (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    ∃ R : Probe L I X, R.res J = P ∧ ∀ K ≤ I, J.Apart K → R.res K = Q.res K := by
  induction h using Sector.subsector_induction with
  | self => exact ⟨P,res_self _,fun _ k ha => (ha.symm.not_le k).elim⟩
  | @split I I' K s h he ih =>
    obtain ⟨R,rj,rk⟩ := ih (Q.res I')
    obtain ⟨S,si,sk⟩ := splice R (Q.res K) s
    refine ⟨S, by rw [← res_res _ s.left_le h, si, rj], fun U hu ha => ?_⟩
    rcases he U hu ha with hu' | hu'
    · rw [← res_res _ s.left_le hu', si, rk _ hu' ha, res_res _ s.left_le hu']
    · rw [← res_res _ s.right_le hu', sk, res_res _ s.right_le hu']

open scoped Classical in
theorem res_inf (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊓ Q).res J = P.res J ⊓ Q.res J := by
  refine le_antisymm (le_inf (res_mono h inf_le_left) (res_mono h inf_le_right)) ?_
  obtain ⟨R,rj,rk⟩ := surgery (P.res J ⊓ Q.res J) (P ⊓ Q) h
  rw [← rj]
  exact res_mono h (le_inf
    (le_of_res h (rj.le.trans inf_le_left) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_left)))
    (le_of_res h (rj.le.trans inf_le_right) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_right))))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
