/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.OddDescent

/-! # Radical Tower

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open Polynomial IntermediateField
noncomputable section
theorem radical_tower {J : Type} [Finite J] (S : Subfield ℂ) (x : ℂ) (hx : x ∈ S)
    {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (hold : Rigid S x p)
    (l : J → ℂ) (sq : ∀ i, l i ^ 2 ∈ S) :
    ∃ H : Subfield ℂ, S ≤ H ∧ (∀ i, l i ∈ H) ∧ Rigid H x p := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  have step (s : Finset J) : ∃ H : Subfield ℂ, S ≤ H ∧ (∀ i ∈ s, l i ∈ H) ∧ Rigid H x p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S,le_rfl,by simp,hold⟩
    | @insert i s _ ih =>
      obtain ⟨H,inc,done,rig⟩ := ih
      let d : H := ⟨(l i)^2,inc (sq i)⟩
      let P : H[X] := X^2-C d
      have mon : P.Monic := monic_X_pow_sub_C _ (by decide)
      have deg : P.natDegree ≤ 2 := by simp [P]
      have rt : aeval (l i) P = 0 := by
        simp only [P, map_sub, map_pow, aeval_X, aeval_C]
        exact sub_self _
      let T := (H⟮l i⟯).toSubfield
      have HT : H≤T := fun b hb => (H⟮l i⟯).algebraMap_mem ⟨b,hb⟩
      refine ⟨T,inc.trans HT,?_,rigid_adjoin_quad H x (inc hx) hp odd rig (l i) P mon deg rt⟩
      intro j hj; rcases Finset.mem_insert.mp hj with rfl|hj
      · exact subset_adjoin H _ (Set.mem_singleton _)
      · exact HT (done _ hj)
  obtain ⟨H,inc,done,rig⟩ := step Finset.univ
  exact ⟨H,inc,fun i => done _ (Finset.mem_univ _),rig⟩

/-- One distinguished exponential furnishes a rational parameter. Its
quadratic inverse equation forces it transcendental and keeps the height
extension of odd-coprime degree. -/
theorem reciprocal_base (F : Subfield ℂ) (t x : ℂ) (tr : Transcendental F t)
    (P : F⟮x⟯[X]) (mon : P.Monic) (deg : P.natDegree ≤ 2) (rt : aeval t P = 0)
    {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ S : Subfield ℂ, F ≤ S ∧ x∈S ∧ t∈S ∧ Rigid S x p := by
  let A := F⟮x⟯
  have tx : Transcendental F x := by
    intro ax
    let := isAlgebraic_adjoin_simple ax.isIntegral
    have it : IsAlgebraic A t := (show IsIntegral A t from ⟨P,mon,rt⟩).isAlgebraic
    exact tr (it.restrictScalars F)
  have hx : x∈A := subset_adjoin _ _ (Set.mem_singleton _)
  let S := (adjoin A {t}).toSubfield
  have inc : A.toSubfield ≤ S := fun a ha => (adjoin A {t}).algebraMap_mem ⟨a,ha⟩
  refine ⟨S,fun a ha => inc (A.algebraMap_mem ⟨a,ha⟩),inc hx,subset_adjoin _ _ (Set.mem_singleton
    _),?_⟩
  exact rigid_adjoin_quad A.toSubfield x hx hp odd (rigid_variable F x tx hp.pos) t P mon deg rt
end
end C179F
