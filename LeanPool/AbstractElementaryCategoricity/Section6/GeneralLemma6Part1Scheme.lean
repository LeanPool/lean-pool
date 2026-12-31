/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra61sProfileCard
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra61sSameProfileDiag

/-!
- result: Lemma 6.1 (Parameter orbits for a scheme), for a working scheme whose shape may have
  specified maps
- excerpt: aec.tex 2578 "Fix an infinite σ. If χ > b + σ and χ^σ = χ, then, at every sufficiently
  closed level greater than χ, there are at most χ diagrams of σ-tuples over a fixed parameter
  tuple of length at most χ."
- note: the orbits are built through the scheme's presentation (Definition 5.2(2) "Every object at
  a level is isomorphic to a well-ordered presentation"; 5.2(3) "On term lists diagrams are
  natural"), as at aec.tex 3642 "A profile records the labels of v, its ordered supports, and their
  comparisons with the chosen representations of the projected parameters under consideration.
  There are at most χ profiles over at most χ parameters." `b` bounds the template labels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 6.1 for a working scheme** (aec.tex 2578). `Pd` is the scheme's presentation data
(Definition 5.2(2)) and `b` bounds its labels. At every eligible level above `χ`, the `σ`-tuples
of an object have at most `χ` diagrams over a parameter list of length at most `χ`.

Compared with `lemma_6_1` (`WorkingScheme.exists_parameter_orbit_reps`): that proof moves tuples
by vertexwise automorphisms from Lemma 4.5 and needs `hedge` (no specified maps), categoricity
and `AssemblesStructIso`; here the moves are order embeddings of a well-ordered presentation, so
they commute with the specified maps automatically, and the scheme clauses suffice. The two term
lists with one profile over the parameter support have one diagram (naturality), and the object
is a presentation up to a structural isomorphism (`diagram_iso`). -/
theorem general_lemma_6_1_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (Pd : TermPresentationData W)
    (σ χ b : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hpow : χ ^ σ = χ) (hb : b + σ < χ)
    (hlab : #(Σ v, Pd.fs.Lab v) ≤ b) :
    ∀ μ (hμ : μ ∈ W.eligible), χ < μ →
      ∀ (X : W.Object μ hμ) {ι ρ : Type u}, #ι ≤ σ → #ρ ≤ χ →
        ∀ params : ρ → Occurrence K S (W.asSystem hμ X),
          ∃ reps : Set (ι → Occurrence K S (W.asSystem hμ X)), #reps ≤ χ ∧
            ∀ xs, ∃ ys ∈ reps,
              W.DiagramEq (X := X) (Y := X) (Sum.elim xs params) (Sum.elim ys params) := by
  intro μ hμ hχμ X ι ρ hι hρ params
  classical
  have hσχ : σ ≤ χ := le_add_self.trans hb.le
  have hχinf : ℵ₀ ≤ χ := hσ.trans hσχ
  obtain ⟨I, _, _, _, hI, φ, hφ⟩ := Pd.onto hμ X
  have hbij := W.isStructIso_bijective _ _ φ hφ
  -- every occurrence of `X` is named by a term of the presentation
  have hrep : ∀ o : Occurrence K S (W.asSystem hμ X),
      ∃ t : SupportTerm (Pd.fs.Lab o.1) (Pd.fs.arity o.1) I,
        φ.onVertex o.1 (Pd.e hμ I hI o.1 (Pd.fs.realize o.1 t)) = o.2 := by
    intro o
    obtain ⟨y, hy⟩ := (hbij o.1).2 o.2
    obtain ⟨t, ht⟩ := Pd.fs.realize_surjective (I := I) o.1 ((Pd.e hμ I hI o.1).symm y)
    refine ⟨t, ?_⟩
    rw [ht]
    simpa using hy
  choose tm htm using hrep
  let term : Occurrence K S (W.asSystem hμ X) →
      Σ v, SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I := fun o => ⟨o.1, tm o⟩
  let tc : ρ → Σ v, SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I := fun k => term (params k)
  let P : Set I := orbTermSupport tc
  have hP : #P ≤ χ := by
    have hsurj : P ⊆ Set.range (fun q : Σ k, Fin (Pd.fs.arity (tc k).1 (tc k).2.label) =>
        (tc q.1).2.pos q.2) := by
      rintro x ⟨k, a, rfl⟩
      exact ⟨⟨k, a⟩, rfl⟩
    refine (mk_le_mk_of_subset hsurj).trans (mk_range_le.trans ?_)
    rw [mk_sigma]
    calc Cardinal.sum (fun k => #(Fin (Pd.fs.arity (tc k).1 (tc k).2.label)))
        ≤ Cardinal.sum (fun _ : ρ => ℵ₀) :=
          Cardinal.sum_le_sum _ _ fun k => by simp
      _ = #ρ * ℵ₀ := by simp
      _ ≤ χ := mul_le_of_le hχinf hρ hχinf
  let prof : (ι → Occurrence K S (W.asSystem hμ X)) → OrbProfile Pd.fs ι P :=
    fun xs => orbTermProfile Pd.fs P (fun i => term (xs i))
  let pick : Set.range prof → (ι → Occurrence K S (W.asSystem hμ X)) :=
    fun π => Classical.choose π.property
  have hpick : ∀ π, prof (pick π) = π.val := fun π => Classical.choose_spec π.property
  refine ⟨Set.range pick, ?_, fun xs => ⟨pick ⟨prof xs, xs, rfl⟩, ⟨_, rfl⟩, ?_⟩⟩
  · refine mk_range_le.trans ((mk_set_le _).trans ?_)
    exact infra_61s_profile_card Pd.fs P hσ hpow hb hlab hι hP
  · set ys := pick ⟨prof xs, xs, rfl⟩ with hys
    have hsame : prof xs = prof ys := (hpick ⟨prof xs, xs, rfl⟩).symm
    have hlt : #(ι ⊕ ρ) < μ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_of_le hχinf (hι.trans hσχ) hρ).trans_lt hχμ
    have hiso : ∀ zs : ι → Occurrence K S (W.asSystem hμ X),
        W.DiagramEq (X := Pd.pres hμ I hI) (Y := X)
          (orbTermList Pd hμ I hI (Sum.elim (fun i => term (zs i)) tc)) (Sum.elim zs params) := by
      intro zs
      refine (W.diagram_iso _ X _ _ hlt).mpr ⟨φ, hφ, ?_⟩
      rintro (i | k)
      · exact Sigma.ext rfl (heq_of_eq (htm (zs i)).symm)
      · exact Sigma.ext rfl (heq_of_eq (htm (params k)).symm)
    have hnat := infra_61s_same_profile_diag W Pd hμ I hI hlt (fun i => term (xs i))
      (fun i => term (ys i)) tc hsame
    exact W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (hiso xs)) (W.diagram_trans _ _ _ _ _ _ hnat (hiso ys))

end
end AEC
