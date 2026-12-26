/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralParameterOrbits

/-!
- result: Lemma 6.1 (parameter orbits for a scheme), general working scheme
- step: two term lists with one profile over P differ by an order embedding fixing P
- excerpt: aec.tex 2105 "On term lists diagrams are natural: they depend only on labels and the
  order and equality pattern of all positions used"; 3642 "A profile records the labels of v, its
  ordered supports, and their comparisons with the chosen representations of the projected
  parameters".
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The code of a position: membership in `P`, and the least element of `P` above it. -/
theorem orbPosCode_snd {I : Type u} [LinearOrder I] [WellFoundedLT I] (P : Set I) (z : I) :
    (orbPosCode P z).2 = true ↔ z ∈ P := by
  classical
  unfold orbPosCode
  simp

theorem orbPosCode_fst {I : Type u} [LinearOrder I] [WellFoundedLT I] (P : Set I) (z : I)
    (m : P) : (orbPosCode P z).1 = some m ↔ (z ≤ m.val ∧ ∀ p ∈ P, z ≤ p → m.val ≤ p) := by
  classical
  unfold orbPosCode
  split_ifs with hS
  · simp only [Option.some.injEq]
    have hmem := WellFounded.min_mem wellFounded_lt _ hS
    have hle : ∀ p ∈ P, z ≤ p → WellFounded.min wellFounded_lt _ hS ≤ p := fun p hp hzp =>
      not_lt.mp (WellFounded.not_lt_min wellFounded_lt {q | q ∈ P ∧ z ≤ q}
        (show p ∈ {q | q ∈ P ∧ z ≤ q} from ⟨hp, hzp⟩))
    constructor
    · rintro rfl
      exact ⟨hmem.2, hle⟩
    · rintro ⟨hzm, hm⟩
      apply Subtype.ext
      exact le_antisymm (hle m.val m.property hzm) (hm _ hmem.1 hmem.2)
  · simp only [false_iff, not_and, not_forall]
    intro hzm
    exact absurd ⟨m.val, m.property, hzm⟩ hS

/-- Equal codes over `P` give the same comparisons with the elements of `P`. -/
theorem orbPosCode_cmp {I : Type u} [LinearOrder I] [WellFoundedLT I] (P : Set I) {z z' : I}
    (h : orbPosCode P z = orbPosCode P z') (p : I) (hp : p ∈ P) :
    (z < p → z' < p) ∧ (z = p → z' = p) := by
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  -- a position in `P` is the least element of `P` above itself
  have hself : ∀ w (hw : w ∈ P), (orbPosCode P w).1 = some ⟨w, hw⟩ := fun w hw =>
    (orbPosCode_fst P w ⟨w, hw⟩).2 ⟨le_rfl, fun _ _ h => h⟩
  have hin : ∀ {w w' : I}, orbPosCode P w = orbPosCode P w' → w ∈ P → w = w' := by
    intro w w' hww hw
    have hw' : w' ∈ P := (orbPosCode_snd P w').1 ((congrArg Prod.snd hww) ▸ (orbPosCode_snd P
      w).2 hw)
    have e := (congrArg Prod.fst hww).symm.trans (hself w hw)
    rw [hself w' hw'] at e
    exact (congrArg Subtype.val (Option.some.inj e)).symm
  refine ⟨fun hzp => ?_, fun hzp => ?_⟩
  · -- the least element `m` of `P` above `z` is also the least above `z'`
    classical
    have hS : ∃ m : P, (orbPosCode P z).1 = some m := by
      have hne : {q | q ∈ P ∧ z ≤ q}.Nonempty := ⟨p, hp, hzp.le⟩
      refine ⟨⟨WellFounded.min wellFounded_lt _ hne,
        (WellFounded.min_mem wellFounded_lt _ hne).1⟩, ?_⟩
      unfold orbPosCode
      simp [hne]
    obtain ⟨m, hm⟩ := hS
    have hmz := (orbPosCode_fst P z m).1 hm
    have hmz' := (orbPosCode_fst P z' m).1 (hfst ▸ hm)
    have hmp : m.val ≤ p := hmz.2 p hp hzp.le
    rcases hmz'.1.lt_or_eq with hlt | heq
    · exact hlt.trans_le hmp
    · -- `z' = m ∈ P`, so `z ∈ P` and `z = z'`
      have hz'P : z' ∈ P := heq ▸ m.property
      have := hin h.symm hz'P
      rw [this]
      exact hzp
  · subst hzp
    rw [← hin h hp]

theorem infra_61s_profile_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {F : TermTemplate K S} (fs : F.FiniteSupport) {ι I : Type u} [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] (P : Set I)
    (tx ty : ι → Σ v, SupportTerm (fs.Lab v) (fs.arity v) I)
    (h : orbTermProfile fs P tx = orbTermProfile fs P ty) :
    ∃ ρ : ↥(P ∪ orbTermPositions tx) ↪o I, (∀ p (hp : p ∈ P), ρ ⟨p, Or.inl hp⟩ = p) ∧
      ∀ i a, ρ ⟨(tx i).2.pos a, Or.inr ⟨i, a, rfl⟩⟩ = orbPosN fs (ty i) a.val := by
  classical
  let X : ι × ℕ → I := fun q => orbPosN fs (tx q.1) q.2
  let Y : ι × ℕ → I := fun q => orbPosN fs (ty q.1) q.2
  simp only [orbTermProfile, Prod.mk.injEq] at h
  obtain ⟨-, hc, ho⟩ := h
  have hcode : ∀ q, orbPosCode P (X q) = orbPosCode P (Y q) := fun q => congrFun hc q
  have hlt : ∀ q r, X q < X r ↔ Y q < Y r := fun q r =>
    decide_eq_decide.mp (congrFun (congrFun ho q) r)
  have heq : ∀ q r, X q = X r ↔ Y q = Y r := fun q r => by
    constructor
    · intro e
      rcases lt_trichotomy (Y q) (Y r) with h1 | h1 | h1
      · exact absurd ((hlt q r).2 h1) (by rw [e]; exact lt_irrefl _)
      · exact h1
      · exact absurd ((hlt r q).2 h1) (by rw [e]; exact lt_irrefl _)
    · intro e
      rcases lt_trichotomy (X q) (X r) with h1 | h1 | h1
      · exact absurd ((hlt q r).1 h1) (by rw [e]; exact lt_irrefl _)
      · exact h1
      · exact absurd ((hlt r q).1 h1) (by rw [e]; exact lt_irrefl _)
  have hpos : ∀ i (a : Fin (fs.arity (tx i).1 (tx i).2.label)), (tx i).2.pos a = X (i, a.val) :=
    fun i a => by simp [X, orbPosN, a.isLt]
  -- comparisons of a position with `P` are those of its partner
  have hP : ∀ q, ∀ p ∈ P, (X q < p ↔ Y q < p) ∧ (X q = p ↔ Y q = p) := fun q p hp =>
    ⟨⟨(orbPosCode_cmp P (hcode q) p hp).1, (orbPosCode_cmp P (hcode q).symm p hp).1⟩,
      ⟨(orbPosCode_cmp P (hcode q) p hp).2, (orbPosCode_cmp P (hcode q).symm p hp).2⟩⟩
  have hPgt : ∀ q, ∀ p ∈ P, (p < X q ↔ p < Y q) := fun q p hp => by
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, (hP q p hp).1, (hP q p hp).2]
  have hfix : ∀ q, X q ∈ P → Y q = X q := fun q hq => ((hP q _ hq).2.1 rfl)
  let U : Set I := P ∪ orbTermPositions tx
  let g : U → I := fun u =>
    if hu : ∃ q : ι × ℕ, q.2 < fs.arity (tx q.1).1 (tx q.1).2.label ∧ X q = u.val then
      Y (Classical.choose hu) else u.val
  have hg_pos : ∀ q, q.2 < fs.arity (tx q.1).1 (tx q.1).2.label → ∀ (hu : X q ∈ U),
      g ⟨X q, hu⟩ = Y q := by
    intro q hq hu
    have hex : ∃ q' : ι × ℕ, q'.2 < fs.arity (tx q'.1).1 (tx q'.1).2.label ∧ X q' = X q :=
      ⟨q, hq, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact (heq _ _).1 (Classical.choose_spec hex).2
  have hg_P : ∀ p (hp : p ∈ P) (hu : p ∈ U), g ⟨p, hu⟩ = p := by
    intro p hp hu
    simp only [g]
    split_ifs with hex
    · have hs := Classical.choose_spec hex
      rw [hfix _ (by rw [hs.2]; exact hp), hs.2]
    · rfl
  -- every element of `U` is a parameter position or a position of `tx`
  have hcases : ∀ u : U, (u.val ∈ P ∧ g u = u.val) ∨
      ∃ q, q.2 < fs.arity (tx q.1).1 (tx q.1).2.label ∧ u.val = X q ∧ g u = Y q := by
    rintro ⟨u, hu⟩
    rcases hu with hp | ⟨i, a, rfl⟩
    · exact Or.inl ⟨hp, hg_P u hp _⟩
    · refine Or.inr ⟨(i, a.val), a.isLt, hpos i a, ?_⟩
      have := hg_pos (i, a.val) a.isLt (by rw [← hpos i a]; exact Or.inr ⟨i, a, rfl⟩)
      simpa only [← hpos i a] using this
  have hmono : StrictMono g := by
    intro u v huv
    change u.val < v.val at huv
    rcases hcases u with ⟨hu, gu⟩ | ⟨q, -, hu, gu⟩ <;>
      rcases hcases v with ⟨hv, gv⟩ | ⟨r, -, hv, gv⟩ <;> rw [gu, gv]
    · exact huv
    · rw [hv] at huv; exact (hPgt r _ hu).1 huv
    · rw [hu] at huv; exact (hP q _ hv).1.1 huv
    · rw [hu, hv] at huv; exact (hlt q r).1 huv
  refine ⟨OrderEmbedding.ofStrictMono g hmono, fun p hp => ?_, fun i a => ?_⟩
  · exact hg_P p hp _
  · simp only [OrderEmbedding.coe_ofStrictMono]
    have := hg_pos (i, a.val) a.isLt (by rw [← hpos i a]; exact Or.inr ⟨i, a, rfl⟩)
    simpa only [← hpos i a] using this

end
end AEC
