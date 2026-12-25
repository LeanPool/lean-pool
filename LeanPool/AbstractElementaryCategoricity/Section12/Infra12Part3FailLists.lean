/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.JointDiagram
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3FailReindex

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:90-101
- step: (b5) the failing lists (13): a failure of joint comparison is read as a bounded list f of
  the top of X⁻ (all lower-face occurrences) followed by an upper test d⁻ in the proper upper
  vertices, with d⁺ = h(d⁻), whose comparisons in the tops of Y⁻ and Y⁺ differ at an infinite bound
  σ < µ.
- excerpt: aec.tex 4690 "If joint comparison fails, choose bounded lists f from X⁻ and d⁻ from the
  proper vertices of Y⁻ witnessing failure, and put d⁺ = h(d⁻). All occurrences from the lower
  layer may be included in f; all the remaining occurrences lie in these upper proper vertices. The
  comparisons of (f, d⁻) in Y⁻ and (e(f), d⁺) in Y⁺ (13) differ."; 4694 "Choose an infinite
  cardinal σ < µ bounding the lengths of the lists."
- note: proved (Dec 15): the lower-face occurrences (last axis absent) are pushed to the top of X⁻
  as f, the others read as faces `toOld` of the upper layer as the test; the comparison moves to
  the upper-layer tops along the strong inclusions (`SD.of_strong`) and survives the reindexing
  (`infra_12_3_fail_reindex`); σ < µ from σ < t(σ) ≤ |X_a| = µ. Split (Dec 15), REPAIR OF STUB
  DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus
  child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s
  own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_fail_lists (K : AbstractElementaryClass.{u}) (SD : StableDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L)
    (X Y : GeometricSystem K (m + 1) (extendFamily m L Q)) (h : PrescribedBoundaryIso K X Y)
    {μ : Cardinal.{u}} (hXc : Model.card (X.vertex Finset.univ) = μ)
    (hYc : Model.card (Y.vertex Finset.univ) = μ) (hls : SD.t (ls K) ≤ μ)
    {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
      (X.vertex s.val).carrier) (hfail : ¬ h.JointDiagramAt SD occ) :
    ∃ (αf β : Type u) (f : αf → ((X.lowerLayer hL).vertex Finset.univ).carrier)
      (tf : β → {s : Finset (Fin m) // s ≠ Finset.univ})
      (d : ∀ j, ((X.upperLayer hL hQ).vertex (tf j).val).carrier) (σ : Cardinal.{u}),
      aleph0 ≤ σ ∧ σ < μ ∧ #αf ≤ σ ∧ #β ≤ σ ∧
      TopListsDiffer SD (X.upperLayer hL hQ) (Y.upperLayer hL hQ)
        (topTestList _ (fun a => X.layerMap hL hQ Finset.univ (f a)) tf d)
        (topTestList _ (fun a => Y.layerMap hL hQ Finset.univ (h.splitLower hL Finset.univ (f
          a))) tf
          (fun j => (h.splitUpper hL hQ).onFace _ (tf j).property (d j))) := by
  classical
  unfold PrescribedBoundaryIso.JointDiagramAt at hfail
  push Not at hfail
  obtain ⟨σ, hσ, hσinf, hX', hY', hns⟩ := hfail
  let p : α → Prop := fun i => Fin.last m ∉ (occ i).1.val
  let E : {i // p i} ⊕ {i // ¬ p i} ≃ α := Equiv.sumCompl p
  have hsub_c : ∀ i : {i // p i}, (occ i.val).1.val ⊆ castUp m Finset.univ := fun i x hx => by
    induction x using Fin.lastCases with
    | last => exact absurd hx i.property
    | cast j => exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
  have hsub_w : ∀ j : {i // ¬ p i},
      (occ j.val).1.val ⊆ withLast m (toOld m (occ j.val).1.val) := fun j x hx => by
    induction x using Fin.lastCases with
    | last => exact last_mem_withLast m _
    | cast i => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (mem_toOld.mpr hx))
  have hne : ∀ j : {i // ¬ p i}, toOld m (occ j.val).1.val ≠ Finset.univ := fun j heq =>
    (occ j.val).1.property (by
      apply Finset.eq_univ_of_forall
      intro x
      induction x using Fin.lastCases with
      | last => exact not_not.mp j.property
      | cast i => exact mem_toOld.mp (by rw [heq]; exact Finset.mem_univ i))
  let f : {i // p i} → ((X.lowerLayer hL).vertex Finset.univ).carrier :=
    fun i => X.le (hsub_c i) (occ i.val).2
  let tf : {i // ¬ p i} → {s : Finset (Fin m) // s ≠ Finset.univ} :=
    fun j => ⟨toOld m (occ j.val).1.val, hne j⟩
  let d : ∀ j, ((X.upperLayer hL hQ).vertex (tf j).val).carrier :=
    fun j => X.le (hsub_w j) (occ j.val).2
  have hαf : #{i // p i} ≤ σ := (Cardinal.mk_subtype_le _).trans hσ
  have hβ : #{i // ¬ p i} ≤ σ := (Cardinal.mk_subtype_le _).trans hσ
  have hsum : #({i // p i} ⊕ {i // ¬ p i}) ≤ σ := by rw [Cardinal.mk_congr E]; exact hσ
  have hU : (Finset.univ : Finset (Fin (m + 1))) ⊆ withLast m Finset.univ := fun x _ => by
    induction x using Fin.lastCases with
    | last => exact last_mem_withLast m _
    | cast i => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ i))
  have h0 : SD.t σ ≤ Model.card ((X.upperLayer hL hQ).vertex Finset.univ) :=
    hX'.trans (Cardinal.mk_le_of_injective (X.le hU).injective)
  have h1 : SD.t σ ≤ Model.card ((Y.upperLayer hL hQ).vertex Finset.univ) :=
    hY'.trans (Cardinal.mk_le_of_injective (Y.le hU).injective)
  have hσμ : σ < μ :=
    lt_of_lt_of_le (le_add_self.trans_lt (SD.above σ hσinf)) (hX'.trans hXc.le)
  refine ⟨{i // p i}, {i // ¬ p i}, f, tf, d, σ, hσinf, hσμ, hαf, hβ, σ, hsum, hσinf, h0, h1, ?_⟩
  intro hsame
  apply infra_12_3_fail_reindex SD hσ hsum hσinf (X.inK _) (Y.inK _) hX' hY'
    (hls.trans hXc.ge) (hls.trans hYc.ge) _ _ E hns
  have l3 : ∀ {Z : GeometricSystem K (m + 1) (extendFamily m L Q)} {a b c e : Finset (Fin (m + 1))}
      (k1 : a ⊆ b) (k2 : b ⊆ c) (k3 : c ⊆ e) (k4 : a ⊆ e) (x : (Z.vertex a).carrier),
      Z.le k3 (Z.le k2 (Z.le k1 x)) = Z.le k4 x := by
    intro Z a b c e k1 k2 k3 k4 x
    rw [infra_11_5_le_le Z k1 k2 (k1.trans k2), infra_11_5_le_le Z _ k3 k4]
  have hcomm : ∀ (s t : Finset (Fin (m + 1))) (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ)
      (hst : s ⊆ t) (x : (X.vertex s).carrier),
      h.onFace t ht (X.le hst x) = Y.le hst (h.onFace s hs x) := fun s t hs ht hst x =>
    DFunLike.congr_fun (h.comm s t hs ht hst) x
  have hxs : ∀ c, X.le (Finset.subset_univ _)
      (topTestList (X.upperLayer hL hQ) (fun a => X.layerMap hL hQ Finset.univ (f a)) tf d c) =
      X.le (Finset.subset_univ _) (occ (E c)).2 := by
    rintro (i | j)
    · exact l3 _ _ _ _ _
    · exact l3 _ _ _ _ _
  have hys : ∀ c, Y.le (Finset.subset_univ _)
      (topTestList (Y.upperLayer hL hQ)
        (fun a => Y.layerMap hL hQ Finset.univ (h.splitLower hL Finset.univ (f a))) tf
        (fun j => (h.splitUpper hL hQ).onFace _ (tf j).property (d j)) c) =
      Y.le (Finset.subset_univ _)
        (h.onFace (occ (E c)).1.val (occ (E c)).1.property (occ (E c)).2) := by
    rintro (i | j)
    · change Y.le _ (Y.le _ (h.onFace _ _ (X.le _ _))) = _
      rw [hcomm _ _ (occ i.val).1.property]
      exact l3 _ _ _ _ _
    · change Y.le _ (Y.le _ (h.onFace _ _ (X.le _ _))) = _
      rw [hcomm _ _ (occ j.val).1.property]
      exact l3 _ _ _ _ _
  have B := SD.of_strong hsum (X.inK _) (X.inK _) h0 hX' _ _ (X.le (Finset.subset_univ _)) hσinf
    (X.le_strong _) hxs
  have C := SD.of_strong hsum (Y.inK _) (Y.inK _) h1 hY' _ _ (Y.le (Finset.subset_univ _)) hσinf
    (Y.le_strong _) hys
  exact SD.trans hsum (X.inK _) (Y.inK _) (Y.inK _) hX' h1 hY' _ _ _
    (SD.trans hsum (X.inK _) (X.inK _) (Y.inK _) hX' h0 h1 _ _ _
      (SD.symm hsum (X.inK _) (X.inK _) h0 hX' _ _ B) hsame) C

end
end AEC
