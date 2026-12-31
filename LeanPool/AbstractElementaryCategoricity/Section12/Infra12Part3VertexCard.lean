/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZeroCard
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:7-9
- step: every vertex of a pointed system uniform at a level µ above the Corollary 10.10 threshold
  has cardinality µ: its points are spanned by finitely many independent pieces of size µ, and rank
  equals size.
- excerpt: aec.tex 4660 "Unless otherwise stated, every active basis piece in this section has
  cardinality equal to the uniform level µ."; 4700 "All these objects have level µ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): internal lemma for `infra_12_3_act_lower` (the
  comparison passes through the lower top, which needs the same size bound as the top). Generalizes
  `infra_11_10_zero_card` (zero axes) to any number of axes by the same Corollary 10.10 rank
  argument, with the spanning set the union of the piece images below t (`GeometricSystem.lower`).
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_vertex_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
      ∀ (Y : GeometricSystem K n L), Y.IsPointed D → Y.UniformAt μ →
        ∀ t, Model.card (Y.vertex t) = μ := by
  classical
  obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨max lam ℵ₀, ?_⟩
  intro n L μ hμ Y PY hY t
  have hlamμ : lam < μ := (le_max_left _ _).trans_lt hμ
  have hμω : ℵ₀ ≤ μ := ((le_max_right _ _).trans_lt hμ).le
  have hμ0 : D.lam0 ≤ μ := hlam0.le.trans hlamμ.le
  have hcard : ∀ t, D.lam0 ≤ Model.card (Y.vertex t) := infra_11_5_card_vertex Y.admissible hY hμ0
  let M : PointedModel K D := ⟨Y.vertex t, PY.copy t, PY.copy_strong _, PY.copy_delta _⟩
  set B : Set (Y.vertex t).carrier := Y.lower t with hB
  have hpc : ∀ s (hs : s ∈ L), #(Y.piece s hs) = μ := fun s hs =>
    (Y.piece_card _ hs).trans (hY.2 _ hs)
  have hL0 : (∅ : Finset (Fin n)) ∈ L := Y.admissible.empty_mem
  have hge : μ ≤ #B := by
    rw [← hpc ∅ hL0, ← Cardinal.mk_image_eq (Y.le (Finset.empty_subset t)).injective]
    refine Cardinal.mk_le_mk_of_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨∅, hL0, Finset.empty_subset t, z, hz, rfl⟩
  have hle : #B ≤ μ := by
    let ι := {s : Finset (Fin n) // s ∈ L ∧ s ⊆ t}
    let g : (Σ p : ι, Y.piece p.val p.property.1) → (Y.vertex t).carrier :=
      fun x => Y.le x.1.property.2 x.2.val
    have hBg : B ⊆ Set.range g := by
      rintro _ ⟨s, hs, hst, z, hz, rfl⟩
      exact ⟨⟨⟨s, hs, hst⟩, ⟨z, hz⟩⟩, rfl⟩
    refine (Cardinal.mk_le_mk_of_subset hBg).trans (Cardinal.mk_range_le.trans ?_)
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => μ) fun p => (hpc _ _).le).trans ?_
    rw [Cardinal.sum_const, Cardinal.lift_uzero]
    have hfin : Cardinal.lift.{u} #ι ≤ μ :=
      (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := ι))).trans hμω
    exact (mul_le_mul_left hfin μ).trans (Cardinal.mul_eq_self hμω).le
  have hBμ : #B = μ := le_antisymm hle hge
  have hind : ∀ F : Set M.M.carrier, F.Finite → F ⊆ B → pointIndep D M.M M.copy F := by
    intro F hF hFs
    refine (PY.indep_eq t F).1 ((infra_11_5_indep_le K D hD hls0 PY hcard (Finset.subset_univ t)
      F).2
      ((PY.indep_eq _ _).2 (PY.piece_indep _ (hF.image _) ?_)))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hFs hx
    exact ⟨s, hs, z, hz, (infra_11_5_le_le Y hst (Finset.subset_univ t) _ z).symm⟩
  have hspan : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) B := by
    have h := Y.span_lower t
    rw [PY.inP_eq] at h
    have hI : Y.indep t = pointIndep D M.M M.copy := funext fun S => propext (PY.indep_eq _ S)
    rw [hI] at h
    exact h
  have hMμ : μ ≤ Model.card M.M := hBμ ▸ Cardinal.mk_set_le _
  have := hrank M (Y.inK _) (lt_of_lt_of_le hlamμ hMμ) _ hind hspan
  exact this.symm.trans hBμ

end
end AEC
