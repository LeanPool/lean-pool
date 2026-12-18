/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActFewer
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActCard
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActMatchEmpty
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActForward
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActBackward
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActChain
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActTclosed
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActUnionmap
public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section4.Results

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:424-429
- step: Suppose the top is active and exact lifting is available on fewer axes: boundary union,
  tiled presentations, alternating forth and back matches, union.
- excerpt: aec.tex 4768 "Suppose the top is active and exact lifting is available on fewer axes.
  Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional
  layout bounds. The compatible face maps have a bijective union h: $ B^{-} → B^{+}$ preserving all
  bounded joint K-diagrams in the tops."; 4786 "Since cf(µ) \(= \aleph_0,\) choose countable
  bounded exhaustions of both tops and alternate these two steps so that both are covered. ... It
  is consequently an isomorphism of the whole geometric systems."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): active-top case of `infra_12_2_step_succ`. Split
  (Dec 15) into `infra_12_2_act_fewer` (one class for the finitely many fewer-axis shapes),
  `infra_12_2_act_card` (tops of size µ), `infra_12_2_act_match_empty` (invariant (15) for the
  empty match, Lemma 12.3), `infra_12_2_act_forward` (forward step), `infra_12_2_act_backward`
  (backward step), `infra_12_2_act_chain` (the alternating chain, cf µ = ℵ₀)
  `infra_12_2_act_tclosed` (levels closed under the diagram threshold t, added Dec 15) and
  `infra_12_2_act_unionmap` (its union is a K-isomorphism restricting to h_s); the assembly (here,
  proved) intersects the classes, refines to countable cofinality above `SD.t (ls K + ℵ₀)`, and
  extends the union map by the prescribed face maps. The stable diagrams are Proposition 4.2's.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_succ_active (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ)
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D (n + 1) L μ := by
  classical
  obtain ⟨SD⟩ := proposition_4_2 K
  obtain ⟨T1, hT1, h1⟩ := infra_12_2_act_fewer D n ih
  obtain ⟨T2, hT2, h2⟩ := infra_12_2_act_card K D hD hD0 hls0 hL
  obtain ⟨T3, hT3, h3⟩ := infra_12_2_act_match_empty K D hD hD0 hls0 SD hL
  obtain ⟨T4, hT4, h4⟩ := infra_12_2_act_forward K D hD hD0 hls0 SD hL htop
  obtain ⟨T5, hT5, h5⟩ := infra_12_2_act_backward K D hD hD0 hls0 SD hL htop
  have hT0 : EligibleSubclass Set.univ (T1 ∩ T2 ∩ T3 ∩ T4 ∩ T5 ∩ {μ | ∀ κ < μ, SD.t κ < μ}) :=
    ((((hT1.inter hT2).inter hT3).inter hT4).inter hT5).inter (infra_12_2_act_tclosed SD)
  refine ⟨_, ((hT0.tail (Order.succ (SD.t (ls K + aleph0))))).countableCofinality, ?_⟩
  rintro μ ⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, hμt⟩, hcof⟩
  have hσ : aleph0 ≤ ls K + aleph0 := le_add_left le_rfl
  have htμ : SD.t (ls K + aleph0) < μ := (Order.lt_succ _).trans_le hμt
  have hlsμ : ls K + aleph0 < μ := (sigma_lt_t SD hσ).trans htμ
  intro X Y PX PY hXu hYu h hP
  have hfew := h1 μ m1
  have hXc := h2 μ m2 X PX hXu
  have hYc := h2 μ m2 Y PY hYu
  obtain ⟨ι, a, b, ha, hb, hm⟩ := infra_12_2_act_chain SD h μ hcof hlsμ m6 hXc hYc
    (h3 μ m3 hfew X Y PX PY hXu hYu h hP)
    (fun a b hα hab v hv => h4 μ m4 hfew X Y PX PY hXu hYu h hP a b hα hab v hv)
    (fun a b hα hab w hw => h5 μ m5 hfew X Y PX PY hXu hYu h hP a b hα hab w hw)
  obtain ⟨E, hE⟩ := infra_12_2_act_unionmap SD h μ hlsμ
    (by rw [Model.card, hXc]; exact htμ.le) (by rw [Model.card, hYc]; exact htμ.le) a b ha hb hm
  let e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier := fun t =>
    if ht : t = Finset.univ then ht ▸ E else h.onFace t ht
  have e_univ : e Finset.univ = E := by simp [e]
  have e_ne : ∀ t (ht : t ≠ Finset.univ), e t = h.onFace t ht := fun t ht => by simp [e, ht]
  have hne : (∅ : Finset (Fin (n + 1))) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  refine ⟨e, fun t => ?_, fun t x => ?_, fun s hs x => by rw [e_ne s hs], fun s t hst x => ?_⟩
  · by_cases ht : t = Finset.univ
    · subst ht; rw [e_univ]; exact strong_of_equiv K E (X.inK _)
    · rw [e_ne t ht]; exact h.onFace_strong t ht
  · by_cases ht : t = Finset.univ
    · subst ht
      rw [e_univ]
      have hx : PX.copy Finset.univ x = X.le (Finset.subset_univ ∅) (PX.copy ∅ x) := by
        rw [← PX.copy_comm (Finset.subset_univ ∅)]; rfl
      have hy : PY.copy Finset.univ x = Y.le (Finset.subset_univ ∅) (PY.copy ∅ x) := by
        rw [← PY.copy_comm (Finset.subset_univ ∅)]; rfl
      rw [hx, hy, hE ∅ hne, hP ∅ hne x]
    · rw [e_ne t ht]; exact hP t ht x
  · by_cases ht : t = Finset.univ
    · subst ht
      rw [e_univ]
      by_cases hs : s = Finset.univ
      · subst hs
        have h1 : X.le hst = Language.Embedding.refl K.τ _ := X.le_refl _
        have h2 : Y.le hst = Language.Embedding.refl K.τ _ := Y.le_refl _
        rw [h1, h2, e_univ]; rfl
      · rw [e_ne s hs]; exact hE s hs x
    · have hs : s ≠ Finset.univ := fun hs => ht (Finset.univ_subset_iff.mp (hs ▸ hst))
      rw [e_ne t ht, e_ne s hs]
      exact congrArg (fun f => f x) (h.comm s t hs ht hst)

end
end AEC
