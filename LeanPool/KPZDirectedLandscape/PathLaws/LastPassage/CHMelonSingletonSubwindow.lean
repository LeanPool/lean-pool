/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonSubwindowGibbs

/-! # CH melon singleton subwindow -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace PathLaws.DL
/-- The singleton instance of `rescaledMelonSubwindowBoundaryOrder` has exactly
the two adjacent wall comparisons. -/
private theorem singleton_boundary (m : ℕ) (i : Fin (m + 2)) {U V L R : ℝ} (hL : U ≤ L) (hR : R ≤ V)
    (o : RescaledMelonSubwindowObservation {i} U V L R)
    (z : {j // j ∈ ({i} : Finset (Fin (m+2)))} → C(Icc L R, ℝ)) :
    rescaledMelonSubwindowBoundaryOrder hL hR o z ↔
      (∀ j : {j // j ∉ ({i} : Finset (Fin (m+2)))}, j.val.val = i.val + 1 →
        ∀ t : Icc L R, o.2 j ⟨t.val, hL.trans t.property.1, t.property.2.trans hR⟩ < z ⟨i,
            by simp⟩ t) ∧
      (∀ j : {j // j ∉ ({i} : Finset (Fin (m+2)))}, j.val.val + 1 = i.val →
        ∀ t : Icc L R, z ⟨i, by simp⟩ t < o.2 j ⟨t.val, hL.trans t.property.1,
            t.property.2.trans hR⟩) := by
  classical
  constructor
  · intro hz
    constructor
    · intro j hj t
      let k : Fin (m+1) := ⟨i.val, by have := j.val.isLt; omega⟩
      have hk : k.castSucc = i := by ext; rfl
      have hk' : k.succ = j.val := by ext; simp [k]; omega
      have hh := hz t k (Or.inl (hk ▸ by simp))
      simpa [hk, hk', j.property] using hh
    · intro j hj t
      let k : Fin (m+1) := ⟨j.val.val, by have := i.isLt; omega⟩
      have hk : k.castSucc = j.val := by ext; rfl
      have hk' : k.succ = i := by ext; simp [k]; omega
      have hh := hz t k (Or.inr (hk' ▸ by simp))
      simpa [hk, hk', j.property] using hh
  · rintro ⟨ha, hb⟩ t k hk
    have hne : k.castSucc ≠ k.succ := by intro h; have := congrArg Fin.val h; simp at this
    rcases hk with hk | hk
    · have he : k.castSucc = i := Finset.mem_singleton.mp hk
      have hn : k.succ ∉ ({i} : Finset (Fin (m+2))) := by
        rw [Finset.mem_singleton, ← he]
        exact Ne.symm hne
      have hh := ha ⟨k.succ, hn⟩ (by simp [← he]) t
      simpa [he, hn] using hh
    · have he : k.succ = i := Finset.mem_singleton.mp hk
      have hn : k.castSucc ∉ ({i} : Finset (Fin (m+2))) := by
        rw [Finset.mem_singleton, ← he]
        exact hne
      have hh := hb ⟨k.castSucc, hn⟩ (by simp [← he]) t
      simpa [he, hn] using hh
/-- The one-row Gibbs law used in Corwin–Hammond Lemma 5.2 has the full
exterior joint law and the actual endpoint bridges. The singleton product and
adjacent-wall representation are derived from
`rescaledBrownianMelon_subwindow_block_gibbs`. -/
theorem rescaledMelon_singleton_subwindow_gibbs
    (m : ℕ) (i : Fin (m + 2)) {U V A : ℝ}
    (hL : U ≤ -A) (hA : 0 < A) (hR : A ≤ V)
    (hclock : 0 < rescaledMelonTime ⟨m + 2, by omega⟩ U) :
    let h : -A < A := by linarith
    let I : Finset (Fin (m + 2)) := {i}
    let J := Icc (-A) A
    let O := rescaledMelonSubwindowObserve I U V (-A) A
    let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow U V)
    let s := fun t : J => (⟨t.val, hL.trans t.property.1, t.property.2.trans hR⟩ : Icc U V)
    let Y := fun X : Fin (m + 2) → C(Icc U V, ℝ) =>
      (⟨fun t => X i (s t), by fun_prop⟩ : C(J, ℝ))
    let B := fun o : RescaledMelonSubwindowObservation I U V (-A) A =>
      (brownianBridgeLaw h
        (o.1 ⟨i, by simp [I]⟩ ⟨-A, Or.inl le_rfl, hL, h.le.trans hR⟩)
        (o.1 ⟨i, by simp [I]⟩ ⟨A, Or.inr le_rfl, hL.trans h.le, hR⟩)
        standardWienerPathLaw : Measure C(J, ℝ))
    let E := fun o : RescaledMelonSubwindowObservation I U V (-A) A =>
      {p : C(J, ℝ) |
        (∀ j : {j // j ∉ I}, j.val.val = i.val + 1 →
          ∀ t : J, o.2 j (s t) < p t) ∧
        (∀ j : {j // j ∉ I}, j.val.val + 1 = i.val →
          ∀ t : J, p t < o.2 j (s t))}
    ∃ K : Kernel (RescaledMelonSubwindowObservation I U V (-A) A) C(J, ℝ),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂P.map O, 0 < B o (E o) ∧ K o = cond (B o) (E o)) ∧
      P.map (fun X => (O X, Y X)) = (P.map O) ⊗ₘ K
 := by
  classical
  intro h I J O P s Y B E
  -- Evaluate the singleton product at its unique selected row.
  let d : {j // j ∈ I} := ⟨i, by simp [I]⟩
  let : Unique {j // j ∈ I} := ⟨⟨d⟩, fun j => by
    apply Subtype.ext
    exact Finset.mem_singleton.mp j.property⟩
  let e := MeasurableEquiv.piUnique (fun _ : {j // j ∈ I} => C(J, ℝ))
  obtain ⟨K₀, hK₀, hpos, hjoint, _⟩ :=
    rescaledBrownianMelon_subwindow_block_gibbs (m+1) I hL h hR hclock
  let : IsMarkovKernel K₀ := hK₀
  let K := K₀.map e
  have he : Measurable e := e.measurable
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map K₀ he
  refine ⟨K, inferInstance, ?_, ?_⟩
  · filter_upwards [hpos] with o ho
    let G : Measure ({j // j ∈ I} → C(J, ℝ)) := Measure.pi fun j =>
      (brownianBridgeLaw h
        (o.1 j ⟨-A, Or.inl le_rfl, hL, h.le.trans hR⟩)
        (o.1 j ⟨A, Or.inr le_rfl, hL.trans h.le, hR⟩)
        standardWienerPathLaw : Measure C(J, ℝ))
    let F := {z | rescaledMelonSubwindowBoundaryOrder hL hR o z}
    -- The two clauses are exactly the adjacent block-order event.
    have hpre : e ⁻¹' E o = F := by
      ext z
      exact (singleton_boundary m i hL hR o z).symm
    -- Transport the free bridge product and its restricted measure.
    have hmap : G.map e = B o := by
      exact (measurePreserving_piUnique _).map_eq
    have hrestrict : (G.restrict F).map e = (B o).restrict (E o) := by
      rw [← hpre, ← MeasurableEquiv.restrict_map, hmap]
    have hmass : G F = B o (E o) := by
      have hh := congrArg (fun μ : Measure C(J, ℝ) => μ Set.univ) hrestrict
      rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hh
      exact hh
    refine ⟨hmass ▸ ho.1, ?_⟩
    change (K₀.map e) o = _
    rw [Kernel.map_apply _ he, ho.2, Measure.map_smul _ he.aemeasurable, hmass, hrestrict]
    rfl
  · -- Push the joint law through the same coordinate evaluation.
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
    have hO := measurable_rescaledMelonSubwindowObserve I U V (-A) A
    let : IsProbabilityMeasure (P.map O) :=
      (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
    have hU := measurable_rescaledMelonSubwindowSegment I hL hR
    have hp : P.map (fun X => (O X, Y X)) =
        (P.map (fun X => (O X, rescaledMelonSubwindowSegment I hL hR X))).map
          (Prod.map id e) := by
      rw [Measure.map_map (measurable_id.prodMap he) (hO.prodMk hU)]
      congr 1
    rw [hp, hjoint, Measure.compProd_map he]
end PathLaws.DL
