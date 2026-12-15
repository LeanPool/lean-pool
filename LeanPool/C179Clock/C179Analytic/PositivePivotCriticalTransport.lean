/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.CriticalSliceFubini

/-! # Positive Pivot Critical Transport

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.PositivePivotCriticalTransport
open Set Module Filter Topology RecurrenceCountableAtlas

private theorem split_functional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q : E →L[ℝ] ℝ)
    (hs : Function.Surjective q) :
    ∃ k : ℕ, k+1 = finrank ℝ E ∧ ∃ e : E ≃L[ℝ] (ℝ × Coord k), ∀ v, (e v).1 = q v := by
  let K := LinearMap.ker q.toLinearMap
  obtain ⟨_,L,hL⟩ := surjectivePivotCompletion q.toLinearMap hs
  let k := finrank ℝ K
  let J : K ≃L[ℝ] Coord k := (Module.finBasis ℝ K).equivFun.toContinuousLinearEquiv
  let A := L.toContinuousLinearEquiv.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr J)
  have hdim := L.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at hdim
  exact ⟨k,(Nat.add_comm _ _).trans hdim.symm,A,fun v => congrArg Prod.fst (hL v)⟩

/-- A point with any nonzero derivative lies on a genuine pivot chart, with
the same target coordinate serving as first source coordinate, and both
remaining Euclidean dimensions exactly one less. Critical points in the
whole chart map into the exact critical image of the pivot normal form. -/
theorem positive_pivot_chart_critical_image {m n} {W : Set (Coord m)} {x : Coord m}
    (hW : IsOpen W) (hx : x ∈ W) (F : Coord m → Coord n) (hF : AnalyticOnNhd ℝ F W)
    (hn : fderiv ℝ F x ≠ 0) :
    ∃ m' n' : ℕ, m'+1=m ∧ n'+1=n ∧ ∃ A : Coord n ≃L[ℝ] (ℝ × Coord n'),
      ∃ e : OpenPartialHomeomorph (Coord m) (ℝ × Coord m'),
      ∃ G : (ℝ × Coord m') → Coord n',
        x ∈ e.source ∧ e.source ⊆ W ∧ AnalyticOnNhd ℝ G e.target ∧
        (∀ t ∈ e.target, A (F (e.symm t)) = (t.1,G t)) ∧
        ∀ y ∈ e.source, ¬ Function.Surjective (fderiv ℝ F y) →
          A (F y) ∈ (fun t : ℝ × Coord m' => (t.1,G t)) ''
            {t ∈ e.target | ¬ Function.Surjective (fderiv ℝ (fun u : ℝ × Coord m' => (u.1,G u)) t)}
              := by
  classical
  have hex : ∃ (v : Coord m) (j : Fin n), fderiv ℝ F x v j ≠ 0 := by
    by_contra! hall
    apply hn
    apply ContinuousLinearMap.ext
    intro v
    funext j
    exact hall v j
  obtain ⟨v,j,hv⟩ := hex
  let q : Coord n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hq : Function.Surjective q := fun a => ⟨Pi.single j a,Pi.single_eq_same _ _⟩
  obtain ⟨n',hn',A,hA⟩ := split_functional q hq
  let D := q.comp (fderiv ℝ F x)
  have hDv : D v ≠ 0 := hv
  have hs : Function.Surjective D := by
    intro a
    refine ⟨(a/D v) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hDv]
  obtain ⟨m',hm',L,hL⟩ := split_functional D hs
  rw [Module.finrank_fin_fun] at hm' hn'
  let R := (ContinuousLinearMap.snd ℝ ℝ (Coord m')).comp L.toContinuousLinearMap
  let P : Coord m → ℝ × Coord m' := fun y => (q (F y), R y)
  have hP : AnalyticOnNhd ℝ P W := fun y hy =>
    ((q.analyticAt _).comp (hF y hy)).prod (R.analyticAt y)
  have hDF := (hF x hx).differentiableAt.hasFDerivAt
  have hd : fderiv ℝ P x = D.prod R :=
    (((q.hasFDerivAt (x := F x)).comp x hDF).prodMk (R.hasFDerivAt (x := x))).fderiv
  have hlin (w : Coord m) : fderiv ℝ P x w = L w := by
    rw [hd]
    exact Prod.ext (hL w).symm rfl
  obtain ⟨e,he,hxe,hsub,hei⟩ := analyticPivotChartOfLinearEquivAt hW hx hP L.toLinearEquiv hlin
  let K : (ℝ × Coord m') → ℝ × Coord n' := fun t => A (F (e.symm t))
  let G := Prod.snd ∘ K
  let H : (ℝ × Coord m') → ℝ × Coord n' := fun t => (t.1,G t)
  have hK : AnalyticOnNhd ℝ K e.target := fun t ht =>
    (A.toContinuousLinearMap.analyticAt _).comp ((hF _ (hsub (e.map_target ht))).comp (hei t ht))
  have heq (t) (ht : t ∈ e.target) : K t = H t := by
    refine Prod.ext ((hA _).trans ?_) rfl
    exact (congrArg Prod.fst (congrFun he (e.symm t))).symm.trans (congrArg Prod.fst (e.right_inv
      ht))
  refine ⟨m',n',hm',hn',A,e,G,hxe,hsub,?_,heq,?_⟩
  · intro t ht
    exact ((ContinuousLinearMap.snd ℝ ℝ (Coord n')).analyticAt _).comp (hK t ht)
  · intro y hy hcrit
    have ht := e.map_source hy
    have hevt : H =ᶠ[𝓝 (e y)] K := by
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      exact (heq z hz).symm
    have hFd := (hF (e.symm (e y)) (hsub (e.map_target ht))).differentiableAt.hasFDerivAt
    have hKd := (A.toContinuousLinearMap.hasFDerivAt (x := F (e.symm (e y)))).comp (e y)
      (hFd.comp (e y) (hei _ ht).differentiableAt.hasFDerivAt)
    have hDK := (hKd.congr_of_eventuallyEq hevt).fderiv
    rw [e.left_inv hy] at hDK
    refine ⟨e y,⟨ht,?_⟩,?_⟩
    · intro hsur
      apply hcrit
      intro b
      obtain ⟨z,hz⟩ := hsur (A b)
      have hz' := congrArg (fun B : (ℝ × Coord m') →L[ℝ] (ℝ × Coord n') => B z) hDK
      exact ⟨fderiv ℝ (e.symm : ℝ × Coord m' → Coord m) (e y) z,A.injective (hz'.symm.trans hz)⟩
    · change H (e y) = A (F y)
      exact (heq _ ht).symm.trans (congrArg (fun s => A (F s)) (e.left_inv hy))

end C179Analytic.PositivePivotCriticalTransport
