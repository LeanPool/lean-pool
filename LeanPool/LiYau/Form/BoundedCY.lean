/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BoundedLog

/-! # Cheng–Yau for bounded signed harmonic form elements -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}


theorem bounded_cy (Y : h.HasCYBound d R C) (hr : 0 < r) (j : r ≤ R)
    (p : 0 < M) (b : ∀ᵐ x ∂μ.restrict (ball o (2 * r)), |D.j a x| ≤ M)
    (e : ∀ φ, D.Test (ball o (2 * r)) φ → D.energy a φ = 0) :
    ∀ᵐ x ∂μ.restrict (ball o r), √(h.formGamma d a x) ≤ 3*M*(C/r) := by
  let U := ball o (2*r)
  let f := fun x => min (2*M) (max (D.j a x - -M) 0) + M
  have l : D.LocalDomain U f := by
    have q := (h.localGamma_trunc d (U:=U)
      (.of_global (a:=a) (f:=⇑(D.j a)) EventuallyEq.rfl) (-M)
      (show 0 ≤ 2*M by positivity)).1
    simpa [f] using q.linear (h.local_const U M) 1 1
  have g (x) : f x ∈ Icc M (3*M) := by
    unfold f
    exact ⟨le_add_of_nonneg_left (le_min (by positivity) (le_max_right _ _)),
      by linarith [min_le_left (2*M) (max (D.j a x - -M) 0)]⟩
  have z : ∀ᵐ x ∂μ, x ∈ U → f x = D.j a x + 2*M := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp b] with x hx h'
    obtain ⟨j,k⟩ := abs_le.mp (hx h')
    unfold f
    rw [max_eq_left (sub_nonneg.mpr j),min_eq_right (by linarith)]
    ring
  have w : D.WeakPoisson U f (fun _ => 0) := by
    intro V v _ k i
    obtain ⟨u,hu⟩ := h.oneOn k
    have n : ∀ᵐ x ∂μ, x ∈ V → D.j u x = 1 :=
      hu.mono fun _ hx hi => hx (subset_closure hi)
    refine ⟨a+(2*M) • u,0,?_,ae_restrict_of_ae (Lp.coeFn_zero _ _ _),?_⟩
    · unfold Matches
      rw [map_add,map_smul]
      filter_upwards [ae_restrict_mem v.measurableSet,ae_restrict_of_ae n,ae_restrict_of_ae z,
        ae_restrict_of_ae (Lp.coeFn_add (D.j a) ((2*M) • D.j u)),
        ae_restrict_of_ae (Lp.coeFn_smul (2*M) (D.j u))] with x hx hn hz ha hs
      rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hn hx,mul_one,hz (i (subset_closure hx))]
    intro φ hφ
    have y : D.Test U φ := by
      obtain ⟨S,hS,jS,qS⟩ := hφ
      exact ⟨S,hS,jS.trans (subset_closure.trans i),qS⟩
    simp [e φ y,h.stronglyLocal V v φ hφ u 1 n]
  have y := Y o r hr j f w (Eventually.of_forall fun x _ => p.trans_le (g x).1)
  have i : ball o r ⊆ U := ball_subset_ball (by linarith)
  filter_upwards [y,ae_restrict_of_ae_restrict_of_subset i
    (h.bounded_log d isOpen_ball l p (fun x _ => g x)),
    ae_restrict_of_ae_restrict_of_subset i (h.localGamma_local d isOpen_ball z),
    ae_restrict_of_ae (h.localGamma_global d (u:=a) (f:=⇑(D.j a)) EventuallyEq.rfl)]
    with x hx hb hz he
  rw [← he,← hz]
  exact hb.trans (mul_le_mul_of_nonneg_left hx (by positivity))

end
end LiYau.FormData.IsDirichlet
