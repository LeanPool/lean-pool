/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Harnack
public import LeanPool.LiYau.EssentialVersion

/-! # Oscillation decay and continuity under weak PHI -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [BorelSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
  {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ} {r₀ C : ℝ} {x : ℝ × X}

/-- Compare u-a and b-u at the same early point. The two improvements
in the late window sum to exactly (b-a)/C. -/
theorem Weak.contract (hd : D.IsDirichlet) (hphi : D.WeakPHI r₀ C)
    (hr₀ : 0 < r₀) (hC : 0 < C) (hi : IsOpen I) (hu : IsOpen U)
    (hw : D.Weak I U u) {V : Set (ℝ × X)} (ho : IsOpen V) (hx : x ∈ V)
    (hs : V ⊆ I ×ˢ U) {a b : ℝ}
    (hb : ∀ᵐ y ∂(volume : Measure ℝ).prod μ, y ∈ V → u y.1 y.2 ∈ Icc a b) :
    ∃ W : Set (ℝ × X), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∃ c d : ℝ, d-c = (1-1/C)*(b-a) ∧
        ∀ᵐ y ∂(volume : Measure ℝ).prod μ, y ∈ W → u y.1 y.2 ∈ Icc c d := by
  obtain ⟨r,hr,hm,ht⟩ := windows ho hx hr₀ (1/2) (by constructor <;> norm_num)
  let s := x.1+1/2*r^2
  let m := (volume : Measure ℝ).prod μ
  have he : IsOpen (early s x.2 r) := isOpen_Ioo.prod isOpen_ball
  have hn : (early s x.2 r).Nonempty :=
    ⟨(s-5*r^2/2,x.2),⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,mem_ball_self hr⟩
  have : NeZero (m.restrict (early s x.2 r)) :=
    ⟨mt Measure.restrict_eq_zero.mp (he.measure_pos m hn).ne'⟩
  have h₁ := hphi s x.2 r hr hm hi hu (ht.trans hs)
    (hd.affine hw hi.measurableSet hu.measurableSet 1 (-a))
    (hb.mono fun y hy h => by linarith [(hy (ht h)).1])
  have h₂ := hphi s x.2 r hr hm hi hu (ht.trans hs)
    (hd.affine hw hi.measurableSet hu.measurableSet (-1) b)
    (hb.mono fun y hy h => by linarith [(hy (ht h)).2])
  obtain ⟨q,hq,hq'⟩ := (h₁.and h₂).exists
  have hl : IsOpen (late s x.2 r) := isOpen_Ioo.prod isOpen_ball
  refine ⟨_,hl,⟨⟨by unfold s; nlinarith,by unfold s; nlinarith⟩,mem_ball_self hr⟩,
    (windows_sub s x.2 hr).2.trans ht,a+(u q.1 q.2-a)/C,b-(b-u q.1 q.2)/C,by ring,?_⟩
  apply (ae_restrict_iff' hl.measurableSet).mp
  filter_upwards [hq,hq'] with y hy hy'
  exact ⟨by linarith [show (u q.1 q.2-a)/C ≤ u y.1 y.2-a from (div_le_iff₀ hC).mpr (by linarith)],
    le_sub_comm.mpr ((div_le_iff₀ hC).mpr (by linarith))⟩

/-- Continuity of nonnegative integrated solutions under Definition hub(a). -/
theorem Weak.continuous_version (hd : D.IsDirichlet) (hphi : D.WeakPHI r₀ C)
    (hr₀ : 0 < r₀) (hC : 0 < C) (hi : IsOpen I) (hu : IsOpen U)
    (hw : D.Weak I U u)
    (hp : ∀ᵐ y ∂(volume : Measure ℝ).prod μ, y ∈ I ×ˢ U → 0 ≤ u y.1 y.2) :
    ∃ v : ℝ → X → ℝ, ContinuousOn (fun y : ℝ × X => v y.1 y.2) (I ×ˢ U) ∧
      ∀ᵐ y ∂((volume : Measure ℝ).prod μ).restrict (I ×ˢ U), u y.1 y.2 = v y.1 y.2 := by
  let m := (volume : Measure ℝ).prod μ
  suffices ∃ g : ℝ × X → ℝ, ContinuousOn g (I ×ˢ U) ∧
      (fun y : ℝ × X => u y.1 y.2) =ᵐ[m.restrict (I ×ˢ U)] g by
    obtain ⟨g,hg,he⟩ := this
    exact ⟨fun t z => g (t,z),hg,he⟩
  apply continuous_of_essential_oscillation
  intro y hy ε hε
  obtain ⟨V,ho,hv,hs,B,hb⟩ := hw.local_bound hphi hr₀ hi hu hp hy
  have step (n : ℕ) : ∃ W : Set (ℝ × X), IsOpen W ∧ y ∈ W ∧ W ⊆ I ×ˢ U ∧
      ∃ a b : ℝ, b-a = (1-1/C)^n*B ∧ ∀ᵐ z ∂m, z ∈ W → u z.1 z.2 ∈ Icc a b := by
    induction n with
    | zero => exact ⟨V,ho,hv,hs,0,B,by simp,hb⟩
    | succ n ih =>
      obtain ⟨W,hw',hy',hs',a,b,he,h⟩ := ih
      obtain ⟨W',h₁,h₂,h₃,c,d,h₄,h₅⟩ := hw.contract hd hphi hr₀ hC hi hu hw' hy' hs' h
      exact ⟨W',h₁,h₂,h₃.trans hs',c,d,by rw [h₄,he,pow_succ]; ring,h₅⟩
  by_cases h : 0 < B
  · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε h)
      (show 1-1/C < 1 by linarith [one_div_pos.mpr hC])
    obtain ⟨W,h₁,h₂,h₃,a,b,h₄,h₅⟩ := step n
    exact ⟨W,h₁,h₂,h₃,a,b,h₄.trans_lt ((lt_div_iff₀ h).mp hn),h₅⟩
  exact ⟨V,ho,hv,hs,0,B,by linarith,hb⟩

end LiYau.FormData
