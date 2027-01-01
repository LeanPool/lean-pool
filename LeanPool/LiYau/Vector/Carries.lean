/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PatchBalls

/-! # Transport of paths under local maps of control systems -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X F G Y ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [MetricSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
  {V : ι → Field I X} {W : β → Field J Y}
  {U : Set X} {x y : X} {r : ℝ} {e : X → Y}
  [Fintype ι] [Fintype β]

/-- The differential of the map sends the unit horizontal control ball into the target control
ball. -/
def Carries (V : ι → Field I X) (W : β → Field J Y) (e : X → Y) (U : Set X) :=
  ∀ x ∈ U, MDifferentiableAt I J e x ∧ ∀ a : ι → ℝ, (∑ i, a i^2) ≤ 1 →
    ∃ b : β → ℝ, (∑ i, b i^2) ≤ 1 ∧
      mfderiv I J e x (∑ i, a i • (V i).val x) = ∑ j, b j • (W j).val (e x)

theorem Carries.velocity (d : Carries V W e U) {γ : ℝ → X} {a : ι → ℝ} {s : ℝ}
    (i : γ s ∈ U) (l : (∑ j, a j ^ 2) ≤ 1) (v : Velocity V γ s a) :
    ∃ b : β → ℝ, (∑ j, b j^2) ≤ 1 ∧ Velocity W (e ∘ γ) s b := by
  obtain ⟨c,k⟩ := d _ i
  obtain ⟨b,p,h⟩ := k a l
  refine ⟨b,p,?_⟩
  apply (c.hasMFDerivAt.comp s v).congr_mfderiv
  ext
  change mfderiv I J e (γ s) ((1:ℝ) • ∑ j, a j • (V j).val (γ s)) =
    (1:ℝ) • (∑ j, b j • (W j).val (e (γ s)))
  rw [one_smul,one_smul,h]

theorem Carries.travel (d : Carries V W e U) (h : Travel V x y r)
    (k : ∀ z t, Travel V x z t → t ≤ r → z ∈ U) : Travel W (e x) (e y) r := by
  induction h with
  | @arc r γ p c v =>
    have g (s) (i : s ∈ Icc 0 r) : γ s ∈ U :=
      k _ s (Travel.arc i.1 (c.mono (Icc_subset_Icc le_rfl i.2))
        fun t l => v _ ⟨l.1,l.2.trans_le i.2⟩) i.2
    refine Travel.arc (γ:=e ∘ γ) p (fun s i =>
      (d _ (g _ i)).1.continuousAt.comp_continuousWithinAt (c s i)) ?_
    intro s i
    obtain ⟨a,b,w⟩ := v s i
    exact d.velocity (g _ (Ioo_subset_Icc_self i)) b w
  | @join x y z r s h g ih ig =>
    exact (ih (fun u t e l => k _ _ e (l.trans (le_add_of_nonneg_right g.nonneg))))
      |>.join (ig (fun u t e l => k _ _ (h.join e) (add_le_add_right l _)))

variable [PreconnectedSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [FiniteDimensional ℝ E]

theorem Carries.short (d : Carries V W e U) (A : Accessible V)
    (o : IsOpen U) (i : x ∈ U) (p : 0 < r) :
    ∀ᶠ y in 𝓝 x, ∃ t < r, Travel W (e x) (e y) t := by
  obtain ⟨s,q,k⟩ := A.separate o i
  filter_upwards [A x _ (lt_min p q)] with y j
  obtain ⟨t,m,v⟩ := j
  exact ⟨t,m.trans_le (min_le_left _ _),d.travel v (fun z t w g =>
    k z (w.lower.trans_lt (g.trans_lt (m.trans_le (min_le_right _ _)))))⟩


omit [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E] in
theorem Carries.compare (d : Carries V W e U) (A : Accessible V)
    (k : ∀ z, duration V x z < r → z ∈ U) (j : duration V x y < r) :
    duration W (e x) (e y) ≤ duration V x y := by
  by_contra! b
  apply (lt_min j b).not_ge
  apply (A.infimum x y).2
  intro s i
  by_cases a : s < r
  · exact (min_le_right _ _).trans (d.travel i
      (fun z t v l => k _ (v.lower.trans_lt (l.trans_lt a)))).lower
  exact (min_le_left _ _).trans (le_of_not_gt a)

theorem Carries.window (d : Carries V W e U) (A : Accessible V)
    (o : IsOpen U) (i : x ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∀ z, duration V y z < r →
      z ∈ U ∧ duration W (e y) (e z) ≤ duration V y z := by
  obtain ⟨a,p,k⟩ := A.window o i
  exact ⟨a,p,k.mono fun y j z b => ⟨j z b,d.compare A j b⟩⟩

end
end LiYau.VectorForm
