/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Interior
public import LeanPool.LiYau.Form.Multiplier
public import LeanPool.LiYau.Weak.Comparison

/-! # The regular approximants of Definition `def:regular-solution` -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

/-- A sequence of time derivatives supplies the continuous versions.
Each spatial cutoff has an F-valued smooth representative on the interval. -/
def RegularOn (D : FormData μ F) (I : Set ℝ) (U : Set X) (v vt : ℝ → X → ℝ) : Prop :=
  D.Weak I U v ∧
  (∃ w : ℕ → ℝ → X → ℝ, w 0 = v ∧ w 1 = vt ∧ ∀ k,
    ContinuousOn (fun q : ℝ × X => w k q.1 q.2) (I ×ˢ U) ∧
    ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w k s x) (w (k+1) t x) t) ∧
  ∀ (χ : X → ℝ) (L : ℝ≥0), LipschitzWith L χ → HasCompactSupport χ → tsupport χ ⊆ U →
    ∃ g : ℝ → F, ContDiffOn ℝ ∞ g I ∧ ∀ t ∈ I, ∀ᵐ x ∂μ, D.j (g t) x = χ x * v t x

/-- Identification in the direction required by regular-solution PHI.
The abstract class must accept regular solutions on neighborhoods. -/
def AcceptsRegular (D : FormData μ F) (S : SolClass X) : Prop :=
  ∀ {I : Set ℝ} {U : Set X} {v vt : ℝ → X → ℝ}, IsOpen I → IsOpen U →
    D.RegularOn I U v vt → ∀ K ⊆ I ×ˢ U, S.Sol K v vt

variable [BorelSpace X] [SecondCountableTopology X] [ProperSpace X] [CompleteSpace F]
  {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ] {D : FormData G.μ F}
  {T : ℝ} {u v : ℝ → X → ℝ}

theorem Weak.regular_approx (hw : D.Weak (Ioo 0 T) univ u)
    (hc : Compatible G D) (hd : D.IsDirichlet)
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
      u q.1 q.2 = v q.1 q.2) :
    ∃ f ft : ℕ → ℝ → X → ℝ,
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => f n q.1 q.2)
        (fun q => v q.1 q.2) atTop (Ioo 0 T ×ˢ univ) ∧
      ∀ s z R, 0 < R → 0 < s-R^2 → s < T →
        ∀ᶠ n in atTop, D.RegularOn (Ioo (s-R^2) s) (ball z R) (f n) (ft n) := by
  obtain ⟨w,hconv,hw'⟩ := hw.approximants isOpen_Ioo isOpen_univ hv he
  refine ⟨fun n => w n 0,fun n => w n 1,hconv,?_⟩
  intro s z R _ hs ht
  have hk := (isCompact_closedBall z R).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall
  filter_upwards [hw' ((s-R^2)/2) ((s+T)/2) (s-R^2) s
    (Icc_subset_Ioo (by linarith) (by linarith)) (by linarith) (by linarith)
    (ball z R) isOpen_ball hk (subset_univ _)] with n hn
  refine ⟨(hn 0).1,⟨w n,rfl,rfl,fun k => (hn k).2.2⟩,?_⟩
  intro χ L hl hk' hχ
  obtain ⟨g,hg,hg'⟩ := (hn 0).2.1.lipschitz_cutoff hc hd isOpen_ball hl hk' hχ
  exact ⟨g,hg.contDiffOn,hg'⟩

theorem Weak.approx (hw : D.Weak (Ioo 0 T) univ u)
    (hc : Compatible G D) (hd : D.IsDirichlet) {S : SolClass X} (hr : D.AcceptsRegular S)
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
      u q.1 q.2 = v q.1 q.2) : SolClass.WeakSolData.Approx S T v := by
  obtain ⟨f,ft,hconv,hreg⟩ := hw.regular_approx hc hd hv he
  refine ⟨hv,?_⟩
  intro s z R hR hs ht
  refine ⟨f,ft,?_,hconv.mono (prod_mono (Ioo_subset_Ioo hs.le ht.le) (subset_univ _))⟩
  intro t y r _ hsub
  exact (hreg s z R hR hs ht).mono fun n hn => hr isOpen_Ioo isOpen_ball hn _ hsub

end LiYau.FormData
