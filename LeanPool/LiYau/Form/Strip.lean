/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Weak
public import LeanPool.LiYau.Weak.Representation

/-!
# From a single integrated equation to all translated cylinders

The existing local solution interface has an opaque predicate. Its identification
with the positive form equation is an explicit hypothesis only at the interface.
-/

@[expose] public section

open MeasureTheory Set Metric

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (D : FormData μ F)

/-- A weak solution on a neighborhood, with positivity on the closed cylinder. -/
def Cylinder (s : ℝ) (z : X) (R : ℝ) (v : ℝ → X → ℝ) : Prop :=
  Positive μ (cyl s z R) v ∧ ∃ I U, IsOpen I ∧ IsOpen U ∧
    cyl s z R ⊆ I ×ˢ U ∧ D.Weak I U v

/-- A weak heat solution that is positive on the full positive-time strip. -/
def PositiveWeak (T : ℝ) (u : ℝ → X → ℝ) : Prop :=
  D.Weak (Ioo 0 T) univ u ∧ Positive μ (Ioo 0 T ×ˢ univ) u

variable {D} {u : ℝ → X → ℝ} {T : ℝ}

theorem PositiveWeak.cylinder [SFinite μ] (hu : D.PositiveWeak T u)
    (a : ℝ) (ha : 0 ≤ a) (s : ℝ) (z : X) (R : ℝ)
    (hs : 0 < s - R ^ 2) (ht : a + s < T) :
    D.Cylinder s z R (fun t => u (a+t)) := by
  let I := (fun t => a+t) ⁻¹' Ioo 0 T
  have hsub : cyl s z R ⊆ I ×ˢ univ := by
    intro q hq
    exact ⟨⟨by dsimp; linarith [hq.1.1],by dsimp; linarith [hq.1.2]⟩,mem_univ _⟩
  refine ⟨?_,I,univ,isOpen_Ioo.preimage (by fun_prop),isOpen_univ,hsub,hu.1.translate a⟩
  filter_upwards [hu.2.translate a] with q h
  exact fun hq => h (hsub hq)

variable {S : SolClass X} {W : SolClass.WeakSolData S}

theorem PositiveWeak.onStrip [SFinite μ] (hu : D.PositiveWeak T u)
    (hw : W.Weak = D.Cylinder) : W.OnStrip T u := by
  intro a ha s z R _ hs ht
  rw [hw]
  exact hu.cylinder a ha s z R hs ht

end LiYau.FormData

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] [Nonempty X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (G : LinkKernel X)
  {D : FormData G.μ F} {W : SolClass.WeakSolData G.S}
  {A Λ δ T : ℝ} {u : ℝ → X → ℝ}

/-- The global hypothesis is the unshifted integrated weak equation plus
a.e. positivity. Local analytic inputs are supplied by W for this predicate. -/
theorem form_representation (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) (hw : W.Weak = D.Cylinder) (hT : 0 < T)
    (hu : D.PositiveWeak T u) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ (∀ t ∈ Ioo 0 T, ∀ x, Integrable (G.p t x) ν) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = ∫ z, G.p q.1 q.2 z ∂ν := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  exact G.weak_representation hA hΛ hδ hLY hT (hu.onStrip hw)

/-- Li–Yau for a solution given by a single integrated equation. -/
theorem form_positive_LY (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) (hw : W.Weak = D.Cylinder) (hT : 0 < T)
    (hu : D.PositiveWeak T u) :
    ∃ v w : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
      ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (v t x)) ∧
        ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  exact G.positive_LY_strip hA hΛ hδ hLY hT (hu.onStrip hw)

/-- A single integrated equation on the positive time axis suffices for
all time horizons simultaneously. -/
theorem form_representation_forever (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) (hw : W.Weak = D.Cylinder)
    (hu : D.Weak (Ioi 0) univ u) (hp : FormData.Positive G.μ (Ioi 0 ×ˢ univ) u) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ (∀ t > 0, ∀ x, Integrable (G.p t x) ν) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioi 0 ×ˢ univ),
        u q.1 q.2 = ∫ z, G.p q.1 q.2 z ∂ν := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  refine G.weak_representation_forever hA hΛ hδ hLY (W := W) ?_
  intro b _
  have hb : D.PositiveWeak b u :=
    ⟨hu.restrict isOpen_Ioo isOpen_univ Ioo_subset_Ioi_self Subset.rfl,
      hp.mono fun _ h hq => h ⟨hq.1.1,hq.2⟩⟩
  exact hb.onStrip hw

end LiYau.LinkKernel
