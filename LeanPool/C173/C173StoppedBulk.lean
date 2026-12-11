/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StoppedRiemann
public import LeanPool.C173.C173ForceSliceMoments

/-! # Consistently stopped bulk likelihood identities on the native grid -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C173

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The physical one-coordinate action up to an elapsed horizon, before
division by 8T. -/
def nativeActionUntilCoord (path : GibbsQuarticPath P K 0 0 T)
    (u ρ : ℝ) (w : Ω) (i : ι) : ℝ :=
  let x (s : ℝ) := path.state s w i
  (-u * (x 0 ^ 4 + x ρ ^ 4) +
    (-4*u) * (∫ s in 0..ρ, x s ^ 3 * quarticForce K 0 0 (path.state s w) i) +
    (12*u*T) * (∫ s in 0..ρ, x s ^ 2) -
    (2*u^2) * (∫ s in 0..ρ, x s ^ 6))

/-- The one-coordinate action at the actual first radius stop. -/
def nativeStoppedActionCoord (path : GibbsQuarticPath P K 0 0 T)
    (u R τ : ℝ) (w : Ω) (i : ι) : ℝ :=
  nativeActionUntilCoord path u (radiusStop path R τ w) w i

/-- The finite action keeps the same quartic endpoints and exact native
integrals, with left sampling in each active cell. -/
def nativeGridBulkCoord (path : GibbsQuarticPath P K 0 0 T)
    (u : ℝ) (t : ℕ → ℝ≥0) (k : ℕ) (w : Ω) (i : ι) : ℝ :=
  -u * ((path.state 0 w i)^4 + (path.state (t k) w i)^4) +
    ∑ j ∈ Finset.range k,
      Call13.limitingRow u T (path.state (t j) w i) (nativeHarmonicCell path t w i j)

/-- The native endpoint and bulk terms converge on each continuous reference
path as its deterministic grid mesh tends to zero. -/
theorem nativeGridBulkCoord_tendsto (path : GibbsQuarticPath P K 0 0 T)
    {A : Type*} {l : Filter A} (u R : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (w : Ω)
    (hstate : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ))
    (i : ι) {n : A → ℕ} {t : A → ℕ → ℝ≥0} {δ : A → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0)) :
    Tendsto (fun a ↦ nativeGridBulkCoord path u (t a)
      (nativeStopPrefix path R τ (t a) (n a) w) w i) l
      (𝓝 (nativeStoppedActionCoord path u R τ w i)) := by
  let k (a : A) := nativeStopPrefix path R τ (t a) (n a) w
  let p (a : A) (j : ℕ) := (t a j : ℝ)
  let ρ := radiusStop path R τ w
  have hρ := radiusStop_mem_Icc path hτ (R := R) w
  have hp (a : A) : Monotone (p a) := fun _ _ h ↦ by exact_mod_cast ht a h
  have hcut (a : A) : k a ≤ n a ∧ p a (k a) ∈ Icc ρ τ ∧ p a (k a) - ρ ≤ δ a := by
    obtain ⟨j, hj, hact, hlow, hclose⟩ :=
      radius_stop_grid_prefix path hτ (hδ a) w hstate (ht a) (h0 a) (hend a) (hm a)
    have he : k a = j := nativeStopPrefix_eq path hj hact
    rw [he]
    refine ⟨hj, ⟨hlow, ?_⟩, hclose⟩
    exact (hp a hj).trans_eq (hend a)
  have hKmesh (a : A) (j : ℕ) (hj : j < k a) : p a (j+1) - p a j ≤ δ a :=
    hm a j (hj.trans_le (hcut a).1)
  let x (s : ℝ) := path.state s w i
  let g (s : ℝ) := quarticForce K 0 0 (path.state s w) i
  have hx : ContinuousOn x (Icc 0 τ) := (continuous_apply i).comp_continuousOn hstate
  have hg : ContinuousOn g (Icc 0 τ) :=
    ((continuous_apply i).comp (continuous_quarticForce K 0 0)).comp_continuousOn hstate
  have hA := stopped_left_integral_tendsto hρ (hx.pow 3) hg p k δ hp h0
    (fun a ↦ (hcut a).2.1) hKmesh (fun a ↦ (hcut a).2.2) hlim
  have htime (m : ℕ) :
      Tendsto (fun a ↦ ∑ j ∈ Finset.range (k a), x (p a j)^m * (p a (j+1) - p a j))
        l (𝓝 (∫ s in 0..ρ, x s ^ m)) := by
    simpa only [Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one] using
      (stopped_left_integral_tendsto hρ (hx.pow m) (continuousOn_const (c := (1 : ℝ)))
        p k δ hp h0 (fun a ↦ (hcut a).2.1) hKmesh (fun a ↦ (hcut a).2.2) hlim)
  have hρlim : Tendsto (fun a ↦ p a (k a)) l (𝓝 ρ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun a ↦ ρ + δ a) tendsto_const_nhds ?_
      (fun a ↦ (hcut a).2.1.1) (fun a ↦ by linarith only [(hcut a).2.2])
    simpa only [add_zero] using (tendsto_const_nhds (x := ρ)).add hlim
  have hxEnd : Tendsto (fun a ↦ x (p a (k a))) l (𝓝 (x ρ)) :=
    (hx ρ hρ).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hρlim, Eventually.of_forall (fun a ↦ ⟨hρ.1.trans (hcut a).2.1.1, (hcut a).2.1.2⟩)⟩)
  have hendpoint := (tendsto_const_nhds (x := -u)).mul
    ((tendsto_const_nhds (x := x 0 ^ 4)).add (hxEnd.pow 4))
  have hlim' := ((hendpoint.add ((tendsto_const_nhds (x := -4*u)).mul hA)).add
    ((tendsto_const_nhds (x := 12*u*T)).mul (htime 2))).sub
    ((tendsto_const_nhds (x := 2*u^2)).mul (htime 6))
  simp only [Pi.pow_apply] at hlim'
  convert hlim' using 1
  · funext a
    unfold nativeGridBulkCoord
    simp only [Call13.limitingRow, nativeHarmonicCell]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_sub_assoc, ← add_assoc,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc, x, p, k, g]
    ring
  · rfl

end
end C173
