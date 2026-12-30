/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardShooting
public import LeanPool.SchrodingerPoissonConvergence.ChoquardOriginData
public import Mathlib.Topology.Connected.Clopen

/-! # Matching the analytic germ to the continuation flow -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology
noncomputable section

/-- At a common launch radius the entire state for the continuation
    flow depends continuously on the central amplitude. -/
theorem choquard_log_origin_continuous (M t : ℝ) (hM : 1 ≤ M)
    (ht : M * (Real.exp t) ^ 2 < 1) :
    ContinuousOn (fun a => choquardLogOrigin a t) (Icc (-M) M) := by
  let s := (Real.exp t) ^ 2
  obtain ⟨hu, hw, hp, hq⟩ := choquard_origin_data_continuous M s hM
    (by rwa [abs_of_nonneg (sq_nonneg (Real.exp t))])
  exact continuousOn_const.prodMk
    (hu.prodMk ((continuousOn_const.mul hp).prodMk (hw.prodMk (continuousOn_const.mul hq))))

/-- On any connected open interval, matching at one time determines
    the full solution throughout that interval. -/
theorem choquard_unique_on {D : Set ℝ} (hopen : IsOpen D) (hconn : IsPreconnected D)
    {f g : ℝ → ChoquardState} {t₀ : ℝ} (ht₀ : t₀ ∈ D)
    (hf : ∀ t ∈ D, HasDerivAt f (choquardField (f t)) t)
    (hg : ∀ t ∈ D, HasDerivAt g (choquardField (g t)) t)
    (h₀ : f t₀ = g t₀) : EqOn f g D := by
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hconn
  let E : Set D := {t | f t = g t}
  have hfcont : ContinuousOn f D := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgcont : ContinuousOn g D := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hclosed : IsClosed E := isClosed_eq hfcont.domRestrict hgcont.domRestrict
  have hopenE : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hD : D ∈ 𝓝 (x : ℝ) := hopen.mem_nhds x.property
    have h := choquard_local_unique (mem_of_superset hD hf) (mem_of_superset hD hg) hx
    exact continuous_subtypeVal.continuousAt h
  have heq := isClopen_iff.mp (show IsClopen E from ⟨hclosed, hopenE⟩)
  have hmem : (⟨t₀, ht₀⟩ : D) ∈ E := h₀
  have hAll : E = univ := heq.resolve_left (ne_empty_iff_nonempty.mpr ⟨_, hmem⟩)
  intro t ht
  have hmem' : (⟨t, ht⟩ : D) ∈ E := hAll.symm ▸ mem_univ _
  exact hmem'

private def zeroMatterOrbit (r₀ w₀ q₀ t₀ t : ℝ) : ChoquardState :=
  (r₀ * Real.exp (t - t₀), 0, 0, w₀ + q₀ * (1 - Real.exp (t₀ - t)), q₀ * Real.exp (t₀ - t))

private theorem zero_matter_orbit_solves (r₀ w₀ q₀ t₀ t : ℝ) :
    HasDerivAt (zeroMatterOrbit r₀ w₀ q₀ t₀)
      (choquardField (zeroMatterOrbit r₀ w₀ q₀ t₀ t)) t := by
  have hp : HasDerivAt (fun z => Real.exp (z - t₀)) (Real.exp (t - t₀)) t := by
    change HasDerivAt (Real.exp ∘ (fun z : ℝ => id z - t₀)) (Real.exp (t - t₀)) t
    rw [← mul_one (Real.exp (t - t₀))]
    exact (Real.hasDerivAt_exp (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀)
  have hn : HasDerivAt (fun z => Real.exp (t₀ - z)) (-Real.exp (t₀ - t)) t := by
    change HasDerivAt (Real.exp ∘ (fun z : ℝ => t₀ - id z)) (-Real.exp (t₀ - t)) t
    rw [← mul_neg_one (Real.exp (t₀ - t))]
    exact (Real.hasDerivAt_exp (t₀ - t)).comp t ((hasDerivAt_id t).const_sub t₀)
  have hw : HasDerivAt (fun z => w₀ + q₀ * (1 - Real.exp (t₀ - z))) (q₀ * Real.exp (t₀ - t)) t := by
    simpa only [neg_neg] using ((hn.const_sub 1).const_mul q₀).const_add w₀
  have hq : HasDerivAt (fun z => q₀ * Real.exp (t₀ - z)) (-(q₀ * Real.exp (t₀ - t))) t := by
    simpa only [mul_neg] using hn.const_mul q₀
  have hf : choquardField (zeroMatterOrbit r₀ w₀ q₀ t₀ t) =
      (r₀ * Real.exp (t - t₀), 0, 0, q₀ * Real.exp (t₀ - t), -(q₀ * Real.exp (t₀ - t))) := by
    simp only [zeroMatterOrbit, choquardField, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      zero_sub]
  rw [hf]
  exact (hp.const_mul r₀).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hw.prodMk hq)))

/-- A matter zero with zero slope implies identically zero matter on
    the connected existence interval. In particular the first zero of
    a shot with nonzero central amplitude cannot be a double zero. -/
theorem choquard_no_double_zero {D : Set ℝ} (hopen : IsOpen D) (hconn : IsPreconnected D)
    {f : ℝ → ChoquardState} {t₀ : ℝ} (ht₀ : t₀ ∈ D)
    (hf : ∀ t ∈ D, HasDerivAt f (choquardField (f t)) t)
    (hu : (f t₀).2.1 = 0) (hp : (f t₀).2.2.1 = 0) :
    ∀ t ∈ D, (f t).2.1 = 0 := by
  let g := zeroMatterOrbit (f t₀).1 (f t₀).2.2.2.1 (f t₀).2.2.2.2 t₀
  have h₀ : f t₀ = g t₀ := by
    simp only [g, zeroMatterOrbit, sub_self, Real.exp_zero, mul_one, mul_zero, add_zero]
    conv_lhs => rw [show f t₀ = ((f t₀).1, (f t₀).2.1, (f t₀).2.2.1,
      (f t₀).2.2.2.1, (f t₀).2.2.2.2) from rfl, hu, hp]
  have heq := choquard_unique_on hopen hconn ht₀ hf
    (fun t _ => zero_matter_orbit_solves _ _ _ _ t) h₀
  intro t ht
  rw [heq ht]
  rfl

/-- The local flow initialized by the exact germ is the same shot on
    their overlap, so the continuation keeps the germ's data. -/
theorem choquard_origin_enters_flow (a M t₀ : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (ht₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    ∃ (ε : ℝ) (_ : 0 < ε) (g : ℝ → ChoquardState),
      g =ᶠ[𝓝 t₀] choquardLogOrigin a ∧ ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt g (choquardField (g t)) t := by
  have hSmooth := choquard_field_smooth.contDiffAt (x := choquardLogOrigin a t₀)
  obtain ⟨g, hg₀, ε, hε, hg⟩ :=
    hSmooth.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hcond : IsOpen {t : ℝ | (2 * (2 * M ^ 2) ^ 2) * (Real.exp t) ^ 2 < 1} := by
    exact isOpen_lt (continuous_const.mul (Real.continuous_exp.pow 2)) continuous_const
  have hG : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (choquardField (g t)) t := by
    filter_upwards [Ioo_mem_nhds (a := t₀ - ε) (b := t₀ + ε)
      (x := t₀) (by linarith) (by linarith)] with t ht
    exact hg t ht
  have hOrigin : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (choquardLogOrigin a) (choquardField (choquardLogOrigin a t)) t := by
    filter_upwards [hcond.mem_nhds ht₀] with t ht
    exact choquard_log_origin_solves a M t hM ha ht
  exact ⟨ε, hε, g, choquard_local_unique hG hOrigin hg₀, hg⟩

end
end C19SchrodingerPoisson
