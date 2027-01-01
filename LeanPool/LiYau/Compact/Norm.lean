/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import LeanPool.LiYau.Compact.Gap

/-!
# Attainment of the mean-zero L² norm

The time-one image of the mean-zero unit ball has compact closure in the
uniform norm. A maximizer on this closure itself saturates the L² estimate,
by self-adjointness. No weak compactness or choice of L² representatives is needed.
-/

@[expose] public section

open MeasureTheory Filter Set Metric Topology BoundedContinuousFunction

namespace LiYau.GradientKernel


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [CompactSpace X] (G : GradientKernel X) [IsFiniteMeasure G.μ]

lemma heat_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {g : X → ℝ} (hg : Integrable g G.μ) :
    G.heat s (G.heat t g) = G.heat (s+t) g := by
  funext x
  refine (G.heat_pairing ht (G.integrable s hs x) hg).2.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h : G.heat t (G.p s x) y = G.p (s+t) x y := by
    rw [heat, G.semigroup s hs t ht x y]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      dsimp only; rw [G.symm t y z, mul_comm])
  dsimp only
  rw [h]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X]
  [IsFiniteMeasure G.μ] in
lemma heat_mul (t c : ℝ) (g : X → ℝ) :
    G.heat t (fun z => c * g z) = fun z => c * G.heat t g z := by
  funext x
  rw [heat, heat, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X]
  [IsFiniteMeasure G.μ] in
lemma l2Sq_mul (c : ℝ) (g : X → ℝ) :
    G.l2Sq (fun z => c * g z) = c^2 * G.l2Sq g := by
  simp only [l2Sq, mul_pow, integral_const_mul]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X]
  [IsFiniteMeasure G.μ] in
lemma l2Sq_nonneg (g : X → ℝ) : 0 ≤ G.l2Sq g := integral_nonneg fun _ => sq_nonneg _

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X]
  [IsFiniteMeasure G.μ] in
lemma ae_zero_of_l2Sq_eq_zero {g : X → ℝ} (hg : Integrable (fun z => g z ^ 2) G.μ)
    (h : G.l2Sq g = 0) : g =ᵐ[G.μ] 0 := by
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hg).mp h] with z hz
  exact sq_eq_zero_iff.mp hz

omit [SecondCountableTopology X] [IsFiniteMeasure G.μ] in
lemma heat_diff {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hg : Integrable g G.μ)
    {x z : X} {d : ℝ} (hd : ∀ y, |G.p t x y - G.p t z y| ≤ d) :
    dist (G.heat t g x) (G.heat t g z) ≤ d * ∫ y, |g y| ∂G.μ := by
  rw [dist_eq_norm, heat, heat, ← integral_sub (G.heat_row_integrable ht hg x)
    (G.heat_row_integrable ht hg z),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((G.heat_row_integrable ht hg x).sub' (G.heat_row_integrable ht hg z)).norm
    (hg.abs.const_mul d) fun y => ?_)
  dsimp
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hd y) (abs_nonneg _)

omit [SecondCountableTopology X] [IsFiniteMeasure G.μ] in
private lemma modulus {t : ℝ} (ht : 0 < t) {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ δ > 0, ∀ x z, dist x z < δ → ∀ g : X → ℝ, Integrable g G.μ →
      (∫ y, |g y| ∂G.μ) ≤ B → dist (G.heat t g x) (G.heat t g z) < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (G.heat_joint ht)) (ε / (2*B)) (by positivity)
  refine ⟨δ,hδ,fun x z hx g hg hb => ?_⟩
  have hh : ∀ y, |G.p t x y - G.p t z y| ≤ ε / (2*B) := fun y => by
    rw [← Real.dist_eq]
    exact (hd (a := (x,y)) (b := (z,y)) (by simpa [Prod.dist_eq] using hx)).le
  refine (G.heat_diff ht hg hh).trans_lt ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ ε / (2*B))).trans_lt ?_)
  field_simp
  linarith

omit [SecondCountableTopology X] [IsFiniteMeasure G.μ] in
lemma heat_cont {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hg : Integrable g G.μ) :
    Continuous (G.heat t g) := by
  rw [Metric.continuous_iff]
  intro z ε he
  have hh : 0 ≤ ∫ y, |g y| ∂G.μ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨δ,hδ,hd⟩ := G.modulus ht (show 0 < (∫ y, |g y| ∂G.μ) + 1 by linarith) he
  exact ⟨δ,hδ,fun x hx => hd x z hx g hg (by linarith)⟩

private def images : Set (X →ᵇ ℝ) :=
  {u | ∃ g : X → ℝ, Integrable g G.μ ∧ Integrable (fun z => g z ^ 2) G.μ ∧
    (∫ z, g z ∂G.μ) = 0 ∧ G.l2Sq g ≤ 1 ∧ (u : X → ℝ) = G.heat 1 g}

omit [SecondCountableTopology X] in
private lemma images_compact : IsCompact (closure G.images) := by
  let B := G.μ.real univ + 1
  have hB : 0 < B := by unfold B; positivity
  have hb (g : X → ℝ) (hg : Integrable g G.μ) (h2 : Integrable (fun z => g z ^ 2) G.μ)
      (he : G.l2Sq g ≤ 1) : (∫ z, |g z| ∂G.μ) ≤ B := by
    have hc : Integrable (fun _ : X => (1:ℝ)) G.μ := integrable_const _
    have h := integral_mono hg.abs (hc.add h2) (fun z => by
      dsimp; nlinarith [sq_abs (g z), sq_nonneg (|g z| - 1)])
    rw [integral_add' hc h2, integral_const, smul_eq_mul] at h
    unfold B
    unfold l2Sq at he
    linarith
  obtain ⟨M,hM⟩ := G.p_bound one_pos
  refine arzela_ascoli (closedBall 0 (|M| * B)) (isCompact_closedBall _ _) G.images ?_ ?_
  · rintro u x ⟨g,hg,h2,_,he,hu⟩
    rw [mem_closedBall, dist_zero_right, hu, heat]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y, |M| * |g y| ∂G.μ := by
        refine integral_mono (G.heat_row_integrable one_pos hg x).norm
          (hg.abs.const_mul |M|) fun y => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hM x y).trans (le_abs_self _)) (abs_nonneg _)
      _ ≤ _ :=
        by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hb g hg h2 he) (abs_nonneg _)
  · intro z
    rw [Metric.equicontinuousAt_iff]
    intro ε he
    obtain ⟨δ,hδ,hd⟩ := G.modulus one_pos hB he
    refine ⟨δ,hδ,fun x hx u => ?_⟩
    obtain ⟨g,hg,h2,_,h,hu⟩ := u.property
    change dist (u.val z) (u.val x) < ε
    rw [hu]
    exact hd z x (by rwa [dist_comm]) g hg (hb g hg h2 h)

omit [SecondCountableTopology X] [CompactSpace X] in
private lemma int_cont : Continuous (fun u : X →ᵇ ℝ => ∫ z, u z ∂G.μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (G.μ univ).toNNReal) ?_).continuous
  intro u v
  rw [dist_eq_norm, ← integral_sub (u.integrable _) (v.integrable _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono ((u.integrable G.μ).sub' (v.integrable _)).norm
    (integrable_const ‖u-v‖) (fun z => (u-v).norm_coe_le_norm z)
  rw [integral_const, smul_eq_mul, ← dist_eq_norm] at h
  exact h

/-- The optimum squared contraction constant at time one is attained
provided it is positive. -/
lemma norm_max :
    ∃ u : X →ᵇ ℝ, (∫ z, u z ∂G.μ) = 0 ∧
      (∀ g : X → ℝ, Integrable g G.μ → Integrable (fun z => g z ^ 2) G.μ →
        (∫ z, g z ∂G.μ) = 0 → G.l2Sq (G.heat 1 g) ≤ G.l2Sq u * G.l2Sq g) ∧
      G.l2Sq u ^ 2 ≤ G.l2Sq (G.heat 1 u) := by
  have hn : G.images.Nonempty := by
    refine ⟨0, fun _ => 0, integrable_zero _ _ _, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [l2Sq]
    · ext x
      simp [heat]
  have hc : Continuous (fun u : X →ᵇ ℝ => G.l2Sq u) :=
    G.int_cont.comp (continuous_id.pow 2)
  obtain ⟨u,hu,hmax⟩ := G.images_compact.exists_isMaxOn hn.closure hc.continuousOn
  have hz : (∫ z, u z ∂G.μ) = 0 := by
    refine closure_minimal (s := G.images) (t := {v | (∫ z, v z ∂G.μ) = 0})
      ?_ (isClosed_eq G.int_cont continuous_const) hu
    rintro v ⟨g,hg,_,hz,_,hv⟩
    change (∫ z, v z ∂G.μ) = 0
    rw [hv, (G.heat_preserve G.compact_mass one_pos hg).2, hz]
  refine ⟨u,hz,?_,?_⟩
  · intro g hg h2 h0
    rcases (G.l2Sq_nonneg g).eq_or_lt with he | he
    · have h := G.ae_zero_of_l2Sq_eq_zero h2 he.symm
      have hh : G.heat 1 g = 0 := by
        funext x
        apply integral_eq_zero_of_ae
        filter_upwards [h] with y hy
        simp [hy]
      rw [hh, ← he]
      simp [l2Sq]
    let c := (Real.sqrt (G.l2Sq g))⁻¹
    have hc2 : c^2 * G.l2Sq g = 1 := by
      unfold c; rw [inv_pow, Real.sq_sqrt he.le, inv_mul_cancel₀ he.ne']
    let f := fun z => c * g z
    have hf : Integrable f G.μ := hg.const_mul _
    let v := mkOfCompact (⟨G.heat 1 f, G.heat_cont one_pos hf⟩ : C(X,ℝ))
    have hv : v ∈ G.images := by
      refine ⟨f,hf,?_,?_,?_,rfl⟩
      · simpa only [f, mul_pow] using h2.const_mul (c^2)
      · simp only [f, integral_const_mul, h0, mul_zero]
      · exact le_of_eq ((G.l2Sq_mul c g).trans hc2)
    have h : G.l2Sq (G.heat 1 f) ≤ G.l2Sq u := hmax (subset_closure hv)
    unfold f at h
    rw [G.heat_mul, G.l2Sq_mul] at h
    have hh := mul_le_mul_of_nonneg_right h he.le
    rwa [mul_right_comm, hc2, one_mul] at hh
  -- Test against u on the image ball, then pass to its closure.
  · let c := G.l2Sq u
    let F := fun v : X →ᵇ ℝ => 2*c * ∫ z, u z * v z ∂G.μ
    have hF : Continuous F :=
      continuous_const.mul (G.int_cont.comp (continuous_const.mul continuous_id))
    have h : F u ≤ c^2 + G.l2Sq (G.heat 1 u) := by
      refine closure_minimal (s := G.images)
        (t := {v | F v ≤ c^2 + G.l2Sq (G.heat 1 u)}) ?_
        (isClosed_le hF continuous_const) hu
      rintro v ⟨g,hg,h2,_,he,hv⟩
      change 2*c * (∫ z, u z * v z ∂G.μ) ≤ _
      have hi := u.integrable G.μ
      rw [hv, (G.heat_pairing one_pos hi hg).2, ← integral_const_mul]
      have hq := (G.heat_square G.compact_mass one_pos hi).1
      have hp := (G.heat_pairing one_pos hg hi).1
      have hk := integral_mono (hp.const_mul (2*c)) ((h2.const_mul (c^2)).add hq)
        (fun z => by dsimp; nlinarith only [sq_nonneg (c * g z - G.heat 1 u z)])
      rw [integral_add' (h2.const_mul (c^2)) hq, integral_const_mul, integral_const_mul] at hk
      simp only [mul_comm (g _) (G.heat 1 u _)] at hk
      rw [integral_const_mul]
      refine hk.trans (add_le_add_left ?_ _)
      simpa only [mul_one, l2Sq] using mul_le_mul_of_nonneg_left he (sq_nonneg c)
    change 2*c * (∫ z, u z * u z ∂G.μ) ≤ _ at h
    simp only [← sq] at h
    change 2*c*c ≤ c^2 + G.l2Sq (G.heat 1 u) at h
    change c^2 ≤ _
    linarith

end LiYau.GradientKernel
