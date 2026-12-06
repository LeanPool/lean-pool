/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143PoolResolventLimitProbe
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded-time strong convergence of the common-space occupation caps. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped LinearPMap

namespace AbPhLean.C143Pool

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Strong convergence of contractions is uniform on each compact set of input vectors. -/
theorem resolvent_tendsto_uniformly_on_compact {K : Set H} (hK : IsCompact K)
    (R : H →L[ℂ] H) (Rq : ℕ → H →L[ℂ] H) (hR : ‖R‖ ≤ 1)
    (hRq : ∀ q, ‖Rq q‖ ≤ 1) (h : ∀ x, Tendsto (fun q => Rq q x) atTop (𝓝 (R x)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in atTop, ∀ x ∈ K, ‖Rq q x - R x‖ < ε := by
  obtain ⟨S, -, hS, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 3 by positivity)
  have hc : ∀ᶠ q in atTop, ∀ y ∈ S, dist (Rq q y) (R y) < ε / 3 :=
    hS.eventually_all.2 fun y _ => Metric.tendsto_nhds.mp (h y) _ (by positivity)
  filter_upwards [hc] with q hq x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
  rw [← dist_eq_norm]
  calc
    dist (Rq q x) (R x) ≤ dist (Rq q x) (Rq q y) + dist (Rq q y) (R x) :=
      dist_triangle _ _ _
    _ ≤ dist (Rq q x) (Rq q y) + (dist (Rq q y) (R y) + dist (R y) (R x)) :=
      add_le_add (le_refl _) (dist_triangle _ _ _)
    _ ≤ dist x y + (dist (Rq q y) (R y) + dist y x) :=
      add_le_add (contraction_dist_le (Rq q) (hRq q) _ _)
        (add_le_add (le_refl _) (contraction_dist_le R hR _ _))
    _ < ε := by
      rw [dist_comm y x]
      exact (by linarith [hq y hy, Metric.mem_ball.mp hxy])

private theorem tendsto_isometry_apply {X : Type*} {l : Filter X}
    {W : X → H ≃ₗᵢ[ℂ] H} {W₀ : H ≃ₗᵢ[ℂ] H} {a : X → H} {a₀ : H}
    (ha : Tendsto a l (𝓝 a₀)) (hW : Tendsto (fun u => W u a₀) l (𝓝 (W₀ a₀))) :
    Tendsto (fun u => W u (a u)) l (𝓝 (W₀ a₀)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ha (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp hW (ε / 2) (by positivity)] with u hu hw
  calc
    dist (W u (a u)) (W₀ a₀) ≤ dist (W u (a u)) (W u a₀) + dist (W u a₀) (W₀ a₀) :=
      dist_triangle _ _ _
    _ = dist (a u) a₀ + dist (W u a₀) (W₀ a₀) := by rw [LinearIsometryEquiv.dist_map]
    _ < ε := by linarith

private theorem hasDerivAt_isometry_apply {W : ℝ → H ≃ₗᵢ[ℂ] H}
    (hW : ∀ a, Continuous (fun s => W s a)) {a : ℝ → H} {a' d : H} {s : ℝ}
    (ha : HasDerivAt a a' s) (hd : HasDerivAt (fun u => W u (a s)) d s) :
    HasDerivAt (fun u => W u (a u)) (W s a' + d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hw : Tendsto (fun t : ℝ => W (s + t) a') (𝓝[≠] 0) (𝓝 (W s a')) := by
    have hc : Continuous (fun t : ℝ => W (s + t) a') :=
      (hW a').comp (continuous_const.add continuous_id)
    simpa only [add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  refine ((tendsto_isometry_apply ha.tendsto_slope_zero hw).add hd.tendsto_slope_zero).congr ?_
  intro t
  have hsplit : W (s + t) (a (s + t)) - W s (a s) =
      (W (s + t) (a (s + t)) - W (s + t) (a s)) +
        (W (s + t) (a s) - W s (a s)) := by abel
  rw [hsplit, smul_add, ← map_sub]
  exact congrArg (fun z : H => z + _)
    ((W (s + t)).toLinearEquiv.toLinearMap.map_smul_of_tower t⁻¹ _)

variable [CompleteSpace H]

/-- The stock Stone group with the mathematical convention `e^(itA)`. -/
def expUnitary {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (StoneAdapter.ofSelfAdjoint hA).schrodinger (-t)

private theorem expUnitary_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    expUnitary hA t x = (StoneAdapter.ofSelfAdjoint hA).group t x := by
  simp only [expUnitary, StoneAdapter.schrodinger_apply, neg_neg]

private theorem expUnitary_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : H) :
    expUnitary hA 0 x = x := by
  rw [expUnitary_apply, (StoneAdapter.ofSelfAdjoint hA).group.map_zero_apply]

private theorem continuous_expUnitary_orbit {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : H) :
    Continuous (fun t => expUnitary hA t x) := by
  simpa only [expUnitary_apply] using (StoneAdapter.ofSelfAdjoint hA).group.continuous_orbit x

private theorem expUnitary_deriv {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) (t : ℝ) :
    HasDerivAt (fun s => expUnitary hA s (x : H)) (Complex.I • expUnitary hA t (A x)) t := by
  simpa only [expUnitary_apply] using (StoneAdapter.ofSelfAdjoint hA).hasDerivAt_group x t

private theorem expUnitary_generator_comm {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) (t : ℝ) :
    ∃ hx : expUnitary hA t x ∈ A.domain,
      A ⟨expUnitary hA t x, hx⟩ = expUnitary hA t (A x) := by
  simp only [expUnitary_apply]
  let s := StoneAdapter.ofSelfAdjoint hA
  exact ⟨s.group_mem_domain x t, s.group_commutes x t⟩

private theorem resolvent_expUnitary_comm {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : H) (t : ℝ) : resolventI A (expUnitary hA t x) = expUnitary hA t (resolventI A x) := by
  let y : A.domain := ⟨resolventI A x, resolventI_mem_domain hA x⟩
  obtain ⟨hy, hAy⟩ := expUnitary_generator_comm hA y t
  have h := resolventI_leftInverse hA ⟨expUnitary hA t y, hy⟩
  change resolventI A (A ⟨expUnitary hA t (resolventI A x), hy⟩ -
    Complex.I • expUnitary hA t (resolventI A x)) = expUnitary hA t (resolventI A x) at h
  rw [hAy, ← map_smul, ← map_sub, resolventI_rightInverse hA x] at h
  exact h

private theorem hasDerivAt_resolvent_comparison
    {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (x : A.domain) (t s : ℝ) :
    HasDerivAt (fun u => expUnitary hB (t - u) (resolventI B (expUnitary hA u x)))
      (Complex.I • expUnitary hB (t - s) ((resolventI B - resolventI A)
        (expUnitary hA s (A x - Complex.I • (x : H))))) s := by
  have ha : HasDerivAt (fun u => resolventI B (expUnitary hA u x))
      (resolventI B (Complex.I • expUnitary hA s (A x))) s :=
    ((resolventI B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (expUnitary_deriv hA x s)
  let w : B.domain := ⟨resolventI B (expUnitary hA s x), resolventI_mem_domain hB _⟩
  have hb : HasDerivAt (fun u => expUnitary hB (t - u) (resolventI B (expUnitary hA s x)))
      (-(Complex.I • expUnitary hB (t - s) (B w))) s :=
    (expUnitary_deriv hB w (t - s)).comp_const_sub t s
  have hf := hasDerivAt_isometry_apply (W := fun u => expUnitary hB (t - u)) (fun y =>
    (continuous_expUnitary_orbit hB y).comp (continuous_const.sub continuous_id)) ha hb
  have hBS : B w = expUnitary hA s x + Complex.I • resolventI B (expUnitary hA s x) :=
    eq_add_of_sub_eq (resolventI_rightInverse hB (expUnitary hA s x))
  have hsR : resolventI A (expUnitary hA s (A x - Complex.I • (x : H))) = expUnitary hA s x := by
    rw [resolvent_expUnitary_comm hA, resolventI_leftInverse hA]
  have hD :
      (resolventI B - resolventI A) (expUnitary hA s (A x - Complex.I • (x : H))) =
        resolventI B (expUnitary hA s (A x)) - B w := by
    rw [sub_apply, hsR, hBS, map_sub, map_smul, map_sub, map_smul]
    abel
  rw [hD, map_sub, smul_sub]
  simpa only [map_smul, sub_eq_add_neg] using hf

private theorem orbit_resolvent_comparison
    {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (x : A.domain) {T δ : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc (-T) T)
    (hbound : ∀ s ∈ Set.Icc (-T) T,
      ‖(resolventI B - resolventI A) (expUnitary hA s (A x - Complex.I • (x : H)))‖ ≤ δ) :
    ‖resolventI B (expUnitary hA t x) - expUnitary hB t (resolventI B x)‖ ≤ δ * ‖t‖ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, hT⟩
  have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_resolvent_comparison hA hB x t s).hasDerivWithinAt)
    (fun s hs => by
      simpa only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map] using
        hbound s hs) h0 ht
  have hza := expUnitary_zero hA x
  have hzb := expUnitary_zero hB (resolventI B (expUnitary hA t x))
  simpa only [sub_self, sub_zero, hza, hzb] using h

/-- For the resolvent of a self-adjoint operator the image of its domain is dense. -/
theorem dense_resolvent_domain_image {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    Dense (Set.range (fun x : A.domain => resolventI A x)) := by
  have hd := hA.dense_domain
  have hsub : (A.domain : Set H) ⊆ closure (Set.range (fun x : A.domain => resolventI A x)) := by
    intro y hy
    let z := A ⟨y, hy⟩ - Complex.I • y
    have hz : z ∈ closure (A.domain : Set H) := hd z
    have hc := mem_closure_image (resolventI A).continuous.continuousAt hz
    have hy' := resolventI_leftInverse hA ⟨y, hy⟩
    change resolventI A z = y at hy'
    rw [hy'] at hc
    exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩) hc
  intro y
  exact closure_minimal hsub isClosed_closure (hd y)

/-- Strong resolvent convergence at (i) implies strong convergence of the unitary groups,
uniformly in any prescribed interval ([-T,T]). -/
theorem expUnitary_tendsto_uniformly
    {A : H →ₗ.[ℂ] H} {Aq : ℕ → H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hAq : ∀ q, IsSelfAdjoint (Aq q))
    (hstrong : ∀ x, Tendsto (fun q => resolventI (Aq q) x) atTop (𝓝 (resolventI A x)))
    (y : H) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun q t => expUnitary (hAq q) t y) (fun t => expUnitary hA t y)
      atTop (Set.Icc (-T) T) := by
  let R := resolventI A
  let Rq (q : ℕ) := resolventI (Aq q)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨x, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
    (dense_resolvent_domain_image hA y) (ε / 4) (by positivity)
  let δ := ε / (4 * (T + 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : δ * (T + 2) = ε / 4 := by dsimp [δ]; field_simp
  let K : H → Set H := fun v => (fun s => expUnitary hA s v) '' Set.Icc (-T) T
  have hc (v : H) : IsCompact (K v) := isCompact_Icc.image (continuous_expUnitary_orbit hA v)
  have hcompact (v : H) := resolvent_tendsto_uniformly_on_compact (hc v) R Rq
    (resolventI_norm_le_one hA) (fun q => resolventI_norm_le_one (hAq q)) hstrong hδ
  filter_upwards [hcompact (x : H), hcompact (A x - Complex.I • (x : H))]
    with q hx hw t ht
  have hx0 := hx x ⟨0, ⟨by linarith, hT⟩, expUnitary_zero hA x⟩
  have hxt := hx (expUnitary hA t x) ⟨t, ht, rfl⟩
  have hmid := orbit_resolvent_comparison hA (hAq q) x hT ht
    (fun s hs => by
      simpa only [sub_apply] using (hw _ ⟨s, hs, rfl⟩).le)
  have ht' : ‖t‖ ≤ T := by simpa [Real.norm_eq_abs] using abs_le.mpr ht
  have hn : ‖y - R x‖ < ε / 4 := by simpa [dist_eq_norm] using hy
  have hjoin :
      ‖expUnitary (hAq q) t y - expUnitary hA t y‖ <
        ε / 4 + δ + δ * T + δ + ε / 4 := by
    have he :
        expUnitary (hAq q) t y - expUnitary hA t y =
          (expUnitary (hAq q) t (y - R x)) +
          (expUnitary (hAq q) t (R x - Rq q x)) +
          (-(Rq q (expUnitary hA t x) - expUnitary (hAq q) t (Rq q x))) +
          (Rq q (expUnitary hA t x) - R (expUnitary hA t x)) +
          (expUnitary hA t (R x - y)) := by
      have hcomm : R (expUnitary hA t x) = expUnitary hA t (R x) :=
        resolvent_expUnitary_comm hA x t
      rw [hcomm]
      simp only [map_sub]
      abel
    let z₁ := expUnitary (hAq q) t (y - R x)
    let z₂ := expUnitary (hAq q) t (R x - Rq q x)
    let z₃ := -(Rq q (expUnitary hA t x) - expUnitary (hAq q) t (Rq q x))
    let z₄ := Rq q (expUnitary hA t x) - R (expUnitary hA t x)
    let z₅ := expUnitary hA t (R x - y)
    rw [he]
    change ‖z₁ + z₂ + z₃ + z₄ + z₅‖ < _
    have hz : ‖z₁ + z₂ + z₃ + z₄ + z₅‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ := by
      linarith [norm_add_le z₁ z₂, norm_add_le (z₁ + z₂) z₃,
        norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂ + z₃ + z₄) z₅]
    refine hz.trans_lt ?_
    have hn' : ‖R x - y‖ < ε / 4 := by rwa [norm_sub_rev]
    have hx0' : ‖R x - Rq q x‖ < δ := by rwa [norm_sub_rev]
    simp only [z₁, z₂, z₃, z₄, z₅, LinearIsometryEquiv.norm_map, norm_neg]
    linarith [mul_le_mul_of_nonneg_left ht' hδ.le]
  rw [dist_eq_norm, norm_sub_rev]
  apply hjoin.trans
  linarith

/-- The actual common-core cap assumptions give bounded-time strong convergence of
`e^(-it A_q)` to `e^(-it A)`, on every vector in the common Hilbert space. -/
theorem schrodinger_tendsto_uniformly_of_core {C : Type*}
    {A : H →ₗ.[ℂ] H} {Aq : ℕ → H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hAq : ∀ q, IsSelfAdjoint (Aq q))
    (core : C → A.domain) (capCore : ∀ q, C → (Aq q).domain)
    (hcore : ∀ ψ : A.domain, ∀ ε > 0, ∃ c,
      dist (ψ : H) (core c : H) + dist (A ψ) (A (core c)) < ε)
    (hvec : ∀ q c, (capCore q c : H) = (core c : H))
    (hstage : ∀ c, ∀ᶠ q in atTop, Aq q (capCore q c) = A (core c))
    (y : H) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun q t => (StoneAdapter.ofSelfAdjoint (hAq q)).schrodinger t y)
      (fun t => (StoneAdapter.ofSelfAdjoint hA).schrodinger t y) atTop (Set.Icc (-T) T) := by
  have hstrong := tendsto_resolvent_of_core hA hAq core capCore hcore hvec hstage
  have h := expUnitary_tendsto_uniformly hA hAq hstrong y hT
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with q hq t ht
  simpa only [expUnitary, neg_neg] using hq (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

omit [CompleteSpace H] in
/-- Fixed finite products of strongly convergent unitary factors converge strongly. -/
theorem tendsto_finite_unitary_product {ι : Type*} (settings : List ι)
    (U : ι → H ≃ₗᵢ[ℂ] H) (Uq : ℕ → ι → H ≃ₗᵢ[ℂ] H)
    (h : ∀ i z, Tendsto (fun q => Uq q i z) atTop (𝓝 (U i z))) (x : H) :
    Tendsto (fun q => settings.foldr (fun i z => Uq q i z) x) atTop
      (𝓝 (settings.foldr (fun i z => U i z) x)) := by
  induction settings with
  | nil => exact tendsto_const_nhds
  | cons i rest ih =>
    exact tendsto_isometry_apply ih (h i (rest.foldr (fun j z => U j z) x))

end AbPhLean.C143Pool
