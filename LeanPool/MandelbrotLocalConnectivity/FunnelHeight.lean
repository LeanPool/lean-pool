/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Funnel
public import LeanPool.MandelbrotLocalConnectivity.Return

/-! # [Jas26a, Lemma 6.3]: the heights of the funnels are bounded below, and the a priori bounds

* `Theorem31`: [Jas26a, Theorem 3.1] (linear amplification) for planar pairs. NEW, the only new
  hypothesis of this file.
* `lemma_2_2`: the half `w_j ≤ κ w` of [Jas26a, Lemma 2.2].
* `lemma_6_3`: [Jas26a, Lemma 6.3] with the paper's constant `ν = 1/(2W)`, `W = (1 + π / log
  (8/5)) / c₀`.
* `proposition_6_1`: [Jas26a, Proposition 6.1] with Lemma 6.3 discharged.
* `apriori_of_amplification`: the hypothesis `APriori` of `MLC/Return.lean`, from `Theorem31` and
  accepted facts on the
  small filled Julia sets of primitive copies (`PrimitiveCopies`).

Order of the constants: `c₀` (Theorem 3.1), then `ν`, then `s, δ, κ_ν` (Lemma 6.4), then `κ*, m₀,
b, D*`. None depends on the
period, on the map or on the copy. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real ContDiff

namespace MLC.Height
open MLC.Funnel

/-! ## The setting of [Jas26a, Section 2] for planar pairs -/

/-- A planar pair `F : F⁻¹(U) → U` [Jas26a, Section 2.1], with critical point `x₀`: `F` is a
proper smooth map of the plane of
degree two, a local diffeomorphism off `x₀` and holomorphic near `x₀`; `U` is conformally a disk,
contains the critical value,
and `F⁻¹(U) ⋐ U`. -/
structure PlanarPair (F : ℂ → ℂ) (U : Set ℂ) (x₀ : ℂ) : Prop where
  proper : IsProperMap F
  smooth : ContDiff ℝ ∞ F
  two : ∀ w ≠ F x₀, (F ⁻¹' {w}).ncard = 2
  crit : fderiv ℝ F x₀ = 0
  loc : ∀ z ≠ x₀, (fderiv ℝ F z).det ≠ 0
  hol : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℂ F z
  disk : ∃ ψ a, Unif ψ U a
  val : F x₀ ∈ U
  bdd : IsCompact (closure (F ⁻¹' U))
  sub : closure (F ⁻¹' U) ⊆ U

/-- The union of the cycle. -/
def cyc (p : ℕ) (K : ℕ → Set ℂ) : Set ℂ := ⋃ j ∈ Iio p, K j

/--
A primitive cycle of period `p ≥ 2` [Jas26a, Section 2.2] of a planar pair: disjoint full
non-degenerate continua,
`F⁻¹(K 1) = K 0` contains the critical point, and `F` maps `K j` homeomorphically onto `K (j+1)`
for `0 < j < p`
(`K p = K 0`). -/
structure PrimitiveCycle (F : ℂ → ℂ) (U : Set ℂ) (x₀ : ℂ) (p : ℕ) (K : ℕ → Set ℂ) :
    Prop where
  two_le : 2 ≤ p
  cyc : K p = K 0
  compact : ∀ i < p, IsCompact (K i)
  conn : ∀ i < p, IsConnected (K i)
  nondeg : ∀ i < p, (K i).Nontrivial
  full : ∀ i < p, IsPreconnected (K i)ᶜ
  sub : ∀ i < p, K i ⊆ F ⁻¹' U ∩ U
  disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (K i) (K j)
  crit : x₀ ∈ K 0
  pre : F ⁻¹' K 1 = K 0
  inj : ∀ j, 1 ≤ j → j < p → InjOn F (K j)
  onto : ∀ j, 1 ≤ j → j < p → F '' K j = K (j + 1)

/--
The dilatation of `F` up to time `N` is at most `κ`: every `F^n`, `n ≤ N`, is `κ`-quasiregular on
`F^{-n}(U)`. As `F` is smooth
this is the pointwise inequality `|Dg|² ≤ κ det Dg`. -/
def DilLE (F : ℂ → ℂ) (U : Set ℂ) (N : ℕ) (κ : ℝ) : Prop :=
  ∀ n ≤ N, ∀ z, F^[n] z ∈ U → ‖fderiv ℝ F^[n] z‖ ^ 2 ≤ κ * (fderiv ℝ F^[n] z).det

/-! ### The marking [Jas26a, Section 2.4] -/

/-- `h` is a homeomorphism of `A` onto `B`. -/
def HomeoOn (h : ℂ → ℂ) (A B : Set ℂ) : Prop :=
  ContinuousOn h A ∧
    MapsTo h A B ∧ ∃ g, ContinuousOn g B ∧ MapsTo g B A ∧ LeftInvOn g h A ∧ RightInvOn g h B

/--
`h` preserves the orientation of the open set `A`: around each point the image of a small circle
winds once,
counterclockwise. -/
def Orient (h : ℂ → ℂ) (A : Set ℂ) : Prop :=
  ∀ z ∈ A,
    ∃ r > 0,
      closedBall z r ⊆ A ∧
        ∃ θ : ℝ → ℂ,
          Continuous θ ∧
            (∀ t : ℝ, h (z + r * exp (t * I)) - h z = exp (θ t)) ∧
              θ (2 * π) = θ 0 + 2 * π * I

/-- `h` takes the end `∞` to the outer end of `U`. -/
def Outer (h : ℂ → ℂ) (U : Set ℂ) : Prop := ∀ C ⊆ U, IsCompact C → ∀ᶠ z in cocompact ℂ, h z ∉ C

/-- `H` is a homotopy from `u` to `v`, as maps `A → B`. -/
structure Htpy (H : ℝ × ℂ → ℂ) (u v : ℂ → ℂ) (A B : Set ℂ) : Prop where
  cont : ContinuousOn H (Icc 0 1 ×ˢ A)
  maps : MapsTo H (Icc 0 1 ×ˢ A) B
  zero : ∀ z ∈ A, H (0, z) = u z
  one : ∀ z ∈ A, H (1, z) = v z

/--
`D_j`: the closure of the component of the immediate basin of the superattracting cycle of `f_a`
that contains `f_a^j(0)`.
-/
noncomputable def basin (a : ℂ) (p j : ℕ) : Set ℂ :=
  closure
    (connectedComponentIn {z | Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[j] 0))}
      ((f a)^[j] 0))

/--
`f_a` is the center of a small copy of period `p` whose closed immediate basins are pairwise
disjoint. (For `p ≥ 2` the
disjointness makes the period of `0` exactly `p`, and such parameters are the centers of the small
copies of period `p`.)
-/
structure Model (a : ℂ) (p : ℕ) : Prop where
  per : (f a)^[p] 0 = 0
  disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (basin a p i) (basin a p j)

/-- The first conclusion of [Jas26a, Theorem 2.5] for the pair `F : U₁ → U₀` with cycle `𝒦`:
homeomorphisms
`h : ℂ \ D → U₀ \ 𝒦`, `h' : ℂ \ P⁻¹(D) → U₁ \ F⁻¹(𝒦)` with `F ∘ h' = h ∘ P` and `h' ≃ h` in `U₀ \
𝒦`. They preserve the orientation
and the outer end. -/
def Mark₁ (P F : ℂ → ℂ) (D 𝒦 U₀ U₁ : Set ℂ) : Prop :=
  ∃ h h' : ℂ → ℂ, HomeoOn h Dᶜ (U₀ \ 𝒦) ∧ Orient h Dᶜ ∧ Outer h U₀ ∧
    HomeoOn h' (P ⁻¹' D)ᶜ (U₁ \ F ⁻¹' 𝒦) ∧ Orient h' (P ⁻¹' D)ᶜ ∧ Outer h' U₁ ∧
    (∀ z ∈ (P ⁻¹' D)ᶜ, F (h' z) = h (P z)) ∧ ∃ H, Htpy H h' h (P ⁻¹' D)ᶜ (U₀ \ 𝒦)

/--
The second conclusion of [Jas26a, Theorem 2.5]: the inclusion `Uₙ \ 𝒦 → U \ 𝒦` is homotopic,
relative to a neighborhood of
`𝒦`, to the restriction of a homeomorphism `Φ : Uₙ → U` with `Φ(𝒦) = 𝒦`. -/
def Mark₂ (𝒦 U Uₙ : Set ℂ) : Prop :=
  ∃ Φ : ℂ → ℂ,
    HomeoOn Φ Uₙ U ∧
      Φ '' 𝒦 = 𝒦 ∧
        ∃ H,
          Htpy H id Φ (Uₙ \ 𝒦) (U \ 𝒦) ∧
            ∃ N, IsOpen N ∧ 𝒦 ⊆ N ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ N ∩ (Uₙ \ 𝒦), H (t, z) = z

/--
`F` is marked by `f_a` up to time `N` [Jas26a, Section 2.4], for a planar pair: there `Uₙ =
F^{-n}(U)`, `ιₙ` is the inclusion,
and the cycle of `(iₙ, fₙ)` is `𝒦`. -/
structure Marked (a : ℂ) (F : ℂ → ℂ) (U : Set ℂ) (p : ℕ) (K : ℕ → Set ℂ) (N : ℕ) :
    Prop where
  model : Model a p
  first :
    ∀ n < N, Mark₁ (f a) F (cyc p (basin a p)) (cyc p K) (F^[n] ⁻¹' U) (F^[n + 1] ⁻¹' U)
  second : ∀ n, 1 ≤ n → n ≤ N → Mark₂ (cyc p K) U (F^[n] ⁻¹' U)

/-! ### The local width and Theorem 3.1 -/

/--
`P` is the annular cover of `U \ 𝒦` at the end `K₀`, of modulus `h`; the local width of `K₀` is `w
= 1/h` (the core geodesic of
the cylinder `A_h` has length `π/h`). -/
structure AnnularCover (U 𝒦 K₀ : Set ℂ) (h : ℝ) (P : ℂ → ℂ) : Prop where
  pos : 0 < h
  holo : DifferentiableOn ℂ P (S h)
  period : ∀ z ∈ S h, P (z + 1) = P z
  cover : ∃ hm : MapsTo P (S h) (U \ 𝒦), IsCoveringMap hm.restrict
  collar : Collar K₀ P (h / 2)

/-- Theorem 3.1 with the constant `c₀`. -/
def Amplification (c₀ : ℝ) : Prop :=
  ∀ F U x₀ p K a h P,
    PlanarPair F U x₀ →
      PrimitiveCycle F U x₀ p K →
        (∀ z ∈ cyc p K, ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ F z') →
          Marked a F U p K (8 * p) →
            DilLE F U (8 * p) 1.05 →
              AnnularCover U (cyc p K) (K 0) h P →
                ∀ μ > 0, ModGE U (cyc p K) μ → c₀ * p * (1 / h) - p ≤ 1 / μ

/--
**[Jas26a, Theorem 3.1]**, linear amplification, for planar pairs. NEW, PROVED where used
(`theorem31_min`). There is an absolute `c₀ > 0` such that
`1/mod(A) ≥ c₀ p w - p` for every planar pair `F` that is holomorphic near a primitive cycle of
period `p ≥ 2`, marked up to time `8p`
and of dilatation at most `1.05` up to time `8p`, and every annulus `A ⊂ U \ 𝒦` that separates `𝒦`
from `∂U`. (`ModGE U 𝒦 μ` says
that such an annulus of modulus `μ` exists.) The paper states it also for `ψ`-quadratic-like maps,
which gives Theorem 1.4; that
half is not stated here, since Lemma 6.3 does not use it. -/
def Theorem31 : Prop :=
  ∃ c₀ > 0, Amplification c₀

/-! ## Checks of the definitions -/

lemma fderiv_real {g : ℂ → ℂ} {g' z : ℂ} (h : HasDerivAt g g' z) :
    fderiv ℝ g z = (ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ :=
  (h.hasFDerivAt.restrictScalars ℝ).fderiv

lemma det_mul (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 :=
  by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.sq_norm, Complex.normSq_apply]

/-- A polynomial has dilatation `1` up to every time. -/
lemma dil_poly (c : ℂ) (U : Set ℂ) (N : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) : DilLE (f c) U N κ :=
  by
  intro n _ z _
  rw [fderiv_real (hasDerivAt_iterate n c z), det_mul]
  have h1 :
    ‖(ContinuousLinearMap.toSpanSingleton ℂ (mult n c z)).restrictScalars ℝ‖ ≤
      ‖mult n c z‖ :=
    by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    simp [mul_comm]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg ‖mult n c z‖]

/-! ## The pairs `F = f_c ∘ φ` of [Jas26a, Section 6] -/

/--
The hypotheses (a), (b) of [Jas26a, Section 6] on `F = f_c ∘ φ` over `D_8` that are not yet in
`PolyPair`: `φ` is a
diffeomorphism, holomorphic near `0`; `K` is a primitive cycle and `F` is holomorphic near it; `F`
is marked by some superstable model up
to time `8p`; and its dilatation up to time `8p` is at most `κ`. (Hypothesis, checked by the paper
wherever it applies Proposition 6.1.)
-/
structure MarkedPair (c : ℂ) (φ : ℂ ≃ₜ ℂ) (p : ℕ) (κ : ℝ) (K : ℕ → Set ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  smooth' : ContDiff ℝ ∞ φ.symm
  hol0 : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ φ z
  cycle : PrimitiveCycle (fun z => f c (φ z)) (ball 0 8) 0 p K
  hol : ∀ z ∈ cyc p K, ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ (fun z => f c (φ z)) z'
  marked : ∃ a, Marked a (fun z => f c (φ z)) (ball 0 8) p K (8 * p)
  dil : DilLE (fun z => f c (φ z)) (ball 0 8) (8 * p) κ

lemma isProperMap_f (c : ℂ) : IsProperMap (f c) := by
  have h := (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℂ).isProperMap_eval
    (by rw [Polynomial.degree_X_pow_add_C two_pos]; norm_num)
  convert h using 1
  funext z; simp [f]

lemma det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det := LinearMap.det_comp _ _

/-- `f_c ∘ φ` is a planar pair over `D_8`. -/
lemma planarPair {c : ℂ} {φ : ℂ ≃ₜ ℂ} (hc : ‖c‖ < 4) (h0 : φ 0 = 0)
    (hs : ContDiff ℝ ∞ φ) (hs' : ContDiff ℝ ∞ φ.symm)
    (hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ φ z)
    (hd : closure ((fun z => f c (φ z)) ⁻¹' ball 0 8) ⊆ ball 0 8) :
    PlanarPair (fun z => f c (φ z)) (ball 0 8) 0 := by
  have hF0 : f c (φ 0) = c := by simp [f, h0]
  have hder : ∀ z, fderiv ℝ (fun z => f c (φ z)) z
      = ((ContinuousLinearMap.toSpanSingleton ℂ (2 * φ z)).restrictScalars ℝ).comp (fderiv ℝ φ z) :=
    fun z => by
      have h1 := (hasDerivAt_f' c (φ z)).hasFDerivAt.restrictScalars ℝ
      exact (h1.comp z (hs.differentiable (by simp) z).hasFDerivAt).fderiv
  refine ⟨(isProperMap_f c).comp φ.isProperMap, ?_, fun w hw => ?_, ?_, fun z hz => ?_, ?_,
    ⟨fun z => 8 * z, 0, ?_⟩, ?_, ?_, hd⟩
  · have : ContDiff ℝ ∞ (f c) := by unfold f; fun_prop
    exact this.comp hs
  · rw [hF0] at hw
    obtain ⟨s, hs1⟩ := IsSquare.exists_sq (w - c) (IsAlgClosed.isSquare (w - c))
    have hs0 : s ≠ 0 := fun h =>
      have hz : w - c = 0 := by simpa [h] using hs1
      hw (sub_eq_zero.1 hz)
    have : (fun z => f c (φ z)) ⁻¹' {w} = φ.symm '' {s, -s} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_image, mem_insert_iff]
      constructor
      · intro h
        refine ⟨φ z, ?_, by simp⟩
        rw [← sq_eq_sq_iff_eq_or_eq_neg, ← hs1, ← h]; simp [f]
      · rintro ⟨v, hv, rfl⟩
        have : v ^ 2 = w - c := by rw [hs1]; rcases hv with rfl | rfl <;> ring
        simp [f, this]
    rw [this, ncard_image_of_injective _ φ.symm.injective, ncard_pair]
    intro h; exact hs0 (self_eq_neg.1 h)
  · rw [hder, h0]; ext; simp
  · rw [hder]
    have h1 : (fderiv ℝ φ.symm (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ ℂ := by
      have h2 := ((hs'.differentiable (by simp) (φ z)).hasFDerivAt).comp z
        (hs.differentiable (by simp) z).hasFDerivAt
      have h3 : (φ.symm ∘ φ : ℂ → ℂ) = id := by funext x; simp
      rw [h3] at h2
      exact h2.unique (hasFDerivAt_id z)
    have h4 : (fderiv ℝ φ z).det ≠ 0 := by
      intro h
      have h5 := congrArg ContinuousLinearMap.det h1
      rw [det_comp, h, mul_zero, ContinuousLinearMap.det] at h5
      simp at h5
    have h6 : φ z ≠ 0 := fun h => hz (φ.injective (h.trans h0.symm))
    rw [det_comp, det_mul]
    exact mul_ne_zero (by simpa using h6) h4
  · filter_upwards [hol] with z hz
    exact ((hasDerivAt_f' c (φ z)).differentiableAt).comp z hz
  · refine ⟨by fun_prop, fun z _ w _ h => by simpa using h, ?_, by simp⟩
    ext w; simp only [mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; rw [norm_mul]; norm_num; linarith
    · intro h; exact ⟨w / 8, by rw [norm_div]; norm_num; linarith, by ring⟩
  · rw [hF0, mem_ball_zero_iff]; linarith
  · exact (isCompact_closedBall (0 : ℂ) 8).of_isClosed_subset isClosed_closure
      (hd.trans ball_subset_closedBall)

/-! ## The round annulus `D_8 \ closure D_5` -/

/--
`mod (D_8 \ closure D_5) = log (8/5) / 2π`, and this annulus separates every subset of `D_5` from
the complement of `D_8`.
-/
lemma modGE_annulus {𝒦 : Set ℂ} (h𝒦 : 𝒦 ⊆ ball 0 5) :
    ModGE (ball 0 8) 𝒦 (Real.log (8 / 5) / (2 * π)) :=
  by
  have hpi := Real.pi_pos
  have hn : ∀ z, ‖5 * ex z‖ = 5 * Real.exp (2 * π * z.im) := fun z => by
    rw [norm_mul, norm_ex]; norm_num
  have hlo : ∀ y : ℝ, 0 < y → 5 < 5 * Real.exp (2 * π * y) := fun y hy => by
    have := Real.one_lt_exp_iff.2 (by positivity : 0 < 2 * π * y); linarith
  have hhi : ∀ y : ℝ, y < Real.log (8 / 5) / (2 * π) → 5 * Real.exp (2 * π * y) < 8 :=
    fun y hy => by
    rw [lt_div_iff₀ (by positivity), Real.lt_log_iff_exp_lt (by norm_num), mul_comm] at hy;
    linarith
  refine
    ⟨fun z => 5 * ex z,
      ⟨by unfold ex; fun_prop, fun z hz => ?_, fun z _ w _ h => ex_inj (by simpa using h),
        fun z hz => ⟨?_, fun h => ?_⟩⟩,
      fun y hy => ?_⟩
  · rw [(collar_ex (z.im + 1)).period z ⟨hz.1, by linarith⟩]
  · rw [mem_ball_zero_iff, hn]; exact hhi _ hz.2
  · have h1 := h𝒦 h
    rw [mem_ball_zero_iff, hn] at h1; linarith [hlo _ hz.1]
  · set r := 5 * Real.exp (2 * π * y)
    have hr1 := hlo y hy.1
    have hr2 := hhi y hy.2
    have hl : ∀ w ∈ lvl (fun z => 5 * ex z) y, ‖w‖ = r := by
      rintro _ ⟨z, hz, rfl⟩; simp only; rw [hn, show z.im = y from hz]
    have hl' : ∀ w : ℂ, ‖w‖ = r → w ∈ lvl (fun z => 5 * ex z) y :=
      by
      intro w hw
      have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
      obtain ⟨z, hz⟩ := ex_surj (div_ne_zero hw0 (by norm_num : (5 : ℂ) ≠ 0))
      have hz5 : 5 * ex z = w := by rw [hz]; field_simp
      refine ⟨z, ?_, hz5⟩
      have h1 : 5 * Real.exp (2 * π * z.im) = 5 * Real.exp (2 * π * y) := by
        rw [← hn, hz5, hw]
      have h2 := Real.exp_injective (mul_left_cancel₀ (by norm_num) h1)
      exact mul_left_cancel₀ (by positivity) h2
    refine
      sep_of_open (A := ball 0 r) (B := (closedBall 0 r)ᶜ) isOpen_ball
        isClosed_closedBall.isOpen_compl
        (disjoint_compl_right.mono_left ball_subset_closedBall) (fun w hw => ?_)
        (h𝒦.trans (ball_subset_ball hr1.le))
        (compl_subset_compl.2 (closedBall_subset_ball hr2)) ?_
    · rcases lt_trichotomy ‖w‖ r with h | h | h
      · exact .inl (mem_ball_zero_iff.2 h)
      · exact absurd (hl' w h) hw
      · exact .inr (by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith)
    · refine disjoint_left.2 fun w hw hwl => ?_
      have h1 := h𝒦 hw
      rw [mem_ball_zero_iff, hl w hwl] at h1; linarith

/-! ## Lemma 2.2 and Lemma 6.3 -/

/--
Schwarz-Pick for cylinders: a holomorphic map `A_m → A_h'` of degree one that respects the lower
ends exists only if `m ≤ h'`.
Otherwise its iterates would contract the heights at a fixed rate, against Harnack's inequality.
-/
lemma le_of_hol {J : ℂ → ℂ} {m h' : ℝ} (hm : 0 < m) (H : Hol J m h') : m ≤ h' :=
  by
  by_contra! hlt
  have hz : ((m / 2 : ℝ) * I : ℂ) ∈ S m := mid_mem hm
  have hh : 0 < h' := (H.maps _ hz).1.trans (H.maps _ hz).2
  set q := h' / m
  have hq0 : 0 < q := div_pos hh hm
  have hq1 : q < 1 := (div_lt_one hm).2 hlt
  have key : ∀ k, Hol J^[k + 1] m h' ∧ ∀ z ∈ S m, (J^[k + 1] z).im ≤ q ^ (k + 1) * z.im :=
    by
    intro k
    induction k with
    | zero => exact ⟨H, fun z hz => by simpa using H.le_linear hz⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hmem : ∀ z ∈ S m, J^[k + 1] z ∈ S m := fun z hz => S_mono hlt.le (h1.maps z hz)
      have hle : ∀ z ∈ S m, (J^[k + 1 + 1] z).im ≤ q ^ (k + 1 + 1) * z.im := fun z hz =>
        by
        rw [Function.iterate_succ_apply']
        calc
          _ ≤ q * (J^[k + 1] z).im := H.le_linear (hmem z hz)
          _ ≤ q * (q ^ (k + 1) * z.im) := by gcongr; exact h2 z hz
          _ = _ := by ring
      refine
        ⟨⟨?_, fun z hz => ?_, fun z hz => ?_, fun η hη =>
            ⟨η, hη, fun z hz hzη => (hle z hz).trans ?_⟩⟩,
          hle⟩
      · rw [Function.iterate_succ']; exact H.diff.comp h1.diff hmem
      · rw [Function.iterate_succ_apply' J (k + 1), Function.iterate_succ_apply' J (k + 1),
          h1.period z hz, H.period _ (hmem z hz)]
      · rw [Function.iterate_succ_apply']; exact H.maps _ (hmem z hz)
      · exact (mul_le_of_le_one_left hz.1.le (pow_le_one₀ hq0.le hq1.le)).trans hzη.le
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-(2 / (m / 2)))) hq1
  obtain ⟨h1, h2⟩ := key k
  have h3 := (h1.two_sided (x₀ := m / 2) (by positivity) (by linarith) hz.1 (by simp)).1
  have h4 := h2 _ hz
  have h5 : q ^ (k + 1) ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ k)
  have h6 := hz.1
  have h7 := le_of_mul_le_mul_right (h3.trans h4) h6
  linarith

variable {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop}

/--
The half `w_j ≤ κ w` of **[Jas26a, Lemma 2.2]**, for the heights `h_j = 1/w_j`: `h_0 / κ ≤ h_j`.
The other half, `w ≤ 2 κ w_j`, is not
used in Section 6. -/
theorem lemma_2_2 (hQ : QCFacts Q) {F : ℂ → ℂ} {U' U : Set ℂ} {p : ℕ} {K : ℕ → Set ℂ}
    {h : ℕ → ℝ} {P χ J : ℕ → ℂ → ℂ} {κ : ℝ} {m : ℕ → ℝ} (A : Funnels F U' U p K h P)
    (B : Pull Q F U' p h P κ χ J m) (hκ : 1 ≤ κ) {i : ℕ} (hi : i < p) : h 0 / κ ≤ h i :=
  by
  have h0 := A.h_pos 0 A.p_pos
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact div_le_self h0.le hκ
  · have hd : ((deg i : ℕ) : ℝ) = 1 := by simp [deg, hi0.ne']
    have h1 := B.qc i hi
    rw [hd, div_one] at h1
    have h2 := (hQ.modulus _ _ _ _ hκ h0 h1).1
    exact h2.trans (le_of_hol ((by positivity : 0 < h 0 / κ).trans_le h2) (B.hol i hi))

/-- `W = (1 + π / log (8/5)) / c₀`, the bound for the local width `w` in the proof of Lemma 6.3. -/
noncomputable def Wd (c₀ : ℝ) : ℝ := (1 + π / Real.log (8 / 5)) / c₀

/--
`ν = 1 / (2W)`, the constant of Lemma 6.3. It depends on the constant `c₀` of Theorem 3.1 only.
-/
noncomputable def nu (c₀ : ℝ) : ℝ :=
  1 / (2 * Wd c₀)

lemma log_pos : 0 < Real.log (8 / 5) := Real.log_pos (by norm_num)

lemma Wd_pos {c₀ : ℝ} (h : 0 < c₀) : 0 < Wd c₀ := by
  have := log_pos; have := Real.pi_pos; unfold Wd; positivity

lemma nu_pos {c₀ : ℝ} (h : 0 < c₀) : 0 < nu c₀ := by have := Wd_pos h; unfold nu; positivity

/-- The bound `w ≤ W` in the proof of Lemma 6.3. -/
theorem width_le {c₀ : ℝ} (hc₀ : 0 < c₀) (h31 : Amplification c₀) {c : ℂ} {φ : ℂ ≃ₜ ℂ}
    {p : ℕ} {κ ε : ℝ} {K : ℕ → Set ℂ} {h : ℕ → ℝ} {P χ J : ℕ → ℂ → ℂ} {m : ℕ → ℝ}
    (H : PolyPair Q c φ p κ ε K h P χ J m) (M : MarkedPair c φ p κ K) (hκ1 : 1 ≤ κ)
    (hκ : κ ≤ 1.05) : 1 / h 0 ≤ Wd c₀ :=
  by
  obtain ⟨a, ha⟩ := M.marked
  have hl := log_pos
  have hpi := Real.pi_pos
  have A := H.funnels
  have hp0 := A.p_pos
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast M.cycle.two_le
  have hdil : DilLE (fun z => f c (φ z)) (ball 0 8) (8 * p) 1.05 := fun n hn z hz =>
    by
    have h1 := M.dil n hn z hz
    have h2 : 0 ≤ (fderiv ℝ (fun z => f c (φ z))^[n] z).det := by
      by_contra! h3
      nlinarith [sq_nonneg ‖fderiv ℝ (fun z => f c (φ z))^[n] z‖]
    exact h1.trans (by gcongr)
  have hK : cyc p K ⊆ ball 0 5 := iUnion₂_subset H.cycle
  have h1 :=
    h31 _ _ 0 p K a (h 0) (P 0) (planarPair H.c_lt H.fix M.smooth M.smooth' M.hol0 H.dom)
      M.cycle M.hol ha hdil
      ⟨A.h_pos 0 hp0, A.holo 0 hp0, A.period 0 hp0, ⟨A.maps 0 hp0, A.cover 0 hp0⟩,
        A.collar 0 hp0⟩
      (Real.log (8 / 5) / (2 * π)) (by positivity) (modGE_annulus hK)
  rw [one_div_div] at h1
  have hp1 : (0 : ℝ) < p := by
    linarith
      -- `c₀ p w ≤ p + 2π / log (8/5) ≤ p (1 + π / log (8/5))`
  have h2 : 2 * π / Real.log (8 / 5) ≤ p * (π / Real.log (8 / 5)) := by
    rw [mul_div_assoc]; gcongr
  have h3 : p * (c₀ * (1 / h 0)) ≤ p * (1 + π / Real.log (8 / 5)) := by linarith
  rw [Wd, le_div_iff₀' hc₀]
  exact le_of_mul_le_mul_left h3 hp1

/--
**[Jas26a, Lemma 6.3]**, with the paper's constant `ν = nu c₀`. Hypotheses: Theorem 3.1 with
constant `c₀` (NEW) and `QCFacts`
(ACCEPTED). The data `PolyPair` (annular covers) are ACCEPTED facts on the pair. -/
theorem lemma_6_3_explicit (hQ : QCFacts Q) {c₀ : ℝ} (hc₀ : 0 < c₀) (h31 : Amplification c₀)
    {c : ℂ} {φ : ℂ ≃ₜ ℂ} {p : ℕ} {κ ε : ℝ} {K : ℕ → Set ℂ} {h : ℕ → ℝ} {P χ J : ℕ → ℂ → ℂ}
    {m : ℕ → ℝ} (H : PolyPair Q c φ p κ ε K h P χ J m) (M : MarkedPair c φ p κ K)
    (hκ1 : 1 ≤ κ) (hκ : κ ≤ 1.05) : ∀ i < p, nu c₀ ≤ h i :=
  by
  intro i hi
  have hW := Wd_pos hc₀
  have h0 := H.funnels.h_pos 0 H.funnels.p_pos
  have h1 := width_le hc₀ h31 H M hκ1 hκ
  have h2 : 1 / Wd c₀ ≤ h 0 := (one_div_le h0 hW).1 h1
  refine le_trans ?_ (lemma_2_2 hQ H.funnels H.pull hκ1 hi)
  rw [le_div_iff₀ (by linarith)]
  refine le_trans ?_ h2
  rw [nu, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hW]
  nlinarith

/--
**[Jas26a, Lemma 6.3]**: there is an absolute `ν > 0` such that every pair as in Section 6 with `κ
≤ 1.05` has `h_i ≥ ν` for
every `i`. -/
theorem lemma_6_3 (hQ : QCFacts Q) (h31 : Theorem31) :
    ∃ ν > 0,
      ∀ c φ p κ ε K h P χ J m,
        PolyPair Q c φ p κ ε K h P χ J m →
          MarkedPair c φ p κ K → 1 ≤ κ → κ ≤ 1.05 → ∀ i < p, ν ≤ h i :=
  by
  obtain ⟨c₀, hc₀, h31⟩ := h31
  exact
    ⟨nu c₀, nu_pos hc₀, fun c φ p κ ε K h P χ J m H M h1 h2 =>
      lemma_6_3_explicit hQ hc₀ h31 H M h1 h2⟩

/-! ## Proposition 6.1 -/

/--
**[Jas26a, Proposition 6.1]** with Lemma 6.3 discharged. Hypotheses: `Theorem31` (NEW), `QCFacts`
(ACCEPTED), and the covering
data in `PolyPair` (ACCEPTED). It is `MLC.Funnel.proposition_6_1` for the relation "`Q`, and `h₁ ≥
1/(2W)`", which contains
the bound for `h_0`; so `ν` is the paper's `1/(2W)` and the other constants are chosen from it as
there.
-/
theorem proposition_6_1 (hQ : QCFacts Q) (h31 : Theorem31) :
    ∃ κs > 1,
      ∃ m₀ > 0,
        ∃ b > 0,
          ∃ Ds > 0,
            ∀ c φ p κ ε K h P χ J m,
              PolyPair Q c φ p κ ε K h P χ J m →
                MarkedPair c φ p κ K →
                  1 ≤ κ → κ ≤ κs → ε < b → ∃ V V', Recovered c p (K 0) m₀ b Ds V V' :=
  by
  obtain ⟨c₀, hc₀, h31⟩ := h31
  have hW := Wd_pos hc₀
  set Q' : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop := fun κ h₁ h₂ χ => Q κ h₁ h₂ χ ∧ nu c₀ ≤ h₁
  have hQ' : QCFacts Q' :=
    ⟨fun κ h₁ h₂ χ h => hQ.homeo κ h₁ h₂ χ h.1, fun κ h₁ h₂ χ h1 h2 h =>
      hQ.modulus κ h₁ h₂ χ h1 h2 h.1, fun κ h₁ h₂ χ t h1 h => hQ.sub κ h₁ h₂ χ t h1 h.1,
      fun t ht ε hε => by
      obtain ⟨κ₀, h1, h2⟩ := hQ.compact t ht ε hε
      exact ⟨κ₀, h1, fun κ h₁ h₂ χ h3 h4 h5 h => h2 κ h₁ h₂ χ h3 h4 h5 h.1⟩⟩
  have h63 : Lemma63 Q' fun _ _ _ _ => True :=
    by
    refine ⟨nu c₀, nu_pos hc₀, fun c φ p κ ε K h P χ J m H _ _ hκ1 hκ i hi => ?_⟩
    have h0 := (H.pull.qc 0 H.funnels.p_pos).2
    have hd : ((deg 0 : ℕ) : ℝ) = 2 := by simp [deg]
    rw [hd, le_div_iff₀ two_pos] at h0
    refine le_trans ?_ (lemma_2_2 hQ' H.funnels H.pull hκ1 hi)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [nu_pos hc₀]
  obtain ⟨κs, hκs, m₀, hm₀, b, hb, Ds, hDs, key⟩ := Funnel.proposition_6_1 hQ' h63
  refine
    ⟨min κs 1.05, lt_min hκs (by norm_num), m₀, hm₀, b, hb, Ds, hDs,
      fun c φ p κ ε K h P χ J m H M h1 h2 h3 => ?_⟩
  have hw := width_le hc₀ h31 H M h1 (h2.trans (min_le_right _ _))
  have h0 := H.funnels.h_pos 0 H.funnels.p_pos
  have h4 : 1 / Wd c₀ ≤ h 0 := (one_div_le h0 hW).1 hw
  refine
    key c φ p κ ε K h P χ J m
      { H with pull := { H.pull with qc := fun i hi => ⟨H.pull.qc i hi, ?_⟩ } } trivial
      M.cycle.two_le h1 (h2.trans (min_le_left _ _)) h3
  have h5 : ((deg i : ℕ) : ℝ) ≤ 2 := by unfold deg; split_ifs <;> norm_num
  have h6 : (0 : ℝ) < (deg i : ℕ) := by exact_mod_cast deg_pos i
  calc
    nu c₀ = 1 / Wd c₀ / 2 := by rw [nu, mul_comm, div_div]
    _ ≤ h 0 / 2 := by gcongr
    _ ≤ h 0 / (deg i : ℕ) := by gcongr

/-! ## The a priori bounds -/

/-- The small filled Julia sets `K 0 ∋ 0, …, K (p-1)` of `f_c`, for `c` in a primitive copy of
period `p`, with the annular covers
of `D_8 \ ⋃ K i`. `φ = id` here, so all maps are holomorphic: `Q = Rot`, dilatation `1`. All
fields are ACCEPTED except the disjointness in `cycle`:
* `zero_mem`, `cycle`: `f_c` has a simple renormalization of period `p` [Lyu99, §§5.1-5.2],
  [McM94, Theorem 7.1], and at a primitive copy
  its small filled Julia sets are disjoint. The disjointness is [Jas26a, Lemma 5.1], NEW (a short
  argument), deduced there from [Lyu99], [McM94],
  [Mil00b] and, in one step, [DL26, §§2.2.3-2.2.4];
* `funnels`, `pull`: hyperbolic geometry and covering theory, see `MLC.Funnel.Funnels`,
  `MLC.Funnel.Pull`;
* `marked`: [Kah06, Lemma 4.1 and the remark after it]; `f_c : f_c⁻¹(D_8) → D_8` is quadratic-like
  with connected filled Julia
  set. (The paper reproves this as Theorem 2.5.) -/
structure SmallJulia (c : ℂ) (p : ℕ) (K : ℕ → Set ℂ) (h : ℕ → ℝ) (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ)
    : Prop where
  zero_mem : (0 : ℂ) ∈ K 0
  cycle : PrimitiveCycle (f c) (ball 0 8) 0 p K
  funnels : Funnels (f c) (f c ⁻¹' ball 0 8) (ball 0 8) p K h P
  pull : Pull Rot (f c) (f c ⁻¹' ball 0 8) p h P 1 χ J m
  marked : ∃ a, Marked a (f c) (ball 0 8) p K (8 * p)

/--
Every parameter of every primitive copy has the data `SmallJulia`. NEW only for the disjointness
([Jas26a, Lemma 5.1]),
otherwise PROVED where used (`Primitive.primitiveCopies`), see there. -/
def PrimitiveCopies (T : TuningData) : Prop :=
  ∀ w i,
    ¬T.satellite i →
      ∀ y : M,
        ∃ K h P χ J m,
          SmallJulia (T.comp (w ++ [i]) y : M) (T.wordPeriod (w ++ [i])) K h P χ J m

lemma dom_poly {c : ℂ} (hc : ‖c‖ ≤ 2) : closure (f c ⁻¹' ball 0 8) ⊆ ball 0 8 := by
  refine (closure_minimal (t := closedBall 0 4) (fun z hz => ?_) isClosed_closedBall).trans
    (closedBall_subset_ball (by norm_num))
  rw [mem_preimage, mem_ball_zero_iff, f] at hz
  have h1 := norm_sub_le (z ^ 2 + c) c
  rw [add_sub_cancel_right, norm_pow] at h1
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg z]

/-- The small filled Julia sets lie in `D_5` (even in the closed disk of radius `2`). -/
lemma SmallJulia.sub5 {c : ℂ} {p : ℕ} {K : ℕ → Set ℂ} {h : ℕ → ℝ} {P χ J : ℕ → ℂ → ℂ} {m : ℕ → ℝ}
    (H : SmallJulia c p K h P χ J m) (hc : ‖c‖ ≤ 2) : ∀ i < p, K i ⊆ ball 0 5 := by
  have A := H.funnels
  have key : ∀ n, ∀ i < p, ∀ z ∈ K i, ‖(f c)^[n] z‖ < 8 := by
    intro n
    induction n with
    | zero => intro i hi z hz; exact mem_ball_zero_iff.1 (A.sub (A.dom i hi hz))
    | succ n ih =>
      intro i hi z hz
      rw [Function.iterate_succ_apply]
      have h1 : f c z ∈ K (i + 1) := by rw [← A.step i hi]; exact mem_image_of_mem _ hz
      rcases (Nat.succ_le_of_lt hi : i + 1 ≤ p).eq_or_lt with h2 | h2
      · rw [show i + 1 = p from h2, A.cyc] at h1; exact ih 0 A.p_pos _ h1
      · exact ih _ h2 _ h1
  intro i hi z hz
  rw [mem_ball_zero_iff]
  by_contra! h5
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 8 (by norm_num : (1 : ℝ) < 2)
  have h1 := escape (c := c) (z := z) (r := 2) (by norm_num) (by linarith) (by linarith) k
  have h2 := key k i hi z hz
  have h3 : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

/--
The hypotheses of Proposition 6.1 for `F = f_c`, `φ = id`, `ε = 0` [Jas26a, Section 8.1, case (a)].
-/
theorem SmallJulia.hyps {c : ℂ} {p : ℕ} {K : ℕ → Set ℂ} {h : ℕ → ℝ} {P χ J : ℕ → ℂ → ℂ}
    {m : ℕ → ℝ} (H : SmallJulia c p K h P χ J m) (hc : ‖c‖ ≤ 2) :
    PolyPair Rot c (Homeomorph.refl ℂ) p 1 0 K h P χ J m ∧
      MarkedPair c (Homeomorph.refl ℂ) p 1 K :=
  ⟨⟨by linarith, rfl, dom_poly hc, H.sub5 hc, H.zero_mem, H.funnels, H.pull, fun z hz =>
      absurd rfl hz⟩,
    ⟨contDiff_id, contDiff_id, Eventually.of_forall fun _ => differentiableAt_id, H.cycle,
      fun z _ => Eventually.of_forall fun w => (hasDerivAt_f' c w).differentiableAt,
      H.marked, dil_poly c _ _ le_rfl⟩⟩

/--
From the disks of Proposition 6.1 to the form used for [Jas26a, (8.2)]. No distortion theorem is
needed: the neighborhood
of `K₀` in `V'` and the bound for `diam V` are part of Proposition 6.1, where they come from Lemma
6.5.
-/
lemma bounds_of_recovered {c : ℂ} {p : ℕ} {K₀ V V' : Set ℂ} {m₀ b Ds : ℝ} (hb : 0 ≤ b)
    (h0 : (0 : ℂ) ∈ K₀) (H : Recovered c p K₀ m₀ b Ds V V') :
    (∀ z ∈ closedBall (0 : ℂ) (b * diam K₀), ‖(f c)^[p] z - (f c)^[p] 0‖ ≤ Ds * diam K₀) ∧
      ‖(f c)^[p] 0‖ ≤ Ds * diam K₀ :=
  by
  have hVb : Bornology.IsBounded V := isBounded_ball.subset H.sub8
  have hin : ∀ z ∈ closedBall (0 : ℂ) (b * diam K₀), z ∈ V' := fun z hz =>
    H.nbhd ((infDist_le_dist_of_mem h0).trans (mem_closedBall.1 hz))
  have h0' : (0 : ℂ) ∈ V' := hin 0 (mem_closedBall_self (mul_nonneg hb diam_nonneg))
  have himg : ∀ z ∈ V', (f c)^[p] z ∈ V := fun z hz => by
    rw [← H.proper.image]
    exact mem_image_of_mem _ hz
  have h0V : (0 : ℂ) ∈ V := H.sub (subset_closure h0')
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem hVb (himg z (hin z hz)) (himg 0 h0')).trans H.diam_le
  · rw [← dist_zero_right]
    exact (dist_le_diam_of_mem hVb (himg 0 h0') h0V).trans H.diam_le

/--
**The a priori bounds** `APriori T b D` of `MLC/Return.lean`, with absolute `b, D > 0`.
Hypotheses: `Theorem31` (NEW) and
`PrimitiveCopies T` (accepted facts and Lemma 5.1). -/
theorem apriori_of_amplification (h31 : Theorem31) :
    ∃ b > 0, ∃ D > 0, ∀ T : TuningData, PrimitiveCopies T → APriori T b D :=
  by
  obtain ⟨κs, hκs, m₀, -, b, hb, Ds, hDs, key⟩ := proposition_6_1 qcFacts_rot h31
  refine ⟨b, hb, Ds, hDs, fun T hT w i hi y => ?_⟩
  obtain ⟨K, h, P, χ, J, m, H⟩ := hT w i hi y
  have hc : ‖((T.comp (w ++ [i]) y : M) : ℂ)‖ ≤ 2 := by
    simpa using M_subset (T.comp (w ++ [i]) y).property
  obtain ⟨H1, H2⟩ := H.hyps hc
  obtain ⟨V, V', R⟩ := key _ _ _ _ _ _ _ _ _ _ _ H1 H2 le_rfl hκs.le hb
  have hp0 := H.funnels.p_pos
  have hd : 0 < diam (K 0) :=
    diam_pos (H.cycle.nondeg 0 hp0) (H.cycle.compact 0 hp0).isBounded
  exact ⟨diam (K 0), hd, bounds_of_recovered hb.le H.zero_mem R⟩

end MLC.Height
