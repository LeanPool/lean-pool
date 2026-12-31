/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FixedPoint
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Envelope
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import LeanPool.SolaUnique.Library.Common.Mollification

/-!
# The superharmonic envelope of a function with supersolution caps

Target: `PLaplace.Positive.lowerRep_of_upperCaps`, proved. For `2 < p < n`, a
structural, strictly monotone field on the open `Q` and an a.e.-measurable `z`, finite a.e. on `Q`,
whose real caps `min(z, k)` (`k > 0`) are weak supersolutions, the essential lower envelope
`u x = ⨆ r > 0, essInf z (vol|Q ∩ B(x, r))` equals `z` a.e. on `Q`, is superharmonic, and is the
only superharmonic function a.e. equal to `z` on `Q`. The helpers, by route step:

* `UT4_len_sub_eq_dist`, `PLaplace.len_sub_le`: `len (a - c)` is the Euclidean distance, so it
  satisfies the triangle inequality.
* `UT4_lowerSemicontinuous_envelope`: the envelope is lower semicontinuous on all of `ℝⁿ`.
* `UT4_envelope_le_ae`: for any `f: ℝⁿ → EReal`, its envelope is `≤ f` a.e. on `Q`.
* Step 1 of the route, `UT4_envelope_ne_bot`: `u ≠ ⊥` on `Q`, by the local subsolution bound
applied to
  `-min(z, 1)`, a subsolution of the reflected field (`UT4_structureOn_reflect`,
  `UT4_isSubsolution_neg`, `UT4_exists_closedBall_subset`).
* Supersolution bookkeeping for step 2: `UT4_isSupersolution_mono` (restriction to an open
  subset), `UT4_isSupersolution_sub_const` (subtracting a constant, via
  `UT4_setIntegral_fderiv_eq_zero` and `UT4_setIntegral_eq_of_vanish`), `UT4_ae_lower_bound`
  (the local lower bound of step 1 for any supersolution).
* Density along Euclidean balls: `PLaplace.abs_apply_le_len`, `PLaplace.euclidBall_subset_ball`,
  `UT4_ball_subset_euclidBall`, `UT4_volume_closedBall_le`, `UT4_ae_density_euclidBall`
  (from Besicovitch's density theorem for sup-metric balls).
* Step 2, `UT4_envelope_ae_eq`: `u = z` a.e. on `Q`. The core `UT4_le_envelope_at` applies weak
  Harnack with `q = 1` (`UT4_one_lt_exponent`) to `v - essInf_{B(x, 2r)} v` at density
  points, with `UT4_mul_measureReal_le_setIntegral`; `UT4_le_envelope_ae` collects the rational
  levels; `UT4_ae_eq_envelope` (with `UT4_envelope_mono_ae`) passes from the caps to `z`.
* Last step of the comparison, `UT4_le_envelope_of_ae_le`: a continuous `h ≤ z` a.e. on an open
  `D` lies below the envelope at every point of `D`.
* Pieces of the comparison core: `UT4_contact_compact` (the contact set
  `{min(u, k) ≤ h - ε}` is compact in `D`), `PLaplace.memSobolevLoc_sub` (difference of jets),
  `UT4_ae_le_of_forall_eps` (the limit `ε → 0`).
* `UT4_fieldGuard`: the field guard of `IsSuperharmonic` from `hνΛ`, `hb`, `hm`.
* `UT4_exists_finite_in_component`: if `u = z` a.e. on `Q` and `z` is finite a.e. on `Q`, then
  each connected component of `Q` contains a point where `u` is finite.
* Step 4, `UT4_eqOn_envelope_of_ae_eq`: every superharmonic `w` with `w = z` a.e. on `Q` equals
  the envelope of `z` on `Q` by `essInf_congr_ae` and the essential lower envelope theorem.
* `UT4_of_parts`: the conclusion of the target from three inputs: `u = z` a.e. on `Q`, `u ≠ ⊥`
  on `Q`, and the comparison principle for `u`.

* The comparison core of step 3, `UT4_comparison_ae`: for `D` with compact closure in `Q` and a
  weak subsolution `h` in `D`, continuous on `closure D`, with `h ≤ u` on `∂D`, `h ≤ z` a.e. in
  `D`. Its fixed-level form `PLaplace.le_of_comparison_eps` tests with `(h - min(z, k) - ε)₊`,
  which agrees
  a.e. in `D` with its restriction to the compact contact set; strict monotonicity makes its
  gradient vanish, so it vanishes. Its proof adapts the weak maximum principle for upper truncations
  `PLaplace.le_of_isSubsolution` (one solution against a constant) to two functions.
* The target, from `UT4_of_parts`, step 2, step 1 and `UT4_comparison_ae`.

Remark on route step 2: Lebesgue points of the caps alone give only `u ≤ z` a.e. (true for any
measurable `z`, `UT4_envelope_le_ae`); the reverse inequality uses weak Harnack at density
points (`UT4_le_envelope_at`).
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-- `len (a - c)` is the Euclidean distance between `a` and `c`. -/
theorem UT4_len_sub_eq_dist {n : ℕ} (a c : Fin n → ℝ) :
    len (a - c) = dist (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 c) := by
  rw [EuclideanSpace.dist_eq]
  unfold len dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.dist_eq, sq]

/-- The essential lower envelope `x ↦ ⨆ r > 0, essInf f (vol|Q ∩ B(x, r))` is lower
semicontinuous: if `essInf f > c` on `Q ∩ B(x, r)`, then `essInf f > c` on `Q ∩ B(y, r / 2)` for
every `y ∈ B(x, r / 2)`. -/
theorem UT4_lowerSemicontinuous_envelope {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal) :
    LowerSemicontinuous (fun x : Fin n → ℝ => ⨆ r : {r : ℝ // 0 < r},
      essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) := by
  intro x c hc
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 hc
  have hr2 : 0 < r.val / 2 := half_pos r.property
  have hx : x ∈ ((euclidBall x (r.val / 2) : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ)) := by
    change len (x - x) < r.val / 2
    simpa [len, dot] using hr2
  filter_upwards [(euclidBall x (r.val / 2)).isOpen.mem_nhds hx] with y hy
  refine lt_of_lt_of_le hr (le_trans ?_ (le_iSup (fun s : {r : ℝ // 0 < r} =>
    essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y s.val))) ⟨_, hr2⟩))
  refine essInf_antitone_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ ?_))
  intro w hw
  refine ⟨hw.1, ?_⟩
  have hw2 : len (w - y) < r.val / 2 := hw.2
  have hy2 : len (y - x) < r.val / 2 := hy
  change len (w - x) < r.val
  linarith [PLaplace.len_sub_le w y x]

/-- For every `f : ℝⁿ → EReal`, the essential lower envelope lies below `f` a.e. on `Q`: for each
rational `q`, a.e. point of `Q ∩ {f < q}` lies in the support of `vol|Q ∩ {f < q}`, and at such a
point every essential infimum over `Q ∩ B(x, r)` is at most `q`. -/
theorem UT4_envelope_le_ae {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), (⨆ r : {r : ℝ // 0 < r},
      essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ≤ f x := by
  have key : ∀ q : ℚ, ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      f x < ((q : ℝ) : EReal) → (⨆ r : {r : ℝ // 0 < r},
        essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ≤
          ((q : ℝ) : EReal) := by
    intro q
    have hsupp := Measure.measure_compl_support (μ := volume.restrict
      ((Q : Set (Fin n → ℝ)) ∩ {x | f x < ((q : ℝ) : EReal)}))
    rw [Measure.restrict_apply Measure.isOpen_compl_support.measurableSet] at hsupp
    have hsub : ∀ x ∈ (volume.restrict
        ((Q : Set (Fin n → ℝ)) ∩ {x | f x < ((q : ℝ) : EReal)})).support,
        (⨆ r : {r : ℝ // 0 < r},
          essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ≤
            ((q : ℝ) : EReal) := by
      intro x hx
      refine iSup_le fun r => ?_
      by_contra hlt
      rw [not_le] at hlt
      have hxB : x ∈ ((euclidBall x r.val : TopologicalSpace.Opens (Fin n → ℝ)) :
          Set (Fin n → ℝ)) := by
        change len (x - x) < r.val
        simpa [len, dot] using r.property
      have hpos := (Measure.mem_support_iff_forall x).1 hx _
        ((euclidBall x r.val).isOpen.mem_nhds hxB)
      have hmeas : MeasurableSet ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val) :=
        (Q.isOpen.inter (euclidBall x r.val).isOpen).measurableSet
      have hae := (ae_restrict_iff' hmeas).1 (ae_lt_of_lt_essInf hlt)
      rw [ae_iff] at hae
      rw [Measure.restrict_apply (euclidBall x r.val).isOpen.measurableSet] at hpos
      refine hpos.ne' (measure_mono_null ?_ hae)
      rintro y ⟨hyB, hyQ, hyf⟩
      exact fun h => lt_asymm hyf (h ⟨hyQ, hyB⟩)
    rw [ae_iff, Measure.restrict_apply' Q.isOpen.measurableSet]
    refine measure_mono_null ?_ hsupp
    rintro x ⟨hx, hxQ⟩
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    exact ⟨fun hs => hx.2 (hsub x hs), hxQ, hx.1⟩
  filter_upwards [ae_all_iff.2 key] with x hx
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
  exact absurd (hx q hq1) (not_le.2 hq2)

/-- Every point of the open `Q` is the centre of a closed `len`-ball of radius `2r` inside `Q`. -/
theorem UT4_exists_closedBall_subset {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : x ∈ (Q : Set (Fin n → ℝ))) :
    ∃ r : ℝ, 0 < r ∧ {y : Fin n → ℝ | len (y - x) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp y : Fin n → ℝ)) :=
    PiLp.continuous_ofLp 2 _
  have hmem : (fun y : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp y : Fin n → ℝ)) ⁻¹'
      (Q : Set (Fin n → ℝ)) ∈ 𝓝 (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using Q.isOpen.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ε / 4, by positivity, fun y hy => ?_⟩
  have hy' : len (y - x) ≤ 2 * (ε / 4) := hy
  have hyb : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) ∈
      Metric.ball (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) ε := by
    rw [Metric.mem_ball, ← UT4_len_sub_eq_dist]
    linarith
  simpa using hball hyb

/-- The reflected field `b⁻(x, ξ) = -b(x, -ξ)` is structural with the same constants, written with
`κ = Λ / ν`. -/
theorem UT4_structureOn_reflect {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hνΛ : 0 < ν ∧ ν ≤ Λ)
    (hb : StructureOn Q p ν Λ b) :
    StructureOn Q p ν (Λ / ν * ν) (fun x ξ => -b x (-ξ)) := by
  obtain ⟨hp1, ⟨hmeas, hcont⟩, hgr⟩ := hb
  have hΛ : Λ / ν * ν = Λ := div_mul_cancel₀ Λ hνΛ.1.ne'
  refine ⟨hp1, ⟨fun w => (hmeas (-w)).neg, ?_⟩, ?_⟩
  · filter_upwards [hcont] with x hx
    exact (hx.comp continuous_neg).neg
  · filter_upwards [hgr] with x hx
    intro ξ
    obtain ⟨h1, h2⟩ := hx (-ξ)
    have hlen : len (-ξ) = len ξ := by simp [len, dot]
    have hdot : dot (-b x (-ξ)) ξ = dot (b x (-ξ)) (-ξ) := by simp [dot]
    have hlenb : len (-b x (-ξ)) = len (b x (-ξ)) := by simp [len, dot]
    rw [hΛ, hdot, hlenb]
    rw [hlen] at h1 h2
    exact ⟨h1, h2⟩

/-- If `v` with gradient `G` is a weak supersolution for `b`, then `-v` with gradient `-G` is a weak
subsolution for the reflected field `b⁻(x, ξ) = -b(x, -ξ)`. -/
theorem UT4_isSubsolution_neg {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : IsSupersolution Q p b v G) :
    IsSubsolution Q p (fun x ξ => -b x (-ξ)) (fun x => -v x) (fun x => -G x) := by
  obtain ⟨hp, ⟨hvL, hGL, hW⟩, htest⟩ := hv
  refine ⟨hp, ⟨fun V hV hVQ => (hvL V hV hVQ).neg, fun V hV hVQ => (hGL V hV hVQ).neg, ?_⟩, ?_⟩
  · intro i φ hφ hφc hφQ
    obtain ⟨h1, h2, h3⟩ := hW i φ hφ hφc hφQ
    refine ⟨?_, ?_, ?_⟩
    · simpa [neg_mul] using h1.neg
    · simpa [neg_mul] using h2.neg
    · simp [neg_mul, integral_neg, h3]
  · intro φ hφ hφc hφQ hφ0
    obtain ⟨h1, h2⟩ := htest φ hφ hφc hφQ hφ0
    have hfun : (fun x => dot (-b x (-(-G x))) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
        fun x => -dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      funext x
      simp [dot]
    rw [hfun]
    exact ⟨h1.neg, by rw [integral_neg]; linarith⟩

/-- Step 1 of the route: the envelope never takes the value `⊥` on `Q`. The cap `min(z, 1)` is a
supersolution, so `-min(z, 1)` is a subsolution of the reflected field, and the local subsolution
bound
bounds `z` from below a.e. on a ball around each point of `Q`. -/
theorem UT4_envelope_ne_bot {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {z : (Fin n → ℝ) → EReal}
    (hzfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), z x ≠ ⊥ ∧ z x ≠ ⊤)
    (hcaps : ∀ k : ℝ, 0 < k → ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (z x) (k : EReal)).toReal) G) :
    ∀ x ∈ (Q : Set (Fin n → ℝ)), (⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ≠ ⊥ := by
  intro x hx
  obtain ⟨G, hG⟩ := hcaps 1 one_pos
  obtain ⟨C, -, hU5⟩ := essSup_posPart_le_mean n p (Λ / ν) hp ((one_le_div hνΛ.1).2 hνΛ.2)
  obtain ⟨r, hr, hrQ⟩ := UT4_exists_closedBall_subset Q hx
  obtain ⟨-, hsup⟩ := hU5 Q _ ν hνΛ.1 (UT4_structureOn_reflect hνΛ hb) _ _
    (UT4_isSubsolution_neg hG) x r hr hrQ
  set M : ℝ := C * ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)),
    max (-(min (z y) ((1 : ℝ) : EReal)).toReal) 0 with hM
  have hBQ : (euclidBall x r : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := by
    intro y hy
    have hy' : len (y - x) < r := hy
    exact hrQ (show len (y - x) ≤ 2 * r by linarith)
  have hae : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))),
      ((-M : ℝ) : EReal) ≤ z y := by
    have h1 := ae_le_essSup (μ := volume.restrict (euclidBall x r : Set (Fin n → ℝ)))
      (f := fun y => ((max (-(min (z y) ((1 : ℝ) : EReal)).toReal) 0 : ℝ) : EReal))
    have h2 := ae_restrict_of_ae_restrict_of_subset hBQ hzfin
    filter_upwards [h1, h2] with y hy1 hy2
    have h3 : max (-(min (z y) ((1 : ℝ) : EReal)).toReal) 0 ≤ M :=
      EReal.coe_le_coe_iff.1 (hy1.trans hsup)
    have h4 : -M ≤ (min (z y) ((1 : ℝ) : EReal)).toReal := by
      linarith [le_max_left (-(min (z y) ((1 : ℝ) : EReal)).toReal) 0]
    have hne1 : min (z y) ((1 : ℝ) : EReal) ≠ ⊥ :=
      (lt_min (bot_lt_iff_ne_bot.2 hy2.1) (EReal.bot_lt_coe 1)).ne'
    have hne2 : min (z y) ((1 : ℝ) : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 1) (min_le_right _ _)
    calc ((-M : ℝ) : EReal) ≤ (((min (z y) ((1 : ℝ) : EReal)).toReal : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 h4
      _ = min (z y) ((1 : ℝ) : EReal) := EReal.coe_toReal hne2 hne1
      _ ≤ z y := min_le_left _ _
  have hle : ((-M : ℝ) : EReal) ≤
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r)) :=
    le_essInf_of_ae_le _ (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hae)
  have hu := le_iSup (fun s : {r : ℝ // 0 < r} =>
    essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x s.val))) ⟨r, hr⟩
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle.trans hu)

/-- Local lower bound for a weak supersolution `v`: around each point `x` of `Q` there is a ball
`B(x, r)`, with `{len (y - x) ≤ 2r} ⊆ Q`, on which `v ≥ -M` a.e. (the local subsolution bound
applied to `-v`, a
subsolution of the reflected field). -/
theorem UT4_ae_lower_bound {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : IsSupersolution Q p b v G)
    {x : Fin n → ℝ} (hx : x ∈ (Q : Set (Fin n → ℝ))) :
    ∃ r : ℝ, 0 < r ∧ {y : Fin n → ℝ | len (y - x) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) ∧
      ∃ M : ℝ, ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), -M ≤ v y := by
  obtain ⟨C, -, hU5⟩ := essSup_posPart_le_mean n p (Λ / ν) hp ((one_le_div hνΛ.1).2 hνΛ.2)
  obtain ⟨r, hr, hrQ⟩ := UT4_exists_closedBall_subset Q hx
  obtain ⟨-, hsup⟩ := hU5 Q _ ν hνΛ.1 (UT4_structureOn_reflect hνΛ hb) _ _
    (UT4_isSubsolution_neg hv) x r hr hrQ
  refine ⟨r, hr, hrQ, C * ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (-v y) 0, ?_⟩
  filter_upwards [ae_le_essSup (μ := volume.restrict (euclidBall x r : Set (Fin n → ℝ)))
    (f := fun y => ((max (-v y) 0 : ℝ) : EReal))] with y hy
  have h3 : max (-v y) 0 ≤ C * ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (-v y) 0 :=
    EReal.coe_le_coe_iff.1 (hy.trans hsup)
  linarith [le_max_left (-v y) 0]

/-- A set integral over `Q` equals the one over `D ⊆ Q` when the integrand vanishes off `D`. -/
theorem UT4_setIntegral_eq_of_vanish {n : ℕ} {D Q : Set (Fin n → ℝ)} (hDQ : D ⊆ Q)
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, x ∉ D → f x = 0) :
    ∫ x in Q, f x = ∫ x in D, f x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hf x (fun h => hx (hDQ h)))]

/-- A weak supersolution in `Q` is a weak supersolution in every open `D ⊆ Q`. -/
theorem UT4_isSupersolution_mono {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hDQ : D ≤ Q) (hv : IsSupersolution Q p b v G) :
    IsSupersolution D p b v G := by
  have hDQ' : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := hDQ
  have hmono : volume.restrict (D : Set (Fin n → ℝ)) ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hDQ' le_rfl
  obtain ⟨hp, ⟨hvL, hGL, hW⟩, htest⟩ := hv
  refine ⟨hp, ⟨fun V hV hVD => hvL V hV (hVD.trans hDQ'),
    fun V hV hVD => hGL V hV (hVD.trans hDQ'), ?_⟩, ?_⟩
  · intro i φ hφ hφc hφD
    obtain ⟨h1, h2, h3⟩ := hW i φ hφ hφc (hφD.trans hDQ')
    have hd : ∀ x, x ∉ (D : Set (Fin n → ℝ)) → fderiv ℝ φ x = 0 :=
      fun x hx => fderiv_of_notMem_tsupport ℝ (fun h => hx (hφD h))
    have hz : ∀ x, x ∉ (D : Set (Fin n → ℝ)) → φ x = 0 :=
      fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφD h))
    refine ⟨h1.mono_measure hmono, h2.mono_measure hmono, ?_⟩
    rw [← UT4_setIntegral_eq_of_vanish hDQ' (fun x hx => by simp [hd x hx]),
      ← UT4_setIntegral_eq_of_vanish hDQ' (fun x hx => by simp [hz x hx])]
    exact h3
  · intro φ hφ hφc hφD hφ0
    obtain ⟨h1, h2⟩ := htest φ hφ hφc (hφD.trans hDQ') hφ0
    have hd : ∀ x, x ∉ (D : Set (Fin n → ℝ)) → fderiv ℝ φ x = 0 :=
      fun x hx => fderiv_of_notMem_tsupport ℝ (fun h => hx (hφD h))
    refine ⟨h1.mono_measure hmono, ?_⟩
    rw [← UT4_setIntegral_eq_of_vanish hDQ' (fun x hx => by simp [dot, hd x hx])]
    exact h2

/-- The integral over `Ω ⊇ tsupport φ` of a partial derivative of a smooth compactly supported
`φ` vanishes (integration by parts against the constant `1`). -/
theorem UT4_setIntegral_fderiv_eq_zero {n : ℕ} {Ω : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (i : Fin n) :
    ∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) (fun h => hx (hφΩ h))])]
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hint : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hφc.fderiv_apply (𝕜 := ℝ) _)
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Fin n → ℝ => (1 : ℝ)) (g := φ) (v := Pi.single i 1)
    (by simp) (by simpa using hint)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hφc)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa using h

/-- Subtracting a constant from a weak supersolution in `Q` gives a weak supersolution with the
same gradient. -/
theorem UT4_isSupersolution_sub_const {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : IsSupersolution Q p b v G) (c : ℝ) :
    IsSupersolution Q p b (fun x => v x - c) G := by
  obtain ⟨hp, ⟨hvL, hGL, hW⟩, htest⟩ := hv
  refine ⟨hp, ⟨fun V hV hVQ => ?_, hGL, ?_⟩, htest⟩
  · have hfin : volume (V : Set (Fin n → ℝ)) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 hfin
    exact (hvL V hV hVQ).sub (memLp_const c)
  · intro i φ hφ hφc hφQ
    obtain ⟨h1, h2, h3⟩ := hW i φ hφ hφc hφQ
    have hint : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1))
        (volume.restrict (Q : Set (Fin n → ℝ))) := by
      refine (Continuous.integrable_of_hasCompactSupport ?_
        (hφc.fderiv_apply (𝕜 := ℝ) _)).integrableOn
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsplit : (fun x => (v x - c) * fderiv ℝ φ x (Pi.single i 1)) =
        fun x => v x * fderiv ℝ φ x (Pi.single i 1) - c * fderiv ℝ φ x (Pi.single i 1) := by
      funext x
      ring
    refine ⟨?_, h2, ?_⟩
    · rw [hsplit]
      exact h1.sub (hint.const_mul c)
    · rw [hsplit, integral_sub h1 (hint.const_mul c), integral_const_mul,
        UT4_setIntegral_fderiv_eq_zero hφ hφc hφQ i, mul_zero, sub_zero]
      exact h3

/-- The essential lower envelope is monotone under a.e. inequality on `Q`, at every point. -/
theorem UT4_envelope_mono_ae {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    {f g : (Fin n → ℝ) → EReal}
    (hfg : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), f y ≤ g y) (x : Fin n → ℝ) :
    (⨆ r : {r : ℝ // 0 < r},
      essInf f (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ≤
    ⨆ r : {r : ℝ // 0 < r},
      essInf g (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)) :=
  iSup_mono fun _ =>
    essInf_mono_ae (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hfg)

/-- Step 2 of the route, reduced to the caps: if, for every `k ∈ ℕ`, the real cap
`min(z, k + 1)` lies a.e. on `Q` below its own essential lower envelope, then the envelope of `z`
equals `z` a.e. on `Q`. -/
theorem UT4_ae_eq_envelope {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {z : (Fin n → ℝ) → EReal}
    (hzfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), z x ≠ ⊥ ∧ z x ≠ ⊤)
    (hcap : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      (((min (z x) (((k + 1 : ℕ) : ℝ) : EReal)).toReal : ℝ) : EReal) ≤
        ⨆ r : {r : ℝ // 0 < r}, essInf
          (fun y => (((min (z y) (((k + 1 : ℕ) : ℝ) : EReal)).toReal : ℝ) : EReal))
          (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) :
    (fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))
        =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z := by
  have hcapz : ∀ k : ℕ, ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      (((min (z y) (((k + 1 : ℕ) : ℝ) : EReal)).toReal : ℝ) : EReal) ≤ z y := by
    intro k
    filter_upwards [hzfin] with y hy
    have hne1 : min (z y) (((k + 1 : ℕ) : ℝ) : EReal) ≠ ⊥ :=
      (lt_min (bot_lt_iff_ne_bot.2 hy.1) (EReal.bot_lt_coe _)).ne'
    have hne2 : min (z y) (((k + 1 : ℕ) : ℝ) : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (min_le_right _ _)
    rw [EReal.coe_toReal hne2 hne1]
    exact min_le_left _ _
  filter_upwards [UT4_envelope_le_ae Q z, hzfin, ae_all_iff.2 hcap] with x h1 h2 h3
  refine le_antisymm h1 ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (z x).toReal
  have hzx : ((z x).toReal : EReal) = z x := EReal.coe_toReal h2.2 h2.1
  have hmin : min (z x) (((k + 1 : ℕ) : ℝ) : EReal) = z x := by
    refine min_eq_left ?_
    rw [← hzx]
    exact EReal.coe_le_coe_iff.2 (by push_cast; linarith)
  calc z x = (((min (z x) (((k + 1 : ℕ) : ℝ) : EReal)).toReal : ℝ) : EReal) := by
        rw [hmin, hzx]
    _ ≤ _ := h3 k
    _ ≤ _ := UT4_envelope_mono_ae Q (hcapz k) x

/-- The sup-metric ball of radius `r / (n + 1)` lies in the Euclidean ball of radius `r`. -/
theorem UT4_ball_subset_euclidBall {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.ball x (r / (n + 1)) ⊆ (euclidBall x r : Set (Fin n → ℝ)) := by
  intro y hy
  change len (y - x) < r
  have hδ : dist y x < r / (n + 1) := hy
  have hcoord : ∀ j, (y - x) j * (y - x) j ≤ (r / (n + 1)) ^ 2 := by
    intro j
    have h1 : |(y - x) j| ≤ dist y x := by
      simpa [Real.dist_eq] using dist_le_pi_dist y x j
    have h2 : |(y - x) j| < r / (n + 1) := h1.trans_lt hδ
    have h3 := abs_nonneg ((y - x) j)
    nlinarith [abs_mul_abs_self ((y - x) j)]
  have hsum : dot (y - x) (y - x) ≤ n * (r / (n + 1)) ^ 2 := by
    unfold dot
    calc ∑ j, (y - x) j * (y - x) j ≤ ∑ _j : Fin n, (r / (n + 1)) ^ 2 :=
          Finset.sum_le_sum fun j _ => hcoord j
      _ = n * (r / (n + 1)) ^ 2 := by simp
  have hlt : (n : ℝ) * (r / (n + 1)) ^ 2 < r ^ 2 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (pow_pos hr 2) (show (0 : ℝ) < (n : ℝ) ^ 2 + n + 1 by positivity)]
  unfold len
  rw [Real.sqrt_lt' hr]
  linarith

/-- The sup-metric closed ball of radius `r` has volume at most `(n + 1)ⁿ` times that of the
Euclidean ball of radius `r`. -/
theorem UT4_volume_closedBall_le {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall x r) ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ n) * volume (euclidBall x r : Set (Fin n → ℝ)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 := Real.volume_pi_closedBall x hr.le
  have h2 := Real.volume_pi_ball x (show 0 < r / (n + 1) by positivity)
  rw [Fintype.card_fin] at h1 h2
  have h3 : (2 * r) ^ n = ((n : ℝ) + 1) ^ n * (2 * (r / (n + 1))) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h1, h3, ENNReal.ofReal_mul (by positivity), ← h2]
  gcongr
  exact UT4_ball_subset_euclidBall x hr

/-- Density along Euclidean balls: at a.e. point of a measurable `S`, the part of `B(x, r)`
outside `S` is eventually at most `δ (n + 1)ⁿ |B(x, r)|`, for every `δ > 0`. -/
theorem UT4_ae_density_euclidBall {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    ∀ᵐ x ∂volume, x ∈ S → ∀ δ : ENNReal, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume ((euclidBall x r : Set (Fin n → ℝ)) \ S) ≤
        δ * (ENNReal.ofReal (((n : ℝ) + 1) ^ n) * volume (euclidBall x r : Set (Fin n → ℝ))) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hS.compl]
    with x hx hxS δ hδ
  have h0 : Sᶜ.indicator 1 x = (0 : ENNReal) := by simp [hxS]
  rw [h0] at hx
  filter_upwards [(tendsto_order.1 hx).2 δ hδ, self_mem_nhdsWithin] with r hr hr0
  have hr0' : 0 < r := hr0
  have hcB : volume (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ n) := by
    simpa using Real.volume_pi_closedBall x hr0'.le
  have hcB0 : volume (Metric.closedBall x r) ≠ 0 := by
    rw [hcB]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hcBt : volume (Metric.closedBall x r) ≠ ⊤ := by
    rw [hcB]
    exact ENNReal.ofReal_ne_top
  have h1 : volume (Sᶜ ∩ Metric.closedBall x r) ≤ δ * volume (Metric.closedBall x r) :=
    (ENNReal.div_le_iff hcB0 hcBt).1 hr.le
  calc volume ((euclidBall x r : Set (Fin n → ℝ)) \ S)
        ≤ volume (Sᶜ ∩ Metric.closedBall x r) :=
          measure_mono fun y hy => ⟨hy.2,
            Metric.ball_subset_closedBall (PLaplace.euclidBall_subset_ball x r hy.1)⟩
    _ ≤ δ * volume (Metric.closedBall x r) := h1
    _ ≤ _ := by
      gcongr
      exact UT4_volume_closedBall_le x hr0'

/-- If `f ≥ 0` a.e. on `B` and `f ≥ t` a.e. on `B ∩ S`, then `∫_B f ≥ t |B ∩ S|`. -/
theorem UT4_mul_measureReal_le_setIntegral {n : ℕ} {B S : Set (Fin n → ℝ)}
    (hBfin : volume B ≠ ⊤) {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f B volume)
    (hf0 : ∀ᵐ y ∂(volume.restrict B), 0 ≤ f y) {t : ℝ}
    (ht : ∀ᵐ y ∂(volume.restrict (B ∩ S)), t ≤ f y) :
    t * volume.real (B ∩ S) ≤ ∫ y in B, f y := by
  have : IsFiniteMeasure (volume.restrict (B ∩ S)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hBfin (measure_mono Set.inter_subset_left))
  calc t * volume.real (B ∩ S) = ∫ _ in B ∩ S, t := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in B ∩ S, f y :=
        integral_mono_ae (integrable_const t) (hf.mono_set Set.inter_subset_left) ht
    _ ≤ ∫ y in B, f y :=
        setIntegral_mono_set hf hf0 (Eventually.of_forall Set.inter_subset_left)

/-- `1 < n (p - 1) / (n - p)` for `2 < p < n`: the exponent `q = 1` is admissible in weak
Harnack. -/
theorem UT4_one_lt_exponent {n : ℕ} {p : ℝ} (hp : 2 < p ∧ p < (n : ℝ)) :
    1 < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
  rw [lt_div_iff₀ (sub_pos.2 hp.2)]
  nlinarith [mul_pos (show (0 : ℝ) < n by linarith) (show (0 : ℝ) < p - 2 by linarith)]

/-- At a point `x ∈ Q` where a measurable `S`, on which `v ≥ c` a.e., has density one along
Euclidean balls, the essential lower envelope of a weak supersolution `v` is at least `c`: weak
Harnack with `q = 1` for `v - essInf_{B(x, 2r)} v` gives
`(c - m(2r)) / 2 ≤ C (envelope - m(2r))`, and `m(2r) → envelope` (the essential lower envelope
formula). -/
theorem UT4_le_envelope_at {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : IsSupersolution Q p b v G)
    {x : Fin n → ℝ} (hx : x ∈ (Q : Set (Fin n → ℝ))) {c : ℝ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (hSc : ∀ᵐ y ∂volume, y ∈ S → c ≤ v y)
    (hdens : ∀ δ : ENNReal, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume ((euclidBall x r : Set (Fin n → ℝ)) \ S) ≤
        δ * (ENNReal.ofReal (((n : ℝ) + 1) ^ n) * volume (euclidBall x r : Set (Fin n → ℝ)))) :
    ((c : ℝ) : EReal) ≤ ⨆ r : {r : ℝ // 0 < r},
      essInf (fun y => (v y : EReal))
        (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)) := by
  have hm_le : ∀ s : ℝ, 0 < s → essInf (fun y => (v y : EReal))
      (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x s)) ≤
      ⨆ r : {r : ℝ // 0 < r}, essInf (fun y => (v y : EReal))
        (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)) := fun s hs =>
    le_iSup (fun r : {r : ℝ // 0 < r} => essInf (fun y => (v y : EReal))
      (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ⟨s, hs⟩
  have hT := tendsto_ballInf_lowerRep Q (fun y => (v y : EReal)) hx
  generalize hℓ : (⨆ r : {r : ℝ // 0 < r}, essInf (fun y => (v y : EReal))
    (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) = ℓ at hm_le hT ⊢
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r₀, hr₀, hr₀Q, M, hM⟩ := UT4_ae_lower_bound hp hνΛ hb hv hx
  have hBQ : ∀ s : ℝ, s ≤ 2 * r₀ →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := by
    intro s hs y hy
    have hy' : len (y - x) < s := hy
    exact hr₀Q (show len (y - x) ≤ 2 * r₀ by linarith)
  have hinter : ∀ s : ℝ, s ≤ 2 * r₀ →
      (Q : Set (Fin n → ℝ)) ∩ euclidBall x s = euclidBall x s :=
    fun s hs => Set.inter_eq_right.2 (hBQ s hs)
  have hm_ge : ∀ s : ℝ, s ≤ r₀ → ((-M : ℝ) : EReal) ≤ essInf (fun y => (v y : EReal))
      (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x s)) := by
    intro s hsr
    refine le_essInf_of_ae_le _ ?_
    have hsub : (Q : Set (Fin n → ℝ)) ∩ euclidBall x s ⊆ euclidBall x r₀ := by
      intro y hy
      have hy' : len (y - x) < s := hy.2
      change len (y - x) < r₀
      linarith
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM] with y hy
    exact EReal.coe_le_coe_iff.2 hy
  have hℓbot : ℓ ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) ((hm_ge r₀ le_rfl).trans (hm_le r₀ hr₀))
  have hℓtop : ℓ ≠ ⊤ := ne_top_of_lt hlt
  have hL : ((ℓ.toReal : ℝ) : EReal) = ℓ := EReal.coe_toReal hℓtop hℓbot
  have hLc : ℓ.toReal < c := by
    rw [← EReal.coe_lt_coe_iff, hL]
    exact hlt
  -- the radii `2r`
  have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (continuous_const_mul (2 : ℝ)).tendsto 0
      simp only [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos two_pos hr
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ → ℝ, A = fun r => (essInf (fun y => (v y : EReal))
      (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x (2 * r)))).toReal := ⟨_, rfl⟩
  have hA : Tendsto A (𝓝[>] 0) (𝓝 ℓ.toReal) := by
    rw [hA_def]
    exact (EReal.tendsto_toReal hℓtop hℓbot).comp (hT.comp h2)
  -- weak Harnack with `q = 1`
  obtain ⟨C, hC, hWH⟩ := weakHarnack n p (Λ / ν) 1 hp ((one_le_div hνΛ.1).2 hνΛ.2)
    ⟨one_pos, UT4_one_lt_exponent hp⟩
  have hbκ : StructureOn Q p ν (Λ / ν * ν) b := by
    rw [div_mul_cancel₀ Λ hνΛ.1.ne']
    exact hb
  -- the density parameter
  have hK0 : (0 : ℝ) < ((n : ℝ) + 1) ^ n := by positivity
  have hδ : (0 : ENNReal) < ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1) ^ n)) :=
    ENNReal.ofReal_pos.2 (by positivity)
  have hδK : ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1) ^ n)) * ENNReal.ofReal (((n : ℝ) + 1) ^ n) =
      ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (c - A r) / 2 ≤ C * (ℓ.toReal - A r) := by
    filter_upwards [hdens _ hδ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (half_pos hr₀))] with r hr1 hr0 hr2
    have hr0' : 0 < r := hr0
    have hma_ge := hm_ge (2 * r) (by linarith)
    have hma_le := hm_le (2 * r) (by linarith)
    have hmm_bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hma_ge
    have hmm_top := ne_top_of_le_ne_top hℓtop hma_le
    have ha : ((A r : ℝ) : EReal) = essInf (fun y => (v y : EReal))
        (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x (2 * r))) := by
      rw [hA_def]
      exact EReal.coe_toReal hmm_top hmm_bot
    have haL : A r ≤ ℓ.toReal := by
      rw [← EReal.coe_le_coe_iff, ha, hL]
      exact hma_le
    have hB2 : euclidBall x (2 * r) ≤ Q := hBQ (2 * r) (by linarith)
    have hw0 : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))),
        0 ≤ v y - A r := by
      have h := ae_essInf_le
        (μ := volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x (2 * r)))
        (f := fun y => (v y : EReal))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show (euclidBall x (2 * r) : Set (Fin n → ℝ)) ⊆
          (Q : Set (Fin n → ℝ)) ∩ euclidBall x (2 * r) from fun y hy => ⟨hB2 hy, hy⟩) h]
        with y hy
      have hy' : ((A r : ℝ) : EReal) ≤ (v y : EReal) := by
        rw [ha]
        exact hy
      linarith [EReal.coe_le_coe_iff.1 hy']
    have hsupB : IsSupersolution (euclidBall x (2 * r)) p b (fun y => v y - A r) G :=
      UT4_isSupersolution_sub_const (UT4_isSupersolution_mono hB2 hv) (A r)
    obtain ⟨hint, m', -, hm'eq, hmean⟩ := hWH Q b ν hνΛ.1 hbκ x r hr0' hB2 _ G hsupB hw0
    simp only [Real.rpow_one, div_one] at hint hmean
    -- `m' + A r ≤ ℓ`
    have hm'eq' : essInf (fun y => ((v y - A r : ℝ) : EReal))
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (m' : EReal) := hm'eq
    have hm'L : m' + A r ≤ ℓ.toReal := by
      have h1 := ae_essInf_le (μ := volume.restrict (euclidBall x r : Set (Fin n → ℝ)))
        (f := fun y => ((v y - A r : ℝ) : EReal))
      rw [hm'eq'] at h1
      have h2 : ((m' + A r : ℝ) : EReal) ≤ essInf (fun y => (v y : EReal))
          (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r)) := by
        refine le_essInf_of_ae_le _ ?_
        rw [hinter r (by linarith)]
        filter_upwards [h1] with y hy
        have := EReal.coe_le_coe_iff.1 hy
        exact EReal.coe_le_coe_iff.2 (by linarith)
      have h3 := h2.trans (hm_le r hr0')
      rw [← hL] at h3
      exact EReal.coe_le_coe_iff.1 h3
    -- the half-density lower bound for the mean
    have hBfin : volume (euclidBall x r : Set (Fin n → ℝ)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (PLaplace.euclidBall_subset_ball
          x r))
    have hxB : x ∈ ((euclidBall x r : TopologicalSpace.Opens (Fin n → ℝ)) :
        Set (Fin n → ℝ)) := by
      change len (x - x) < r
      simpa [len, dot] using hr0'
    have hBpos : 0 < volume.real (euclidBall x r : Set (Fin n → ℝ)) :=
      ENNReal.toReal_pos ((euclidBall x r).isOpen.measure_pos volume ⟨x, hxB⟩).ne' hBfin
    have hhalf : volume.real (euclidBall x r : Set (Fin n → ℝ)) / 2 ≤
        volume.real ((euclidBall x r : Set (Fin n → ℝ)) ∩ S) := by
      have h1 := measure_le_inter_add_sdiff volume (euclidBall x r : Set (Fin n → ℝ)) S
      have h2 : volume ((euclidBall x r : Set (Fin n → ℝ)) \ S) ≤
          ENNReal.ofReal (1 / 2) * volume (euclidBall x r : Set (Fin n → ℝ)) := by
        rw [← hδK, mul_assoc]
        exact hr1
      have hfin1 : volume ((euclidBall x r : Set (Fin n → ℝ)) ∩ S) ≠ ⊤ :=
        ne_top_of_le_ne_top hBfin (measure_mono Set.inter_subset_left)
      have hfin2 : volume ((euclidBall x r : Set (Fin n → ℝ)) \ S) ≠ ⊤ :=
        ne_top_of_le_ne_top hBfin (measure_mono Set.sdiff_subset)
      have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) h1
      rw [ENNReal.toReal_add hfin1 hfin2] at h1'
      have h2' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h2'
      simp only [measureReal_def]
      linarith
    have ht : ∀ᵐ y ∂(volume.restrict ((euclidBall x r : Set (Fin n → ℝ)) ∩ S)),
        c - A r ≤ max (v y - A r) 0 := by
      filter_upwards [ae_restrict_of_ae hSc,
        ae_restrict_mem ((euclidBall x r).isOpen.measurableSet.inter hS)] with y hy1 hy2
      exact le_trans (by linarith [hy1 hy2.2]) (le_max_left _ _)
    have hI := UT4_mul_measureReal_le_setIntegral hBfin hint
      (Eventually.of_forall fun y => le_max_right _ _) ht
    have hlow : (c - A r) / 2 ≤
        ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), max (v y - A r) 0 := by
      rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hBpos]
      nlinarith [hhalf, hI, (show 0 < c - A r by linarith)]
    calc (c - A r) / 2 ≤ _ := hlow
      _ ≤ C * m' := hmean
      _ ≤ C * (ℓ.toReal - A r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hlim1 : Tendsto (fun r => (c - A r) / 2) (𝓝[>] 0) (𝓝 ((c - ℓ.toReal) / 2)) :=
    (tendsto_const_nhds.sub hA).div_const 2
  have hlim2 : Tendsto (fun r => C * (ℓ.toReal - A r)) (𝓝[>] 0)
      (𝓝 (C * (ℓ.toReal - ℓ.toReal))) :=
    (tendsto_const_nhds.sub hA).const_mul C
  have hfin := le_of_tendsto_of_tendsto hlim1 hlim2 hev
  rw [sub_self, mul_zero] at hfin
  linarith

/-- A weak supersolution `v`, a.e.-measurable on `Q`, lies a.e. on `Q` below its essential lower
envelope: for each rational `q`, a.e. point of `{v > q}` is a density point of a measurable
version of it, where `UT4_le_envelope_at` applies. -/
theorem UT4_le_envelope_ae {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : IsSupersolution Q p b v G)
    (hvm : AEMeasurable v (volume.restrict (Q : Set (Fin n → ℝ)))) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ((v x : ℝ) : EReal) ≤
      ⨆ r : {r : ℝ // 0 < r}, essInf (fun y => (v y : EReal))
        (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)) := by
  have hQm : MeasurableSet (Q : Set (Fin n → ℝ)) := Q.isOpen.measurableSet
  have heq : ∀ᵐ y ∂volume, y ∈ (Q : Set (Fin n → ℝ)) → v y = hvm.mk v y :=
    (ae_restrict_iff' hQm).1 hvm.ae_eq_mk
  have key : ∀ q : ℚ, ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), (q : ℝ) < v x →
      (((q : ℝ) : ℝ) : EReal) ≤ ⨆ r : {r : ℝ // 0 < r}, essInf (fun y => (v y : EReal))
        (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)) := by
    intro q
    have hS : MeasurableSet ((Q : Set (Fin n → ℝ)) ∩ {y | (q : ℝ) < hvm.mk v y}) :=
      hQm.inter (measurableSet_lt measurable_const hvm.measurable_mk)
    have hSc : ∀ᵐ y ∂volume, y ∈ (Q : Set (Fin n → ℝ)) ∩ {y | (q : ℝ) < hvm.mk v y} →
        (q : ℝ) ≤ v y := by
      filter_upwards [heq] with y hy hyS
      rw [hy hyS.1]
      exact hyS.2.le
    rw [ae_restrict_iff' hQm]
    filter_upwards [UT4_ae_density_euclidBall hS, heq] with x hx1 hx2 hxQ hqx
    have hxS : x ∈ (Q : Set (Fin n → ℝ)) ∩ {y | (q : ℝ) < hvm.mk v y} := by
      refine ⟨hxQ, ?_⟩
      change (q : ℝ) < hvm.mk v x
      rw [← hx2 hxQ]
      exact hqx
    exact UT4_le_envelope_at hp hνΛ hb hv hxQ hS hSc (hx1 hxS)
  filter_upwards [ae_all_iff.2 key] with x hx
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
  exact absurd (hx q (EReal.coe_lt_coe_iff.1 hq2)) (not_le.2 hq1)

/-- **Step 2.** For an a.e.-measurable `z`, finite a.e. on `Q`, whose real caps are weak
supersolutions, the essential lower envelope equals `z` a.e. on `Q`. -/
theorem UT4_envelope_ae_eq {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {z : (Fin n → ℝ) → EReal}
    (hz : AEMeasurable z (volume.restrict (Q : Set (Fin n → ℝ))))
    (hzfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), z x ≠ ⊥ ∧ z x ≠ ⊤)
    (hcaps : ∀ k : ℝ, 0 < k → ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (z x) (k : EReal)).toReal) G) :
    (fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))
        =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z := by
  refine UT4_ae_eq_envelope hzfin fun k => ?_
  obtain ⟨G, hG⟩ := hcaps ((k + 1 : ℕ) : ℝ) (by positivity)
  exact UT4_le_envelope_ae hp hνΛ hb hG (hz.min aemeasurable_const).ereal_toReal

/-- The envelope of an a.e. bound is a pointwise bound: if `h` is continuous on an open `D` and
`h ≤ z` a.e. on `D`, then `h ≤ u` at every point of `D`, where `u` is the essential lower
envelope of `z` on any open `Q`. -/
theorem UT4_le_envelope_of_ae_le {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ}
    (hc : ContinuousOn h (D : Set (Fin n → ℝ))) {z : (Fin n → ℝ) → EReal}
    (hhz : ∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), (h y : EReal) ≤ z y) :
    ∀ y ∈ (D : Set (Fin n → ℝ)), (h y : EReal) ≤ ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y r.val)) := by
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
  have hq2' : (q : ℝ) < h y := EReal.coe_lt_coe_iff.1 hq2
  have hnhds : {w | w ∈ (D : Set (Fin n → ℝ)) ∧ (q : ℝ) < h w} ∈ 𝓝 y :=
    Filter.inter_mem (D.isOpen.mem_nhds hy)
      ((hc.continuousAt (D.isOpen.mem_nhds hy)).eventually (lt_mem_nhds hq2'))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hsub : (Q : Set (Fin n → ℝ)) ∩ euclidBall y ρ ⊆ (D : Set (Fin n → ℝ)) :=
    fun w hw => (hball (PLaplace.euclidBall_subset_ball y ρ hw.2)).1
  have hmeas : MeasurableSet ((Q : Set (Fin n → ℝ)) ∩ euclidBall y ρ) :=
    (Q.isOpen.inter (euclidBall y ρ).isOpen).measurableSet
  have hle : (((q : ℝ) : ℝ) : EReal) ≤
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y ρ)) := by
    refine le_essInf_of_ae_le _ ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hhz, ae_restrict_mem hmeas]
      with w hw1 hw2
    have hw3 : (q : ℝ) < h w := (hball (PLaplace.euclidBall_subset_ball y ρ hw2.2)).2
    exact (EReal.coe_le_coe_iff.2 hw3.le).trans hw1
  have hu := le_iSup (fun s : {r : ℝ // 0 < r} =>
    essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y s.val))) ⟨ρ, hρ⟩
  exact absurd (hle.trans hu) (not_le.2 hq1)

/-- The contact set of the comparison argument is compact and lies in `D`: for `u` lower
semicontinuous on `closure D` and `h` continuous there, with `h < k` on `closure D` and `h ≤ u`
on `∂D`, the set `K = {y ∈ closure D | min(u y, k) ≤ h y - ε}` (`ε > 0`) is compact and `K ⊆ D`. -/
theorem UT4_contact_compact {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ)))) {u : (Fin n → ℝ) → EReal}
    (hu : LowerSemicontinuousOn u (closure (D : Set (Fin n → ℝ)))) {h : (Fin n → ℝ) → ℝ}
    (hh : ContinuousOn h (closure (D : Set (Fin n → ℝ)))) {k ε : ℝ} (hε : 0 < ε)
    (hk : ∀ y ∈ closure (D : Set (Fin n → ℝ)), h y < k)
    (hbd : ∀ y ∈ frontier (D : Set (Fin n → ℝ)), (h y : EReal) ≤ u y) :
    IsCompact {y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
        min (u y) (k : EReal) ≤ ((h y - ε : ℝ) : EReal)} ∧
      {y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
        min (u y) (k : EReal) ≤ ((h y - ε : ℝ) : EReal)} ⊆ (D : Set (Fin n → ℝ)) := by
  have hmin : LowerSemicontinuousOn (fun y => min (u y) (k : EReal))
      (closure (D : Set (Fin n → ℝ))) := hu.inf lowerSemicontinuousOn_const
  have hclosed : IsClosed {y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
      min (u y) (k : EReal) ≤ ((h y - ε : ℝ) : EReal)} := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hyD : y ∈ closure (D : Set (Fin n → ℝ)) := by
      have := closure_mono (fun w (hw : w ∈ {y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
        min (u y) (k : EReal) ≤ ((h y - ε : ℝ) : EReal)}) => hw.1) hy
      rwa [closure_closure] at this
    refine ⟨hyD, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have ht1' : h y - ε < t := EReal.coe_lt_coe_iff.1 ht1
    have hev1 : ∀ᶠ w in 𝓝[closure (D : Set (Fin n → ℝ))] y, (t : EReal) < min (u w) (k : EReal) :=
      hmin y hyD t ht2
    have hev2 : ∀ᶠ w in 𝓝[closure (D : Set (Fin n → ℝ))] y, h w < t + ε :=
      (hh y hyD).eventually (gt_mem_nhds (by linarith))
    have hne := mem_closure_iff_nhdsWithin_neBot.1 hy
    have hle : 𝓝[{y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
        min (u y) (k : EReal) ≤ ((h y - ε : ℝ) : EReal)}] y ≤
        𝓝[closure (D : Set (Fin n → ℝ))] y := nhdsWithin_mono _ fun w hw => hw.1
    have hev : ∀ᶠ w in 𝓝[{y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
        min (u y) (k : EReal) ≤ ((h y - ε : ℝ) : EReal)}] y,
        (t : EReal) < min (u w) (k : EReal) ∧ h w < t + ε := hle (hev1.and hev2)
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := (hev.and self_mem_nhdsWithin).exists
    have h4 : (t : EReal) < ((h w - ε : ℝ) : EReal) := hw1.trans_le hw3.2
    have h5 : t < h w - ε := EReal.coe_lt_coe_iff.1 h4
    linarith
  have hsub : {y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
      min (u y) (k : EReal) ≤ ((h y - ε : ℝ) : EReal)} ⊆ (D : Set (Fin n → ℝ)) := by
    rintro y ⟨hy1, hy2⟩
    by_contra hyD
    have hyf : y ∈ frontier (D : Set (Fin n → ℝ)) := by
      rw [frontier, D.isOpen.interior_eq]
      exact ⟨hy1, hyD⟩
    have h1 : (h y : EReal) ≤ min (u y) (k : EReal) :=
      le_min (hbd y hyf) (EReal.coe_le_coe_iff.2 (hk y hy1).le)
    have h2 := EReal.coe_le_coe_iff.1 (h1.trans hy2)
    linarith
  exact ⟨hDc.of_isClosed_subset hclosed fun y hy => hy.1, hsub⟩

/-- The limit `ε → 0` of the comparison: if `h ≤ min(z, k) + 1/(j+1)` a.e. on `D` for every `j`
and `z ≠ ⊥` a.e. on `D`, then `h ≤ z` a.e. on `D`. -/
theorem UT4_ae_le_of_forall_eps {n : ℕ} {D : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {z : (Fin n → ℝ) → EReal} {k : ℝ} (hzfin : ∀ᵐ y ∂(volume.restrict D), z y ≠ ⊥)
    (hε : ∀ j : ℕ, ∀ᵐ y ∂(volume.restrict D),
      h y ≤ (min (z y) (k : EReal)).toReal + 1 / ((j : ℝ) + 1)) :
    ∀ᵐ y ∂(volume.restrict D), (h y : EReal) ≤ z y := by
  filter_upwards [hzfin, ae_all_iff.2 hε] with y hy1 hy2
  have hle : h y ≤ (min (z y) (k : EReal)).toReal := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    linarith [hy2 j]
  have hne1 : min (z y) (k : EReal) ≠ ⊥ :=
    (lt_min (bot_lt_iff_ne_bot.2 hy1) (EReal.bot_lt_coe k)).ne'
  have hne2 : min (z y) (k : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top k) (min_le_right _ _)
  calc (h y : EReal) ≤ (((min (z y) (k : EReal)).toReal : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 hle
    _ = min (z y) (k : EReal) := EReal.coe_toReal hne2 hne1
    _ ≤ z y := min_le_left _ _

/-- The field guard of `IsSuperharmonic` (its first conjunct). -/
theorem UT4_fieldGuard {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η)) :
    ∃ ν Λ : ℝ, 0 < ν ∧ 0 < Λ ∧ StructureOn Q p ν Λ b ∧
      (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
        ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η)) :=
  ⟨ν, Λ, hνΛ.1, hνΛ.1.trans_le hνΛ.2, hb, hm⟩

/-- If `u = z` a.e. on the open `Q` and `z` is finite a.e. on `Q`, then every connected component
of `Q` contains a point where `u` is finite (a component of an open set is open, so it has positive
measure). -/
theorem UT4_exists_finite_in_component {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    {u z : (Fin n → ℝ) → EReal} (huz : u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z)
    (hzfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), z x ≠ ⊥ ∧ z x ≠ ⊤) :
    ∀ x ∈ (Q : Set (Fin n → ℝ)),
      ∃ y ∈ connectedComponentIn (Q : Set (Fin n → ℝ)) x, u y ≠ ⊥ ∧ u y ≠ ⊤ := by
  intro x hx
  have hCo : IsOpen (connectedComponentIn (Q : Set (Fin n → ℝ)) x) :=
    Q.isOpen.connectedComponentIn
  have hCQ : connectedComponentIn (Q : Set (Fin n → ℝ)) x ⊆ (Q : Set (Fin n → ℝ)) :=
    connectedComponentIn_subset _ _
  have hpos : 0 < volume (connectedComponentIn (Q : Set (Fin n → ℝ)) x) :=
    hCo.measure_pos volume ⟨x, mem_connectedComponentIn hx⟩
  have h1 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), u y ≠ ⊥ ∧ u y ≠ ⊤ := by
    filter_upwards [huz, hzfin] with y hy hy'
    rw [hy]
    exact hy'
  have h2 := ae_restrict_of_ae_restrict_of_subset hCQ h1
  have hne : volume.restrict (connectedComponentIn (Q : Set (Fin n → ℝ)) x) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact hpos.ne'
  have : (ae (volume.restrict (connectedComponentIn (Q : Set (Fin n → ℝ)) x))).NeBot :=
    ae_neBot.2 hne
  obtain ⟨y, hy, hyC⟩ := (h2.and (ae_restrict_mem hCo.measurableSet)).exists
  exact ⟨y, hyC, hy⟩

/-- Every superharmonic `w` with `w = z` a.e. on `Q` equals the essential lower envelope of `z`
at every point of `Q`: `w` equals its own envelope (the essential lower envelope theorem), and
envelopes of a.e.-equal functions
coincide. -/
theorem UT4_eqOn_envelope_of_ae_eq {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {z w : (Fin n → ℝ) → EReal} (hw : IsSuperharmonic Q p b w)
    (hwz : w =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z) :
    Set.EqOn w (fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))
      (Q : Set (Fin n → ℝ)) := by
  intro x hx
  rw [eq_lowerRep_of_bSuper hp hνΛ hb hm hw hx]
  refine iSup_congr fun r => essInf_congr_ae ?_
  exact ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hwz

/-- The conclusion of `lowerRep_of_upperCaps` from the three inputs still to be proved for the
envelope `u` of `z`: `u = z` a.e. on `Q`, `u ≠ ⊥` on `Q`, and the comparison principle. -/
theorem UT4_of_parts {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {z : (Fin n → ℝ) → EReal}
    (hzfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), z x ≠ ⊥ ∧ z x ≠ ⊤)
    (hae : (fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))
        =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z)
    (hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), (⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ≠ ⊥)
    (hcomp : ∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      ∀ h : (Fin n → ℝ) → ℝ, ContinuousOn h (closure (D : Set (Fin n → ℝ))) →
        (∃ H : (Fin n → ℝ) → (Fin n → ℝ),
          IsSubsolution D p b h H ∧ IsSupersolution D p b h H) →
        (∀ y ∈ frontier (D : Set (Fin n → ℝ)), (h y : EReal) ≤ ⨆ r : {r : ℝ // 0 < r},
          essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y r.val))) →
        ∀ y ∈ (D : Set (Fin n → ℝ)), (h y : EReal) ≤ ⨆ r : {r : ℝ // 0 < r},
          essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y r.val))) :
    let u : (Fin n → ℝ) → EReal := fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))
    u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z ∧ IsSuperharmonic Q p b u ∧
      ∀ w : (Fin n → ℝ) → EReal, IsSuperharmonic Q p b w →
        w =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z → Set.EqOn w u (Q : Set (Fin n → ℝ)) := by
  intro u
  refine ⟨hae, ⟨UT4_fieldGuard hνΛ hb hm, by linarith [hp.1], hbot,
    (UT4_lowerSemicontinuous_envelope Q z).lowerSemicontinuousOn _,
    UT4_exists_finite_in_component Q hae hzfin, hcomp⟩, ?_⟩
  intro w hw hwz
  exact UT4_eqOn_envelope_of_ae_eq hp hνΛ hb hm hw hwz

section UT4Ports

open Metric
open scoped Convolution ENNReal NNReal

end UT4Ports

/-- **The comparison core.** Let `D` have compact closure in `Q` and let `h`, continuous on
`closure D`, be a weak subsolution in `D` with `h ≤ u` on `∂D`, where `u` is the essential lower
envelope of `z`. Then `h ≤ z` a.e. in `D`. Take `k > max h` and the supersolution `v = min(z, k)`;
off the compact contact set `{min(u, k) ≤ h - ε} ⊆ D` we have `h - ε < min(u, k) ≤ v` a.e., so
`PLaplace.le_of_comparison_eps` gives `h ≤ v + ε` a.e. in `D`, and `ε → 0`. -/
theorem UT4_comparison_ae {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {z : (Fin n → ℝ) → EReal}
    (hzfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), z x ≠ ⊥ ∧ z x ≠ ⊤)
    (hcaps : ∀ k : ℝ, 0 < k → ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (z x) (k : EReal)).toReal) G)
    {D : TopologicalSpace.Opens (Fin n → ℝ)} (hDc : IsCompact (closure (D : Set (Fin n → ℝ))))
    (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    {h : (Fin n → ℝ) → ℝ} (hh : ContinuousOn h (closure (D : Set (Fin n → ℝ))))
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hsub : IsSubsolution D p b h H)
    (hbd : ∀ y ∈ frontier (D : Set (Fin n → ℝ)), (h y : EReal) ≤ ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y r.val))) :
    ∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), (h y : EReal) ≤ z y := by
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith [hp.1, hp.2]
    exact_mod_cast this
  have hDQ' : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hDQ
  obtain ⟨M, hM⟩ := hDc.bddAbove_image hh
  have hk0 : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  have hhk : ∀ y ∈ closure (D : Set (Fin n → ℝ)), h y < max M 0 + 1 := fun y hy => by
    have h1 : h y ≤ M := hM ⟨y, hy, rfl⟩
    linarith [le_max_left M 0]
  obtain ⟨G, hG⟩ := hcaps (max M 0 + 1) hk0
  have hzD : ∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), z y ≠ ⊥ ∧ z y ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hDQ' hzfin
  have huz := ae_restrict_of_ae_restrict_of_subset hDQ' (UT4_envelope_le_ae Q z)
  refine UT4_ae_le_of_forall_eps (k := max M 0 + 1) (hzD.mono fun y hy => hy.1) fun j => ?_
  have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  obtain ⟨hKc, hKD⟩ := UT4_contact_compact hDc
    ((UT4_lowerSemicontinuous_envelope Q z).lowerSemicontinuousOn _) hh hε hhk hbd
  have hoff : ∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))),
      y ∉ {y | y ∈ closure (D : Set (Fin n → ℝ)) ∧
        min (⨆ r : {r : ℝ // 0 < r},
          essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y r.val)))
          ((max M 0 + 1 : ℝ) : EReal) ≤ ((h y - 1 / ((j : ℝ) + 1) : ℝ) : EReal)} →
      h y - 1 / ((j : ℝ) + 1) ≤ (min (z y) ((max M 0 + 1 : ℝ) : EReal)).toReal := by
    filter_upwards [hzD, huz, ae_restrict_mem D.isOpen.measurableSet] with y hy hyu hyD hyK
    have hlt : ((h y - 1 / ((j : ℝ) + 1) : ℝ) : EReal) <
        min (⨆ r : {r : ℝ // 0 < r},
          essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall y r.val)))
          ((max M 0 + 1 : ℝ) : EReal) :=
      not_le.1 fun hle => hyK ⟨subset_closure hyD, hle⟩
    have hne1 : min (z y) ((max M 0 + 1 : ℝ) : EReal) ≠ ⊥ :=
      (lt_min (bot_lt_iff_ne_bot.2 hy.1) (EReal.bot_lt_coe _)).ne'
    have hne2 : min (z y) ((max M 0 + 1 : ℝ) : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (min_le_right _ _)
    have h3 : ((h y - 1 / ((j : ℝ) + 1) : ℝ) : EReal) <
        (((min (z y) ((max M 0 + 1 : ℝ) : EReal)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hne2 hne1]
      exact hlt.trans_le (min_le_min_right _ hyu)
    exact (EReal.coe_lt_coe_iff.1 h3).le
  exact PLaplace.le_of_comparison_eps hn (hνΛ.1.le.trans hνΛ.2) (PLaplace.structureOn_mono hb hDQ')
    (ae_restrict_of_ae_restrict_of_subset hDQ' hm) hsub (UT4_isSupersolution_mono hDQ' hG)
    hKc hKD hoff

/-- For `2 < p < n`, `0 < ν ≤ Λ`, a structural strictly monotone field on the open `Q`, and an
a.e.-measurable `z : ℝⁿ → EReal`, finite a.e. on `Q`, whose real caps `min(z, k)` are weak
supersolutions for every `k > 0`, the essential lower envelope `u` of `z` equals `z` a.e. on `Q`,
is superharmonic, and every superharmonic function a.e. equal to `z` on `Q` equals `u` at every
point of `Q`. -/
theorem lowerRep_of_upperCaps {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {z : (Fin n → ℝ) → EReal}
    (hz : AEMeasurable z (volume.restrict (Q : Set (Fin n → ℝ))))
    (hzfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), z x ≠ ⊥ ∧ z x ≠ ⊤)
    (hcaps : ∀ k : ℝ, 0 < k → ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (z x) (k : EReal)).toReal) G) :
    let u : (Fin n → ℝ) → EReal := fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf z (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val))
    u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z ∧ IsSuperharmonic Q p b u ∧
      ∀ w : (Fin n → ℝ) → EReal, IsSuperharmonic Q p b w →
        w =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] z → Set.EqOn w u (Q : Set (Fin n → ℝ)) := by
  exact UT4_of_parts hp hνΛ hb hm hzfin
    (UT4_envelope_ae_eq hp hνΛ hb hz hzfin hcaps)
    (UT4_envelope_ne_bot hp hνΛ hb hzfin hcaps)
    (fun D hDc hDQ h hh hsol hbd => UT4_le_envelope_of_ae_le (hh.mono subset_closure)
      (UT4_comparison_ae hp hνΛ hb hm hzfin hcaps hDc hDQ hh hsol.choose_spec.1 hbd))

end PLaplace.Positive

end
