/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Box
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import LeanPool.SolaUnique.Library.Common.Sobolev.CoordinateBoxes
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests

/-!
# ACL on compactly contained boxes

A local `W^{1,r}` jet `(u, G)` on an open set `Ω ⊆ ℝⁿ` is the same as local `Lʳ` bounds on `u`
and `G` together with an ACL representative of `u` with partials `G` on every open coordinate box
`B` with `closure B ⊆ Ω` (`locJet_iff_acl_on_boxes`); the global version keeps the global `Lʳ`
bounds on `Ω` (`jet_iff_acl_on_boxes`).

* Forward. Restrict the weak gradient identity from `Ω` to a box `B` (`W4b_weak_mono`: the test
  integrands vanish off the box) and apply the one-box criterion `locJet_box_iff_acl`.
* Converse. On each box `B` with `closure B ⊆ Ω` the one-box criterion gives the weak gradient
  identity for tests supported in `B` (`W4b_box_identity`). A smooth partition of unity on
  `tsupport φ` subordinate to such boxes (`SmoothPartitionOfUnity.exists_isSubordinate`) writes a
  test `φ` on `Ω` as a finite sum of tests supported in boxes (`W4b_decomp`), and the identity is
  additive in the test (`W4b_identity_add`).
-/

public section

open MeasureTheory

namespace PLaplace

section W4bHelpers

open Set Filter Topology
open scoped ContDiff Manifold

variable {n : ℕ}

/-- Local `Lʳ` bounds on an open set restrict to an open subset. -/
theorem W4b_memLpLoc_mono {F : Type*} [NormedAddCommGroup F]
    {U Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → F}
    (hf : MemLpLoc Ω r hr f) (hUΩ : (U : Set (Fin n → ℝ)) ⊆ Ω) : MemLpLoc U r hr f :=
  fun V hV hVU => hf V hV (hVU.trans hUΩ)

/-- Global `Lʳ` bounds on an open set give local ones. -/
theorem W4b_memLpLoc_of_memLp {F : Type*} [NormedAddCommGroup F]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → F}
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    MemLpLoc Ω r hr f :=
  fun _ _ hVΩ => hf.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)

/-- Local `Lʳ` bounds on an open set give local integrability there. -/
theorem W4b_locInt {F : Type*} [NormedAddCommGroup F] {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → F} (hf : MemLpLoc Ω r hr f) :
    LocallyIntegrableOn f Ω volume := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let V : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x (ε / 2), Metric.isOpen_ball⟩
  have hcl : closure (V : Set (Fin n → ℝ)) ⊆ Metric.closedBall x (ε / 2) :=
    Metric.closure_ball_subset_closedBall
  have hc : IsCompact (closure (V : Set (Fin n → ℝ))) :=
    (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure hcl
  have hs : closure (V : Set (Fin n → ℝ)) ⊆ Ω :=
    hcl.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  have hmem := hf V hc hs
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by linarith)),
    hmem.integrable (ENNReal.one_le_ofReal.2 hr)⟩

/-- A locally integrable function on `Ω` times a continuous function with compact support in `Ω`
is integrable. -/
theorem W4b_integrable {Ω : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ω) : Integrable (fun x => f x * g x) :=
  (W1_integrableOn_mul hf hg hgc hgs).integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hgs h))]

theorem W4b_integrable_d {Ω : Set (Fin n → ℝ)} {f ψ : (Fin n → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) (i : Fin n) :
    Integrable (fun x => f x * fderiv ℝ ψ x (Pi.single i 1)) :=
  W4b_integrable hf ((hd.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)

theorem W4b_setIntegral_d {U : Set (Fin n → ℝ)} {g φ : (Fin n → ℝ) → ℝ} (hs : tsupport φ ⊆ U)
    (i : Fin n) :
    ∫ x in U, g x * fderiv ℝ φ x (Pi.single i 1) = ∫ x, g x * fderiv ℝ φ x (Pi.single i 1) :=
  setIntegral_mul_eq_integral_of_tsupport_subset ((tsupport_fderiv_apply_subset ℝ _).trans hs)

/-- A weak gradient on `Ω` is a weak gradient on every open subset. -/
theorem W4b_weak_mono {U Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hw : HasWeakGradient Ω u G)
    (hUΩ : (U : Set (Fin n → ℝ)) ⊆ Ω) : HasWeakGradient U u G := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := hw i φ hφ hc (hs.trans hUΩ)
  refine ⟨h1.mono_measure (Measure.restrict_mono hUΩ le_rfl),
    h2.mono_measure (Measure.restrict_mono hUΩ le_rfl), ?_⟩
  rw [W4b_setIntegral_d hs, setIntegral_mul_eq_integral_of_tsupport_subset hs]
  rwa [W4b_setIntegral_d (hs.trans hUΩ), setIntegral_mul_eq_integral_of_tsupport_subset
      (hs.trans hUΩ)] at h3

/-- The weak gradient identity, as integrals over the whole space. -/
theorem W4b_global_of_weak {U : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hw : HasWeakGradient U u G) (i : Fin n)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G x i * φ x := by
  obtain ⟨-, -, h⟩ := hw i φ hφ hc hs
  rwa [W4b_setIntegral_d hs, setIntegral_mul_eq_integral_of_tsupport_subset hs] at h

/-- Locally integrable data with the identity over the whole space for every test in `Ω` give a
weak gradient on `Ω`. -/
theorem W4b_weak_of_global {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : LocallyIntegrableOn u Ω volume)
    (hG : ∀ i, LocallyIntegrableOn (fun x => G x i) Ω volume)
    (h : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G x i * φ x) :
    HasWeakGradient Ω u G := by
  intro i φ hφ hc hs
  refine ⟨(W1_integrableOn_mul hu ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)),
    W1_integrableOn_mul (hG i) hφ.continuous hc hs, ?_⟩
  rw [W4b_setIntegral_d hs, setIntegral_mul_eq_integral_of_tsupport_subset hs]
  exact h i φ hφ hc hs

/-- The identity is additive in the test. -/
theorem W4b_identity_add {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {i : Fin n} (hu : LocallyIntegrableOn u Ω volume)
    (hG : LocallyIntegrableOn (fun x => G x i) Ω volume) {ψ₁ ψ₂ : (Fin n → ℝ) → ℝ}
    (h1d : ContDiff ℝ ∞ ψ₁) (h1c : HasCompactSupport ψ₁) (h1s : tsupport ψ₁ ⊆ Ω)
    (h2d : ContDiff ℝ ∞ ψ₂) (h2c : HasCompactSupport ψ₂) (h2s : tsupport ψ₂ ⊆ Ω)
    (h1 : ∫ x, u x * fderiv ℝ ψ₁ x (Pi.single i 1) = -∫ x, G x i * ψ₁ x)
    (h2 : ∫ x, u x * fderiv ℝ ψ₂ x (Pi.single i 1) = -∫ x, G x i * ψ₂ x) :
    ∫ x, u x * fderiv ℝ (ψ₁ + ψ₂) x (Pi.single i 1) = -∫ x, G x i * (ψ₁ + ψ₂) x := by
  have hfd : ∀ x, fderiv ℝ (ψ₁ + ψ₂) x (Pi.single i 1) =
      fderiv ℝ ψ₁ x (Pi.single i 1) + fderiv ℝ ψ₂ x (Pi.single i 1) := fun x => by
    rw [fderiv_add (h1d.differentiable (by simp) x) (h2d.differentiable (by simp) x)]
    rfl
  simp only [hfd, Pi.add_apply, mul_add]
  rw [integral_add (W4b_integrable_d hu h1d h1c h1s i) (W4b_integrable_d hu h2d h2c h2s i),
    integral_add (W4b_integrable hG h1d.continuous h1c h1s)
      (W4b_integrable hG h2d.continuous h2c h2s), h1, h2, neg_add]

/-- A test on `Ω` is a finite sum of tests supported in boxes compactly contained in `Ω`. -/
theorem W4b_decomp {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∃ (F : Finset Ω) (ψ : Ω → (Fin n → ℝ) → ℝ), φ = ∑ j ∈ F, ψ j ∧
      ∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧
        ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ closure (openBox a b : Set (Fin n → ℝ)) ⊆ Ω ∧
          tsupport (ψ j) ⊆ openBox a b := by
  classical
  choose A B hAB hcl hmem using fun x : Ω => exists_openBox_closure_subset x.property
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin n → ℝ)
    (isClosed_tsupport φ) (fun x : Ω => (openBox (A x) (B x) : Set (Fin n → ℝ)))
    (fun x => (openBox (A x) (B x)).isOpen)
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hs hy⟩, hmem _⟩)
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hc.isCompact
  refine ⟨hfin.toFinset, fun j x => ρ j x * φ x, ?_, fun j => ?_⟩
  · funext x
    simp only [Finset.sum_apply]
    by_cases hx : x ∈ tsupport φ
    · have hsupp : Function.support (fun j => ρ j x) ⊆ (hfin.toFinset : Set Ω) := by
        intro j hj
        simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
        exact ⟨x, hj, hx⟩
      have h1 : ∑ᶠ j, ρ j x = ∑ j ∈ hfin.toFinset, ρ j x :=
        finsum_eq_sum_of_support_subset _ hsupp
      rw [← Finset.sum_mul, ← h1, ρ.sum_eq_one hx, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · refine ⟨(contMDiff_iff_contDiff.1 (ρ j).contMDiff).mul hφ,
      HasCompactSupport.mul_left (f := ⇑(ρ j)) hc, A j, B j, hAB j, hcl j, ?_⟩
    exact tsupport_mul_subset_left.trans (hρ j)

/-- On a box compactly contained in `Ω`, the one-box criterion gives the identity for tests
supported in the box. -/
theorem W4b_box_identity (hn : 1 ≤ n) {r : ℝ} (hr : 1 ≤ r)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemLpLoc Ω r hr u) (hG : MemLpLoc Ω r hr G)
    (hacl : HasACLRepsOnBoxes Ω u G) {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hcl : closure (openBox a b : Set (Fin n → ℝ)) ⊆ Ω) (i : Fin n) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openBox a b) :
    ∫ x, u x * fderiv ℝ ψ x (Pi.single i 1) = -∫ x, G x i * ψ x := by
  have hB : (openBox a b : Set (Fin n → ℝ)) ⊆ Ω := subset_closure.trans hcl
  obtain ⟨v, hvu, hv⟩ := hacl a b hab hcl
  have hw := ((locJet_box_iff_acl hn r hr a b hab u G).2
    ⟨W4b_memLpLoc_mono hu hB, W4b_memLpLoc_mono hG hB, v, hvu, hv⟩).2.2
  exact W4b_global_of_weak hw i hψ hc hs

/-- The converse half: ACL representatives on all compactly contained boxes with `Lʳ_loc` data
give a weak gradient on `Ω`. -/
theorem W4b_weak_of_boxes (hn : 1 ≤ n) {r : ℝ} {hr : 1 ≤ r}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemLpLoc Ω r hr u) (hG : MemLpLoc Ω r hr G)
    (hacl : HasACLRepsOnBoxes Ω u G) : HasWeakGradient Ω u G := by
  have hul := W4b_locInt hu
  have hGl : ∀ i, LocallyIntegrableOn (fun x => G x i) Ω volume :=
    fun i => W4b_locInt (W4_memLpLoc_eval hG i)
  refine W4b_weak_of_global hul hGl fun i φ hφ hc hs => ?_
  obtain ⟨F, ψ, hsum, hψ⟩ := W4b_decomp hφ hc hs
  rw [hsum]
  refine (Finset.sum_induction ψ (fun ψ' => ContDiff ℝ ∞ ψ' ∧ HasCompactSupport ψ' ∧
      tsupport ψ' ⊆ (Ω : Set (Fin n → ℝ)) ∧
      ∫ x, u x * fderiv ℝ ψ' x (Pi.single i 1) = -∫ x, G x i * ψ' x) ?_ ?_ ?_).2.2.2
  · rintro ψ₁ ψ₂ ⟨h1d, h1c, h1s, h1⟩ ⟨h2d, h2c, h2s, h2⟩
    exact ⟨h1d.add h2d, h1c.add h2c, (tsupport_add _ _).trans (Set.union_subset h1s h2s),
      W4b_identity_add hul (hGl i) h1d h1c h1s h2d h2c h2s h1 h2⟩
  · exact ⟨contDiff_const, HasCompactSupport.zero, by simp, by simp⟩
  · intro j _
    obtain ⟨hd, hc', a, b, hab, hcl, hsj⟩ := hψ j
    exact ⟨hd, hc', hsj.trans (subset_closure.trans hcl),
      W4b_box_identity hn hr hu hG hacl hab hcl i hd hc' hsj⟩

end W4bHelpers

/-- ACL on every compactly contained box of an open set, local version. -/
theorem locJet_iff_acl_on_boxes {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 1 ≤ r)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) :
    MemSobolevLoc Ω r hr u G ↔
      MemLpLoc Ω r hr u ∧ MemLpLoc Ω r hr G ∧ HasACLRepsOnBoxes Ω u G := by
  constructor
  · rintro ⟨hu, hG, hw⟩
    refine ⟨hu, hG, fun a b hab hcl => ?_⟩
    have hB : (openBox a b : Set (Fin n → ℝ)) ⊆ Ω := subset_closure.trans hcl
    exact ((locJet_box_iff_acl hn r hr a b hab u G).1
      ⟨W4b_memLpLoc_mono hu hB, W4b_memLpLoc_mono hG hB, W4b_weak_mono hw hB⟩).2.2
  · rintro ⟨hu, hG, hacl⟩
    exact ⟨hu, hG, W4b_weak_of_boxes hn hu hG hacl⟩

/-- ACL on every compactly contained box of an open set, global version. -/
theorem jet_iff_acl_on_boxes {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 1 ≤ r)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) :
    MemSobolev Ω r hr u G ↔
      MemLp u (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        MemLp G (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        HasACLRepsOnBoxes Ω u G := by
  constructor
  · rintro ⟨hu, hG, hw⟩
    exact ⟨hu, hG, ((locJet_iff_acl_on_boxes hn r hr Ω u G).1
      ⟨W4b_memLpLoc_of_memLp hu, W4b_memLpLoc_of_memLp hG, hw⟩).2.2⟩
  · rintro ⟨hu, hG, hacl⟩
    exact ⟨hu, hG, ((locJet_iff_acl_on_boxes hn r hr Ω u G).2
      ⟨W4b_memLpLoc_of_memLp hu, W4b_memLpLoc_of_memLp hG, hacl⟩).2.2⟩

end PLaplace

end
