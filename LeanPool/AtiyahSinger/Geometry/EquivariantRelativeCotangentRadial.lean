/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.InvariantCotangentMetric
public import LeanPool.AtiyahSinger.Topology.EquivariantBundlePullback
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTriple

import all LeanPool.AtiyahSinger.Topology.RealBundleRadial
import LeanPool.AtiyahSinger.Geometry.CotangentMetricCompact

/-!
# Relative equivariant radial normalization inside a compact base window

Public module ID: M1201.

A specified equivariant boundary that is already a base bundle isomorphism
outside a compact window is normalized along positive real rays. Its control is
only the zero section over that same window, and its exterior base isomorphism
is preserved exactly. One invariant disk over the window controls the full
homotopy. This is the relative equivariant form of SG III.13, Lemma 13.3.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff

private theorem radial_interpolation_bounds (t : unitInterval) {radius length : ℝ}
    (hradius : 0 < radius) (hlength : radius < length) :
    let scale := (1 - (t : ℝ)) + (t : ℝ) * radius / length
    0 < scale ∧ radius ≤ scale * length := by
  dsimp only
  have hp := hradius.trans hlength
  constructor
  · by_cases ht : (t : ℝ) = 1
    · simpa only [ht, sub_self, one_mul, zero_add] using div_pos hradius hp
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht))
        (div_nonneg (mul_nonneg t.property.1 hradius.le) hp.le)
  · rw [add_mul, div_mul_cancel₀ _ hp.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hlength.le)]

private theorem exists_positive_bound_on_compact {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (ν : C(X, ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K, ν z < R := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image ν.continuous.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun z hz ↦ ?_⟩
  exact ((hB (Set.mem_image_of_mem ν hz)).trans (le_max_left B 0)).trans_lt (lt_add_one _)


private theorem normalized_fiber_smul {V : Type*} [MulAction ℝ V]
    (ν : V → ℝ) (R t : ℝ) (v : V) (ht : 0 < t) (hv : 0 < ν v)
    (hν : ν (t • v) = |t| * ν v) : (R / ν (t • v)) • (t • v) = (R / ν v) • v := by
  rw [hν, abs_of_pos ht, smul_smul]
  have hcoeff : R / (t * ν v) * t = R / ν v := by field_simp
  rw [hcoeff]

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [hDim : FiniteDimensional ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [hG : IsManifold IG ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent isFiniteRank_pullback

include hDim hG hGC hGT hM hT hSC hAction

-- Allow native pullback comparisons in the complete radial homotopy certificate.

omit hDim hGC hGT hSC in
private theorem exists_relative_radial_homotopy
    (E F : FiniteBundle M) (ρE : EquivariantStructure G E.Fiber)
    (ρF : EquivariantStructure G F.Fiber) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (a b : CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber)),
      a.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) →
      ∀ (K : Set M) (_hK : IsCompact K),
        (∀ (g : G) (x : M), g • x ∈ K ↔ x ∈ K) →
        (∀ z ∈ a.control, z.proj ∈ K) →
        ∀ (τ : RelativeTriple E.Fiber F.Fiber Kᶜ),
          (∀ (z : CotangentTotalSpace (n := n) (M := M)) (hz : z.proj ∉ K)
            (ha : z ∈ a.controlᶜ), a.boundary.linearEquiv ⟨z, ha⟩ = τ.linearEquiv ⟨z.proj, hz⟩) →
          ∀ (ν : C(CotangentTotalSpace (n := n) (M := M), ℝ)) (R : ℝ),
            0 < R → (∀ z ∈ a.control, ν z < R) →
            (∀ z ∈ b.control, z.proj ∈ K ∧ z.snd = 0) →
            IsCompact {z | z.proj ∈ K ∧ ν z ≤ R} →
            (∀ x, ν ⟨x, 0⟩ = 0) →
            (∀ (x : M) (v : CotangentFiber (n := n) x) (t : ℝ),
              ν ⟨x, t • v⟩ = |t| * ν ⟨x, v⟩) →
            (∀ (g : G) z, ν (g • z) = ν z) →
            ∀ (hsupport : ∀ z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))),
              (⟨z.val.proj, (R / ν z.val) • z.val.snd⟩ : CotangentTotalSpace) ∈ a.controlᶜ),
              (∀ z v, b.boundary.linearEquiv z v =
                a.boundary.linearEquiv ⟨⟨z.val.proj, (R / ν z.val) • z.val.snd⟩, hsupport z⟩ v) →
              ∃ H : CompactSupportTriple.EquivariantHomotopy
                (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
                (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) a b,
                ∀ z ∈ H.control, z.proj ∈ K := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro a b ha K hK hKi hcontrol τ hτ ν R hR hbound hmem₀ hdisk hzero hsmul hinv hsupport hd
  let Z := CotangentTotalSpace (n := n) (M := M)
  let C := CotangentModel n
  let W := CotangentFiber (n := n) (M := M)
  let πV := cotangentProjection (n := n) (M := M)
  let PE := (πV : Z → M) *ᵖ E.Fiber
  let PF := (πV : Z → M) *ᵖ F.Fiber
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : RealBundle.IsFiniteRank C W := RealBundle.isFiniteRank_of_vectorBundle C W
  have hsame (x : M) (v w : W x)
      (hv : (⟨x, v⟩ : Z) ∈ a.controlᶜ) (hw : (⟨x, w⟩ : Z) ∈ a.controlᶜ)
      (h : v = w) (u : E.Fiber x) :
      a.boundary.linearEquiv ⟨⟨x, v⟩, hv⟩ u =
        a.boundary.linearEquiv ⟨⟨x, w⟩, hw⟩ u := by
    subst w
    rfl
  have hinter (g : G) (z : Z) (t : ℝ)
      (hz : (⟨z.proj, t • z.snd⟩ : Z) ∈ a.controlᶜ)
      (hgz : (⟨(g • z).proj, t • (g • z).snd⟩ : Z) ∈ a.controlᶜ)
      (v : E.Fiber z.proj) :
      a.boundary.linearEquiv ⟨⟨(g • z).proj, t • (g • z).snd⟩, hgz⟩
          (ρE.linearMap g z.proj v) =
        ρF.linearMap g z.proj (a.boundary.linearEquiv ⟨⟨z.proj, t • z.snd⟩, hz⟩ v) := by
    have h := ha.boundary_intertwines g ⟨⟨z.proj, t • z.snd⟩, hz⟩ v
    exact h
  let D : Set Z := {z | z.proj ∈ K ∧ ν z ≤ R}
  have hD : IsCompact D := hdisk
  have hDInv (g : G) (z : Z) : g • z ∈ D ↔ z ∈ D := by
    change (g • z).proj ∈ K ∧ ν (g • z) ≤ R ↔ z.proj ∈ K ∧ ν z ≤ R
    rw [show (g • z).proj = g • z.proj from rfl, hKi, hinv]
  have haD : a.control ⊆ D := fun z hz ↦ ⟨hcontrol z hz, (hbound z hz).le⟩
  have hbD : b.control ⊆ D := by
    intro z hz
    obtain ⟨hx, hv⟩ := hmem₀ z hz
    refine ⟨hx, ?_⟩
    have hv' : z = ⟨z.proj, 0⟩ := TotalSpace.ext rfl (heq_of_eq hv)
    rw [(congrArg ν hv').trans (hzero z.proj)]
    exact hR.le
  let pD : C((Dᶜ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let sndD : C(unitInterval × (Dᶜ : Set Z), (Dᶜ : Set Z)) := ⟨Prod.snd, continuous_snd⟩
  let p := pD.comp sndD
  let c (z : unitInterval × (Dᶜ : Set Z)) : ℝ :=
    (1 - (z.1 : ℝ)) + (z.1 : ℝ) * R / ν z.2.val
  have hlarge (z : (Dᶜ : Set Z)) (hx : z.val.proj ∈ K) : R < ν z.val :=
    lt_of_not_ge (fun hn ↦ z.property ⟨hx, hn⟩)
  have hc (z : unitInterval × (Dᶜ : Set Z)) (hx : (p z).proj ∈ K) :
      ContinuousAt c z :=
    ((continuousAt_const.sub
      (continuous_subtype_val.comp continuous_fst).continuousAt).add
      (((continuous_subtype_val.comp continuous_fst).continuousAt.mul continuousAt_const).div
        ((ν.continuous.comp continuous_subtype_val).comp continuous_snd).continuousAt
        (ne_of_gt (hR.trans (hlarge z.2 hx)))))
  have hcSupport (z : unitInterval × (Dᶜ : Set Z)) :
      (⟨(p z).proj, c z • (p z).snd⟩ : Z) ∈ a.controlᶜ := by
    intro ha
    have hn := hlarge z.2 (hcontrol (⟨(p z).proj, c z • (p z).snd⟩ : Z) ha)
    obtain ⟨hcpos, hscale⟩ := radial_interpolation_bounds z.1 hR hn
    have hnorm : R ≤ ν ⟨(p z).proj, c z • (p z).snd⟩ := by
      rw [hsmul, abs_of_pos hcpos]
      exact hscale
    exact (not_lt_of_ge hnorm) (hbound _ ha)
  obtain ⟨j, hj⟩ := RealBundle.exists_boundary_reparametrization C W E F a
    K hK hcontrol τ hτ p c hc hcSupport
  let ce := pullbackCompIso (E := PE) pD sndD
  let cf := pullbackCompIso (E := PF) pD sndD
  let j' := ce.trans (j.trans cf.symm)
  have hj' (z : unitInterval × (Dᶜ : Set Z)) (v : E.Fiber z.2.val.proj) :
      j'.linearEquiv z v =
        a.boundary.linearEquiv ⟨⟨(p z).proj, c z • (p z).snd⟩, hcSupport z⟩ v := by
    change (cf.linearEquiv z).symm (j.linearEquiv z (ce.linearEquiv z v)) = _
    have he : ce.linearEquiv z v = v := pullbackCompIso_apply (E := PE) pD sndD z v
    let w := a.boundary.linearEquiv ⟨⟨(p z).proj, c z • (p z).snd⟩, hcSupport z⟩ v
    have hf : cf.linearEquiv z w = w := pullbackCompIso_apply (E := PF) pD sndD z w
    have h := (congrArg (j.linearEquiv z) he).trans (hj z v)
    exact (congrArg (cf.linearEquiv z).symm h).trans
      ((cf.linearEquiv z).symm_apply_eq.mpr hf.symm)
  refine ⟨{ control := D
            isCompact_control := hD
            invariant_control := hDInv
            left_control := haD
            right_control := hbD
            homotopy := { iso := j', map_zero := ?_, map_one := ?_ }
            intertwines := ?_ }, fun _ hz ↦ hz.1⟩
  · intro z v
    refine (hj' (0, z) v).trans ?_
    refine Eq.trans ?_ (a.enlarge_apply D hD haD z v).symm
    have hc₀ : c (0, z) = 1 := by simp [c]
    apply hsame z.val.proj _ z.val.snd _ _ _ v
    change c (0, z) • z.val.snd = z.val.snd
    rw [hc₀, one_smul]
  · intro z v
    refine (hj' (1, z) v).trans ?_
    refine Eq.trans ?_ (b.enlarge_apply D hD hbD z v).symm
    let z' : (b.controlᶜ : Set Z) := ⟨z.val, fun hz ↦ z.property (hbD hz)⟩
    have hc₁ : c (1, z) = R / ν z.val := by simp [c]
    have hfiber := congrArg (fun t : ℝ ↦ t • z.val.snd) hc₁
    exact (hsame z.val.proj _ _ (hcSupport (1, z)) (hsupport z') hfiber v).trans (hd z' v).symm
  · intro t g z v
    let zg : (Dᶜ : Set Z) :=
      ⟨g • z.val, fun h ↦ z.property ((hDInv g z.val).mp h)⟩
    have heq : c (t, zg) = c (t, z) := by
      dsimp only [c, zg]
      rw [hinv]
    have hgz : (⟨(g • z.val).proj, c (t, z) • (g • z.val).snd⟩ : Z) ∈
        a.controlᶜ := by
      rw [← heq]
      exact hcSupport (t, zg)
    change j'.linearEquiv (t, zg) (ρE.linearMap g z.val.proj v) =
      (ρF.linearMap g z.val.proj) (j'.linearEquiv (t, z) v)
    refine (hj' (t, zg) (ρE.linearMap g z.val.proj v)).trans ?_
    refine (hsame (g • z.val).proj _ _ (hcSupport (t, zg)) hgz
      (congrArg (fun r : ℝ ↦ r • (g • z.val).snd) heq) _).trans ?_
    exact (hinter g z.val (c (t, z)) (hcSupport (t, z)) hgz v).trans
      (congrArg (ρF.linearMap g z.val.proj) (hj' (t, z) v).symm)

omit hDim hGT in
/-- Relative radial normalization preserves the base window and its exterior boundary. -/
theorem exists_equivariant_relative_radial_cotangent_representative
    (E F : FiniteBundle M)
    (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ a : CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
      a.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) →
      ∀ (K : Set M) (_hK : IsCompact K)
        (_hKi : ∀ (g : G) (x : M), g • x ∈ K ↔ x ∈ K)
        (_hcontrol : ∀ z ∈ a.control, z.proj ∈ K)
        (τ : RelativeTriple E.Fiber F.Fiber Kᶜ)
        (_hτ : ∀ (z : CotangentTotalSpace (n := n) (M := M)) (hz : z.proj ∉ K)
          (ha : z ∈ a.controlᶜ),
          a.boundary.linearEquiv ⟨z, ha⟩ = τ.linearEquiv ⟨z.proj, hz⟩),
      ∃ b : CompactSupportTriple
          ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
          ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
        b.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
          (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
        b.control = cotangentZeroSection '' K ∧
        (∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
          ∀ (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ b.controlᶜ)
            (htξ : (⟨x, t • ξ⟩ : CotangentTotalSpace) ∈ b.controlᶜ),
            b.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ =
              b.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩) ∧
        (∀ (z : CotangentTotalSpace (n := n) (M := M)) (hz : z.proj ∉ K)
          (hb : z ∈ b.controlᶜ),
          b.boundary.linearEquiv ⟨z, hb⟩ = τ.linearEquiv ⟨z.proj, hz⟩) ∧
        (∃ H : CompactSupportTriple.EquivariantHomotopy
          (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
          (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) a b,
          ∀ z ∈ H.control, z.proj ∈ K) := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro a ha K hK hKi hcontrol τ hτ
  let Z := CotangentTotalSpace (n := n) (M := M)
  let C := CotangentModel n
  let W := CotangentFiber (n := n) (M := M)
  let πV := cotangentProjection (n := n) (M := M)
  let PE := (πV : Z → M) *ᵖ E.Fiber
  let PF := (πV : Z → M) *ᵖ F.Fiber
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : RealBundle.IsFiniteRank C W := RealBundle.isFiniteRank_of_vectorBundle C W
  -- The averaged original metric gives an invariant radial coordinate and compact disks.
  obtain ⟨m, hm⟩ := exists_invariant_smoothCotangentMetric (n := n) (M := M) (G := G) IG
  let ν : C(Z, ℝ) := ⟨fun z ↦ m.length z.proj z.snd, m.continuous_length⟩
  have hzero (x : M) (v : W x) : ν ⟨x, v⟩ = 0 ↔ v = 0 := m.length_eq_zero_iff x v
  have hsmul (x : M) (v : W x) (t : ℝ) :
      ν ⟨x, t • v⟩ = |t| * ν ⟨x, v⟩ := m.length_smul x t v
  have hinv (g : G) (z : Z) : ν (g • z) = ν z := by
    change Real.sqrt (m.inner (g • z.proj) (g • z).snd (g • z).snd) =
      Real.sqrt (m.inner z.proj z.snd z.snd)
    exact congrArg Real.sqrt (hm g z.proj z.snd z.snd)
  have hdisk (R : ℝ) : IsCompact {z : Z | z.proj ∈ K ∧ ν z ≤ R} :=
    m.isCompact_sublevel_over hK R
  have hsame (x : M) (v w : W x)
      (hv : (⟨x, v⟩ : Z) ∈ a.controlᶜ) (hw : (⟨x, w⟩ : Z) ∈ a.controlᶜ)
      (h : v = w) (u : E.Fiber x) :
      a.boundary.linearEquiv ⟨⟨x, v⟩, hv⟩ u =
        a.boundary.linearEquiv ⟨⟨x, w⟩, hw⟩ u := by
    subst w
    rfl
  have hinter (g : G) (z : Z) (t : ℝ)
      (hz : (⟨z.proj, t • z.snd⟩ : Z) ∈ a.controlᶜ)
      (hgz : (⟨(g • z).proj, t • (g • z).snd⟩ : Z) ∈ a.controlᶜ)
      (v : E.Fiber z.proj) :
      a.boundary.linearEquiv ⟨⟨(g • z).proj, t • (g • z).snd⟩, hgz⟩
          (ρE.linearMap g z.proj v) =
        ρF.linearMap g z.proj (a.boundary.linearEquiv ⟨⟨z.proj, t • z.snd⟩, hz⟩ v) := by
    have h := ha.boundary_intertwines g ⟨⟨z.proj, t • z.snd⟩, hz⟩ v
    exact h
  let radius := exists_positive_bound_on_compact a.control a.isCompact_control ν
  let R := radius.choose
  have hR : 0 < R := radius.choose_spec.1
  have hbound (z : Z) (hz : z ∈ a.control) : ν z < R := radius.choose_spec.2 z hz
  let K₀ : Set Z := cotangentZeroSection '' K
  have hK₀ : IsCompact K₀ := hK.image continuous_cotangentZeroSection
  have hmem₀ (z : Z) : z ∈ K₀ ↔ z.proj ∈ K ∧ z.snd = 0 := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, hz⟩
      exact ⟨z.proj, hx, TotalSpace.ext rfl (heq_of_eq hz.symm)⟩
  have hpos (z : Z) (hz : z ∈ K₀ᶜ) (hx : z.proj ∈ K) : 0 < ν z := by
    apply m.length_pos z.proj z.snd
    intro hzero
    exact hz ((hmem₀ z).mpr ⟨hx, hzero⟩)
  have hKInv (g : G) (z : Z) : g • z ∈ K₀ ↔ z ∈ K₀ := by
    have hz : (g • z).snd = 0 ↔ z.snd = 0 :=
      (hzero (g • z).proj (g • z).snd).symm.trans
        ((iff_of_eq (congrArg (· = 0) (hinv g z))).trans (hzero z.proj z.snd))
    exact (hmem₀ (g • z)).trans ((and_congr (hKi g z.proj) hz).trans (hmem₀ z).symm)
  let p₀ : C((K₀ᶜ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let s (z : (K₀ᶜ : Set Z)) : ℝ := R / ν z.val
  have hs (z : (K₀ᶜ : Set Z)) (hx : z.val.proj ∈ K) : ContinuousAt s z :=
    continuousAt_const.div (ν.continuous.comp continuous_subtype_val).continuousAt
      (ne_of_gt (hpos z.val z.property hx))
  have hsupport (z : (K₀ᶜ : Set Z)) :
      (⟨z.val.proj, s z • z.val.snd⟩ : Z) ∈ a.controlᶜ := by
    intro ha
    have hx : z.val.proj ∈ K :=
      hcontrol (⟨z.val.proj, s z • z.val.snd⟩ : Z) ha
    have hp := hpos z.val z.property hx
    have hn : ν ⟨z.val.proj, s z • z.val.snd⟩ = R := by
      rw [hsmul, abs_of_pos (div_pos hR hp)]
      exact div_mul_cancel₀ R (ne_of_gt hp)
    exact (ne_of_lt (hbound _ ha)) hn
  -- Reuse the actual radial evaluation map, with the specified invariant length.
  let data := RealBundle.exists_boundary_reparametrization C W E F a
    K hK hcontrol τ hτ p₀ s hs hsupport
  let d := data.choose
  have hd := data.choose_spec
  let b : CompactSupportTriple PE PF := ⟨K₀, hK₀, d⟩
  have hb : b.IsEquivariant (ρE.pullback πV (fun _ _ ↦ rfl))
      (ρF.pullback πV (fun _ _ ↦ rfl)) := by
    refine ⟨hKInv, ?_⟩
    intro g z v
    let zg : (K₀ᶜ : Set Z) :=
      ⟨g • z.val, fun h ↦ z.property ((hKInv g z.val).mp h)⟩
    have heq : s zg = s z := by
      dsimp only [s, zg]
      rw [hinv]
    have hgz : (⟨(g • z.val).proj, s z • (g • z.val).snd⟩ : Z) ∈ a.controlᶜ := by
      rw [← heq]
      exact hsupport zg
    change d.linearEquiv zg (ρE.linearMap g z.val.proj v) =
      (ρF.linearMap g z.val.proj) (d.linearEquiv z v)
    refine (hd zg (ρE.linearMap g z.val.proj v)).trans ?_
    refine (hsame (g • z.val).proj _ _ (hsupport zg) hgz
      (congrArg (fun r : ℝ ↦ r • (g • z.val).snd) heq) _).trans ?_
    exact (hinter g z.val (s z) (hsupport z) hgz v).trans
      (congrArg (ρF.linearMap g z.val.proj) (hd z v).symm)
  have hbτ (z : Z) (hz : z.proj ∉ K) (hbz : z ∈ b.controlᶜ) :
      b.boundary.linearEquiv ⟨z, hbz⟩ = τ.linearEquiv ⟨z.proj, hz⟩ := by
    apply LinearEquiv.ext
    intro u
    refine (hd ⟨z, hbz⟩ u).trans ?_
    exact congrArg (fun e ↦ e u)
      (hτ (⟨z.proj, s ⟨z, hbz⟩ • z.snd⟩ : Z) hz (hsupport ⟨z, hbz⟩))
  refine ⟨b, hb, rfl, ?_, hbτ, ?_⟩
  · -- Positive scaling has exactly the same normalized vector, hence the same boundary map.
    intro x v t ht hv htv
    by_cases hx : x ∈ K
    case neg => exact (hbτ ⟨x, t • v⟩ hx htv).trans (hbτ ⟨x, v⟩ hx hv).symm
    let νx (v' : W x) : ℝ := ν ⟨x, v'⟩
    have hfiber := normalized_fiber_smul νx R t v ht (hpos ⟨x, v⟩ hv hx) (hsmul x v t)
    apply LinearEquiv.ext
    intro w
    change d.linearEquiv ⟨⟨x, t • v⟩, htv⟩ w = d.linearEquiv ⟨⟨x, v⟩, hv⟩ w
    have hleft := hd ⟨⟨x, t • v⟩, htv⟩ w
    have hright := hd ⟨⟨x, v⟩, hv⟩ w
    exact hleft.trans
      ((hsame x _ _ (hsupport ⟨⟨x, t • v⟩, htv⟩) (hsupport ⟨⟨x, v⟩, hv⟩) hfiber w).trans
        hright.symm)
  · exact exists_relative_radial_homotopy IG E F ρE ρF a b ha K hK hKi hcontrol τ hτ
      ν R hR hbound (fun z hz ↦ (hmem₀ z).mp hz) (hdisk R)
      (fun x ↦ (hzero x 0).mpr rfl) hsmul hinv hsupport hd

end AtiyahSinger
