/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.SphereTangentIndex
public import LeanPool.AtiyahSinger.Geometry.SphereCotangentPoleCoordinates
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenHomeomorph
public import LeanPool.AtiyahSinger.Topology.EquivariantProperHomotopy

/-!
# The original pole class in inverse-dual cotangent coordinates

Public module ID: M1006.

A proper equivariant positive-fiber homotopy removes the round metric's
conformal factor from the actual musical image of the pole class. The
remaining class is the original exterior Bott class extended through the
specified inverse-dual pole chart. This precedes the common-open comparison
and does not use any point-index normalization.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Topology
open scoped Manifold ContDiff unitInterval Matrix.Norms.L2Operator


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereTangent continuousSMul_orthogonalSphereCotangent
  t2Space_cotangent locallyCompactSpace_cotangent tangentBundleFullChartedSpace
  compactSpace_orthogonalGroup

private theorem orthogonalSpherePoleImaginaryScale_openPushforward (r : ℕ) :
    equivariantSupportTripleKZeroOpenPushforward
      ⟨orthogonalSpherePoleImaginaryScale r, (orthogonalSpherePoleImaginaryScale r).continuous⟩
      (orthogonalSpherePoleImaginaryScale r).isOpenEmbedding
      (orthogonalSpherePoleImaginaryScale_equivariant r) =
      AddMonoidHom.id (EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
        (EuclideanSpace ℂ (Fin r))) := by
  classical
  let := compactSpace_orthogonalGroup r
  let V := EuclideanSpace ℂ (Fin r)
  let E := EuclideanSpace ℝ (Fin r)
  let S := orthogonalSpherePoleImaginaryScale r
  let R := euclideanComplexRealProductHomeomorph r
  let s := orthogonalSpherePoleConformalFactor r
  have hs := orthogonalSpherePoleConformalFactor_pos r
  have hSe := orthogonalSpherePoleImaginaryScale_equivariant r
  have hSi (g : Matrix.orthogonalGroup (Fin r) ℝ) (z : V) :
      S.symm (orthogonalComplexificationRepresentation r g z) =
        orthogonalComplexificationRepresentation r g (S.symm z) := by
    apply S.injective
    rw [S.apply_symm_apply, hSe, S.apply_symm_apply]
  -- The cylinder fixes the real base and interpolates only its positive imaginary factor.
  let c (t : I) (u : E) : ℝ := (1 - (t : ℝ)) + (t : ℝ) * s u
  have hc (t : I) (u : E) : 0 < c t u := by
    dsimp only [c]
    by_cases ht : (t : ℝ) = 0
    · simp only [ht, sub_zero, zero_mul, add_zero, zero_lt_one]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
        (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (hs u))
  have hcontinuous : Continuous (fun z : I × (E × E) ↦ c z.1 z.2.1) := by
    dsimp only [c]
    fun_prop
  let A₀ : I × (E × E) ≃ₜ I × (E × E) := {
    toFun z := (z.1, z.2.1, c z.1 z.2.1 • z.2.2)
    invFun z := (z.1, z.2.1, (c z.1 z.2.1)⁻¹ • z.2.2)
    left_inv z := by
      change (z.1, z.2.1, (c z.1 z.2.1)⁻¹ • (c z.1 z.2.1 • z.2.2)) = z
      rw [smul_smul, inv_mul_cancel₀ (hc z.1 z.2.1).ne', one_smul]
    right_inv z := by
      change (z.1, z.2.1, c z.1 z.2.1 • ((c z.1 z.2.1)⁻¹ • z.2.2)) = z
      rw [smul_smul, mul_inv_cancel₀ (hc z.1 z.2.1).ne', one_smul]
    continuous_toFun := continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (hcontinuous.smul (continuous_snd.comp continuous_snd)))
    continuous_invFun := continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((hcontinuous.inv₀ (fun z ↦ (hc z.1 z.2.1).ne')).smul
          (continuous_snd.comp continuous_snd))) }
  let B := (Homeomorph.refl I).prodCongr R
  let A := (B.trans A₀).trans B.symm
  let H : ContinuousMap.Homotopy (ContinuousMap.id V) (⟨S, S.continuous⟩ : C(V, V)) := {
    toFun z := (A z).2
    continuous_toFun := continuous_snd.comp A.continuous
    map_zero_left z := by
      change R.symm ((R z).1, c 0 (R z).1 • (R z).2) = z
      simp only [c, (show ((0 : I) : ℝ) = 0 from rfl), sub_zero, zero_mul, add_zero, one_smul]
      exact R.symm_apply_apply z
    map_one_left z := by
      change R.symm ((R z).1, c 1 (R z).1 • (R z).2) = S z
      simp only [c, (show ((1 : I) : ℝ) = 1 from rfl), sub_self, one_mul, zero_add]
      rfl }
  have hHp : IsProperMap H :=
    isProperMap_snd_of_compactSpace.comp A.isProperMap
  -- Real linearity of the original complexified action preserves the entire interpolation.
  have hlinear (t : I) (z : V) : H (t, z) = (1 - (t : ℝ)) • z + (t : ℝ) • S z := by
    have hHcoords : R (H (t, z)) = ((R z).1, c t (R z).1 • (R z).2) :=
      R.apply_symm_apply _
    apply R.injective
    rw [hHcoords]
    apply Prod.ext
    · ext i
      change (z i).re = (((1 - (t : ℝ)) • z + (t : ℝ) • S z) i).re
      simp only [V, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        Complex.add_re, Complex.smul_re]
      change (z i).re = (1 - (t : ℝ)) * (z i).re + (t : ℝ) * (z i).re
      ring
    · ext i
      change c t (R z).1 * (z i).im =
        (((1 - (t : ℝ)) • z + (t : ℝ) • S z) i).im
      simp only [V, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        Complex.add_im, Complex.smul_im]
      change ((1 - (t : ℝ)) + (t : ℝ) * s (R z).1) * (z i).im =
        (1 - (t : ℝ)) * (z i).im + (t : ℝ) * (s (R z).1 * (z i).im)
      ring
  have hHe (t : I) (g : Matrix.orthogonalGroup (Fin r) ℝ) (z : V) :
      H (t, orthogonalComplexificationRepresentation r g z) =
        orthogonalComplexificationRepresentation r g (H (t, z)) := by
    have hcomm (a : ℝ) (w : V) :
        orthogonalComplexificationRepresentation r g (a • w) =
          a • orthogonalComplexificationRepresentation r g w :=
      ((orthogonalComplexificationRepresentation r g).restrictScalars ℝ).map_smul a w
    rw [hlinear, hlinear, hSe, map_add, hcomm, hcomm]
  have hS := equivariantSupportTripleKZeroPullback_eq_of_proper_homotopy
    (ContinuousMap.id V) ⟨S, S.continuous⟩ (fun _ _ ↦ rfl) hSe
      isProperMap_id S.isProperMap H hHe hHp
  rw [equivariantSupportTripleKZeroPullback_id] at hS
  have hinverse := equivariantSupportTripleKZeroPullback_comp
    (⟨S, S.continuous⟩ : C(V, V)) ⟨S.symm, S.symm.continuous⟩ hSe hSi
    S.isProperMap S.symm.isProperMap
  have hid : (⟨S, S.continuous⟩ : C(V, V)).comp ⟨S.symm, S.symm.continuous⟩ =
      ContinuousMap.id V := by
    apply ContinuousMap.ext
    intro z
    exact S.apply_symm_apply z
  have hinverse' : AddMonoidHom.id (EquivariantSupportTripleKZero
      (Matrix.orthogonalGroup (Fin r) ℝ) V) =
      equivariantSupportTripleKZeroPullback ⟨S.symm, S.symm.continuous⟩
        hSi S.symm.isProperMap := by
    simpa only [hid, equivariantSupportTripleKZeroPullback_id, ← hS,
      AddMonoidHom.comp_id] using hinverse
  change equivariantSupportTripleKZeroOpenPushforward
      (⟨S, S.continuous⟩ : C(V, V)) S.isOpenEmbedding hSe =
      AddMonoidHom.id (EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ) V)
  have hh := equivariantSupportTripleKZeroPullback_eq_openPushforward_symm S.symm hSi hSe
  simpa only [Homeomorph.symm_symm] using hh.symm.trans hinverse'.symm

private theorem equivariantOpenPushforward_chart_factorization {G V X Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TopologicalSpace V] [LocallyCompactSpace V] [T2Space V]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    [MulAction G V] [ContinuousSMul G V] [MulAction G X] [ContinuousSMul G X]
    [MulAction G Y] [ContinuousSMul G Y]
    (f : C(V, X)) (hf : IsOpenEmbedding f) (hfe : ∀ (a : G) z, f (a • z) = a • f z)
    (g : C(X, Y)) (hg : IsOpenEmbedding g) (hge : ∀ (a : G) z, g (a • z) = a • g z)
    (j : C(V, Y)) (hj : IsOpenEmbedding j) (hje : ∀ (a : G) z, j (a • z) = a • j z)
    (s : C(V, V)) (hs : IsOpenEmbedding s) (hse : ∀ (a : G) z, s (a • z) = a • s z)
    (hmaps : g.comp f = j.comp s)
    (hidentity : equivariantSupportTripleKZeroOpenPushforward s hs hse =
      AddMonoidHom.id (EquivariantSupportTripleKZero G V)) :
    (equivariantSupportTripleKZeroOpenPushforward g hg hge).comp
      (equivariantSupportTripleKZeroOpenPushforward f hf hfe) =
      equivariantSupportTripleKZeroOpenPushforward j hj hje := by
  have hleft := equivariantSupportTripleKZeroOpenPushforward_functoriality.2 f hf hfe g hg hge
  have hright := equivariantSupportTripleKZeroOpenPushforward_functoriality.2 s hs hse j hj hje
  have hright' := hright.trans (congrArg
    (fun a ↦ (equivariantSupportTripleKZeroOpenPushforward j hj hje).comp a) hidentity)
  exact hleft.symm.trans (by simpa only [hmaps, AddMonoidHom.comp_id] using hright')

private theorem equivariantPullback_openPushforward_chart_factorization {G V X Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TopologicalSpace V] [LocallyCompactSpace V] [T2Space V]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    [MulAction G V] [ContinuousSMul G V] [MulAction G X] [ContinuousSMul G X]
    [MulAction G Y] [ContinuousSMul G Y]
    (f : C(V, X)) (hf : IsOpenEmbedding f) (hfe : ∀ (a : G) z, f (a • z) = a • f z)
    (g : X ≃ₜ Y) (hge : ∀ (a : G) z, g (a • z) = a • g z)
    (hgi : ∀ (a : G) z, g.symm (a • z) = a • g.symm z)
    (j : C(V, Y)) (hj : IsOpenEmbedding j) (hje : ∀ (a : G) z, j (a • z) = a • j z)
    (s : C(V, V)) (hs : IsOpenEmbedding s) (hse : ∀ (a : G) z, s (a • z) = a • s z)
    (hmaps : (⟨g, g.continuous⟩ : C(X, Y)).comp f = j.comp s)
    (hidentity : equivariantSupportTripleKZeroOpenPushforward s hs hse =
      AddMonoidHom.id (EquivariantSupportTripleKZero G V)) :
    (equivariantSupportTripleKZeroPullback ⟨g.symm, g.symm.continuous⟩ hgi g.symm.isProperMap).comp
      (equivariantSupportTripleKZeroOpenPushforward f hf hfe) =
      equivariantSupportTripleKZeroOpenPushforward j hj hje := by
  have hmapEq := equivariantOpenPushforward_chart_factorization f hf hfe
    ⟨g, g.continuous⟩ g.isOpenEmbedding hge j hj hje s hs hse hmaps hidentity
  have hhomeo := equivariantSupportTripleKZeroPullback_eq_openPushforward_symm g.symm hgi hge
  exact (congrArg (fun a ↦ a.comp (equivariantSupportTripleKZeroOpenPushforward f hf hfe))
    hhomeo).trans hmapEq

private def OrthogonalSphereMusicalChartTransport (r : ℕ) (atInfinity : Bool) : Prop :=
    letI : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
    (orthogonalSphereMusicalKMap r).comp (equivariantSupportTripleKZeroOpenPushforward
      (orthogonalSphereTangentChart r atInfinity)
      (orthogonalSphereTangentChart_isOpenEmbedding r atInfinity)
      (orthogonalSphereTangentChart_equivariant r atInfinity)) =
      equivariantSupportTripleKZeroOpenPushforward
        (orthogonalSphereCotangentChart r atInfinity)
        (orthogonalSphereCotangentChart_isOpenEmbedding r atInfinity)
        (orthogonalSphereCotangentChart_equivariant r atInfinity)

private theorem orthogonalSphereMusicalKMap_tangentChart (r : ℕ) (atInfinity : Bool) :
    OrthogonalSphereMusicalChartTransport r atInfinity := by
  delta OrthogonalSphereMusicalChartTransport
  classical
  let := compactSpace_orthogonalGroup r
  let V := EuclideanSpace ℂ (Fin r)
  let E := EuclideanSpace ℝ (Fin r)
  let S := orthogonalSpherePoleImaginaryScale r
  have hSe := orthogonalSpherePoleImaginaryScale_equivariant r
  have hopenS : equivariantSupportTripleKZeroOpenPushforward
      (⟨S, S.continuous⟩ : C(V, V)) S.isOpenEmbedding hSe =
      AddMonoidHom.id (EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ) V) :=
    orthogonalSpherePoleImaginaryScale_openPushforward r
  -- Compose the exact geometric chart factorization with the same original Bott generator.
  let g := (orthogonalSphereRoundMetric r).flatHomeomorph
  let T := TangentBundle (𝓡 r) (OrthogonalSphere r)
  let : T2Space T := (tangentBundle_topology E (OrthogonalSphere r)).1
  let : LocallyCompactSpace T := ChartedSpace.locallyCompactSpace (E × E) T
  have hg (a : Matrix.orthogonalGroup (Fin r) ℝ) (v : T) : g (a • v) = a • g v := by
    apply g.symm.injective
    rw [g.symm_apply_apply, orthogonalSphereRoundMetric_flat_symm_equivariant,
      g.symm_apply_apply]
  let f := orthogonalSphereTangentChart r atInfinity
  let j := orthogonalSphereCotangentChart r atInfinity
  have hf := orthogonalSphereTangentChart_isOpenEmbedding r atInfinity
  have hfe := orthogonalSphereTangentChart_equivariant r atInfinity
  have hj := orthogonalSphereCotangentChart_isOpenEmbedding r atInfinity
  have hje := orthogonalSphereCotangentChart_equivariant r atInfinity
  have hmaps : (⟨g, g.continuous⟩ : C(T, _)).comp f = j.comp ⟨S, S.continuous⟩ := by
    apply ContinuousMap.ext
    intro z
    exact orthogonalSphereRoundMetric_flat_tangentChart r atInfinity z
  exact equivariantPullback_openPushforward_chart_factorization f hf hfe g hg
    (orthogonalSphereRoundMetric_flat_symm_equivariant r) j hj hje ⟨S, S.continuous⟩
    S.isOpenEmbedding hSe hmaps hopenS


-- Retain the original support quotient through the full positive imaginary-fiber cylinder.
/-- The actual musical pole class is the original Bott class in the inverse-dual pole chart. -/
theorem orthogonalSphereMusicalKMap_polePushforward (r : ℕ) (atInfinity : Bool) :
    orthogonalSphereMusicalKMap r (orthogonalSpherePolePushforward r atInfinity 1) =
      equivariantSupportTripleKZeroOpenPushforward
        (orthogonalSphereCotangentChart r atInfinity)
        (orthogonalSphereCotangentChart_isOpenEmbedding r atInfinity)
        (orthogonalSphereCotangentChart_equivariant r atInfinity)
        (equivariantExteriorBottClass (orthogonalComplexification_unitary r)) := by
  let : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
  let : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
  change orthogonalSphereMusicalKMap r (equivariantSupportTripleKZeroOpenPushforward
    (orthogonalSphereTangentChart r atInfinity)
    (orthogonalSphereTangentChart_isOpenEmbedding r atInfinity)
    (orthogonalSphereTangentChart_equivariant r atInfinity)
    ((1 : RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ)) •
      equivariantExteriorBottClass (orthogonalComplexification_unitary r))) = _
  rw [one_smul]
  exact DFunLike.congr_fun (orthogonalSphereMusicalKMap_tangentChart r atInfinity) _

end AtiyahSinger
