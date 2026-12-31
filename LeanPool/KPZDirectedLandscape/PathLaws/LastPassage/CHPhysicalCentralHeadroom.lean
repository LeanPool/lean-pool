/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralBridgeHeadroom
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHLeastConcaveMajorant
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling

/-! # CH physical central headroom -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
namespace PathLaws.DL

private def shiftTime {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d) :
    C(Icc a b, Icc c d) :=
  ⟨fun u => ⟨e + u.val, ha ▸ add_le_add le_rfl u.property.1, hb ▸ add_le_add le_rfl u.property.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

private def shiftPath {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d)
    (p : C(Icc c d, ℝ)) : C(Icc a b, ℝ) := p.comp (shiftTime e ha hb)

private theorem measurable_shiftPath {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d) :
    Measurable (shiftPath e ha hb) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

-- Unit affine rescaling translates a bridge without changing its endpoint heights.
private theorem map_shiftPath {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (x y : ℝ) :
    (brownianBridgeLaw hcd x y standardWienerPathLaw : Measure C(Icc c d, ℝ)).map
      (shiftPath e ha hb) = brownianBridgeLaw hab x y standardWienerPathLaw := by
  have ha' : e + (1 : NNReal) * a = c := by simpa only [NNReal.coe_one, one_mul] using ha
  have hb' : e + (1 : NNReal) * b = d := by simpa only [NNReal.coe_one, one_mul] using hb
  cases ha'
  cases hb'
  have hm := map_affineBridgeRescale_brownianBridgeLaw hab 1 one_pos e 0 0 x y
    standardWienerPathLaw standardWienerPathLaw
    standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
  have hr : affineBridgeRescale (a := a) (b := b) 1 e 0 0 = shiftPath e ha hb := by
    funext p
    ext u
    have hu : affineIntervalTime 1 e u = shiftTime e ha hb u := by
      apply Subtype.ext
      change e + (1 : NNReal) * u.val = e + u.val
      rw [NNReal.coe_one, one_mul]
    simp only [affineBridgeRescale, ContinuousMap.coe_mk, NNReal.coe_one, Real.sqrt_one,
      inv_one, one_mul, zero_mul, add_zero, shiftPath]
    exact congrArg p hu
  rw [hr] at hm
  simpa only [NNReal.coe_one, Real.sqrt_one, inv_one, one_mul, zero_mul, add_zero] using hm

/-- The endpoint bounds of Definition 5.3 and `ch_central_bridge_headroom` give
uniform positive literal central bridge acceptance in Corwin–Hammond Lemma 5.16. -/
theorem ch_physical_central_bridge_headroom (n : ℕ) (K : NNReal) (U d h : ℝ)
    (hU : 3 ≤ U) (hd : 0 < d) (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ) (hT : 3 ≤ T) (_hTU : T ≤ U)
      (f g : ℝ → ℝ) (_hg : ConcaveOn ℝ (Icc 0 T) g)
      (_hfg : ∀ t ∈ Icc 0 T, f t ≤ g t)
      (_hleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) u →
        (∀ t ∈ Icc 0 T, f t ≤ u t) → ∀ t ∈ Icc 0 T, g t ≤ u t)
      (_hLip : LipschitzWith K (fun t : Icc 0 T => g t))
      (x y : Fin (n + 1) → ℝ)
      (_hx : ∀ i : Fin n, d ≤ x i.succ - x i.castSucc)
      (_hy : ∀ i : Fin n, d ≤ y i.succ - y i.castSucc)
      (_hx0 : f 0 + K + h ≤ x 0) (_hy0 : f T + K + h ≤ y 0),
      let hcuts : (1 : ℝ) < T - 1 := by linarith
      c ≤ (Measure.pi fun i => (brownianBridgeLaw hcuts (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (1 : ℝ) (T - 1), ℝ))).real
        {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ t : Icc (1 : ℝ) (T - 1), f t < P 0 t} := by
  classical
  obtain ⟨c, hc, hb⟩ := ch_central_bridge_headroom n K U d h K.coe_nonneg (by linarith) hd hh
  refine ⟨c, hc, ?_⟩
  intro T hT hTU f g hg hfg hleast hLip x y hx hy hx0 hy0 hcuts
  -- Translate the central interval to elapsed time and derive the two floor bounds.
  let D : NNReal := ⟨T-2, by linarith⟩
  have hDe : (D : ℝ) = T - 2 := rfl
  have hD : (0 : ℝ) < D := by rw [hDe]; linarith
  have hDlo : 1 ≤ (D : ℝ) := by rw [hDe]; linarith
  have hDhi : (D : ℝ) ≤ U := by rw [hDe]; linarith
  have ha : (1 : ℝ) + 0 = 1 := by ring
  have hb' : (1 : ℝ) + (D : ℝ) = T - 1 := by rw [hDe]; ring
  let s := shiftTime 1 ha hb'
  let F : Icc (0 : ℝ) (D : ℝ) → ℝ := fun t => f (s t)
  have hL : ∀ t, F t ≤ x 0 - h + K * (t : ℝ) := by
    intro t
    have ht : (s t : ℝ) ∈ Icc 0 T := by change 0 ≤ 1 + t.val ∧ 1 + t.val ≤ T; constructor <;>
                                          linarith
      [t.property.1, t.property.2, hDe]
    have he := (ch_leastConcaveMajorant_endpoint_bound (by linarith : (0 : ℝ) < T) f g hg hfg hleast
      K hLip _ ht).trans (min_le_left _ _)
    change f (1 + t.val) ≤ _ at he
    dsimp [s, shiftTime] at he
    dsimp [F, s, shiftTime]
    nlinarith
  have hR : ∀ t, F t ≤ y 0 - h + K * ((D : ℝ) - t) := by
    intro t
    have ht : (s t : ℝ) ∈ Icc 0 T := by change 0 ≤ 1 + t.val ∧ 1 + t.val ≤ T; constructor <;>
                                          linarith
      [t.property.1, t.property.2, hDe]
    have he := (ch_leastConcaveMajorant_endpoint_bound (by linarith : (0 : ℝ) < T) f g hg hfg hleast
      K hLip _ ht).trans (min_le_right _ _)
    change f (1 + t.val) ≤ _ at he
    dsimp [s, shiftTime] at he
    dsimp [F, s, shiftTime]
    nlinarith [congrArg (fun z : ℝ => (K : ℝ) * z) hDe]
  have hbound := hb hD hDlo hDhi x y hx hy F hL hR
  -- Translate each row by a measurable equivalence, preserving the bridge law.
  let sh := shiftPath 1 ha hb'
  let shInv := shiftPath (-1) (by norm_num : -(1 : ℝ) + 1 = 0)
    (by rw [hDe]; linarith : -1 + (T - 1) = (D : ℝ))
  let e : (Fin (n + 1) → C(Icc (1 : ℝ) (T - 1), ℝ)) ≃ᵐ
      (Fin (n + 1) → C(Icc (0 : ℝ) (D : ℝ), ℝ)) :=
    { toFun := fun P i => sh (P i)
      invFun := fun P i => shInv (P i)
      left_inv := by
        intro P
        funext i
        ext t
        change P i _ = P i _
        congr 1
        apply Subtype.ext
        dsimp [sh, shInv, shiftPath, shiftTime]
        ring
      right_inv := by
        intro P
        funext i
        ext t
        change P i _ = P i _
        congr 1
        apply Subtype.ext
        dsimp [sh, shInv, shiftPath, shiftTime]
        ring
      measurable_toFun := Measurable.of_eval fun i => (measurable_shiftPath 1 ha hb').comp
        (measurable_pi_apply i)
      measurable_invFun := Measurable.of_eval fun i => (measurable_shiftPath _ _ _).comp
        (measurable_pi_apply i) }
  have hmap : (Measure.pi fun i => (brownianBridgeLaw hcuts (x i) (y i) standardWienerPathLaw :
    Measure C(Icc (1 : ℝ) (T - 1), ℝ))).map e =
      Measure.pi (fun i => (brownianBridgeLaw hD (x i) (y i) standardWienerPathLaw : Measure C(Icc
        (0 : ℝ) (D : ℝ), ℝ))) := by
    change (Measure.pi _).map (fun P i => sh (P i)) = _
    rw [Measure.pi_map_pi (fun _ => (measurable_shiftPath 1 ha hb').aemeasurable)]
    congr 1; funext i; exact map_shiftPath hD hcuts 1 ha hb' (x i) (y i)
  -- Both closed endpoints and the literal strict wall event are preserved.
  have hevent : e ⁻¹' {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ t, F t < P 0 t} =
      {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ t : Icc (1 : ℝ) (T - 1), f t < P 0 t} := by
    ext P
    constructor
    · rintro ⟨ho, hw⟩
      constructor <;> intro t
      · let u : Icc (0 : ℝ) (D : ℝ) := ⟨t-1, by linarith [t.property.1],
            by rw [hDe]; linarith [t.property.2]⟩
        simpa [e, sh, shiftPath, shiftTime, u] using ho u
      · let u : Icc (0 : ℝ) (D : ℝ) := ⟨t-1, by linarith [t.property.1],
            by rw [hDe]; linarith [t.property.2]⟩
        simpa [e, sh, shiftPath, shiftTime, F, s, u] using hw u
    · rintro ⟨ho, hw⟩
      exact ⟨fun t => ho (s t), fun t => hw (s t)⟩
  rw [← hmap] at hbound
  simp only [Measure.real, e.map_apply, hevent] at hbound
  exact hbound
end PathLaws.DL
