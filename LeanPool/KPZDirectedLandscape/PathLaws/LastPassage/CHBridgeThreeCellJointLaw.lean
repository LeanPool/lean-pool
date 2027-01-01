/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeSplitJointLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling

/-! # CH bridge three cell joint law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

private noncomputable abbrev freeBridgeLaw {a b : ℝ} (h : a < b) (x y : ℝ) :
    Measure C(Icc a b, ℝ) :=
  brownianBridgeLaw h x y standardWienerPathLaw

private noncomputable abbrev bridgeChord {a b : ℝ} (h : a < b) (x y : ℝ) :
    C(Icc a b, ℝ) :=
  brownianBridgePath h x y (ContinuousMap.const NNReal 0)

private theorem bridgeChord_apply {a b : ℝ} (h : a < b) (x y : ℝ) (u : Icc a b) :
    bridgeChord h x y u = x + (u.val - a) / (b - a) * (y - x) := by
  simp only [bridgeChord, brownianBridgePath, ContinuousMap.coe_mk, ContinuousMap.const,
    mul_zero, sub_zero, zero_add]

private def splitTime {c D : ℝ} (hc : 0 < c) (hcD : c < D) : Icc (0 : ℝ) D :=
  ⟨c, hc.le, hcD.le⟩

-- Use the accepted restriction maps after viewing the positive real times as NNReal.
private noncomputable def splitBridgeCells {c D : ℝ} (hc : 0 < c) (hcD : c < D)
    (x y : ℝ) (p : C(Icc (0 : ℝ) D, ℝ)) :
    C(Icc (0 : ℝ) c, ℝ) × (ℝ × C(Icc c D, ℝ)) :=
  let z := p (splitTime hc hcD)
  let hCD : (⟨c, hc.le⟩ : NNReal) < ⟨D, (hc.trans hcD).le⟩ := hcD
  let pref : C(Icc (0 : ℝ) c, ℝ) := prefixPath hCD.le p
  let suffix : C(Icc c D, ℝ) := bridgeSuffix (T := ⟨D, (hc.trans hcD).le⟩) (c := ⟨c, hc.le⟩) p
  (pref - bridgeChord hc x z, (z, suffix - bridgeChord hcD z y))

private theorem measurable_splitBridgeCells {c D : ℝ} (hc : 0 < c) (hcD : c < D)
    (x y : ℝ) : Measurable (splitBridgeCells hc hcD x y) := by
  have hCD : (⟨c, hc.le⟩ : NNReal) < ⟨D, (hc.trans hcD).le⟩ := hcD
  have hz := ContinuousMap.measurable_eval (Y := ℝ) (splitTime hc hcD)
  have hleft : Measurable (fun p : C(Icc (0 : ℝ) D, ℝ) =>
      bridgeChord hc x (p (splitTime hc hcD))) :=
    (continuous_brownianBridgePath_joint_provider hc).measurable.comp
      ((measurable_const.prodMk hz).prodMk measurable_const)
  have hright : Measurable (fun p : C(Icc (0 : ℝ) D, ℝ) =>
      bridgeChord hcD (p (splitTime hc hcD)) y) :=
    (continuous_brownianBridgePath_joint_provider hcD).measurable.comp
      ((hz.prodMk measurable_const).prodMk measurable_const)
  have hSuffix : Measurable (bridgeSuffix (T := ⟨D, (hc.trans hcD).le⟩) (c := ⟨c, hc.le⟩)) :=
    measurable_bridgeSuffix
  exact ((measurable_prefixPath hCD.le).sub hleft).prodMk
    (hz.prodMk (hSuffix.sub hright))

private theorem map_splitBridgeCells {c D : ℝ} (hc : 0 < c) (hcD : c < D) (x y : ℝ) :
    (freeBridgeLaw (hc.trans hcD) x y).map (splitBridgeCells hc hcD x y) =
      (freeBridgeLaw hc 0 0).prod
        ((gaussianReal (x + c / D * (y - x)) (Real.toNNReal (c * (D - c) / D))).prod
          (freeBridgeLaw hcD 0 0)) :=
  ch_brownian_bridge_split_joint_law (s := ⟨c, hc.le⟩) (T := ⟨D, (hc.trans hcD).le⟩)
    (hc.trans hcD) hc hcD x y

private def shiftTime {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d) :
    C(Icc a b, Icc c d) :=
  ⟨fun u => ⟨e + u.val, ha ▸ add_le_add le_rfl u.property.1, hb ▸ add_le_add le_rfl u.property.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

private def shiftBridgeTime {a b c d : ℝ} (e : ℝ) (ha : e + a = c) (hb : e + b = d)
    (p : C(Icc c d, ℝ)) : C(Icc a b, ℝ) :=
  p.comp (shiftTime e ha hb)

private theorem measurable_shiftBridgeTime {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) : Measurable (shiftBridgeTime e ha hb) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval (shiftTime e ha hb u)

private theorem map_shiftBridgeTime {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) :
    (freeBridgeLaw hcd 0 0).map (shiftBridgeTime e ha hb) = freeBridgeLaw hab 0 0 := by
  -- In the affine bridge transport, unit scale and zero vertical shift translate time.
  have ha' : e + (1 : NNReal) * a = c := by simpa only [NNReal.coe_one, one_mul] using ha
  have hb' : e + (1 : NNReal) * b = d := by simpa only [NNReal.coe_one, one_mul] using hb
  cases ha'
  cases hb'
  have hm := map_affineBridgeRescale_brownianBridgeLaw hab 1 one_pos e 0 0 0 0
    standardWienerPathLaw standardWienerPathLaw
    standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
  have hrescale : affineBridgeRescale (a := a) (b := b) 1 e 0 0 =
      shiftBridgeTime e ha hb := by
    funext p
    ext u
    have hu : affineIntervalTime 1 e u = shiftTime e ha hb u := by
      apply Subtype.ext
      change e + (1 : NNReal) * u.val = e + u.val
      rw [NNReal.coe_one, one_mul]
    simp only [affineBridgeRescale, ContinuousMap.coe_mk, NNReal.coe_one, Real.sqrt_one,
      inv_one, one_mul, zero_mul, add_zero]
    exact congrArg p hu
  rw [hrescale] at hm
  simpa only [mul_zero, zero_mul, add_zero] using hm

private theorem shiftTime_bridgeChord {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (x y : ℝ) (u : Icc a b) :
    bridgeChord hcd x y (shiftTime e ha hb u) = bridgeChord hab x y u := by
  simp only [bridgeChord_apply]
  change x + (e + u.val - c) / (d - c) * (y - x) = _
  have htime : e + u.val - c = u.val - a := by rw [← ha]; ring
  have hlength : d - c = b - a := by rw [← ha, ← hb]; ring
  rw [htime, hlength]

private theorem bridgeChord_add_restriction {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) (x y l r : ℝ) (u : Icc c d) :
    bridgeChord hab x y ⟨u.val, hac.trans u.property.1, u.property.2.trans hdb⟩ +
        bridgeChord hcd l r u =
      bridgeChord hcd
        (bridgeChord hab x y ⟨c, hac, hcd.le.trans hdb⟩ + l)
        (bridgeChord hab x y ⟨d, hac.trans hcd.le, hdb⟩ + r) u := by
  -- Restriction of the full chord is affine with the corresponding restricted endpoints.
  simp only [bridgeChord_apply]
  field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr hcd)]
  ring

/-- The three-cell case of Corwin–Hammond Lemma 2.8 (Figure 1), used with two
interior cuts in Lemma 5.13. Apply `ch_brownian_bridge_split_joint_law` first
at `s` and then to the independent centered suffix on its elapsed clock.
In physical time the three residuals are centered bridges, and their joint
law with the two centered Gaussian innovations is the displayed product. -/
theorem ch_brownian_bridge_three_cell_joint_law
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T) (x y : ℝ) :
    let hT : 0 < T := hs.trans (hst.trans htT)
    let cs : Icc (0 : ℝ) T := ⟨s, hs.le, (hst.trans htT).le⟩
    let ct : Icc (0 : ℝ) T := ⟨t, (hs.trans hst).le, htT.le⟩
    let law (a b : ℝ) (h : a < b) (v w : ℝ) : Measure C(Icc a b, ℝ) :=
      brownianBridgeLaw h v w standardWienerPathLaw
    let chord (a b : ℝ) (h : a < b) (v w : ℝ) : C(Icc a b, ℝ) :=
      brownianBridgePath h v w (ContinuousMap.const NNReal 0)
    let cut (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
        (p : C(Icc (0 : ℝ) T, ℝ)) : C(Icc a b, ℝ) :=
      p.comp (ContinuousMap.inclusion (Icc_subset_Icc ha hb))
    let g₁ := gaussianReal 0 (Real.toNNReal (s * (T - s) / T))
    let g₂ := gaussianReal 0 (Real.toNNReal ((t - s) * (T - t) / (T - s)))
    (law 0 T hT x y).map (fun p =>
      let z := p cs
      let w := p ct
      let r₁ := cut 0 s le_rfl (hst.trans htT).le p - chord 0 s hs x z
      let r₂ := cut s t hs.le htT.le p - chord s t hst z w
      let r₃ := cut t T (hs.trans hst).le le_rfl p - chord t T htT w y
      let n₁ := z - (x + s / T * (y - x))
      let n₂ := w - (z + (t - s) / (T - s) * (y - z))
      (r₁, (n₁, (r₂, (n₂, r₃))))) =
    (law 0 s hs 0 0).prod (g₁.prod ((law s t hst 0 0).prod
      (g₂.prod (law t T htT 0 0)))) := by
  intro hT cs ct law chord cut g₁ g₂
  have hsT : s < T := hst.trans htT
  have hδ : 0 < t - s := sub_pos.mpr hst
  have hδD : t - s < T - s := sub_lt_sub_right htT s
  let first := splitBridgeCells hs hsT x y
  let second := splitBridgeCells hδ hδD 0 0
  let elapsed : C(Icc s T, ℝ) → C(Icc (0 : ℝ) (T - s), ℝ) :=
    shiftBridgeTime s (add_zero s) (by ring)
  let mid : C(Icc (0 : ℝ) (t - s), ℝ) → C(Icc s t, ℝ) :=
    shiftBridgeTime (-s) (neg_add_cancel s) (by ring)
  let last : C(Icc (t - s) (T - s), ℝ) → C(Icc t T, ℝ) :=
    shiftBridgeTime (-s) (by ring) (by ring)
  let center : ℝ → ℝ := fun z => z - (x + s / T * (y - x))
  let phys := Prod.map mid (Prod.map (id : ℝ → ℝ) last)
  let suffix := phys ∘ second ∘ elapsed
  let assemble := Prod.map (id : C(Icc (0 : ℝ) s, ℝ) → _) (Prod.map center suffix)
  have mFirst : Measurable first := measurable_splitBridgeCells hs hsT x y
  have mSecond : Measurable second := measurable_splitBridgeCells hδ hδD 0 0
  have mElapsed : Measurable elapsed := measurable_shiftBridgeTime _ _ _
  have mMid : Measurable mid := measurable_shiftBridgeTime _ _ _
  have mLast : Measurable last := measurable_shiftBridgeTime _ _ _
  have mCenter : Measurable center := measurable_id.sub_const _
  have mPhys : Measurable phys := mMid.prodMap (measurable_id.prodMap mLast)
  have mSuffix : Measurable suffix := mPhys.comp (mSecond.comp mElapsed)
  have mAssemble : Measurable assemble := measurable_id.prodMap (mCenter.prodMap mSuffix)
  -- Split the independent centered suffix on the clock starting at zero.
  have hElapsed : (law s T hsT 0 0).map elapsed = law 0 (T - s) (hδ.trans hδD) 0 0 :=
    map_shiftBridgeTime _ _ _ _ _
  have hSecond : (law 0 (T - s) (hδ.trans hδD) 0 0).map second =
      (law 0 (t - s) hδ 0 0).prod (g₂.prod (law (t - s) (T - s) hδD 0 0)) := by
    have hd : T - s - (t - s) = T - t := by ring
    simpa only [sub_self, mul_zero, add_zero, hd, g₂] using map_splitBridgeCells hδ hδD 0 0
  -- Reindex each independent zero-endpoint bridge by its physical cell clock.
  have hMid : (law 0 (t - s) hδ 0 0).map mid = law s t hst 0 0 :=
    map_shiftBridgeTime _ _ _ _ _
  have hLast : (law (t - s) (T - s) hδD 0 0).map last = law t T htT 0 0 :=
    map_shiftBridgeTime _ _ _ _ _
  have hSuffix : (law s T hsT 0 0).map suffix =
      (law s t hst 0 0).prod (g₂.prod (law t T htT 0 0)) := by
    change (law s T hsT 0 0).map (phys ∘ second ∘ elapsed) = _
    rw [← Measure.map_map mPhys (mSecond.comp mElapsed), ← Measure.map_map mSecond mElapsed,
      hElapsed, hSecond]
    change ((law 0 (t - s) hδ 0 0).prod
      (g₂.prod (law (t - s) (T - s) hδD 0 0))).map
        (Prod.map mid (Prod.map id last)) = _
    rw [← Measure.map_prod_map _ _ mMid (measurable_id.prodMap mLast),
      ← Measure.map_prod_map _ _ measurable_id mLast, Measure.map_id, hMid, hLast]
  -- Center the first split value and push the two independent factors through their maps.
  let g := gaussianReal (x + s / T * (y - x)) (Real.toNNReal (s * (T - s) / T))
  have hCenter : g.map center = g₁ := by
    change g.map (· - (x + s / T * (y - x))) = g₁
    rw [gaussianReal_map_sub_const, sub_self]
  have hProduct : (law 0 T hT x y).map (assemble ∘ first) =
      (law 0 s hs 0 0).prod (g₁.prod ((law s t hst 0 0).prod
        (g₂.prod (law t T htT 0 0)))) := by
    rw [← Measure.map_map mAssemble mFirst]
    have hFirst : (law 0 T hT x y).map first =
        (law 0 s hs 0 0).prod (g.prod (law s T hsT 0 0)) :=
      map_splitBridgeCells hs hsT x y
    rw [hFirst]
    change ((law 0 s hs 0 0).prod (g.prod (law s T hsT 0 0))).map
      (Prod.map id (Prod.map center suffix)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (mCenter.prodMap mSuffix),
      ← Measure.map_prod_map _ _ mCenter mSuffix, Measure.map_id, hCenter, hSuffix]
  -- The elapsed suffix is the original path with the first suffix chord removed.
  let Q := fun p => elapsed (first p).2.2
  have hEval (p : C(Icc (0 : ℝ) T, ℝ)) (u : Icc (0 : ℝ) (T - s))
      (v : Icc s T) (huv : s + u.val = v.val) :
      Q p u = p ⟨v.val, hs.le.trans v.property.1, v.property.2⟩ - chord s T hsT (p cs) y v := by
    let j := shiftTime s (add_zero s) (show s + (T - s) = T by ring)
    have hv : j u = v := Subtype.ext huv
    change (first p).2.2 (j u) = _
    rw [hv]
    rfl
  let c := splitTime hδ hδD
  let v : Icc s T := ⟨t, hst.le, htT.le⟩
  let n := fun p : C(Icc (0 : ℝ) T, ℝ) => p ct - chord s T hsT (p cs) y v
  have hInnovation (p : C(Icc (0 : ℝ) T, ℝ)) : Q p c = n p :=
    hEval p c v (by change s + (t - s) = t; ring)
  have hCutHeight (p : C(Icc (0 : ℝ) T, ℝ)) :
      chord s T hsT (p cs) y v + n p = p ct := by
    dsimp only [n]
    ring
  -- Adding the restriction of the first suffix chord gives the actual middle chord.
  have hMiddle (p : C(Icc (0 : ℝ) T, ℝ)) :
      mid (second (Q p)).1 = cut s t hs.le htT.le p - chord s t hst (p cs) (p ct) := by
    ext u
    let j := shiftTime (-s) (neg_add_cancel s) (show -s + t = t - s by ring)
    let eu : Icc (0 : ℝ) (T - s) := ⟨(j u).val, (j u).property.1, (j u).property.2.trans hδD.le⟩
    let pu : Icc s T := ⟨u.val, u.property.1, u.property.2.trans htT.le⟩
    change Q p eu - bridgeChord hδ 0 (Q p c) (j u) =
      p ⟨u.val, hs.le.trans u.property.1,
          u.property.2.trans htT.le⟩ - bridgeChord hst (p cs) (p ct) u
    rw [hEval p eu pu (by change s + (-s + u.val) = u.val; ring), hInnovation,
      shiftTime_bridgeChord hst hδ]
    have hChord := bridgeChord_add_restriction hsT hst le_rfl htT.le (p cs) y 0 (n p) u
    rw [brownianBridgePath_start hsT _ _ _ rfl, add_zero] at hChord
    change _ + _ = bridgeChord hst (p cs) (chord s T hsT (p cs) y v + n p) u at hChord
    rw [hCutHeight p] at hChord
    rw [sub_sub, hChord]
  -- The same restriction and addition identify the chord on the last physical cell.
  have hRight (p : C(Icc (0 : ℝ) T, ℝ)) :
      last (second (Q p)).2.2 = cut t T (hs.trans hst).le le_rfl p - chord t T htT (p ct) y := by
    ext u
    let j := shiftTime (-s) (show -s + t = t - s by ring) (show -s + T = T - s by ring)
    let eu : Icc (0 : ℝ) (T - s) :=
      ⟨(j u).val, hδ.le.trans (j u).property.1, (j u).property.2⟩
    let pu : Icc s T := ⟨u.val, hst.le.trans u.property.1, u.property.2⟩
    change Q p eu - bridgeChord hδD (Q p c) 0 (j u) =
      p ⟨u.val, (hs.trans hst).le.trans u.property.1, u.property.2⟩ - bridgeChord htT (p ct) y u
    rw [hEval p eu pu (by change s + (-s + u.val) = u.val; ring), hInnovation,
      shiftTime_bridgeChord htT hδD]
    have hChord := bridgeChord_add_restriction hsT htT hst.le le_rfl (p cs) y (n p) 0 u
    rw [brownianBridgePath_end hsT _ _ _, add_zero] at hChord
    change _ + _ = bridgeChord htT (chord s T hsT (p cs) y v + n p) y u at hChord
    rw [hCutHeight p] at hChord
    rw [sub_sub, hChord]
  -- The translated cut value is the second innovation in the stated coordinates.
  have hValue (p : C(Icc (0 : ℝ) T, ℝ)) :
      (second (Q p)).2.1 = p ct - (p cs + (t - s) / (T - s) * (y - p cs)) := by
    change Q p c = _
    rw [hInnovation]
    exact congrArg (p ct - ·) (bridgeChord_apply hsT (p cs) y v)
  -- Identify the measurable composition with the tuple of physical observables.
  refine (congrArg (fun f => (law 0 T hT x y).map f) ?_).trans hProduct
  funext p
  symm
  change ((first p).1, (center (first p).2.1,
    (mid (second (Q p)).1, ((second (Q p)).2.1, last (second (Q p)).2.2)))) = _
  rw [hMiddle, hRight, hValue]
  rfl

end PathLaws.DL
