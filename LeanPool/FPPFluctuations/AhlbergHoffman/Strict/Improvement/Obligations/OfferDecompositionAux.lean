/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecompositionAuxGeom

/-!
# Helpers for `offerDecomposition`: the real terms of the offer price

Source: Part V, Section 9.3. The offer price (`offerPrice`) is the sum `termA + ∑ links + termB` of
two real
terms (the end terms) and the `EReal` sum of the links. Here the end terms are decomposed, using the
agreement of
the walks of `G` in the two completions, into corrected costs and gauge differences at common
vertices
(`termA_eq`, `termB_eq`), the pieces that `costBounds` bounds in mean.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.OfferDecompositionAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n)

/-- The real terms of the offer price at the left end: `G` from `c_t` to `b_l`, the wall `l` to the
row center. Here
`wP` is the primary world, `wO` the alternative one and `sh` the shift of the occurrences of `G` at
  `t`. -/
noncomputable def termA (φ : ℝ) (t : ℤ) (wP wO : World π.U (Bool × ℤ)) (sh : ℝ) (gt wt gl wl : ℤ) :
ℝ :=
  gaugeAt π (wall g n φ t) wP wt +
    forwardExcess f.h n wO.1 (copyWalk π (longRoad g n) wO) ((gt : ℝ) + sh) gl -
    gaugeAt π (wall g n φ (t + 1)) wO wl +
    correctedCost π (wall g n φ (t + 1)) wO (wl : ℝ)
      (wallCenter π φ (t + 1) (offerRowIndex t (t + 1)) wO)

/-- The intermediate wall terms of the offer price. -/
noncomputable def midTerms (φ : ℝ) (t _u : ℤ) (wO : World π.U (Bool × ℤ)) (j : ℤ) : ℝ :=
  correctedCost π (wall g n φ j) wO (wallCenter π φ j (offerRowIndex t (j - 1)) wO)
    (wallCenter π φ j (offerRowIndex t j) wO)

/-- The real terms of the offer price at the right end: the wall `k` from the last row center to
`b_k`, and `G` from
`b_k` to `c_{u'}`. -/
noncomputable def termB (φ : ℝ) (t u : ℤ) (wP wO : World π.U (Bool × ℤ)) (sh : ℝ) (gk wk gu wu : ℤ)
: ℝ :=
  (∑ j ∈ Finset.Ico (t + 1 + 1) (u - 1), midTerms π φ t u wO j) +
    correctedCost π (wall g n φ (u - 1)) wO
      (wallCenter π φ (u - 1) (offerRowIndex t (u - 1 - 1)) wO) (wk : ℝ) +
    gaugeAt π (wall g n φ (u - 1)) wO wk +
    forwardExcess f.h n wO.1 (copyWalk π (longRoad g n) wO) gk ((gu : ℝ) + sh) -
    gaugeAt π (wall g n φ u) wP wu

/-- The agreement of the walk, position, gauge and forward excess of `G` in the worlds `wP` and `wO`
near the level
`e` after the shift `sh` (the conclusion of `longRoad_offer_agree`). -/
def Agree (wP wO : World π.U (Bool × ℤ)) (e sh : ℝ) : Prop :=
  ∀ u : ℝ, e - 2 ≤ (copyWalk π (longRoad g n) wP).val.2 u → (copyWalk π (longRoad g n) wP).val.2 u ≤
      e +
  2 →
    (copyWalk π (longRoad g n) wO).val.2 (u + sh) = (copyWalk π (longRoad g n) wP).val.2 u ∧
    walkPoint (copyWalk π (longRoad g n) wO) (u + sh) = walkPoint (copyWalk π (longRoad g n) wP) u ∧
    gaugeAt π (longRoad g n) wO (u + sh) = gaugeAt π (longRoad g n) wP u ∧
    ∀ u' : ℝ, u ≤ u' → (copyWalk π (longRoad g n) wP).val.2 u' ≤ e + 2 →
      forwardExcess f.h n wO.1 (copyWalk π (longRoad g n) wO) (u + sh) (u' + sh) =
        forwardExcess f.h n wP.1 (copyWalk π (longRoad g n) wP) u u'

/-- At the left end: the occurrence `gl - sh` of `G` in the primary world is after `gt` and has the
clock of `gl`
in the alternative world, and `termA` splits into two gauge differences, a corrected cost of `G`
  and a corrected cost
of the wall. -/
theorem left_end (φ : ℝ) (t : ℤ) (wP wO : World π.U (Bool × ℤ)) (sh : ℝ) (gt wt gl wl : ℤ) (ε : ℝ)
    (hε : ε < 1 / 2) (hag : Agree π wP wO (t : ℝ) sh)
    (hgt : |(copyWalk π (longRoad g n) wP).val.2 gt - t| ≤ ε)
    (hgl : |(copyWalk π (longRoad g n) wO).val.2 gl - ((t : ℝ) + 1)| ≤ ε) :
    (gt : ℝ) ≤ (gl : ℝ) - sh ∧
      (copyWalk π (longRoad g n) wP).val.2 ((gl : ℝ) - sh) =
          (copyWalk π (longRoad g n) wO).val.2 gl ∧
      termA π φ t wP wO sh gt wt gl wl =
        (gaugeAt π (wall g n φ t) wP wt - gaugeAt π (longRoad g n) wP gt) +
        correctedCost π (longRoad g n) wP gt ((gl : ℝ) - sh) +
        (gaugeAt π (longRoad g n) wO gl - gaugeAt π (wall g n φ (t + 1)) wO wl) +
        correctedCost π (wall g n φ (t + 1)) wO (wl : ℝ)
          (wallCenter π φ (t + 1) (offerRowIndex t (t + 1)) wO) := by
  have hgt' := abs_le.1 hgt
  have hgl' := abs_le.1 hgl
  have hwin :=
    clock_window (copyWalk π (longRoad g n) wP) (copyWalk π (longRoad g n) wO) sh
      (t : ℝ) (gl : ℝ)
    (fun u h1 h2 => (hag u h1 h2).1) (by linarith) (by linarith)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hag ((gl : ℝ) - sh) hwin.1 hwin.2
  rw [sub_add_cancel] at hc1 hc2 hc3 hc4
  have hord : (gt : ℝ) ≤ (gl : ℝ) - sh := by
    by_contra hlt
    have hlt := not_le.1 hlt
    have hm := (copyWalk π (longRoad g n) wP).property.2.1 hlt.le
    linarith
  refine ⟨hord, hc1.symm, ?_⟩
  have hfe' := (hag (gt : ℝ) (by linarith) (by linarith)).2.2.2 ((gl : ℝ) - sh) hord hwin.2
  rw [sub_add_cancel] at hfe'
  unfold termA correctedCost signedExcess
  simp only [hord, ↓reduceIte]
  rw [hfe', hc3]
  ring

/-- At the right end: the occurrence `gk - sh` of `G` in the primary world is before `gu` and has
the clock of `gk` in
the alternative world, and `termB` splits into the sum of the intermediate corrected costs,
  two corrected costs of the
walls and `G` and two gauge differences. -/
theorem right_end (φ : ℝ) (t u : ℤ) (wP wO : World π.U (Bool × ℤ)) (sh : ℝ) (gk wk gu wu : ℤ) (ε :
ℝ)
    (hε : ε < 1 / 2) (hag : Agree π wP wO (u : ℝ) sh)
    (hgu : |(copyWalk π (longRoad g n) wP).val.2 gu - u| ≤ ε)
    (hgk : |(copyWalk π (longRoad g n) wO).val.2 gk - ((u : ℝ) - 1)| ≤ ε) :
    (gk : ℝ) - sh ≤ (gu : ℝ) ∧
      (copyWalk π (longRoad g n) wP).val.2 ((gk : ℝ) - sh) =
          (copyWalk π (longRoad g n) wO).val.2 gk ∧
      termB π φ t u wP wO sh gk wk gu wu =
        (∑ j ∈ Finset.Ico (t + 1 + 1) (u - 1), midTerms π φ t u wO j) +
        correctedCost π (wall g n φ (u - 1)) wO
          (wallCenter π φ (u - 1) (offerRowIndex t (u - 1 - 1)) wO) (wk : ℝ) +
        (gaugeAt π (wall g n φ (u - 1)) wO wk - gaugeAt π (longRoad g n) wO gk) +
        correctedCost π (longRoad g n) wP ((gk : ℝ) - sh) gu +
        (gaugeAt π (longRoad g n) wP gu - gaugeAt π (wall g n φ u) wP wu) := by
  have hgu' := abs_le.1 hgu
  have hgk' := abs_le.1 hgk
  have hwin :=
    clock_window (copyWalk π (longRoad g n) wP) (copyWalk π (longRoad g n) wO) sh
      (u : ℝ) (gk : ℝ)
    (fun u h1 h2 => (hag u h1 h2).1) (by linarith) (by linarith)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hag ((gk : ℝ) - sh) hwin.1 hwin.2
  rw [sub_add_cancel] at hc1 hc2 hc3 hc4
  have hord : (gk : ℝ) - sh ≤ (gu : ℝ) := by
    by_contra hlt
    have hlt := not_le.1 hlt
    have hm := (copyWalk π (longRoad g n) wP).property.2.1 hlt.le
    linarith
  refine ⟨hord, hc1.symm, ?_⟩
  have hfe' := hc4 (gu : ℝ) hord (by linarith)
  unfold termB correctedCost signedExcess
  simp only [hord, ↓reduceIte]
  rw [hfe', hc3]
  ring

/-! ### The offer price as a sum of real terms and links -/

/-- With the four nodes present, the offer price is the sum of the two real end terms and the
`EReal` sum of the
links. -/
theorem offerPrice_eq (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) (t u : ℤ)
    (hpe : pairEnds L m c = (t, u)) (gt wt gu wu gl wl gk wk : ℤ)
    (hnt : primaryNode π L φ t x = some (gt, wt)) (hnu : primaryNode π L φ u x = some (gu, wu))
    (hnl : offerNode π L φ m c (t + 1) x = some (gl, wl))
    (hnk : offerNode π L φ m c (u - 1) x = some (gk, wk)) :
    offerPrice π L φ m c x =
      ((termA π φ t (completionWorld π L .primary x) (completionWorld π L (.offer m c) x)
          (longShift π L (.offer m c) t x) gt wt gl wl : ℝ) : EReal) +
        (∑ j ∈ Finset.Ico (t + 1) (u - 1),
          link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x)) +
        ((termB π φ t u (completionWorld π L .primary x) (completionWorld π L (.offer m c) x)
          (longShift π L (.offer m c) u x) gk wk gu wu : ℝ) : EReal) := by
  simp only [offerPrice, hpe, hnt, hnu, hnl, hnk]
  rfl

/-- The offer cost minus the sum of the real links is the sum of the real end terms, divided by `β`.
-/
theorem offerCost_sub (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) (t u : ℤ)
    (hpe : pairEnds L m c = (t, u)) (gt wt gu wu gl wl gk wk : ℤ)
    (hnt : primaryNode π L φ t x = some (gt, wt)) (hnu : primaryNode π L φ u x = some (gu, wu))
    (hnl : offerNode π L φ m c (t + 1) x = some (gl, wl))
    (hnk : offerNode π L φ m c (u - 1) x = some (gk, wk))
    (hlinks : ∀ j ∈ Finset.Ico (t + 1) (u - 1),
      link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x) ≠ ⊤ ∧
      link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x) ≠ ⊥) :
    offerCost π L φ m c x -
        (∑ j ∈ Finset.Ico (t + 1) (u - 1),
          (link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x)).toReal) / π.value =
      (termA π φ t (completionWorld π L .primary x) (completionWorld π L (.offer m c) x)
          (longShift π L (.offer m c) t x) gt wt gl wl +
        termB π φ t u (completionWorld π L .primary x) (completionWorld π L (.offer m c) x)
          (longShift π L (.offer m c) u x) gk wk gu wu) / π.value := by
  unfold offerCost
  rw [offerPrice_eq π L φ m c x t u hpe gt wt gu wu gl wl gk wk hnt hnu hnl hnk,
    sum_eq_coe_sum_toReal _ _ hlinks, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
  ring

/-! ### Accessors of the majorant -/

/-- The clock of the wall `W_j` at the row center `c_{j,k}` is the level `y_k - j s - φ`. -/
theorem clock_wallCenter (φ : ℝ) (j k : ℤ) (w : World π.U (Bool × ℤ)) :
    (copyWalk π (wall g n φ j) w).val.2 (wallCenter π φ j k w) = rowHeight g k - (j : ℝ) *
        (g.s : ℝ) -
    φ :=
  Roads.clock_cutParameter _ _

variable {π}

/-- The majorant bounds the corrected costs of `G` on its window. -/
theorem Majorant.cc_long {w : World π.U (Bool × ℤ)} {φ : ℝ} {t u : ℤ} {K : ℝ} {U : ℝ≥0∞}
    (h : Majorant π w (winSet g n φ t u) (winLo t K) (winHi u K) U) {a b : ℝ}
    (ha1 : (t : ℝ) - 1 ≤ (copyWalk π (longRoad g n) w).val.2 a)
    (ha2 : (copyWalk π (longRoad g n) w).val.2 a ≤ (u : ℝ) + 1)
    (hb1 : (t : ℝ) - 1 ≤ (copyWalk π (longRoad g n) w).val.2 b)
    (hb2 : (copyWalk π (longRoad g n) w).val.2 b ≤ (u : ℝ) + 1) :
    ENNReal.ofReal |correctedCost π (longRoad g n) w a b| ≤ U :=
  h.1 _ (long_mem_winSet φ t u) a b (by rw [winLo_long]; exact ha1) (by rw [winHi_long]; exact ha2)
    (by rw [winLo_long]; exact hb1) (by rw [winHi_long]; exact hb2)

/-- The majorant bounds the corrected costs of the wall `W_j`, `t ≤ j ≤ u`, on its window. -/
theorem Majorant.cc_wall {w : World π.U (Bool × ℤ)} {φ : ℝ} {t u : ℤ} {K : ℝ} {U : ℝ≥0∞}
    (h : Majorant π w (winSet g n φ t u) (winLo t K) (winHi u K) U) {j : ℤ} (hj : j ∈ Finset.Icc t
    u)
    {a b : ℝ}
    (ha1 : -K ≤ (copyWalk π (wall g n φ j) w).val.2 a) (ha2 : (copyWalk π (wall g n φ j) w).val.2 a
        ≤ K)
    (hb1 : -K ≤ (copyWalk π (wall g n φ j) w).val.2 b) (hb2 : (copyWalk π (wall g n φ j) w).val.2 b
        ≤ K)
    :
    ENNReal.ofReal |correctedCost π (wall g n φ j) w a b| ≤ U :=
  h.1 _ (wall_mem_winSet φ hj) a b (by rw [winLo_wall]; exact ha1) (by rw [winHi_wall]; exact ha2)
    (by rw [winLo_wall]; exact hb1) (by rw [winHi_wall]; exact hb2)

/-- The majorant bounds the difference of the gauges of the wall `W_j` and of `G` at a common point.
-/
theorem Majorant.gauge_wall_long {w : World π.U (Bool × ℤ)} {φ : ℝ} {t u : ℤ} {K : ℝ} {U : ℝ≥0∞}
    (h : Majorant π w (winSet g n φ t u) (winLo t K) (winHi u K) U) {j : ℤ} (hj : j ∈ Finset.Icc t
    u)
    {a b : ℝ}
    (ha1 : -K ≤ (copyWalk π (wall g n φ j) w).val.2 a) (ha2 : (copyWalk π (wall g n φ j) w).val.2 a
        ≤ K)
    (hb1 : (t : ℝ) - 1 ≤ (copyWalk π (longRoad g n) w).val.2 b)
    (hb2 : (copyWalk π (longRoad g n) w).val.2 b ≤ (u : ℝ) + 1)
    (hw : walkPoint (copyWalk π (wall g n φ j) w) a = walkPoint (copyWalk π (longRoad g n) w) b) :
    ENNReal.ofReal |gaugeAt π (wall g n φ j) w a - gaugeAt π (longRoad g n) w b| ≤ U :=
  h.2 _ (wall_mem_winSet φ hj) _ (long_mem_winSet φ t u) a b (by rw [winLo_wall]; exact ha1)
    (by rw [winHi_wall]; exact ha2) (by rw [winLo_long]; exact hb1) (by rw [winHi_long]; exact hb2)
    hw

/-- The majorant bounds the difference of the gauges of `G` and of the wall `W_j` at a common point.
-/
theorem Majorant.gauge_long_wall {w : World π.U (Bool × ℤ)} {φ : ℝ} {t u : ℤ} {K : ℝ} {U : ℝ≥0∞}
    (h : Majorant π w (winSet g n φ t u) (winLo t K) (winHi u K) U) {j : ℤ} (hj : j ∈ Finset.Icc t
    u)
    {a b : ℝ}
    (ha1 : (t : ℝ) - 1 ≤ (copyWalk π (longRoad g n) w).val.2 a)
    (ha2 : (copyWalk π (longRoad g n) w).val.2 a ≤ (u : ℝ) + 1)
    (hb1 : -K ≤ (copyWalk π (wall g n φ j) w).val.2 b) (hb2 : (copyWalk π (wall g n φ j) w).val.2 b
        ≤ K)
    (hw : walkPoint (copyWalk π (longRoad g n) w) a = walkPoint (copyWalk π (wall g n φ j) w) b) :
    ENNReal.ofReal |gaugeAt π (longRoad g n) w a - gaugeAt π (wall g n φ j) w b| ≤ U :=
  h.2 _ (long_mem_winSet φ t u) _ (wall_mem_winSet φ hj) a b (by rw [winLo_long]; exact ha1)
    (by rw [winHi_long]; exact ha2) (by rw [winLo_wall]; exact hb1) (by rw [winHi_wall]; exact hb2)
    hw

/-! ### The pointwise bound -/

/-- The left end term of the offer price is bounded by two majorants in the primary and two in the
alternative
world. -/
theorem left_bound (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (L : ℕ) (hL : 1 ≤ L) (t u : ℤ)
    (hu0 : t + 2 ≤ u) (hu : u - t ≤ 36 * L)
    (wP wO : World π.U (Bool × ℤ)) (sh₁ : ℝ) (gt wt gl wl : ℤ)
    (hnt : NodeFacts π φ t wP gt wt) (hnl : NodeFacts π φ (t + 1) wO gl wl)
    (ha1 : Agree π wP wO (t : ℝ) sh₁) (UP UO : ℝ≥0∞)
    (hP : Majorant π wP (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) UP)
    (hO : Majorant π wO (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) UO) :
    ENNReal.ofReal |termA π φ t wP wO sh₁ gt wt gl wl| ≤ UP + UP + UO + UO := by
  have hs0 : 0 < (g.s : ℝ) := CommonPointExistsAux.s_pos' g
  have hs1 : (g.s : ℝ) < 1 / 4 := CommonPointExistsAux.s_lt' g
  set ε : ℝ := 6 * ((g.s : ℝ) / 1000) with hε
  have hε1 : ε < 1 / 2 := by rw [hε]; linarith
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hK : (3 / 2 : ℝ) ≤ 10 * L := by linarith
  have hu0' : (t : ℝ) + 2 ≤ u := by exact_mod_cast hu0
  obtain ⟨-, hv_t, hG_t, hW_t⟩ := hnt
  obtain ⟨-, hv_l, hG_l, hW_l⟩ := hnl
  push_cast at hG_l
  have hG_t' := abs_le.1 hG_t
  have hG_l' := abs_le.1 hG_l
  have hW_t' := abs_le.1 hW_t
  have hW_l' := abs_le.1 hW_l
  obtain ⟨-, hclk1, hA⟩ := left_end π φ t wP wO sh₁ gt wt gl wl ε hε1 ha1 hG_t hG_l
  have hjt : t ∈ Finset.Icc t u := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hjl : t + 1 ∈ Finset.Icc t u := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have b1 : ENNReal.ofReal |gaugeAt π (wall g n φ t) wP wt - gaugeAt π (longRoad g n) wP gt| ≤ UP :=
    hP.gauge_wall_long hjt (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [Roads.walkPoint_int, Roads.walkPoint_int, hv_t])
  have b2 : ENNReal.ofReal |correctedCost π (longRoad g n) wP gt ((gl : ℝ) - sh₁)| ≤ UP :=
    hP.cc_long (by linarith) (by linarith) (by rw [hclk1]; linarith) (by rw [hclk1]; linarith)
  have b3 : ENNReal.ofReal |gaugeAt π (longRoad g n) wO gl - gaugeAt π (wall g n φ (t + 1)) wO wl| ≤
  UO :=
    hO.gauge_long_wall hjl (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [Roads.walkPoint_int, Roads.walkPoint_int, hv_l])
  have b4 : ENNReal.ofReal |correctedCost π (wall g n φ (t + 1)) wO (wl : ℝ)
      (wallCenter π φ (t + 1) (offerRowIndex t (t + 1)) wO)| ≤ UO := by
    have h := abs_le.1 (level_bound g L hL φ hφ0 hφ1 t u (t + 1) (t + 1) hu (le_refl _) (by omega)
    (by omega)
      le_rfl)
    exact hO.cc_wall hjl (by linarith) (by linarith)
      (by rw [clock_wallCenter]; linarith) (by rw [clock_wallCenter]; linarith)
  rw [hA]
  exact (ofReal_abs_add4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add b1 b2) b3) b4)

/-- The intermediate wall terms of the offer price are bounded by `36 L` majorants of the
alternative world.
-/
theorem mid_bound (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (L : ℕ) (hL : 1 ≤ L) (t u : ℤ)
    (_hu0 : t + 2 ≤ u) (hu : u - t ≤ 36 * L) (wO : World π.U (Bool × ℤ)) (UO : ℝ≥0∞)
    (hO : Majorant π wO (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) UO) :
    ENNReal.ofReal |∑ j ∈ Finset.Ico (t + 1 + 1) (u - 1), midTerms π φ t u wO j| ≤
      ((36 * L : ℕ) : ℝ≥0∞) * UO := by
  have b5 : ∀ j ∈ Finset.Ico (t + 1 + 1) (u - 1), ENNReal.ofReal |midTerms π φ t u wO j| ≤ UO := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjm : j ∈ Finset.Icc t u := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h1 := abs_le.1 (level_bound g L hL φ hφ0 hφ1 t u j (j - 1) hu (by omega) (by omega) le_rfl
      (by omega))
    have h2 := abs_le.1 (level_bound g L hL φ hφ0 hφ1 t u j j hu (by omega) (by omega) (by omega)
    le_rfl)
    exact hO.cc_wall hjm (by rw [clock_wallCenter]; linarith) (by rw [clock_wallCenter]; linarith)
      (by rw [clock_wallCenter]; linarith) (by rw [clock_wallCenter]; linarith)
  refine (ofReal_abs_sum_le _ _ UO b5).trans ?_
  have hcard : ((Finset.Ico (t + 1 + 1) (u - 1)).card : ℝ≥0∞) ≤ ((36 * L : ℕ) : ℝ≥0∞) := by
    rw [Int.card_Ico]
    exact_mod_cast (by omega : (u - 1 - (t + 1 + 1)).toNat ≤ 36 * L)
  gcongr

/-- The right end term of the offer price. -/
theorem right_bound (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (L : ℕ) (hL : 1 ≤ L) (t u : ℤ)
    (hu0 : t + 2 ≤ u) (hu : u - t ≤ 36 * L)
    (wP wO : World π.U (Bool × ℤ)) (sh₂ : ℝ) (gk wk gu wu : ℤ)
    (hnu : NodeFacts π φ u wP gu wu) (hnk : NodeFacts π φ (u - 1) wO gk wk)
    (ha2 : Agree π wP wO (u : ℝ) sh₂) (UP UO : ℝ≥0∞)
    (hP : Majorant π wP (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) UP)
    (hO : Majorant π wO (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) UO) :
    ENNReal.ofReal |termB π φ t u wP wO sh₂ gk wk gu wu| ≤
      ((36 * L : ℕ) : ℝ≥0∞) * UO + UO + UO + UP + UP := by
  have hs0 : 0 < (g.s : ℝ) := CommonPointExistsAux.s_pos' g
  have hs1 : (g.s : ℝ) < 1 / 4 := CommonPointExistsAux.s_lt' g
  set ε : ℝ := 6 * ((g.s : ℝ) / 1000) with hε
  have hε1 : ε < 1 / 2 := by rw [hε]; linarith
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hK : (3 / 2 : ℝ) ≤ 10 * L := by linarith
  have hu0' : (t : ℝ) + 2 ≤ u := by exact_mod_cast hu0
  have hu' : (u : ℝ) - t ≤ 36 * L := by exact_mod_cast hu
  obtain ⟨-, hv_u, hG_u, hW_u⟩ := hnu
  obtain ⟨-, hv_k, hG_k, hW_k⟩ := hnk
  push_cast at hG_k
  have hG_u' := abs_le.1 hG_u
  have hG_k' := abs_le.1 hG_k
  have hW_u' := abs_le.1 hW_u
  have hW_k' := abs_le.1 hW_k
  obtain ⟨-, hclk2, hB⟩ := right_end π φ t u wP wO sh₂ gk wk gu wu ε hε1 ha2 hG_u hG_k
  have hjk : u - 1 ∈ Finset.Icc t u := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hju : u ∈ Finset.Icc t u := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have b6 : ENNReal.ofReal |correctedCost π (wall g n φ (u - 1)) wO
      (wallCenter π φ (u - 1) (offerRowIndex t (u - 1 - 1)) wO) (wk : ℝ)| ≤ UO := by
    have h := abs_le.1 (level_bound g L hL φ hφ0 hφ1 t u (u - 1) (u - 1 - 1) hu (by omega) le_rfl
    (by omega)
      (by omega))
    exact hO.cc_wall hjk (by rw [clock_wallCenter]; linarith) (by rw [clock_wallCenter]; linarith)
      (by linarith) (by linarith)
  have b7 : ENNReal.ofReal |gaugeAt π (wall g n φ (u - 1)) wO wk - gaugeAt π (longRoad g n) wO gk| ≤
  UO :=
    hO.gauge_wall_long hjk (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [Roads.walkPoint_int, Roads.walkPoint_int, hv_k])
  have b8 : ENNReal.ofReal |correctedCost π (longRoad g n) wP ((gk : ℝ) - sh₂) gu| ≤ UP :=
    hP.cc_long (by rw [hclk2]; linarith) (by rw [hclk2]; linarith) (by linarith) (by linarith)
  have b9 : ENNReal.ofReal |gaugeAt π (longRoad g n) wP gu - gaugeAt π (wall g n φ u) wP wu| ≤ UP :=
    hP.gauge_long_wall hju (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [Roads.walkPoint_int, Roads.walkPoint_int, hv_u])
  have b5 := mid_bound φ hφ0 hφ1 L hL t u hu0 hu wO UO hO
  rw [hB]
  exact (ofReal_abs_add5 _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add (add_le_add b5 b6) b7)
  b8) b9)

/-- The arithmetic of the final majorant. -/
theorem final_arith (L : ℕ) (UP UO : ℝ≥0∞) :
    (UP + UP + UO + UO) + (((36 * L : ℕ) : ℝ≥0∞) * UO + UO + UO + UP + UP) ≤
      ((36 * L + 4 : ℕ) : ℝ≥0∞) * (UP + UO) := by
  have h4 : (4 : ℝ≥0∞) ≤ ((36 * L + 4 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 4 ≤ 36 * L + 4)
  calc (UP + UP + UO + UO) + (((36 * L : ℕ) : ℝ≥0∞) * UO + UO + UO + UP + UP)
      = 4 * UP + (((36 * L : ℕ) : ℝ≥0∞) + 4) * UO := by ring
    _ ≤ ((36 * L + 4 : ℕ) : ℝ≥0∞) * UP + ((36 * L + 4 : ℕ) : ℝ≥0∞) * UO := by
        refine add_le_add (mul_le_mul_left h4 _) (le_of_eq ?_)
        push_cast; ring
    _ = ((36 * L + 4 : ℕ) : ℝ≥0∞) * (UP + UO) := by ring

/-- The pointwise bound for the real end terms of the offer price: given the nodes, the agreement of
`G` near the two
ends and the majorants `UP`, `UO` of `costBounds` in the primary and the alternative world for the
  family `winSet`,
the end terms are bounded by `(36 L + 4) (UP + UO)`. -/
theorem pointwise_bound (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (L : ℕ) (hL : 1 ≤ L) (t u : ℤ)
    (hu0 : t + 2 ≤ u) (hu : u - t ≤ 36 * L)
    (wP wO : World π.U (Bool × ℤ)) (sh₁ sh₂ : ℝ) (gt wt gu wu gl wl gk wk : ℤ)
    (hnt : NodeFacts π φ t wP gt wt) (hnu : NodeFacts π φ u wP gu wu)
    (hnl : NodeFacts π φ (t + 1) wO gl wl) (hnk : NodeFacts π φ (u - 1) wO gk wk)
    (ha1 : Agree π wP wO (t : ℝ) sh₁) (ha2 : Agree π wP wO (u : ℝ) sh₂) (UP UO : ℝ≥0∞)
    (hP : Majorant π wP (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) UP)
    (hO : Majorant π wO (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) UO) :
    ENNReal.ofReal |termA π φ t wP wO sh₁ gt wt gl wl + termB π φ t u wP wO sh₂ gk wk gu wu| ≤
      ((36 * L + 4 : ℕ) : ℝ≥0∞) * (UP + UO) :=
  (ofReal_abs_add_le _ _).trans
    ((add_le_add (left_bound φ hφ0 hφ1 L hL t u hu0 hu wP wO sh₁ gt wt gl wl hnt hnl ha1 UP UO hP
    hO)
      (right_bound φ hφ0 hφ1 L hL t u hu0 hu wP wO sh₂ gk wk gu wu hnu hnk ha2 UP UO hP hO)).trans
        (final_arith L UP UO))

end AhlbergHoffman.Strict.Improvement.OfferDecompositionAux
