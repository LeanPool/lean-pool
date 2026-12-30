/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkGeometryAuxInterpolation

/-!
Geometry of the alternative block walk on the good event.
There are at most `72 L + 3` pieces, each bounded by `(36 L + 6) s`.
Drawdown bounds add under concatenation, giving a constant uniform in the geometry and in `s`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux

open BlockWalkChainAux WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem pairEnds_upper (L : ℕ) (m : ℤ) (c : Fin 4) :
    (pairEnds L m c).2 - (pairEnds L m c).1 ≤ 36 * (L : ℤ) := by
  have hc : ((c.val % 2 : ℕ) : ℤ) ≤ 1 := by omega
  have h0 : (0 : ℤ) ≤ ((c.val / 2 : ℕ) : ℤ) := by positivity
  have hL : (0 : ℤ) ≤ L := by positivity
  have h1 := mul_le_mul_of_nonneg_left hc (show (0 : ℤ) ≤ 12 * L by positivity)
  have h2 := mul_nonneg h0 (show (0 : ℤ) ≤ 12 * L by positivity)
  unfold pairEnds blockLength blockShift
  simp only
  nlinarith only [h1, h2]

theorem height_bound (g : RoadGeometry f) (t j : ℤ) {D H : ℝ} (hD : 0 ≤ D)
    (hj : |(j : ℝ) - t| ≤ D)
    (hH : |H - (offerRow g t (j : ℝ) - (g.s : ℝ) * j)| ≤ 2 * (g.s : ℝ)) :
    |H| ≤ (D + 3) * (g.s : ℝ) := by
  have hr := row_abs g t j hD hj
  calc |H| = |(H - (offerRow g t (j : ℝ) - (g.s : ℝ) * j)) +
      (offerRow g t (j : ℝ) - (g.s : ℝ) * j)| := by ring_nf
       _ ≤ _ := abs_add_le _ _
       _ ≤ (D + 3) * (g.s : ℝ) := by linarith

/-- A bound for the whole alternative walk on the good event. Constants depend only on the block
length.
-/
theorem offer_bounds {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {m : ℤ} {c : Fin 4}
    {x : World π.U BlockLabel} (ctx : OfferCtx π L φ m c x) {w : AnyWalk}
    (hw : offerBlockWalk π L φ m c x = some w) :
    Bounds (coord g n 0) (coord g n 1)
      (((72 * (L : ℝ) + 3) * (36 * (L : ℝ) + 6)) * (g.s : ℝ)) w := by
  obtain ⟨gt, wt, hnt⟩ := ctx.prim.node (pairEnds L m c).1
  obtain ⟨gu, wu, hnu⟩ := ctx.prim.node (pairEnds L m c).2
  obtain ⟨gl, wl, hnl⟩ := ctx.nodeL
  obtain ⟨gk, wk, hnk⟩ := ctx.nodeK
  choose T hT using fun j => ctx.minimizer j (offerRowIndex (pairEnds L m c).1 j)
  obtain ⟨hlt1, -⟩ := g1_facts ctx hnt hnl
  obtain ⟨hlt2, -⟩ := g2_facts ctx hnu hnk
  obtain ⟨G1, hG1⟩ : ∃ G1 : AnyWalk, occSegment (copyWalk π (longRoad g n) (completionWorld π L
    (.offer m c) x))
      (gt + ⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋) gl = some G1 := by
    obtain ⟨v, hv⟩ := occSegment_eq_some _ hlt1
    exact ⟨_, hv⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : AnyWalk, occSegment (copyWalk π (longRoad g n) (completionWorld π L
    (.offer m c) x))
      gk (gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋) = some G2 := by
    obtain ⟨v, hv⟩ := occSegment_eq_some _ hlt2
    exact ⟨_, hv⟩
  have hWex : ∀ i : ℤ, ∃ W : AnyWalk, occSegment (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 +
    i))
      (completionWorld π L (.offer m c) x)) (entI T wl i) (T ((pairEnds L m c).1 + 1 + i)).1 =
        some W := by
    intro i
    obtain ⟨v, hv⟩ := occSegment_eq_some _ (entI_le T ctx hnl hT i)
    exact ⟨_, hv⟩
  choose W hW using hWex
  obtain ⟨Wl, hWl⟩ : ∃ Wl : AnyWalk, occSegment (copyWalk π (wall g n φ ((pairEnds L m c).2 - 1))
      (completionWorld π L (.offer m c) x)) (T ((pairEnds L m c).2 - 1 - 1)).2.1 wk = some Wl := by
    obtain ⟨v, hv⟩ := occSegment_eq_some _ (last_order T ctx hnk hT)
    exact ⟨_, hv⟩
  unfold offerBlockWalk at hw
  rw [hnt, hnu, hnl, hnk] at hw
  dsimp only at hw
  rw [hG1, hG2] at hw
  simp only [Option.bind_some] at hw
  rw [mapM_eq_some_of _ (fun i : ℤ => [W i, (⟨_, _, (T ((pairEnds L m c).1 + 1 + i)).2.2⟩ :
    AnyWalk)])] at hw
  · simp only [Option.bind_some] at hw
    rw [hT] at hw
    simp only [Option.bind_some] at hw
    rw [hWl] at hw
    simp only [Option.bind_some] at hw
    rw [range_cast_eq, List.map_map] at hw
    let N := ((pairEnds L m c).2 - 1 - ((pairEnds L m c).1 + 1)).toNat
    let D : ℝ := 36 * (L : ℝ) + 1
    let B : ℝ := (D + 5) * (g.s : ℝ)
    have hs := s_pos_real g
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hB : 0 ≤ B := mul_nonneg (by linarith) hs.le
    have hgap := pairEnds_gap (L := L) (by have := ctx.bigL; omega) m c
    have hupper := pairEnds_upper L m c
    have hN : (N : ℤ) = (pairEnds L m c).2 - 1 - ((pairEnds L m c).1 + 1) :=
      Int.toNat_of_nonneg (by have := ctx.bigL; omega)
    have hNbound : (N : ℝ) ≤ 36 * (L : ℝ) := by exact_mod_cast (show (N : ℤ) ≤ 36 * L by omega)
    have hidx : ∀ j : ℤ, (pairEnds L m c).1 ≤ j → j ≤ (pairEnds L m c).2 → |(j : ℝ) - (pairEnds L m
      c).1| ≤ D := by
      intro j hj1 hj2
      have hj1' : ((pairEnds L m c).1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hj2' : (j : ℝ) - (pairEnds L m c).1 ≤ 36 * (L : ℝ) := by exact_mod_cast (show j -
        (pairEnds L m c).1 ≤ 36 * L by omega)
      rw [abs_le]
      constructor <;> dsimp [D] <;> linarith
    have hTolerance : 2 * tol g ≤ B := by
      dsimp [B, tol]
      nlinarith only [hD, hs]
    have hlong1 := (long_bounds π _ ctx.long hG1).mono hTolerance
    have hlong2 := (long_bounds π _ ctx.long hG2).mono hTolerance
    have hmid : ∀ i : ℕ, i < N →
        Bounds (coord g n 0) (coord g n 1) B (W (i : ℤ)) ∧
        Bounds (coord g n 0) (coord g n 1) B (⟨_, _, (T ((pairEnds L m c).1 + 1 + (i : ℤ))).2.2⟩ :
          AnyWalk) := by
      intro i hi
      have hj := hidx ((pairEnds L m c).1 + 1 + i) (by omega) (by omega)
      have he := entI_height T ctx hnl hT (i : ℤ)
      have ha := (offer_crossing_heights T ctx hT ((pairEnds L m c).1 + 1 + i)).1
      have he' : |hgt π φ ((pairEnds L m c).1 + 1 + i) (completionWorld π L (.offer m c) x) (entI T
        wl i : ℝ)| ≤ (D + 3) * (g.s : ℝ) := by
        apply height_bound g _ _ hD hj
        rw [abs_le] at he ⊢
        constructor <;> linarith [he.1, he.2]
      have ha' : |hgt π φ ((pairEnds L m c).1 + 1 + i) (completionWorld π L (.offer m c) x) ((T
        ((pairEnds L m c).1 + 1 + i)).1 : ℝ)| ≤ (D + 3) * (g.s : ℝ) := by
        apply height_bound g _ _ hD hj
        rw [abs_le] at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      refine ⟨(wall_bounds π φ _ _ (ctx.wall _) (hW (i : ℤ)) (abs_le.1 he').1 (abs_le.1
        ha').2).mono ?_, ?_⟩
      · dsimp [B, tol]; linarith
      · exact crossing_bounds π φ _ _ _ _ (crossingMinimizer_mem π φ _ _ _ (hT _)).2 ctx.small hD hj
    have hlast : Bounds (coord g n 0) (coord g n 1) B Wl := by
      have hj := hidx ((pairEnds L m c).2 - 1 - 1) (by omega) (by omega)
      have ha := offer_crossing_heights_exit T ctx hT ((pairEnds L m c).2 - 1 - 1) ((pairEnds L m
        c).2 - 1) (by ring)
      have ha' : |hgt π φ ((pairEnds L m c).2 - 1) (completionWorld π L (.offer m c) x)
          ((T ((pairEnds L m c).2 - 1 - 1)).2.1 : ℝ)| ≤ (D + 3) * (g.s : ℝ) := by
        apply height_bound g _ _ hD hj
        rw [abs_le] at ha ⊢
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      have hb := (offerNode_bounds ctx hnk).2.2
      apply (wall_bounds π φ _ _ (ctx.wall _) hWl (abs_le.1 ha').1
        ((abs_le.1 hb).2.trans (show 2 * tol g ≤ (D + 3) * (g.s : ℝ) by dsimp [tol]; nlinarith only
          [hD, hs]))).mono
      dsimp [B, tol]; linarith
    have hall : ∀ v ∈ ([G1] ++ ((List.range N).map (fun i : ℕ =>
        [W (i : ℤ), (⟨_, _, (T ((pairEnds L m c).1 + 1 + (i : ℤ))).2.2⟩ : AnyWalk)])).flatten ++
          [Wl, G2]),
        Bounds (coord g n 0) (coord g n 1) B v := by
      intro v hv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | hv) | (rfl | rfl)
      · exact hlong1
      · obtain ⟨ls, hls, hvl⟩ := List.mem_flatten.1 hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hls
        have hi' : i < N := List.mem_range.1 hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvl
        rcases hvl with rfl | rfl
        · exact (hmid i hi').1
        · exact (hmid i hi').2
      · exact hlast
      · exact hlong2
    let ls : List AnyWalk := ((List.range N).map (fun i : ℕ =>
      [W (i : ℤ), (⟨_, _, (T ((pairEnds L m c).1 + 1 + (i : ℤ))).2.2⟩ : AnyWalk)])).flatten
    have hw' : concatList ([G1] ++ ls ++ [Wl, G2]) = some w := hw
    have hbound := bounds_concat hB _ w hw' hall
    have hlen : ls.length = 2 * N := length_pairs _ _ N
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hbound
    rw [hlen] at hbound
    apply hbound.mono
    have hcoef : ((1 + 2 * N + (1 + (1 + 0)) : ℕ) : ℝ) ≤ 72 * (L : ℝ) + 3 := by push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hB
    dsimp [B, D] at hmul ⊢
    nlinarith only [hmul]
  · intro a _
    rw [hT ((pairEnds L m c).1 + 1 + a)]
    simp only [Option.bind_some]
    have hent : (if a = 0 then some wl else Option.map (fun tp => tp.snd.fst)
        (crossingMinimizer π φ ((pairEnds L m c).1 + 1 + a - 1)
          (offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1 + a - 1))
          (completionWorld π L (.offer m c) x))) = some (entI T wl a) := by
      unfold entI
      split_ifs
      · rfl
      · rw [hT]; rfl
    rw [hent]
    simp only [Option.bind_some]
    rw [hW a]
    rfl

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux
