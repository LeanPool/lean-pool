/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonClosePathFiniteBound
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianExtremalDisjointProbability

/-! # Melon close path probability reduction -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

private theorem close_endpoint_nonnegative {k : ℕ} {xy : TimeInterval}
    (t : jumpSimplex k xy) (hx : 0 ≤ xy.val.1) (j : Fin (k + 2)) :
    0 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j := by
  -- The two fixed endpoints and every jump lie to the right of the start.
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hx
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last] using hx.trans xy.property
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
        hx.trans (t.property.1.1 i)

/-- DOV E:brown-path: restricting rows to a nonnegative window and subtracting
their values at zero preserves both extremal optimizers, by
`extremalOptimizer_spec` and equality of path lengths. -/
theorem extremalOptimizers_nonnegative_increments {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (hx : 0 ≤ xy.val.1) :
    let g : RowProfiles k := fun i => ⟨fun t => f i (Real.toNNReal t) - f i 0,
      ((f i).continuous.comp (continuous_subtype_val.comp continuous_real_toNNReal)).sub
        continuous_const⟩
    leastOptimizer g xy = leastOptimizer f xy ∧
      greatestOptimizer g xy = greatestOptimizer f xy := by
  dsimp only
  let g : RowProfiles k := fun i => ⟨fun t => f i (Real.toNNReal t) - f i 0,
    ((f i).continuous.comp (continuous_subtype_val.comp continuous_real_toNNReal)).sub
      continuous_const⟩
  -- Every endpoint of every feasible tuple lies in the nonnegative window.
  have hl (t : jumpSimplex k xy) : pathLength g xy t = pathLength f xy t := by
    have he (j : Fin (k + 2)) (i : Fin (k + 1)) :
        g i (Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j) =
          f i (Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j) - f i 0 := by
      change f i (Real.toNNReal (Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j)) -
        f i 0 = _
      rw [Real.coe_toNNReal _ (close_endpoint_nonnegative t hx j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [he, he]
    ring
  -- Equal lengths give equal maxima and the same optimizing tuples.
  have hmax : lastPassage g xy = lastPassage f xy :=
    congrArg (fun v => sSup (Set.range v)) (funext hl)
  have hg := extremalOptimizer_spec g xy
  have hf := extremalOptimizer_spec f xy
  have hgo (t : jumpSimplex k xy) :
      pathLength g xy t = lastPassage g xy ↔ pathLength f xy t = lastPassage f xy := by
    rw [hl, hmax]
  constructor
  · apply Subtype.ext
    funext i
    exact le_antisymm ((hg.2.2 _ ((hgo _).2 hf.1)).1 i)
      ((hf.2.2 _ ((hgo _).1 hg.1)).1 i)
  · apply Subtype.ext
    funext i
    exact le_antisymm ((hf.2.2 _ ((hgo _).1 hg.2.1)).2 i)
      ((hg.2.2 _ ((hgo _).2 hf.2.1)).2 i)

/-- DOV L:close-not-dj and E:Lnbd: the finite-rank scale is positive and
vanishes, so the exact affine clock and the strict overlap guards hold for
all sufficiently large ranks. -/
theorem melon_close_path_eventual_clock (x y₁ y₂ ε : ℝ)
    (hy : y₁ < y₂) (hε : 0 < ε) (hεx : ε < x) :
    ∀ᶠ N : ℕ in atTop,
      let h : ℝ := 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)
      0 < h ∧ 0 < (x-ε)*h ∧ (x-ε)*h < (x+ε)*h ∧
      (x+ε)*h < 1+y₁*h ∧ 1+y₁*h < 1+y₂*h ∧
      0 < 1-3*ε*h ∧ 2*(y₂-y₁)*h < 1-3*ε*h ∧
      ∃ c : ℝ, 0 < c ∧
        let L := fun t : ℝ => 2*(y₂-y₁)*h + c*(t+y₁*h)
        L (-y₁*h) = 2*(y₂-y₁)*h ∧
        L (1-x*h+ε*h) = 1 ∧
        0 ≤ L (-y₂*h) ∧
        1-3*ε*h ≤ L (1-x*h-ε*h) := by
  -- The rank scale tends to zero through strictly positive values.
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hh : Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hp
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hhwithin : Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (-(1 : ℝ) / 3))
      atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hh, hpos⟩
  -- The two strict inequalities with limiting gap one persist near zero.
  have hgap : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
      (x+ε)*h < 1+y₁*h ∧ 0 < 1-3*ε*h ∧
      2*(y₂-y₁)*h < 1-3*ε*h := by
    have hc : Continuous (fun h : ℝ => 1+y₁*h-(x+ε)*h) := by fun_prop
    have hd : Continuous (fun h : ℝ => 1-3*ε*h) := by fun_prop
    have he : Continuous (fun h : ℝ => 1-3*ε*h-2*(y₂-y₁)*h) := by fun_prop
    have ea : ∀ᶠ h : ℝ in 𝓝 0, 0 < 1+y₁*h-(x+ε)*h :=
      hc.continuousAt.eventually (Ioi_mem_nhds (by simp))
    have eb : ∀ᶠ h : ℝ in 𝓝 0, 0 < 1-3*ε*h :=
      hd.continuousAt.eventually (Ioi_mem_nhds (by simp))
    have ec : ∀ᶠ h : ℝ in 𝓝 0, 0 < 1-3*ε*h-2*(y₂-y₁)*h :=
      he.continuousAt.eventually (Ioi_mem_nhds (by simp))
    filter_upwards [ea, eb, ec] with h a b c
    exact ⟨by linarith, b, by linarith⟩
  -- Compose the accepted exact clock with the positive scale.
  filter_upwards [hpos, hh.eventually hgap,
    hhwithin.eventually (melon_close_path_affine_clock x y₁ y₂ ε hy hε)] with N hN hg hc
  dsimp only
  refine ⟨hN, mul_pos (sub_pos.mpr hεx) hN, ?_, hg.1, ?_, hg.2.1, hg.2.2, hc⟩
  · have : 0 < ε * (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by positivity
    nlinarith
  · have : 0 < (y₂-y₁) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :=
      mul_pos (sub_pos.mpr hy) hN
    nlinarith

private theorem close_admissible {k : ℕ} {ℓ : ℤ} (a b : TimeInterval)
    (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2) :
    DisjointFamilyAdmissible (k + 1) ℓ (![a, b] : Fin 2 → TimeInterval) := by
  -- The starts and ends are ordered in the two-entry interval family.
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact ha
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    · exact le_rfl
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hb
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    · exact le_rfl
  -- Jump immediately on the earlier interval and at the end on the later one.
  let t : jumpSimplex (k + 1) a :=
    ⟨fun _ => a.val.1, ⟨⟨fun _ => le_rfl, fun _ => a.property⟩, fun _ _ _ => le_rfl⟩⟩
  let u : jumpSimplex (k + 1) b :=
    ⟨fun _ => b.val.2, ⟨⟨fun _ => b.property, fun _ => le_rfl⟩, fun _ _ _ => le_rfl⟩⟩
  obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ t
  obtain ⟨q, hq⟩ := jump_tuple_has_path ℓ u
  have hd := (adjacentDisjoint_iff_jump_inequalities p q t u hp hq ha hb).2
    (fun _ => ⟨ha, hb, fun _ => ha.trans (le_max_left _ _)⟩)
  let paths : ∀ i : Fin 2, Path (k + 1) ℓ ((![a, b] : Fin 2 → TimeInterval) i) :=
    Fin.cons p (Fin.cons q (fun i => i.elim0))
  let jumps : ∀ i : Fin 2, jumpSimplex (k + 1) ((![a, b] : Fin 2 → TimeInterval) i) :=
    Fin.cons t (Fin.cons u (fun i => i.elim0))
  refine ⟨⟨jumps, ⟨paths, ?_⟩, ?_⟩⟩
  · intro i
    fin_cases i
    exact hd
  · intro i
    fin_cases i
    · exact hp
    · exact hq

/-- DOV L:close-not-dj through E:pbigg. At all sufficiently large row counts
`N = k + 2`, the actual greatest-melon disjointness probability at scale
`2 N^(-1/3)` is bounded by the physical final-jump tail on the normalized
later interval. -/
theorem melon_close_path_finite_probability_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x y₁ y₂ ε : ℝ) (hy : y₁ < y₂) (hε : 0 < ε) (hεx : ε < x) :
    ∀ᶠ k : ℕ in atTop,
      let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
      ∃ (ha : (x - ε) * h ≤ 1 + y₁ * h) (hb : (x + ε) * h ≤ 1 + y₂ * h)
        (hd : 2 * (y₂ - y₁) * h ≤ 1),
        ∀ (B : Fin (k + 2) → Ω → C(ℝ, ℝ)),
          (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
          let a : TimeInterval := ⟨((x - ε) * h, 1 + y₁ * h), ha⟩
          let b : TimeInterval := ⟨((x + ε) * h, 1 + y₂ * h), hb⟩
          let d : TimeInterval := ⟨(2 * (y₂ - y₁) * h, 1), hd⟩
          let M : Ω → RowProfiles (k + 1) := fun ω j =>
            ⟨fun t => pitmanCanonicalAction
              (fun i => forwardIncrementHalfPath 0 (B i.rev ω)) j.rev (Real.toNNReal t),
              (pitmanCanonicalAction
                (fun i => forwardIncrementHalfPath 0 (B i.rev ω)) j.rev).continuous.comp
                  continuous_real_toNNReal⟩
          μ {ω | ∃ (p : Path (k + 1) (k + 2 : ℕ) a) (q : Path (k + 1) (k + 2 : ℕ) b),
              HasJumpTimes p (greatestOptimizer (M ω) a) ∧
              HasJumpTimes q (greatestOptimizer (M ω) b) ∧ AdjacentDisjoint p q} ≤
            μ {ω | 1 - 3 * ε * h ≤ (greatestOptimizer (M ω) d).val (Fin.last k)} := by
  -- Fix a rank beyond the clock cutoff, uniformly over the choice of Brownian rows.
  filter_upwards [(tendsto_add_atTop_nat 2).eventually
    (melon_close_path_eventual_clock x y₁ y₂ ε hy hε hεx)] with k hk
  let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  change 0 < h ∧ 0 < (x-ε)*h ∧ (x-ε)*h < (x+ε)*h ∧
    (x+ε)*h < 1+y₁*h ∧ 1+y₁*h < 1+y₂*h ∧
    0 < 1-3*ε*h ∧ 2*(y₂-y₁)*h < 1-3*ε*h ∧
    ∃ c : ℝ, 0 < c ∧
      let L := fun t : ℝ => 2*(y₂-y₁)*h + c*(t+y₁*h)
      L (-y₁*h) = 2*(y₂-y₁)*h ∧ L (1-x*h+ε*h) = 1 ∧
      0 ≤ L (-y₂*h) ∧ 1-3*ε*h ≤ L (1-x*h-ε*h) at hk
  obtain ⟨hh, hstart, hstarts, hover, hends, hT, hTover, c, hc, hL₁, hL₂, hL₃, hL₄⟩ := hk
  have hd : 2 * (y₂ - y₁) * h ≤ 1 := by
    have := mul_pos hε hh
    linarith
  refine ⟨(hstarts.trans hover).le, (hover.trans hends).le, hd, ?_⟩
  intro B hB hind
  let a : TimeInterval := ⟨((x - ε) * h, 1 + y₁ * h), (hstarts.trans hover).le⟩
  let b : TimeInterval := ⟨((x + ε) * h, 1 + y₂ * h), (hover.trans hends).le⟩
  let d : TimeInterval := ⟨(2 * (y₂ - y₁) * h, 1), hd⟩
  let ℓ : ℤ := (k + 2 : ℕ)
  let F : Ω → RowProfiles (k + 1) := fun ω i => B i ω
  let f (ω : Ω) : Fin (k + 2) → NonnegativePath :=
    fun i => forwardIncrementHalfPath 0 (B i.rev ω)
  let G : Ω → RowProfiles (k + 1) := fun ω j =>
    ⟨fun t => f ω j.rev (Real.toNNReal t), (f ω j.rev).continuous.comp continuous_real_toNNReal⟩
  let M : Ω → RowProfiles (k + 1) := fun ω j =>
    ⟨fun t => pitmanCanonicalAction (f ω) j.rev (Real.toNNReal t),
      (pitmanCanonicalAction (f ω) j.rev).continuous.comp continuous_real_toNNReal⟩
  let E (H : Ω → RowProfiles (k + 1)) (v w : TimeInterval) : Set Ω :=
    {ω | ∃ (p : Path (k + 1) ℓ v) (q : Path (k + 1) ℓ w),
      HasJumpTimes p (leastOptimizer (H ω) v) ∧
      HasJumpTimes q (greatestOptimizer (H ω) w) ∧ AdjacentDisjoint p q}
  -- Replace the earlier greatest optimizer by the least one.
  have hgreat : μ {ω | ∃ (p : Path (k + 1) ℓ a) (q : Path (k + 1) ℓ b),
      HasJumpTimes p (greatestOptimizer (M ω) a) ∧
      HasJumpTimes q (greatestOptimizer (M ω) b) ∧ AdjacentDisjoint p q} ≤ μ (E M a b) := by
    apply measure_mono
    rintro ω ⟨p, q, hp, hq, hpq⟩
    obtain ⟨p', hp'⟩ := jump_tuple_has_path ℓ (leastOptimizer (M ω) a)
    exact ⟨p', q, hp', hq,
      greatest_disjoint_implies_least_disjoint _ a b hstarts.le hends.le p p' q hp hp' hq hpq⟩
  -- On nonnegative windows the forward increments give exactly the same optimizers.
  have hopt (ω : Ω) (v : TimeInterval) (hv : 0 ≤ v.val.1) :
      leastOptimizer (G ω) v = leastOptimizer (F ω) v ∧
        greatestOptimizer (G ω) v = greatestOptimizer (F ω) v := by
    have hg : G ω = fun j => ⟨fun t => F ω j (Real.toNNReal t) - F ω j 0,
        ((F ω j).continuous.comp (continuous_subtype_val.comp continuous_real_toNNReal)).sub
          continuous_const⟩ := by
      funext j
      ext t
      change forwardIncrementHalfPath 0 (B j.rev.rev ω) (Real.toNNReal t) =
        B j ω (Real.toNNReal t) - B j ω 0
      rw [Fin.rev_rev, forwardIncrementHalfPath_apply, zero_add]
    rw [hg]
    exact extremalOptimizers_nonnegative_increments (F ω) v hv
  have hincrements (v w : TimeInterval) (hv : 0 ≤ v.val.1) (hw : 0 ≤ w.val.1) :
      E G v w = E F v w := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, (hopt ω v hv).1, (hopt ω w hw).2]
  -- Transfer the mixed event from the actual melon to its two-sided input.
  have hmel : E M a b = E G a b := by
    ext ω
    exact (pitman_mixed_disjoint_event_iff ℓ (f ω) ![a, b]
      (close_admissible a b hstarts.le hends.le) (by
        intro i
        fin_cases i
        · exact hstart.le
        · exact (hstart.trans hstarts).le)).symm
  -- Reflect the Brownian intervals, then apply the exact increasing affine clock.
  let r := reverseTimeInterval 1 b
  let s := reverseTimeInterval 1 a
  have hrs : r.val.1 ≤ s.val.1 := sub_le_sub_left hends.le 1
  have hrt : r.val.2 ≤ s.val.2 := sub_le_sub_left hstarts.le 1
  let z := 2 * (y₂ - y₁) * h + c * (y₁ * h)
  let v := affineTimeInterval z c hc r
  let w := affineTimeInterval z c hc s
  have hreflect : μ (E F a b) = μ (E F r s) :=
    brownian_extremal_disjoint_reflection μ B hB hind 1 a b hstarts.le hends.le
  have haffine : μ (E F r s) = μ (E F v w) :=
    brownian_extremal_disjoint_affine μ B hB hind z c hc r s hrs hrt
  -- The later image is the literal normalized interval, with strict overlap at the threshold.
  have hw : w = d := by
    apply Subtype.ext
    change (z + c * (1 - (1 + y₁ * h)), z + c * (1 - (x - ε) * h)) =
      (2 * (y₂ - y₁) * h, 1)
    exact Prod.ext (by dsimp [z]; nlinarith [hL₁]) (by dsimp [z]; nlinarith [hL₂])
  have hv₀ : 0 ≤ v.val.1 := by
    change 0 ≤ z + c * (1 - (1 + y₂ * h))
    dsimp [z]
    nlinarith [hL₃]
  have hvT : 1 - 3 * ε * h ≤ v.val.2 := by
    change 1 - 3 * ε * h ≤ z + c * (1 - (x + ε) * h)
    dsimp [z]
    nlinarith [hL₄]
  have hvw₀ : v.val.1 ≤ w.val.1 := add_le_add_right (mul_le_mul_of_nonneg_left hrs hc.le) _
  have hvw₁ : v.val.2 ≤ w.val.2 := add_le_add_right (mul_le_mul_of_nonneg_left hrt hc.le) _
  -- Transfer back to the melon and shorten the earlier interval.
  let T : ℝ := 1 - 3 * ε * h
  let u : TimeInterval := ⟨(0, T), hT.le⟩
  have hshort : μ (E G v w) ≤ μ (E M u w) := by
    apply measure_mono
    intro ω hω
    obtain ⟨p, q, hp, hq, hpq⟩ := (pitman_mixed_disjoint_event_iff ℓ (f ω) ![v, w]
      (close_admissible v w hvw₀ hvw₁) (by
        intro i
        fin_cases i
        · exact hv₀
        · exact hv₀.trans hvw₀)).1 hω
    obtain ⟨p', hp', hpq'⟩ := ordered_zero_start_disjoint_of_disjoint (M ω) v w T
      hT.le hv₀ hvw₀ hvw₁ (hv₀.trans hvw₀) hvT (by rw [hw]; exact hTover)
      p q hp hq hpq
    exact ⟨p', q, hp', hq, hpq'⟩
  -- The forward increment inputs are pinned at zero, hence the least melon
  -- optimizer on the shortened interval jumps immediately.
  have hfzero (ω : Ω) : ∀ i, f ω i 0 = 0 := by
    intro i
    simp [f, forwardIncrementHalfPath_apply]
  have hzero (ω : Ω) : ∀ i, (leastOptimizer (M ω) u).val i = 0 :=
    melon_leastOptimizer_zero_jumps (f ω) (hfzero ω) T hT.le
  -- Strict overlap turns disjointness into precisely the final-jump event.
  have hevent : E M u w = {ω | T ≤ (greatestOptimizer (M ω) w).val (Fin.last k)} := by
    ext ω
    obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ (leastOptimizer (M ω) u)
    obtain ⟨q, hq⟩ := jump_tuple_has_path ℓ (greatestOptimizer (M ω) w)
    have hi := adjacentDisjoint_zero_tuple_iff p q _ _ hp hq rfl (hzero ω)
      (hv₀.trans hvw₀) (hvT.trans hvw₁)
    have hover' : w.val.1 < u.val.2 := by rw [hw]; exact hTover
    constructor
    · rintro ⟨p', q', hp', hq', hd'⟩
      exact ((adjacentDisjoint_zero_tuple_iff p' q' _ _ hp' hq' rfl (hzero ω)
        (hv₀.trans hvw₀) (hvT.trans hvw₁)).1 hd') hover'
    · intro ht
      exact ⟨p, q, hp, hq, hi.2 (fun _ => ht)⟩
  calc
    _ ≤ μ (E M a b) := hgreat
    _ = μ (E F a b) := by rw [hmel, hincrements a b hstart.le (hstart.trans hstarts).le]
    _ = μ (E F r s) := hreflect
    _ = μ (E F v w) := haffine
    _ = μ (E G v w) := congrArg μ (hincrements v w hv₀ (hv₀.trans hvw₀)).symm
    _ ≤ μ (E M u w) := hshort
    _ = _ := by rw [hevent, hw]

end PathLaws.DL

end
