/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteReversal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointAttainment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling

/-! # Finite extremal path transport -/

@[expose] public section

namespace PathLaws.DL

/-- Reversal exchanges the least and greatest optimizers, as in DOV E:brown-path,
using `pathLength_reverse` and `extremalOptimizer_spec`. -/
theorem reverse_leastOptimizer {k : ℕ} (z : ℝ) (f : RowProfiles k) (xy : TimeInterval) :
    reverseJumpSimplexEquiv z xy (leastOptimizer f xy) =
      greatestOptimizer (R_z z f) (reverseTimeInterval z xy) := by
  -- The reversed least optimizer is optimal by preservation of lengths.
  let e := reverseJumpSimplexEquiv (k := k) z xy
  have hopt : pathLength (R_z z f) (reverseTimeInterval z xy) (e (leastOptimizer f xy)) =
      lastPassage (R_z z f) (reverseTimeInterval z xy) := by
    rw [pathLength_reverse, lastPassage_reverse, (extremalOptimizer_spec f xy).1]
  -- The inverse image of the greatest reversed optimizer is optimal as well.
  let s := greatestOptimizer (R_z z f) (reverseTimeInterval z xy)
  let t := e.symm s
  have ht : pathLength f xy t = lastPassage f xy := by
    have h := pathLength_reverse z f xy t
    have hs := (extremalOptimizer_spec (R_z z f) (reverseTimeInterval z xy)).2.1
    rw [e.apply_symm_apply] at h
    rw [← h, hs, lastPassage_reverse]
  -- The original least bound reverses, and the reversed greatest bound closes equality.
  apply Subtype.ext
  funext i
  apply le_antisymm
  · exact (extremalOptimizer_spec (R_z z f) (reverseTimeInterval z xy)).2.2 _ hopt |>.2 i
  · have hle := (extremalOptimizer_spec f xy).2.2 t ht |>.1 i.rev
    have he : e t = s := e.apply_symm_apply s
    have hi := congrArg (fun v : jumpSimplex k (reverseTimeInterval z xy) => v.val i) he
    change z - t.val i.rev = s.val i at hi
    change s.val i ≤ z - (leastOptimizer f xy).val i.rev
    linarith

/-- Reversal exchanges the greatest and least optimizers, as in DOV E:brown-path,
using `reverse_leastOptimizer` and the involution of reversal. -/
theorem reverse_greatestOptimizer {k : ℕ} (z : ℝ) (f : RowProfiles k) (xy : TimeInterval) :
    reverseJumpSimplexEquiv z xy (greatestOptimizer f xy) =
      leastOptimizer (R_z z f) (reverseTimeInterval z xy) := by
  -- Apply the preceding identity to the reversed environment and reverse again.
  have h := reverse_leastOptimizer z (R_z z f) (reverseTimeInterval z xy)
  have hval := congrArg Subtype.val h
  apply Subtype.ext
  funext i
  have hi := congrFun hval i.rev
  change z - (leastOptimizer (R_z z f) (reverseTimeInterval z xy)).val i.rev.rev =
    (greatestOptimizer (R_z z (R_z z f)) (reverseTimeInterval z (reverseTimeInterval z xy))).val
      i.rev at hi
  simp only [Fin.rev_rev] at hi
  have hg : (greatestOptimizer (R_z z (R_z z f))
      (reverseTimeInterval z (reverseTimeInterval z xy))).val =
      (greatestOptimizer f xy).val := by
    have hp : (R_z z (R_z z f), reverseTimeInterval z (reverseTimeInterval z xy)) =
        (f, xy) := Prod.ext (R_z_involutive z f) (reverseTimeInterval_involutive z xy)
    exact congrArg (fun p : RowProfiles k × TimeInterval => (greatestOptimizer p.1 p.2).val) hp
  rw [hg] at hi
  change z - (greatestOptimizer f xy).val i.rev =
    (leastOptimizer (R_z z f) (reverseTimeInterval z xy)).val i
  linarith


open Filter
/-- Reversal and exchange of ordered intervals preserve adjacent disjointness
(DOV E:brown-path), by `adjacentDisjoint_iff_jump_inequalities`. -/
theorem adjacentDisjoint_reverse_intervals {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (z : ℝ) (p : Path k ℓ xy) (q : Path k ℓ uv)
    (t : jumpSimplex k xy) (u : jumpSimplex k uv)
    (hp : HasJumpTimes p t) (hq : HasJumpTimes q u)
    (p' : Path k ℓ (reverseTimeInterval z xy))
    (q' : Path k ℓ (reverseTimeInterval z uv))
    (hp' : HasJumpTimes p' (reverseJumpSimplexEquiv z xy t))
    (hq' : HasJumpTimes q' (reverseJumpSimplexEquiv z uv u))
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint p q ↔ AdjacentDisjoint q' p' := by
  have hx' : (reverseTimeInterval z uv).val.1 ≤ (reverseTimeInterval z xy).val.1 := by
    change z - uv.val.2 ≤ z - xy.val.2
    linarith
  have hy' : (reverseTimeInterval z uv).val.2 ≤ (reverseTimeInterval z xy).val.2 := by
    change z - uv.val.1 ≤ z - xy.val.1
    linarith
  cases k with
  | zero =>
    -- With no jumps, the overlap is empty precisely when its reflection is empty.
    rw [zeroJump_adjacentDisjoint_iff p q hx hy,
      zeroJump_adjacentDisjoint_iff q' p' hx' hy']
    change xy.val.2 ≤ uv.val.1 ↔ z - uv.val.1 ≤ z - xy.val.2
    constructor <;> intro h <;> linarith
  | succ k =>
    -- The later tuple lies above its own start, so the maxima are redundant.
    rw [adjacentDisjoint_iff_jump_inequalities p q t u hp hq hx hy,
      adjacentDisjoint_iff_jump_inequalities q' p' _ _ hq' hp' hx' hy']
    have hmax (j : Fin k) : max uv.val.1 (u.val j.castSucc) = u.val j.castSucc :=
      max_eq_right (u.property.1.1 _)
    have hmax' (j : Fin k) :
        max (reverseTimeInterval z xy).val.1
          ((reverseJumpSimplexEquiv z xy t).val j.castSucc) =
            (reverseJumpSimplexEquiv z xy t).val j.castSucc :=
      max_eq_right ((reverseJumpSimplexEquiv z xy t).property.1.1 _)
    simp_rw [hmax, hmax']
    -- Reflection exchanges first and last jumps and reverses adjacent indices.
    constructor
    · intro h hover
      have ho : uv.val.1 < xy.val.2 := by
        change z - xy.val.2 < z - uv.val.1 at hover
        linarith
      obtain ⟨hf, hl, hi⟩ := h ho
      refine ⟨?_, ?_, ?_⟩
      · change z - u.val (Fin.last k) ≤ z - xy.val.2
        linarith
      · change z - uv.val.1 ≤ z - t.val (Fin.last k).rev
        rw [Fin.rev_last]
        linarith
      · intro j
        have hj := hi j.rev
        change z - u.val (j.succ.rev) ≤ z - t.val (j.castSucc.rev)
        simp only [Fin.rev_succ, Fin.rev_castSucc] at ⊢
        linarith
    · intro h hover
      have ho : (reverseTimeInterval z xy).val.1 < (reverseTimeInterval z uv).val.2 := by
        change z - xy.val.2 < z - uv.val.1
        linarith
      obtain ⟨hf, hl, hi⟩ := h ho
      refine ⟨?_, ?_, ?_⟩
      · change z - uv.val.1 ≤ z - t.val (Fin.last k).rev at hl
        rw [Fin.rev_last] at hl
        linarith
      · change z - u.val (Fin.last k) ≤ z - xy.val.2 at hf
        linarith
      · intro j
        have hj := hi j.rev
        change z - u.val (j.rev.succ.rev) ≤ z - t.val (j.rev.castSucc.rev) at hj
        simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev] at hj
        linarith

open scoped Topology
/-- The positive clock used in `brownian_fixed_slab_lastPassage_affine` maps
normalized intervals to physical intervals (DOV E:Lnbd). -/
def affineTimeInterval (b a : ℝ) (ha : 0 < a) (xy : TimeInterval) : TimeInterval :=
  ⟨(b + a * xy.val.1, b + a * xy.val.2), by nlinarith [xy.property]⟩

/-- The positive clock bijects jump simplexes, with inverse `(s-b)/a`
(DOV E:Lnbd and `brownian_fixed_slab_lastPassage_affine`). -/
noncomputable def affineJumpSimplexEquiv {k : ℕ} (b a : ℝ) (ha : 0 < a) (xy : TimeInterval) :
    jumpSimplex k xy ≃ jumpSimplex k (affineTimeInterval b a ha xy) where
  toFun t := ⟨fun i => b + a * t.val i, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i; change b + a * xy.val.1 ≤ b + a * t.val i
      nlinarith [t.property.1.1 i]
    · intro i; change b + a * t.val i ≤ b + a * xy.val.2
      nlinarith [t.property.1.2 i]
    · intro i j hij; nlinarith [t.property.2 hij]⟩
  invFun t := ⟨fun i => (t.val i - b) / a, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have h := t.property.1.1 i
      change b + a * xy.val.1 ≤ t.val i at h
      apply (le_div_iff₀ ha).2
      nlinarith
    · intro i
      have h := t.property.1.2 i
      change t.val i ≤ b + a * xy.val.2 at h
      apply (div_le_iff₀ ha).2
      nlinarith
    · intro i j hij
      exact div_le_div_of_nonneg_right (sub_le_sub_right (t.property.2 hij) b) ha.le⟩
  left_inv t := by
    apply Subtype.ext; funext i
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ ha.ne']
  right_inv t := by
    apply Subtype.ext; funext i
    change b + a * ((t.val i - b) / a) = t.val i
    field_simp
    ring

/-- The affine clock carries endpoints and jumps together, by
`affineJumpSimplexEquiv` (DOV E:Lnbd). -/
theorem withEndpoints_affine {k : ℕ} (b a : ℝ) (ha : 0 < a) (xy : TimeInterval)
    (t : jumpSimplex k xy) (i : Fin (k + 2)) :
    PathLaws.Simplex.withEndpoints k (affineTimeInterval b a ha xy).val.1
      (affineTimeInterval b a ha xy).val.2 (affineJumpSimplexEquiv b a ha xy t).val i =
      b + a * PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val i := by
  -- Initial endpoint, terminal endpoint, and interior jumps all use the same clock.
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [PathLaws.Simplex.withEndpoints, affineTimeInterval]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [PathLaws.Simplex.withEndpoints, affineTimeInterval]
    · simp [PathLaws.Simplex.withEndpoints, affineJumpSimplexEquiv]

/-- Under the positive clock and rowwise recentering, each path length scales
by `q`, as in `brownian_fixed_slab_lastPassage_affine` (DOV E:Lnbd). -/
theorem pathLength_affine {k : ℕ} (f g : RowProfiles k) (b a q : ℝ)
    (ha : 0 < a) (hq : 0 < q) (c : Fin (k + 1) → ℝ)
    (hg : ∀ i u, g i u = f i (b + a * u) / q - c i)
    (xy : TimeInterval) (t : jumpSimplex k xy) :
    pathLength f (affineTimeInterval b a ha xy) (affineJumpSimplexEquiv b a ha xy t) =
      q * pathLength g xy t := by
  -- The rowwise constants cancel from every increment.
  unfold pathLength
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [withEndpoints_affine, withEndpoints_affine, hg, hg]
  field_simp
  ring

/-- The positive affine clock preserves both extremal optimizers, by
`pathLength_affine` and `brownian_fixed_slab_lastPassage_affine` (DOV E:Lnbd).
Here `g` uses normalized time and `f` uses physical time. -/
theorem affine_extremalOptimizers {k : ℕ} (f g : RowProfiles k) (b a q : ℝ)
    (ha : 0 < a) (hq : 0 < q) (c : Fin (k + 1) → ℝ)
    (hg : ∀ i u, g i u = f i (b + a * u) / q - c i) (xy : TimeInterval) :
    affineJumpSimplexEquiv b a ha xy (leastOptimizer g xy) =
      leastOptimizer f (affineTimeInterval b a ha xy) ∧
    affineJumpSimplexEquiv b a ha xy (greatestOptimizer g xy) =
      greatestOptimizer f (affineTimeInterval b a ha xy) := by
  let e := affineJumpSimplexEquiv (k := k) b a ha xy
  -- The fixed-slab identity and the path identity give equivalent optimality.
  have hlp : lastPassage f (affineTimeInterval b a ha xy) = q * lastPassage g xy := by
    exact brownian_fixed_slab_lastPassage_affine f g b a xy.val.1 xy.val.2 q ha hq
      xy.property c hg
  have hopt (t : jumpSimplex k xy) :
      pathLength f (affineTimeInterval b a ha xy) (e t) =
        lastPassage f (affineTimeInterval b a ha xy) ↔
      pathLength g xy t = lastPassage g xy := by
    rw [pathLength_affine f g b a q ha hq c hg, hlp]
    exact ⟨mul_left_cancel₀ hq.ne', fun h => congrArg (q * ·) h⟩
  -- The inverse clock is increasing, so extremal coordinate bounds are preserved.
  constructor
  · apply Subtype.ext; funext i; apply le_antisymm
    · let s := leastOptimizer f (affineTimeInterval b a ha xy)
      let t := e.symm s
      have ht : pathLength g xy t = lastPassage g xy := (hopt t).1 (by
        rw [e.apply_symm_apply]; exact (extremalOptimizer_spec f _).1)
      have hb := (extremalOptimizer_spec g xy).2.2 t ht |>.1 i
      have he := congrArg (fun v : jumpSimplex k (affineTimeInterval b a ha xy) => v.val i)
        (e.apply_symm_apply s)
      change b + a * t.val i = s.val i at he
      change b + a * (leastOptimizer g xy).val i ≤ s.val i
      nlinarith
    · exact (extremalOptimizer_spec f _).2.2 _ ((hopt _).2
        (extremalOptimizer_spec g xy).1) |>.1 i
  · apply Subtype.ext; funext i; apply le_antisymm
    · exact (extremalOptimizer_spec f _).2.2 _ ((hopt _).2
        (extremalOptimizer_spec g xy).2.1) |>.2 i
    · let s := greatestOptimizer f (affineTimeInterval b a ha xy)
      let t := e.symm s
      have ht : pathLength g xy t = lastPassage g xy := (hopt t).1 (by
        rw [e.apply_symm_apply]; exact (extremalOptimizer_spec f _).2.1)
      have hb := (extremalOptimizer_spec g xy).2.2 t ht |>.2 i
      have he := congrArg (fun v : jumpSimplex k (affineTimeInterval b a ha xy) => v.val i)
        (e.apply_symm_apply s)
      change b + a * t.val i = s.val i at he
      change s.val i ≤ b + a * (greatestOptimizer g xy).val i
      nlinarith

/-- A positive affine clock preserves adjacent disjointness, including empty
and degenerate overlaps, by `adjacentDisjoint_iff_jump_inequalities`
(DOV E:Lnbd). -/
theorem adjacentDisjoint_affine {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (b a : ℝ) (ha : 0 < a)
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (t : jumpSimplex k xy) (u : jumpSimplex k uv)
    (hp : HasJumpTimes p t) (hq : HasJumpTimes q u)
    (p' : Path k ℓ (affineTimeInterval b a ha xy))
    (q' : Path k ℓ (affineTimeInterval b a ha uv))
    (hp' : HasJumpTimes p' (affineJumpSimplexEquiv b a ha xy t))
    (hq' : HasJumpTimes q' (affineJumpSimplexEquiv b a ha uv u))
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint p q ↔ AdjacentDisjoint p' q' := by
  have hx' : (affineTimeInterval b a ha xy).val.1 ≤ (affineTimeInterval b a ha uv).val.1 := by
    change b + a * xy.val.1 ≤ b + a * uv.val.1
    nlinarith
  have hy' : (affineTimeInterval b a ha xy).val.2 ≤ (affineTimeInterval b a ha uv).val.2 := by
    change b + a * xy.val.2 ≤ b + a * uv.val.2
    nlinarith
  cases k with
  | zero =>
    -- Empty overlap is preserved by the strictly increasing clock.
    rw [zeroJump_adjacentDisjoint_iff p q hx hy,
      zeroJump_adjacentDisjoint_iff p' q' hx' hy']
    change xy.val.2 ≤ uv.val.1 ↔ b + a * xy.val.2 ≤ b + a * uv.val.1
    constructor <;> intro h <;> nlinarith
  | succ k =>
    -- Every jump lies after its start, so the boundary maxima can be removed.
    rw [adjacentDisjoint_iff_jump_inequalities p q t u hp hq hx hy,
      adjacentDisjoint_iff_jump_inequalities p' q' _ _ hp' hq' hx' hy']
    have hm (j : Fin k) : max uv.val.1 (u.val j.castSucc) = u.val j.castSucc :=
      max_eq_right (u.property.1.1 _)
    have hm' (j : Fin k) : max (affineTimeInterval b a ha uv).val.1
        ((affineJumpSimplexEquiv b a ha uv u).val j.castSucc) =
          (affineJumpSimplexEquiv b a ha uv u).val j.castSucc :=
      max_eq_right ((affineJumpSimplexEquiv b a ha uv u).property.1.1 _)
    simp_rw [hm, hm']
    -- Strict overlap and each closed jump inequality have the same image.
    constructor
    · intro h hover
      have ho : uv.val.1 < xy.val.2 := by
        change b + a * uv.val.1 < b + a * xy.val.2 at hover
        nlinarith
      obtain ⟨hf, hl, hi⟩ := h ho
      refine ⟨?_, ?_, ?_⟩
      · change b + a * t.val 0 ≤ b + a * uv.val.1
        nlinarith
      · change b + a * xy.val.2 ≤ b + a * u.val (Fin.last k)
        nlinarith
      · intro j
        change b + a * t.val j.succ ≤ b + a * u.val j.castSucc
        nlinarith [hi j]
    · intro h hover
      have ho : (affineTimeInterval b a ha uv).val.1 <
          (affineTimeInterval b a ha xy).val.2 := by
        change b + a * uv.val.1 < b + a * xy.val.2
        nlinarith
      obtain ⟨hf, hl, hi⟩ := h ho
      change b + a * t.val 0 ≤ b + a * uv.val.1 at hf
      change b + a * xy.val.2 ≤ b + a * u.val (Fin.last k) at hl
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      intro j
      have hj := hi j
      change b + a * t.val j.succ ≤ b + a * u.val j.castSucc at hj
      nlinarith

/-- The mixed least/greatest disjointness event is invariant under the positive
clock, by `affine_extremalOptimizers` and `adjacentDisjoint_affine`
(DOV E:Lnbd). -/
theorem extremal_adjacentDisjoint_affine {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (f g : RowProfiles k) (b a qscale : ℝ) (ha : 0 < a) (hqscale : 0 < qscale)
    (c : Fin (k + 1) → ℝ)
    (hg : ∀ i u, g i u = f i (b + a * u) / qscale - c i)
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (p' : Path k ℓ (affineTimeInterval b a ha xy))
    (q' : Path k ℓ (affineTimeInterval b a ha uv))
    (hp : HasJumpTimes p (leastOptimizer g xy))
    (hq : HasJumpTimes q (greatestOptimizer g uv))
    (hp' : HasJumpTimes p' (leastOptimizer f (affineTimeInterval b a ha xy)))
    (hq' : HasJumpTimes q' (greatestOptimizer f (affineTimeInterval b a ha uv)))
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint p q ↔ AdjacentDisjoint p' q' := by
  -- Substitute the transported extremal tuples into the path criterion.
  rw [← (affine_extremalOptimizers f g b a qscale ha hqscale c hg xy).1] at hp'
  rw [← (affine_extremalOptimizers f g b a qscale ha hqscale c hg uv).2] at hq'
  exact adjacentDisjoint_affine b a ha p q _ _ hp hq p' q' hp' hq' hx hy

/-- The mixed least/greatest disjointness event reverses with the intervals
(DOV E:brown-path), by `adjacentDisjoint_reverse_intervals`. -/
theorem extremal_adjacentDisjoint_reverse {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (z : ℝ) (f : RowProfiles k)
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (p' : Path k ℓ (reverseTimeInterval z xy))
    (q' : Path k ℓ (reverseTimeInterval z uv))
    (hp : HasJumpTimes p (leastOptimizer f xy))
    (hq : HasJumpTimes q (greatestOptimizer f uv))
    (hp' : HasJumpTimes p' (greatestOptimizer (R_z z f) (reverseTimeInterval z xy)))
    (hq' : HasJumpTimes q' (leastOptimizer (R_z z f) (reverseTimeInterval z uv)))
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint p q ↔ AdjacentDisjoint q' p' := by
  -- The least and greatest tuples exchange under reflection.
  rw [← reverse_leastOptimizer] at hp'
  rw [← reverse_greatestOptimizer] at hq'
  exact adjacentDisjoint_reverse_intervals z p q _ _ hp hq p' q' hp' hq' hx hy


/-- DOV L:close-not-dj and E:Lnbd. Use h = 2 N^(-1/3) for the exact
two-point normalization after time reversal. -/
theorem melon_close_path_affine_clock (x y₁ y₂ ε : ℝ) (hy : y₁ < y₂) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ c : ℝ, 0 < c ∧
        let L := fun t : ℝ => 2 * (y₂ - y₁) * h + c * (t + y₁*h)
        L (-y₁*h) = 2 * (y₂-y₁) * h ∧
        L (1-x*h+ε*h) = 1 ∧
        0 ≤ L (-y₂*h) ∧
        1 - 3*ε*h ≤ L (1-x*h-ε*h) := by
  -- The slope is determined by the two prescribed images.
  let d := y₂ - y₁
  let A : ℝ → ℝ := fun h => 1 - x*h + ε*h + y₁*h
  let c : ℝ → ℝ := fun h => (1 - 2*d*h) / A h
  -- Its denominator and slope tend to one as the scaling parameter vanishes.
  have hA : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hAc : Continuous A := by dsimp [A]; fun_prop
    have ht : Tendsto A (𝓝 (0 : ℝ)) (𝓝 (A 0)) := hAc.continuousAt
    rw [show A 0 = 1 by simp [A]] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have ht : Tendsto (fun h : ℝ => 1-2*d*h) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun h : ℝ => 1-2*d*h) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have eq : c = (fun h : ℝ => 1 - 2*d*h) / A := rfl
    rw [eq]
    simpa only [div_one] using ht.div hA one_ne_zero
  -- Eventually the slope lies between zero and three halves.
  filter_upwards [self_mem_nhdsWithin, hA.eventually_const_lt (by norm_num : (0 : ℝ) < 1),
    hc.eventually_const_lt (by norm_num : (0 : ℝ) < 1),
    hc.eventually_lt_const (by norm_num : (1 : ℝ) < 3/2)] with h hh hA₀ hc₀ hc₁
  have hh₀ : 0 < h := hh
  have he : c h * A h = 1 - 2*d*h := div_mul_cancel₀ _ (ne_of_gt hA₀)
  -- Check the prescribed endpoints and the two closed bounds.
  refine ⟨c h, hc₀, ?_⟩
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩
  · change 2*d*h + c h * A h = 1
    rw [he]
    ring
  · have H : 0 ≤ (2-c h) * d*h :=
      mul_nonneg (mul_nonneg (by linarith) (sub_pos.mpr hy).le) hh₀.le
    change 0 ≤ 2*d*h + c h * (-y₂*h + y₁*h)
    linarith only [show 2*d*h + c h * (-y₂*h + y₁*h) = (2-c h)*d*h by dsimp [d]; ring, H]
  · have H := mul_nonneg (show 0 ≤ (3-2*c h) by linarith) (mul_nonneg hε.le hh₀.le)
    change 1 - 3*ε*h ≤ 2*d*h + c h * (1-x*h-ε*h+y₁*h)
    have E : 1-x*h-ε*h+y₁*h = A h - 2*ε*h := by dsimp [A]; ring
    rw [E, show c h * (A h - 2*ε*h) = c h * A h - 2*c h*ε*h by ring, he]
    nlinarith only [H]


end PathLaws.DL

end
