/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FineIncrementsAuxBasic

/-!
# Basic facts on the fine exit partition for `extraction_irregular`

* `FineData`: the structure of the fine exit marks `mf 0 < ⋯ < mf rf` of a walk (the first-exit
marks of radius `ϱ`).
* `fineIdx`, `fineT`: the fine marks extended by the last vertex index, as a strictly increasing
sequence on `[0, fineT]`.
* `dist_base_lt`, `dist_base_le`, `diam_le`: a vertex of a fine interval is within `ϱ` (`ϱ + M / n`
at the right end) of its start;
  hence a fine interval has trace diameter at most `2 (ϱ + M / n)`.
* `abDist_arc_le`: a vertex of a terminal arc is within `H + M / n` of the mark.
* `drawdown`: across fine intervals with nondecreasing first coordinate, the first coordinate falls
by less than `2 ϱ`.
* `abCoord_incr`: the `(A,B)` coordinates of a fine increment are the increments of `xi`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ExtractionIrregularAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- The scaled `(A,B)` position of the `k`-th vertex of `γ`. -/
noncomputable def xi (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (k : ℕ) : Fin 2
  → ℝ :=
  abPos g n (γ.support.getD k 0)

theorem abDist_eq_xi (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (u v : ℕ) :
    abDist g n (γ.support.getD u 0) (γ.support.getD v 0) = ‖xi g n γ v - xi g n γ u‖ := rfl

theorem xi_zero (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) : xi g n γ 0 = 0 := by
  unfold xi
  rw [FineIncrementsAux.getD_zero]
  exact MarksOnPathAux.abPos_zero g n

/-- The structure of the fine exit marks `mf 0, …, mf rf` of radius `ϱ` of the walk `γ`. -/
structure FineData (g : RoadGeometry f) (n : ℕ+) (ϱ : ℝ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (rf : ℕ)
    (mf : ℕ → ℕ) : Prop where
  zero : mf 0 = 0
  strict : ∀ i, i < rf → mf i < mf (i + 1)
  lt_len : ∀ i, i ≤ rf → mf i < γ.support.length
  inner : ∀ i, i < rf → ∀ s, mf i < s → s < mf (i + 1) →
    abDist g n (γ.support.getD (mf i) 0) (γ.support.getD s 0) < ϱ
  last : ∀ s, mf rf < s → s < γ.support.length →
    abDist g n (γ.support.getD (mf rf) 0) (γ.support.getD s 0) < ϱ

theorem FineData.of_exit {ϱ : ℝ} {z : ℤ × ℤ} (γ : grid.Walk 0 z) {rf : ℕ} {mf : ℕ → ℕ}
    (hm : ∀ i, i ≤ rf → exitMark g n ϱ γ i = some (mf i)) (hnone : exitMark g n ϱ γ (rf + 1) =
      none) :
    FineData g n ϱ γ rf mf := by
  refine ⟨MarksOnPathAux.mark_zero g n ϱ γ hm, fun i hi => (MarksOnPathAux.mark_spec g n ϱ γ hm
    hi).1,
    fun i hi => MarksOnPathAux.mark_lt_length g n ϱ γ hm hi,
    fun i hi s h1 h2 => (MarksOnPathAux.mark_spec g n ϱ γ hm hi).2.2.2 s h1 h2, ?_⟩
  intro s hs hs'
  classical
  by_contra hcon
  rw [not_lt] at hcon
  have hne : exitMark g n ϱ γ (rf + 1) ≠ none := by
    have hex : ∃ s, mf rf < s ∧ s < γ.support.length ∧
        ϱ ≤ abDist g n (γ.support.getD (mf rf) 0) (γ.support.getD s 0) := ⟨s, hs, hs', hcon⟩
    simp only [exitMark, hm rf le_rfl, Option.bind_some]
    split_ifs
    simp
  exact hne hnone

/-- The fine marks, extended by the last vertex index `γ.length`. -/
def fineIdx {z : ℤ × ℤ} (γ : grid.Walk 0 z) (rf : ℕ) (mf : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a ≤ rf then mf a else γ.length

/-- The number of nondegenerate fine intervals. -/
def fineT {z : ℤ × ℤ} (γ : grid.Walk 0 z) (rf : ℕ) (mf : ℕ → ℕ) : ℕ :=
  if mf rf = γ.length then rf else rf + 1

theorem fineIdx_of_le {z : ℤ × ℤ} (γ : grid.Walk 0 z) {rf : ℕ} (mf : ℕ → ℕ) {a : ℕ} (h : a ≤ rf) :
    fineIdx γ rf mf a = mf a := by simp [fineIdx, h]

theorem fineIdx_of_gt {z : ℤ × ℤ} (γ : grid.Walk 0 z) {rf : ℕ} (mf : ℕ → ℕ) {a : ℕ} (h : rf < a) :
    fineIdx γ rf mf a = γ.length := by simp [fineIdx, show ¬ a ≤ rf by omega]

theorem fineT_le {z : ℤ × ℤ} (γ : grid.Walk 0 z) (rf : ℕ) (mf : ℕ → ℕ) : fineT γ rf mf ≤ rf + 1 :=
  by
  unfold fineT
  split_ifs <;> omega

theorem FineData.mono {ϱ : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ rf) : mf a ≤ mf b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (hfd.strict b (by omega)).le

theorem FineData.le_length {ϱ : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {a : ℕ} (ha : a ≤ rf) : mf a ≤ γ.length := by
  have := hfd.lt_len a ha
  rw [SimpleGraph.Walk.length_support] at this
  omega

theorem FineData.fineIdx_le {ϱ : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) (a : ℕ) : fineIdx γ rf mf a ≤ γ.length := by
  unfold fineIdx
  split_ifs with h
  · exact hfd.le_length h
  · exact le_rfl

theorem FineData.fineIdx_zero {ϱ : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) : fineIdx γ rf mf 0 = 0 := by
  rw [fineIdx_of_le γ mf (Nat.zero_le _), hfd.zero]

theorem FineData.fineIdx_mono {ϱ : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {a b : ℕ} (hab : a ≤ b) :
    fineIdx γ rf mf a ≤ fineIdx γ rf mf b := by
  by_cases hb : b ≤ rf
  · rw [fineIdx_of_le γ mf hb, fineIdx_of_le γ mf (hab.trans hb)]
    exact hfd.mono hab hb
  · rw [fineIdx_of_gt γ mf (a := b) (by omega)]
    exact hfd.fineIdx_le a

theorem FineData.fineIdx_strict {ϱ : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {a : ℕ} (ha : a < fineT γ rf mf) :
    fineIdx γ rf mf a < fineIdx γ rf mf (a + 1) := by
  have hT := fineT_le γ rf mf
  by_cases h : a < rf
  · rw [fineIdx_of_le γ mf h.le, fineIdx_of_le γ mf (by omega : a + 1 ≤ rf)]
    exact hfd.strict a h
  · have har : a = rf := by omega
    subst har
    rw [fineIdx_of_le γ mf le_rfl, fineIdx_of_gt γ mf (Nat.lt_succ_self _)]
    unfold fineT at ha
    split_ifs at ha with h1
    · omega
    · exact lt_of_le_of_ne (hfd.le_length le_rfl) h1

theorem fineIdx_fineT {z : ℤ × ℤ} (γ : grid.Walk 0 z) (rf : ℕ) (mf : ℕ → ℕ) :
    fineIdx γ rf mf (fineT γ rf mf) = γ.length := by
  unfold fineT
  split_ifs with h
  · rw [fineIdx_of_le γ mf le_rfl, h]
  · exact fineIdx_of_gt γ mf (Nat.lt_succ_self _)

/-! ### Fine intervals are small -/

theorem getD_lt_length_of_le {z : ℤ × ℤ} (γ : grid.Walk 0 z) {k : ℕ} (hk : k ≤ γ.length) :
    k < γ.support.length := by
  rw [SimpleGraph.Walk.length_support]
  omega

/-- A vertex of a fine interval before its right end is within `ϱ` of the interval's start. -/
theorem FineData.dist_base_lt {ϱ : ℝ} (hϱ : 0 < ϱ) {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ
  → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {a k : ℕ} (ha : a ≤ rf) (h1 : mf a ≤ k) (h2 : a = rf ∨
      k < mf (a + 1))
    (hk : k < γ.support.length) :
    abDist g n (γ.support.getD (mf a) 0) (γ.support.getD k 0) < ϱ := by
  rcases h1.eq_or_lt with h | h
  · rw [← h, abDist_self]
    exact hϱ
  · by_cases har : a = rf
    · subst har
      exact hfd.last k h hk
    · have h2' : k < mf (a + 1) := by
        rcases h2 with h2 | h2
        · exact absurd h2 har
        · exact h2
      exact hfd.inner a (lt_of_le_of_ne ha har) k h h2'

/-- A vertex of the closed fine interval `[ι a, ι (a+1)]` is within `ϱ + M / n` of its start. -/
theorem FineData.dist_base_le {ϱ : ℝ} (hϱ : 0 < ϱ) {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ
  → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {a k : ℕ} (ha : a ≤ rf) (h1 : mf a ≤ k)
    (h2 : k ≤ fineIdx γ rf mf (a + 1)) :
    abDist g n (γ.support.getD (mf a) 0) (γ.support.getD k 0) ≤ ϱ + MarksOnPathAux.stepConst g / (n
      : ℝ) := by
  have hM : 0 < MarksOnPathAux.stepConst g / (n : ℝ) := by
    have := MarksOnPathAux.stepConst_pos g
    positivity
  rcases h1.eq_or_lt with h | h
  · rw [← h, abDist_self]
    linarith
  · have hkL : k ≤ γ.length := h2.trans (hfd.fineIdx_le _)
    have hk1 : k - 1 < γ.support.length := getD_lt_length_of_le γ (by omega)
    have hk1' : mf a ≤ k - 1 := by omega
    have hlt := hfd.dist_base_lt hϱ ha hk1' (by
      by_cases hr : a < rf
      · right
        rw [fineIdx_of_le γ mf (by omega : a + 1 ≤ rf)] at h2
        omega
      · left
        omega) hk1
    have hstep := MarksOnPathAux.abDist_step_le g n
      (MarksOnPathAux.adj_getD γ (i := k - 1) (by rw [SimpleGraph.Walk.length_support]; omega))
    rw [show k - 1 + 1 = k by omega] at hstep
    have htri := MarksOnPathAux.abDist_triangle g n (γ.support.getD (mf a) 0) (γ.support.getD (k -
      1) 0)
      (γ.support.getD k 0)
    linarith

/-- A fine interval has trace diameter at most `2 (ϱ + M / n)`. -/
theorem FineData.diam_le {ϱ : ℝ} (hϱ : 0 < ϱ) {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {a k k' : ℕ} (ha : a ≤ rf) (h1 : fineIdx γ rf mf a ≤ k)
    (h2 : k ≤ fineIdx γ rf mf (a + 1)) (h3 : fineIdx γ rf mf a ≤ k') (h4 : k' ≤ fineIdx γ rf mf (a
      + 1)) :
    ‖xi g n γ k - xi g n γ k'‖ ≤ 2 * (ϱ + MarksOnPathAux.stepConst g / (n : ℝ)) := by
  rw [fineIdx_of_le γ mf ha] at h1 h3
  have e1 := hfd.dist_base_le hϱ ha h1 h2
  have e2 := hfd.dist_base_le hϱ ha h3 h4
  have htri := MarksOnPathAux.abDist_triangle g n (γ.support.getD k' 0) (γ.support.getD (mf a) 0)
    (γ.support.getD k 0)
  rw [abDist_comm g n (γ.support.getD k' 0) (γ.support.getD (mf a) 0)] at htri
  have : ‖xi g n γ k - xi g n γ k'‖ = abDist g n (γ.support.getD k' 0) (γ.support.getD k 0) := rfl
  rw [this]
  linarith

/-- A vertex of a terminal arc is within `H + M / n` of its mark. -/
theorem abDist_arc_le (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {H : ℝ} (hH : 0
  ≤ H)
    {t e c : ℕ} (he : terminalArcStart g n H γ t = some e) (h1 : e ≤ c) (h2 : c ≤ t)
    (ht : t < γ.support.length) :
    abDist g n (γ.support.getD c 0) (γ.support.getD t 0) ≤ H + MarksOnPathAux.stepConst g / (n : ℝ)
      := by
  have hM : 0 < MarksOnPathAux.stepConst g / (n : ℝ) := by
    have := MarksOnPathAux.stepConst_pos g
    positivity
  obtain ⟨het, -, hlt⟩ := terminalArcStart_spec g n H γ he
  rcases h1.eq_or_lt with h | h
  · rw [← h] at h2 ⊢
    have hstep := MarksOnPathAux.abDist_step_le g n (MarksOnPathAux.adj_getD γ (i := e) (by omega))
    rcases (show e + 1 ≤ t by omega).eq_or_lt with h' | h'
    · rw [← h'] at ht ⊢
      linarith
    · have h3 := hlt (e + 1) (by omega) h'
      have htri := MarksOnPathAux.abDist_triangle g n (γ.support.getD e 0) (γ.support.getD (e + 1)
        0)
        (γ.support.getD t 0)
      linarith
  · rcases h2.eq_or_lt with h' | h'
    · rw [h', abDist_self]
      linarith
    · have := hlt c h h'
      linarith

/-! ### Drawdown across good fine intervals -/

theorem chain_mono (x : ℕ → ℝ) {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (hg : ∀ a, a₁ ≤ a → a < a₂ → x a ≤
  x (a + 1)) :
    x a₁ ≤ x a₂ := by
  induction a₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    exact (ih fun a h1 h2 => hg a h1 (by omega)).trans (hg b hb (by omega))

/-- Across fine intervals meeting `[p, q]` whose first coordinate does not decrease, the first
coordinate of the path
falls by less than `2ϱ`. -/
theorem drawdown {ϱ : ℝ} (hϱ : 0 < ϱ) {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) {p q : ℕ}
    (hgood : ∀ a, a ≤ rf → p ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ q →
      0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0)
    {k k' : ℕ} (h1 : p ≤ k) (h2 : k ≤ k') (h3 : k' ≤ q) (hq : q ≤ γ.length) :
    xi g n γ k 0 - 2 * ϱ < xi g n γ k' 0 := by
  classical
  set idx : ℕ → ℕ := fun k => Nat.findGreatest (fun a => mf a ≤ k) rf with hidx
  have hP0 : ∀ k, (fun a => mf a ≤ k) 0 := fun k => by simp [hfd.zero]
  have I1 : ∀ k, idx k ≤ rf := fun k => Nat.findGreatest_le rf
  have I2 : ∀ k, mf (idx k) ≤ k := fun k =>
    Nat.findGreatest_spec (P := fun a => mf a ≤ k) (Nat.zero_le rf) (hP0 k)
  have I3 : ∀ k, idx k = rf ∨ k < mf (idx k + 1) := by
    intro k
    by_cases h : idx k = rf
    · exact Or.inl h
    · right
      have hlt : idx k < rf := lt_of_le_of_ne (I1 k) h
      have := Nat.findGreatest_is_greatest (P := fun a => mf a ≤ k) (Nat.lt_succ_self (idx k)) hlt
      simpa using this
  have I5 : ∀ k k', k ≤ k' → idx k ≤ idx k' := by
    intro k k' hkk
    exact Nat.findGreatest_mono_left (P := fun a => mf a ≤ k) (Q := fun a => mf a ≤ k')
      (fun a (ha : mf a ≤ k) => ha.trans hkk) rf
  have hkL : k' ≤ γ.length := h3.trans hq
  have hd : ∀ k, k ≤ γ.length → |xi g n γ k 0 - xi g n γ (mf (idx k)) 0| < ϱ := by
    intro k hk
    have := hfd.dist_base_lt hϱ (I1 k) (I2 k) (I3 k) (getD_lt_length_of_le γ hk)
    have h' : |xi g n γ k 0 - xi g n γ (mf (idx k)) 0| ≤ ‖xi g n γ k - xi g n γ (mf (idx k))‖ := by
      simpa using norm_le_pi_norm (xi g n γ k - xi g n γ (mf (idx k))) 0
    exact lt_of_le_of_lt h' this
  have hchain : xi g n γ (mf (idx k)) 0 ≤ xi g n γ (mf (idx k')) 0 := by
    refine chain_mono (fun a => xi g n γ (mf a) 0) (I5 k k' h2) fun a ha1 ha2 => ?_
    have har : a < rf := lt_of_lt_of_le ha2 (I1 k')
    have hk3 : k < mf (idx k + 1) := by
      rcases I3 k with h | h
      · omega
      · exact h
    have hm1 : mf (idx k + 1) ≤ mf (a + 1) := hfd.mono (by omega) (by omega)
    have hm2 : mf a ≤ k' := (hfd.mono ha2.le (I1 k')).trans (I2 k')
    have := hgood a har.le (by
      rw [fineIdx_of_le γ mf (by omega : a + 1 ≤ rf)]
      omega) (by
      rw [fineIdx_of_le γ mf har.le]
      omega)
    rw [fineIdx_of_le γ mf (by omega : a + 1 ≤ rf), fineIdx_of_le γ mf har.le] at this
    linarith
  have e1 := hd k (h2.trans hkL)
  have e2 := hd k' hkL
  rw [abs_lt] at e1 e2
  linarith [e1.2, e2.1]

/-! ### Increments -/

theorem abCoord_incr {z : ℤ × ℤ} (γ : grid.Walk 0 z) {rf : ℕ} {mf : ℕ → ℕ} (incr : ℕ → Plane)
    (hincr : ∀ i, incr i = (1 / (n : ℝ)) •
      (toPlane (if i < rf then γ.support.getD (mf (i + 1)) 0 else z) - toPlane (γ.support.getD (mf
      i) 0)))
    {t : ℕ} (ht : t ≤ rf) (j : Fin 2) :
    abCoord g (incr t) j = xi g n γ (fineIdx γ rf mf (t + 1)) j - xi g n γ (fineIdx γ rf mf t) j :=
    by
  rw [hincr t, MarksOnPathAux.abCoord_smul, MarksOnPathAux.abCoord_sub]
  unfold xi
  rw [MarksOnPathAux.abPos_eq_mul, MarksOnPathAux.abPos_eq_mul, fineIdx_of_le γ mf ht]
  by_cases h : t < rf
  · rw [fineIdx_of_le γ mf (by omega : t + 1 ≤ rf)]
    simp only [h, ↓reduceIte]
    ring
  · obtain rfl : t = rf := by omega
    rw [fineIdx_of_gt γ mf (Nat.lt_succ_self _)]
    simp only [lt_self_iff_false, ↓reduceIte, FineIncrementsAux.getD_length]
    ring

/-! ### Large scale -/

theorem exists_N0 (M δ₀ : ℝ) (hδ₀ : 0 < δ₀) : ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n → M / (n : ℝ) < δ₀ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (M / δ₀)
  refine ⟨⟨k + 1, Nat.succ_pos k⟩, fun n hn => ?_⟩
  have hn' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast (show k + 1 ≤ (n : ℕ) from hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  rw [div_lt_iff₀ hnpos]
  rw [div_lt_iff₀ hδ₀] at hk
  nlinarith

end AhlbergHoffman.Strict.Improvement.ExtractionIrregularAux
