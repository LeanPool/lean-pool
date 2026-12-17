/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MultithresholdGraphs.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resolution of Puleo (2020), Open Questions 2 & 3 on Multithreshold Graph Classes `C_t`

Complete Lean 4 proof resolving both open questions of Gregory J. Puleo,
"Some Results on Multithreshold Graphs", *Graphs and Combinatorics* 36(3) (2020), 913–919
(`arXiv:1905.00099`):
- `puleo_open_question_3_false : ¬ OpenQuestion3` (`C_t ≠ C_{t'}` for all distinct `t, t' > 1`),
- `puleo_open_question_2_true : OpenQuestion2` (uncountably many distinct classes `C_t`).

## Proof Architecture
1. Isomorphism invariance and strict perturbation of vertex ranks.
2. The complement involution from the proof of Theorem 1 in Le's note
   (`isMinusOneOneTThreshold_compl_iff`, `t ↦ (t + 3) / (t - 1)`).
3. Exact threshold cutoffs `I(3 K_2) = (3, ∞)` and `I((3 K_2)ᶜ) = (1, 3)` separating across `t = 3`.
4. Master gluing reduction from dense separation on `(1, 3)` to injectivity on `(1, ∞)`.
5. Rescaling a `(1/2 + ℤ/Q)` lattice to construct open-band representations.
6. Reflection-cycle telescoping lower bound (`reflection_cycle_lt_param`).
7. Translation-invariant `5 × 4` bipartite band-forcing gadget (`bipartite5x4_force`).
8. The reflection-walk family `H_{k, Q}` separates parameters on `(1, 3)`.
-/

@[expose] public section

namespace MultithresholdGraphs.ClassesCt

/-- Explicit `(-1, 1, t)`-representation of `G` (Puleo 2020, Sections 1–2):
for all `v ≠ w`, `G.Adj v w ↔ r v + r w ∈ [-1, 1) ∪ [t, ∞)`. -/
def IsMinusOneOneTRep {V : Type*} (t : ℝ) (G : SimpleGraph V) (r : V → ℝ) : Prop :=
  ∀ v w : V, v ≠ w →
    (G.Adj v w ↔ ((-1 : ℝ) ≤ r v + r w ∧ r v + r w < 1) ∨ t ≤ r v + r w)

/-- `G` is a `(-1, 1, t)`-threshold graph (for `t > 1`, equivalent to
`IsMultithresholdWith ![-1, 1, t] G`). -/
def IsMinusOneOneTThreshold {V : Type*} (t : ℝ) (G : SimpleGraph V) : Prop :=
  ∃ r : V → ℝ, IsMinusOneOneTRep t G r

/-- For `t : ℝ` (with `t > 1`), `classCt t` (`C_t` in Puleo 2020) is the class of finite simple
`(-1, 1, t)`-threshold graphs. -/
def classCt (t : ℝ) : Set FinGraph :=
  {G : FinGraph | IsMinusOneOneTThreshold t G.2}

private theorem three_thresholds_iff (x t : ℝ) (ht : 1 < t) :
    ((-1 ≤ x ∧ x < 1) ∨ t ≤ x) ↔
      Odd ((Finset.univ.filter fun i : Fin 3 ↦ ![-1, 1, t] i ≤ x).card) := by
  have all_indices : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [all_indices]
  by_cases low : -1 ≤ x
  · by_cases middle : 1 ≤ x
    · by_cases high : t ≤ x
      · have filtered : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ ![-1, 1, t] i ≤ x) =
            {0, 1, 2} := by
          ext i
          fin_cases i <;> simp [low, middle, high]
        rw [filtered]
        have odd : Odd ({0, 1, 2} : Finset (Fin 3)).card := by decide
        simpa only [high, or_true, true_iff] using odd
      · have filtered : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ ![-1, 1, t] i ≤ x) =
            {0, 1} := by
          ext i
          fin_cases i <;> simp [low, middle, high]
        rw [filtered]
        simp [not_lt.mpr middle, high]
    · have high : ¬ t ≤ x := fun h ↦ middle (ht.le.trans h)
      have filtered : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ ![-1, 1, t] i ≤ x) =
          {0} := by
        ext i
        fin_cases i <;> simp [low, middle, high]
      rw [filtered]
      simp [low, lt_of_not_ge middle]
  · have middle : ¬ 1 ≤ x := fun h ↦ low (by linarith)
    have high : ¬ t ≤ x := fun h ↦ middle (ht.le.trans h)
    have filtered : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ ![-1, 1, t] i ≤ x) =
        ∅ := by
      ext i
      fin_cases i <;> simp [low, middle, high]
    rw [filtered]
    simp [low, high]

/-- The explicit rank-sum bands give the same adjacency relation as the parity of
the number of thresholds passed. -/
theorem isMinusOneOneTThreshold_iff_multithreshold {V : Type*} {t : ℝ} (ht : 1 < t)
    (G : SimpleGraph V) :
    IsMinusOneOneTThreshold t G ↔ IsMultithresholdWith ![-1, 1, t] G := by
  have increasing : StrictMono (![-1, 1, t] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨increasing, r, fun v w h ↦ (hr v w h).trans (three_thresholds_iff _ t ht)⟩
  · rintro ⟨_, r, hr⟩
    exact ⟨r, fun v w h ↦ (hr v w h).trans (three_thresholds_iff _ t ht).symm⟩

/-- Puleo (2020), Open Question 3:
"Are there distinct real numbers `t, t' > 1` such that `C_t = C_{t'}`?" -/
def OpenQuestion3 : Prop :=
  ∃ t t' : ℝ, 1 < t ∧ 1 < t' ∧ t ≠ t' ∧ classCt t = classCt t'

/-- Puleo (2020), Open Question 2:
"Are there uncountably many distinct classes `C_t`?" (for `t > 1`). -/
def OpenQuestion2 : Prop :=
  ¬ (classCt '' Set.Ioi (1 : ℝ)).Countable

/-! ### 1. Isomorphism Invariance & Strict Perturbation Lemma -/

/-- Graph isomorphism invariance of `IsMinusOneOneTThreshold`. -/
theorem isMinusOneOneTThreshold_congr {V W : Type*} {t : ℝ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsMinusOneOneTThreshold t G ↔ IsMinusOneOneTThreshold t H := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun w ↦ r (e.symm w), fun w₁ w₂ hw ↦ ?_⟩
    have hvw : e.symm w₁ ≠ e.symm w₂ := fun h ↦ hw (e.symm.injective h)
    simpa [e.symm.map_rel_iff] using hr (e.symm w₁) (e.symm w₂) hvw
  · rintro ⟨r, hr⟩
    refine ⟨fun v ↦ r (e v), fun v₁ v₂ hv ↦ ?_⟩
    have hvw : e v₁ ≠ e v₂ := fun h ↦ hv (e.injective h)
    simpa [e.map_rel_iff] using hr (e v₁) (e v₂) hvw

/-- Strict `(-1, 1, t)`-representation avoiding all boundary values `{-1, 1, t}`:
edges lie strictly in `(-1, 1) ∪ (t, ∞)` and non-edges lie strictly in `(-∞, -1) ∪ (1, t)`. -/
def IsStrictMinusOneOneTRep {V : Type*} (t : ℝ) (G : SimpleGraph V) (r : V → ℝ) : Prop :=
  ∀ v w : V, v ≠ w →
    (G.Adj v w → ((-1 : ℝ) < r v + r w ∧ r v + r w < 1) ∨ t < r v + r w) ∧
    (¬ G.Adj v w → r v + r w < -1 ∨ (1 < r v + r w ∧ r v + r w < t))

lemma IsStrictMinusOneOneTRep.to_isMinusOneOneTRep {V : Type*} {t : ℝ} (ht : 1 < t)
    {G : SimpleGraph V} {r : V → ℝ} (hr : IsStrictMinusOneOneTRep t G r) :
    IsMinusOneOneTRep t G r := by
  intro v w hvw
  obtain ⟨hadj, hnadj⟩ := hr v w hvw
  constructor
  · intro h
    rcases hadj h with ⟨h1, h2⟩ | ht'
    · exact Or.inl ⟨le_of_lt h1, h2⟩
    · exact Or.inr (le_of_lt ht')
  · intro h
    by_contra hn
    rcases hnadj hn with hlt | ⟨h1, h2⟩ <;> rcases h with ⟨ha, hb⟩ | hc <;> linarith

lemma IsStrictMinusOneOneTRep.ne_thresholds {V : Type*} {t : ℝ} (ht : 1 < t) {G : SimpleGraph V}
    {r : V → ℝ} (hr : IsStrictMinusOneOneTRep t G r) {v w : V} (hvw : v ≠ w) :
    r v + r w ≠ -1 ∧ r v + r w ≠ 1 ∧ r v + r w ≠ t := by
  by_cases h : G.Adj v w
  · rcases (hr v w hvw).1 h with ⟨h1, h2⟩ | h3 <;> refine ⟨by linarith, by linarith, by linarith⟩
  · rcases (hr v w hvw).2 h with h1 | ⟨h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

lemma IsStrictMinusOneOneTRep.edge_gt_neg_one {V : Type*} {t : ℝ} (ht : 1 < t) {G : SimpleGraph V}
    {r : V → ℝ} (hr : IsStrictMinusOneOneTRep t G r) {v w : V} (h : G.Adj v w) :
    (-1 : ℝ) < r v + r w := by
  rcases (hr v w (G.ne_of_adj h)).1 h with ⟨h1, _⟩ | h2 <;> linarith

lemma IsStrictMinusOneOneTRep.nonedge_lt_t {V : Type*} {t : ℝ} (ht : 1 < t) {G : SimpleGraph V}
    {r : V → ℝ} (hr : IsStrictMinusOneOneTRep t G r) {v w : V} (hvw : v ≠ w) (h : ¬ G.Adj v w) :
    r v + r w < t := by
  rcases (hr v w hvw).2 h with h1 | ⟨_, h2⟩ <;> linarith

/-- Three-threshold boundary avoidance, a consequence of the general perturbation lemma
in Jamison and Sprague, *Double-threshold permutation graphs*, Lemma 2.1. The ranks
can be chosen so every distinct-vertex rank sum avoids the fixed thresholds `{-1, 1, t}`. -/
theorem isMinusOneOneTThreshold_iff_strict {V : Type*} [Finite V] {t : ℝ} (ht : 1 < t)
    (G : SimpleGraph V) :
    IsMinusOneOneTThreshold t G ↔ ∃ r : V → ℝ, IsStrictMinusOneOneTRep t G r := by
  constructor
  · rintro ⟨r, hr⟩
    cases nonempty_fintype V
    classical
    let ths : Finset ℝ := {-1, 1, t}
    let rawGaps : Finset ℝ :=
      ((Finset.univ : Finset (V × V)) ×ˢ ths).image (fun p ↦ p.2 - (r p.1.1 + r p.1.2))
    let gaps : Finset ℝ := insert (1 : ℝ) (rawGaps.filter (fun d ↦ 0 < d))
    have hmem1 : (1 : ℝ) ∈ gaps := Finset.mem_insert_self 1 _
    let m : ℝ := gaps.min' ⟨1, hmem1⟩
    have hm_pos : 0 < m := by
      have hm_in : m ∈ gaps := Finset.min'_mem gaps ⟨1, hmem1⟩
      rcases Finset.mem_insert.mp hm_in with hm1 | hflt
      · linarith
      · exact (Finset.mem_filter.mp hflt).2
    let δ : ℝ := m / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt : ∀ (u v : V) (θ : ℝ), θ ∈ ths → r u + r v < θ →
        (r u + δ / 2) + (r v + δ / 2) < θ := by
      intro u v θ hθ hlt
      have hd_pos : 0 < θ - (r u + r v) := by linarith
      have hd_raw : θ - (r u + r v) ∈ rawGaps := by
        refine Finset.mem_image.mpr ⟨((u, v), θ), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hθ⟩
      have hd_gaps : θ - (r u + r v) ∈ gaps :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hd_raw, hd_pos⟩)
      have hm_le : m ≤ θ - (r u + r v) := Finset.min'_le gaps _ hd_gaps
      dsimp [δ]
      linarith
    refine ⟨fun v ↦ r v + δ / 2, fun v w hvw ↦ ⟨?_, ?_⟩⟩
    · intro hadj
      rcases (hr v w hvw).mp hadj with ⟨h1, h2⟩ | h3
      · left
        exact ⟨by linarith, hδ_lt v w 1 (by simp [ths]) h2⟩
      · right
        linarith
    · intro hnadj
      have hnot : ¬ (((-1 : ℝ) ≤ r v + r w ∧ r v + r w < 1) ∨ t ≤ r v + r w) :=
        fun h ↦ hnadj ((hr v w hvw).mpr h)
      by_cases h0 : r v + r w < -1
      · left
        exact hδ_lt v w (-1) (by simp [ths]) h0
      · right
        have hge1 : 1 ≤ r v + r w := by
          by_contra hlt1
          exact hnot (Or.inl ⟨not_lt.mp h0, not_le.mp hlt1⟩)
        have hltt : r v + r w < t := by
          by_contra hget
          exact hnot (Or.inr (not_lt.mp hget))
        exact ⟨by linarith, hδ_lt v w t (by simp [ths]) hltt⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, hr.to_isMinusOneOneTRep ht⟩

/-! ### 2. Complement Involution (`t ↦ (t + 3) / (t - 1)`) -/

/-- Complement involution `φ(t) = (t + 3) / (t - 1)` from the proof of Theorem 1 in Le's note. -/
noncomputable def complementParam (t : ℝ) : ℝ := (t + 3) / (t - 1)

lemma complementParam_gt_one {t : ℝ} (ht : 1 < t) : 1 < complementParam t := by
  unfold complementParam
  rw [one_lt_div (by linarith)]
  linarith

lemma complementParam_involutive {t : ℝ} (ht : 1 < t) :
    complementParam (complementParam t) = t := by
  unfold complementParam
  have h1 : t - 1 ≠ 0 := by linarith
  have h2 : (t + 3) / (t - 1) - 1 ≠ 0 := by
    have := complementParam_gt_one ht
    unfold complementParam at this
    linarith
  field_simp
  ring

lemma complementParam_strictAnti {t t' : ℝ} (ht : 1 < t) (htt' : t < t') :
    complementParam t' < complementParam t := by
  unfold complementParam
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma complementParam_lt_three {t : ℝ} (ht : 3 < t) : complementParam t < 3 := by
  unfold complementParam
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma isMinusOneOneTThreshold_compl_of {V : Type*} [Finite V] {t : ℝ} (ht : 1 < t)
    {G : SimpleGraph V} (hG : IsMinusOneOneTThreshold t G) :
    IsMinusOneOneTThreshold ((t + 3) / (t - 1)) Gᶜ := by
  obtain ⟨r, hr⟩ := (isMinusOneOneTThreshold_iff_strict ht G).mp hG
  have hpos : 0 < t - 1 := by linarith
  have ht' : 1 < (t + 3) / (t - 1) := complementParam_gt_one ht
  rw [isMinusOneOneTThreshold_iff_strict ht' Gᶜ]
  refine ⟨fun v ↦ (t + 1 - 4 * r v) / (2 * (t - 1)), fun v w hvw ↦ ?_⟩
  have hsum : (t + 1 - 4 * r v) / (2 * (t - 1)) + (t + 1 - 4 * r w) / (2 * (t - 1)) =
      (t + 1 - 2 * (r v + r w)) / (t - 1) := by
    have hne : t - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hsum, SimpleGraph.compl_adj]
  obtain ⟨hadj, hnadj⟩ := hr v w hvw
  constructor
  · rintro ⟨_, hn⟩
    rcases hnadj hn with hL | ⟨hM1, hM2⟩
    · right
      exact div_lt_div_of_pos_right (by linarith) hpos
    · left
      constructor
      · rw [lt_div_iff₀ hpos]; linarith
      · rw [div_lt_one hpos]; linarith
  · intro hnc
    have hadj_vw : G.Adj v w := by
      by_contra hn
      exact hnc ⟨hvw, hn⟩
    rcases hadj hadj_vw with ⟨hR1, hR2⟩ | hY
    · right
      constructor
      · rw [one_lt_div hpos]; linarith
      · exact div_lt_div_of_pos_right (by linarith) hpos
    · left
      rw [div_lt_iff₀ hpos]; linarith

/-- **Complement Involution**: for every finite graph `G` and every `t > 1`,
`G` is `(-1, 1, t)`-threshold iff `Gᶜ` is `(-1, 1, (t + 3) / (t - 1))`-threshold. -/
theorem isMinusOneOneTThreshold_compl_iff {V : Type*} [Finite V] {t : ℝ} (ht : 1 < t)
    (G : SimpleGraph V) :
    IsMinusOneOneTThreshold t G ↔ IsMinusOneOneTThreshold ((t + 3) / (t - 1)) Gᶜ := by
  constructor
  · exact isMinusOneOneTThreshold_compl_of ht
  · intro hGc
    have ht' : 1 < (t + 3) / (t - 1) := complementParam_gt_one ht
    have hGcc := isMinusOneOneTThreshold_compl_of ht' hGc
    have hinv : ((t + 3) / (t - 1) + 3) / ((t + 3) / (t - 1) - 1) = t :=
      complementParam_involutive ht
    simpa [hinv, compl_compl] using hGcc

/-! ### 3. Exact Cutoff of `3 K_2` and `(3 K_2)ᶜ` at `t = 3` -/

/-- `3 K_2` on `Fin 6`: disjoint edges `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def ThreeK2 : SimpleGraph (Fin 6) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma threeK2_gt_three_ordered {t : ℝ} (ht : 1 < t) {r : Fin 6 → ℝ}
    (hr : IsStrictMinusOneOneTRep t ThreeK2 r)
    (i0 i1 i2 : Fin 3) (h01 : i0 ≠ i1) (_h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hb01 : max (r ⟨2 * i0.val, by omega⟩) (r ⟨2 * i0.val + 1, by omega⟩) ≤
            max (r ⟨2 * i1.val, by omega⟩) (r ⟨2 * i1.val + 1, by omega⟩))
    (hb12 : max (r ⟨2 * i1.val, by omega⟩) (r ⟨2 * i1.val + 1, by omega⟩) ≤
            max (r ⟨2 * i2.val, by omega⟩) (r ⟨2 * i2.val + 1, by omega⟩)) :
    3 < t := by
  let u : Fin 3 → Fin 6 := fun i ↦ ⟨2 * i.val, by omega⟩
  let v : Fin 3 → Fin 6 := fun i ↦ ⟨2 * i.val + 1, by omega⟩
  let A : Fin 3 → ℝ := fun i ↦ min (r (u i)) (r (v i))
  let B : Fin 3 → ℝ := fun i ↦ max (r (u i)) (r (v i))
  have hB01 : B i0 ≤ B i1 := hb01
  have hB12 : B i1 ≤ B i2 := hb12
  have hAB : ∀ i, A i ≤ B i := fun i ↦ min_le_max
  have hsumAB : ∀ i, A i + B i = r (u i) + r (v i) := fun i ↦ min_add_max _ _
  have hadj_edge : ∀ i, ThreeK2.Adj (u i) (v i) := by
    intro i
    refine ⟨?_, ?_⟩
    · dsimp [u, v]; omega
    · intro h
      have := congrArg Fin.val h
      dsimp [u, v] at this
      omega
  have hB_gt : ∀ i, (-1 / 2 : ℝ) < B i := by
    intro i
    have hgt : (-1 : ℝ) < r (u i) + r (v i) := hr.edge_gt_neg_one ht (hadj_edge i)
    have h1 := hAB i
    have h2 := hsumAB i
    linarith
  -- Every cross pair `(x, y)` between distinct edges `i ≠ j` is a non-edge of `ThreeK2`.
  have hcross_nonadj : ∀ {i j : Fin 3} (hij : i ≠ j) (x y : Fin 6),
      (x = u i ∨ x = v i) → (y = u j ∨ y = v j) → x ≠ y ∧ ¬ ThreeK2.Adj x y := by
    intro i j hij x y hx hy
    have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hxdiv : x.val / 2 = i.val := by
      rcases hx with rfl | rfl <;> (dsimp [u, v]; omega)
    have hydiv : y.val / 2 = j.val := by
      rcases hy with rfl | rfl <;> (dsimp [u, v]; omega)
    refine ⟨?_, ?_⟩
    · intro hxy; rw [hxy, hydiv] at hxdiv; exact hij_val hxdiv.symm
    · rintro ⟨hdiv, _⟩; rw [hxdiv, hydiv] at hdiv; exact hij_val hdiv
  have hcross_band : ∀ {i j : Fin 3} (hij : i ≠ j) (sx sy : ℝ),
      (sx = A i ∨ sx = B i) → (sy = A j ∨ sy = B j) →
      sx + sy < -1 ∨ (1 < sx + sy ∧ sx + sy < t) := by
    intro i j hij sx sy hsx hsy
    have hx_mem : ∃ x : Fin 6, (x = u i ∨ x = v i) ∧ sx = r x := by
      rcases hsx with rfl | rfl
      · rcases min_choice (r (u i)) (r (v i)) with h | h
        · exact ⟨u i, Or.inl rfl, h⟩
        · exact ⟨v i, Or.inr rfl, h⟩
      · rcases max_choice (r (u i)) (r (v i)) with h | h
        · exact ⟨u i, Or.inl rfl, h⟩
        · exact ⟨v i, Or.inr rfl, h⟩
    have hy_mem : ∃ y : Fin 6, (y = u j ∨ y = v j) ∧ sy = r y := by
      rcases hsy with rfl | rfl
      · rcases min_choice (r (u j)) (r (v j)) with h | h
        · exact ⟨u j, Or.inl rfl, h⟩
        · exact ⟨v j, Or.inr rfl, h⟩
      · rcases max_choice (r (u j)) (r (v j)) with h | h
        · exact ⟨u j, Or.inl rfl, h⟩
        · exact ⟨v j, Or.inr rfl, h⟩
    obtain ⟨x, hx, rfl⟩ := hx_mem
    obtain ⟨y, hy, rfl⟩ := hy_mem
    obtain ⟨hne, hnadj⟩ := hcross_nonadj hij x y hx hy
    exact (hr x y hne).2 hnadj
  -- Step 1: `1 < B i0 + B i1` and `B i1 + B i2 < t`
  have hBB01 : 1 < B i0 + B i1 := by
    rcases hcross_band h01 (B i0) (B i1) (Or.inr rfl) (Or.inr rfl) with hL | ⟨hM1, _⟩
    · linarith [hB_gt i0, hB_gt i1]
    · exact hM1
  have hBB12 : B i1 + B i2 < t := by
    rcases hcross_band h12 (B i1) (B i2) (Or.inr rfl) (Or.inr rfl) with hL | ⟨_, hM2⟩
    · linarith [hB_gt i1, hB_gt i2]
    · exact hM2
  -- Step 2: Edge `i1` lies in `(-1, 1)` since `A i1 + B i1 ≤ B i1 + B i2 < t`
  have hEdge1 : -1 < A i1 + B i1 ∧ A i1 + B i1 < 1 := by
    have he := (hr (u i1) (v i1) (ThreeK2.ne_of_adj (hadj_edge i1))).1 (hadj_edge i1)
    rw [← hsumAB i1] at he
    rcases he with hR | hY
    · exact hR
    · have := hAB i1; linarith
  -- Step 3: `A i1 + B i0 < -1` since `A i1 + B i0 ≤ A i1 + B i1 < 1`
  have hA1B0 : A i1 + B i0 < -1 := by
    rcases hcross_band h01.symm (A i1) (B i0) (Or.inl rfl) (Or.inr rfl) with hL | ⟨hM1, _⟩
    · exact hL
    · linarith [hEdge1.2]
  -- Step 4: `1 < A i1 + B i2` since `-1 < A i1 + B i1 ≤ A i1 + B i2`
  have hA1B2 : 1 < A i1 + B i2 := by
    rcases hcross_band h12 (A i1) (B i2) (Or.inl rfl) (Or.inr rfl) with hL | ⟨hM1, _⟩
    · linarith [hEdge1.1]
    · exact hM1
  -- Step 5: `3 < (B i0 + B i1) - (A i1 + B i0) + (A i1 + B i2) = B i1 + B i2 < t`
  linarith

/-- **Exact Threshold of `3 K_2`** (sharpness of Puleo 2020, Lemma 1 at `p = 3`):
for `t > 1`, `3 K_2 ∈ C_t` iff `3 < t`. -/
theorem isMinusOneOneTThreshold_threeK2_iff {t : ℝ} (ht : 1 < t) :
    IsMinusOneOneTThreshold t ThreeK2 ↔ 3 < t := by
  constructor
  · intro hG
    obtain ⟨r, hr⟩ := (isMinusOneOneTThreshold_iff_strict ht ThreeK2).mp hG
    let b0 := max (r 0) (r 1)
    let b1 := max (r 2) (r 3)
    let b2 := max (r 4) (r 5)
    rcases le_total b0 b1 with h01 | h10 <;>
      rcases le_total b1 b2 with h12 | h21 <;>
      rcases le_total b0 b2 with h02 | h20
    · exact threeK2_gt_three_ordered ht hr 0 1 2 (by decide) (by decide) (by decide) h01 h12
    · exact threeK2_gt_three_ordered ht hr 0 1 2 (by decide) (by decide) (by decide) h01 h12
    · exact threeK2_gt_three_ordered ht hr 0 2 1 (by decide) (by decide) (by decide) h02 h21
    · exact threeK2_gt_three_ordered ht hr 2 0 1 (by decide) (by decide) (by decide) h20 h01
    · exact threeK2_gt_three_ordered ht hr 1 0 2 (by decide) (by decide) (by decide) h10 h02
    · exact threeK2_gt_three_ordered ht hr 1 2 0 (by decide) (by decide) (by decide) h12 h20
    · exact threeK2_gt_three_ordered ht hr 2 1 0 (by decide) (by decide) (by decide) h21 h10
    · exact threeK2_gt_three_ordered ht hr 2 1 0 (by decide) (by decide) (by decide) h21 h10
  · intro ht3
    let d : ℝ := (t + 3) / 6
    have hd1 : 1 < d := by dsimp [d]; linarith
    have hd3 : 3 * d < t := by dsimp [d]; linarith
    let r : Fin 6 → ℝ := ![0, 0, -d, d, -2 * d, 2 * d]
    refine ⟨r, fun v w hvw ↦ ?_⟩
    change (v.val / 2 = w.val / 2 ∧ v ≠ w) ↔ ((-1 : ℝ) ≤ r v + r w ∧ r v + r w < 1) ∨ t ≤ r v + r w
    fin_cases v <;> fin_cases w
    all_goals try exact (hvw rfl).elim
    all_goals norm_num [r]
    all_goals exact ⟨fun _ ↦ by linarith, by linarith⟩

/-- **Exact Threshold of `(3 K_2)ᶜ`**: for `t > 1`, `(3 K_2)ᶜ ∈ C_t` iff `t < 3`. -/
theorem isMinusOneOneTThreshold_compl_threeK2_iff {t : ℝ} (ht : 1 < t) :
    IsMinusOneOneTThreshold t ThreeK2ᶜ ↔ t < 3 := by
  have h := isMinusOneOneTThreshold_compl_iff ht (ThreeK2ᶜ)
  rw [compl_compl] at h
  have hgt1 : 1 < (t + 3) / (t - 1) := complementParam_gt_one ht
  rw [h, isMinusOneOneTThreshold_threeK2_iff hgt1, lt_div_iff₀ (by linarith)]
  constructor <;> intro <;> linarith

/-! ### 4. Master Gluing Reduction to Dense Cutoffs on `(1, 3)` -/

/-- Given separation of every pair `1 < t < t' < 3` by some `G ∈ classCt t' \ classCt t`,
`classCt` separates **all** pairs `1 < t < t'` across `(1, ∞)`. -/
theorem classCt_ne_of_lt_of_sep_below_three
    (hsep : ∀ t t' : ℝ, 1 < t → t < t' → t' < 3 → ∃ G : FinGraph, G ∈ classCt t' ∧ G ∉ classCt t)
    {t t' : ℝ} (ht : 1 < t) (htt' : t < t') :
    classCt t ≠ classCt t' := by
  have ht' : 1 < t' := lt_trans ht htt'
  by_cases ht'3 : t' < 3
  · obtain ⟨G, hGt', hGt⟩ := hsep t t' ht htt' ht'3
    intro heq
    rw [heq] at hGt
    exact hGt hGt'
  · have h3le : 3 ≤ t' := not_lt.mp ht'3
    rcases lt_trichotomy t 3 with ht3 | rfl | h3t
    · -- `1 < t < 3 ≤ t'`: separated by `(3 K_2)ᶜ`
      intro heq
      have h_in : (⟨6, ThreeK2ᶜ⟩ : FinGraph) ∈ classCt t :=
        (isMinusOneOneTThreshold_compl_threeK2_iff ht).mpr ht3
      have h_out : (⟨6, ThreeK2ᶜ⟩ : FinGraph) ∉ classCt t' := by
        simp [classCt, isMinusOneOneTThreshold_compl_threeK2_iff ht', not_lt.mpr h3le]
      rw [heq] at h_in
      exact h_out h_in
    · -- `3 = t < t'`: separated by `3 K_2`
      intro heq
      have h_out : (⟨6, ThreeK2⟩ : FinGraph) ∉ classCt 3 := by
        simp [classCt, isMinusOneOneTThreshold_threeK2_iff (by norm_num : (1 : ℝ) < 3)]
      have h_in : (⟨6, ThreeK2⟩ : FinGraph) ∈ classCt t' :=
        (isMinusOneOneTThreshold_threeK2_iff ht').mpr htt'
      rw [← heq] at h_in
      exact h_out h_in
    · -- `3 < t < t'`: map back into `(1, 3)` via `complementParam`
      let u := complementParam t'
      let u' := complementParam t
      have hu : 1 < u := complementParam_gt_one ht'
      have huu' : u < u' := complementParam_strictAnti ht htt'
      have hu'3 : u' < 3 := complementParam_lt_three h3t
      obtain ⟨⟨n, G⟩, hGu', hGu⟩ := hsep u u' hu huu' hu'3
      intro heq
      have hGct : (⟨n, Gᶜ⟩ : FinGraph) ∈ classCt t := by
        have hc : IsMinusOneOneTThreshold ((u' + 3) / (u' - 1)) Gᶜ :=
          (isMinusOneOneTThreshold_compl_iff (lt_trans hu huu') G).mp hGu'
        have hinv : (u' + 3) / (u' - 1) = t := complementParam_involutive ht
        rw [hinv] at hc
        exact hc
      have hGct' : (⟨n, Gᶜ⟩ : FinGraph) ∉ classCt t' := by
        intro hmem
        have hc := (isMinusOneOneTThreshold_compl_iff ht' Gᶜ).mp hmem
        rw [compl_compl] at hc
        exact hGu hc
      rw [heq] at hGct
      exact hGct' hGct

/-- Master injectivity theorem on `Set.Ioi (1 : ℝ)` given separation on `(1, 3)`. -/
theorem injOn_classCt_of_sep_below_three
    (hsep : ∀ t t' : ℝ, 1 < t → t < t' → t' < 3 → ∃ G : FinGraph, G ∈ classCt t' ∧ G ∉ classCt t) :
    Set.InjOn classCt (Set.Ioi (1 : ℝ)) := by
  intro t ht t' ht' heq
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · exact absurd heq (classCt_ne_of_lt_of_sep_below_three hsep ht hlt)
  · rfl
  · exact absurd heq.symm (classCt_ne_of_lt_of_sep_below_three hsep ht' hgt)

/-- Master resolution of `¬ OpenQuestion3` from separation on `(1, 3)`. -/
theorem not_openQuestion3_of_sep_below_three
    (hsep : ∀ t t' : ℝ, 1 < t → t < t' → t' < 3 → ∃ G : FinGraph, G ∈ classCt t' ∧ G ∉ classCt t) :
    ¬ OpenQuestion3 := by
  rintro ⟨t, t', ht, ht', hne, heq⟩
  exact hne (injOn_classCt_of_sep_below_three hsep ht ht' heq)

/-- Master resolution of `OpenQuestion2` from separation on `(1, 3)`. -/
theorem openQuestion2_of_sep_below_three
    (hsep : ∀ t t' : ℝ, 1 < t → t < t' → t' < 3 → ∃ G : FinGraph, G ∈ classCt t' ∧ G ∉ classCt t) :
    OpenQuestion2 := by
  intro hcnt
  let f : ℝ → Set FinGraph := fun x ↦ classCt (Real.exp x + 1)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx : (1 : ℝ) < Real.exp x + 1 := by linarith [Real.exp_pos x]
    have hy : (1 : ℝ) < Real.exp y + 1 := by linarith [Real.exp_pos y]
    have hexp : Real.exp x + 1 = Real.exp y + 1 :=
      injOn_classCt_of_sep_below_three hsep hx hy hxy
    exact Real.exp_injective (by linarith)
  have hsub : Set.range f ⊆ classCt '' Set.Ioi (1 : ℝ) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Real.exp x + 1, Set.mem_Ioi.mpr ?_, rfl⟩
    linarith [Real.exp_pos x]
  have hrange_cnt : (Set.range f).Countable := hcnt.mono hsub
  have : Countable (Set.range f) := hrange_cnt.to_subtype
  have : Countable ℝ := Function.Injective.countable (f := Set.rangeFactorization f)
    (fun x y hxy ↦ hinj (congrArg Subtype.val hxy))
  exact Cardinal.not_countable_real Set.countable_univ

/-! ### 5. Lattice Scaling Existence Theorem (`openBandGraph`) -/

/-- Open-band graph on `V` determined by skeleton ranks `Y : V → ℝ` and upper cutoff `c : ℝ`:
two distinct vertices `u ≠ v` are adjacent iff `Y u + Y v ∈ (-1, 1) ∪ (c, ∞)`. -/
def openBandGraph {V : Type*} (Y : V → ℝ) (c : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (((-1 : ℝ) < Y u + Y v ∧ Y u + Y v < 1) ∨ c < Y u + Y v)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (by linarith)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Universal Lattice Scaling Existence**: if every vertex `v : V` has skeleton rank
`Y v = 1/2 + z v / Q` (`Q ≥ 2`, `z : V → ℤ`) and `c = 1 + m / Q` (`m ≥ 1`), then
`openBandGraph Y c` is `(-1, 1, t')`-threshold for every `t' ∈ (c, (c * Q + 1) / (Q - 1))`. -/
theorem openBandGraph_isMinusOneOneTThreshold_above {V : Type*} {Q m : ℕ}
    (hQ : 2 ≤ Q) (hm : 1 ≤ m) (z : V → ℤ) {t' : ℝ}
    (hlo : 1 + (m : ℝ) / (Q : ℝ) < t')
    (hhi : t' < ((1 + (m : ℝ) / (Q : ℝ)) * (Q : ℝ) + 1) / ((Q : ℝ) - 1)) :
    IsMinusOneOneTThreshold t'
      (openBandGraph (fun v ↦ (1 : ℝ) / 2 + (z v : ℝ) / (Q : ℝ)) (1 + (m : ℝ) / (Q : ℝ))) := by
  let Qr : ℝ := (Q : ℝ)
  let c : ℝ := 1 + (m : ℝ) / Qr
  let Y : V → ℝ := fun v ↦ (1 : ℝ) / 2 + (z v : ℝ) / Qr
  have hQ2 : (2 : ℝ) ≤ Qr := by dsimp [Qr]; exact_mod_cast hQ
  have hQ_pos : 0 < Qr := by linarith
  have hQ_ne : Qr ≠ 0 := ne_of_gt hQ_pos
  have hQ1_pos : 0 < Qr - 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc_gt1 : 1 < c := by
    dsimp [c]
    have : 0 < (m : ℝ) / Qr := div_pos hm_pos hQ_pos
    linarith
  have hc_pos : 0 < c := by linarith
  have hinvQ_pos : 0 < 1 / Qr := one_div_pos.mpr hQ_pos
  have hc1Q_pos : 0 < c + 1 / Qr := by linarith
  have ht'_pos : 0 < t' := by linarith
  let lo_μ : ℝ := max 1 (t' / (c + 1 / Qr))
  let hi_μ : ℝ := min (Qr / (Qr - 1)) (t' / c)
  have hlt_μ : lo_μ < hi_μ := by
    refine max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨?_, ?_⟩, lt_min_iff.mpr ⟨?_, ?_⟩⟩
    · rw [one_lt_div hQ1_pos]; linarith
    · rw [one_lt_div hc_pos]; exact hlo
    · rw [div_lt_div_iff₀ hc1Q_pos hQ1_pos]
      have hhi' : t' * (Qr - 1) < c * Qr + 1 := (lt_div_iff₀ hQ1_pos).mp hhi
      have heq : Qr * (c + 1 / Qr) = c * Qr + 1 := by field_simp
      linarith
    · exact div_lt_div_of_pos_left ht'_pos hc_pos (by linarith)
  let μ : ℝ := (lo_μ + hi_μ) / 2
  have hlo_lt_μ : lo_μ < μ := by dsimp [μ]; linarith
  have hμ_lt_hi : μ < hi_μ := by dsimp [μ]; linarith
  have hμ1 : 1 < μ := lt_of_le_of_lt (le_max_left _ _) hlo_lt_μ
  have hμ_pos : 0 < μ := by linarith
  have hμ_gt : t' / (c + 1 / Qr) < μ := lt_of_le_of_lt (le_max_right _ _) hlo_lt_μ
  have hμ_lt_Q : μ < Qr / (Qr - 1) := lt_of_lt_of_le hμ_lt_hi (min_le_left _ _)
  have hμ_lt_tc : μ < t' / c := lt_of_lt_of_le hμ_lt_hi (min_le_right _ _)
  have hμQ_mul : μ * (Qr - 1) < Qr := (lt_div_iff₀ hQ1_pos).mp hμ_lt_Q
  have hμ_sigma : t' < μ * (c + 1 / Qr) := (div_lt_iff₀ hc1Q_pos).mp hμ_gt
  have hμc_lt : μ * c < t' := (lt_div_iff₀ hc_pos).mp hμ_lt_tc
  refine ⟨fun v ↦ μ * Y v, fun v w hvw ↦ ?_⟩
  let S : ℝ := Y v + Y w
  let N : ℤ := (Q : ℤ) + z v + z w
  have hS_eq : S = (N : ℝ) / Qr := by
    dsimp [S, Y, N, Qr]
    push_cast
    field_simp
    ring
  have hr_eq : μ * Y v + μ * Y w = μ * S := by dsimp [S]; ring
  rw [hr_eq]
  change (v ≠ w ∧ ((-1 < S ∧ S < 1) ∨ c < S)) ↔ (-1 ≤ μ * S ∧ μ * S < 1) ∨ t' ≤ μ * S
  constructor
  · rintro ⟨_, ⟨hS1, hS2⟩ | hSc⟩
    · left
      rw [hS_eq] at hS1 hS2
      have hN_gt_r : -((Q : ℤ) : ℝ) < (N : ℝ) := by
        have := (lt_div_iff₀ hQ_pos).mp hS1
        dsimp [Qr] at this
        push_cast
        linarith
      have hN_lt_r : (N : ℝ) < ((Q : ℤ) : ℝ) := by
        have := (div_lt_iff₀ hQ_pos).mp hS2
        dsimp [Qr] at this
        push_cast
        linarith
      have hN_gt : -(Q : ℤ) < N := by exact_mod_cast hN_gt_r
      have hN_lt : N < (Q : ℤ) := by exact_mod_cast hN_lt_r
      have hN_lo : -(Q : ℤ) + 1 ≤ N := by omega
      have hN_hi : N ≤ (Q : ℤ) - 1 := by omega
      have hN_lo_r : -(Qr - 1) ≤ (N : ℝ) := by
        have : (-(Q : ℤ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
        dsimp [Qr]; push_cast at this; linarith
      have hN_hi_r : (N : ℝ) ≤ Qr - 1 := by
        have : (N : ℝ) ≤ ((Q : ℤ) - 1 : ℝ) := by exact_mod_cast hN_hi
        dsimp [Qr]; push_cast at this; linarith
      have hS_lo : -((Qr - 1) / Qr) ≤ S := by
        rw [hS_eq, ← neg_div]
        exact div_le_div_of_nonneg_right hN_lo_r (le_of_lt hQ_pos)
      have hS_hi : S ≤ (Qr - 1) / Qr := by
        rw [hS_eq]
        exact div_le_div_of_nonneg_right hN_hi_r (le_of_lt hQ_pos)
      have hμ_bound : μ * ((Qr - 1) / Qr) < 1 := by
        rw [← mul_div_assoc, div_lt_one hQ_pos]
        exact hμQ_mul
      have hscaled_lo : -1 < μ * S := calc
        -1 < -(μ * ((Qr - 1) / Qr)) := neg_lt_neg hμ_bound
        _ = μ * -((Qr - 1) / Qr) := (mul_neg _ _).symm
        _ ≤ μ * S := mul_le_mul_of_nonneg_left hS_lo hμ_pos.le
      exact ⟨hscaled_lo.le, (mul_le_mul_of_nonneg_left hS_hi hμ_pos.le).trans_lt hμ_bound⟩
    · right
      have hc_eq : c = (((Q : ℤ) + (m : ℤ) : ℤ) : ℝ) / Qr := by
        dsimp [c, Qr]
        push_cast
        field_simp
      rw [hc_eq, hS_eq, div_lt_div_iff_of_pos_right hQ_pos] at hSc
      have hN_gt : (Q : ℤ) + (m : ℤ) < N := by exact_mod_cast hSc
      have hN_ge : (Q : ℤ) + (m : ℤ) + 1 ≤ N := by omega
      have hN_ge_r : Qr + (m : ℝ) + 1 ≤ (N : ℝ) := by
        have : (((Q : ℤ) + (m : ℤ) + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        dsimp [Qr]; push_cast at this; linarith
      have hS_ge : c + 1 / Qr ≤ S := by
        rw [hS_eq]
        have heq : c + 1 / Qr = (Qr + (m : ℝ) + 1) / Qr := by dsimp [c]; field_simp
        rw [heq]
        exact div_le_div_of_nonneg_right hN_ge_r (le_of_lt hQ_pos)
      exact (hμ_sigma.trans_le (mul_le_mul_of_nonneg_left hS_ge hμ_pos.le)).le
  · intro hμS
    by_contra hn
    have hnot : ¬ ((-1 < S ∧ S < 1) ∨ c < S) := fun h ↦ hn ⟨hvw, h⟩
    by_cases hS_le : S ≤ -1
    · have hμS_lt : μ * S < -1 := calc
        μ * S ≤ μ * (-1) := mul_le_mul_of_nonneg_left hS_le hμ_pos.le
        _ = -μ := by rw [mul_neg, mul_one]
        _ < -1 := neg_lt_neg hμ1
      rcases hμS with ⟨ha, _⟩ | hb
      · exact (not_lt_of_ge ha) hμS_lt
      · have ht_low : -1 < t' := by linarith only [hc_gt1, hlo]
        exact (not_lt_of_ge hb) (hμS_lt.trans ht_low)
    · have hS_gt : -1 < S := not_le.mp hS_le
      have hS_ge1 : 1 ≤ S := by
        by_contra hlt1
        exact hnot (Or.inl ⟨hS_gt, not_le.mp hlt1⟩)
      have hS_lec : S ≤ c := by
        by_contra hgtc
        exact hnot (Or.inr (not_le.mp hgtc))
      have hμS_gt1 : 1 < μ * S := calc
        1 < μ := hμ1
        _ = μ * 1 := (mul_one μ).symm
        _ ≤ μ * S := mul_le_mul_of_nonneg_left hS_ge1 hμ_pos.le
      have hμS_ltt : μ * S < t' :=
        (mul_le_mul_of_nonneg_left hS_lec hμ_pos.le).trans_lt hμc_lt
      rcases hμS with ⟨_, hb⟩ | hb
      · exact hμS_gt1.not_ge hb.le
      · exact (not_lt_of_ge hb) hμS_ltt

/-! ### 6. Abstract Reflection-Cycle Telescope Lemma -/

/-- **Reflection-Cycle Telescope**: in any strict `(-1, 1, s)`-representation `r` (`1 < s`) of `G`,
if a closed walk `(u 0, v 0, u 1, ..., u m)` (`u m = u 0`) with step indicator `isD : ℕ → Bool`
has `1 < r (u j) + r (v j)` for all `j < m`, `r (v j) + r (u (j + 1)) < -1` on `D`-steps
(`isD j = true`), and non-edges `(v j, u (j + 1))` on `U`-steps (`isD j = false`, non-empty),
then `1 + 2 * |D| / |U| < s`. -/
theorem reflection_cycle_lt_param {V : Type*} {s : ℝ} (hs : 1 < s) {G : SimpleGraph V}
    {r : V → ℝ} (hr : IsStrictMinusOneOneTRep s G r)
    (m : ℕ) (u v : ℕ → V) (isD : ℕ → Bool)
    (hclose : u m = u 0)
    (hMlo : ∀ j < m, 1 < r (u j) + r (v j))
    (hLup : ∀ j < m, isD j = true → r (v j) + r (u (j + 1)) < -1)
    (hU : ∀ j < m, isD j = false →
      v j ≠ u (j + 1) ∧ ¬ G.Adj (v j) (u (j + 1)))
    (hU_pos : 0 < ((Finset.range m).filter (fun j ↦ isD j = false)).card) :
    1 + 2 * (((Finset.range m).filter (fun j ↦ isD j = true)).card : ℝ) /
        (((Finset.range m).filter (fun j ↦ isD j = false)).card : ℝ) < s := by
  let D : Finset ℕ := (Finset.range m).filter (fun j ↦ isD j = true)
  let U : Finset ℕ := (Finset.range m).filter (fun j ↦ isD j = false)
  let term : ℕ → ℝ := fun j ↦ r (u j) - r (u (j + 1))
  have hdisj : Disjoint D U := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : D ∪ U = Finset.range m := by
    ext j
    simp only [D, U, Finset.mem_union, Finset.mem_filter]
    cases isD j <;> simp
  have hsum_zero : ∑ j ∈ Finset.range m, term j = 0 := by
    have h := Finset.sum_range_sub' (fun j ↦ r (u j)) m
    dsimp [term]
    rw [h, hclose, sub_self]
  have hD_le : ∑ _j ∈ D, (2 : ℝ) ≤ ∑ j ∈ D, term j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hj_lt, hjD⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj_lt
    have h1 := hMlo j hj_lt
    have h2 := hLup j hj_lt hjD
    dsimp [term]
    linarith
  have hU_nonempty : U.Nonempty := Finset.card_pos.mp hU_pos
  have hU_lt : ∑ _j ∈ U, (1 - s) < ∑ j ∈ U, term j := by
    refine Finset.sum_lt_sum_of_nonempty hU_nonempty fun j hj ↦ ?_
    obtain ⟨hj_lt, hjU⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj_lt
    have h1 := hMlo j hj_lt
    obtain ⟨hne, hnadj⟩ := hU j hj_lt hjU
    have h2 := hr.nonedge_lt_t hs hne hnadj
    dsimp [term]
    linarith
  have hD_const : ∑ _j ∈ D, (2 : ℝ) = 2 * (D.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hU_const : ∑ _j ∈ U, (1 - s) = (U.card : ℝ) * (1 - s) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have htotal : 2 * (D.card : ℝ) + (U.card : ℝ) * (1 - s) < 0 := by
    have hadd : ∑ _j ∈ D, (2 : ℝ) + ∑ _j ∈ U, (1 - s) < ∑ j ∈ D, term j + ∑ j ∈ U, term j :=
      add_lt_add_of_le_of_lt hD_le hU_lt
    rw [← Finset.sum_union hdisj, hunion, hsum_zero, hD_const, hU_const] at hadd
    exact hadd
  have hU_pos_r : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_pos
  have hdiv : 2 * (D.card : ℝ) / (U.card : ℝ) < s - 1 := by
    rw [div_lt_iff₀ hU_pos_r]
    linarith
  linarith


/-! ### 7. Translation-Invariant `5 × 4` Bipartite Band-Forcing Gadget -/

private def InE (s x : ℝ) : Prop := ((-1 : ℝ) < x ∧ x < 1) ∨ s < x
private def InN (s x : ℝ) : Prop := x < -1 ∨ (1 < x ∧ x < s)

private lemma InE.gt {s x : ℝ} (hs1 : 1 < s) (h : InE s x) : (-1 : ℝ) < x := by
  rcases h with ⟨h1, _⟩ | h2
  · exact h1
  · linarith

private lemma InN.lt {s x : ℝ} (hs1 : 1 < s) (h : InN s x) : x < s := by
  rcases h with h1 | ⟨_, h2⟩
  · linarith
  · exact h2

private lemma InE.lt_one {s x : ℝ} (h : InE s x) (hle : x ≤ s) : x < 1 := by
  rcases h with ⟨_, h1⟩ | h2
  · exact h1
  · linarith

private lemma InE.gt_s {s x : ℝ} (h : InE s x) (hge : 1 ≤ x) : s < x := by
  rcases h with ⟨_, h1⟩ | h2
  · linarith
  · exact h2

private lemma InN.lt_neg_one {s x : ℝ} (h : InN s x) (hle : x ≤ 1) : x < -1 := by
  rcases h with h1 | ⟨h2, _⟩
  · exact h1
  · linarith

private lemma InN.gt_one {s x : ℝ} (h : InN s x) (hge : -1 ≤ x) : 1 < x := by
  rcases h with h1 | ⟨h2, _⟩
  · linarith
  · exact h2

private lemma bipartite5x4_ordered {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 : ℝ) (hb12 : b1 ≤ b2)
    (h00 : InN s (a0 + b0)) (h01 : InE s (a0 + b1)) (h02 : InN s (a0 + b2)) (h03 : InE s (a0 + b3))
    (h10 : InN s (a1 + b0)) (h11 : InN s (a1 + b1)) (h12 : InN s (a1 + b2)) (h13 : InN s (a1 + b3))
    (h20 : InE s (a2 + b0)) (h21 : InN s (a2 + b1)) (h22 : InN s (a2 + b2)) (h23 : InN s (a2 + b3))
    (h30 : InN s (a3 + b0)) (h31 : InN s (a3 + b1)) (h32 : InE s (a3 + b2)) (h33 : InE s (a3 + b3))
    (_h40 : InE s (a4 + b0)) (h41 : InE s (a4 + b1)) (h42 : InE s (a4 + b2))
    (h43 : InN s (a4 + b3)) :
    1 < a0 + b0 ∧ 1 < a3 + b0 ∧ a1 + b0 < -1 := by
  have h01_gt := h01.gt hs1
  have h03_gt := h03.gt hs1
  have h20_gt := h20.gt hs1
  have h32_gt := h32.gt hs1
  have h33_gt := h33.gt hs1
  have h41_gt := h41.gt hs1
  have h42_gt := h42.gt hs1
  have h00_lt := h00.lt hs1
  have h02_lt := h02.lt hs1
  have h12_lt := h12.lt hs1
  have h22_lt := h22.lt hs1
  have h23_lt := h23.lt hs1
  have h30_lt := h30.lt hs1
  have h31_lt := h31.lt hs1
  have h43_lt := h43.lt hs1
  rcases le_total b2 b3 with hb23 | hb32
  · -- Subcase 1: `b1 ≤ b2 ≤ b3` (contradiction)
    have R_0_1 : a0 + b1 < 1 := h01.lt_one (by linarith)
    have M_0_2 : 1 < a0 + b2 := h02.gt_one (by linarith)
    have Y_0_3 : s < a0 + b3 := h03.gt_s (by linarith)
    have M_0_0 : 1 < a0 + b0 := h00.gt_one (by linarith)
    have R_4_2 : a4 + b2 < 1 := h42.lt_one (by linarith)
    have R_2_0 : a2 + b0 < 1 := h20.lt_one (by linarith)
    have L_2_1 : a2 + b1 < -1 := h21.lt_neg_one (by linarith)
    have L_2_2 : a2 + b2 < -1 := h22.lt_neg_one (by linarith)
    have M_2_3 : 1 < a2 + b3 := h23.gt_one (by linarith)
    have R_3_2 : a3 + b2 < 1 := h32.lt_one (by linarith)
    have L_3_1 : a3 + b1 < -1 := h31.lt_neg_one (by linarith)
    have R_3_3 : a3 + b3 < 1 := h33.lt_one (by linarith)
    exfalso
    linarith
  · rcases le_total b1 b3 with hb13 | hb31
    · -- Subcase 2: `b1 ≤ b3 ≤ b2`
      have R_0_3 : a0 + b3 < 1 := h03.lt_one (by linarith)
      have R_4_1 : a4 + b1 < 1 := h41.lt_one (by linarith)
      have M_4_3 : 1 < a4 + b3 := h43.gt_one (by linarith)
      have Y_4_2 : s < a4 + b2 := h42.gt_s (by linarith)
      have L_1_1 : a1 + b1 < -1 := h11.lt_neg_one (by linarith)
      have L_1_3 : a1 + b3 < -1 := h13.lt_neg_one (by linarith)
      have L_2_1 : a2 + b1 < -1 := h21.lt_neg_one (by linarith)
      have M_0_0 : 1 < a0 + b0 := h00.gt_one (by linarith)
      have M_3_0 : 1 < a3 + b0 := h30.gt_one (by linarith)
      have R_3_3 : a3 + b3 < 1 := h33.lt_one (by linarith)
      have L_3_1 : a3 + b1 < -1 := h31.lt_neg_one (by linarith)
      have M_0_2 : 1 < a0 + b2 := h02.gt_one (by linarith)
      have R_3_2 : a3 + b2 < 1 := h32.lt_one (by linarith)
      have L_1_2 : a1 + b2 < -1 := h12.lt_neg_one (by linarith)
      have L_1_0 : a1 + b0 < -1 := h10.lt_neg_one (by linarith)
      exact ⟨M_0_0, M_3_0, L_1_0⟩
    · -- Subcase 3: `b3 ≤ b1 ≤ b2`
      have R_0_1 : a0 + b1 < 1 := h01.lt_one (by linarith)
      have M_0_2 : 1 < a0 + b2 := h02.gt_one (by linarith)
      have M_3_1 : 1 < a3 + b1 := h31.gt_one (by linarith)
      have R_3_3 : a3 + b3 < 1 := h33.lt_one (by linarith)
      have Y_3_2 : s < a3 + b2 := h32.gt_s (by linarith)
      have L_1_3 : a1 + b3 < -1 := h13.lt_neg_one (by linarith)
      have L_1_1 : a1 + b1 < -1 := h11.lt_neg_one (by linarith)
      have L_2_3 : a2 + b3 < -1 := h23.lt_neg_one (by linarith)
      have M_0_0 : 1 < a0 + b0 := h00.gt_one (by linarith)
      have M_3_0 : 1 < a3 + b0 := h30.gt_one (by linarith)
      have L_1_0 : a1 + b0 < -1 := h10.lt_neg_one (by linarith)
      exact ⟨M_0_0, M_3_0, L_1_0⟩

/-- **9-Vertex (`5 × 4`) Bipartite Band-Forcing Theorem**: for all `1 < s < 3`, the fixed 20-pair
cross pattern forces both `1 < a0 + b0` (`Mlo`) and `a1 + b0 < -1` (`Lup`). -/
private theorem bipartite5x4_force {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 : ℝ)
    (h00 : InN s (a0 + b0)) (h01 : InE s (a0 + b1)) (h02 : InN s (a0 + b2)) (h03 : InE s (a0 + b3))
    (h10 : InN s (a1 + b0)) (h11 : InN s (a1 + b1)) (h12 : InN s (a1 + b2)) (h13 : InN s (a1 + b3))
    (h20 : InE s (a2 + b0)) (h21 : InN s (a2 + b1)) (h22 : InN s (a2 + b2)) (h23 : InN s (a2 + b3))
    (h30 : InN s (a3 + b0)) (h31 : InN s (a3 + b1)) (h32 : InE s (a3 + b2)) (h33 : InE s (a3 + b3))
    (h40 : InE s (a4 + b0)) (h41 : InE s (a4 + b1)) (h42 : InE s (a4 + b2))
    (h43 : InN s (a4 + b3)) :
    1 < a0 + b0 ∧ a1 + b0 < -1 := by
  rcases le_total b1 b2 with hb12 | hb21
  · obtain ⟨hM0, _, hL1⟩ := bipartite5x4_ordered hs1 hs3 a0 a1 a2 a3 a4 b0 b1 b2 b3 hb12
      h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33 h40 h41 h42 h43
    exact ⟨hM0, hL1⟩
  · -- Symmetry swapping `a0 ↔ a3` and `b1 ↔ b2`
    obtain ⟨_, hM0, hL1⟩ := bipartite5x4_ordered hs1 hs3 a3 a1 a2 a0 a4 b0 b2 b1 b3 hb21
      h30 h32 h31 h33 h10 h12 h11 h13 h20 h22 h21 h23 h00 h02 h01 h03 h40 h42 h41 h43
    exact ⟨hM0, hL1⟩

/-! ### 8. Reflection-Walk Open-Band Family `H_{k, Q}` and Dense Separation on `(1, 3)` -/

/-- Vertex type for `H_{k, Q}` (`m = k + Q`):
- `Sum.inl (Sum.inl i)`: walk vertex `u_i` (`i : Fin m`),
- `Sum.inl (Sum.inr (i, r))`: left gadget auxiliaries (`r : Fin 4`) at step `i`,
- `Sum.inr (i, l)`: right gadget vertices `b_l(i)` (`l : Fin 4`) at step `i`. -/
private abbrev GadgetVert (m : ℕ) : Type := (Fin m ⊕ (Fin m × Fin 4)) ⊕ (Fin m × Fin 4)

private def zWalkNat (k Q j : ℕ) : ℤ :=
  if j < k then -2 * (Q : ℤ) * (j : ℤ)
  else -2 * (Q : ℤ) * (k : ℤ) + 2 * (k : ℤ) * ((j - k : ℕ) : ℤ)

private def gadgetZ (k Q : ℕ) : GadgetVert (k + Q) → ℤ
  | Sum.inl (Sum.inl i) => zWalkNat k Q i.val
  | Sum.inl (Sum.inr (i, 0)) => zWalkNat k Q i.val - 2 * (Q : ℤ)
  | Sum.inl (Sum.inr (i, 1)) => zWalkNat k Q i.val - 2 * (Q : ℤ) + 1
  | Sum.inl (Sum.inr (i, 2)) => zWalkNat k Q i.val + 2 * (k : ℤ) - 1
  | Sum.inl (Sum.inr (i, 3)) => zWalkNat k Q i.val + 2 * (Q : ℤ) - 1
  | Sum.inr (i, 0) => -zWalkNat k Q i.val
  | Sum.inr (i, 1) => -zWalkNat k Q i.val - 1
  | Sum.inr (i, 2) => -zWalkNat k Q i.val - 2 * (Q : ℤ)
  | Sum.inr (i, 3) => -zWalkNat k Q i.val - 2 * (Q : ℤ) + 1

private noncomputable def gadgetGraph (k Q : ℕ) : SimpleGraph (GadgetVert (k + Q)) :=
  openBandGraph
    (fun v ↦ (1 : ℝ) / 2 + (gadgetZ k Q v : ℝ) / (Q : ℝ))
    (1 + ((2 * k : ℕ) : ℝ) / (Q : ℝ))

private lemma gadgetGraph_adj_iff {k Q : ℕ} (hQ : 4 ≤ Q)
    {u v : GadgetVert (k + Q)} (hne : u ≠ v) :
    (gadgetGraph k Q).Adj u v ↔
      (-2 * (Q : ℤ) < gadgetZ k Q u + gadgetZ k Q v ∧ gadgetZ k Q u + gadgetZ k Q v < 0) ∨
        2 * (k : ℤ) < gadgetZ k Q u + gadgetZ k Q v := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
  let Sℤ : ℤ := gadgetZ k Q u + gadgetZ k Q v
  have hsum : ((1 : ℝ) / 2 + (gadgetZ k Q u : ℝ) / (Q : ℝ)) +
      ((1 : ℝ) / 2 + (gadgetZ k Q v : ℝ) / (Q : ℝ)) = 1 + (Sℤ : ℝ) / (Q : ℝ) := by
    dsimp [Sℤ]
    push_cast
    field_simp
    ring
  change (u ≠ v ∧ ((-1 < ((1 : ℝ) / 2 + (gadgetZ k Q u : ℝ) / (Q : ℝ)) +
        ((1 : ℝ) / 2 + (gadgetZ k Q v : ℝ) / (Q : ℝ)) ∧
      ((1 : ℝ) / 2 + (gadgetZ k Q u : ℝ) / (Q : ℝ)) +
        ((1 : ℝ) / 2 + (gadgetZ k Q v : ℝ) / (Q : ℝ)) < 1) ∨
      1 + ((2 * k : ℕ) : ℝ) / (Q : ℝ) <
        ((1 : ℝ) / 2 + (gadgetZ k Q u : ℝ) / (Q : ℝ)) +
          ((1 : ℝ) / 2 + (gadgetZ k Q v : ℝ) / (Q : ℝ)))) ↔
    (-2 * (Q : ℤ) < Sℤ ∧ Sℤ < 0) ∨ 2 * (k : ℤ) < Sℤ
  rw [hsum]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩ | h3⟩
    · left
      have h1' : -2 * (Q : ℝ) < (Sℤ : ℝ) := by
        have : -2 < (Sℤ : ℝ) / (Q : ℝ) := by linarith
        exact (lt_div_iff₀ hQ_pos).mp this
      have h2' : (Sℤ : ℝ) < 0 := by
        have : (Sℤ : ℝ) / (Q : ℝ) < 0 := by linarith
        exact (div_lt_iff₀ hQ_pos).mp this |>.trans_eq (zero_mul _)
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    · right
      have h3' : ((2 * k : ℕ) : ℝ) < (Sℤ : ℝ) := by
        have : ((2 * k : ℕ) : ℝ) / (Q : ℝ) < (Sℤ : ℝ) / (Q : ℝ) := by linarith
        exact (div_lt_div_iff_of_pos_right hQ_pos).mp this
      have h3ℤ : ((2 * k : ℕ) : ℤ) < Sℤ := by exact_mod_cast h3'
      omega
  · intro h
    refine ⟨hne, ?_⟩
    rcases h with ⟨h1, h2⟩ | h3
    · left
      have h1' : -2 * (Q : ℝ) < (Sℤ : ℝ) := by exact_mod_cast h1
      have h2' : (Sℤ : ℝ) < 0 := by exact_mod_cast h2
      have hd1 : -2 < (Sℤ : ℝ) / (Q : ℝ) := (lt_div_iff₀ hQ_pos).mpr h1'
      have hd2 : (Sℤ : ℝ) / (Q : ℝ) < 0 := div_neg_of_neg_of_pos h2' hQ_pos
      exact ⟨by linarith, by linarith⟩
    · right
      have h3' : ((2 * k : ℕ) : ℝ) < (Sℤ : ℝ) := by
        have : ((2 * k : ℕ) : ℤ) < Sℤ := by omega
        exact_mod_cast this
      have hd3 : ((2 * k : ℕ) : ℝ) / (Q : ℝ) < (Sℤ : ℝ) / (Q : ℝ) :=
        div_lt_div_of_pos_right h3' hQ_pos
      linarith

private lemma zWalkNat_step_D {k Q j : ℕ} (hQ : 4 ≤ Q) (hjk : j < k) :
    zWalkNat k Q ((j + 1) % (k + Q)) = zWalkNat k Q j - 2 * (Q : ℤ) := by
  have hmod : (j + 1) % (k + Q) = j + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  unfold zWalkNat
  split_ifs with h1
  · push_cast; ring
  · have heq : j + 1 = k := by omega
    subst heq
    simp
    ring

private lemma zWalkNat_step_U {k Q j : ℕ} (hk : 1 ≤ k) (hQ : 4 ≤ Q)
    (hj : j < k + Q) (hnjk : ¬ j < k) :
    zWalkNat k Q ((j + 1) % (k + Q)) = zWalkNat k Q j + 2 * (k : ℤ) := by
  by_cases hlt : j + 1 < k + Q
  · have hmod : (j + 1) % (k + Q) = j + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    have hsub : j + 1 - k = (j - k) + 1 := by omega
    unfold zWalkNat
    have hn1 : ¬ j + 1 < k := by omega
    simp [hnjk, hn1, hsub]
    ring
  · have heq : j + 1 = k + Q := by omega
    have hmod : (j + 1) % (k + Q) = 0 := by rw [heq, Nat.mod_self]
    rw [hmod]
    have hsub : j - k = Q - 1 := by omega
    have hQ1 : ((Q - 1 : ℕ) : ℤ) = (Q : ℤ) - 1 := by omega
    unfold zWalkNat
    have h0k : 0 < k := by omega
    simp [h0k, hnjk, hsub, hQ1]
    ring

/-- **Lower Cutoff Theorem for `gadgetGraph k Q`**: for `4 ≤ Q`, `1 ≤ k ≤ Q - 2`, and any
`1 < s < 3`, if `gadgetGraph k Q` is `(-1, 1, s)`-threshold then `1 + 2k / Q < s`. -/
private theorem gadgetGraph_lt_param {k Q : ℕ} (hQ : 4 ≤ Q) (hk1 : 1 ≤ k) (hkQ : k ≤ Q - 2)
    {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3)
    (hG : IsMinusOneOneTThreshold s (gadgetGraph k Q)) :
    1 + ((2 * k : ℕ) : ℝ) / (Q : ℝ) < s := by
  obtain ⟨r, hr⟩ := (isMinusOneOneTThreshold_iff_strict hs1 (gadgetGraph k Q)).mp hG
  let m : ℕ := k + Q
  have hm_pos : 0 < m := by dsimp [m]; omega
  let idx : ℕ → Fin m := fun j ↦ ⟨j % m, Nat.mod_lt j hm_pos⟩
  let u : ℕ → GadgetVert m := fun j ↦ Sum.inl (Sum.inl (idx j))
  let v : ℕ → GadgetVert m := fun j ↦ Sum.inr (idx j, 0)
  let isD : ℕ → Bool := fun j ↦ decide (j < k)
  have hclose : u m = u 0 := by
    dsimp [u, idx]
    simp [Nat.mod_self]
  -- At every step `j < m`, apply `bipartite5x4_force` to get `Mlo` and (when `j < k`) `Lup`.
  have hstep : ∀ j < m, 1 < r (u j) + r (v j) ∧ (j < k → r (v j) + r (u (j + 1)) < -1) := by
    intro j hj
    have hji : (idx j).val = j := Nat.mod_eq_of_lt hj
    let a0 : GadgetVert m := u j
    let a1 : GadgetVert m :=
      Sum.inl (if j < k then Sum.inl (idx (j + 1)) else Sum.inr (idx j, 0))
    let a2 : GadgetVert m := Sum.inl (Sum.inr (idx j, 1))
    let a3 : GadgetVert m := Sum.inl (Sum.inr (idx j, 2))
    let a4 : GadgetVert m := Sum.inl (Sum.inr (idx j, 3))
    let b0 : GadgetVert m := Sum.inr (idx j, 0)
    let b1 : GadgetVert m := Sum.inr (idx j, 1)
    let b2 : GadgetVert m := Sum.inr (idx j, 2)
    let b3 : GadgetVert m := Sum.inr (idx j, 3)
    have hza0 : gadgetZ k Q a0 = zWalkNat k Q j := by dsimp [a0, u, gadgetZ]; rw [hji]
    have hza1 : gadgetZ k Q a1 = zWalkNat k Q j - 2 * (Q : ℤ) := by
      dsimp [a1]
      split_ifs with hjk
      · dsimp [gadgetZ, idx, m]
        exact zWalkNat_step_D hQ hjk
      · dsimp [gadgetZ]; rw [hji]
    have hza2 : gadgetZ k Q a2 = zWalkNat k Q j - 2 * (Q : ℤ) + 1 := by
      dsimp [a2, gadgetZ]
      rw [hji]
    have hza3 : gadgetZ k Q a3 = zWalkNat k Q j + 2 * (k : ℤ) - 1 := by
      dsimp [a3, gadgetZ]
      rw [hji]
    have hza4 : gadgetZ k Q a4 = zWalkNat k Q j + 2 * (Q : ℤ) - 1 := by
      dsimp [a4, gadgetZ]
      rw [hji]
    have hzb0 : gadgetZ k Q b0 = -zWalkNat k Q j := by dsimp [b0, gadgetZ]; rw [hji]
    have hzb1 : gadgetZ k Q b1 = -zWalkNat k Q j - 1 := by dsimp [b1, gadgetZ]; rw [hji]
    have hzb2 : gadgetZ k Q b2 = -zWalkNat k Q j - 2 * (Q : ℤ) := by dsimp [b2, gadgetZ]; rw [hji]
    have hzb3 : gadgetZ k Q b3 = -zWalkNat k Q j - 2 * (Q : ℤ) + 1 := by
      dsimp [b3, gadgetZ]
      rw [hji]
    have mkE : ∀ (x y : GadgetVert m), x ≠ y →
        ((-2 * (Q : ℤ) < gadgetZ k Q x + gadgetZ k Q y ∧ gadgetZ k Q x + gadgetZ k Q y < 0) ∨
          2 * (k : ℤ) < gadgetZ k Q x + gadgetZ k Q y) → InE s (r x + r y) := by
      intro x y hne hsum
      exact (hr x y hne).1 ((gadgetGraph_adj_iff hQ hne).mpr hsum)
    have mkN : ∀ (x y : GadgetVert m), x ≠ y →
        ¬ ((-2 * (Q : ℤ) < gadgetZ k Q x + gadgetZ k Q y ∧ gadgetZ k Q x + gadgetZ k Q y < 0) ∨
          2 * (k : ℤ) < gadgetZ k Q x + gadgetZ k Q y) → InN s (r x + r y) := by
      intro x y hne hnsum
      exact (hr x y hne).2 (fun hadj ↦ hnsum ((gadgetGraph_adj_iff hQ hne).mp hadj))
    have h00 : InN s (r a0 + r b0) := mkN a0 b0 Sum.inl_ne_inr (by rw [hza0, hzb0]; omega)
    have h01 : InE s (r a0 + r b1) := mkE a0 b1 Sum.inl_ne_inr (by rw [hza0, hzb1]; omega)
    have h02 : InN s (r a0 + r b2) := mkN a0 b2 Sum.inl_ne_inr (by rw [hza0, hzb2]; omega)
    have h03 : InE s (r a0 + r b3) := mkE a0 b3 Sum.inl_ne_inr (by rw [hza0, hzb3]; omega)
    have h10 : InN s (r a1 + r b0) := mkN a1 b0 Sum.inl_ne_inr (by rw [hza1, hzb0]; omega)
    have h11 : InN s (r a1 + r b1) := mkN a1 b1 Sum.inl_ne_inr (by rw [hza1, hzb1]; omega)
    have h12 : InN s (r a1 + r b2) := mkN a1 b2 Sum.inl_ne_inr (by rw [hza1, hzb2]; omega)
    have h13 : InN s (r a1 + r b3) := mkN a1 b3 Sum.inl_ne_inr (by rw [hza1, hzb3]; omega)
    have h20 : InE s (r a2 + r b0) := mkE a2 b0 Sum.inl_ne_inr (by rw [hza2, hzb0]; omega)
    have h21 : InN s (r a2 + r b1) := mkN a2 b1 Sum.inl_ne_inr (by rw [hza2, hzb1]; omega)
    have h22 : InN s (r a2 + r b2) := mkN a2 b2 Sum.inl_ne_inr (by rw [hza2, hzb2]; omega)
    have h23 : InN s (r a2 + r b3) := mkN a2 b3 Sum.inl_ne_inr (by rw [hza2, hzb3]; omega)
    have h30 : InN s (r a3 + r b0) := mkN a3 b0 Sum.inl_ne_inr (by rw [hza3, hzb0]; omega)
    have h31 : InN s (r a3 + r b1) := mkN a3 b1 Sum.inl_ne_inr (by rw [hza3, hzb1]; omega)
    have h32 : InE s (r a3 + r b2) := mkE a3 b2 Sum.inl_ne_inr (by rw [hza3, hzb2]; omega)
    have h33 : InE s (r a3 + r b3) := mkE a3 b3 Sum.inl_ne_inr (by rw [hza3, hzb3]; omega)
    have h40 : InE s (r a4 + r b0) := mkE a4 b0 Sum.inl_ne_inr (by rw [hza4, hzb0]; omega)
    have h41 : InE s (r a4 + r b1) := mkE a4 b1 Sum.inl_ne_inr (by rw [hza4, hzb1]; omega)
    have h42 : InE s (r a4 + r b2) := mkE a4 b2 Sum.inl_ne_inr (by rw [hza4, hzb2]; omega)
    have h43 : InN s (r a4 + r b3) := mkN a4 b3 Sum.inl_ne_inr (by rw [hza4, hzb3]; omega)
    obtain ⟨hM, hL⟩ := bipartite5x4_force hs1 hs3
      (r a0) (r a1) (r a2) (r a3) (r a4) (r b0) (r b1) (r b2) (r b3)
      h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33 h40 h41 h42 h43
    refine ⟨hM, fun hjk ↦ ?_⟩
    have ha1_eq : a1 = u (j + 1) := by dsimp [a1, u]; simp [hjk]
    have hb0_eq : b0 = v j := rfl
    rw [ha1_eq, hb0_eq] at hL
    linarith
  have hMlo : ∀ j < m, 1 < r (u j) + r (v j) := fun j hj ↦ (hstep j hj).1
  have hLup : ∀ j < m, isD j = true → r (v j) + r (u (j + 1)) < -1 := by
    intro j hj hd
    have hjk : j < k := of_decide_eq_true hd
    exact (hstep j hj).2 hjk
  have hU : ∀ j < m, isD j = false →
      v j ≠ u (j + 1) ∧ ¬ (gadgetGraph k Q).Adj (v j) (u (j + 1)) := by
    intro j hj hd
    have hnjk : ¬ j < k := of_decide_eq_false hd
    have hji : (idx j).val = j := Nat.mod_eq_of_lt hj
    refine ⟨Sum.inr_ne_inl, fun hadj ↦ ?_⟩
    have hsum := (gadgetGraph_adj_iff hQ Sum.inr_ne_inl).mp hadj
    have hzv : gadgetZ k Q (v j) = -zWalkNat k Q j := by dsimp [v, gadgetZ]; rw [hji]
    have hzu : gadgetZ k Q (u (j + 1)) = zWalkNat k Q j + 2 * (k : ℤ) := by
      dsimp [u, gadgetZ, idx, m]
      exact zWalkNat_step_U hk1 hQ hj hnjk
    rw [hzv, hzu] at hsum
    omega
  have hD_eq : (Finset.range m).filter (fun j ↦ isD j = true) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, isD, decide_eq_true_eq, m]
    omega
  have hU_eq : (Finset.range m).filter (fun j ↦ isD j = false) = Finset.Ico k (k + Q) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, isD, decide_eq_false_iff_not, m]
    omega
  have hU_card : ((Finset.range m).filter (fun j ↦ isD j = false)).card = Q := by
    rw [hU_eq, Nat.card_Ico]
    omega
  have hD_card : ((Finset.range m).filter (fun j ↦ isD j = true)).card = k := by
    rw [hD_eq, Finset.card_range]
  have hU_pos : 0 < ((Finset.range m).filter (fun j ↦ isD j = false)).card := by
    rw [hU_card]; omega
  have hlt := reflection_cycle_lt_param hs1 hr m u v isD hclose hMlo hLup hU hU_pos
  rw [hD_card, hU_card] at hlt
  push_cast
  exact hlt

/-- Convert any finite graph on a `Fintype` vertex set `V` into an isomorphic `FinGraph`. -/
private noncomputable def toFinGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : FinGraph :=
  let e := Fintype.equivFin V
  ⟨Fintype.card V, {
    Adj := fun x y ↦ G.Adj (e.symm x) (e.symm y)
    symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
    loopless := ⟨fun _ h ↦ G.ne_of_adj h rfl⟩
  }⟩

private lemma toFinGraph_mem_classCt_iff {V : Type*} [Fintype V] (t : ℝ) (G : SimpleGraph V) :
    toFinGraph G ∈ classCt t ↔ IsMinusOneOneTThreshold t G := by
  let e := Fintype.equivFin V
  let iso : G ≃g (toFinGraph G).2 := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
      simp
  }
  exact (isMinusOneOneTThreshold_congr iso).symm

/-- Dense cutoff separation on `(1, 3)`: for all `1 < t < t' < 3`, some `H_{k, Q}` lies in
`classCt t' \ classCt t`. -/
lemma sep_below_three :
    ∀ t t' : ℝ, 1 < t → t < t' → t' < 3 → ∃ G : FinGraph, G ∈ classCt t' ∧ G ∉ classCt t := by
  intro t t' ht htt' ht'3
  let δ : ℝ := min (t' - t) (min (t - 1) (3 - t'))
  have hδ_pos : 0 < δ := by
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (6 / δ)
  let Q : ℕ := Q₀ + 4
  have hQ4 : 4 ≤ Q := by dsimp [Q]; omega
  have hQ2 : 2 ≤ Q := by omega
  have hQ_gt : 6 / δ < (Q : ℝ) := by
    have : (Q₀ : ℝ) < (Q : ℝ) := by dsimp [Q]; push_cast; linarith
    linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
    linarith
  have h6_lt : 6 < (Q : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hQ_gt
  have hδ_gap : δ ≤ t' - t := min_le_left _ _
  have hδ_lo : δ ≤ t - 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_hi : δ ≤ 3 - t' := le_trans (min_le_right _ _) (min_le_right _ _)
  have hgapQ : 6 < (t' - t) * (Q : ℝ) := by nlinarith
  have hloQ : 6 < (t - 1) * (Q : ℝ) := by nlinarith
  have hhiQ : 6 < (3 - t') * (Q : ℝ) := by nlinarith
  let y : ℝ := (t' - 1) * (Q : ℝ) / 2
  have hy_gt3 : 3 < y := by
    dsimp [y]
    have : 6 < (t' - 1) * (Q : ℝ) := by nlinarith
    linarith
  have hy_nonneg : 0 ≤ y := by linarith
  have hceil_ge : 4 ≤ Nat.ceil y := by
    have : (3 : ℝ) < (Nat.ceil y : ℝ) := lt_of_lt_of_le hy_gt3 (Nat.le_ceil y)
    have h3 : 3 < Nat.ceil y := by exact_mod_cast this
    omega
  let k : ℕ := Nat.ceil y - 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have h2k1 : 1 ≤ 2 * k := by omega
  have hk_cast : (k : ℝ) = (Nat.ceil y : ℝ) - 1 := by
    dsimp [k]
    rw [Nat.cast_sub (by omega)]
    simp
  have hk_ge : y - 1 ≤ (k : ℝ) := by
    rw [hk_cast]
    linarith [Nat.le_ceil y]
  have hk_lt : (k : ℝ) < y := by
    rw [hk_cast]
    linarith [Nat.ceil_lt_add_one hy_nonneg]
  have hkQ : k ≤ Q - 2 := by
    have hk_lt_Q : (k : ℝ) < (Q : ℝ) - 2 := by
      dsimp [y] at hk_lt
      linarith
    have hcast : ((Q - 2 : ℕ) : ℝ) = (Q : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hk_lt_cast : (k : ℝ) < ((Q - 2 : ℕ) : ℝ) := by linarith
    have hk_lt_nat : k < Q - 2 := by exact_mod_cast hk_lt_cast
    omega
  let c : ℝ := 1 + ((2 * k : ℕ) : ℝ) / (Q : ℝ)
  have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hcQ : c * (Q : ℝ) = (Q : ℝ) + 2 * (k : ℝ) := by
    dsimp [c]
    rw [h2k_cast]
    field_simp
  have hc_gt_t : t < c := by
    rw [← mul_lt_mul_iff_left₀ hQ_pos, hcQ]
    dsimp [y] at hk_ge
    nlinarith
  have hc_lt_t' : c < t' := by
    rw [← mul_lt_mul_iff_left₀ hQ_pos, hcQ]
    dsimp [y] at hk_lt
    nlinarith
  have ht'_lt_hi : t' < (c * (Q : ℝ) + 1) / ((Q : ℝ) - 1) := by
    rw [lt_div_iff₀ hQ1_pos, hcQ]
    dsimp [y] at hk_ge
    nlinarith
  refine ⟨toFinGraph (gadgetGraph k Q), ?_, ?_⟩
  · rw [toFinGraph_mem_classCt_iff]
    exact openBandGraph_isMinusOneOneTThreshold_above hQ2 h2k1 (gadgetZ k Q) hc_lt_t' ht'_lt_hi
  · rw [toFinGraph_mem_classCt_iff]
    intro hmem
    have ht3 : t < 3 := lt_trans htt' ht'3
    have hc_lt_t : c < t := gadgetGraph_lt_param hQ4 hk1 hkQ ht ht3 hmem
    linarith

/-- Negative resolution of Puleo's Open Question 3: `C_t ≠ C_{t'}` for all distinct `t, t' > 1`. -/
theorem puleo_open_question_3_false : ¬ OpenQuestion3 :=
  not_openQuestion3_of_sep_below_three sep_below_three

/-- Positive resolution of Puleo's Open Question 2: uncountably many distinct classes `C_t`. -/
theorem puleo_open_question_2_true : OpenQuestion2 :=
  openQuestion2_of_sep_below_three sep_below_three

end MultithresholdGraphs.ClassesCt
