/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevIntersections
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevRoofBranches
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# Smooth roof pieces between consecutive algebraic corners

Source: §2.1, Lemma `lem:geom` (3)–(4), lines 186–193.
DAG node: `G01E_ChebyshevRoofPieces`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData
open scoped ContDiff

/-- Select a single smooth active factor graph on each consecutive abscissa interval.
Source: §2.1, lines 178–193; this expands the roof part of the source construction.

Proof to be formalized:
Write b=c.halfWidth and w=1-q. On [-b,b], the closed sublevel formula and q≥0 give
H(c₀)≤w≤1<H(1). The inverse e from heightControl defines h=e.symm(w), with values
in [c₀,1], and g=sqrt(w). Both are continuous and at least c₀; both exceed c₀
in the interior, and at the tips h=c₀<g. Strict increase of H on [c₀,∞) and
positivity of y show that the domain's vertical section is (c₀,min(g,h)). Comparing
this with hdom by a midpoint argument gives r=min(g,h) in the interior, and the
endpoint assumptions give equality also at the tips.

At an upper algebraic corner, its positive row height belongs to [c₀,1]. The
square-root identity and uniqueness of the inverse show that both g and h equal
this row height. Conversely g=h implies A=B=0 and hence is an upper corner by
c.upper_iff. Together with c.bottom_iff and hxrange this proves the graph range
identity. Strict increase of x means its consecutive open intervals contain no
marked abscissa: an index whose value lies strictly between x_i and x_(i+1)
would lie strictly between i and i+1. Thus g-h is continuous and nowhere zero on
each such interval. The intermediate value theorem fixes its sign there. Choose
the smaller roof and use continuity to extend equality with r to both endpoints.

The square-root roof is smooth near the entire closed interval since
w≥H(c₀)>c₀²>0. For the inverse roof, H is smooth with H'>0 on [c₀,1]. Compactness
and continuity of H' give an open interval containing [c₀,1] where H'>0.
On that interval H is strictly increasing. At every point the smooth inverse
function theorem gives a local smooth inverse; shrink its values to this same
interval. Injectivity of H makes these inverses agree on overlaps. They glue to
one smooth inverse on the open image interval, which contains [H(c₀),H(1)].
Extend it arbitrarily outside that open interval and compose with w. This yields
an ambient smooth extension at every point of each closed abscissa interval,
including the tips; merely clamping the inverse would not give this conclusion.

Assign index 0 to the square-root roof and index 1 to the inverse roof. Its
factor is zero throughout the closed interval. On the open interval, strict
separation of the roofs and strict increase of y² and H for y≥c₀ give negativity
of the other roof factor; r>c₀ gives C<0. Thus the active index is never 2.
No smoothness of the minimum at an upper corner is claimed. -/
theorem exists_smoothRoofPieces (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s)
    (r : ℝ → ℝ) (hr : ContinuousOn r (Icc (-c.halfWidth) c.halfWidth))
    (hl : r (-c.halfWidth) = bottomLevel) (hu : r c.halfWidth = bottomLevel)
    (hpos : ∀ x ∈ Ioo (-c.halfWidth) c.halfWidth, bottomLevel < r x)
    (hdom : domain s = {p | p.1 ∈ Ioo (-c.halfWidth) c.halfWidth ∧
      bottomLevel < p.2 ∧ p.2 < r p.1})
    (x : Fin (4 * s ^ 2 + 2) → ℝ) (hx : StrictMono x)
    (hxl : x ⟨0, by omega⟩ = -c.halfWidth)
    (hxu : x ⟨4 * s ^ 2 + 1, by omega⟩ = c.halfWidth)
    (hxrange : range x = {-c.halfWidth, c.halfWidth} ∪
      range (fun jk : Fin (2 * s) × Fin (2 * s) ↦ c.upperX jk.1 jk.2)) :
    let F : Fin 3 → (ℝ × ℝ) → ℝ := fun i ↦ ![A s, B s, C] i
    range (fun j ↦ (x j, r (x j))) =
      {p | (A s p = 0 ∧ B s p = 0) ∨ (B s p = 0 ∧ C p = 0)} ∧
    ∃ (g : Fin (4 * s ^ 2 + 1) → ℝ → ℝ) (a : Fin (4 * s ^ 2 + 1) → Fin 3),
      (∀ j, a j ≠ 2) ∧
      (∀ j, ∀ z ∈ Icc (x j.castSucc) (x j.succ), g j z = r z) ∧
      (∀ j, ∀ z ∈ Icc (x j.castSucc) (x j.succ), ContDiffAt ℝ ∞ (g j) z) ∧
      (∀ j, ∀ z ∈ Icc (x j.castSucc) (x j.succ), F (a j) (z, g j z) = 0) ∧
      (∀ j, ∀ z ∈ Ioo (x j.castSucc) (x j.succ), ∀ k, k ≠ a j →
        F k (z, g j z) < 0) := by
  classical
  obtain ⟨g, h, hgs, hhs, hbounds, hgA, hhB, hmin⟩ :=
    exists_roofBranches s hs c r hl hu hpos hdom
  obtain ⟨_, _, _, _, _, _, hrows, _, _, _, _, _, _, _, _, _, _, hmono, _⟩ :=
    heightControl s hs
  have hc0 : (0 : ℝ) < bottomLevel := by norm_num [bottomLevel]
  have hxmem (i : Fin (4 * s ^ 2 + 2)) : x i ∈ Icc (-c.halfWidth) c.halfWidth := by
    constructor
    · rw [← hxl]
      exact hx.monotone (Fin.zero_le i)
    · rw [← hxu]
      exact hx.monotone (Fin.le_last i)
  have hinterval (j : Fin (4 * s ^ 2 + 1)) :
      Icc (x j.castSucc) (x j.succ) ⊆ Icc (-c.halfWidth) c.halfWidth := by
    intro z hz
    exact ⟨(hxmem j.castSucc).1.trans hz.1, hz.2.trans (hxmem j.succ).2⟩
  have hinterior (j : Fin (4 * s ^ 2 + 1)) :
      Ioo (x j.castSucc) (x j.succ) ⊆ Ioo (-c.halfWidth) c.halfWidth := by
    intro z hz
    exact ⟨(hxmem j.castSucc).1.trans_lt hz.1, hz.2.trans_le (hxmem j.succ).2⟩
  have hgc : ContinuousOn g (Icc (-c.halfWidth) c.halfWidth) :=
    fun z hz ↦ (hgs z hz).continuousAt.continuousWithinAt
  have hhc : ContinuousOn h (Icc (-c.halfWidth) c.halfWidth) :=
    fun z hz ↦ (hhs z hz).continuousAt.continuousWithinAt
  have hrowval (j k : Fin (2 * s)) : r (c.upperX j k) = level s j := by
    have hz : c.upperX j k ∈ Icc (-c.halfWidth) c.halfWidth := by
      obtain ⟨hzl, hzu⟩ := c.upperX_location j k
      constructor <;> linarith [c.halfWidth_gt_one]
    have hc : bottomLevel ≤ level s j := by
      have := (hrows j).1
      norm_num [bottomLevel] at ⊢
      linarith
    have hab := (c.upper_iff (c.upperX j k, level s j)).mpr ⟨j, k, rfl⟩
    have hg : g (c.upperX j k) = level s j := by
      have hA := hgA _ hz
      have hb := (hbounds _ hz).1
      dsimp [A] at hA
      have hrowA := hab.1
      dsimp [A] at hrowA
      nlinarith
    have hh : h (c.upperX j k) = level s j := by
      apply hmono.injOn (hbounds _ hz).2 hc
      have hB := hhB _ hz
      have hrowB := hab.2
      dsimp [B] at hB hrowB
      linarith
    rw [hmin _ hz, hg, hh, min_self]
  dsimp only
  constructor
  · ext p
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only
      have hi : x i ∈ {-c.halfWidth, c.halfWidth} ∪
          range (fun jk : Fin (2 * s) × Fin (2 * s) ↦ c.upperX jk.1 jk.2) := by
        rw [← hxrange]
        exact mem_range_self i
      rcases hi with ht | ht
      · apply Or.inr
        apply (c.bottom_iff _).mpr
        simp only [mem_insert_iff, mem_singleton_iff] at ht
        rcases ht with ht | ht
        · rw [ht, hl]
          exact Or.inl rfl
        · rw [ht, hu]
          exact Or.inr rfl
      · obtain ⟨⟨j, k⟩, hjk⟩ := ht
        dsimp only at hjk
        apply Or.inl
        rw [← hjk, hrowval]
        exact (c.upper_iff _).mpr ⟨j, k, rfl⟩
    · intro hp
      rcases hp with hab | hbc
      · obtain ⟨j, k, rfl⟩ := (c.upper_iff _).mp hab
        have hm : c.upperX j k ∈ range x := by
          rw [hxrange]
          exact Or.inr ⟨(j, k), rfl⟩
        obtain ⟨i, hi⟩ := hm
        exact ⟨i, by dsimp only; rw [hi, hrowval]⟩
      · rcases (c.bottom_iff _).mp hbc with rfl | rfl
        · exact ⟨⟨0, by omega⟩, by dsimp only; rw [hxl, hl]⟩
        · exact ⟨⟨4 * s ^ 2 + 1, by omega⟩, by dsimp only; rw [hxu, hu]⟩
  · have hneq (j : Fin (4 * s ^ 2 + 1)) (z : ℝ)
        (hz : z ∈ Ioo (x j.castSucc) (x j.succ)) : g z ≠ h z := by
      intro heq
      have hzc := hinterval j (Ioo_subset_Icc_self hz)
      have hab : A s (z, g z) = 0 ∧ B s (z, g z) = 0 :=
        ⟨hgA z hzc, by rw [heq]; exact hhB z hzc⟩
      obtain ⟨l, k, hp⟩ := (c.upper_iff _).mp hab
      have hzx : z = c.upperX l k := congrArg Prod.fst hp
      have hm : z ∈ range x := by
        rw [hxrange, hzx]
        exact Or.inr ⟨(l, k), rfl⟩
      obtain ⟨i, hi⟩ := hm
      have hlo : j.castSucc < i := hx.lt_iff_lt.mp (hi ▸ hz.1)
      have hhi : i < j.succ := hx.lt_iff_lt.mp (hi ▸ hz.2)
      have hlo' : j.val < i.val := hlo
      have hhi' : i.val < j.val + 1 := hhi
      omega
    have hpieces (j : Fin (4 * s ^ 2 + 1)) :
        ∃ (v : ℝ → ℝ) (a : Fin 3), a ≠ 2 ∧
          (∀ z ∈ Icc (x j.castSucc) (x j.succ), v z = r z) ∧
          (∀ z ∈ Icc (x j.castSucc) (x j.succ), ContDiffAt ℝ ∞ v z) ∧
          (∀ z ∈ Icc (x j.castSucc) (x j.succ), ![A s, B s, C] a (z, v z) = 0) ∧
          (∀ z ∈ Ioo (x j.castSucc) (x j.succ), ∀ k, k ≠ a →
            ![A s, B s, C] k (z, v z) < 0) := by
      have hab : x j.castSucc < x j.succ := hx Fin.castSucc_lt_succ
      have hc : ContinuousOn (fun z ↦ g z - h z) (Ioo (x j.castSucc) (x j.succ)) :=
        (hgc.sub hhc).mono (Ioo_subset_Icc_self.trans (hinterval j))
      have hn : ∀ z ∈ Ioo (x j.castSucc) (x j.succ), g z - h z ≠ 0 := by
        intro z hz
        exact sub_ne_zero.mpr (hneq j z hz)
      have hext (v : ℝ → ℝ) (hv : ContinuousOn v (Icc (x j.castSucc) (x j.succ)))
          (he : EqOn v r (Ioo (x j.castSucc) (x j.succ))) :
          EqOn v r (Icc (x j.castSucc) (x j.succ)) :=
        he.of_subset_closure hv (hr.mono (hinterval j)) Ioo_subset_Icc_self
          (by rw [closure_Ioo hab.ne])
      rcases isPreconnected_Ioo.mapsTo_Ioi_or_Iio hc hn with hlt | hlt
      · have hlt' (z : ℝ) (hz : z ∈ Ioo (x j.castSucc) (x j.succ)) : h z < g z := by
          have := hlt hz
          change 0 < g z - h z at this
          linarith
        have he : EqOn h r (Icc (x j.castSucc) (x j.succ)) := by
          apply hext h (hhc.mono (hinterval j))
          intro z hz
          rw [hmin z (hinterval j (Ioo_subset_Icc_self hz)), min_eq_right (hlt' z hz).le]
        refine ⟨h, 1, by decide, he, fun z hz ↦ hhs z (hinterval j hz),
          fun z hz ↦ hhB z (hinterval j hz), ?_⟩
        intro z hz k hk
        have hzc := hinterval j (Ioo_subset_Icc_self hz)
        have hA := hgA z hzc
        have hb := hbounds z hzc
        have hltz := hlt' z hz
        have hc := hpos z (hinterior j hz)
        rw [← he (Ioo_subset_Icc_self hz)] at hc
        fin_cases k
        · change A s (z, h z) < 0
          dsimp [A] at hA ⊢
          nlinarith
        · exact (hk rfl).elim
        · change C (z, h z) < 0
          dsimp [C]
          linarith
      · have hlt' (z : ℝ) (hz : z ∈ Ioo (x j.castSucc) (x j.succ)) : g z < h z := by
          have := hlt hz
          change g z - h z < 0 at this
          linarith
        have he : EqOn g r (Icc (x j.castSucc) (x j.succ)) := by
          apply hext g (hgc.mono (hinterval j))
          intro z hz
          rw [hmin z (hinterval j (Ioo_subset_Icc_self hz)), min_eq_left (hlt' z hz).le]
        refine ⟨g, 0, by decide, he, fun z hz ↦ hgs z (hinterval j hz),
          fun z hz ↦ hgA z (hinterval j hz), ?_⟩
        intro z hz k hk
        have hzc := hinterval j (Ioo_subset_Icc_self hz)
        have hB := hhB z hzc
        have hb := hbounds z hzc
        have hltz := hmono hb.1 hb.2 (hlt' z hz)
        have hc := hpos z (hinterior j hz)
        rw [← he (Ioo_subset_Icc_self hz)] at hc
        fin_cases k
        · exact (hk rfl).elim
        · change B s (z, g z) < 0
          dsimp [B] at hB ⊢
          linarith
        · change C (z, g z) < 0
          dsimp [C]
          linarith
    choose v a ha he hsm hzero hneg using hpieces
    exact ⟨v, a, ha, he, hsm, hzero, hneg⟩

end Hilbert16.ChebyshevGeometry
