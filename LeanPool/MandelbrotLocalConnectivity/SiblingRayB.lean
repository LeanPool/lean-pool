/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParamFacts

/-!
# The hypotheses `hw` and `hsh` of `Sib21.exists_sb` for the words of an actual component

* `arc_far`: the images of the two characteristic angles under any iterate of doubling are, modulo
  `1`, equal or at least as far apart as the characteristic arc is long.
* `short_word`: the hypothesis `hsh` of `Sib21.exists_sb`, from `ParamFacts.Words`.
* `hw_word`: the hypothesis `hw`, from `ParamFacts.Param`.
No new hypothesis.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRay
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.ParamRays MLC.SatFam MLC.RecordWire MLC.ParamFacts
open MLC.Crossing (rayG rayPt coord ExtMap)
open MLC.Pseudo (Rays)

/--
two angles of rays that land at a common point of the orbit are equal modulo `1`, or at least as
far apart as the characteristic arc is long
-/
lemma arc_far {R : ℂ → ℝ → ℝ → ℂ} (hR : Rays R) {c z : ℂ} (hc : c ∈ M) {t t' : ℝ}
    (C : CharArc R c z t t') {j : ℕ} {x y : ℝ} (hx : Pseudo.Lands R c x ((f c)^[j] z))
    (hy : Pseudo.Lands R c y ((f c)^[j] z)) (m : ℤ) (hm : y - x ≠ m) :
    t' - t ≤ |y - x - m| :=
  by
  have h1 : t' - t ≤ 1 := by linarith [C.pos, C.lt_one]
  have key :
    ∀ x : ℝ,
      Pseudo.Lands R c x ((f c)^[j] z) → Pseudo.Lands R c (Int.fract x) ((f c)^[j] z) :=
    fun x h => by
    have := Prim.lands_add hR hc (-⌊x⌋) h
    rwa [show x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x by rw [Int.fract]; push_cast; ring] at this
  have ex := Int.floor_add_fract x
  have ey := Int.floor_add_fract y
  have x0 := Int.fract_nonneg x; have x1 := Int.fract_lt_one x
  have y0 := Int.fract_nonneg y; have y1 := Int.fract_lt_one y
  obtain ⟨N, hN⟩ : ∃ N : ℤ, y - x - m = Int.fract y - Int.fract x + N :=
    ⟨⌊y⌋ - ⌊x⌋ - m, by push_cast; linarith⟩
  have hcast : ∀ {N : ℤ}, N ≠ 0 → (1 : ℝ) ≤ N ∨ (N : ℝ) ≤ -1 := fun {N} h =>
    by
    rcases lt_or_gt_of_ne h with h | h
    · right; exact_mod_cast (by omega : N ≤ -1)
    · left; exact_mod_cast (by omega : 1 ≤ N)
  rw [hN]
  rcases lt_trichotomy (Int.fract x) (Int.fract y) with h | h | h
  · obtain ⟨a, b⟩ := C.short j _ _ x0 h y1 (key x hx) (key y hy)
    by_cases h0 : N = 0
    · rw [h0]; exact le_trans (by push_cast; linarith) (le_abs_self _)
    · rcases hcast h0 with h2 | h2
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
  · have h0 : N ≠ 0 := fun h0 => hm (by rw [h, h0] at hN; push_cast at hN; linarith)
    rcases hcast h0 with h2 | h2
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · obtain ⟨a, b⟩ := C.short j _ _ y0 h x1 (key y hy) (key x hx)
    by_cases h0 : N = 0
    · rw [h0]; exact le_trans (by push_cast; linarith) (neg_le_abs _)
    · rcases hcast h0 with h2 | h2
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)

variable {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} {A B : List T.P → ℕ}

/-- **the hypothesis `hsh` of `Sib21.exists_sb`** for the words of the component `w` -/
theorem short_word (hR : Rays R) (W : Words T R A B) {w : List T.P} (hw0 : w ≠ [])
    (hw : ∀ j ∈ w, T.satellite j) (m : ℤ)
    (hm :
      (2 : ℝ) ^ (T.wordPeriod w - 1) * (B w / (2 ^ T.wordPeriod w - 1)) -
          2 ^ (T.wordPeriod w - 1) * (A w / (2 ^ T.wordPeriod w - 1)) ≠
        m) :
    ((B w : ℝ) - A w) / (2 ^ T.wordPeriod w - 1) ≤
      |(2 : ℝ) ^ (T.wordPeriod w - 1) * (B w / (2 ^ T.wordPeriod w - 1)) -
            2 ^ (T.wordPeriod w - 1) * (A w / (2 ^ T.wordPeriod w - 1)) -
          m| :=
  by
  obtain ⟨v, i, rfl⟩ : ∃ v i, w = v ++ [i] :=
    ⟨_, _, (List.dropLast_append_getLast hw0).symm⟩
  obtain ⟨z, a, -, C⟩ := W v i hw
  have hc : T.root (v ++ [i]) ∈ M := (T.comp (v ++ [i]) _).property
  obtain ⟨j, h1, h2⟩ := C.pair
  have key :
    ∀ x : ℝ,
      Pseudo.Lands R (T.root (v ++ [i])) x ((f (T.root (v ++ [i])))^[j] z) →
        Pseudo.Lands R (T.root (v ++ [i])) (2 ^ (T.wordPeriod (v ++ [i]) - 1) * x)
          ((f (T.root (v ++ [i])))^[T.wordPeriod (v ++ [i]) - 1 + j] z) :=
    fun x h => by rw [iterate_add_apply]; exact h.image hR hc _
  have := arc_far hR hc C (key _ h1) (key _ h2) m hm
  rwa [show
      tA T B (v ++ [i]) - tA T A (v ++ [i]) =
        ((B (v ++ [i]) : ℝ) - A (v ++ [i])) / (2 ^ T.wordPeriod (v ++ [i]) - 1)
      by simp only [tA]; ring] at
    this

/-- **the hypothesis `hw` of `Sib21.exists_sb`** for the words of the component `w` -/
theorem hw_word {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {κ ε Cδ : ℝ} {ψ : ℂ → ℂ} (P : Param T rot Φ A B)
    (hΦ : ExtMap Φ) (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) (hκ : 0 < κ) (hε : 0 < ε)
    (hεκ : ε ≤ κ) {w : List T.P} (hw0 : w ≠ []) (hw : ∀ j ∈ w, T.satellite j)
    (hc : Chart.IsChart κ ψ) (h1 : ψ 1 = T.root w) (hi : ψ '' ball 0 1 = T.main w)
    (X : Full Cδ (Real.log ε)) (hψ : X.Y.ψ = ψ) (hn : X.n = T.wordPeriod w)
    (hB : X.B = fun v ζ => Y (exp ζ) (ψ (exp v))) :
    ∃ (Φ : ℂ → ℂ) (a : ℂ),
      Par X Φ (A w / ((2 : ℝ) ^ X.n - 1)) (B w / ((2 : ℝ) ^ X.n - 1)) ∧
        Wk X Φ (A w / ((2 : ℝ) ^ X.n - 1)) (B w / ((2 : ℝ) ^ X.n - 1)) a :=
  by
  rw [hn]
  exact
    ⟨Φ, T.center w, par_of P hΦ hYΦ hε hεκ hw0 hw hc h1 X hψ hn hB,
      wk_of P hκ hw0 hw hc h1 hi X hψ⟩

end MLC.SibRay
