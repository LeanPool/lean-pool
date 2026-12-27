/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FbrB
public import LeanPool.MandelbrotLocalConnectivity.TnAA
public import LeanPool.MandelbrotLocalConnectivity.WakeCB

/-! # The levels of an itinerary

notes-review/Fibers-proof.md, Section 3. `Cx` collects what is used about the tuning maps. `Lv T w
t t'` are the data of the copy of the word `w`: the two angles, the portrait at the root, the
copy.
* `Cx.lv`: each nonempty word has such data;
* `Cx.no_par`: a parameter with infinitely many levels has no parabolic cycle;
* `Cx.nest`: the wakes of comparable words are nested, with strict inequalities for the angles,
  and the outer root is not in the inner wake;
* `Cx.fiber_wake`: the set `RFiber Phi c` is in all wakes of the levels of `c`. -/

@[expose] public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Fbr
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
  MLC.WakeD MLC.MilS
open MLC.Crossing (rayG cut ExtMap)
open MLC.Btt (Phi Yb Rb)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands Portrait Copies copyM RFiber Sep IsRat)

variable {T : TuningData} {c r x y w z l : ℂ} {n p q : ℕ} {s t t' : ℝ}

/-- what is used about the tuning maps; the maps and rays are the actual ones -/
structure Cx (T : TuningData) : Prop where
  W : Words T
  first : ∀ q : ℕ, 2 ≤ q → PLands Phi (1 / (2 ^ q - 1)) (Chart.cardioid (Chart.e (1 / q)))
  cop : Copies T Phi Rb

/-- the data of the copy of the word `w` -/
structure Lv (T : TuningData) (w : List T.P) (t t' : ℝ) : Prop where
  P : Portrait Phi (T.wordPeriod w) t t' (T.root w)
  cop : Subtype.val '' T.copy w = copyM Phi Rb (T.wordPeriod w) t t' (T.root w)

theorem Cx.lv (X : Cx T) {w : List T.P} (hw : w ≠ []) : ∃ t t', Lv T w t t' := by
  obtain ⟨t, t', P, -⟩ := Tn.hyps.rootPair X.W hw
  obtain ⟨u, hu, u1, u2, u3⟩ := Tn.hyps.word' X.W itf.ext X.first X.cop P
  obtain rfl := X.W.root_inj u3
  exact ⟨t, t', P, u2⟩

variable {u v : List T.P}

namespace Lv

/-- in the wake the two rays land together at a repelling point -/
lemma sub (L : Lv T u t t') : WP Phi t t' (T.root u) ⊆ To Yb (T.wordPeriod u) t t' := Tn.wp_sub L.P

lemma pair (L : Lv T u t t') : Pair (T.wordPeriod u) t t' := Tn.pair L.P

lemma not_zero (L : Lv T u t t') (h : x ∈ WP Phi t t' (T.root u)) :
    x ∉ cut Phi t t' (T.root u) ∧ x ∉ connectedComponentIn (cut Phi t t' (T.root u))ᶜ 0 :=
  Fbr.not_zero itf L.pair L.P.lands (L.sub h)

lemma mem (L : Lv T u t t') {x : M} (h : x ∈ T.copy u) :
    (x : ℂ) = T.root u ∨ (x : ℂ) ∈ WP Phi t t' (T.root u) :=
  by
  have h1 : (x : ℂ) ∈ copyM Phi Rb (T.wordPeriod u) t t' (T.root u) := by
    rw [← L.cop]; exact ⟨x, h, rfl⟩
  exact h1.2.imp id fun h2 => Tn.mem_wake L.P h2.1 h2.2.1

lemma rat (L : Lv T u t t') : IsRat t ∧ IsRat t' :=
  ⟨⟨0, _, L.pair.hn, by simpa using L.pair.per⟩, ⟨0, _, L.pair.hn, by simpa using L.pair.per'⟩⟩

end Lv

lemma root_mem_copy (u : List T.P) : T.comp u ⟨1 / 4, quarter_mem_M⟩ ∈ T.copy u := ⟨_, rfl⟩

/-- **Nested wakes.** -/
theorem Cx.nest (X : Cx T) {s s' : ℝ} (L : Lv T u t t') (L' : Lv T v s s') (huv : u <+: v)
    (hne : u ≠ v) :
    T.root v ∈ WP Phi t t' (T.root u) ∧
      t < s ∧ s' < t' ∧ T.root u ∉ WP Phi s s' (T.root v) ∧ T.root u ≠ T.root v :=
  by
  have hrr : T.root u ≠ T.root v := fun h => hne (X.W.root_inj h)
  have h1 : T.comp v ⟨1 / 4, quarter_mem_M⟩ ∈ T.copy u := by
    obtain ⟨a, rfl⟩ := huv; exact T.copy_append_subset _ _ (root_mem_copy _)
  have h2 : T.root v ∈ WP Phi t t' (T.root u) := (L.mem h1).resolve_left fun h => hrr h.symm
  have h3 := (L.not_zero h2).2
  have h4 :=
    inner itf.ext X.W X.first L.P rfl rfl L'.P.root_mem hrr.symm h3 L'.P.pos
      (by linarith [L'.P.lt, L'.P.lt_one]) L'.P.lands
  have h5 :=
    inner itf.ext X.W X.first L.P rfl rfl L'.P.root_mem hrr.symm h3
      (by linarith [L'.P.lt, L'.P.pos]) L'.P.lt_one L'.P.lands'
  refine ⟨h2, h4.1, h5.2, fun h => ?_, hrr⟩
  have h0 : T.root u ≠ 0 := fun h =>
    by
    obtain ⟨p, q, y, m, D, hq, hm, -⟩ := X.W.par_of_word u
    rw [h, show (0 : ℂ) = Chart.cardioid 0 by simp [Chart.cardioid]] at D
    exact X.W.no_attr D hq hm (cardioid_cycle 0) (by simp)
  exact cross itf.ext L.P L'.P hrr h0 h3 (L'.not_zero h).2

/-- **(3.1)**: a point in the copies of arbitrarily long words has no parabolic cycle -/
theorem Cx.no_par (X : Cx T) {c : M}
    (hc : ∀ N : ℕ, ∃ w : List T.P, N ≤ w.length ∧ c ∈ T.copy w) (D : IsCycle (c : ℂ) p y l)
    (hq : 0 < q) (hl : IsPrimitiveRoot l q) : False :=
  by
  obtain ⟨u, -, hu, -⟩ := X.W.word_of_par D hq hl
  obtain ⟨w, hw, hcw⟩ := hc (u.length + 1)
  have e : c = T.comp u ⟨1 / 4, quarter_mem_M⟩ := Subtype.ext hu.symm
  rcases T.prefix_or_prefix (e ▸ root_mem_copy u : c ∈ T.copy u) hcw with ⟨a, rfl⟩ | h
  · obtain ⟨x, hx⟩ := hcw
    have ha : a ≠ [] := fun h => by rw [h, List.append_nil] at hw; omega
    rw [T.comp_append, e] at hx
    have h1 := T.comp_injective u hx
    exact X.W.small ha x (congrArg Subtype.val h1)
  · have := h.length_le; omega

/-- a point that is not separated from a point of the wake is the root or in the wake -/
lemma Cx.fiber_mem (_X : Cx T) (L : Lv T u t t') (hc : c ∈ WP Phi t t' (T.root u))
    (hy : y ∈ RFiber Phi c) : y = T.root u ∨ y ∈ WP Phi t t' (T.root u) :=
  by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have hcut := (L.not_zero hc).1
  refine
    hy.2
      ⟨t, t', _, L.rat.1, L.rat.2, L.P.root_mem, L.P.lands, L.P.lands', hcut, ?_, fun h3 =>
        h2 ?_⟩
  · rintro ((⟨g, hg, e⟩ | ⟨g, hg, e⟩) | e)
    · exact Crossing.rayG_notMem itf.ext t hg (e ▸ hy.1)
    · exact Crossing.rayG_notMem itf.ext t' hg (e ▸ hy.1)
    · exact h1 e
  · rwa [WP, connectedComponentIn_eq hc]

/--
**(3.3)**: the set `RFiber Phi c` is in the wake of each level of `c`, if there is a deeper level
-/
theorem Cx.fiber_wake (X : Cx T) {s s' : ℝ} (L : Lv T u t t') (L' : Lv T v s s')
    (huv : u <+: v) (hne : u ≠ v) (hc : c ∈ WP Phi t t' (T.root u))
    (hc' : c ∈ WP Phi s s' (T.root v)) : RFiber Phi c ⊆ WP Phi t t' (T.root u) :=
  fun y hy => by
  obtain ⟨-, -, -, h1, h2⟩ := X.nest L L' huv hne
  refine (X.fiber_mem L hc hy).resolve_left fun h => ?_
  subst h
  rcases X.fiber_mem L' hc' hy with h | h
  exacts [h2 h, h1 h]

end MLC.Fbr
