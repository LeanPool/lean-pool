/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Detector

/-! # Two contacts in one history with retained memory -/

@[expose] public section

noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

namespace Memory

/-- Half-turn about the detector axis. Composed with the old inversion
it leaves the entire incident plane pointwise fixed. -/
def roll (x : CubicSite) : CubicSite := fun j => if j = 0 then x j else -x j

private def dir (n : C19Neighbor) : C19Neighbor :=
  ![0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 17, 16, 15, 14] n

theorem roll_sum (f : CubicSite → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => f (roll y)) x =
    scalarC19Laplacian infiniteGeometry f (roll x) := by
  have inv : ∀ n, dir (dir n) = n := by decide
  have hw (n : C19Neighbor) : c19Weight (dir n) = c19Weight n := by fin_cases n <;> rfl
  have hc : ∀ (j : Fin 3) (n : C19Neighbor),
      c19Coord j (dir n) = if j = 0 then c19Coord j n else -c19Coord j n := by decide
  have site (n : C19Neighbor) :
      roll (infiniteGeometry.neighbor x n) = infiniteGeometry.neighbor (roll x) (dir n) := by
    funext j
    by_cases e : j = 0 <;> simp [roll, infiniteGeometry, hc, e, add_comm]
  unfold scalarC19Laplacian
  apply Finset.sum_bij (fun n _ => dir n)
  · exact fun _ _ => Finset.mem_univ _
  · intro a _ b _ eq
    simpa only [inv] using congrArg dir eq
  · exact fun n _ => ⟨dir n, Finset.mem_univ _, inv n⟩
  · intro n _
    simp only [hw, site]

/-- Rotate the two fields by precomposing with the half-turn. -/
def rotate (q : Field) : Field := ⟨q.psi ∘ roll, q.chi ∘ roll⟩
/-- Exchange the receiver arms, fixing the incident plane in space. -/
def swap (q : Field) : Field := mirror (rotate q)

theorem swap_next (h : ℝ) (p q : Field) :
    next h (swap p) (swap q) = swap (next h p q) := by
  have ha (x : CubicSite) : areaLap (rotate q) x = areaLap q (roll x) :=
    funext fun j => roll_sum (fun y => wedge (q.chi y) (q.psi y) j) x
  have hc (x : CubicSite) : lap (rotate q).chi x = lap q.chi (roll x) :=
    funext fun j => roll_sum (fun y => q.chi y j) x
  unfold swap
  rw [mirror_next]
  refine congrArg mirror ?_
  simp only [next, gradP, gradC, ha, hc]
  rfl

theorem persistent {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f)
    (hp : swap (f 0) = f 0) (hq : swap (f 1) = f 1) : ∀ n, swap (f n) = f n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hp
  | one => exact hq
  | more n i j =>
    have e := unique_step (hf n) (next_step h (f n) (f (n + 1)))
    rw [e, ← swap_next, i, j]

theorem tied {q : Field} (he : swap q = q) :
    strength q arm 1 = strength q (-arm) (-1) := by
  have e := exchange (rotate q) arm 1
  change strength (swap q) arm 1 = _ at e
  rw [he] at e
  have hr : roll (-arm) = -arm := by decide
  simpa only [strength, rotate, Function.comp_apply, hr] using e

/-- Every sample includes the stored previous layer, even at an arbitrary
observation time. No rule has to use instantaneous intensity. -/
theorem retained {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f) (k n : ℕ) :
    run h (f k) (f (k + 1)) n = f (k + n) := by
  have hs : FreelyEvolves h (fun i => f (k + i)) :=
    fun i => by simpa only [← Nat.add_assoc] using hf (k + i)
  exact (congrFun (unique_run hs) n).symm

/-- A record with two exclusive labels and a possible null result. -/
abbrev Read := (ℕ → Field) → ℕ → Option Bool

/-- Label consistency only. The two labels reverse when the whole lab
exchanges arms. A missing exclusive outcome remains missing. -/
def FairLabels (read : Read) :=
  ∀ f n, read (fun j => swap (f j)) n = (read f n).map Bool.not

theorem silent {f : ℕ → Field} (he : ∀ n, swap (f n) = f n)
    {read : Read} (hr : FairLabels read) (n : ℕ) : read f n = none := by
  have e := hr f n
  rw [show (fun j => swap (f j)) = f from funext he] at e
  cases h : read f n with
  | none => rfl
  | some b => rw [h] at e; cases b <;> contradiction

/-- Number of exclusive records for one label among the first N samples. -/
def counts (read : Read) (f : ℕ → Field) (b : Bool) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => read f n = some b).card

theorem retained_counts {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f)
    (hp : swap (f 0) = f 0) (hq : swap (f 1) = f 1)
    {read : Read} (hr : FairLabels read) :
    (∀ k n, run h (f k) (f (k + 1)) n = f (k + n)) ∧
    (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
    (∀ n, read f n = none) ∧ ∀ b N, counts read f b N = 0 := by
  have hs := persistent hf hp hq
  have he := silent hs hr
  refine ⟨retained hf, fun n => tied (hs n), he, ?_⟩
  intro b N
  simp [counts, he]

end Memory
end C19Born
end

noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

namespace Memory

theorem backwards (h : ℝ) (p q : Field) : next h (next h p q) q = p := by
  have e (u v g : C3) : advance h (advance h u v g) v g = u := by
    funext j
    unfold advance
    ring
  simp only [next, e]

/-- Neither an exactly exchange-asymmetric pair nor a symmetric pair
can turn into the other at any finite time in a closed apparatus. -/
theorem symmetry_iff {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f) (k : ℕ) :
    (swap (f k) = f k ∧ swap (f (k + 1)) = f (k + 1)) ↔
    (swap (f 0) = f 0 ∧ swap (f 1) = f 1) := by
  refine ⟨?_, fun e => ⟨persistent hf e.1 e.2 k, persistent hf e.1 e.2 (k + 1)⟩⟩
  induction k with
  | zero => exact id
  | succ k ih =>
    rintro ⟨e₁, e₂⟩
    apply ih
    refine ⟨?_, e₁⟩
    have e : next h (f (k + 2)) (f (k + 1)) = f k := by
      rw [unique_step (hf k) (next_step h _ _), backwards]
    rw [← e, ← swap_next, e₁, e₂]

/-- A diagnostic of all strict wins, with ties left unresolved. -/
def stronger (sample : ℕ → ℕ) : Read := fun f n =>
  let l := strength (f (sample n)) arm 1
  let r := strength (f (sample n)) (-arm) (-1)
  if l > r then some true else if r > l then some false else none

theorem stronger_labels (sample : ℕ → ℕ) : FairLabels (stronger sample) := by
  intro f n
  have e (q : Field) (x : CubicSite) (r : ℝ) (hx : roll (-x) = -x) :
      strength (swap q) x r = strength q (-x) (-r) := by
    rw [swap, exchange]
    simp only [strength, rotate, Function.comp_apply, hx]
  unfold stronger
  simp only [e _ arm 1 (by decide), e _ (-arm) (-1) (by decide), neg_neg]
  split_ifs <;> first | rfl | linarith

theorem diagnostic {h : ℝ} {f : ℕ → Field} (hf : FreelyEvolves h f)
    (k : ℕ) (h₁ : swap (f k) = f k) (h₂ : swap (f (k + 1)) = f (k + 1))
    (sample : ℕ → ℕ) (N : ℕ) :
    counts (stronger sample) f true N = 0 ∧ counts (stronger sample) f false N = 0 := by
  obtain ⟨hp, hq⟩ := (symmetry_iff hf k).mp ⟨h₁, h₂⟩
  have c := (retained_counts hf hp hq (stronger_labels sample)).2.2.2
  exact ⟨c true N, c false N⟩

end Memory
end C19Born
end

noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

namespace Memory

/-- Incident site one edge away from the receiver. -/
def beam : CubicSite := fun j => if j = 1 then 1 else 0
/-- Second signal on the earlier Cauchy layer. -/
def mark (p : Field) (t : ℂ) : Field :=
  ⟨fun x j => p.psi x j + if x = beam ∧ j = 0 then t else 0, p.chi⟩

private theorem side (x : CubicSite) : roll (-x) = arm ↔ -x = arm := by
  have twice (y : CubicSite) : roll (roll y) = y := by
    funext j
    by_cases h : j = 0 <;> simp [roll, h]
  have e : roll arm = arm := by decide
  exact ⟨fun h => by simpa only [twice, e] using congrArg roll h, fun h => h ▸ e⟩

private theorem same (a : ℝ) (b z : ℂ) : swap (lab a b z) = lab a b z := by
  have fix (x y : CubicSite) (hy : roll y = y) : roll x = y ↔ x = y := by
    have twice : roll (roll x) = x := by
      funext j
      by_cases h : j = 0 <;> simp [roll, h]
    exact ⟨fun h => by simpa only [twice, hy] using congrArg roll h, fun h => h ▸ hy⟩
  have e : rotate (lab a b z) = lab a b z := by
    unfold rotate
    rw [State.mk.injEq]
    refine ⟨?_, rfl⟩
    funext x j
    have neg : -roll x = roll (-x) := by
      funext k
      by_cases h : k = 0 <;> simp [roll, h]
    simp only [Function.comp_apply, lab, neg, fix x 0 (by decide), fix x arm (by decide), side]
  rw [swap, e, lab_fixed]

private theorem beam_fixed (x : CubicSite) : roll (-x) = beam ↔ x = beam := by
  have e : roll (-beam) = beam := by decide
  have twice : roll (-roll (-x)) = x := by
    funext j
    by_cases h : j = 0 <;> simp [roll, h]
  exact ⟨fun h => by rw [← twice, h, e], fun h => h ▸ e⟩

theorem mark_preserves (p : Field) (t : ℂ) (hp : swap p = p) :
    swap (mark p t) = mark p t := by
  have e : swap (mark p t) = mark (swap p) t := by
    unfold swap mirror rotate
    rw [State.mk.injEq]
    refine ⟨?_, rfl⟩
    funext x j
    fin_cases j <;> simp [flipV, mark, beam_fixed]
  rw [e, hp]

theorem lag (h : ℝ) (p q : Field) (t : ℂ) :
    next h (mark p t) q = mark (next h p q) (-t) := by
  unfold next
  apply State.mk.injEq .. |>.mpr
  refine ⟨?_, rfl⟩
  funext x j
  by_cases he : x = beam ∧ j = 0 <;> simp [mark, advance, he]
  ring

theorem off_arm (q : Field) (t : ℂ) : (mark q t).psi arm = q.psi arm := by
  funext j
  simp [mark, show arm ≠ beam by decide]

private theorem edge (q : Field) (t : ℂ) (j : Fin 3) :
    areaLap (mark q t) arm j - areaLap q arm j =
    wedge (q.chi beam) (q.psi beam) j - wedge (q.chi beam) ((mark q t).psi beam) j := by
  have near : ∀ n : C19Neighbor, infiniteGeometry.neighbor arm n = beam ↔ n = 7 := by decide
  unfold areaLap lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (7 : C19Neighbor)]
  · dsimp only
    rw [(near 7).mpr rfl, off_arm]
    have hw : c19Weight 7 = 1 := by simp [c19Weight, LeanDirac.c19Weight]
    rw [hw, Complex.ofReal_one, one_mul, one_mul]
    simp only [show (mark q t).chi = q.chi from rfl]
    ring
  · intro n _ hn
    have e : (mark q t).psi (infiniteGeometry.neighbor arm n) =
        q.psi (infiniteGeometry.neighbor arm n) := by
      funext k
      simp [mark, near, hn]
    dsimp only
    rw [off_arm, e]
    exact sub_self _
  · simp

theorem edge_response (h : ℝ) (p q : Field) (t : ℂ) (hs : swap q = q) :
    (next h p (mark q t)).psi arm 0 - (next h p q).psi arm 0 =
       (h : ℂ) ^ 2 * (2 / 19 ^ 2) * conj (q.chi arm 2) * q.chi beam 2 * t := by
  have c : q.chi beam 1 = 0 := by
    have e := congrArg (fun s : Field => s.chi beam 1) hs
    change -q.chi (roll (-beam)) 1 = q.chi beam 1 at e
    rw [(beam_fixed beam).mpr rfl] at e
    exact neg_eq_self.mp e
  have a := edge q t 0
  have b := edge q t 1
  simp only [wedge, c, zero_mul, sub_zero] at a b
  have d : areaLap (mark q t) arm 0 = areaLap q arm 0 := by
    apply sub_eq_zero.mp
    rw [a]
    simp [mark]
  have k : areaLap (mark q t) arm 1 = q.chi beam 2 * t + areaLap q arm 1 := by
    apply sub_eq_iff_eq_add.mp
    rw [b]
    simp [mark]
    ring
  simp only [next, advance, gradP, c3Add, LeanDirac.c3Add,
    c3ScaleReal, LeanDirac.c3ScaleReal, off_arm, d, k, adj,
    show (mark q t).chi = q.chi from rfl]
  push_cast
  ring

/-- The live value of χ after the first contact is nonzero on both ends
of the second path for all sufficiently small steps. No small-field limit. -/
theorem live (a d : ℝ) (b c z w : ℂ) (x : CubicSite) :
    ∀ᶠ h : ℝ in nhds 0, (next h (lab a b z) (lab d c w)).chi x 2 ≠ 0 := by
  let k := gradC (lab d c w) x 2
  have hc : ContinuousAt (fun h : ℝ => (2 : ℂ) * 19 - 19 - (h : ℂ) ^ 2 * k) 0 := by fun_prop
  exact hc.eventually_ne (y := 0) (by norm_num)

/-- Both contrasts in one history. Controls omit just one initial input.
Both responses are nonzero for all sufficiently small positive steps. -/
theorem two_contacts (a d : ℝ) (b c z w t : ℂ) (hw : w ≠ 0) (ht : t ≠ 0)
    {read : Read} (hr : FairLabels read) :
    ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
      let p := lab a b z
      let q := lab d c w
      let f := run h (mark p t) q
      let firstOff := run h (mark p t) (lab d c 0)
      let secondOff := run h p q
      FreelyEvolves h f ∧
      (f 2).psi arm 0 ≠ (firstOff 2).psi arm 0 ∧
      (f 2).psi arm = (secondOff 2).psi arm ∧
      (f 2).chi = (secondOff 2).chi ∧
      (f 3).psi arm 0 ≠ (secondOff 3).psi arm 0 ∧
      (∀ k n, run h (f k) (f (k + 1)) n = f (k + n)) ∧
      (∀ n, strength (f n) arm 1 = strength (f n) (-arm) (-1)) ∧
      (∀ n, read f n = none) ∧ ∀ side N, counts read f side N = 0 := by
  refine ((live a d b c z w arm).and (live a d b c z w beam)).mono ?_
  intro h hχ hh p q f firstOff secondOff
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have sp : swap p = p := same a b z
  have sq : swap q = q := same d c w
  have sn : swap (next h p q) = next h p q := by rw [← swap_next, sp, sq]
  have hf : FreelyEvolves h f := free _ _ _
  have h2 : f 2 = mark (next h p q) (-t) := lag _ _ _ _
  refine ⟨hf, ?_, ?_, ?_, ?_, retained_counts hf (mark_preserves p t sp) sq hr⟩
  · apply sub_ne_zero.mp
    have e := response h d c w (mark p t)
    change (next h (mark p t) (lab d c w)).psi arm 0 -
      (next h (mark p t) (lab d c 0)).psi arm 0 ≠ 0
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hw
  · rw [h2, off_arm]
    rfl
  · rw [h2]
    rfl
  · apply sub_ne_zero.mp
    change (next h q (f 2)).psi arm 0 - (next h q (next h p q)).psi arm 0 ≠ 0
    rw [h2, edge_response h q _ _ sn]
    have h₁ : (next h p q).chi arm 2 ≠ 0 := hχ.1
    have h₂ : (next h p q).chi beam 2 ≠ 0 := hχ.2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn)
       (by norm_num)) (by simpa using h₁)) h₂) (neg_ne_zero.mpr ht)

/-- Equal central weights and two distinguishable arrivals coexist with
zero strict wins at every sampling schedule in this symmetric preparation. -/
theorem equal_weights_no_wins (a d : ℝ) (b c z w t : ℂ) (hw : w ≠ 0) (ht : t ≠ 0)
    (sample : ℕ → ℕ) :
    ∀ᶠ h : ℝ in nhds 0, h ≠ 0 →
      let p := lab a b z
      let q := lab d c w
      let f := run h (mark p t) q
      FreelyEvolves h f ∧
      (∀ r : ℝ, r ^ 2 = 1 → strength (f 1) 0 r = Complex.normSq w / 2) ∧
      0 < Complex.normSq w / 2 ∧
      (f 2).psi arm 0 ≠ (run h (mark p t) (lab d c 0) 2).psi arm 0 ∧
      (f 3).psi arm 0 ≠ (run h p q 3).psi arm 0 ∧
      (∀ n, stronger sample f n = none) ∧
      ∀ side N, counts (stronger sample) f side N = 0 := by
  refine (two_contacts a d b c z w t hw ht (stronger_labels sample)).mono ?_
  intro h rule hh p q f
  obtain ⟨hf, first, _, _, second, _, _, silentAt, zero⟩ := rule hh
  exact ⟨hf, central_halves d c w, half_pos (Complex.normSq_pos.mpr hw), first, second,
    silentAt, zero⟩

end Memory
end C19Born
end
