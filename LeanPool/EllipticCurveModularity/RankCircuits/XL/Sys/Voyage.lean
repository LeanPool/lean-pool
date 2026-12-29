/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Launch
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Shore
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Bay
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Frames
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Inertia
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Heel
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Lode.Fork

/-! # Voyage data from a launch and its prime sets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes}

/-- Settings fixed for one run of patching. -/
structure Voyage (b : Bay p) (goal : GRep p) (N : ℕ) where
  launch : Launch b.seed goal N
  adequate : b.anchor.bar.Adequate
  mild : b.anchor.bar.Mild
  /-- A packet fitting the seed of the bay. -/
  Z : b.packets
  source : Z.Fits b.seed
  /-- A packet fitting the goal representation. -/
  Y : b.packets
  target : Y.Fits goal
  /-- A finite set of primes containing `p`, outside which `N` has no factors and `Y` is unramified.
  -/
  S : Finset Primes
  mem : p ∈ S
  level (q) : q ∉ S → N.factorization q.val = 0
  good (q) : q ∉ S → Y.Ur q

lemma Launch.voyage {seed goal : GRep p} {N} (h : Launch seed goal N) :
    ∃ b : Bay p, b.seed = seed ∧ Nonempty (Voyage b goal N) := by
  obtain ⟨a,f⟩ := GRes.exists_anchor goal.bar h.three_le h.adequate.irred
  obtain ⟨Z,fz⟩ := f.packet seed h.same
  obtain ⟨Y,fy⟩ := f.packet goal rfl
  let b : Bay p := ⟨a,seed,fun g => by rw [f.tr,h.same]⟩
  have hs := (eventually_cofinite_ne p).and ((large_not_dvd h.level.ne').and h.good)
  have fin : Set.Finite {q : Primes | ¬(q ≠ p ∧ (¬q.val ∣ N) ∧ goal.Ur q)} := hs
  let S := fin.toFinset
  have ok q (nq : q ∉ S) : q ≠ p ∧ (¬q.val ∣ N) ∧ goal.Ur q := by
    simpa [S] using nq
  exact ⟨b, rfl, ⟨⟨h,f.adequate.mpr h.adequate,f.mild.mpr h.mild,Z,fz,Y,fy,S,
    by simp [S], fun q hq => Nat.factorization_eq_zero_of_not_dvd (ok q hq).2.1,
    fun q hq => (fy.ur q).mpr (ok q hq).2.2⟩⟩⟩

namespace Voyage

variable {b : Bay p} {goal N} (v : Voyage b goal N) {q : Primes}

open scoped Classical in
/-- The primes in `S`, other than `p`, at which the anchor representation is unramified. -/
def R := v.S.filter (fun q => q ≠ p ∧ b.anchor.bar.Ur q)

open scoped Classical in
lemma mem_R : q ∈ v.R ↔ q ∈ v.S ∧ q ≠ p ∧ b.anchor.bar.Ur q := Finset.mem_filter

open scoped Classical in
lemma laws (hq : q ≠ p) : LodeLaw (b.anchor.bar.here q) :=
  Inertia.laws b.anchor.three_le hq _

open scoped Classical in
lemma zone : Zone b.anchor v.S v.R where
  prime := v.launch.prime
  adequate := v.adequate
  mem := v.mem
  outside _ h := (v.good _ h).res
  sub _ h := (v.mem_R.mp h).1
  notMem h := (v.mem_R.mp h).2.1 rfl
  switch _ h := (v.mem_R.mp h).2.2
  fixed q hs hr qp hi := hr (v.mem_R.mpr ⟨hs,qp, (laws qp).scalar (v.mild q qp) hi⟩)

open scoped Classical in
open scoped Classical in
/-- The primes of `R` at which the packet `W` is ramified. -/
def sites (W : b.packets) := v.R.filter (fun q => ¬W.Ur q)

open scoped Classical in
/-- The primes of `R` at which the source packet `Z` is ramified. -/
abbrev sourceU := v.sites v.Z
open scoped Classical in
/-- The primes of `R` at which the target packet `Y` is ramified. -/
abbrev targetU := v.sites v.Y

open scoped Classical in
lemma sites_sub (W : b.packets) : v.sites W ⊆ v.R := Finset.filter_subset ..

open scoped Classical in
lemma endpt (W : b.packets) (h : W.Solid) :
    Endpt v.R W (v.sites W) where
  sub := v.sites_sub _
  st q hq := by
    obtain ⟨hr,nu⟩ := Finset.mem_filter.mp hq
    obtain ⟨-,qp,ru⟩ := v.mem_R.mp hr
    exact ((laws qp).endpoints (W.here q) (h.here q) (v.mild q qp) ru).resolve_left nu
  ur _ hr hn := by_contra fun nn => hn (Finset.mem_filter.mpr ⟨hr,nn⟩)
  solid _ := h

open scoped Classical in
lemma source_end : Endpt v.R v.Z v.sourceU :=
  v.endpt _ v.source.solid

open scoped Classical in
lemma target_end : Endpt v.R v.Y v.targetU :=
  v.endpt _ v.target.solid

open scoped Classical in
lemma source_finite (hp : p.val = 3) (qp : q ≠ p) : v.Z.FiniteAt q :=
  (v.source.finiteAt q).mpr (v.launch.finite hp q qp)

open scoped Classical in
lemma source_empty (hp : p.val = 3) : v.sourceU = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hr,nu⟩ := Finset.mem_filter.mp hq
  obtain ⟨-,qp,ru⟩ := v.mem_R.mp hr
  exact nu ((laws qp).solid_ur _ (v.source.solid.here q) ru (v.source_finite hp qp))

open scoped Classical in
/-- The primes of `S` other than `p` that do not lie in `R`. -/
def locked := v.S.filter (fun q => q ∉ v.R ∧ q ≠ p)

open scoped Classical in
lemma mem_locked : q ∈ v.locked ↔ q ∈ v.S ∧ q ∉ v.R ∧ q ≠ p := Finset.mem_filter

open scoped Classical in
lemma away (hq : q ∈ v.locked) : q ≠ p := (v.mem_locked.mp hq).2.2

open scoped Classical in
lemma nonscalar (hq : q ∈ v.locked) : ¬ b.anchor.bar.ScalarI q :=
  let h := v.mem_locked.mp hq
  v.zone.fixed _ h.1 h.2.1 h.2.2

open scoped Classical in
/-- At p=3, the tame slots among non-scalar residual-inertia primes. -/
def slots := v.locked.filter (fun q => p.val = 3 ∧ b.anchor.bar.Tame q)

open scoped Classical in
lemma mem_slots : q ∈ v.slots ↔ q ∈ v.locked ∧ p.val = 3 ∧ b.anchor.bar.Tame q :=
  Finset.mem_filter

open scoped Classical in
/-- Away level, before choosing Iwahoris. -/
def L : Level :=
  fun q => if q ∈ v.locked then pool q (if q ∈ v.slots then 1 else N.factorization q.val) else ⊤

open scoped Classical in
lemma slot_pool (hq : q ∈ v.slots) : v.L q = pool q 1 := by
  simp [L,hq,(v.mem_slots.mp hq).1]

open scoped Classical in
lemma outside (hq : q ∉ v.S) : v.L q = ⊤ := by simp [L,v.mem_locked,hq]

open scoped Classical in
lemma clear (hq : q ∈ v.R) : v.L q = ⊤ := by simp [L,v.mem_locked,hq]

open scoped Classical in
lemma stock : Stock v.L := by
  refine ⟨⟨fun q => ?_,v.S.finite_toSet.eventually_cofinite_notMem.mono (fun _ => v.outside)⟩,
    fun q => ?_⟩
  · unfold L; split
    · exact open_pool ..
    · exact isOpen_univ
  · unfold L; split
    · exact center_le_pool ..
    · exact le_top

open scoped Classical in
lemma shore : Shore p v.S v.R v.L :=
  ⟨v.mem,v.zone.sub,v.zone.notMem,v.stock,fun _ => v.clear,fun _ => v.outside⟩

open scoped Classical in
lemma slot_bound (hq : q ∈ v.slots) : N.factorization q.val ≤ 2 := by
  obtain ⟨locked,hp,tame⟩ := v.mem_slots.mp hq
  have qp := v.away locked
  exact v.launch.tame_bound hp q qp ((v.source.tame q).mp ((laws qp).tame _ tame))

open scoped Classical in
lemma st_bound (hq : q ∈ v.sourceU) : N.factorization q.val ≤ 1 := by
  rcases v.zone.prime with hp|hp
  · simp [v.source_empty hp] at hq
  have qp := v.shore.ne (v.source_end.sub hq)
  obtain ⟨s,ep,_⟩ := (v.source_end.st q hq).1
  exact v.launch.inv_bound hp q qp ((v.source.hasInv q).mp ((laws qp).two_inv _ ep))

open scoped Classical in
lemma free_bound (qp : q ≠ p) (nl : q ∉ v.locked) (nu : q ∉ v.sourceU) :
    N.factorization q.val = 0 := by
  by_cases hs : q ∈ v.S
  · have hr := by_contra fun nr => nl (v.mem_locked.mpr ⟨hs,nr,qp⟩)
    exact v.launch.good_bound q qp ((v.source.ur q).mp (v.source_end.ur q hr nu))
  exact v.level q hs

open scoped Classical in
lemma heel_fixed {X : Type*} [MulAction GA X] {x : X} (c : Centered x) {e : ℕ}
    (hx : Fixed (Level.gamma0 (N * p.val ^ e)) x) :
    Fixed (blank p (rim v.sourceU v.L)) (heel v.slots • x) := by
  apply fixed_blank.mpr
  intro q qp
  have fx := hx q
  rw [gamma0_ne qp _ _ v.launch.level] at fx
  by_cases locked : q ∈ v.locked
  · have nu : q ∉ v.sourceU := fun hu => (v.mem_locked.mp locked).2.1 (v.source_end.sub hu)
    rw [rim_out nu]
    by_cases slot : q ∈ v.slots
    · rw [v.slot_pool slot]
      exact heel_shift slot c (fx.mono (flag_anti _ (v.slot_bound slot)))
    rw [L, ite_eq_left locked, ite_eq_right slot]
    exact heel_same slot (flag_to_pool c fx)
  have ns : q ∉ v.slots := fun slot => locked (v.mem_slots.mp slot).1
  refine heel_same ns ?_
  by_cases u : q ∈ v.sourceU
  · rw [rim_in u]
    exact fx.mono (flag_anti _ (v.st_bound u))
  · rw [v.free_bound qp locked u, flag_zero] at fx
    exact fx.mono le_top

end Voyage
end OAI.NumberTheory.RankCircuits.XL.Sys
