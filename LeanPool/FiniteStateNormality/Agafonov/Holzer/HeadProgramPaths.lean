/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgram
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LemmaTwelveSchedule

/-!
# Head Program Paths
-/

@[expose] public section

namespace Agafonov.Holzer

open Relation

/-- Map a finite path along a map that preserves every edge
(Holzer, Theorem 6). -/
theorem headPath_map {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ x y, R x y → S (f x) (f y))
    {x y : X} (h : ReflTransGen R x y) :
    ReflTransGen S (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | tail _ hy ih => exact ih.tail (hf _ _ hy)

/-- Transport a finite path along an equivalence of configurations. -/
theorem headPath_equiv {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (e : X ≃ Y) (he : ∀ x y, R x y ↔ S (e x) (e y))
    (x y : X) :
    ReflTransGen R x y ↔ ReflTransGen S (e x) (e y) := by
  constructor
  · exact headPath_map e (fun a b h => (he a b).mp h)
  · intro h
    have hb (a b : Y) (hs : S a b) : R (e.symm a) (e.symm b) := by
      apply (he (e.symm a) (e.symm b)).mpr
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hs
    have hr := headPath_map e.symm hb h
    rw [e.symm_apply_apply, e.symm_apply_apply] at hr
    exact hr

/-- A blocked starting point has only the reflexive path. -/
theorem headPath_blocked {X : Type} {R : X → X → Prop} {x y : X}
    (hb : ∀ z, ¬ R x z) (h : ReflTransGen R x y) : x = y := by
  rcases h.cases_head with he | ⟨z, hz, _⟩
  · exact he
  · exact (hb z hz).elim

/-- A stationary move preserves all positions. -/
theorem headMotion_stay {k : ℕ} (w : List Bool)
    (u v : HeadPos k w.length) :
    HeadMotionRel w (bpStay k) u v ↔ v = u := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    have he := h.2 i
    simp only [bpStay, HolzerOffset, add_zero, Int.ofNat_eq_natCast] at he
    omega
  · rintro rfl
    constructor
    · intro i
      exact ⟨fun _ => by simp [bpStay], fun _ => by simp [bpStay]⟩
    · intro i
      simp [bpStay, HolzerOffset]

/-- The bounded signed displacement in BpStep already implies
the exact marker legality predicate of HeadMotionRel. -/
theorem headBpStep_iff {σ : Type} {k : ℕ} (w : List Bool)
    (δ : BpTable σ k) (s t : σ) (u v : HeadPos k w.length) :
    BpStep w δ (s,u) (t,v) ↔
      ∃ m, (t,m) ∈ δ s (fun i => HolzerRead w (u i)) ∧
        HeadMotionRel w m u v := by
  constructor
  · rintro ⟨m, hm, hp⟩
    exact ⟨m, hm, bp_motion_legal w u v m hp, hp⟩
  · rintro ⟨m, hm, hp⟩
    exact ⟨m, hm, hp.2⟩

/-- The uniform instruction is independent of absolute time. -/
theorem headUniform_step {k q : ℕ} (H : HolzerMachine Bool k q)
    (w : List Bool) (t : ℕ) (x y : HolzerConfig k q w.length) :
    HolzerStep (HolzerUniformExecution H) w t x y ↔
      HeadLocal H.instruction w x y := by
  constructor
  · rintro ⟨a, δ, hδ, ha⟩
    change some H.instruction = some δ at hδ
    have he := Option.some.inj hδ
    subst δ
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, H.instruction, rfl, ha⟩

/-- The time-indexed uniform run and finite path semantics agree. -/
theorem headUniformPath_holds : HeadUniformPathStatement := by
  intro k q H w z
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing z with
    | zero =>
        change z = HolzerInitial H.start at ht
        subst z
        exact .refl
    | succ t ih =>
        obtain ⟨y, hy, hs⟩ := ht
        exact (ih y hy).tail ((headUniform_step H w t y z).mp hs)
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail y z _ hs ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t + 1, y, ht, (headUniform_step H w t y z).mpr hs⟩

/-- A correct Bool-returning compilation accepts precisely at
the blocked true return (Holzer, Theorem 6). -/
theorem headCompiledAccept_holds : HeadCompiledAcceptStatement := by
  intro k p C hC w
  obtain ⟨_, hx, _, hsem⟩ := hC
  let H := headAcceptMachine C
  change HolzerUniformAccepts H w ↔ _
  constructor
  · rintro ⟨t, z, ⟨hr, _⟩, hf⟩
    have hs : z.state = C.exit true := Finset.mem_singleton.mp hf
    have he : z = (⟨C.exit true,z.pos⟩ : HolzerConfig k C.states w.length) := by
      cases z
      cases hs
      rfl
    have hp := (headUniformPath_holds k C.states H w z).mp ⟨t, hr⟩
    change ReflTransGen (HeadLocal C.instr w)
      (⟨C.entry,headOrigin k w.length⟩ : HolzerConfig k C.states w.length) z at hp
    rw [he] at hp
    exact ⟨z.pos, (hsem w (headOrigin k w.length) z.pos true).mp hp⟩
  · rintro ⟨v, hv⟩
    let z : HolzerConfig k C.states w.length := ⟨C.exit true,v⟩
    have hp : ReflTransGen (HeadLocal H.instruction w) (HolzerInitial H.start) z :=
      (hsem w (headOrigin k w.length) v true).mpr hv
    obtain ⟨t, ht⟩ := (headUniformPath_holds k C.states H w z).mpr hp
    refine ⟨t, z, ⟨ht, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨a, ha⟩ := (headUniform_step H w t z y).mp hy
      have hm := ha.1.1
      change a ∈ C.instr (C.exit true) (fun i => HolzerRead w (v i)) at hm
      rw [hx true] at hm
      exact (Finset.notMem_empty _ hm).elim
    · change C.exit true ∈ ({C.exit true} : Finset (Fin C.states))
      exact Finset.mem_singleton_self _


end Agafonov.Holzer
