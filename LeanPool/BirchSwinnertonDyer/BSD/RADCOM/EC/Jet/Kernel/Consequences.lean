/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Bpf
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Kernel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.DivLES

/-! # Consequences of `DivLES` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Kernel

open CategoryTheory Space

variable {A : Type} [CommRing A] {X Y : Space A} {I : Type} {u : I → X.Fn}

variable {s : Finset I} {p : I → ℕ} {i : I}

/-- Vanishing on all test points of simultaneous cuts suffices to express
a section through the cutting sections. -/
theorem Cuts.decompose [X.Admissible] (hc : Cuts u s p)
    {L : I → Line X} {M : Line X}
    (hu : ∀ j ∈ s, u j ∈ (L j).sects)
    (hac : ∀ t ⊆ s, (M - ∑ j ∈ t, L j).Acyclic)
    {x : X.Fn} (hx : x ∈ M.sects)
    (hz : ∀ ⦃R⦄ (P : X R), (∀ j ∈ s, u j P = 0) → x P = 0) :
    ∃ g : I → X.Fn, (∀ j ∈ s, g j ∈ (M - L j).sects) ∧ x = ∑ j ∈ s, u j * g j := by
  classical
  induction s using Finset.strongInductionOn generalizing X with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · refine ⟨fun _ => 0, by simp, ?_⟩
      rw [Finset.sum_empty]
      ext R P
      exact hz P (by simp)
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image p hne
    let t := s.erase i
    have ht : t ⊂ s := Finset.erase_ssubset hi
    have hit : i ∉ t := Finset.notMem_erase _ _
    have hv := hu i hi
    have hci := hc.first hi hmin
    let f := ((L i).V hv).ι
    have cut (q : Finset I) (hqt : q ⊆ t) :=
      DivLES.cut hv hci (hac q (hqt.trans ht.1)) (by
        have := hac (insert i q) (Finset.insert_subset hi (hqt.trans ht.1))
        rw [Finset.sum_insert (fun h => hit (hqt h)), add_comm, ← sub_sub] at this
        exact this)
    have := (cut ∅ (by simp)).1
    have hac' (q : Finset I) (hqt : q ⊆ t) :
        (M.pull f - ∑ j ∈ q, (L j).pull f).Acyclic := by
      have he : (∑ j ∈ q, L j).pull f = ∑ j ∈ q, (L j).pull f :=
        map_sum (Line.pullAdd f) _ _
      rw [← he]
      exact (cut q hqt).2.1
    obtain ⟨g', hg', e'⟩ := ih t ht (hc.after hi hmin hv) (L := fun j => (L j).pull f)
      (fun j hj => Line.comap_mem _ f (hu j (ht.1 hj))) hac' (M.comap_mem f hx) (by
        intro R P hP
        apply hz (f P)
        intro j hj
        by_cases e : j = i
        · subst j; exact P.property
        exact hP j (Finset.mem_erase.mpr ⟨e,hj⟩))
    have lift (j : I) (hj : j ∈ t) :
        ∃ z ∈ (M - L j).sects, f.comap z = g' j := by
      have h := (cut {j} (by simpa)).2.2
      rw [Finset.sum_singleton] at h
      exact h (g' j) (hg' j hj)
    choose! g hg e using lift
    have hx' : x - ∑ j ∈ t, u j * g j ∈ M.sects := by
      refine sub_mem hx (sum_mem fun j hj => ?_)
      simpa using Line.mul_mem (hu _ (ht.1 hj)) (hg j hj)
    obtain ⟨a,ha,ea⟩ := DivLES.div hv hci hx' (by
      change f.comap _ = _
      rw [map_sub, sub_eq_zero, e', map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, e j hj])
    rw [← Finset.insert_erase hi]
    simp only [Finset.forall_mem_insert]
    refine ⟨Function.update g i a, ⟨by simpa, ?_⟩, ?_⟩
    · intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      exact hg j hj
    · rw [Finset.sum_insert hit, Function.update_self]
      refine (sub_eq_iff_eq_add.mp ea).trans (congrArg _ (Finset.sum_congr rfl ?_))
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

variable {L M N : Line X}

/-- Strict line invariance implies section invariance. -/
def Fixes (r : X ⟶ X) : Prop :=
  ∀ ⦃L : Line X⦄, L.pull r = L → ∀ ⦃x⦄, x ∈ L.sects → r.comap x = x

theorem Fixes.two {f : Y ⟶ X} {g : X ⟶ Y}
    (h : Fixes (g ≫ f)) (hL : L.pull (g ≫ f) = L) {x} (hx : x ∈ L.sects) :
    g.comap (f.comap x) = x := h hL hx

variable [Y.Admissible]

theorem Cuts.decompose_via (hc : Cuts u s p)
    (f : Y ⟶ X) (g : X ⟶ Y) (fg : f ≫ g = 𝟙 Y)
    (hfix : Fixes (g ≫ f)) {L : I → Line X}
    (hM : M.pull (g ≫ f) = M) (hL : ∀ j ∈ s, (L j).pull (g ≫ f) = L j)
    (hu : ∀ j ∈ s, u j ∈ (L j).sects)
    (hac : ∀ t ⊆ s, ((M - ∑ j ∈ t, L j).pull f).Acyclic)
    {x : X.Fn} (hx : x ∈ M.sects)
    (hz : ∀ ⦃R⦄ (P : X R), (∀ j ∈ s, u j P = 0) → x P = 0) :
    ∃ z : I → X.Fn, (∀ j ∈ s, z j ∈ (M - L j).sects) ∧ x = ∑ j ∈ s, u j * z j := by
  have hc' := hc.retract f g fg (fun j hj => hfix (hL j hj) (hu j hj))
  have hac' : ∀ t ⊆ s, (M.pull f - ∑ j ∈ t, (L j).pull f).Acyclic := by
    intro t ht
    have he : (∑ j ∈ t, L j).pull f = ∑ j ∈ t, (L j).pull f :=
      map_sum (Line.pullAdd f) _ _
    rw [← he]
    exact hac t ht
  obtain ⟨z,hz',e⟩ := hc'.decompose (L := fun j => (L j).pull f)
    (fun j hj => Line.comap_mem _ f (hu j hj)) hac' (M.comap_mem f hx) (fun _ P => hz (f P))
  refine ⟨fun j => g.comap (z j), fun j hj => comap_back (hL j hj) hM (hz' j hj), ?_⟩
  rw [← hfix.two hM hx, e, map_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [map_mul, hfix.two (hL j hj) (hu j hj)]

theorem bpf_via (f : Y ⟶ X) (g : X ⟶ Y) (hfix : Fixes (g ≫ f))
    (hL : L.pull (g ≫ f) = L) (hM : M.pull (g ≫ f) = M) (hN : N.pull (g ≫ f) = N)
    (hac : ((N - L - M).pull f).Acyclic)
    {u v x : X.Fn} (hu : u ∈ L.sects) (hv : v ∈ M.sects)
    (hb : Bpf u v) (hx : x ∈ N.sects) :
    ∃ a ∈ (N-L).sects, ∃ b ∈ (N-M).sects, x = u*a + v*b := by
  obtain ⟨a,ha,b,hb,e⟩ := DivLES.bpf (N := N.pull f)
    (L.comap_mem f hu) (M.comap_mem f hv) (fun _ P => hb (f P)) hac (N.comap_mem f hx)
  refine ⟨_, comap_back hL hN ha, _, comap_back hM hN hb, ?_⟩
  rw [← hfix.two hN hx, e, map_add, map_mul, map_mul, hfix.two hL hu, hfix.two hM hv]

end OAI.NumberTheory.BSD.RADCOM.AG.Kernel
