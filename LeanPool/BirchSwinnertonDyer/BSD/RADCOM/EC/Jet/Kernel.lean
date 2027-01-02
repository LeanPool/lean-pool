/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Bpf
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs

/-!
# Kernels of jets

Cartier cutting and lifting relative to walls that are already killed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Kernel

open CategoryTheory Space

/-- Cohomological inputs. -/
class DivLES : Prop where
  /-- Division by a Cartier section if vanishing everywhere on its locus. -/
  div {A : Type} [CommRing A] {X : Space A} [X.Admissible] {L M : Line X} {u x : X.Fn}
    (hu : u ∈ L.sects) (h : X.Cartier u) (hx : x ∈ M.sects)
    (hz : (L.V hu).ι.comap x = 0) :
    ∃ y ∈ (M-L).sects, x = u * y
  /-- Restriction surjectivity, acyclicity. -/
  cut {A : Type} [CommRing A] {X : Space A} [X.Admissible] {L M : Line X} {u : X.Fn}
    (hu : u ∈ L.sects) (h : X.Cartier u) (hac : M.Acyclic) (hac' : (M-L).Acyclic) :
    (L.V hu).space.Admissible ∧ (M.pull (L.V hu).ι).Acyclic ∧
    ∀ y ∈ (M.pull (L.V hu).ι).sects, ∃ z ∈ M.sects, (L.V hu).ι.comap z = y
  /-- Koszul sequence. -/
  bpf {A : Type} [CommRing A] {X : Space A} [X.Admissible]
    {L M N : Line X} {u v x : X.Fn}
    (hu : u ∈ L.sects) (hv : v ∈ M.sects) (h : Bpf u v)
    (hac : (N-L-M).Acyclic) (hx : x ∈ N.sects) :
    ∃ a ∈ (N-L).sects, ∃ b ∈ (N-M).sects, x = u*a + v*b

variable {A : Type} [CommRing A] {X Y : Space A} {I : Type} {u : I → X.Fn}

/-- Cartier lifting relative to already killed walls. -/
def CanCut (u : I → X.Fn) (t : Finset I) (i : I) : Prop :=
  ∀ ⦃R : LR A⦄ (x : X R), (∀ j ∈ t, u j x = 0) →
    ∃ (S : LR A) (y : X S) (f : S →ₐ[A] R),
      IsLocalHom f ∧ X.mapOne f y = x ∧ (∀ j ∈ t, u j y = 0) ∧ IsRegular (u i y)

/-- Cartier cutting in any order of equal-priority indices, increasing priority. -/
def Cuts (u : I → X.Fn) (s : Finset I) (p : I → ℕ := fun _ => 0) : Prop :=
  ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → (∀ j ∈ t, p j ≤ p i) →
    (∀ j ∈ s, p j < p i → j ∈ t) → CanCut u t i

variable {s : Finset I} {p : I → ℕ} {i : I}

theorem CanCut.cartier (h : CanCut u ∅ i) : X.Cartier (u i) := by
  intro R x
  obtain ⟨S,y,f,hf,e,-,hr⟩ := h x (by simp)
  exact ⟨S,y,f,hf,e,hr⟩

theorem CanCut.of_unit (h : ∀ ⦃R : LR A⦄ (x : X R), (∀ j ∈ s, u j x = 0) → IsUnit (u i x)) :
    CanCut u s i :=
  fun R x hx => ⟨R, x, .id .., ⟨fun _ => id⟩, mapOne_id _, hx, (h x hx).isRegular⟩

theorem Cuts.first (hc : Cuts u s p) (hi : i ∈ s) (hmin : ∀ j ∈ s, p i ≤ p j) :
    X.Cartier (u i) :=
  (hc i hi ∅ (by simp) (by simp) (by simp)
    (fun j hj h => (h.not_ge (hmin j hj)).elim)).cartier

theorem Cuts.after [DecidableEq I] (hc : Cuts u s p) (hi : i ∈ s) (hmin : ∀ j ∈ s, p i ≤ p j)
    {L : Line X} (hu : u i ∈ L.sects) :
    Cuts (fun j => (L.V hu).ι.comap (u j)) (s.erase i) p := by
  intro j hj t ht hjt he hg R x hx
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have hjc : CanCut u (insert i t) j := by
    apply hc j hj
    · exact Finset.insert_subset hi (ht.trans (Finset.erase_subset ..))
    · simp [hne,hjt]
    · exact (Finset.forall_mem_insert _ _ _).mpr ⟨hmin _ hj, he⟩
    · intro k hk hk'
      by_cases e : k = i
      · simp [e]
      exact Finset.mem_insert_of_mem (hg k (Finset.mem_erase.mpr ⟨e,hk⟩) hk')
  obtain ⟨S,y,f,hf,e,hy,hr⟩ := hjc x.val ((Finset.forall_mem_insert _ _ _).mpr ⟨x.property,hx⟩)
  obtain ⟨hi',ht'⟩ := (Finset.forall_mem_insert _ _ _).mp hy
  exact ⟨S,⟨y,hi'⟩,f,hf,Subtype.ext e,ht',hr⟩

/-- Transfer cutting to a retract, when equations come from there. -/
theorem Cuts.retract (hc : Cuts u s p) (f : Y ⟶ X) (g : X ⟶ Y) (hf : f ≫ g = 𝟙 Y)
    (hu : ∀ j ∈ s, (g ≫ f).comap (u j) = u j) :
    Cuts (fun j => f.comap (u j)) s p := by
  intro i hi t ht hit he hg R y hy
  obtain ⟨S,x,k,hk,e,hx,hr⟩ := hc i hi t ht hit he hg (f y) hy
  have hu' (j) (hj : j ∈ s) :
      f.comap (u j) (g x) = u j x := congrArg (fun v : X.Fn => v x) (hu j hj)
  refine ⟨S,g x,k,hk, ?_, fun j hj => (hu' j (ht hj)).trans (hx j hj), ?_⟩
  · rw [← Hom.natural_one, e, ← comp_apply, hf, id_apply]
  · change IsRegular (f.comap (u i) (g x))
    rwa [hu' i hi]

/-! ## Passage to retract -/

variable {L M N : Line X}

theorem comap_back {f : Y ⟶ X} {g : X ⟶ Y} (hL : L.pull (g ≫ f) = L)
    (hM : M.pull (g ≫ f) = M)
    {y} (hy : y ∈ (M.pull f - L.pull f).sects) :
    g.comap y ∈ (M-L).sects := by
  have h : g.comap y ∈ (M.pull (g ≫ f) - L.pull (g ≫ f)).sects :=
    Line.comap_mem _ g hy
  rwa [hM,hL] at h

end OAI.NumberTheory.BSD.RADCOM.AG.Kernel
