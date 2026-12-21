/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Frame

/-! # Iterating the uniform gain through all derivative orders -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)

local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable [Fintype ι] {X : ι → Fields E} {T : Fields E}
  {W : Set (ℝ → 𝓓_{K}(E, ℝ))} {u : ℝ → 𝓓_{K}(E, ℝ)}

inductive Derived (W : Set (ℝ → 𝓓_{K}(E, ℝ))) : (ℝ → 𝓓_{K}(E, ℝ)) → Prop
  | zero : Derived W 0
  | field {u : ℝ → 𝓓_{K}(E, ℝ)} (m : u ∈ W) (Z : Fields E) : Derived W (act Z u)
  | add {u v : ℝ → 𝓓_{K}(E, ℝ)} (h : Derived W u) (k : Derived W v) : Derived W (u+v)

def nextSpace (W : Set (ℝ → 𝓓_{K}(E, ℝ))) : Set (ℝ → 𝓓_{K}(E, ℝ)) := {u | Derived W u}

def Scalable (W : Set (ℝ → 𝓓_{K}(E, ℝ))) := ∀ u ∈ W, Subelliptic.lower u ∈ W

omit [Fintype ι] in
theorem Scalable.next (a : Scalable W) : Scalable (nextSpace W) := by
  intro u m
  change Derived W u at m
  change Derived W _
  induction m with
  | zero =>
    rw [show Subelliptic.lower (0 : F) = 0 by funext r; simp [Subelliptic.lower]]
    exact .zero
  | @field u j Z =>
    have t : Subelliptic.lower (act Z u) = act Z (Subelliptic.lower u) :=
      by ext r x; simp [Subelliptic.lower,act]
    rw [t]
    exact .field (a _ j) _
  | @add u v _ _ h k =>
    rw [show Subelliptic.lower (u+v) = Subelliptic.lower u + Subelliptic.lower v
      by funext r; simp [Subelliptic.lower,smul_add]]
    exact .add h k

omit [Fintype ι] in
theorem Stable.next (d : Stable W) (a : Scalable W) : Stable (nextSpace W) := by
  intro u m Y
  change Derived W u at m
  change Derived W _
  induction m with
  | zero =>
    rw [show Subelliptic.lower (act Y (0 : F)) = 0 by funext r; simp [Subelliptic.lower,act]]
    exact .zero
  | @field u j Z =>
    have t : Subelliptic.lower (act Y (act Z u)) =
        act (commutator Y Z) (Subelliptic.lower u) + act Z (Subelliptic.lower (act Y u)) := by
      funext r
      simp only [Subelliptic.lower,act,Pi.add_apply,commutator,Subelliptic.comm,
        map_smul,smul_sub,sub_add_cancel]
    rw [t]
    exact .add (.field (a _ j) _) (.field (d _ j Y) _)
  | @add u v _ _ h k =>
    rw [show Subelliptic.lower (act Y (u+v)) = Subelliptic.lower (act Y u) + Subelliptic.lower
      (act Y v) by
      funext r; simp [Subelliptic.lower,act,smul_add]]
    exact .add h k

theorem Derived.sum {v : ι → (ℝ → 𝓓_{K}(E, ℝ))} (h : ∀ i, Derived W (v i)) :
    Derived W (fun r => ∑ i, v i r) := by
  classical
  suffices ∀ S : Finset ι, Derived W (fun r => ∑ i ∈ S, v i r) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i S j k =>
    simp_rw [Finset.sum_insert j]
    exact .add (h i) k


theorem Resolves.next (p : Resolves T X W) : Resolves T X (nextSpace W) := by
  intro u m
  change Derived W u at m
  induction m with
  | zero =>
    exact ⟨0,Derived.zero,fun _ => 0,fun _ => Derived.zero,by simp [Equation]⟩
  | @field u j Z =>
    obtain ⟨v,k,h,b,q⟩ := p u j
    refine ⟨_,Derived.add (.add (.field k Z) (.field j (commutator T Z)))
      (.sum fun i => Derived.add (.field j (commutator (commutator Z (X i)) (X i)))
        (.field (b i) (commutator Z (X i)))),_,fun i => Derived.add
          (.add (.field j (commutator Z (X i))) (.field j (commutator Z (X i))))
          (.field (b i) Z),?_⟩
    exact fun r => (q r).derive (Z.val r)
  | @add u v _ _ a b =>
    obtain ⟨g,i,h,k,l⟩ := a
    obtain ⟨g',i',h',k',l'⟩ := b
    refine ⟨g+g',Derived.add i i',fun j => h j+h' j,fun j => Derived.add (k j) (k' j),?_⟩
    intro r
    have d := l r
    have e := l' r
    unfold Equation at d e ⊢
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
    rw [sub_eq_iff_eq_add.mp d,sub_eq_iff_eq_add.mp e]
    abel


def tower (W : Set (ℝ → 𝓓_{K}(E, ℝ))) : ℕ → Set (ℝ → 𝓓_{K}(E, ℝ))
  | 0 => W
  | n+1 => nextSpace (tower W n)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]

theorem iterate_gain (b : Rank T X K) (l : Scalable W) (d : Stable W)
    (p : Resolves T X W) (a : Order ν 0 W) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Order ν (n * (1-ε)) (tower W n) := by
  obtain ⟨ε,r,t,h⟩ := b.gain ν
  refine ⟨ε,r,t,?_⟩
  suffices ∀ n : ℕ, Scalable (tower W n) ∧ Stable (tower W n) ∧ Resolves T X (tower W n) ∧
      Order ν (n * (1-ε)) (tower W n) from fun n => (this n).2.2.2
  intro n
  induction n with
  | zero => simpa [tower] using And.intro l (And.intro d (And.intro p a))
  | succ n ih =>
    obtain ⟨v,k,m,o⟩ := ih
    rw [tower]
    refine ⟨v.next,k.next v,m.next,?_⟩
    intro g i
    change Derived (tower W n) g at i
    induction i with
    | zero =>
      unfold Growth
      simp only [Pi.zero_apply,size_zero]
      exact Rate.zero _
    | @field u j Z =>
      exact (h _ k m _ o Z u j).mono (by push_cast; linarith)
    | add _ _ u w => exact u.add w
end
end LiYau.Varying
