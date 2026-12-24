/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Lattice

/-! # The intrinsic-distance formula and lattice approximation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


/-- Equation (intrinsic-distance) for the given metric. The least upper
bound formulation includes both the bound and approximation from below. -/
def Intrinsic : Prop := ∀ x y : X,
  IsLUB {r : ℝ | ∃ f, h.Admissible d f ∧ r = f x - f y} (dist x y)

variable {f g : X → ℝ} {K : Set X}

theorem admissible_constant (c : ℝ) : h.Admissible d (fun _ => c) :=
  ⟨continuous_const,h.local_const _ _,(h.localGamma_constant d c).mono fun _ e =>
    e.trans_le zero_le_one⟩

theorem admissible_translate (hf : h.Admissible d f) (c : ℝ) :
    h.Admissible d (fun x => f x + c) := by
  refine ⟨hf.1.add continuous_const,?_,?_⟩
  · simpa using hf.2.1.linear (h.local_const univ c) 1 1
  rw [h.localGamma_add_const]
  exact hf.2.2

theorem admissible_negative (hf : h.Admissible d f) : h.Admissible d (fun x => -f x) :=
  (h.admissible_univ d).mp (h.admissible_neg d ((h.admissible_univ d).mpr hf))

theorem admissible_minimum (hf : h.Admissible d f) (hg : h.Admissible d g) :
    h.Admissible d (fun x => min (f x) (g x)) :=
  (h.admissible_univ d).mp (h.admissible_min d isOpen_univ
    ((h.admissible_univ d).mpr hf) ((h.admissible_univ d).mpr hg))

theorem admissible_maximum (hf : h.Admissible d f) (hg : h.Admissible d g) :
    h.Admissible d (fun x => max (f x) (g x)) :=
  (h.admissible_univ d).mp (h.admissible_max d isOpen_univ
    ((h.admissible_univ d).mpr hf) ((h.admissible_univ d).mpr hg))

theorem compact_minimum (k : IsCompact K) (c : Continuous f)
    (P : (X → ℝ) → Prop) (a : ∀ g, P g → h.Admissible d g)
    (b : ∀ g j, P g → P j → P (fun x => min (g x) (j x)))
    (e : ∃ g, P g) (m : ∀ x : X, ∃ g, P g ∧ g x < f x) :
    ∃ g, P g ∧ ∀ x ∈ K, g x < f x := by
  classical
  choose v p q using m
  let V := fun i => {x | v i x < f x}
  have o (i) : IsOpen (V i) := isOpen_lt (a _ (p i)).1 c
  obtain ⟨s,t⟩ := k.elim_finite_subcover V o
    (fun x _ => mem_iUnion.mpr ⟨x,q x⟩)
  have l (S : Finset X) : ∃ g, P g ∧ ∀ i ∈ S, ∀ x, g x ≤ v i x := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨g,hg⟩ := e
      exact ⟨g,hg,by simp⟩
    | @insert i T _ ih =>
      obtain ⟨g,hg,j⟩ := ih
      refine ⟨_,b _ _ (p i) hg,?_⟩
      intro r hr x
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact min_le_left _ _
      exact (min_le_right _ _).trans (j _ hr _)
  obtain ⟨g,hg,r⟩ := l s
  refine ⟨g,hg,fun x hx => ?_⟩
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (t hx)
  exact (r i hi x).trans_lt hy

theorem intrinsic_minorant (m : h.Intrinsic d) (k : IsCompact K)
    (l : LipschitzWith 1 f) (x : X) {ε : ℝ} (p : 0 < ε) :
    ∃ g, h.Admissible d g ∧ g x = f x ∧ ∀ y ∈ K, g y < f y + ε := by
  let P := fun g => h.Admissible d g ∧ g x = f x
  suffices q : ∀ y, ∃ g, P g ∧ g y < f y + ε by
    obtain ⟨g,⟨a,b⟩,t⟩ := h.compact_minimum d k (l.continuous.add continuous_const)
      P (fun _ j => j.1) (fun _ _ i j => ⟨h.admissible_minimum d i.1 j.1,
        by dsimp only; rw [i.2,j.2,min_self]⟩) ⟨_,h.admissible_constant d (f x),rfl⟩ q
    exact ⟨g,a,b,t⟩
  intro y
  have t := l.dist_le_mul x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at t
  have r : f x - f y - ε < dist x y := by linarith [le_abs_self (f x - f y)]
  obtain ⟨_,⟨g,hg,rfl⟩,j⟩ := (m x y).exists_between r
  exact ⟨_,⟨h.admissible_translate d hg (f x - g x),by ring⟩,by linarith⟩

end
end LiYau.FormData.IsDirichlet
