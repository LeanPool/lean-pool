/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.AdmissibleLimit

/-! # Local energy constraint by touching minorants -/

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

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}
variable {v : ℕ → X → ℝ} {w : X → ℝ} {B : ℝ}

theorem admissible_cover (l : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧
    h.AdmissibleOn d V w) : h.AdmissibleOn d U w := by
  refine ⟨?_,?_,patch_ae fun x hx => ?_⟩
  · intro x hx
    obtain ⟨V,oV,m,t⟩ := l x hx
    exact (t.1.continuousAt (oV.mem_nhds m)).continuousWithinAt
  · intro x hx
    obtain ⟨V,_,m,t⟩ := l x hx
    exact t.2.1 x m
  · obtain ⟨V,oV,m,t⟩ := l x hx
    exact ⟨V,oV,m,t.2.2⟩

/-- On a compact neighborhood, form finite maxima of touching minorants. -/
theorem admissible_envelope {K : Set X} (k : IsCompact K) (o : IsOpen U) (s : U ⊆ K)
    (c : ContinuousOn w K)
    (m : ∀ x ∈ K, ∃ g, ContinuousOn g K ∧ h.AdmissibleOn d U g ∧
      (∀ y ∈ K, g y ≤ w y) ∧ g x = w x) : h.AdmissibleOn d U w := by
  classical
  rcases K.eq_empty_or_nonempty with e|ne
  · subst K
    have := eq_empty_of_subset_empty s
    subst U
    exact ⟨continuousOn_empty _,fun x hx => hx.elim,by simp⟩
  choose v a b j r using fun x : K => m x x.property
  obtain ⟨x₀,h₀⟩ := ne
  obtain ⟨C,B⟩ := k.exists_bound_of_continuousOn c
  obtain ⟨ε,εanti,he,t⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have p (n : ℕ) : ∃ g, h.AdmissibleOn d U g ∧
      ∀ x ∈ K, w x - ε n < g x ∧ g x ≤ w x := by
    let V := fun i : K => interior {x | x ∈ K → w x - ε n < v i x}
    obtain ⟨S,hS⟩ := k.elim_finite_subcover V (fun _ => isOpen_interior) (by
      intro x hx
      let i : K := ⟨x,hx⟩
      refine mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
      apply eventually_nhdsWithin_iff.mp
      exact ((c x hx).sub continuousWithinAt_const).eventually_lt (a i x hx)
        (by rw [show v i x = w x from r i]; exact sub_lt_self (w x) (he n)))
    have l (T : Finset K) : ∃ g, h.AdmissibleOn d U g ∧ (∀ x ∈ K, g x ≤ w x) ∧
        ∀ i ∈ T, ∀ x, v i x ≤ g x := by
      induction T using Finset.induction_on with
      | empty => exact ⟨_,b ⟨x₀,h₀⟩,j _,by simp⟩
      | @insert i T _ ih =>
        obtain ⟨g,hg,y,z⟩ := ih
        refine ⟨_,h.admissible_max d o (b i) hg,fun x hx => max_le (j i x hx) (y x hx),?_⟩
        intro u hu x
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact le_max_left _ _
        exact (z _ hu x).trans (le_max_right _ _)
    obtain ⟨g,hg,y,z⟩ := l S
    refine ⟨g,hg,fun x hx => ⟨?_,y x hx⟩⟩
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hS hx)
    exact lt_of_lt_of_le ((show x ∈ K → w x - ε n < v i x from interior_subset hy) hx) (z i hi x)
  choose g a' b' using p
  have t' := tendsto_nhds_of_tendsto_nhdsWithin t
  refine h.admissible_limit d o ((measure_mono s).trans_lt k.measure_lt_top |>.ne)
    a' (M:=|C| + ε 0) (by have := he 0; positivity) ?_ ?_ (c.mono s)
  · intro n x hx
    have y := abs_le.mp (show |w x| ≤ C from B x (s hx))
    have z := b' n x (s hx)
    have radiusBound : ε n ≤ ε 0 := εanti.antitone (Nat.zero_le n)
    exact abs_le.mpr ⟨by linarith [le_abs_self C, radiusBound], by linarith [le_abs_self C, he 0]⟩
  intro x hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x:=w x)).sub t') tendsto_const_nhds
    (fun n => (b' n x (s hx)).1.le) (fun n => (b' n x (s hx)).2)

end
end LiYau.FormData.IsDirichlet
