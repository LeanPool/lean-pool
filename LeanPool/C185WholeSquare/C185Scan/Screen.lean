/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.LocalLaw

/-! The literal two-sided collar inequality. The one untested separating
edge is not mistaken for an observed zero. -/

@[expose] public section

noncomputable section
open C185Square MeasureTheory Set
namespace C185Scan

theorem nested_pad_match {n L K : ℕ} (u : Cell L) (A a : ℕ)
    (H : a + K ≤ n) (ha : a ≤ A) {w : Cell n} (hw : w = padAt A u) :
    slice a H w = padAt (A-a) u := by rw [hw,slice_padAt _ _ _ ha]

theorem padded_eq_of_inner_and_ends {n L : ℕ} (u : Cell L) {k : ℕ}
    (hn : n = k + 2) {A : ℕ} (hA : 1 ≤ A) (hB : A + L ≤ n - 1)
    (w : Cell n) (inner : slice 1 (show 1 + k ≤ n by omega) w = padAt (A - 1) u)
    (l : w ⟨0, by omega⟩ = 0) (r : w ⟨n - 1, by omega⟩ = 0) :
    w = padAt A u := by
  funext j
  by_cases h0 : j.val = 0
  · have e : j = ⟨0,by omega⟩ := Fin.ext h0
    rw [e,l,padAt_outside _ _ (Or.inl (by omega))]
  · by_cases h1 : j.val = n-1
    · have e : j = ⟨n-1,by omega⟩ := Fin.ext h1
      rw [e,r,padAt_outside _ _ (Or.inr hB)]
    · let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
      have hv : eSlice 1 (show 1+k ≤ n by omega) i = j := Fin.ext (by
        dsimp [i,eSlice]; omega)
      have h := congrFun inner i
      change w (eSlice 1 (show 1+k ≤ n by omega) i) = padAt (A-1) u i at h
      rw [hv] at h
      have ht := congrFun (slice_padAt 1 A (show 1+k ≤ n by omega) hA u) i
      change padAt A u (eSlice 1 (show 1+k ≤ n by omega) i) = padAt (A-1) u i at ht
      rw [hv] at ht
      exact h.trans ht.symm

/-- Probability of losing a radius-(k+1) observation upon adding a zero on
either side is at most twice the active-edge rate times the exact radius-k
cylinder probability. All three measures are on the literal iid path. -/
theorem collar_gap {L : ℕ} (u : Cell L) (k : ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    collaredMass u (k+1) (k+1) μ s - collaredMass u (k+2) (k+2) μ s
      ≤ 2*(oneBlock 1 μ).real (active s) * collaredMass u k k μ s := by
  let n := (k+2)+L+(k+2)
  let m := (k+1)+L+(k+1)
  let b := k+L+k
  have hm : 1+m ≤ n := by dsimp [m,n]; omega
  have hb : 2+b ≤ n := by dsimp [b,n]; omega
  have hz : 1 ≤ n := by dsimp [n]; omega
  let W : Set (Fin (n+1) → ℝ) := (cell n s) ⁻¹' {pad (k+2) (k+2) u}
  let V : Set (Fin (n+1) → ℝ) := {x | slice 1 hm (cell n s x) = pad (k+1) (k+1) u}
  let U : Set (Fin (n+1) → ℝ) := {x | slice 2 hb (cell n s x) = pad k k u}
  let edgeL : Fin 2 ↪ Fin (n+1) := vSlice 0 (show 0+1 ≤ n by omega)
  let edgeR : Fin 2 ↪ Fin (n+1) := vSlice (n-1) (show n-1+1 ≤ n by omega)
  let Y (e : Fin 2 ↪ Fin (n+1)) : Set (Fin (n+1) → ℝ) :=
    {x | (fun j => x (e j)) ∈ active s} ∩ U
  have hWV : W ⊆ V := by
    intro x hx
    have hh := nested_pad_match u (k+2) 1 hm (by omega) (w := cell n s x) hx
    exact hh
  have hVU : V ⊆ U := by
    intro x hx
    have his : 1+b ≤ m := by dsimp [m,b]; omega
    have he := nested_pad_match u (k+1) 1 his (by omega)
      (w := slice 1 hm (cell n s x)) hx
    change slice 2 hb (cell n s x) = pad k k u
    have eqq : slice 1 his (slice 1 hm (cell n s x)) = slice 2 hb (cell n s x) := by
      funext j; unfold slice; congr 1; apply Fin.ext; simp [eSlice]; omega
    rw [eqq] at he
    exact he
  have hsub : V \ W ⊆ Y edgeL ∪ Y edgeR := by
    intro x hx
    have hU : x ∈ U := hVU hx.1
    by_cases hl : cell n s x ⟨0,by omega⟩ = 0
    · by_cases hr : cell n s x ⟨n-1,by omega⟩ = 0
      · have heq : n = m+2 := by dsimp [n,m]; omega
        have hh : k+2+L ≤ n-1 := by dsimp [n]; omega
        exact False.elim (hx.2 (padded_eq_of_inner_and_ends u heq (show 1 ≤ k+2 by omega)
          hh (cell n s x) hx.1 hl hr))
      · exact Or.inr ⟨hr,hU⟩
    · exact Or.inl ⟨hl,hU⟩
  have hW : MeasurableSet W := measurable_cell _ _ (measurableSet_singleton _)
  have hV : (oneBlock n μ).real V = collaredMass u (k+1) (k+1) μ s :=
    slice_mass 1 hm _ μ s
  have massE (e : Fin 2 ↪ Fin (n+1)) (hd : ∀ i j, e i ≠ vSlice 2 hb j) :
      (oneBlock n μ).real (Y e) =
        (oneBlock 1 μ).real (active s) * collaredMass u k k μ s := by
    have hY : Y e = {x | (fun i => x (e i)) ∈ active s ∧
      (fun j => x (vSlice 2 hb j)) ∈ (cell b s) ⁻¹' {pad k k u}} := by
      ext x; simp [Y,U,code_slice,Function.comp_def]
    rw [hY,sampled_pair_mass μ e (vSlice 2 hb) hd (measurable_active s)
      (measurable_cell _ _ (measurableSet_singleton _))]
    rfl
  have hL : ∀ i j, edgeL i ≠ vSlice 2 hb j := by
    intro i j he; have h := congrArg Fin.val he
    change 0+i.val = 2+j.val at h
    have := i.isLt
    omega
  have hR : ∀ i j, edgeR i ≠ vSlice 2 hb j := by
    intro i j he; have h := congrArg Fin.val he
    change n-1+i.val = 2+j.val at h
    have hj := j.isLt
    dsimp [n,b] at *
    omega
  have hu := (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    (measureReal_union_le (μ := oneBlock n μ) (Y edgeL) (Y edgeR))
  rw [measureReal_sdiff hWV hW (measure_ne_top _ _),hV,massE _ hL,massE _ hR] at hu
  change _ - collaredMass u (k+2) (k+2) μ s ≤ _ at hu
  linarith

theorem linear_collar_gap {L : ℕ} (u : Cell L) (k : ℕ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (hr : s ≤ r) :
    collaredMass u (k+1) (k+1) μ s - collaredMass u (k+2) (k+2) μ s
      ≤ 4*(c*s) * collaredMass u k k μ s := by
  apply (collar_gap u k μ s).trans
  have h := active_mass_bound H hs hr
  have hp : 0 ≤ collaredMass u k k μ s := measureReal_nonneg
  exact mul_le_mul_of_nonneg_right (by linarith) hp

end C185Scan
