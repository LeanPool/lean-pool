/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionBlock

/-! Sensor injections and rate components through marked path subdivision.
The new coordinate has no ambient injection of its own. -/

@[expose] public section

open Matrix C109CycleReduction C109ControlledOrigin C109IsolatedIncidence
open C109SubdivisionGraph C109SubdivisionCoordinates C109SubdivisionBlock
open CXS61.PhysicalResponse CXS61.PositiveResponse
open CXS6106n.ActualRankOneOrigin

namespace C109SubdivisionRoots

noncomputable section

variable {n : ℕ}

private theorem zero_ne_succ {m : ℕ} (v : Fin m) : (0 : Fin (m + 1)) ≠ v.succ :=
  (Fin.succ_ne_zero v).symm

/-- The marked path edge has only hidden endpoints in the unsubdivided graph. -/
theorem old_root_zero (i : Path n) (f r : Control n → ℝ) :
    rootRate (coreTail n) (coreHead n) f r (path i) = 0 := by
  simp [rootRate,edgeRateTranspose,coreTail,coreHead,tail,head,zero_ne_succ]

theorem carried_root (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) (e : Control n) :
    rootRate (coreTail (n + 1)) (coreHead (n + 1)) (forward left i f ε) (reverse left i r ε)
      (edgeMap left i e) = rootRate (coreTail n) (coreHead n) f r e := by
  by_cases he : e = path i
  · subst e
    rw [old_root_zero]
    cases left
    · obtain ⟨⟨hS,hT⟩,_⟩ := new_endpoints_right i
      simp [rootRate,edgeRateTranspose,hS,hT,zero_ne_succ]
    · obtain ⟨⟨hS,hT⟩,_⟩ := new_endpoints_left i
      simp [rootRate,edgeRateTranspose,hS,hT,zero_ne_succ]
  have h0 : carryVertex i 0 = 0 := rfl
  have htest (v : Fin (n + 4)) : (0 : Fin (n + 5)) = carryVertex i v ↔ 0 = v := by
    rw [← h0]
    exact (carry_injective i).eq_iff
  have hf : forward left i f ε (edgeMap left i e) = f e := by simp [he]
  have hr : reverse left i r ε (edgeMap left i e) = r e := by simp [he]
  simp [rootRate,edgeRateTranspose,head_carried left i e he,tail_carried left i e he,hf,hr,htest]

theorem added_root (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) :
    rootRate (coreTail (n + 1)) (coreHead (n + 1)) (forward left i f ε) (reverse left i r ε)
      (path (extra left i)) = 0 := by
  cases left
  · obtain ⟨_,⟨hS,hT⟩⟩ := new_endpoints_right i
    simp [rootRate,edgeRateTranspose,hS,hT,zero_ne_succ]
  · obtain ⟨_,⟨hS,hT⟩⟩ := new_endpoints_left i
    simp [rootRate,edgeRateTranspose,hS,hT,zero_ne_succ]

theorem root_sign (left : Bool) (i : Path n) (f r : Control n → ℝ) (e : Control n) :
    sign left i e * rootRate (coreTail n) (coreHead n) f r e =
      rootRate (coreTail n) (coreHead n) f r e := by
  by_cases h : e = path i
  · subst e
    rw [old_root_zero,mul_zero]
  · simp [sign,h]

/-- Physical root injections retain their old values and have zero entry
at the new transient vertex. -/
theorem injection_coordinates (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) :
    injections (generator (n + 1) (forward left i f ε) (reverse left i r ε)) ∘ hidden i =
      Sum.elim (injections (generator n f r)) (fun _ ↦ 0) := by
  funext v
  let r' := rootRate (coreTail (n + 1)) (coreHead (n + 1))
    (forward left i f ε) (reverse left i r ε)
  let r₀ := rootRate (coreTail n) (coreHead n) f r
  let Y := fun e ↦ U (n + 1) (hidden i v) e * r' e
  change -(∑ e, Y e) = _
  rw [← (edges left i).sum_comp Y,Fintype.sum_sum_type]
  simp only [edges_old,Fintype.sum_unique,show (default : Unit) = () from rfl,edges_new]
  have hz : Y (path (extra left i)) = 0 := by
    change U (n + 1) (hidden i v) (path (extra left i)) *
      rootRate (coreTail (n + 1)) (coreHead (n + 1))
        (forward left i f ε) (reverse left i r ε) (path (extra left i)) = _
    rw [added_root,mul_zero]
  rw [hz,add_zero]
  have hs (e : Control n) :
      Y (edgeMap left i e) = Sum.elim (fun w ↦ U n w e) (fun _ ↦ 0) v * r₀ e := by
    change U (n + 1) (hidden i v) (edgeMap left i e) * r' (edgeMap left i e) = _
    dsimp only [r',r₀]
    rw [carried_root]
    by_cases he : e = path i
    · rw [he,old_root_zero,mul_zero,mul_zero]
    · rw [incidence_unchanged left i e he]
  simp only [hs]
  cases v with
  | inl v => rfl
  | inr v => simp

end

end C109SubdivisionRoots

end
