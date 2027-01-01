/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Cube.Base
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Coffer.Discount
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Cube.Proof
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Coffer.Short
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Mask
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Exact.Laws

/-! # Closing argument over number fields with prices -/

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice Cube.FlatGrid

variable {E : Type}

section
variable [Nonempty E]

theorem fence_flat {K} [Field K] [NumberField K] [Ports K] (H : Price K E)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → E), Fence K S (H.pull f)) :
    Fence K E H := by
  intro X tX L v hn hv a ha δ hd fail
  -- As in Tensor/Flat/Complete
  classical
  let A := insert (Classical.ofNonempty : E) L.supp
  have : Finite A := (L.finite_supp.insert _).to_subtype
  have : Nonempty A := ⟨⟨_, Set.mem_insert _ _⟩⟩
  let f : A → E := Subtype.val
  obtain ⟨g, hg⟩ := (Subtype.val_injective (p := fun x => x ∈ A)).hasLeftInverse
  have eg (x : E) (hx : x ∈ L.supp) : f (g x) = x :=
    congrArg f (hg ⟨x, .inr hx⟩)
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g := id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  apply fail.mono
  intro n g₀
  have en : (M.pow n).map f = L.pow n := by
    simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := g₀ t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

public theorem exists_fence (K : Type) [Field K] [NumberField K]
    (seed : ∃ h : Price ℚ E, h.d = dist) :
    ∃ H : Price K E, H.d = dist ∧ Homog H ∧ ∀ [Ports K], Fence K E H := by
  obtain ⟨u, hu⟩ := seed
  obtain ⟨q, g⟩ := extend_field (Rat.castHom K) u
  let := Cube.Geodesic.geometry inferInstance (Classical.arbitrary (K →+* ℂ))
  obtain ⟨H, h⟩ := base ⟨q, (extended_d _ u q g).trans hu⟩
  exact ⟨H, h.dist, h.homog, by intro; exact fence_flat H (fence_square H h.dist (square h))⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
