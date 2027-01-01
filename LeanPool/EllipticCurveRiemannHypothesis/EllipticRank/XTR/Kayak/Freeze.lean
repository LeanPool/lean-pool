/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Current.Charge
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Stack
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Empirical
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Grade.Pack

/-! # Freezing a run -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

theorem freeze (coarse : ledgerD ≤ G) (dim : V.dim = 1)
    {J I : NSA.Obj.{0}} [Air I] [Testable J] [Nonempty J]
    (F : I → J → V.Flag) (lf : Legal F) (wf : ∀ i j, (F i j).Within 0 1)
    (δ : G.R) (p : 0 < δ) (m : ledgerD.Mod δ.val⁻¹) :
    ∃ (W : C.Obj) (Y : I → W.Flag),
      Stack V W ∧ 1 ≤ W.dim ∧ ledgerD.Mod W.dim.val ∧
      Legal Y ∧ (∀ i, (Y i).Within 0 1) ∧
      (∀ i i', F i = F i' → Y i = Y i') ∧
      ∀ i i', |e (Y i) (Y i') / W.dim - ravg (fun j => e (F i j) (F i' j))| ≤ δ := by
  let c (z : I ×ᵢ I) (j : J) := e (F (ifst z) j) (F (isnd z) j)
  have small z j : ledgerD.Mod (c z j).val := by
    have u : c z j ≤ 1 := e_unit dim (wf ..) (wf ..)
    have n : 0 ≤ c z j := e_nonneg ..
    rtrop only [coarse,u,n]
  obtain ⟨K,d,g,k,n,x,a⟩ := Scale.empirical coarse ((Air.log _).mono root_le_ledger)
    (HDist.unif J) c (by legal) small δ p m
  let W := Πₕ _ : K, V
  have eq : W.dim = G.res (hcard K) := by
    unfold W; rw [dim_pi _,dim,Scale.sum_const,mul_one]
  have low : (1:ℝˢ) ≤ hcard K := by
    standardize with k n; exact_mod_cast Nat.card_pos
  have cm := ledgerD.small_mod K
  let Y (i : I) : W.Flag := Flag.pi (fun b => F i (x b))
  refine ⟨W,Y,(Stack.refl V).power K, by rtrop, by rtrop, by legal,
    fun _ => Flag.within_pi (fun _ => wf ..), ?_, ?_⟩
  · intro i j h; unfold Y; simp [h]
  · intro i j
    unfold e Y
    have sq : (Flag.pi (fun b => F i (x b))).d (Flag.pi (fun b => F j (x b))) ^ 2 =
        Scale.sum fun b => (F i (x b)).d (F j (x b)) ^ 2 := Flag.d_sq_pi ..
    rw [sq,eq, ← rexpect_unif (by legal)]
    simpa [c,e] using a (ipair i j)

end OAI.NumberTheory.RankCircuits.XTR.Kayak
