/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.UniformEval
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Input

/-! # Room witnesses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {I J : NSA.Obj.{0}} [Testable I] [Testable J] [Nonempty I] [Nonempty J]

private theorem avg_lift (p : J ⟶ᵢ I) (hp : ∀ i, ∃ j, p j = i)
    (r : hcard J ≤ 2 * hcard I)
    {f : I → G.R} (lf : Legal f) (nn : ∀ i, 0 ≤ f i) :
    ravg f ≤ 2 * ravg (fun j => f (p j)) := by
  obtain ⟨a,h⟩ := lf.approxRes
  have k i : max (a i) 0 =ₐ[G.v] (f i).val := by rtrop only [h i,nn i]
  have l : hexpect (HDist.unif I) (fun i => max (a i) 0) =ₐ[G.v] (ravg f).val :=
    reval_approx _ (by legal) k
  have l' : hexpect (HDist.unif J) (fun j => max (a (p j)) 0) =ₐ[G.v]
      (ravg fun j => f (p j)).val :=
    reval_approx _ (by legal) (fun j => k _)
  have : hexpect (HDist.unif I) (fun i => max (a i) 0) ≤
      2 * hexpect (HDist.unif J) (fun j => max (a (p j)) 0) := by
    have ni : Nonempty I := inferInstance
    have nj : Nonempty J := inferInstance
    standardize with hp r ni nj
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    rw [FProb.eval_uniform_exists,FProb.eval_uniform_exists]
    simp only [Finset.card_univ]
    simp only [Nat.card_eq_fintype_card] at r
    norm_num at r ⊢
    choose q g using hp
    let e : I ↪ J := ⟨q,(show Function.LeftInverse p q from g).injective⟩
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f := fun j => max (a (p j)) 0) (fun _ _ _ => le_max_right ..)
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, g, e] at u
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm,
      mul_comm _ (∑ j, max (a (p j)) 0)]
    exact mul_le_mul u (by exact_mod_cast r) (by positivity) (by positivity)
  rtrop only [this,l,l']

/-- Vertex count and seed-room constraints. -/
def Room (c : Clock G) (I J : NSA.Obj.{0}) : Prop :=
  ∃ h s : ℕˢ, 2^50 ≤ h ∧ h ≤ c.q ∧ 2^40 * s ≤ h ∧
    hcard I = 2^h ∧ hcard J ≤ 2^s

private theorem dyad {m s : ℕˢ} (p : 0 < m) (b : m ≤ 2 ^ s) :
    ∃ t : ℕˢ, t ≤ s ∧ m ≤ 2^t ∧ 2^t ≤ 2*m := by
  standardize with p b; norm_num at *
  refine ⟨min s ((Nat.log 2 m)+1), min_le_left .., ?_, ?_⟩
  · cases min_choice s ((Nat.log 2 m)+1) <;>
      simp [*, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le]
  · refine (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 p.ne')

private theorem surj {K : NSA.Obj.{0}} [k : HFinite K] (r : hcard J ≤ hcard K) :
    ∃ p : K ⟶ᵢ J, ∀ j, ∃ b, p b = j := by
  have f : HFinite J := inferInstance
  have n : Nonempty J := inferInstance
  standardize with k r f n
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card K by simpa using r)
  exact ⟨_,fun j => ⟨_,Function.leftInverse_invFun e.injective j⟩⟩

theorem Room.witness {c : Clock G} (r : Room c I J) (fail : ¬ Port c V)
    (g : Net I J) :
    ∃ F : I → V.Flag, Legal F ∧ (∀ i, (F i).Within 0 1) ∧
      ¬ variance F ≤ₐ[c.d] 50 * edge g F := by
  obtain ⟨h,s,a,b,z,w,m⟩ := r
  have jp : 0 < hcard J := by
    have n : Nonempty J := inferInstance
    have f : HFinite J := inferInstance
    standardize with n f; exact Nat.card_pos
  obtain ⟨t,l,lo,hi⟩ := dyad jp m
  let K := HFin (2^t)
  have ek : hcard K = 2^t := hcard_hFin _
  rw [← ek] at lo hi
  have : Testable K := by
    rw [testable_iff_card]
    xrtrop +cash [testable_card J]
  have : Nonempty K := by unfold K; standardize; exact ⟨⟨0,by positivity⟩⟩
  obtain ⟨p,hp⟩ := surj lo
  have nf : ¬ Expands c.d V (icomp g p) :=
    fun e => fail ⟨I,K,inferInstance,inferInstance,inferInstance,inferInstance,h,t,a,b,
      le_trans (by gcongr) z,w,ek,_,e⟩
  unfold Expands at nf
  push Not at nf
  obtain ⟨F,lf,wf,d⟩ := nf
  refine ⟨F,lf,wf,?_⟩
  have : edge g F ≤ 2 * edge (icomp g p) F := by
    unfold edge
    simp only [icomp_apply]
    refine avg_lift p hp hi (by legal) ?_
    intro; focus_sum; intro; exact sq_nonneg _
  trop only [this,d]

end OAI.NumberTheory.RankCircuits.XTR.Current
