/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109LocalBranchWitnesses
public import LeanPool.WeightedClockIdentifiability.Headline.C109ExteriorPathWitness

/-! Transfer the local anchor and mixed residual witnesses to the prescribed
exterior and combine them with the all-length pure path branch witnesses. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109BranchGuards C109BranchPolynomial C109RationalGuards C109PhysicalReadout
open C109LocalWitnessLift C109LocalBranchWitnesses C109SubdivisionTransfer C109AnchorSeed
open CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.SharedRankOneCycles
open CXS6106n.PhysicalTransferExpressions CXS6106n.RationalCertificateClearing

namespace C109ExteriorBranchWitness

noncomputable section

variable {n N : ℕ} {E : Type*} [Fintype E] {src dst : E → Fin (N + 1)}

private abbrev Represents {σ : Type*} (z : σ → ℝ) (e : RationalExpression σ) (v : ℝ) :=
  e.ValidAt z ∧ e.evaluate z = v

private theorem Represents.sub {σ : Type*} {z : σ → ℝ}
    {A B : RationalExpression σ} {a b : ℝ} (ha : Represents z A a) (hb : Represents z B b) :
    Represents z (A.sub B) (a - b) :=
  ⟨⟨ha.1, hb.1⟩, by
    simp only [RationalExpression.sub, RationalExpression.evaluate, ha.2, hb.2, sub_eq_add_neg]⟩

private theorem Represents.mul {σ : Type*} {z : σ → ℝ}
    {A B : RationalExpression σ} {a b : ℝ} (ha : Represents z A a) (hb : Represents z B b) :
    Represents z (A.mul B) (a * b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [RationalExpression.evaluate,ha.2,hb.2]⟩

private theorem factor_ne_zero {σ : Type*} {z : σ → ℝ}
    {e : RationalExpression σ} {v : ℝ} (h : Represents z e v) (hv : v ≠ 0) :
    MvPolynomial.eval z e.clearedFactor ≠ 0 :=
  (RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mpr
    ⟨RationalExpression.validAt_safety _ _ h.1,h.2.symm ▸ hv⟩

private theorem ambient_entries (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst)
    (f r : Control n → ℝ) (hf : ∀ i, 0 < f i) (hr : ∀ i, 0 < r i) :
    let x := isolated n f r hf hr
    ∃ z : E × Bool → ℝ, ∀ i k : Control n, j x i ≠ 0 → h x k ≠ 0 →
      Represents z (entry p i k) (Z x i k) := by
  classical
  obtain ⟨F,R,_,ha,hb,hu⟩ := C109ExteriorEmbedding.layout_boundary src dst hc p f r hf hr
  have h₁ : C109ExteriorEmbedding.liftMultiplier p.edge (fun _ : Control n ↦ 1) =
      (fun _ ↦ 1) := by
    funext e
    simp [C109ExteriorEmbedding.liftMultiplier]
  have hu' := hu (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  simp only [h₁,one_mul] at hu'
  have hA := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu'.2.1)
  have hB := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu'.1)
  exact ⟨rateAssignment F R, fun i k hj hh ↦
    C109ExteriorPathWitness.entry_of_transfer_brackets p F R (isolated n f r hf hr)
      ha hb hA hB i k hj hh⟩

private theorem residual_represents (p : Layout (n := n) src dst) (q : Branch (Path n))
    (z : E × Bool → ℝ) (X : Matrix (Control n) (Control n) ℝ) (T : Set (Control n))
    (he : ∀ i ∈ T, ∀ k ∈ T, Represents z (entry p i k) (X i k))
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (i : Control n) (hi : i ∈ T) :
    Represents z (branchResidual p q i) (C109BranchGuards.residual (oriented X q) i) := by
  have hE (j : Control n) (hj : j ∈ T) (k : Control n) (hk : k ∈ T) :
      Represents z (branchEntry p q j k) (oriented X q j k) := by
    unfold branchEntry oriented
    split_ifs
    · exact he k hk j hj
    · exact he j hj k hk
  exact ((hE a ha b hb).sub (hE a ha c hc)).mul
      ((hE i hi a ha).sub (hE i hi c hc)) |>.sub
    (((hE i hi b hb).sub (hE i hi c hc)).mul ((hE a ha a ha).sub (hE a ha c hc)))

private theorem anchor_mask (q : Branch (Path n)) (i k : Fin 3) :
    hasSwap (q.flip a b) (q.flip a c) (q.flip b c) i k = q.flip (.inl i) (.inl k) := by
  fin_cases i <;> fin_cases k <;>
    first | rfl | exact (q.diag _).symm | exact q.symm _ _

private theorem anchor_bits (q : Branch (Path n)) (hf : AnchorFlip q) :
    (q.flip a b || q.flip a c || q.flip b c) = true := by
  obtain ⟨i,k,h⟩ := hf
  rw [← anchor_mask] at h
  fin_cases i <;> fin_cases k <;> simp [hasSwap] at h ⊢ <;> simp [h]

private theorem mixed_bits (q : Branch (Path n)) (i : Path n) (hf : MixedFlipAt q i) :
    (q.flip (path i) a || q.flip (path i) b || q.flip (path i) c) = true := by
  obtain ⟨k,h⟩ := hf
  fin_cases k <;> simp [a,b,c] at h ⊢ <;> simp [h]

private theorem anchor_value (q : Branch (Path n)) (s : Fin 2 ↪ Path n)
    (x : Model n (n + 3) (Control n)) :
    anchor (q.flip a b) (q.flip a c) (q.flip b c) (values s x) =
      anchorResidual (oriented (Z x) q) := by
  have h (i k : Fin 3) :
      anchorBlock (q.flip a b) (q.flip a c) (q.flip b c) (values s x) i k =
        oriented (Z x) q (.inl i) (.inl k) := by
    unfold anchorBlock oriented
    rw [anchor_mask]
    split_ifs <;> rfl
  simp only [anchor,anchorResidual,C109BranchGuards.residual,coef,C109BranchGuards.rhs,h]

private theorem mixed_value (q : Branch (Path n)) (s : Fin 2 ↪ Path n) (i : Fin 2)
    (x : Model n (n + 3) (Control n)) (ha : ¬ AnchorFlip q) :
    mixedGuard i (q.flip (path (s i)) a) (q.flip (path (s i)) b) (q.flip (path (s i)) c)
      (values s x) = C109BranchGuards.residual (oriented (Z x) q) (path (s i)) := by
  have h (k₁ k₂ : Fin 3) : oriented (Z x) q (.inl k₁) (.inl k₂) = Z x (.inl k₁) (.inl k₂) := by
    have h' : q.flip (.inl k₁) (.inl k₂) = false :=
      Bool.eq_false_of_not_eq_true (fun hh ↦ ha ⟨k₁,k₂,hh⟩)
    simp [oriented,h']
  have hm (k : Fin 3) :
      mixed (values s x) i k (q.flip (path (s i)) (.inl k)) =
        oriented (Z x) q (path (s i)) (.inl k) := by
    unfold mixed oriented
    split_ifs <;> rfl
  simp only [mixedGuard,C109BranchGuards.residual,coef,C109BranchGuards.rhs,hm,h,a,b,c]
  rfl

/-- One actual nonzero polynomial witness for every wrong branch, at the
fixed ambient topology, with its precise original controlled labels. -/
theorem witness (p : Layout (n := n) src dst)
    (hc : CXS6106n.ConnectedEdgeResponse.ConnectedToSensor src dst) (q : WrongBranch n) :
    ∃ z : E × Bool → ℝ, MvPolynomial.eval z (factor p q) ≠ 0 := by
  classical
  by_cases ha : AnchorFlip q.val
  · obtain ⟨s,_⟩ := C109GapWitnesses.two_for_one (0 : Path n)
    obtain ⟨f,r,hf,hr,hs,hw⟩ := anchor_witness s _ _ _ (anchor_bits q.val ha)
    let x := isolated n f r hf hr
    obtain ⟨z,he⟩ := ambient_entries p hc f r hf hr
    let T := Set.range (embed s)
    have ha' : a ∈ T := ⟨a,rfl⟩
    have hb' : b ∈ T := ⟨b,rfl⟩
    have hc' : c ∈ T := ⟨c,rfl⟩
    have hs' (e : Control n) (he : e ∈ T) : j x e ≠ 0 ∧ h x e ≠ 0 := by
      rcases he with ⟨k,rfl⟩
      exact mul_ne_zero_iff.mp (hs k)
    have he' (i : Control n) (hi : i ∈ T) (k : Control n) (hk : k ∈ T) :
        Represents z (entry p i k) (Z x i k) :=
      he i k (hs' i hi).1 (hs' k hk).2
    have hB := residual_represents p q.val z (Z x) T he' ha' hb' hc' b hb'
    have hC := residual_represents p q.val z (Z x) T he' ha' hb' hc' c hc'
    have hE : Represents z (anchorExpression p q.val) (anchorResidual (oriented (Z x) q.val)) := by
      refine ⟨⟨(hB.mul hB).1,(hC.mul hC).1⟩,?_⟩
      simp only [anchorExpression,RationalExpression.evaluate,hB.2,hC.2,anchorResidual,pow_two]
    refine ⟨z,?_⟩
    rw [factor,ite_eq_left ha]
    apply factor_ne_zero hE
    rw [← anchor_value q.val s x]
    exact hw
  by_cases hm : ∃ i, MixedFlipAt q.val i
  · let i := Classical.choose hm
    obtain ⟨s,hs₀⟩ := C109GapWitnesses.two_for_one i
    have hbits := mixed_bits q.val i (Classical.choose_spec hm)
    rw [← hs₀] at hbits
    obtain ⟨f,r,hf,hr,hs,hw⟩ := mixed_witness s 0 _ _ _ hbits
    let x := isolated n f r hf hr
    obtain ⟨z,he⟩ := ambient_entries p hc f r hf hr
    let T := Set.range (embed s)
    have ha' : a ∈ T := ⟨a,rfl⟩
    have hb' : b ∈ T := ⟨b,rfl⟩
    have hc' : c ∈ T := ⟨c,rfl⟩
    have hi' : path i ∈ T := ⟨path 0,congrArg path hs₀⟩
    have hs' (e : Control n) (he : e ∈ T) : j x e ≠ 0 ∧ h x e ≠ 0 := by
      rcases he with ⟨k,rfl⟩
      exact mul_ne_zero_iff.mp (hs k)
    have he' (u : Control n) (hu : u ∈ T) (v : Control n) (hv : v ∈ T) :
        Represents z (entry p u v) (Z x u v) :=
      he u v (hs' u hu).1 (hs' v hv).2
    have hE := residual_represents p q.val z (Z x) T he' ha' hb' hc' (path i) hi'
    refine ⟨z,?_⟩
    rw [factor,ite_eq_right ha,dite_eq_left hm]
    apply factor_ne_zero hE
    have hh := mixed_value q.val s 0 x ha
    rw [hs₀] at hh hw
    rwa [← hh]
  exact C109ExteriorPathWitness.witness p hc q ha hm

end

end C109ExteriorBranchWitness

end
