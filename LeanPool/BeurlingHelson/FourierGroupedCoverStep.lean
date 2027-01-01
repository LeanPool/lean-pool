/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.GroupCount
public import LeanPool.BeurlingHelson.SquareGluing
public import LeanPool.BeurlingHelson.FourierTerminalCover

/-! # Grouped covering step -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierGroupedCoverStep
open scoped BigOperators
open FourierGrouped FourierGroupCount FourierSquareGluing FourierHitCover FourierTerminalCover
variable {α : Type*} [DecidableEq α]

/-- The actual alternating phase, not a separately supplied defect function. -/
def combined (test : Finset α → α → Bool) (L : List α)
    (p : Finset α → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ A ∈ L.toFinset.powerset, (-1:ℝ)^A.card * p (scan test L A ∅) x

theorem combined_uc (test : Finset α → α → Bool) (L : List α)
    (p : Finset α → ℝ → ℝ) (hp : ∀ A, UniformContinuous (p A)) :
    UniformContinuous (combined test L p) := by
  classical
  have aux : ∀ S : Finset (Finset α), UniformContinuous
      (fun x => ∑ A∈S,(-1:ℝ)^A.card*p (scan test L A ∅) x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (uniformContinuous_const : UniformContinuous (fun _ : ℝ => (0:ℝ)))
    | insert a S ha ih =>
      simpa only [Finset.sum_insert ha, Pi.smul_apply, smul_eq_mul] using
        ((hp (scan test L a ∅)).const_smul ((-1:ℝ)^a.card)).add ih
  exact aux _

/-- One actual grouped-cover induction step. The correction is a function of
the two accepted sets. The only analytic premises are the gated edge
congruence, continuity, square identity and bound; no grouped bound or
phase defect cover is assumed. -/
theorem grouped_cover_step
    (test : Finset α → α → Bool) (L : List α) (hL : L.Nodup)
    (hfirst : ∀ i, test ∅ i = true)
    (h : ℕ) (hcard : ∀ A ⊆ L.toFinset, (scan test L A ∅).card ≤ h)
    (p : Finset α → ℝ → ℝ) (hp : ∀ A, UniformContinuous (p A))
    (G : α → Set ℝ) (ho : ∀ i ∈ L.toFinset, IsOpen (G i))
    (v : α → Finset α × Finset α → ℝ → ℝ)
    (hc : ∀ i ∈ L.toFinset, ∀ A, ContinuousOn (v i (scan test L A ∅, scan test L (insert i A) ∅))
        (G i))
    (hsq : ∀ b ∈ L.toFinset, ∀ c ∈ L.toFinset, b ≠ c → ∀ x ∈ G b ∩ G c,
        ∀ A ⊆ (L.toFinset.erase b).erase c,
      v b (scan test L A ∅, scan test L (insert b A) ∅) x +
        v c (scan test L (insert b A) ∅, scan test L (insert c (insert b A)) ∅) x =
      v c (scan test L A ∅, scan test L (insert c A) ∅) x +
        v b (scan test L (insert c A) ∅, scan test L (insert b (insert c A)) ∅) x)
    (hm : ∀ b ∈ L.toFinset, ∀ x ∈ G b, ∀ A ∈ (L.toFinset.erase b).powerset,
      ∃ n : ℤ, p (scan test L A ∅) x - p (scan test L (insert b A) ∅) x -
        v b (scan test L A ∅, scan test L (insert b A) ∅) x = 2 * Real.pi * (n : ℝ))
    (C D b₀ B : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hb₀ : 0 ≤ b₀)
    (hB : (((h + 1) * (L.toFinset.card + 1) ^ h : ℕ) : ℝ) ≤ B)
    (hv : ∀ b ∈ L.toFinset, ∀ x ∈ G b, ∀ A ⊆ L.toFinset.erase b,
      |v b (scan test L A ∅, scan test L (insert b A) ∅) x| ≤ D)
    (hdef : ∀ A ⊆ L.toFinset, scan test L A ∅ ≠ ∅ → ∀ t, phaseDefect (p (scan test L A ∅)) t ≤ C)
    (H : Set ℝ) (hH : H = (⋃ b : {b // b∈L.toFinset}, G b.val)ᶜ)
    (N : ℕ) (hNo : ¬SeparatedIn H (phaseDefect (p ∅)) b₀ N) :
    ∀ t,phaseDefect (p ∅) t≤(64*((N:ℝ)+2)^2*B^2+B)*(C+(b₀+D+1)) := by
  classical
  let q := combined test L p
  let U := L.toFinset
  let e : Finset α→α→ℝ→ℝ := fun A i=>v i (scan test L A ∅,scan test L (insert i A) ∅)
  let P := fun A=>p (scan test L A ∅)
  have hB1 : 1≤B := by
    apply le_trans _ hB
    exact_mod_cast (show 1≤(h+1)*(L.toFinset.card+1)^h by
        exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) _)))
  have hq := combined_uc test L p hp
  have hclosed : IsClosed H := by
    rw [hH]
    exact (isOpen_iUnion fun b : {b // b∈L.toFinset}=>ho b.val b.property).isClosed_compl
  have hbound : ∀ b∈U,∀ x∈G b,|altSum (U.erase b) (fun A=>e A b x)|≤B^2*D := by
    intro b hb x hx
    have H := actual_paired_correction_bound test L hL b hb h hcard (fun k=>v b k x) D hD
        (hv b hb x hx)
    have hh : ((((h+1)*(L.toFinset.card+1)^h)^2:ℕ):ℝ)≤B^2 := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hB _
    exact H.trans (mul_le_mul_of_nonneg_right hh hD)
  have hgap : ∀ a b : ℝ,a≤b → (∀ z∈Set.Icc a b,z∉H) → |q b-q a|≤2*B^2*D := by
    intro a b hab hmiss
    have hcov : Set.Icc a b ⊆ ⋃ i : {i // i∈U},G i.val := by
      intro z hz
      have hm := hmiss z hz
      rw [hH] at hm
      exact not_not.mp hm
    have H := alternating_phase_local_bound U G P e (fun A=>(hp _).continuous) ho hc hsq hm
      (B^2*D) hbound (Set.Icc a b) isPreconnected_Icc hcov b a ⟨hab,le_rfl⟩ ⟨le_rfl,hab⟩
    simpa [q,combined,U,P,altSum,mul_assoc] using H
  have htransfer : ∀ t,|phaseDefect q t-phaseDefect (p ∅) t|≤B*C := by
    intro t
    exact (grouped_phase_defect_transfer test L hL hfirst h hcard p hp C hC hdef t).trans
      (mul_le_mul_of_nonneg_right hB hC)
  let R := 2*B^2*(C+(b₀+D+1))
  have hR : 0<R := by positivity
  have hRgap : 2*B^2*D≤R := by
    unfold R
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRcover : b₀+B*C≤R := by
    have hBB : B≤B^2 := by nlinarith
    have htwo : (1:ℝ)≤2*B^2 := by nlinarith
    unfold R
    nlinarith [mul_nonneg (sub_nonneg.mpr hBB) hC,
      mul_nonneg (sub_nonneg.mpr htwo) hb₀, mul_nonneg (sq_nonneg B) hD,
      mul_nonneg (sq_nonneg B) hC]
  obtain ⟨n,hn,s,_,hcovers⟩ := finite_packing_cover H (phaseDefect (p ∅)) b₀
    (defect_even _ (hp ∅)) N hNo
  intro t
  by_cases hn0 : n=0
  · have he : ∀ x, x∉H := by
      intro x hx
      obtain ⟨i,_⟩ := hcovers x hx
      exact Fin.elim0 (hn0 ▸ i)
    have hb := empty_hit_cover_bound q R
        (fun a b hab => (hgap a b hab (fun z _=>he z)).trans hRgap) t
    have ht := (abs_sub_le_iff.mp (htransfer t)).2
    have hfac : 2*R+B*C≤(64*((N:ℝ)+2)^2*B^2+B)*(C+(b₀+D+1)) := by
      unfold R
      have hn2 : (4:ℝ)≤((N:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) N, sq_nonneg (N:ℝ)]
      have hnon : 0≤C+(b₀+D+1) := by linarith
      have hp' := mul_le_mul_of_nonneg_right (show 4*B^2≤64*((N:ℝ)+2)^2*B^2 by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (sq_nonneg B)]) hnon
      nlinarith [mul_nonneg (by linarith : 0≤B) (by linarith : 0≤b₀+D+1)]
    linarith
  · have hnp : 0<n := Nat.pos_of_ne_zero hn0
    have hstep := transferred_hit_cover (p ∅) q hq H hclosed n hnp s R (B*C) b₀ hR hRcover
      htransfer (fun a b hab hmiss=>(hgap a b hab hmiss).trans hRgap) hcovers t
    have hnN : (n:ℝ)≤(N:ℝ) := by exact_mod_cast hn.le
    have hf : 32*(n:ℝ)*(n+2)≤32*((N:ℝ)+2)^2 := by
      have ha : (n:ℝ)≤(N:ℝ)+2 := by linarith
      have hb : (n:ℝ)+2≤(N:ℝ)+2 := by linarith
      nlinarith [mul_le_mul ha hb (by positivity : 0≤(n:ℝ)+2) (by positivity : 0≤(N:ℝ)+2)]
    have hstep' := hstep.trans
      (by simpa only [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_right hf hR.le) (B*C))
    unfold R at hstep'
    have hlast : 32*((N:ℝ)+2)^2*(2*B^2*(C+(b₀+D+1)))+B*C≤
        (64*((N:ℝ)+2)^2*B^2+B)*(C+(b₀+D+1)) := by
      nlinarith [mul_nonneg (by linarith : 0≤B) (by linarith : 0≤b₀+D+1)]
    exact hstep'.trans (by simpa only [add_comm] using hlast)
end FourierGroupedCoverStep

end
end FourierBank
