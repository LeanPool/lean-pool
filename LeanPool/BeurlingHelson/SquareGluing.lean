/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! # Alternating sums and gluing of square corrections -/

@[expose] public section
namespace FourierBank
open Finset BigOperators Set
namespace FourierSquareGluing
variable {α : Type*} [DecidableEq α]

/-- The alternating sum `∑ A ⊆ S, (-1)^|A| * f A`. -/
def altSum (S : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ A∈S.powerset, (-1:ℝ)^A.card*f A

theorem altSum_insert (S : Finset α) (i : α) (hi : i ∉ S) (f : Finset α → ℝ) :
    altSum (insert i S) f=∑ A∈S.powerset,(-1:ℝ)^A.card*(f A-f (insert i A)) := by
  classical
  unfold altSum
  rw [Finset.powerset_insert]
  have hd : Disjoint S.powerset (S.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hB
    exact hi (Finset.mem_powerset.mp hA (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert i : Finset α→Finset α) ↑S.powerset := by
    intro A hA B hB he
    have ha : i∉A := fun h => hi ((Finset.mem_powerset.mp hA) h)
    have hb : i∉B := fun h => hi ((Finset.mem_powerset.mp hB) h)
    have hh := congrArg (fun C : Finset α=>C.erase i) he
    simpa [Finset.erase_insert ha,Finset.erase_insert hb] using hh
  rw [Finset.sum_union hd,Finset.sum_image hinj,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have ha : i∉A := fun h => hi ((Finset.mem_powerset.mp hA) h)
  rw [Finset.card_insert_of_notMem ha,pow_succ]
  ring

/-- Pairing by insertion transfers pointwise square coherence to equality of
the alternating edge corrections over the two faces. -/
theorem face_corrections_equal (S : Finset α) (b c : α) (hb : b ∉ S) (hc : c ∉ S)
    (e : Finset α → α → ℝ)
    (hsq : ∀ A ⊆ S, e A b + e (insert b A) c = e A c + e (insert c A) b) :
    altSum (insert c S) (fun A=>e A b)=altSum (insert b S) (fun A=>e A c) := by
  rw [altSum_insert S c hc,altSum_insert S b hb]
  apply Finset.sum_congr rfl
  intro A hA
  have hh := hsq A (Finset.mem_powerset.mp hA)
  congr 1
  linarith

theorem face_corrections_full (U : Finset α) (b c : α) (hb : b ∈ U) (hc : c ∈ U) (hne : b ≠ c)
    (e : Finset α → α → ℝ)
    (hsq : ∀ A ⊆ (U.erase b).erase c, e A b + e (insert b A) c = e A c + e (insert c A) b) :
    altSum (U.erase b) (fun A=>e A b)=altSum (U.erase c) (fun A=>e A c) := by
  let S := (U.erase b).erase c
  have hbs : b∉S := by simp [S]
  have hcs : c∉S := by simp [S]
  have he1 : insert c S=U.erase b := Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm,hc⟩)
  have he2 : insert b S=U.erase c := by
    ext x
    by_cases hxb : x=b
    · subst x; simp [hne,hb]
    · simp [S,Finset.mem_erase,Finset.mem_insert,hxb]
  rw [←he1,←he2]
  exact face_corrections_equal S b c hbs hcs e hsq

/-- A global alternating phase sum is the corresponding alternating
difference on any omitted coordinate. -/
theorem global_edge_pairing (U : Finset α) (b : α) (hb : b ∈ U) (p : Finset α → ℝ) :
    altSum U p=altSum (U.erase b) (fun A=>p A-p (insert b A)) := by
  calc
    altSum U p = altSum (insert b (U.erase b)) p := by rw [Finset.insert_erase hb]
    _ = altSum (U.erase b) (fun A=>p A-p (insert b A)) := altSum_insert _ _ (by simp) _

theorem global_edge_mod (U : Finset α) (b : α) (hb : b ∈ U)
    (p : Finset α → ℝ) (e : Finset α → α → ℝ)
    (h : ∀ A ∈ (U.erase b).powerset, ∃ n : ℤ,
      p A - p (insert b A) - e A b = 2 * Real.pi * (n : ℝ)) :
    ∃ n : ℤ, altSum U p-altSum (U.erase b) (fun A=>e A b)=2*Real.pi*(n:ℝ) := by
  classical
  let S := (U.erase b).powerset
  let k : Finset α→ℤ := fun A => if hA : A∈S then (h A hA).choose else 0
  have hk : ∀ A∈S,p A-p (insert b A)-e A b=2*Real.pi*(k A:ℝ) := by
    intro A hA
    simpa only [k,dite_eq_left hA] using (h A hA).choose_spec
  refine ⟨∑ A∈S,(-1:ℤ)^A.card*k A,?_⟩
  rw [global_edge_pairing U b hb]
  unfold altSum
  push_cast
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  have hh := hk A hA
  rw [←mul_sub,hh]
  ring

theorem integer_image_constant {S : Set ℝ} (hS : IsPreconnected S) (d : ℝ → ℝ)
    (hd : ContinuousOn d S) (hint : ∀ x ∈ S, ∃ k : ℤ, d x = (k : ℝ))
    (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    d x=d y := by
  obtain ⟨a,ha⟩ := hint x hx
  obtain ⟨b,hb⟩ := hint y hy
  have hO := (hS.image d hd).ordConnected
  have hx' : d x∈d '' S := ⟨x,hx,rfl⟩
  have hy' : d y∈d '' S := ⟨y,hy,rfl⟩
  rcases lt_trichotomy a b with hlt | he | hgt
  · have hh : (a:ℝ)+1/2∈Icc (d x) (d y) := by
      have hstep : a+1≤b := by omega
      have hreal : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast hstep
      rw [ha,hb]
      exact ⟨by linarith,by linarith⟩
    obtain ⟨z,hz,hze⟩ := hO.out hx' hy' hh
    obtain ⟨k,hk⟩ := hint z hz
    rw [hk] at hze
    have hk1 : a<k := by exact_mod_cast (show (a:ℝ)<(k:ℝ) by linarith)
    have hk2 : k<a+1 := by exact_mod_cast (show (k:ℝ)<(a:ℝ)+1 by linarith)
    omega
  · rw [ha,hb,he]
  · have hh : (b:ℝ)+1/2∈Icc (d y) (d x) := by
      have hstep : b+1≤a := by omega
      have hreal : (b:ℝ)+1≤(a:ℝ) := by exact_mod_cast hstep
      rw [ha,hb]
      exact ⟨by linarith,by linarith⟩
    obtain ⟨z,hz,hze⟩ := hO.out hy' hx' hh
    obtain ⟨k,hk⟩ := hint z hz
    rw [hk] at hze
    have hk1 : b<k := by exact_mod_cast (show (b:ℝ)<(k:ℝ) by linarith)
    have hk2 : k<b+1 := by exact_mod_cast (show (k:ℝ)<(b:ℝ)+1 by linarith)
    omega

/-- Continuous local corrections on open gates, agreeing exactly on overlap
and congruent to a common phase, control its oscillation on every connected
subset of their union. -/
theorem glued_phase_bound {ι : Type*} (G : ι → Set ℝ) (corr : ι → ℝ → ℝ)
    (q : ℝ → ℝ) (hq : Continuous q)
    (ho : ∀ i, IsOpen (G i)) (hc : ∀ i, ContinuousOn (corr i) (G i))
    (hag : ∀ i j x, x ∈ G i → x ∈ G j → corr i x = corr j x)
    (hmod : ∀ i x, x ∈ G i → ∃ n : ℤ, q x - corr i x = 2 * Real.pi * (n : ℝ))
    (C : ℝ) (hbound : ∀ i x, x ∈ G i → |corr i x| ≤ C)
    (S : Set ℝ) (hS : IsPreconnected S) (hcover : S ⊆ ⋃ i, G i)
    (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    |q x-q y|≤2*C := by
  classical
  let U : Set ℝ := ⋃ i,G i
  let g : ℝ→ℝ := fun t=> if ht : t∈U then corr (mem_iUnion.mp ht).choose t else 0
  have he : ∀ i t,t∈G i → g t=corr i t := by
    intro i t ht
    have htU : t∈U := mem_iUnion.mpr ⟨i,ht⟩
    dsimp [g]
    rw [dite_eq_left htU]
    exact hag _ i t (mem_iUnion.mp htU).choose_spec ht
  have hg : ContinuousOn g U := by
    intro t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    have hng := (ho i).mem_nhds hi
    have hc' := (hc i).continuousAt hng
    have he' : g=ᶠ[nhds t] corr i := Filter.mem_of_superset hng (fun u hu => he i u hu)
    exact (hc'.congr_of_eventuallyEq he').continuousWithinAt
  let d : ℝ→ℝ := fun t => (q t-g t)/(2*Real.pi)
  have hd : ContinuousOn d S := (hq.continuousOn.sub (hg.mono hcover)).div_const _
  have hpi : 2*Real.pi ≠ 0 := by positivity
  have hi : ∀ t∈S,∃ n:ℤ,d t=(n:ℝ) := by
    intro t ht
    obtain ⟨i,higt⟩ := mem_iUnion.mp (hcover ht)
    obtain ⟨n,hn⟩ := hmod i t higt
    refine ⟨n,?_⟩
    dsimp [d]
    rw [he i t higt,hn,mul_comm,mul_div_cancel_right₀ _ hpi]
  have hconst := integer_image_constant hS d hd hi x y hx hy
  dsimp [d] at hconst
  have hh := (div_left_inj₀ hpi).mp hconst
  have hdiff : q x-q y=g x-g y := by linarith
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hy)
  rw [hdiff,he i x hi,he j y hj]
  exact (abs_sub _ _).trans (by linarith [hbound i x hi,hbound j y hj])

/-- The complete gluing implication for the actual alternating correction
sums. Analytic hypotheses explicitly require coherent nonzero edge lifts. -/
theorem alternating_phase_local_bound (U : Finset α)
    (G : α → Set ℝ) (p : Finset α → ℝ → ℝ) (e : Finset α → α → ℝ → ℝ)
    (hp : ∀ A, Continuous (p A))
    (ho : ∀ i ∈ U, IsOpen (G i))
    (hc : ∀ i ∈ U, ∀ A, ContinuousOn (e A i) (G i))
    (hsq : ∀ b ∈ U, ∀ c ∈ U, b ≠ c → ∀ x ∈ G b ∩ G c, ∀ A ⊆ (U.erase b).erase c,
      e A b x + e (insert b A) c x = e A c x + e (insert c A) b x)
    (hm : ∀ b ∈ U, ∀ x ∈ G b, ∀ A ∈ (U.erase b).powerset,
      ∃ n : ℤ, p A x - p (insert b A) x - e A b x = 2 * Real.pi * (n : ℝ))
    (C : ℝ)
    (hbound : ∀ b ∈ U, ∀ x ∈ G b, |altSum (U.erase b) (fun A => e A b x)| ≤ C)
    (S : Set ℝ) (hS : IsPreconnected S)
    (hcover : S ⊆ ⋃ b : {b // b∈U}, G b.val)
    (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    |altSum U (fun A=>p A x)-altSum U (fun A=>p A y)|≤2*C := by
  let q : ℝ→ℝ := fun x=>altSum U (fun A=>p A x)
  let corr : {b // b∈U}→ℝ→ℝ := fun b x=>altSum (U.erase b.val) (fun A=>e A b.val x)
  have hq : Continuous q := by
    unfold q altSum
    exact continuous_finsetSum _ (fun A _ => continuous_const.mul (hp A))
  have hcont : ∀ b : {b // b∈U},ContinuousOn (corr b) (G b.val) := by
    intro b
    unfold corr altSum
    exact continuousOn_finsetSum _ (fun A _ => continuousOn_const.mul (hc b.val b.property A))
  have hag : ∀ (i j : {b // b∈U}) t, t∈G i.val → t∈G j.val → corr i t=corr j t := by
    intro i j t hi hj
    by_cases h : i=j
    · subst j; rfl
    · have hne : i.val≠j.val := fun he => h (Subtype.ext he)
      exact face_corrections_full U i.val j.val i.property j.property hne (fun A b=>e A b t)
        (fun A hA=>hsq i.val i.property j.val j.property hne t ⟨hi,hj⟩ A hA)
  have hmod : ∀ (i : {b // b∈U}) t, t∈G i.val → ∃ n:ℤ,q t-corr i t=2*Real.pi*(n:ℝ) := by
    intro i t ht
    exact global_edge_mod U i.val i.property (fun A=>p A t) (fun A b=>e A b t)
      (hm i.val i.property t ht)
  exact glued_phase_bound (fun b : {b // b∈U}=>G b.val) corr q hq
    (fun b=>ho b.val b.property) hcont hag hmod C
    (fun b=>hbound b.val b.property) S hS hcover x y hx hy

end FourierSquareGluing

end FourierBank
