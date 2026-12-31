/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalMixture

/-! # Closure of raw witnesses under products -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalProducts
open MeasureTheory WeakVarianceCore WeakMeasureCore StrongEntropySelector FourierStrongComposition
open FourierDiagonalCovariance FourierDiagonalMixture FourierMeasureTransfer
open scoped BigOperators
/-- The function `w` is a finite average of characters whose variance obeys the diagonal bound with
parameters `k` and `e`. -/
def StdRawWitness (ν : Measure ℝ) (k e : ℝ) (w : ℝ → ℂ) : Prop :=
  ∃ τ : Type, ∃ _ : Fintype τ, ∃ p : τ→ℝ, ∃ s : τ→ℝ,
    (∀ t,0≤p t) ∧ (∑ t,p t=1) ∧ witnessMean p s=w ∧
    diagBound ν p (fun t=>χ (s t)) (diagWeight p (fun t=>χ (s t)) k e)

theorem std_raw_one (ν : Measure ℝ) (k : ℝ) :
    StdRawWitness ν k 0 (fun _=>1) := by
  refine ⟨Unit,inferInstance,fun _=>1,fun _=>0,by simp,by simp,?_,?_⟩
  · funext x
    simp [witnessMean,vecMean,cmean,χ]
  · intro h hm hb
    simp [variance,cmean,diagWeight,vecMean,χ]

theorem std_raw_mul (ν : Measure ℝ) [IsFiniteMeasure ν] (k e f : ℝ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (hf : 0 ≤ f) (u v : ℝ → ℂ)
    (hu : StdRawWitness ν k e u) (hv : StdRawWitness ν k f v) :
    StdRawWitness ν k (e+f) (fun x=>u x*v x) := by
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hA⟩:=hu
  obtain ⟨σ,hσ,q,t,hq,hq1,hn,hB⟩:=hv
  let : Fintype τ:=hτ
  let : Fintype σ:=hσ
  refine ⟨σ×τ,inferInstance,joint q (fun _=>p),fun st=>s st.2+t st.1,
    fun st=>mul_nonneg (hq st.1) (hp st.2),joint_sum_one q (fun _=>p) hq1 (fun _=>hp1),?_,
    standardized_witness_product ν p q s t k e f hk he hf hp hp1 hq hq1 hA hB⟩
  funext x
  unfold witnessMean at *
  have hfun : (fun st : σ×τ=>χ (s st.2+t st.1))=fun st x=>χ (s st.2) x*χ (t st.1) x:=by
    funext st x
    exact χ_add_time _ _ _
  rw [hfun]
  calc
    _ = vecMean p (fun i=>χ (s i)) x*vecMean q (fun j=>χ (t j)) x:=product_mean p q
        (fun i=>χ (s i)) (fun j=>χ (t j)) x
    _ = _ := by rw [hm,hn]

theorem std_raw_mono (ν : Measure ℝ) [IsFiniteMeasure ν] (k e f : ℝ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (hef : e ≤ f) (w : ℝ → ℂ)
    (hw : StdRawWitness ν k e w) : StdRawWitness ν k f w := by
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hA⟩:=hw
  let : Fintype τ:=hτ
  have hfm : 0≤f:=he.trans hef
  have ham (i : τ):Measurable (χ (s i)):=χ_measurable _
  have ha (i : τ) (x : ℝ):‖χ (s i) x‖≤1:=(χ_norm _ _).le
  refine ⟨τ,hτ,p,s,hp,hp1,hm,?_⟩
  apply diag_mono ν p _ _ _ (diagWeight_measurable _ _ _ _ ham) (diagWeight_measurable _ _ _ _ ham)
    _ _ (diagWeight_bound _ _ _ _ hp hp1 ha hk he) (diagWeight_bound _ _ _ _ hp hp1 ha hk hfm) _ hA
  intro x
  exact mul_le_mul_of_nonneg_left (by
      linarith : 1-‖vecMean p (fun i=>χ (s i)) x‖^2+e≤
        1-‖vecMean p (fun i=>χ (s i)) x‖^2+f) hk

/-- The pointwise product of the functions in the list `L`. -/
def listProduct (L : List (ℝ → ℂ)) (x : ℝ) : ℂ:=
  (L.map (fun w=>w x)).prod

theorem std_raw_list_product (ν : Measure ℝ) [IsFiniteMeasure ν] (k e : ℝ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (L : List (ℝ → ℂ))
    (hL : ∀ w ∈ L, StdRawWitness ν k e w) :
    StdRawWitness ν k ((L.length:ℝ)*e) (listProduct L) := by
  induction L with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    change StdRawWitness ν k 0 (fun _=>1)
    exact std_raw_one ν k
  | cons w L ih =>
    have hw :=hL w (by simp)
    have ht:=ih (fun z hz=>hL z (by simp [hz]))
    have h:=std_raw_mul ν k e ((L.length:ℝ)*e) hk he (by positivity) w (listProduct L) hw ht
    have heq : e+(L.length:ℝ)*e=((w::L).length:ℝ)*e:=by simp;ring
    rw [heq] at h
    exact h

theorem std_raw_list_product_cap (ν : Measure ℝ) [IsFiniteMeasure ν] (k e : ℝ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (L : List (ℝ → ℂ)) (P : ℕ)
    (hLP : L.length ≤ P) (hL : ∀ w ∈ L, StdRawWitness ν k e w) :
    StdRawWitness ν k ((P:ℝ)*e) (listProduct L) := by
  apply std_raw_mono ν k _ _ hk (by positivity) _ _ (std_raw_list_product ν k e hk he L hL)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLP) he

theorem std_raw_to_strong (ν : Measure ℝ) [IsFiniteMeasure ν] (M k e : ℝ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (w : ℝ → ℂ)
    (hw : StdRawWitness ν k e w) :
    ∃ τ : Type, ∃ _ : Fintype τ, ∃ p : τ→ℝ,∃ s : τ→ℝ,
      (∀ t,0≤p t) ∧ (∑ t,p t=1) ∧ witnessMean p s=w ∧
      strongWeak ν p (fun t=>χ (s t)) M (k*(1+e)*M) := by
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hd⟩:=hw
  let : Fintype τ:=hτ
  exact ⟨τ,hτ,p,s,hp,hp1,hm,standardized_to_strong ν p (fun t=>χ (s t)) M k e hk he hp hp1
    (fun _=>χ_measurable _) (fun _ _=>(χ_norm _ _).le) hd⟩

theorem std_raw_finset_product {ι : Type*}
    (ν : Measure ℝ) [IsFiniteMeasure ν] (k e : ℝ)
    (hk : 0 ≤ k) (he : 0 ≤ e) (I : Finset ι) (w : ι → ℝ → ℂ)
    (hW : ∀ i ∈ I, StdRawWitness ν k e (w i)) :
    StdRawWitness ν k ((I.card:ℝ)*e) (fun x=>∏ i∈I,w i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.prod_empty]
    exact std_raw_one ν k
  | insert i I hi ih =>
    have h1:=hW i (Finset.mem_insert_self _ _)
    have h2:=ih (fun j hj=>hW j (Finset.mem_insert_of_mem hj))
    have h:=std_raw_mul ν k e ((I.card:ℝ)*e) hk he (by positivity) (w i) (fun x=>∏ j∈I,w j x) h1 h2
    have hEq : e+(I.card:ℝ)*e=(((insert i I).card:ℝ))*e:=by
        rw [Finset.card_insert_of_notMem hi];push_cast;ring
    rw [hEq] at h
    simpa only [Finset.prod_insert hi] using h

theorem std_raw_two_budget (ν : Measure ℝ) [IsFiniteMeasure ν] (M lam e : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (he : 0 ≤ e) (he1 : e ≤ 1)
    (w : ℝ → ℂ) (hW : StdRawWitness ν (lam / M) e w) :
    ∃ τ : Type,∃ _ : Fintype τ, ∃ p : τ→ℝ,∃ s : τ→ℝ,
      (∀ t,0≤p t) ∧ (∑ t,p t=1) ∧ witnessMean p s=w ∧
      strongWeak ν p (fun t=>χ (s t)) M (2*lam) := by
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hs⟩:=std_raw_to_strong ν M (lam/M) e (div_nonneg hlam hM.le) he w hW
  let : Fintype τ:=hτ
  refine ⟨τ,hτ,p,s,hp,hp1,hm,?_⟩
  intro h hm' hb hE
  have hh:=hs h hm' hb hE
  have hId : lam/M*(1+e)*M=lam*(1+e):=by field_simp
  rw [hId] at hh
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left he1 hlam])


end FourierDiagonalProducts

end
end FourierBank
