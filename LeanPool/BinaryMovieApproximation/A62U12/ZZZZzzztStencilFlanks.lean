/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzsSignalRows

/-! Evaluate the full two-flank experiment under the dependent S2
crossing array. No independence of flanks and central duration is assumed. -/

@[expose] public section
noncomputable section


namespace A62U12.Ideal
open A62U12.Bridge A62U12.Family A62U12.Mark A62U12.Accuracy MeasureTheory Set Real
open scoped ENNReal NNReal
/-- Integer sites from `-k` through `k+1` contributing word-phase flank observations. -/
def flankA (k : ℕ) : Finset ℤ := Finset.Icc (-(k:ℤ)) ((k:ℤ)+1)
/-- Parity-phase flank sites from `-k` through `k`, excluding the central site. -/
def flankB (k : ℕ) : Finset ℤ := (Finset.Icc (-(k:ℤ)) (k:ℤ)).erase 0
/-- Allowed durations at one site: word bin, short parity flank, or central parity bin. -/
def gateCells (u v z : ℝ) (J : Set ℝ≥0) (i : Ix) : Set ℝ≥0 :=
  if i.1 then if i.2=0 then J else times 0 z else times u v
/-- Cylinder event imposing all flank and central duration tests on the indexed holds. -/
def flankRect (k : ℕ) (u v z : ℝ) (J : Set ℝ≥0) : Set Holds :=
  ((selected (flankA k) (insert 0 (flankB k)) : Finset Ix):Set Ix).pi (gateCells u v z J)
theorem cell_meas (u v z : ℝ) {J : Set ℝ≥0} (mJ : MeasurableSet J) (i : Ix) : MeasurableSet
    (gateCells u v z J i) := by
  unfold gateCells;split_ifs <;> first | exact mJ | exact times_meas ..
theorem flank_meas (k : ℕ) (u v z : ℝ) {J : Set ℝ≥0} (mJ : MeasurableSet J) : MeasurableSet
    (flankRect k u v z J) :=
  .pi (Finset.countable_toSet _) (fun i _ => cell_meas _ _ _ mJ i)
theorem pinned_digit (k : ℕ) (w : Env k) (h : ∀ i ∈ flankA k, w i = 0) : digit k w 0=0 := by
  rw [digit_stencil];apply Finset.sum_eq_zero;intro j _
  have l : leftSite 0 j∈flankA k := by simp [leftSite,flankA];omega
  have r : rightSite 0 j∈flankA k := by simp [rightSite,flankA];omega
  simp [h _ l,h _ r]
theorem only_flankA (k c hc u v) :
    (∫⁻ w : Env k, ∏ i∈flankA k,dwell k c hc false (w i) (times u v) ∂iid k)=
      expLaw (times u v)^(flankA k).card := by
  let I := selected (flankA k) ∅;let E : Ix→Set ℝ≥0 := fun _ => times u v
  have m : ∀ i,MeasurableSet (E i) := fun _ => times_meas ..
  have eq := (indexed_rectangle k c hc I E (fun i _ => m i)).symm.trans
    (camouflage k c hc (flankA k) ∅ (Or.inl rfl) E m)
  have f (w : Env k) : (∏ i∈I,siteLaw k c hc w i
    (E i))=∏ i∈flankA k,dwell k c hc false (w i) (times u v) := by
    rw [show I=selected (flankA k) ∅ from rfl,selected_prod]
    simp only [Finset.univ_eq_attach, Finset.univ_eq_empty, Finset.prod_empty, mul_one, E,
      siteLaw, mark, readMark, buffer_center]
    exact Finset.prod_attach _ (fun i => dwell k c hc false (w i) (times u v))
  simpa [f,selected,E] using eq
/-- Reference product weight of the exterior word and parity duration bins. -/
def theta (k : ℕ) (u v z : ℝ) :=
  expLaw (times u v)^(flankA k).card * expLaw (times 0 z)^(flankB k).card
theorem flank_law (k c hc u v z) (hv : v ≤ threshold (2 ^ (k + 1)) 1) (hz : z ≤ lo c)
    (J : Set ℝ≥0) (mJ : MeasurableSet J) :
    indexed k c hc (flankRect k u v z J)=theta k u v z*dwell k c hc true (0:ZMod 2) J := by
  classical
  let A := flankA k;let B := flankB k;let E := gateCells u v z J
  let U (w : Env k) := ∏ i∈A,dwell k c hc false (w i) (times u v)
  let V := expLaw (times 0 z)^B.card
  have extW (w : Env k) :
      (∏ i∈selected A (insert 0 B),siteLaw k c hc w i (E i))=U w*(V*dwell k c hc true
        (0:ZMod 2) J) := by
    rw [selected_prod]
    have b0 : (0:ℤ)∉B := Finset.notMem_erase _ _
    have fA : (∏ i : A,siteLaw k c hc w (false,i.val) (E (false,i.val)))= U w := by
      simp only [Finset.univ_eq_attach, U, E, siteLaw, mark, readMark, buffer_center, gateCells]
      exact Finset.prod_attach _ (fun i => dwell k c hc false (w i) (times u v))
    rw [fA]
    suffices dB : (∏ i : (insert 0 B : Finset ℤ),siteLaw k c hc w (true,i.val) (E (true,i.val)))=
          dwell k c hc true (digit k w 0) J * V by
      rw [dB];by_cases e : ∀ i∈A,w i=0
      · rw [pinned_digit k w e];ac_rfl
      · push Not at e;obtain ⟨i,hi,ne⟩ := e
        have q : U w=0 := Finset.prod_eq_zero hi (vanish_word k c hc u v hv (w i) ne)
        simp [q]
    change (∏ i∈(insert 0 B).attach,siteLaw k c hc w (true,i.val) (E (true,i.val)))=_
    rw [Finset.prod_attach (insert 0 B) (fun i => siteLaw k c hc w (true,i) (E
      (true,i))),Finset.prod_insert b0]
    congr 1
    change (∏ i∈B,siteLaw k c hc w (true,i) (E (true,i)))=_
    calc _ = ∏ _i∈B,expLaw (times 0 z) := by
           apply Finset.prod_congr rfl;intro i hi
           have n : i≠0 := fun h => b0 (h ▸ hi)
           change dwell k c hc true _ (gateCells u v z J (true,i))=_
           simp only [gateCells,ite_true,n,ite_false];apply neutral_dwell _ _ _ _ (times_meas ..)
           exact fun t ht => Or.inl (ht.2.trans hz)
         _ = _ := by simp [V]
  rw [flankRect,indexed_rectangle _ _ _ _ _ (fun i _ => cell_meas _ _ _ mJ i)]
  change (∫⁻ w,∏ i∈selected A (insert 0 B),siteLaw k c hc w i (E i) ∂iid k)=_
  simp_rw [extW]
  have mU : Measurable U := Finset.measurable_fun_prod _ (fun i _ =>
    (measurable_of_countable (fun x : Word k => dwell k c hc false x
      (times u v))).comp (measurable_pi_apply i))
  rw [lintegral_mul_const _ mU,show (∫⁻ w,U w ∂iid k)=_ from only_flankA k c hc u v]
  dsimp [theta,V,B];ac_rfl
end A62U12.Ideal
