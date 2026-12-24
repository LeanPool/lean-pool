/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzaOriginalOrdinaryBlock

/-! Supports the binary-movie formalization, beginning with `Buffers`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
/-- Finite sequence of `n+1` register buffers. -/
abbrev Buffers (k n : ℕ) := Fin (n+1)→Buffer k
/-- Final phase and buffer after the visits in the supplied block. -/
def lastReg {k n : ℕ} (b : Bool) (x : Buffers k n) : Reg k := (on b n,x (Fin.last n))
/-- Original, unrefreshed buffer transition probability in extended nonnegative reals. -/
def nextK (k : ℕ) (s t : Reg k) := ENNReal.ofReal (old (appendPerm (2*k+1) (Word k)) s t)
/-- Duration law at the phase and mark determined by the register state. -/
def holding (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (s : Reg k) := dwell k c hc s.1
    (readMark k s.1 s.2)
instance (k c hc s) : IsProbabilityMeasure (holding k c hc s) := by unfold holding; infer_instance
theorem holding_density (k c hc s) : holding k c hc s=clockVol.withDensity (fun t => idealVisit k
    (s2 k c hc) (s,t)) := rfl
theorem density_meas (k c hc s) : Measurable (fun t => idealVisit k (s2 k c hc) (s,t)) := by
  let : MeasurableSpace (alphabet k s.1) := ⊤
  let : MeasurableSingletonClass (alphabet k s.1) := ⟨fun _ => trivial⟩
  exact ENNReal.measurable_ofReal.comp ((cond_meas (p:=target (s2 k c hc s.1).g)
    (s2 k c hc s.1).meas (readMark k s.1 s.2)).comp measurable_coe_nnreal_real)
theorem prefix_weight (k b n) (x : Buffers k n) (y : Buffer k) :
    blockMass k b (pad (Fin.snoc x y)) (n+1)=blockMass k b (pad x) n*
      nextK k (lastReg b x) (on b (n+1:ℕ),y) := by
  let z : Buffers k (n+1) := Fin.snoc x y
  have prev (j : ℕ) (hj : j≤n) : pad z j=pad x j := by
    have h1 : j<n+1 := by omega
    have h2 : j<n+1+1 := by omega
    change (if _ : j<n+1+1 then _ else _)=_
    simp only [pad,dite_eq_left h1,dite_eq_left h2,z]
    change Fin.snoc (α:=fun _ => Buffer k) x y (⟨j,h1⟩ : Fin
      (n+1)).castSucc=_;rw [Fin.snoc_castSucc]
  have e (j) (hj : j≤n) : regAt k b (pad z) j=regAt k b (pad x) j :=
    Prod.ext rfl (prev j hj)
  have curr : regAt k b (pad z) n=lastReg b x := by rw [e n le_rfl]; simp [regAt,lastReg,on,pad];rfl
  have endr : regAt k b (pad z) (n+1)=(on b (n+1:ℕ),y) := by
    refine Prod.ext rfl ?_
    change pad z (n+1)=y
    simp only [pad,Nat.lt_succ_self,dite_eq_left,z]
    change Fin.snoc (α:=fun _ => Buffer k) x y (Fin.last (n+1))=y;rw [Fin.snoc_last]
  change blockMass k b (pad z) (n+1)=_
  rw [blockMass,Finset.prod_range_succ,←mul_assoc,curr,endr]
  congr 2;apply Finset.prod_congr rfl;intro j hj
  have h := Finset.mem_range.mp hj
  rw [e j (by omega),e (j+1) (by omega)]
theorem snoc_lintegral {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin (n + 1) → Measure X) [∀ i,
      SigmaFinite (μ i)] (H : (Fin (n + 1) → X) → ℝ≥0∞) (mH : Measurable H) :
    (∫⁻ v,H v ∂Measure.pi μ) =
      ∫⁻ z,∫⁻ t,H (Fin.snoc z t) ∂μ (Fin.last n) ∂Measure.pi (fun i => μ i.castSucc) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) (Fin.last n)
  have me := (measurePreserving_piFinSuccAbove μ (Fin.last n)).symm
  have h := me.lintegral_comp mH
  rw [←h,lintegral_prod_symm (fun p => H (e.symm p)) (mH.comp e.symm.measurable).aemeasurable]
  simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.succAbove_last]
theorem extend_rows (k c hc b n) (x : Buffers k n) (y : Buffer k) (H : Block (n + 1) → ℝ≥0∞)
    (mH : Measurable H) :
    (∫⁻ v, H v ∂oldRows k c hc b (n + 1) (Fin.snoc x y)) =
      ∫⁻ v,
        ∫⁻ t, H (Fin.snoc v t) ∂holding k c hc (on b (n + 1 : ℕ), y) ∂oldRows k c hc b n x := by
  let μ (i : Fin (n + 1 + 1)) :=
    holding k c hc ((slot b i.val).1, (Fin.snoc (α := fun _ => Buffer k) x y) i)
  change (∫⁻ v, H v ∂Measure.pi μ) = _
  rw [snoc_lintegral μ H mH]
  simp only [μ, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
  rfl
end A62U12.Ideal
