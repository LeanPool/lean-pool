/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZDIntegratedMass

/-! Use the genuinely normalized entrance over (level,phase) and propagate
by the actual compensated branch matrices. Two families need not use the
same gate or target. The approximate path law uses these rates directly. -/

@[expose] public section
noncomputable section


namespace A62U12.Flow
open A62U12.Palm A62U12.Window A62U12.Mark A62U12.Accuracy A62U12.Physical A62U12.Bridge
  MeasureTheory Set
open scoped Matrix.Norms.Operator ENNReal NNReal
variable {C M X : Type*} [Fintype C] [Fintype M] [Fintype X] [DecidableEq C] [DecidableEq M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass
      X]
/-- Total exit-time density summed across stopping levels and conditioned on the specified mark. -/
def conditionalExit (B J : ℕ) {a : ℝ} (D : Finset ℝ) (g : ℝ → M → ℝ) (ha : 0 < a)
    (G : Guarantees B J D g a) (m : M) (t : ℝ) :=
  let A := physicalBranch B J D g ha G m
  ∑ l,
    ∑ x,
      ∑ y, ((A l).start x / target g m) * NormedSpace.exp (t • doobQ (A l)) x y * (A l).exit y
omit [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem legal_entry (B J : ℕ) {a : ℝ} (D : Finset ℝ) (g : ℝ → M → ℝ) (ha : 0 < a)
    (G : Guarantees B J D g a) (m : M) (hp : 0 < target g m) :
    (∑ l, ∑ x, (physicalBranch B J D g ha G m l).start x / target g m) = 1 := by
  simp only [← Finset.sum_div, mark_weights, div_self hp.ne']
omit [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem physical_conditional (B J : ℕ) {a : ℝ} (D : Finset ℝ) (g : ℝ → M → ℝ) (ha : 0 < a)
    (G : Guarantees B J D g a) (m : M) (t : ℝ≥0) :
    conditionalExit B J D g ha G m t = density (target g) (finalRow B J D g) m t := by
  rw [density, ← physical_readout B J D g ha G m t]
  simp only [conditionalExit, exitDensity, Finset.sum_div, div_mul_eq_mul_div]
theorem physical_window_tolerance {a H F W ε : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (u : C → Design M a) (hRaw : ∀ i, 2 * markAccuracyConstant (u i).D / a ≤ F)
    (hLoss : ∀ i, markAccuracyConstant (u i).D * (1 + 2 / a) / a ≤ H)
    (hScale : H + (H + 2) * (2 + 4 * W / a) ≤ F) (he : 0 < ε) (he1 : ε ≤ 1) (hF : ε ≤ F)
    (family : X → C) (mark : X → M) (r : X → ℝ≥0∞) (w : C → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (fib : ∀ i j, (∑ x, if family x = i ∧ mark x = j then r x else 0) = w i * ENNReal.ofReal (target
      (u i).g j))
    (K R : X → X → ℝ≥0∞) (hk : ∀ i, ∑ j, K i j = 1) (hr : ∀ i, ∑ j, R i j = 1) (color : X → Bool) :
    ∃ J : ℕ,(2:ℝ)^J≤2*F/ε ∧ ∀ B,2^(4*J)≤B →
      ∃ G : ∀ i,Guarantees B J (u i).D (u i).g a,
      let p := fun z : Marked X => rawVisit (u (family z.1)) (mark z.1,z.2)
      let q := fun z : Marked X => ENNReal.ofReal (conditionalExit B J _ _ ha (G
          (family z.1)) (mark z.1) z.2)
      let K' := blend (ENNReal.ofReal (1-d J)) (ENNReal.ofReal (d J)) K R
      ∃ P Q : Measure (Icc 0 W → Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ∀ E,MeasurableSet E →
        P E=movieEvent (clockBase X) uniformFraction (clockBase X) color (draw r p) (regDraw K
          p) W E ∧
        Q E=movieEvent (clockBase X) uniformFraction (clockBase X) color (draw r q) (regDraw K'
          q) W E ∧
        P E≤Q E+ENNReal.ofReal ε ∧ Q E≤P E+ENNReal.ofReal ε := by
  obtain ⟨J,small,cost⟩ := choose_window_depth he hF
  refine ⟨J,cost,?_⟩;intro B hB
  have fine i : markAccuracyConstant (u i).D*d J≤a/2 := by
    have t := (mul_le_mul_of_nonneg_right (hRaw i) (d_pos J).le).trans (small.trans he1)
    have t' : (2*markAccuracyConstant (u i).D*d J)/a≤1 := by convert t using 1;ring
    linarith only [(div_le_iff₀ ha).mp t']
  let G i := marked_emission B J hB (u i).D (u i).g (u i).prob (u i).meas (u i).cells ha
      (u i).low (fine i)
  refine ⟨G,?_⟩
  let v i := cp7Rows (G i) (u i).prob (u i).meas ha (u i).low
  have eb i : ENNReal.ofReal (markAccuracyConstant
    (u i).D*d J*(1+2/a)/a)≤ENNReal.ofReal (H*d J) := by
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_right (hLoss i) (d_pos J).le using 1;ring
  let v' (i : C) : Rows M a (ENNReal.ofReal (H*d J)) := { v i with
    ordinary := fun m => ((v i).ordinary m).trans (eb i), weighted := fun m => ((v i).weighted
      m).trans (eb i) }
  let zrows := liftRows family mark r w hw v' fib
  have part : ENNReal.ofReal (1-d J)+ENNReal.ofReal (d J)=1 := by
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr (d_one _))
      (d_pos _).le,sub_add_cancel,ENNReal.ofReal_one]
  obtain ⟨P,Q,hP,hQ,h⟩ := normalized_movies zrows ha hW uniformFraction color K hk R hr _ _ part
  refine ⟨P,Q,hP,hQ,?_⟩;intro E hE
  obtain ⟨p,q,b,c⟩ := h E hE
  have b' := (movie_error_scale ha hW hH J).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hScale (d_pos J).le).trans small))
  have eq (z : Marked X) : ENNReal.ofReal (conditionalExit B J _ _ ha (G (family z.1))
    (mark z.1) z.2) = (zrows.q z) := by
    rw [physical_conditional];rfl
  simp only [eq]
  exact ⟨p,q,b.trans (add_le_add_right b' _),c.trans (add_le_add_right b' _)⟩
end A62U12.Flow
