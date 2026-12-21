/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZVNormalizedMovies

/-! Choose a single depth for all colors and the whole real-time window, and
instantiate the *actual* corrected CP7 readout for every register state. -/

@[expose] public section
noncomputable section

namespace A62U12.Bridge
open A62U12.Window A62U12.Mark A62U12.Accuracy A62U12.Physical MeasureTheory Set Real
open scoped ENNReal NNReal
/-- Uniform Lebesgue measure on the closed unit interval of within-duration fractions. -/
def uniformFraction : Measure Fraction := volume.comap (Subtype.val : Fraction→ℝ)
instance : IsProbabilityMeasure uniformFraction where
  measure_univ := by
    let emb : MeasurableEmbedding (Subtype.val : Fraction → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [uniformFraction, emb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one]
variable {C M X : Type*} [Fintype C] [Fintype M] [Fintype X] [DecidableEq C] [DecidableEq M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass
      X]
/-- Threshold design with normalized age-dependent mark rows and a common lower bound on mark
masses. -/
structure Design (M : Type*) [Fintype M] (a : ℝ) where
  /-- Finite set of age thresholds across which emission rows may change. -/
  D : Finset ℝ
  /-- Age-dependent probability assigned to each emission mark. -/
  g : ℝ→M→ℝ
  prob : ∀ t,Prob (g t)
  meas : ∀ m,Measurable (fun t => g t m)
  cells : ∀ m,Cells D (fun r => g r m)
  low : ∀ m,a≤target g m
/-- Conditional marked-duration density from the design’s original emission rows. -/
def rawVisit {a : ℝ} (u : Design M a) (z : Marked M) := decorated (cond (target u.g) u.g) z
/-- Conditional marked-duration density after finite sampling and marginal recoloring. -/
def correctedVisit {a : ℝ} (u : Design M a) (B J : ℕ) (z : Marked M) :=
  decorated (cond (target u.g) (finalRow B J u.D u.g)) z
theorem choose_window_depth {F ε : ℝ} (he : 0 < ε) (hF : ε ≤ F) :
    ∃ J : ℕ,F*d J≤ε ∧ (2:ℝ)^J≤2*F/ε := by
  obtain ⟨k,lk,hk⟩ := exists_nat_pow_near (x:=F/ε) (y:=(2:ℝ)) ((one_le_div he).mpr hF) (by norm_num)
  refine ⟨k+1,?_,?_⟩
  · unfold d; simp only [one_div,inv_pow,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr;have h := (div_lt_iff₀ he).mp hk;linarith only [h]
  · rw [pow_succ];calc
      _ ≤ (F/ε)*2 := mul_le_mul_of_nonneg_right lk (by norm_num)
      _ = _ := by ring
theorem movie_error_scale {a W H : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (hH : 0 ≤ H) (J : ℕ) :
    let δ := ENNReal.ofReal (d J)
    let s := ENNReal.ofReal (1-d J)
    let e := ENNReal.ofReal (H*d J)
    e+(s*e+δ*(1+1))*ENNReal.ofReal (2+4*W/a)≤ENNReal.ofReal ((H+(H+2)*(2+4*W/a))*d J) := by
  dsimp only
  have hd : 0<d J := d_pos J
  have s : ENNReal.ofReal (1-d J)≤1 := by
    rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith [d_pos J])
  calc
    _ ≤ ENNReal.ofReal (H*d J)+(1*ENNReal.ofReal (H*d J)+ENNReal.ofReal
      (d J)*(1+1))*ENNReal.ofReal (2+4*W/a) := by gcongr
    _ = _ := by
      rw [show (H+(H+2)*(2+4*W/a))*d J=H*d J+(H*d J+d J*(1+1))*(2+4*W/a) by ring]
      simp only [one_mul,ENNReal.ofReal_add (by positivity : 0≤H*d J)
          (by positivity : 0≤(H*d J+d J*(1+1))*(2+4*W/a)),
        ENNReal.ofReal_mul (by positivity : 0≤H*d J+d J*(1+1)),
            ENNReal.ofReal_add (by positivity : 0≤H*d J) (by positivity : 0≤d J*(1+1)),
        ENNReal.ofReal_mul (d_pos J).le,ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1)
            (by norm_num : (0:ℝ)≤1),ENNReal.ofReal_one]
theorem cp7_window_tolerance {a H F W ε : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (u : C → Design M a) (hRaw : ∀ i, 2 * markAccuracyConstant (u i).D / a ≤ F)
    (hLoss : ∀ i, markAccuracyConstant (u i).D * (1 + 2 / a) / a ≤ H)
    (hScale : H + (H + 2) * (2 + 4 * W / a) ≤ F) (he : 0 < ε) (he1 : ε ≤ 1) (hF : ε ≤ F)
    (family : X → C) (mark : X → M) (r : X → ℝ≥0∞) (w : C → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (fib : ∀ i j, (∑ x, if family x = i ∧ mark x = j then r x else 0) = w i * ENNReal.ofReal (target
      (u i).g j))
    (K R : X → X → ℝ≥0∞) (hk : ∀ i, ∑ j, K i j = 1) (hr : ∀ i, ∑ j, R i j = 1) (color : X → Bool) :
    ∃ J : ℕ,(2:ℝ)^J≤2*F/ε ∧ ∀ B,2^(4*J)≤B →
      let p := fun z : Marked X => rawVisit (u (family z.1)) (mark z.1,z.2)
      let q := fun z : Marked X => correctedVisit (u (family z.1)) B J (mark z.1,z.2)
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
  let v i := cp7Rows (G i) (u i).prob (u i).meas ha (u i).low
  have eb i : ENNReal.ofReal (markAccuracyConstant
    (u i).D*d J*(1+2/a)/a)≤ENNReal.ofReal (H*d J) := by
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_right (hLoss i) (d_pos J).le using 1;ring
  let v' (i : C) : Rows M a (ENNReal.ofReal (H*d J)) := { v i with
    ordinary := fun m => ((v i).ordinary m).trans (eb i), weighted := fun m => ((v i).weighted
      m).trans (eb i) }
  let z := liftRows family mark r w hw v' fib
  have part : ENNReal.ofReal (1-d J)+ENNReal.ofReal (d J)=1 := by
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr (d_one _))
      (d_pos _).le,sub_add_cancel,ENNReal.ofReal_one]
  obtain ⟨P,Q,hP,hQ,h⟩ := normalized_movies z ha hW uniformFraction color K hk R hr _ _ part
  refine ⟨P,Q,hP,hQ,?_⟩;intro E hE
  obtain ⟨p,q,b,c⟩ := h E hE
  have b' := (movie_error_scale ha hW hH J).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hScale (d_pos J).le).trans small))
  exact ⟨p,q,b.trans (add_le_add_right b' _),c.trans (add_le_add_right b' _)⟩
end A62U12.Bridge
