/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.Projection

/-! Uncapped inverse entropy for the original physical W. Use the original
epsilon-to-the-sixth clock and moving-bin width, with no fitted rate premise. -/

@[expose] public section
namespace U12B145
open Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Path A62U12.Family
  U12B136 U12B143
open scoped ENNReal NNReal
noncomputable section


theorem sixth_grid_budget {W L R ε : ℝ} (T0 : 0 < L + R) (slack : L + R < W) (ε0 : 0 < ε)
    (ε1 : ε ≤ 1)
    (small : ε ≤ 1 / (2 * (errorConstant W (L + R) * (1 + 2 * Real.sqrt (L + R))) + 1)) :
    errorBudget (ε ^ 6) L R W ((L + R) / ε ^ 6).toNNReal ≤ ENNReal.ofReal (ε / 2) := by
  let T := L + R
  let c := errorConstant W T * (1 + 2 * Real.sqrt T)
  have C0 := (errorConstant_pos T0.le slack).le
  have c0 : 0 < c := by dsimp [c]; positivity [errorConstant_pos T0.le slack]
  have hh : 0 < ε ^ 6 := pow_pos ε0 _
  have h3 : ε ^ 3 ≤ 1 := pow_le_one₀ ε0.le ε1
  have h63 : ε ^ 6 ≤ ε ^ 3 := by
    rw [show ε ^ 6 = (ε ^ 3) * (ε ^ 3) by ring]
    exact mul_le_of_le_one_right (by positivity) h3
  have sq : Real.sqrt (T * ε ^ 6) = Real.sqrt T * ε ^ 3 := by
    rw [Real.sqrt_mul T0.le, show ε ^ 6 = (ε ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have shape : errorConstant W T * (ε ^ 6 + 2 * Real.sqrt (T * ε ^ 6)) ≤ c * ε ^ 3 := by
    rw [sq]
    calc
      _ ≤ errorConstant W T * (ε ^ 3 + 2 * (Real.sqrt T * ε ^ 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h63 _) C0
      _ = _ := by dsimp [c]; ring
  have hh' := (le_div_iff₀ (by positivity : 0 < 2 * c + 1)).mp small
  have p : c * ε ^ 3 ≤ ε / 2 := by
    have r : ε ^ 2 ≤ ε := by rw [pow_two]; exact mul_le_of_le_one_right ε0.le ε1
    have s : 2 * c * ε ^ 2 ≤ 1 := by
      have m := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2 * c)
      linarith only [m, hh', ε0]
    nlinarith only [mul_le_mul_of_nonneg_right s ε0.le]
  exact (exact_budget hh T0 slack).trans (ENNReal.ofReal_le_ofReal (shape.trans p))

/-- Additive loss `3+26/u` in the entropy estimate at guard width `u`. -/
def entropyLoss (u : ℝ) : ℝ := 3+(2/u)*13

theorem sixth_grid_loss {u ε : ℝ} (hu : 0 < u) (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    (2/u)*(1+Real.log (1/ε^6))+3≤entropyLoss u/Real.sqrt ε := by
  let t := Real.sqrt ε
  have t0 : 0<t := Real.sqrt_pos.mpr ε0
  have t1 : t≤1 := by change Real.sqrt ε≤1; simpa using Real.sqrt_le_sqrt ε1
  have inv : 1≤1/t := (one_le_div t0).mpr t1
  have p : Real.log ε=2*Real.log t := by
    calc
      _=Real.log (t^2) := congrArg Real.log (Real.sq_sqrt ε0.le).symm
      _=_ := by rw [Real.log_pow]; norm_num
  have l : Real.log (1/ε^6)=12*Real.log t⁻¹ := by
    rw [one_div,Real.log_inv,Real.log_pow,p,Real.log_inv]
    ring
  have logle : Real.log (1/ε^6)≤12/t := by
    rw [l]
    have r := Real.log_le_sub_one_of_pos (inv_pos.mpr t0)
    calc
      _≤12*(t⁻¹-1) := mul_le_mul_of_nonneg_left r (by norm_num)
      _≤_ := by rw [div_eq_mul_inv]; linarith
  calc
    _≤(2/u)*(13/t)+3/t := by
      apply add_le_add (mul_le_mul_of_nonneg_left _ (by positivity))
      · rw [show 3/t=3*(1/t) by ring]
        linarith
      · rw [show 13/t=1/t+12/t by ring]
        exact add_le_add inv logle
    _=_ := by unfold entropyLoss; ring

theorem log_loss_absorb {a D ε : ℝ} (D0 : 0 < D) (a0 : 0 < a) (ε0 : 0 < ε)
    (small : ε ≤ (a / (2 * D)) ^ 2) : D/Real.sqrt ε≤(a/2)/ε := by
  let t := Real.sqrt ε
  have t0 : 0<t := Real.sqrt_pos.mpr ε0
  have sq : t^2=ε := Real.sq_sqrt ε0.le
  have b := (Real.sqrt_le_iff).mpr ⟨div_nonneg a0.le (by positivity),small⟩
  have v := (le_div_iff₀ (by positivity : 0<2*D)).mp b
  have p : D*t≤a/2 := by dsimp only [t];linarith only [v]
  apply (le_div_iff₀ ε0).mpr
  change D/t*ε≤a/2
  rw [←sq,show D/t*t^2=D*t by field_simp]
  exact p

/-- Numerator formed from squared upper endpoint, per-guard weight and signal for the
inverse-cost bound. -/
def inverseNumerator (k : ℕ) (u v z c : ℝ) : ℝ :=
  (hi c)^2*perGuard k u v z c*signal k u v z c/64

/-- For the actual fixed W-movie, its TV tolerance forces order epsilon⁻¹
entropy, uniformly over native hidden state count, peak and crossing rates.
The resolution and moving-bin width are those in original S6 FOUNDATION §4. -/
theorem original_uncapped_W_lower (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    let L := reach k v z
    let W := L+outerR k u v z c
    ∃ εmax : ℝ,0<εmax ∧
    ∀ (ε : ℝ),0<ε→ε≤εmax→
      ∀ {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        (C : Rival X) (b : X→Bool) (P : Measure (RegularPath X)) [IsProbabilityMeasure P],
      hiddenLaw (rivalSkeleton C) (P.map Subtype.val) →
      eventTV ((idealFilm k c hc).map (readWindow id (-L) W))
        (P.map (readWindow b (-L) W ∘ Subtype.val))≤ENNReal.ofReal ε →
      (inverseNumerator k u v z c/2)/ε≤dissipation C := by
  intro L W
  let R := shortRight k u v z c
  let T := L+R
  let G := signal k u v z c
  let A := inverseNumerator k u v z c
  let D := entropyLoss u
  let K := errorConstant W T*(1+2*Real.sqrt T)
  let w := Real.log 2
  have w0 : 0<w := Real.log_pos (by norm_num)
  have G0 : 0<G := signal_pos k hu hv hz
  have m0 := perGuard_pos k hu hv hz (c:=c)
  have c0 : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have B0 : 0<hi c := by unfold hi;linarith only [c0,w0]
  have A0 : 0<A := by dsimp [A,inverseNumerator];positivity
  have D0 : 0<D := by dsimp [D,entropyLoss];positivity
  have ⟨L0,R0,slack,_⟩ := design_geometry k hc hu hv hz (s:=w/4) (by positivity)
    (by change w/4<w/2;linarith only [w0])
  have T0 : 0<T := add_pos_of_nonneg_of_pos L0 R0
  have K0 : 0<K := by
    have e : 0<errorConstant W T := errorConstant_pos T0.le slack
    dsimp [K]
    positivity
  let εmax : ℝ := min (1/4) (min (G*w/128)
    (min (G*hi c/64) (min (1/(2*K+1)) ((A/(2*D))^2))))
  have εmax0 : 0<εmax := by
    dsimp only [εmax]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (sq_pos_of_pos (div_pos A0 (by positivity))))))
  refine ⟨εmax,εmax0,?_⟩
  intro ε ε0 εsm X _ _ _ _ C b P pprob pl tv
  have ⟨eQuarter,eW,eB,eClock,eLoss⟩ : ε≤1/4 ∧ ε≤G*w/128 ∧ ε≤G*hi c/64 ∧
      ε≤1/(2*K+1) ∧ ε≤(A/(2*D))^2 := by simpa only [εmax,le_min_iff] using εsm
  have ε1 : ε≤1 := eQuarter.trans (by norm_num)
  have εHalf : ε<1/2 := eQuarter.trans_lt (by norm_num)
  let h := ε^6
  let s := 32*ε/G
  have s0 : 0<s := by unfold s;positivity
  have sw : s<Real.log 2/2 := by
    change 32*ε/G<w/2
    apply (div_lt_iff₀ G0).mpr
    nlinarith only [eW,mul_pos G0 w0]
  have sB : 2*s≤hi c := by
    change 2*(32*ε/G)≤hi c
    rw [←mul_div_assoc]
    apply (div_le_iff₀ G0).mpr
    nlinarith only [eB]
  have hh : 0<h := pow_pos ε0 6
  have h1 : h≤1 := pow_le_one₀ ε0.le ε1
  have W0 : 0≤W := T0.le.trans slack.le
  have nx : Nonempty X := by
    by_contra no
    let _ : IsEmpty X := not_nonempty_iff.mp no
    simpa using C.norm
  let seed := Classical.choice nx
  obtain ⟨Q,_,_,stat,uniq⟩ := rival_cadlag_law C seed
  have pstat : ∀ d,P.map (timeShift d)=P := by rw [uniq P pl];exact stat
  have tvG := original_W_projects_grid b P pstat k c hc L W0 hh tv
  let _ : IsProbabilityMeasure (P.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr pprob
  have clock := sixth_grid_budget T0 slack ε0 ε1 eClock
  have contrast : 16*(ε+2*(ε/2))≤signal k u v z c*s := by
    change _≤G*(32*ε/G)
    rw [show G*(32*ε/G)=32*ε by field_simp]
    linarith
  have bound := guarded_native_grid_price C b (P.map
    Subtype.val) pl k c hc u v z s hu hv hcut hz hshort
    s0 sw sB hh h1 ε0.le εHalf (by positivity : 0≤ε/2) contrast tvG clock
  have term : (hi c)^2*perGuard k u v z c/(2*s)=A/ε := by
    unfold s A inverseNumerator
    change _= (hi c)^2*perGuard k u v z c*G/64/ε
    field_simp
    ; ring
  rw [term] at bound
  have p := (sixth_grid_loss hu ε0 ε1).trans (log_loss_absorb D0 A0 ε0 eLoss)
  change (2/u)*(1+Real.log (1/h))+3≤(A/2)/ε at p
  have q : A/ε=(A/2)/ε+(A/2)/ε := by ring
  change (A/2)/ε≤dissipation C
  linarith only [bound,p,q]

end
end U12B145
