/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12FiniteWitness.NativeRobustMinimum

/-! Compact complete-visit comparison for the actual finite witness. The
comparison acts at genuine crossing-Palm entrances, not a physical
length-biased observation origin. -/

@[expose] public section
noncomputable section


namespace U12FiniteWitness
open Set Filter MeasureTheory
open A62U12.Ideal A62U12.Family A62U12.Mark A62U12.Bridge A62U12.Accuracy
  A62U12.Path A62U12.Palm A62U12.Physical A62U12.Window A62U12.Flow
open scoped ENNReal NNReal Topology

section RowLimit
variable (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
local notation "u" => s2 k c hc
local notation "a" => minMass k
local notation "ha" => minMass_pos k
local notation "cal" => s2_cal k c hc

private def targetHold (w : Reg k) : Measure ℝ :=
  (holding k c hc w).map (fun t : ℝ≥0 => (t:ℝ))

private instance (w : Reg k) : IsProbabilityMeasure (targetHold k c hc w) := by
  unfold targetHold
  infer_instance

private def nativeHold (T : NativeWordTier k c hc) (w : Reg k) : Measure ℝ :=
  actualDuration k u T.depth (2^(4*T.depth)) ha T.guarantees cal w

private instance (T : NativeWordTier k c hc) (w : Reg k) :
    IsProbabilityMeasure (nativeHold k c hc T w) := by
  unfold nativeHold
  infer_instance

private def rowCo (b : Bool) := markAccuracyConstant (u b).D*(1+2/a)/a
private def rowE (J : ℕ) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (rowCo k c hc b * d J)

private theorem real_native_hold (T : NativeWordTier k c hc) (w : Reg k) (F : ℝ → ℝ≥0∞)
    (mF : Measurable F) :
    (∫⁻ t, F t ∂nativeHold k c hc T w) =
      ∫⁻ t : ℝ≥0,
        timedRow k u T.depth (2 ^ (4 * T.depth)) ha T.guarantees cal (w, t) * F t ∂clockVol := by
  let A := T.machine
  have mq : Measurable (realRow A w) := (A62U12.Path.density_meas A w).ennreal_ofReal
  have rt (t : ℝ≥0) :
    timedRow k u T.depth (2 ^ (4 * T.depth)) ha T.guarantees cal (w, t) = realRow A w t :=
    (s2_timed_row k u T.depth _ ha T.guarantees cal w t).symm
  change (∫⁻ t, F t ∂(volume.restrict (Ioi 0)).withDensity (realRow A w)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mq mF]
  change (∫⁻ t in Ioi (0 : ℝ), realRow A w t * F t) = _
  simp_rw [rt]
  exact (clock_test (mq.mul mF)).symm

private theorem real_target_hold (w : Reg k) (F : ℝ → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ t,F t ∂targetHold k c hc w) =
      ∫⁻ t : ℝ≥0,idealVisit k u (w,t)*F t ∂clockVol := by
  unfold targetHold
  rw [lintegral_map mF measurable_coe_nnreal_real,holding_density,
    lintegral_withDensity_eq_lintegral_mul _ (A62U12.Ideal.density_meas k c hc w)
      (show Measurable (fun t : ℝ≥0 => F t) from mF.comp measurable_coe_nnreal_real)]
  rfl

private theorem literal_compared_rows (T : NativeWordTier k c hc) (w : Reg k) (F : ℝ → ℝ≥0∞)
    (mF : Measurable F) (one : ∀ t, F t ≤ 1) :
    let μ := nativeHold k c hc T w
    let ν := targetHold k c hc w
    (∫⁻ t, F t ∂μ) ≤ (∫⁻ t, F t ∂ν) + rowE k c hc T.depth w.1 ∧
      (∫⁻ t, F t ∂ν) ≤ (∫⁻ t, F t ∂μ) + rowE k c hc T.depth w.1 := by
  let _ (b : Bool) : MeasurableSpace (alphabet k b) := ⊤
  let _ (b : Bool) : MeasurableSingletonClass (alphabet k b) := ⟨fun _ => trivial⟩
  let rows := cp7Rows (T.guarantees w.1) (u w.1).prob (u w.1).meas ha (u w.1).low
  let m := readMark k w.1 w.2
  have fq (t : ℝ≥0) : idealVisit k u (w, t) = rows.f (m, t) := rfl
  have qq (t : ℝ≥0) :
    timedRow k u T.depth (2 ^ (4 * T.depth)) ha T.guarantees cal (w, t) = rows.q (m, t) := by
    let hw : ∀ i : Bool, 0 < (fun _ => (1 / 2 : ℝ)) i := fun _ => by norm_num
    let R := wordRegister k T.depth (fun i => (u i).g) cal
    have h :=
      combined_density (2 ^ (4 * T.depth)) T.depth (fun i => (u i).D) (fun i => (u i).g) ha
        T.guarantees (fun i => (u i).low) (fun _ => 1 / 2) hw R w (t : ℝ)
    exact congrArg ENNReal.ofReal (h.trans (physical_conditional ..))
  let L (t : ℝ≥0) := F t
  have bb : Measurable (fun t => rows.b (m, t)) := rows.mb.comp measurable_prodMk_left
  have e : (∫⁻ t, rows.b (m, t) ∂clockVol) ≤ rowE k c hc T.depth w.1 := by
    apply (rows.ordinary m).trans_eq
    unfold rowE rowCo
    congr 1
    ring
  dsimp only
  rw [real_native_hold k c hc T w F mF, real_target_hold k c hc w F mF]
  simp_rw [fq, qq]
  constructor
  · calc
      _ ≤ ∫⁻ t, rows.f (m, t) * L t + rows.b (m, t) ∂clockVol := by
        apply lintegral_mono
        intro t
        exact
          ((mul_le_mul_left (rows.qf (m, t)) (L t)).trans_eq (add_mul ..)).trans
            (add_le_add_right (by simpa using mul_le_mul_right (one t) (rows.b (m, t))) _)
      _ ≤ _ := by rw [lintegral_add_right _ bb]; exact add_le_add_right e _
  · calc
      _ ≤ ∫⁻ t, rows.q (m, t) * L t + rows.b (m, t) ∂clockVol := by
        apply lintegral_mono
        intro t
        exact
          ((mul_le_mul_left (rows.fq (m, t)) (L t)).trans_eq (add_mul ..)).trans
            (add_le_add_right (by simpa using mul_le_mul_right (one t) (rows.b (m, t))) _)
      _ ≤ _ := by rw [lintegral_add_right _ bb]; exact add_le_add_right e _

end RowLimit

private theorem product_row_bound {n : ℕ} (μ ν : Fin n → Measure ℝ) (ε : Fin n → ℝ≥0∞)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i (F : ℝ → ℝ≥0∞), Measurable F → (∀ x, F x ≤ 1) →
      (∫⁻ x, F x ∂μ i) ≤ (∫⁻ x, F x ∂ν i) + ε i)
    (f : (Fin n → ℝ) → ℝ≥0∞) (mf : Measurable f) (one : ∀ x, f x ≤ 1) :
    (∫⁻ x,f x ∂Measure.pi μ)≤(∫⁻ x,f x ∂Measure.pi ν)+∑ i,ε i := by
  induction n with
  | zero =>
    have e : μ=ν := funext fun i=>Fin.elim0 i
    simp [e]
  | succ n ih =>
    rw [snoc_lintegral μ f mf,snoc_lintegral ν f mf,Fin.sum_univ_castSucc,←add_assoc]
    let F (v : Fin n→ℝ) := ∫⁻ t,f (Fin.snoc v t) ∂ν (Fin.last n)
    have mF : Measurable F := (mf.comp measurable_snoc).lintegral_prod_right'
    have oneF (v : Fin n→ℝ) : F v≤1 := by
      exact (lintegral_mono (fun t => one (Fin.snoc v t))).trans_eq (by simp)
    have first (v : Fin n→ℝ) :
        (∫⁻ t,f (Fin.snoc v t) ∂μ (Fin.last n))≤F v+ε (Fin.last n) :=
      h (Fin.last n) _ ((mf.comp measurable_snoc).comp measurable_prodMk_left) (fun t=>one
        (Fin.snoc v t))
    calc
      _ ≤ ∫⁻ v,F v+ε (Fin.last n) ∂Measure.pi (fun i => μ i.castSucc) := lintegral_mono first
      _ ≤ _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
        exact add_le_add_left (ih (fun i=>μ i.castSucc) (fun i=>ν i.castSucc) (fun i=>ε i.castSucc)
          (fun i=>h i.castSucc) F mF oneF) _


section Tape
variable (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)

private theorem row_real_difference (T : NativeWordTier k c hc) (n : ℕ) (b : Bool)
    (x : Fin (n + 1) → Buffer k) (E : Set (Fin (n + 1) → ℝ)) (mE : MeasurableSet E) :
    let μ := Measure.pi (fun i => nativeHold k c hc T (on b (i : Fin (n+1)).val,x i))
    let ν := Measure.pi (fun i => targetHold k c hc (on b (i : Fin (n+1)).val,x i))
    |μ.real E-ν.real E| ≤ (∑ i : Fin (n+1),rowE k c hc T.depth (on b i.val)).toReal := by
  let μr (i : Fin (n+1)) := nativeHold k c hc T (on b i.val,x i)
  let νr (i : Fin (n+1)) := targetHold k c hc (on b i.val,x i)
  let err (i : Fin (n+1)) := rowE k c hc T.depth (on b i.val)
  let f := E.indicator (1:(Fin (n+1)→ℝ)→ℝ≥0∞)
  have mf : Measurable f := measurable_const.indicator mE
  have one (v : Fin (n+1)→ℝ) : f v≤1 := by by_cases H : v∈E <;> simp [f,H]
  have left := product_row_bound μr νr err
    (fun i g mg o=>(literal_compared_rows k c hc T _ g mg o).1) f mf one
  have right := product_row_bound νr μr err
    (fun i g mg o=>(literal_compared_rows k c hc T _ g mg o).2) f mf one
  have e (μ : Measure (Fin (n+1)→ℝ)) : (∫⁻ v,f v ∂μ) = μ E :=
    lintegral_indicator_one₀ mE.nullMeasurableSet
  rw [e,e] at left right
  have fin : (∑ i,err i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
  have l := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top (Measure.pi νr) E,fin⟩) left
  have r := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top (Measure.pi μr) E,fin⟩) right
  rw [ENNReal.toReal_add (measure_ne_top (Measure.pi νr) E) fin] at l
  rw [ENNReal.toReal_add (measure_ne_top (Measure.pi μr) E) fin] at r
  change |((Measure.pi μr) E).toReal-((Measure.pi νr) E).toReal|≤(∑ i,err i).toReal
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem d_zero : Tendsto d atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)

private theorem rowE_zero (T : ℕ → NativeWordTier k c hc)
    (deep : Tendsto (fun j => (T j).depth) atTop atTop) (b : Bool) :
    Tendsto (fun j => (rowE k c hc (T j).depth b).toReal) atTop (𝓝 0) := by
  have n : 0 ≤ rowCo k c hc b := by
    unfold rowCo
    have p := minMass_pos k
    have h : 0≤markAccuracyConstant (s2 k c hc b).D := by unfold markAccuracyConstant; positivity
    exact div_nonneg (mul_nonneg h (by positivity)) p.le
  have dlimit : Tendsto (fun j=>d (T j).depth) atTop (𝓝 0) := d_zero.comp deep
  have z : Tendsto (fun j => rowCo k c hc b*d (T j).depth) atTop (𝓝 0) := by
    simpa only [mul_zero] using dlimit.const_mul (rowCo k c hc b)
  have eq (j : ℕ) : (rowE k c hc (T j).depth b).toReal=rowCo k c hc b*d (T j).depth := by
    rw [rowE,ENNReal.toReal_ofReal (mul_nonneg n (d_pos _).le)]
  simpa only [eq] using z

private theorem product_hold_limit (T : ℕ → NativeWordTier k c hc)
    (deep : Tendsto (fun j => (T j).depth) atTop atTop)
    (n : ℕ) (b : Bool) (x : Fin (n + 1) → Buffer k)
    (E : Set (Fin (n + 1) → ℝ)) (mE : MeasurableSet E) :
    Tendsto (fun j => (Measure.pi (fun i => nativeHold k c hc (T j) (on b (i:Fin
      (n+1)).val,x i))).real E) atTop
      (𝓝 ((Measure.pi (fun i => targetHold k c hc (on b (i:Fin (n+1)).val,x i))).real E)) := by
  have err : Tendsto (fun j => (∑ i : Fin (n+1),rowE k c hc (T j).depth
    (on b i.val)).toReal) atTop (𝓝 0) := by
    have q (j : ℕ) :
        (∑ i : Fin (n+1),rowE k c hc (T j).depth (on b i.val)).toReal =
          ∑ i : Fin (n+1),(rowE k c hc (T j).depth (on b i.val)).toReal :=
      ENNReal.toReal_sum (fun _ _=>ENNReal.ofReal_ne_top)
    simp_rw [q]
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (s:=Finset.univ) (fun i : Fin (n+1) => fun _ => rowE_zero k c hc T deep
        (on b i.val)))
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  filter_upwards [err.eventually (Iio_mem_nhds ep)] with j hj
  rw [Real.dist_eq]
  exact (row_real_difference k c hc (T j) n b x E mE).trans_lt hj

private def oldCoeff (b : Bool) (n : ℕ) (x : Fin (n + 1) → Buffer k) : ℝ≥0∞ :=
  ENNReal.ofReal (unif (Buffer k)) * ∏ i : Fin n,
    ENNReal.ofReal (old (appendPerm (2*k+1) (Word k))
      (on b i.val,x i.castSucc) (on b i.succ.val,x i.succ))

private def newCoeff (T : NativeWordTier k c hc) (b : Bool) (n : ℕ) (x : Fin (n + 1) → Buffer k) :
    ℝ≥0∞ :=
  ENNReal.ofReal (unif (Buffer k)) * ∏ i : Fin n,
    ENNReal.ofReal ((T.machine).reg (on b i.val,x i.castSucc) (on b i.succ.val,x i.succ))

private theorem oldCoeff_exact (b : Bool) (n : ℕ) (x : Fin (n + 1) → Buffer k) :
    oldCoeff k b n x=blockMass k b (pad x) n := by
  unfold oldCoeff blockMass
  congr 1
  rw [Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i _
  simp [regAt,pad,show i.val < n+1 by omega,show i.val+1 < n+1 by omega,on]
  rfl

private theorem coeff_limit (T : ℕ → NativeWordTier k c hc)
    (deep : Tendsto (fun j => (T j).depth) atTop atTop)
    (b : Bool) (n : ℕ) (x : Fin (n + 1) → Buffer k) :
    Tendsto (fun j => (newCoeff k c hc (T j) b n x).toReal) atTop
      (𝓝 ((oldCoeff k b n x).toReal)) := by
  have lim (w v : Reg k) : Tendsto (fun j => (T j).machine.reg w v) atTop
      (𝓝 (old (appendPerm (2*k+1) (Word k)) w v)) := by
    let A := old (appendPerm (2*k+1) (Word k)) w v
    let D := cutRow (Buffer k) w v
    have h : Tendsto (fun j=>d (T j).depth) atTop (𝓝 0) := d_zero.comp deep
    have C : Tendsto (fun j => 1-d (T j).depth) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=1)).sub h
    change Tendsto (fun j => (1-d (T j).depth)*A+d (T j).depth*D) atTop (𝓝 A)
    simpa only [one_mul,zero_mul,add_zero] using (C.mul tendsto_const_nhds).add (h.mul
      tendsto_const_nhds)
  have exactNew (j : ℕ) :
      (newCoeff k c hc (T j) b n x).toReal =
        unif (Buffer k) * ∏ i : Fin n, (T j).machine.reg
          (on b i.val,x i.castSucc) (on b i.succ.val,x i.succ) := by
    unfold newCoeff
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (unif_pos (Buffer k)).le,ENNReal.toReal_prod]
    simp only [ENNReal.toReal_ofReal ((T j).machine.reg0 ..)]
  have exactOld :
      (oldCoeff k b n x).toReal =
        unif (Buffer k) * ∏ i : Fin n, old (appendPerm (2*k+1) (Word k))
          (on b i.val,x i.castSucc) (on b i.succ.val,x i.succ) := by
    unfold oldCoeff
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (unif_pos (Buffer k)).le,ENNReal.toReal_prod]
    simp only [ENNReal.toReal_ofReal (old_nonneg ..)]
  simp_rw [exactNew,exactOld]
  exact (tendsto_finsetProd (s:=Finset.univ) (fun i : Fin n => fun _ => lim _ _)).const_mul _

/-- Exactly the ideal uncut consecutive complete tape, beginning at a
specified crossing phase, represented in the same real-coordinate carrier
as the physical finite tape. -/
def idealRealDwellTape (b : Bool) (n : ℕ) : Measure (Fin (n+1)→ℝ) :=
  (atCross k c hc b).map (fun v (i : Fin (n+1)) => (v (i.val:ℤ):ℝ))

private theorem ideal_real_tape_apply (b : Bool) (n : ℕ) (E : Set (Fin (n + 1) → ℝ))
    (mE : MeasurableSet E) :
    idealRealDwellTape k c hc b n E =
      ∑ x : Fin (n+1)→Buffer k, oldCoeff k b n x *
        (Measure.pi (fun i => targetHold k c hc (on b i.val,x i))) E := by
  let G (v : Block n) (i : Fin (n+1)) := (v i:ℝ)
  have mG : Measurable G := Measurable.of_eval fun i =>
    measurable_coe_nnreal_real.comp (measurable_pi_apply i)
  have e : (fun (v : Lengths) (i : Fin (n+1)) => (v (i.val:ℤ):ℝ)) = G ∘ first n := rfl
  rw [idealRealDwellTape,e,←Measure.map_map mG (first_meas n),Measure.map_apply mG mE,
    block_measure k c hc b n,sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_apply,smul_eq_mul,← oldCoeff_exact k b n x,←Measure.map_apply mG mE]
  congr 1
  have m (i : Fin (n+1)) :
      Measurable (fun t : ℝ≥0 => (t:ℝ)) := measurable_coe_nnreal_real
  change ((Measure.pi (fun i : Fin (n+1) => holding k c hc (on b i.val,x i))).map G) E=_
  rw [Measure.pi_map_pi (fun i => (m i).aemeasurable)]
  rfl

/-- Unweighted, complete physical crossing-Palm tapes on the actual
calibrated finite CTMC converge eventwise for *every fixed measurable
tape gate* to the same true ideal complete tape. No stationarized age or
CP65 grid law substitutes for crossing-Palm mass. -/
theorem native_complete_tape_gate_limit (T : ℕ → NativeWordTier k c hc)
    (deep : Tendsto (fun j => (T j).depth) atTop atTop)
    (b : Bool) (n : ℕ) (E : Set (Fin (n + 1) → ℝ)) (mE : MeasurableSet E) :
    Tendsto (fun j =>
      (actualDwellTape k (s2 k c hc) (T j).depth (2^(4*(T j).depth)) (minMass_pos k)
        (T j).guarantees (s2_cal k c hc) n b).real E) atTop
      (𝓝 ((idealRealDwellTape k c hc b n).real E)) := by
  let N (j : ℕ) (x : Fin (n+1)→Buffer k) :=
    newCoeff k c hc (T j) b n x *
      (Measure.pi (fun i => nativeHold k c hc (T j) (on b i.val,x i))) E
  let O (x : Fin (n+1)→Buffer k) :=
    oldCoeff k b n x * (Measure.pi (fun i => targetHold k c hc (on b i.val,x i))) E
  have ne (j : ℕ) : (actualDwellTape k (s2 k c hc) (T j).depth (2^(4*(T j).depth)) (minMass_pos k)
        (T j).guarantees (s2_cal k c hc) n b) E = ∑ x,N j x := by
    rw [actualDwellTape,sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_apply,smul_eq_mul]
    rfl
  have nf (j : ℕ) (x : Fin (n+1)→Buffer k) : N j x≠⊤ := by
    apply ENNReal.mul_ne_top _ (measure_ne_top _ _)
    unfold newCoeff
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top
      (fun _ _ => ENNReal.ofReal_ne_top))
  have of (x : Fin (n+1)→Buffer k) : O x≠⊤ := by
    apply ENNReal.mul_ne_top _ (measure_ne_top _ _)
    unfold oldCoeff
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top
      (fun _ _ => ENNReal.ofReal_ne_top))
  have lim (x : Fin (n+1)→Buffer k) :
      Tendsto (fun j => (N j x).toReal) atTop (𝓝 ((O x).toReal)) := by
    simp only [N,O,ENNReal.toReal_mul]
    exact (coeff_limit k c hc T deep b n x).mul (product_hold_limit k c hc T deep n b x E mE)
  unfold Measure.real
  simp_rw [ne,ideal_real_tape_apply k c hc b n E mE]
  change Tendsto (fun j => (∑ x,N j x).toReal) atTop (𝓝 ((∑ x,O x).toReal))
  simp_rw [ENNReal.toReal_sum (fun i _ => nf _ i),ENNReal.toReal_sum (fun i _ => of i)]
  exact tendsto_finsetSum _ (fun i _=>lim i)

end Tape


section OriginalGate

/-- Last coordinate index of the original 4(k+1)-1 complete dwell packet. -/
def nativeGateDepth (k : ℕ) := U12B314.flankDim k+U12B314.forwardDim k-1

theorem gate_len (k : ℕ) : nativeGateDepth k+1=U12B314.flankDim k+U12B314.forwardDim k := by
  unfold nativeGateDepth
  exact Nat.sub_add_cancel (by
    have h : 0 < U12B314.forwardDim k := by unfold U12B314.forwardDim; omega
    omega)

/-- Reindex the gate vector for the concatenated flank and forward packet coordinates. -/
def nativeGatePacket (k : ℕ) (v : Fin (nativeGateDepth k + 1) → ℝ)
    (i : Fin (U12B314.flankDim k + U12B314.forwardDim k)) : ℝ :=
  v (Fin.cast (gate_len k).symm i)

private theorem nativeGatePacket_meas (k : ℕ) : Measurable (nativeGatePacket k) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

/-- The original outward even-parity test on each side and the central
duration bin. It reads the prescribed 2(k+1)+1 coordinates, even though
the chronological tape retains all intervening dwells. -/
def nativeParityTapeGate (k : ℕ) (D : Set ℝ) : Set (Fin (nativeGateDepth k+1)→ℝ) :=
  nativeGatePacket k ⁻¹' U12B220.symmetricBinGate (k:=k+1) (by omega) (U12B314.evenOutward k) D

private theorem parity_gate_meas (k : ℕ) {D : Set ℝ} (mD : MeasurableSet D) :
    MeasurableSet (nativeParityTapeGate k D) :=
  (nativeGatePacket_meas k) (U12B220.symmetricBinGate_measurable (by omega)
    (U12B314.even_outward_meas k) mD)

private theorem gate_phase (k : ℕ) : on true (-(U12B314.flankDim k:ℤ))=false := by
  have e : (U12B314.flankDim k:ℤ)=2*((k:ℤ)+1)-1 := by
    unfold U12B314.flankDim
    push_cast [Nat.cast_sub (by omega : 1≤2*(k+1))]
    ring
  rw [e]
  change (decide ((-(2*((k:ℤ)+1)-1)+1)%2=1):Bool)=false
  simp only [decide_eq_false_iff_not]
  omega

private theorem ideal_tape_gate (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (D : Set ℝ)
    (mD : MeasurableSet D) :
    (idealRealDwellTape k c hc false (nativeGateDepth k)).real (nativeParityTapeGate k D) =
      U12B220.observedBin (U12B303.idealPath k c hc) (k:=k+1) (by omega) (U12B314.evenOutward k) D
        (∫ f,U12B206.trueCount f ∂U12B303.idealPath k c hc) := by
  let P := U12B220.symmetricBinGate (k:=k+1) (by omega) (U12B314.evenOutward k) D
  have mP : MeasurableSet P :=
    U12B220.symmetricBinGate_measurable (by omega) (U12B314.even_outward_meas k) mD
  let G (v : Lengths) (i : Fin (nativeGateDepth k+1)) : ℝ := (v (i.val:ℤ):ℝ)
  have mG : Measurable G := Measurable.of_eval (fun i =>
    measurable_coe_nnreal_real.comp (measurable_pi_apply (i.val:ℤ)))
  have trans := (U12B303.reroot_measured k c hc true (-(U12B314.flankDim k:ℤ))).map_eq
  rw [gate_phase] at trans
  have e : nativeGatePacket k ∘ (G ∘ U12B303.reroot (-(U12B314.flankDim
    k:ℤ))) = U12B308.rootPacket (U12B314.flankDim k) (U12B314.forwardDim k) := by
    funext v i
    change (v ((i.val:ℤ)+(-(U12B314.flankDim k:ℤ))):ℝ) = (v ((i.val:ℤ)-(U12B314.flankDim k:ℤ)):ℝ)
    rw [sub_eq_add_neg]
  have q : (idealRealDwellTape k c hc false (nativeGateDepth k)).real (nativeParityTapeGate k D) =
      (atCross k c hc true).real (U12B308.rootPacket (U12B314.flankDim k)
        (U12B314.forwardDim k) ⁻¹' P) := by
    unfold Measure.real
    change ((atCross k c hc false).map G (nativeGatePacket k ⁻¹' P)).toReal = _
    rw [←trans,Measure.map_map mG (U12B303.reroot_meas _),
      Measure.map_apply (mG.comp (U12B303.reroot_meas _)) ((nativeGatePacket_meas k) mP)]
    change ((atCross k c hc true) ((nativeGatePacket k ∘ (G ∘ U12B303.reroot
      (-(U12B314.flankDim k:ℤ)))) ⁻¹' P)).toReal=_
    rw [e]
  rw [q,U12B220.observedBin,(U12B303.ideal_oriented_rate k c hc).2]
  change _=U12B216.wholeMean (U12B303.idealPath k c hc) (U12B314.flankDim k) (U12B314.forwardDim
    k) P/(1/2)
  rw [U12B308.ideal_whole_packet_mean k c hc (U12B314.flankDim k) (U12B314.forwardDim k) mP]
  ring

/-- Original parity/bin probability under the actual stationary native
crossing-Palm tape of one calibrated finite tier. -/
def nativeTierParityMass {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (D : Set ℝ) : ℝ :=
  (actualDwellTape k (s2 k c hc) T.depth (2^(4*T.depth)) (minMass_pos k)
    T.guarantees (s2_cal k c hc) (nativeGateDepth k) false).real (nativeParityTapeGate k D)

/-- The actual calibrated finite witness exhibits the precise original
early/late parity signal, not an arbitrary dependence proxy or a
different clock. For sufficiently deep tiers the early bin is strictly
less frequent than the equal-width later bin. -/
theorem physical_parity_bins_converge (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (T : ℕ → NativeWordTier k c hc) (deep : Tendsto (fun j => (T j).depth) atTop atTop) :
    let x (j : ℕ) := nativeTierParityMass (T j) (Ioc c (hi c))
    let y (j : ℕ) := nativeTierParityMass (T j) (Ioc (hi c) (hi c+Real.log 2))
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 (Real.exp (-c)/16)) ∧
      ∀ᶠ j in atTop, x j<y j := by
  have lim (D : Set ℝ) (mD : MeasurableSet D) := native_complete_tape_gate_limit k c hc T deep
    false (nativeGateDepth k) (nativeParityTapeGate k D) (parity_gate_meas k mD)
  have x := lim (Ioc c (hi c)) measurableSet_Ioc
  have y := lim (Ioc (hi c) (hi c+Real.log 2)) measurableSet_Ioc
  obtain ⟨z,p⟩ := U12B314.native_cp54_all_degree_signal k c hc
  rw [ideal_tape_gate k c hc _ measurableSet_Ioc,z] at x
  rw [ideal_tape_gate k c hc _ measurableSet_Ioc,p] at y
  exact ⟨x,y,x.eventually_lt y (by positivity)⟩


private theorem exp_gate_bin (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (A62U12.Stopped.waitLaw 1).real (Ioc a b)=Real.exp (-a)-Real.exp (-b) := by
  let M:=A62U12.Stopped.waitLaw 1
  let _ : IsProbabilityMeasure M := A62U12.Stopped.wait_probability (by norm_num)
  have e : Ioi a=Ioc a b ∪ Ioi b := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro h
      by_cases p : x≤b
      · exact Or.inl ⟨h,p⟩
      · exact Or.inr (lt_of_not_ge p)
    · rintro (h|h)
      · exact h.1
      · exact hab.trans_lt h
  have dis : Disjoint (Ioc a b) (Ioi b) := disjoint_left.mpr (fun _ hx hy=>hy.not_ge hx.2)
  have h := congrArg ENNReal.toReal (show M (Ioi a) = M (Ioc a b)+M (Ioi b) by
    rw [e,measure_union dis measurableSet_Ioi])
  rw [ENNReal.toReal_add (measure_ne_top M _) (measure_ne_top M _)] at h
  change (A62U12.Stopped.waitLaw 1 (Ioi a)).toReal =
    (A62U12.Stopped.waitLaw 1 (Ioc a b)).toReal+(A62U12.Stopped.waitLaw 1 (Ioi b)).toReal at h
  rw [A62U12.Stopped.wait_tail (by norm_num) ha,
    A62U12.Stopped.wait_tail (by norm_num) (ha.trans hab),
    ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  unfold Measure.real
  simp only [neg_mul,one_mul] at h
  linarith

private theorem independent_bin_order (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    (A62U12.Stopped.waitLaw 1).real (Ioc (hi c) (hi c+Real.log 2)) ≤
      (A62U12.Stopped.waitLaw 1).real (Ioc c (hi c)) := by
  have c0 := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have ln := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have ch : c≤hi c := le_add_of_nonneg_right ln
  have h : Real.exp (-(Real.log 2))=(1/2:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [exp_gate_bin _ _ (c0.trans ch) (le_add_of_nonneg_right ln),exp_gate_bin _ _ c0 ch]
  simp only [hi,neg_add,Real.exp_add,h]
  linarith [Real.exp_pos (-c)]

/-- Independence of the tested flanking coordinates and an Exp(1)
central duration would give a single nonnegative flank-gate factor
multiplying both central-bin masses. The literal finite physical
parity gate eventually rules out this product factorization. -/
theorem physical_parity_not_product (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (T : ℕ → NativeWordTier k c hc) (deep : Tendsto (fun j => (T j).depth) atTop atTop) :
    ∀ᶠ j in atTop, ¬∃ p : ℝ, 0≤p ∧
      nativeTierParityMass (T j) (Ioc c (hi c)) =
        p*(A62U12.Stopped.waitLaw 1).real (Ioc c (hi c)) ∧
      nativeTierParityMass (T j) (Ioc (hi c) (hi c+Real.log 2)) =
        p*(A62U12.Stopped.waitLaw 1).real (Ioc (hi c) (hi c+Real.log 2)) := by
  filter_upwards [(physical_parity_bins_converge k c hc T deep).2.2] with n h
  rintro ⟨p,pp,x,y⟩
  rw [x,y] at h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (independent_bin_order c hc) pp)) h

/-- Original finite witness with the prescribed nonconsecutive
2(k+1)+1 parity dependence on the same stationary physical sequence as
whole-film reversal, TV on every fixed window to the ideal suspension,
and arbitrary all-rival robust minimum. -/
theorem same_native_witness_prescribed_gate (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    ∃ T : ℕ → NativeWordTier k c hc,
      ∃ H : ∀ j, Measure (RegularPath (Site (T j).machine)),
        ∃ prob : ∀ j, IsProbabilityMeasure (H j),
          (∀ j,
              hiddenLaw (physicalSkeleton (T j).machine (T j).mass_one)
                ((H j).map Subtype.val)) ∧
            (∀ j d, (H j).map (timeShift d) = H j) ∧
              (∀ j,
                  (((H j).map Subtype.val).map (fun f t => (T j).color (f t))).map backwards =
                    ((H j).map Subtype.val).map (fun f t => (T j).color (f t))) ∧
                (∀ d W : ℝ,
                    0 ≤ W →
                      Tendsto
                        (fun j =>
                          eventTV ((idealFilm k c hc).map (readWindow id d W))
                            ((H j).map (readWindow (T j).color d W ∘ Subtype.val)))
                        atTop (𝓝 0)) ∧
                  let P (j : ℕ) :=
                    U12B232.liftCanonical (@nativeTierObservation k c hc (T j) (H j) (prob j))
                  (∀ j,
                      nativeRobustMinimum (P j) ≤ nativeExactMinimum (P j) ∧
                        nativeExactMinimum (P j) < ⊤) ∧
                    (∀ b : ℝ≥0∞, b < ⊤ → ∀ᶠ j in atTop, b < nativeRobustMinimum (P j)) ∧
                      Tendsto (fun j => nativeTierParityMass (T j) (Ioc c (hi c))) atTop
                          (𝓝 0) ∧
                        Tendsto
                            (fun j =>
                              nativeTierParityMass (T j) (Ioc (hi c) (hi c + Real.log 2)))
                            atTop (𝓝 (Real.exp (-c) / 16)) ∧
                          (∀ᶠ j in atTop,
                            ¬∃ p : ℝ,
                                0 ≤ p ∧
                                  nativeTierParityMass (T j) (Ioc c (hi c)) =
                                      p * (A62U12.Stopped.waitLaw 1).real (Ioc c (hi c)) ∧
                                    nativeTierParityMass (T j)
                                        (Ioc (hi c) (hi c + Real.log 2)) =
                                      p *
                                        (A62U12.Stopped.waitLaw 1).real
                                          (Ioc (hi c) (hi c + Real.log 2))) := by
  obtain ⟨T, H, prob, law, stat, rev, window, finite, robust⟩ :=
    same_native_witness_robust_cost k c hc
  have depth := native_word_depth_of_robust_divergence T H prob law robust
  obtain ⟨x, y, _⟩ := physical_parity_bins_converge k c hc T depth
  exact
    ⟨T, H, prob, law, stat, rev, window, finite, robust, x, y,
      physical_parity_not_product k c hc T depth⟩

end OriginalGate

end U12FiniteWitness
