/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitFaithfulExactLower
public import LeanPool.C149.C149PhysicalProfileSupremum
public import LeanPool.C149.C149.FiniteIndexTransport
public import LeanPool.C149.C149.UnflaggedMixture
public import LeanPool.C149.C003B.ConeBasics

/-! C149/C003-B DRE44: actual finite-time qubit profile lower bounds.
Sources: DRE39 (39.1), (39.16)--(39.19); DRE41 sections 2.4--2.5;
DRE44 Proposition 44.2; accepted NEW30 same-path faithful exact construction.
The full coherent supported exact/budget domain is NEW27's actual sSup domain.
A literal sum/product coordinate permutation preserves the ordinary input
Umegaki and exact helper; source floors derive genuine output boundedness.
Every fixed z and the compact max-over-z branch give eventual epsilon lower
bounds and extended-real liminf bounds, for arbitrary real-time requested paths.
No product-branch coefficient, full H equality, repeated-helper lower theorem,
xi=0 endpoint, scalar contact/anchor identity, or early-input upper is asserted. -/

@[expose] public section



noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.QubitFaithfulExactLower
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE41.InputUmegaki C149.DRE41.FixedOutputUmegaki
open C003B.QuantumEntropy C003B.PositiveTrace
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Literal coordinate equivalence from the fixed-witness sum index to the
finite-time profile's full coherent product index. -/
def labelCoordinates : (H ⊕ H) ≃ Fin 2 × H where
  toFun := coordinate
  invFun p := if p.1=0 then Sum.inl p.2 else Sum.inr p.2
  left_inv i := by cases i <;> simp [coordinate]
  right_inv p := by rcases p with ⟨i,x⟩; fin_cases i <;> simp [coordinate]

/-- Reindex both axes of a fixed-witness matrix to the full profile coordinates. -/
def toProfileMatrix (A : Matrix (H ⊕ H) (H ⊕ H) ℂ) :
    Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
  Matrix.reindex labelCoordinates labelCoordinates A

omit [Fintype H] [DecidableEq H] in
lemma toProfileMatrix_posDef {A : Matrix (H ⊕ H) (H ⊕ H) ℂ} (hA : A.PosDef) :
    (toProfileMatrix A).PosDef := by
  exact hA.submatrix labelCoordinates.symm.injective

omit [Fintype H] [DecidableEq H] in
lemma toProfileMatrix_marginal (A : Matrix (H ⊕ H) (H ⊕ H) ℂ) :
    C003B.TracialBinaryCQ.helperMarginal (toProfileMatrix A)=
      C149.DRE41.PhysicalWitness.helperMarginal A := by
  ext i j
  simp [C003B.TracialBinaryCQ.helperMarginal,toProfileMatrix,Matrix.reindex_apply,
    labelCoordinates,C149.DRE41.PhysicalWitness.helperMarginal,Fin.sum_univ_two]

lemma toProfileMatrix_entropy {A B : Matrix (H ⊕ H) (H ⊕ H) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    quantumRelEntropy (toProfileMatrix A) (toProfileMatrix B)=quantumRelEntropy A B :=
  C149.FiniteIndexTransport.quantumRelEntropy_reindex labelCoordinates hA hB

omit [Fintype H] [DecidableEq H] in
lemma toProfileMatrix_labelBlock (A : Matrix (H ⊕ H) (H ⊕ H) ℂ) (b : Fin 2) :
    C149.PhysicalHS.physicalLabelBlock (toProfileMatrix A) b=
      (if b=0 then A.submatrix Sum.inl Sum.inl else A.submatrix Sum.inr Sum.inr) := by
  fin_cases b <;> rfl

omit [Fintype H] [DecidableEq H] in
lemma toProfileMatrix_blockState (A B : Matrix H H ℂ) :
    C149.PhysicalHS.physicalLabelBlock (toProfileMatrix (blockState A B)) 0=A ∧
    C149.PhysicalHS.physicalLabelBlock (toProfileMatrix (blockState A B)) 1=B := by
  constructor <;> rfl

/-- A faithful exact-helper physical pair belongs to both actual supported
profile domains after only the literal coordinate permutation. -/
lemma faithful_exact_admissible (tau : Matrix H H ℂ) (mode : InputMode)
    (A B : Matrix (H ⊕ H) (H ⊕ H) ℂ)
    (hA : FaithfulWithMarginal A tau) (hB : FaithfulWithMarginal B tau)
    (x : ℝ) (hx : quantumRelEntropy A B = x) :
    ∃ P : PSDPair H, P ∈ admissiblePairs tau mode x ∧
      P.comparison=toProfileMatrix A ∧ P.reference=toProfileMatrix B := by
  let P : PSDPair H := ⟨toProfileMatrix A,toProfileMatrix B,
    (toProfileMatrix_posDef hA.1).posSemidef,(toProfileMatrix_posDef hB.1).posSemidef⟩
  have hs := C003B.TracialAllState.kernelSupported_of_posDef
    (A:=P.comparison) (toProfileMatrix_posDef hB.1)
  have he : extendedInputCost P=(x:EReal) := by
    apply (extendedInputCost_eq_finite_iff P x).mpr
    exact ⟨hs,(toProfileMatrix_entropy hA.1.isHermitian hB.1.isHermitian).trans hx⟩
  refine ⟨P,?_,rfl,rfl⟩
  refine ⟨(toProfileMatrix_marginal A).trans hA.2.2,
    (toProfileMatrix_marginal B).trans hB.2.2,?_⟩
  cases mode with
  | exact => exact he
  | budget => exact he.le


/-- Positive trace-one preparations lie below the identity. -/
lemma preparation_le_one (sigma : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : sigma.PosSemidef) (ht : trace sigma = 1) : sigma≤1 := by
  have h := C003B.ConeBasics.psd_le_trace_identity hs
  change (1-sigma).PosSemidef
  simpa [rTr,ht] using h

variable [Nonempty H]

omit [Nonempty H] in
/-- The actual output over the complete coherent supported profile domain has
an input-independent finite cap from the source preparation floors. -/
theorem noisyOutputValue_le_noiseCap (tau : Matrix H H ℂ)
    (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (mode : InputMode) (x : ℝ) (P : PSDPair H)
    (hP : P ∈ admissiblePairs tau mode x)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hs0 : sigma0.PosSemidef) (hs1 : sigma1.PosSemidef)
    (ht0 : trace sigma0 = 1) (ht1 : trace sigma1 = 1)
    (delta0 delta1 : ℝ) (hd0 : 0 < delta0) (hd1 : 0 < delta1)
    (hf0 : delta0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0)
    (hf1 : delta1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1) :
    noisyOutputValue sigma0 sigma1 P≤-Real.log (min delta0 delta1) := by
  let delta := min delta0 delta1
  have hd : 0<delta := lt_min hd0 hd1
  let B := lift (1 : Matrix (Fin 2) (Fin 2) ℂ) tau
  let R := preparedOutput sigma0 sigma1
    (C149.PhysicalHS.physicalLabelBlock P.comparison 0)
    (C149.PhysicalHS.physicalLabelBlock P.comparison 1)
  let S := preparedOutput sigma0 sigma1
    (C149.PhysicalHS.physicalLabelBlock P.reference 0)
    (C149.PhysicalHS.physicalLabelBlock P.reference 1)
  have hmarg (Q : Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
      (hQ : C003B.TracialBinaryCQ.helperMarginal Q=tau) :
      C149.PhysicalHS.physicalLabelBlock Q 0+
        C149.PhysicalHS.physicalLabelBlock Q 1=tau :=
    (C149.PhysicalHS.physicalLabelBlock_sum Q).trans hQ
  have hR : R≤B := by
    have h := add_le_add
      (lift_left_mono (preparation_le_one sigma0 hs0 ht0)
        (P.comparison_psd.submatrix (fun i : H => ((0 : Fin 2), i))))
      (lift_left_mono (preparation_le_one sigma1 hs1 ht1)
        (P.comparison_psd.submatrix (fun i : H => ((1 : Fin 2), i))))
    rw [← lift_right_add] at h
    change R ≤ lift 1 (C149.PhysicalHS.physicalLabelBlock P.comparison 0 +
      C149.PhysicalHS.physicalLabelBlock P.comparison 1) at h
    rwa [hmarg _ hP.1] at h
  have hS : delta • B≤S := by
    have h0 : delta • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0 :=
      (real_scalar_mono Matrix.PosSemidef.one (min_le_left delta0 delta1)).trans hf0
    have h1 : delta • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1 :=
      (real_scalar_mono Matrix.PosSemidef.one (min_le_right delta0 delta1)).trans hf1
    have h := add_le_add
      (lift_left_mono h0 (P.reference_psd.submatrix (fun i : H => ((0 : Fin 2), i))))
      (lift_left_mono h1 (P.reference_psd.submatrix (fun i : H => ((1:Fin 2),i))))
    rw [lift_left_smul,lift_left_smul,← smul_add,← lift_right_add] at h
    change delta • lift 1 (C149.PhysicalHS.physicalLabelBlock P.reference 0 +
      C149.PhysicalHS.physicalLabelBlock P.reference 1) ≤ S at h
    rwa [hmarg _ hP.2.1] at h
  have hfaith := admissible_noisy_outputs_faithful tau htau htauTrace mode x P hP
    sigma0 sigma1 ht0 ht1 delta0 delta1 hd0 hd1 hf0 hf1
  have hRfaith : C003B.QuantumEntropy.IsFaithfulDensity R := ⟨hfaith.1,hfaith.2.1⟩
  have hle : delta • R≤S := (real_scale_mono hd.le hR).trans hS
  have h := C149.UnflaggedMixture.quantumRelEntropy_reference_antitone R (delta • R) S
    hfaith.1.posSemidef (hfaith.1.smul hd) hfaith.2.2.1 hle
  rw [C149.UnflaggedMixture.quantumRelEntropy_scaled_self R hRfaith delta hd] at h
  exact h

omit [Nonempty H] in
/-- Every nonempty or empty exact/budget output set has a genuine upper bound;
no finite-time optimizer or limiting upper theorem is needed for the lower join. -/
theorem noisyOutputValues_bddAbove (tau : Matrix H H ℂ)
    (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (mode : InputMode) (x : ℝ)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hs0 : sigma0.PosSemidef) (hs1 : sigma1.PosSemidef)
    (ht0 : trace sigma0 = 1) (ht1 : trace sigma1 = 1)
    (delta0 delta1 : ℝ) (hd0 : 0 < delta0) (hd1 : 0 < delta1)
    (hf0 : delta0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0)
    (hf1 : delta1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1) :
    BddAbove (noisyOutputValues sigma0 sigma1 tau mode x) := by
  refine ⟨-Real.log (min delta0 delta1),?_⟩
  rintro y ⟨P,hP,rfl⟩
  exact noisyOutputValue_le_noiseCap tau htau htauTrace mode x P hP sigma0 sigma1
    hs0 hs1 ht0 ht1 delta0 delta1 hd0 hd1 hf0 hf1


/-- For every fixed closed-interval z and every arbitrary real-time requested
input x(T)/T→xi>0, the actual finite-time exact or budget profile is eventually
at least the literal G_z(xi), up to any positive tolerance. The witness is the
same faithful exact-input family from NEW30; boundedness is derived from noise.
This is a liminf lower statement, not an equality or an upper bound. -/
theorem fixedZ_physical_profile_lower
    (p q c alpha beta z xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      (noisyOutputValues (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau p q) mode (x T)).Nonempty ∧
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau p q) mode (x T)) ∧
      fixedZValue p q c alpha beta z xi-eps≤
        noisyProfile (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau p q) mode (x T)/T := by
  obtain ⟨t,ht0,htHalf,htz,htm,hin,hout,h,hh,hev,houtlim⟩ :=
    exists_fixedZ_faithful_exact p q c alpha beta z xi hp hq hqp hpq
      hc hc1 ha hab hzlo hzhi hxi sigma0 sigma1 hkappa hK hnoise x hx
  obtain ⟨htau,htauTrace⟩ := tau_faithful p q hp hq hpq
  intro eps heps
  have hlower := (tendsto_order.mp houtlim).1
    (fixedZValue p q c alpha beta z xi-eps) (sub_lt_self _ heps)
  filter_upwards [hev,hnoise,hlower,eventually_gt_atTop (0:ℝ)] with T hevT hnT hlT hT
  obtain ⟨P,hP,hPA,hPB⟩ := faithful_exact_admissible
    (C149.DRE44OnePlane.tau p q) mode _ _ hevT.2.1 hevT.2.2.1 (x T) hevT.2.2.2.1
  have hb := noisyOutputValues_bddAbove (C149.DRE44OnePlane.tau p q) htau htauTrace
    mode (x T) (sigma0 T) (sigma1 T) hnT.1 hnT.2.1 hnT.2.2.1 hnT.2.2.2.1
    (kappa*Real.exp (-T*alpha)) (kappa*Real.exp (-T*beta))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hnT.2.2.2.2.1 hnT.2.2.2.2.2.1
  have hvalue : noisyOutputValue (sigma0 T) (sigma1 T) P =
      quantumRelEntropy
        (comparisonOutput (C149.DRE44OnePlane.tau p q) (C149.DRE44OnePlane.C0 p q t)
          sigma0 sigma1 T)
        (physicalOutput (CFC.sqrt (C149.DRE44OnePlane.tau p q)) (C149.DRE44OnePlane.tau p q)
          (C149.DRE44OnePlane.F p q t) (C149.DRE44OnePlane.W p q t)
          (C149.DRE41.ExactInputCalibration.scaledRates (h T) (fun _ => rawRate0 p q alpha z xi))
          (C149.DRE41.ExactInputCalibration.scaledRates (h T) (fun _ => rawRate1 alpha z xi))
          sigma0 sigma1 T) := by
    rw [noisyOutputValue,hPA,hPB]
    rfl
  have hy : noisyOutputValue (sigma0 T) (sigma1 T) P ∈
      noisyOutputValues (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau p q) mode (x T) :=
    ⟨P,hP,rfl⟩
  refine ⟨⟨_,hy⟩,hb,?_⟩
  have hsup := div_le_div_of_nonneg_right (le_csSup hb hy) hT.le
  rw [hvalue] at hsup
  exact hlT.le.trans hsup


/-- Literal max-over-angle branch of DRE39 (39.1), defined independently of
physical optimization. The product branch is kept separate. -/
def angleMaximum (p q c alpha beta xi : ℝ) : ℝ :=
  sSup ((fun z => fixedZValue p q c alpha beta z xi) '' Set.Icc (4*p*q) 1)

lemma fixedZValue_continuousOn (p q c alpha beta xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) (hc1 : c < 1) :
    ContinuousOn (fun z => fixedZValue p q c alpha beta z xi) (Set.Icc (4*p*q) 1) := by
  let s := Set.Icc (4*p*q) 1
  have hden : ∀ z ∈ s, 1-c^2+c^2*z≠0 := by
    intro z hz
    have hz0 : 0≤z := le_trans (by positivity : 0≤4*p*q) hz.1
    have hc2 : c^2<1 := by nlinarith
    have hh := mul_nonneg (sq_nonneg c) hz0
    exact ne_of_gt (by linarith : 0<1-c^2+c^2*z)
  have hb : ContinuousOn (C149.DRE43LocalPhysicalObjective.bValue c) s := by
    unfold C149.DRE43LocalPhysicalObjective.bValue
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · exact hden
  have hm : ContinuousOn (C149.OnePlaneScalar.mPlus p q) s := by
    unfold C149.OnePlaneScalar.mPlus
    fun_prop
  unfold fixedZValue
  fun_prop

/-- A single fixed angle attains the literal closed-interval maximum. Thus a
moving maximizing angle or any uniformity in the witness parameter is unnecessary. -/
theorem exists_angleMaximum (p q c alpha beta xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ z ∈ Set.Icc (4*p*q) 1,
      fixedZValue p q c alpha beta z xi=angleMaximum p q c alpha beta xi := by
  have hd : 4*p*q≤1 := by nlinarith [sq_nonneg (p-q)]
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (4*p*q) 1).Nonempty from ⟨1,hd,le_rfl⟩)
    (fixedZValue_continuousOn p q c alpha beta xi hp hq hc hc1)
  have hmem : fixedZValue p q c alpha beta z xi ∈
      ((fun w => fixedZValue p q c alpha beta w xi) '' Set.Icc (4*p*q) 1) := ⟨z,hz,rfl⟩
  have hb : BddAbove ((fun w => fixedZValue p q c alpha beta w xi) '' Set.Icc (4*p*q) 1) := by
    refine ⟨fixedZValue p q c alpha beta z xi,?_⟩
    rintro y ⟨w,hw,rfl⟩
    exact hm hw
  refine ⟨z,hz,le_antisymm (le_csSup hb hmem) ?_⟩
  apply csSup_le ⟨_,hmem⟩
  rintro y ⟨w,hw,rfl⟩
  exact hm hw

/-- The actual exact/budget finite-time profile dominates the complete literal
max-over-z branch at every xi>0 and arbitrary real-time requested input path.
The separate product branch and full H equality are not asserted. -/
theorem angleMaximum_physical_profile_lower
    (p q c alpha beta xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      (noisyOutputValues (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau p q) mode (x T)).Nonempty ∧
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau p q) mode (x T)) ∧
      angleMaximum p q c alpha beta xi-eps≤
        noisyProfile (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau p q) mode (x T)/T := by
  obtain ⟨z,hz,hmax⟩ := exists_angleMaximum p q c alpha beta xi hp hq hpq hc.le hc1
  have h := fixedZ_physical_profile_lower p q c alpha beta z xi hp hq hqp hpq
    hc hc1 ha hab hz.1 hz.2 hxi sigma0 sigma1 hkappa hK hnoise x hx mode
  rwa [hmax] at h


/-- Extended-real liminf avoids imposing an extraneous boundedness assumption
on the normalized profile. The preceding theorem already derives each finite
physical supremum on the relevant tail. -/
lemma ereal_le_liminf_of_eventual_eps_lower (f : ℝ → ℝ) (L : ℝ)
    (h : ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop, L-eps≤f T) :
    (L:EReal)≤Filter.liminf (fun T => (f T:EReal)) atTop := by
  apply (le_liminf_iff').mpr
  intro y hy
  by_cases hybot : y=⊥
  · subst y
    exact Eventually.of_forall (fun _ => bot_le)
  · lift y to ℝ using ⟨ne_top_of_lt hy,hybot⟩
    have hy' : y<L := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [h (L-y) (sub_pos.mpr hy')] with T hT
    exact_mod_cast (show y≤f T by linarith)

/-- Literal fixed-z lower bound for the actual normalized physical sSup,
expressed as an extended-real liminf. No optimized profile limit is assumed. -/
theorem fixedZ_physical_profile_liminf
    (p q c alpha beta z xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    (fixedZValue p q c alpha beta z xi:EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau p q) mode (x T)/T:EReal)) atTop := by
  apply ereal_le_liminf_of_eventual_eps_lower
  intro eps heps
  filter_upwards [fixedZ_physical_profile_lower p q c alpha beta z xi hp hq hqp hpq
    hc hc1 ha hab hzlo hzhi hxi sigma0 sigma1 hkappa hK hnoise x hx mode eps heps]
    with T hT
  exact hT.2.2

/-- The literal max-over-angle branch is also a physical liminf lower bound.
The separate product branch is not part of this definition. -/
theorem angleMaximum_physical_profile_liminf
    (p q c alpha beta xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    (angleMaximum p q c alpha beta xi:EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau p q) mode (x T)/T:EReal)) atTop := by
  apply ereal_le_liminf_of_eventual_eps_lower
  intro eps heps
  filter_upwards [angleMaximum_physical_profile_lower p q c alpha beta xi hp hq hqp hpq
    hc hc1 ha hab hxi sigma0 sigma1 hkappa hK hnoise x hx mode eps heps] with T hT
  exact hT.2.2





end C149.DRE44.QubitPhysicalProfileLower
