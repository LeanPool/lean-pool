/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalCapacity
public import LeanPool.BeurlingHelson.FourierStandardizedHistory
public import LeanPool.BeurlingHelson.FourierActualScan
public import LeanPool.BeurlingHelson.FourierConcreteTerminal
public import LeanPool.BeurlingHelson.LogLift

/-! # Clipping budgets and base weights by depth -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalDepth
open scoped BigOperators
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierConcreteGates FourierMaskList
open FourierDiagonalCapacity FourierDiagonalCovariance FourierDiagonalMixture
    FourierDiagonalProducts FourierStandardizedHistory
open FourierSmoothSelfCharge FourierSmoothGate FourierListCompression FourierListTermination
    FourierMassDrop FourierActualScan
open FourierHitCover WeakVarianceCore WeakMeasureCore StrongEntropySelector FourierStrongComposition

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The clipping error per row, `(levelCap M + 1) * diagonalClip M`. -/
def rowClip (M : ℝ) : ℝ := ((levelCap M:ℝ)+1)*diagonalClip M
/-- The clipping error accumulated at depth `d`, namely `d * diagonalQ0 M * rowClip M`. -/
def depthClip (M : ℝ) (d : ℕ) : ℝ := (d:ℝ)*(diagonalQ0 M:ℝ)*rowClip M

/-- Conditions on a base weight at depth `d`: unit bounds, value one at zero, mass at most `M -
d/20`, and a witness. -/
structure DepthBase (M c : ℝ) (d : ℕ) (base : ℝ → ℝ) : Prop where
  measurable : Measurable base
  bounds : unitBound base
  atzero : base 0=1
  mass : (∫ x,base x ∂ν)≤M-(d:ℝ)/20
  witness : StdRawWitness ν (diagonalLambda M c/M) (depthClip M d) (fun x=>(base x:ℂ))

theorem rowClip_nonneg (M : ℝ) (hM : 1 ≤ M) : 0≤rowClip M :=
  mul_nonneg (by positivity) (diagonalClip_pos M hM).le

theorem depthClip_nonneg (M : ℝ) (d : ℕ) (hM : 1 ≤ M) : 0≤depthClip M d :=
  mul_nonneg (by positivity) (rowClip_nonneg M hM)

theorem depthClip_add_budget (M : ℝ) (d : ℕ) (hM : 1 ≤ M) (hd : d ≤ diagonalDepth M) :
    depthClip M d+(diagonalQ0 M:ℝ)*rowClip M≤m8delta M/10 := by
  have heq : ((diagonalDepth M:ℝ)+1)*(diagonalQ0 M:ℝ)*rowClip M=m8delta M/10:=by
    unfold rowClip
    have H:=diagonal_clip_budget M
    unfold diagonalP at H
    push_cast at H
    linarith only [H]
  unfold depthClip at *
  have hdc : (d:ℝ)≤(diagonalDepth M:ℝ):=by exact_mod_cast hd
  have hpos : 0≤(diagonalQ0 M:ℝ)*rowClip M:=by
    exact mul_nonneg (by positivity) (rowClip_nonneg M hM)
  have H := mul_le_mul_of_nonneg_right hdc hpos
  nlinarith only [H,heq]

theorem depthClip_le_one (M : ℝ) (d : ℕ) (hM : 1 ≤ M) (hd : d ≤ diagonalDepth M) :
    depthClip M d≤1 := by
  have H:=depthClip_add_budget M d hM hd
  have hD:=m8delta_le_one M hM
  have hp := mul_nonneg (by positivity : 0≤(diagonalQ0 M:ℝ)) (rowClip_nonneg M hM)
  linarith

omit [IsFiniteMeasure ν] in
theorem depth_base_zero (M c : ℝ) (hν : ν.real Set.univ ≤ M) : DepthBase ν M c 0 (fun _=>1) := by
  refine ⟨measurable_const,fun _=>by norm_num,rfl,?_,?_⟩
  · simpa [integral_const,smul_eq_mul] using hν
  · have H:=std_raw_one ν (diagonalLambda M c/M)
    simpa [depthClip] using H

omit [IsFiniteMeasure ν] in
theorem depth_base_vacuous (M c : ℝ) (_hM : 1 ≤ M) (base : ℝ → ℝ) :
    ¬DepthBase ν M c (diagonalDepth M) base := by
  intro H
  have hp : 0≤∫ x,base x ∂ν:=integral_nonneg (fun x=>(H.bounds x).1)
  have hD : 20*M<(diagonalDepth M:ℝ):=by
    unfold diagonalDepth
    push_cast
    exact Nat.lt_floor_add_one _
  linarith [H.mass]

theorem diagonal_lam_small (M c : ℝ) (hM : 1 ≤ M) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 6) :
    2*diagonalLambda M c≤1/1000 := by
  unfold diagonalLambda
  have hm : 0<M:=by linarith
  have hsq : c^2≤(1/10^6:ℝ)^2:=(sq_le_sq₀ hc (by norm_num)).mpr hc1
  calc
    _ = c^2/M^2:=by field_simp
    _ ≤ (1/10^6:ℝ)^2/M^2:=div_le_div_of_nonneg_right hsq (sq_nonneg _)
    _ ≤ (1/10^6:ℝ)^2/1:=div_le_div_of_nonneg_left (by positivity) (by norm_num) (one_le_pow₀ hM)
    _ ≤ _ := by norm_num

theorem diagonal_seam (M : ℝ) (hM : 1 ≤ M) : 2*M*m8delta M≤1/50 := by
  have hm : 0<M:=by linarith
  unfold m8delta
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have hpow : M≤M^4:=by simpa using (pow_le_pow_right₀ hM (show 1≤(4:ℕ) by omega))
  nlinarith only [hpow,hm]

theorem rawRow_from_history (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (base : ℝ → ℝ) (L : List MaskRow)
    (hL : MaskListGood ν base M (1 / 20) (m8eta M) L)
    (hW : StdCommonWitnessed ν M (diagonalLambda M c) (diagonalClip M) L) (i : Fin L.length) :
    StdRawWitness ν (diagonalLambda M c/M) (rowClip M) (fun x=>((L.get i).mask x:ℂ)) := by
  obtain ⟨α,β,fα,fβ,hRows⟩:=hW
  let : Fintype α:=fα
  let : Fintype β:=fβ
  obtain ⟨p,q,s,H⟩:=hRows _ (List.get_mem L i)
  have hlam : 0≤diagonalLambda M c:=(diagonalLambda_pos M c hM hc).le
  have he : 0≤diagonalClip M:=(diagonalClip_pos M hM).le
  have hm : 0<M:=by linarith
  have Hraw:=std_row_raw ν M (diagonalLambda M c) (diagonalClip M) hm hlam he (L.get i) p q s H
  apply std_raw_mono ν _ _ _ (by positivity) (by positivity) _ _ Hraw
  have hcap: ((L.get i).level:ℝ)≤(⌊M/m8eta M⌋₊:ℝ):=by
      exact_mod_cast
        (hL.each _ (List.get_mem L i)).cap
  unfold rowClip levelCap
  push_cast
  apply mul_le_mul_of_nonneg_right _ he
  linarith

theorem child_depth_base (M c : ℝ) (d : ℕ) (hM : 1 ≤ M) (hc : 0 < c)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base)
    (L : List MaskRow) (hL : MaskListGood ν base M (1 / 20) (m8eta M) L)
    (hW : StdCommonWitnessed ν M (diagonalLambda M c) (diagonalClip M) L)
    (K : Finset (Fin L.length)) (hK : K.Nonempty) (hcard : K.card ≤ diagonalQ0 M) :
    DepthBase ν M c (d+1) (rawMask base L K) := by
  have hw (i : Fin L.length):unitBound (L.get i).mask:=(hL.each _ (List.get_mem L i)).bounds
  have hwm (i : Fin L.length):Measurable
      (L.get i).mask:=(hL.each _ (List.get_mem L i)).cont.measurable
  have hw0 (i : Fin L.length):(L.get i).mask 0=1:=(hL.each _ (List.get_mem L i)).atzero
  refine ⟨rawMask_measurable base L K B.measurable hwm,rawMask_bounds base L K B.bounds hw,?_,?_,?_⟩
  · rw [rawMask,B.atzero,one_mul]
    calc
      _=∏ i∈K,(1:ℝ):=Finset.prod_congr rfl (fun i _=>hw0 i)
      _=1:=by simp
  · have hdrop (i : Fin L.length):1/20≤actualDrop ν base L ∅ i := by
      unfold actualDrop
      rw [rawMask_empty]
      exact (hL.each _ (List.get_mem L i)).drop
    have hm := actualChild_mass ν base L (1/20) K hK B.measurable hwm B.bounds hw hdrop
    unfold actualMass at hm
    rw [rawMask_empty] at hm
    push_cast
    linarith only [hm,B.mass]
  · have hk : 0≤diagonalLambda M c/M:=by positivity [diagonalLambda_pos M c hM hc]
    have hclip:=rowClip_nonneg M hM
    have he0:=depthClip_nonneg M d hM
    have hprod:=std_raw_finset_product ν _ _ hk hclip K (fun i y=>((L.get i).mask y:ℂ))
      (fun i _=>rawRow_from_history ν M c hM hc base L hL hW i)
    have H:=std_raw_mul ν _ (depthClip M d) ((K.card:ℝ)*rowClip M) hk he0 (by positivity)
      (fun y=>(base y:ℂ)) (fun y=>∏ i∈K,((L.get i).mask y:ℂ)) B.witness hprod
    have hRaw : StdRawWitness ν (diagonalLambda M c/M) (depthClip M d+(K.card:ℝ)*rowClip M)
        (fun y=>(rawMask base L K y:ℂ)) := by
      simpa only [rawMask,Complex.ofReal_mul,Complex.ofReal_prod] using H
    apply std_raw_mono ν _ _ _ hk (by positivity) _ _ hRaw
    have hc0 : (K.card:ℝ)≤(diagonalQ0 M:ℝ):=by exact_mod_cast hcard
    have H' := mul_le_mul_of_nonneg_right hc0 hclip
    unfold depthClip
    push_cast
    nlinarith only [H']

theorem depth_accepted_rank (M c : ℝ) (d : ℕ) (_hM : 1 ≤ M) (base : ℝ → ℝ)
    (B : DepthBase ν M c d base) (L : List MaskRow)
    (hL : MaskListGood ν base M (1 / 20) (m8eta M) L) (A : Finset (Fin L.length)) :
    (accepted ν base L (1/20) A).card≤diagonalDepth M := by
  have hw (i : Fin L.length):unitBound (L.get i).mask:=(hL.each _ (List.get_mem L i)).bounds
  have hwm (i : Fin L.length):Measurable
      (L.get i).mask:=(hL.each _ (List.get_mem L i)).cont.measurable
  have hdrop (i : Fin L.length):1/20≤actualDrop ν base L ∅ i := by
    unfold actualDrop
    rw [rawMask_empty]
    exact (hL.each _ (List.get_mem L i)).drop
  have hm : actualMass ν base L ∅≤M:=by
    unfold actualMass
    rw [rawMask_empty]
    linarith [B.mass,Nat.cast_nonneg (α:=ℝ) d]
  have H:=accepted_mass_rank ν base L (1/20) M A (by norm_num) B.measurable hwm B.bounds hw hm hdrop
  have hD : 20*M<(diagonalDepth M:ℝ):=by
    unfold diagonalDepth
    push_cast
    exact Nat.lt_floor_add_one _
  have H' : ((accepted ν base L (1/20) A).card:ℝ)≤(diagonalDepth M:ℝ):=by linarith
  exact_mod_cast H'

theorem depth_base_signal_good (M c : ℝ) (d : ℕ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hd : d ≤ diagonalDepth M) (hν : ν.real Set.univ ≤ M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base) (x : ℝ) :
    3/4≤‖rawSignal ν θ base x‖ ∧ ‖rawSignal ν θ base x‖≤1 := by
  have hm : 0<M:=by linarith
  have hlam := (diagonalLambda_pos M c hM hc).le
  obtain ⟨τ,fτ,p,s,hp,hp1,hmean,hStrong⟩:=std_raw_two_budget ν M (diagonalLambda M c)
      (depthClip M d)
    hm hlam (depthClip_nonneg M d hM) (depthClip_le_one M d hM hd) (fun y=>(base y:ℂ)) B.witness
  let : Fintype τ := fτ
  have hWeak := strongWeak_to_mweak ν p (fun t=>χ (s t)) M (2*diagonalLambda M c) hν hStrong
  have H:=raw_global_goodness ν θ p s x (2*diagonalLambda M c) hθm hθ hp hp1 hunit hWeak
  rw [hmean] at H
  have hsmall:=diagonal_lam_small M c hM hc.le hc1
  constructor
  · change 3/4≤‖maskedFourier ν θ (fun y=>(base y:ℂ)) x‖
    by_contra! hh
    nlinarith [norm_nonneg (maskedFourier ν θ (fun y=>(base y:ℂ)) x)]
  · unfold rawSignal
    rw [←hmean,masked_witness_mean ν θ p s x hθm hθ]
    unfold cmean
    calc
      _ ≤ ∑ t,‖(p t:ℂ)*maskedFourier ν θ (fun _=>1) (x+s t)‖:=norm_sum_le _ _
      _ = ∑ t,p t := by
        apply Finset.sum_congr rfl
        intro t _
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp t),hunit,mul_one]
      _ = 1 := hp1

theorem depth_base_phase_exists (M c : ℝ) (d : ℕ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hd : d ≤ diagonalDepth M) (hν : ν.real Set.univ ≤ M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base) :
    ∃ p : ℝ→ℝ,UniformContinuous p ∧
      (∀ x,rawSignal ν θ base x=(‖rawSignal ν θ base x‖:ℂ)*phaseExp (p x)) ∧
      (∀ x,3/4≤‖rawSignal ν θ base x‖) ∧ (∀ x,‖rawSignal ν θ base x‖≤2) := by
  have hgood (x : ℝ):=depth_base_signal_good ν M c d hM hc hc1 hd hν θ hθm hθ hunit base B x
  have hUC : UniformContinuous (rawSignal ν θ base):=maskedFourier_uniformContinuous ν θ _
    hθm (Complex.measurable_ofReal.comp B.measurable) hθ
    (fun x=>by rw [Complex.norm_real,Real.norm_of_nonneg (B.bounds x).1];exact (B.bounds x).2)
  have hne (x : ℝ):rawSignal ν θ base x≠0:=norm_pos_iff.mp
      ((by norm_num : (0:ℝ)<3/4).trans_le (hgood x).1)
  obtain ⟨p,hp,harg⟩:=continuous_argument_real (rawSignal ν θ base) hUC.continuous hne
  have hpUC:=uniform_nonzero_signal_phase p (rawSignal ν θ base) hp hUC (3/4) (by norm_num)
    (fun x=>(hgood x).1) harg
  refine ⟨p,hpUC,?_,fun x=>(hgood x).1,fun x=>(hgood x).2.trans (by norm_num)⟩
  intro x
  have hden : (‖rawSignal ν θ base x‖:ℂ)≠0:=by exact_mod_cast (norm_pos_iff.mpr (hne x)).ne'
  have H := (eq_div_iff hden).mp (harg x)
  change phaseExp (p x)*(‖rawSignal ν θ base x‖:ℂ)=rawSignal ν θ base x at H
  simpa only [mul_comm] using H.symm

theorem diagonalJ_ge_depth (M c : ℝ) (hM : 1 ≤ M) : diagonalDepth M≤diagonalJ M c := by
  have hη : M/m8eta M=100000*M^2:=by unfold m8eta;field_simp
  have hlevels : diagonalDepth M≤levelCap M := by
    unfold diagonalDepth levelCap
    rw [hη]
    apply Nat.add_le_add_right
    apply Nat.floor_le_floor
    nlinarith
  have hR : 1≤diagonalR M c:=stdCompressCapacity_pos M _ _
  unfold diagonalJ
  exact hlevels.trans (by simpa using Nat.mul_le_mul_left (levelCap M) hR)

theorem diagonalB_enough (M c : ℝ) (hM : 1 ≤ M) (J : ℕ) (hJ : J ≤ diagonalJ M c) :
    ((diagonalDepth M:ℝ)+1)*((J:ℝ)+1)^diagonalDepth M≤diagonalB M c := by
  have hJ' : (J:ℝ)+1≤(diagonalJ M c:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hJ 1
  have hD' : (diagonalDepth M:ℝ)+1≤(diagonalJ M c:ℝ)+1:=by
      exact_mod_cast Nat.add_le_add_right
        (diagonalJ_ge_depth M c hM) 1
  have H:=mul_le_mul hD' (pow_le_pow_left₀ (by positivity : 0≤(J:ℝ)+1) hJ' (diagonalDepth M))
      (by positivity) (by positivity)
  unfold diagonalB
  rw [pow_succ]
  simpa [mul_comm] using H

theorem group_D_le_diagonalD (M : ℝ) (hM : 1 ≤ M) :
    2*Real.pi+((4*(diagonalDepth M:ℝ)+3)*4*Real.pi*M*(1-Real.log (smoothEps (m8delta M))))+1
      ≤diagonalD M (8*Real.pi) := by
  have hm : 0<M:=by linarith
  have hd : 0<m8delta M:=by unfold m8delta;positivity
  have hlog : 0≤1-Real.log (smoothEps (m8delta M)):=by
    have hh:=Real.log_nonpos (smoothEps_pos _ hd).le (smoothEps_le_one _ hd)
    linarith
  have hq : 4*(diagonalDepth M:ℝ)+3≤2*(diagonalQ0 M:ℝ):=by
    unfold diagonalQ0
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (diagonalDepth M)]
  have H:=mul_le_mul_of_nonneg_right hq (show 0≤4*Real.pi*M*(1-Real.log (smoothEps (m8delta M))) by
      positivity [Real.pi_pos])
  unfold diagonalD
  nlinarith only [H]

end FourierDiagonalDepth


end
end FourierBank
