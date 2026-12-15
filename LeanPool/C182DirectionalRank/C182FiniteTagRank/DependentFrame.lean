/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagRank.InverseCarrier
public import LeanPool.C182DirectionalRank.C182FiniteTagCap.ActualFloor
import all LeanPool.C182DirectionalRank.C182FiniteTagCap.ActualFloor
import all LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact native low-Rayleigh frame on the actual dependent-visible line.
No trace or measured lower bound is asserted in this module. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace Pointwise CStarAlgebra ComplexOrder Topology
namespace C182FiniteTag
open C182TriadOp U22P
variable {d m k : ℕ}

private theorem actual_scalar_smul {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (g : H2 (probeMeasure S Ω))
    {R : ℝ} (hR : 0 < R) (i : S) (b : ℂ) (x : Site d) :
    actualScalarWave (b • g) R i x = b * actualScalarWave g R i x := by
  classical
  have hp := (ae_restrict_iff' (taggedSet_measurable S Ω meas)).mp (Lp.coeFn_smul b g)
  have hi := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hp) i
  have hz : pocketZero (b • g) i =ᵐ[volume] fun p => b * pocketZero g i p := by
    filter_upwards [hi] with p h
    by_cases hm : p∈Ω i.val
    · simpa only [pocketZero,indicator_of_mem hm,Pi.smul_apply,smul_eq_mul] using h
        (show (i,p) ∈ taggedSet S Ω from hm)
    · simp [pocketZero,hm]
  rw [actual_scalar_scaled _ hR i x,actual_scalar_scaled _ hR i x,
    Real.fourierInv_congr_ae hz,Real.fourierInv_eq',Real.fourierInv_eq']
  simp only [smul_eq_mul]
  simp_rw [show ∀ z y : ℂ, z*(b*y) = b*(z*y) from fun _ _ => by ring]
  rw [integral_const_mul]
  ring

private theorem packet_target_norm_bound {V : Type*} [NormedAddCommGroup V]
    (f t : V) {a e n : ℝ} (ha : 0 < a) (he : e ≤ 1 / 2) (hn : 0 ≤ n)
    (hclose : ‖f - t‖ ≤ e * ‖t‖) (hweighted : (a * ‖f‖) ^ 2 ≤ n ^ 2) :
    ‖t‖ ≤ (2 / a) * n := by
  have hw := (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _)) hn).mp hweighted
  have ht : ‖t‖ ≤ ‖f‖ + ‖f - t‖ := by
    calc
      _ = ‖f - (f - t)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hhalf : (1 / 2 : ℝ) * ‖t‖ ≤ ‖f‖ := by
    nlinarith only [ht, hclose, mul_le_mul_of_nonneg_right he (norm_nonneg t)]
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith only [mul_le_mul_of_nonneg_left hhalf ha.le, hw]

private theorem weighted_packet_norm_bound {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (a : ι → ℂ) (w : ι → ℝ)
    (f : ι → V) (t : V) (e : ℝ) (cancel : ∑ i, a i = 0)
    (hweight : ∀ i, ‖a i‖ ≤ w i) (hclose : ∀ i, ‖f i - t‖ ≤ e * ‖t‖) :
    ‖∑ i, a i • f i‖ ≤ (∑ i, w i) * (e * ‖t‖) := by
  have hcancel : (∑ i, a i • t) = 0 := by
    rw [← Finset.sum_smul, cancel, zero_smul]
  have decomp : ∑ i, a i • f i = ∑ i, a i • (f i - t) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, hcancel, sub_zero]
  rw [decomp]
  calc
    _ ≤ ∑ i, ‖a i • (f i - t)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * (e * ‖t‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (hweight i) (hclose i) (norm_nonneg _)
        ((norm_nonneg _).trans (hweight i))
    _ = _ := by rw [Finset.sum_mul]

private theorem exists_orthonormal_range_frame {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : E →ₗ[ℂ] H) (hinj : Function.Injective M) (b : ℝ)
    (hb : b ≤ (Module.finrank ℂ E : ℝ)) :
    ∃ N : ℕ, ∃ v : Fin N → H, b ≤ (N : ℝ) ∧ Orthonormal ℂ v ∧
      ∀ n, v n ∈ M.range := by
  let _ : FiniteDimensional ℂ M.range :=
    FiniteDimensional.of_surjective M.rangeRestrict M.surjective_rangeRestrict
  let N := Module.finrank ℂ M.range
  let basis := stdOrthonormalBasis ℂ M.range
  let v : Fin N → H := fun n => (basis n).val
  have eq : Module.finrank ℂ E = N := (LinearMap.finrank_range_of_inj hinj).symm
  refine ⟨N, v, ?_, basis.orthonormal.comp_linearIsometry M.range.subtypeₗᵢ,
    fun n => (basis n).property⟩
  simpa only [← eq] using hb

/-- On one actual affine line with a dependent visible tag family, the literal
CFC-normalized measured exterior Gram has an orthonormal frame of ≥c R^d
vectors of Rayleigh quotient at most exp(−γR), eventually in the physical
radius. Constants depend only on the fixed input configuration and the
given line. This is not the measured trace lower bound. -/
theorem actual_round_dependent_visible_low_rayleigh_frame
    (a : ℝ) (ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site (d + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x ν : Site (d + 2)) (hν : ‖ν‖ = 1)
    (dep : ¬ LinearIndependent ℂ (fun i : actualLineVisible S Ω x ν => u i.val.val)) :
    let A : Set (Site (d+2)) := Metric.ball 0 a
    let hA : volume A≠⊤ := (measure_ball_lt_top (μ:=volume)).ne
    ∃ c γ : ℝ, 0<c ∧ 0<γ ∧ ∀ᶠ R : ℝ in atTop,
      ∃ (N : ℕ) (v : Fin N → H2 (probeMeasure S Ω)),
        c*R^(d+2)≤(N:ℝ) ∧ Orthonormal ℂ v ∧
          ∀ j, (⟪v j,(actualNormalizedB u unit S Ω A bound hA R) (v j)⟫_ℂ).re ≤
            Real.exp (-(γ*R)) := by
  classical
  dsimp only
  let I := actualLineVisible S Ω x ν
  have notInd : ¬ LinearIndependent ℂ (fun i : I => u i.val.val) := dep
  rw [Fintype.linearIndependent_iff] at notInd
  push Not at notInd
  obtain ⟨b,hnull,i₀,hb₀⟩ := notInd
  have hI : I.Nonempty := ⟨i₀.val,i₀.property⟩
  have hS : S.Nonempty := ⟨i₀.val.val,i₀.val.property⟩
  let A : Set (Site (d+2)) := Metric.ball 0 a
  let hA : volume A≠⊤ := (measure_ball_lt_top (μ:=volume)).ne
  have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have ab : Bornology.IsBounded A := Metric.isBounded_ball
  have meas : ∀ i, MeasurableSet (Ω i) := fun i => (op i).measurableSet
  have hd : 0<d+2 := by omega
  let Cb : ℝ := ∑ i : I, ‖b i‖
  let b₀ : ℝ := ‖b i₀‖
  have hCb : 0≤Cb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have b0pos : 0<b₀ := norm_pos_iff.mpr hb₀
  let Dloss : ℝ := (k:ℝ)*(Cb*(2/b₀))^2
  obtain ⟨J,η,c,γ,_,_,hc,hγ,hpack⟩ :=
    actual_visible_round_incidence_shared_packets a ha S Ω op x ν hν hI
  have epsLimit : Tendsto (fun R : ℝ => Real.exp (-(γ*R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop' hγ tendsto_id)
  have epsHalf : ∀ᶠ R : ℝ in atTop, Real.exp (-(γ*R))<(1:ℝ)/2 :=
    epsLimit.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have epsLoss : ∀ᶠ R : ℝ in atTop, Dloss*Real.exp (-(γ*R))<1 := by
    have e : Tendsto (fun R : ℝ => Dloss*Real.exp (-(γ*R))) atTop (𝓝 0) := by
      simpa only [mul_zero] using epsLimit.const_mul Dloss
    exact e.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨_,_,hform⟩ := actual_normalized_native_floor hd Ω A meas bound sep hA ma ab
  refine ⟨c,γ,hc,hγ,?_⟩
  filter_upwards [hpack,epsHalf,epsLoss,eventually_ge_atTop (1:ℝ)] with R pp ehalf eloss R1
  have rpos : 0<R := zero_lt_one.trans_le R1
  let ε := Real.exp (-(γ*R))
  have εpos : 0<ε := Real.exp_pos _
  have εhalf : ε<1/2 := ehalf
  let y₀ := (a-η) • ν
  let k₀ := R • x
  obtain ⟨P⟩ := pp
  obtain ⟨U,Q,hQ⟩ := actual_native_affine_mark_inverse_lift S hS Ω meas bound A hA ma ab R rpos J
      y₀ k₀
  let E := trialArray d P.M P.n
  let H := H2 (probeMeasure S Ω)
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let p := actualTagBlocks S Ω
  let D := p.blockRoot K
  let W := p.blockInverseRoot K
  let B := actualNormalizedB u unit S Ω A bound hA R
  let q (i : I) : E →ₗ[ℂ] H := (Q i.val).comp (P.packets i)
  let F (i : I) (z : E) : H2 (volume.restrict Aᶜ) :=
    U (exteriorRestriction d (nativeAffinePocket (Ω i.val.val) R J k₀)
      (nativeAffineExterior A J y₀) (P.packets i z))
  let T (z : E) : H2 (volume.restrict Aᶜ) := U (P.target z)
  let G : E →ₗ[ℂ] H := ∑ i : I, b i • q i
  let M : E →ₗ[ℂ] H := D.toLinearMap.comp G
  have hX : ‖X‖<1 := actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab rpos u unit
  have hK : 0≤K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖<1 := by
    change ‖X.adjoint.comp X‖<1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have wd : W*D=1 := p.inverseRoot_mul_root K (p.blockDeficiency_strict K hK hKn)
  have wM (z : E) : W (M z) = G z := DFunLike.congr_fun wd (G z)
  have Ga (z : E) : G z = ∑ i : I, b i • q i z := by
    simp only [G,LinearMap.sum_apply,LinearMap.smul_apply]
  have qs (i : I) (z : E) : p.P i.val (q i z)=q i z := (hQ i.val (P.packets i z)).1
  have qor (j : S) (i : I) (z : E) (ne : j≠i.val) : p.P j (q i z)=0 := by
    have e := DFunLike.congr_fun (p.mul_eq j i.val) (q i z)
    change p.P j (p.P i.val (q i z)) = (if j=i.val then p.P j else 0) (q i z) at e
    simpa only [qs,ite_eq_right ne,zero_apply] using e
  have mainProj (i : I) (z : E) : p.P i.val (G z) = b i • q i z := by
    rw [Ga,map_sum,Finset.sum_eq_single i]
    · rw [map_smul,qs]
    · intro j _ ne
      rw [map_smul,qor _ _ _ (fun h => ne (Subtype.ext h.symm)),smul_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have offProj (j : S) (hj : j∉I) (z : E) : p.P j (G z) = 0 := by
    rw [Ga,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      have ne : j≠i.val := fun h => hj (by simpa only [h] using i.property)
      rw [map_smul,qor _ _ _ ne,smul_zero]
  have waveProj (j : S) (z : E) (w : Site (d+2)) :
      actualScalarWave (p.P j (G z)) R j w = actualScalarWave (G z) R j w := by
    simpa [p] using native_projected_wave_eq meas (G z) rpos j j w
  have wave (i : I) (z : E) (w : Site (d+2)) :
      actualScalarWave (G z) R i.val w = b i * actualScalarWave (q i z) R i.val w := by
    rw [←waveProj i.val z,mainProj]
    exact actual_scalar_smul meas (q i z) rpos i.val (b i) w
  have waveOff (j : S) (hj : j∉I) (z : E) (w : Site (d+2)) :
      actualScalarWave (G z) R j w = 0 := by
    rw [←waveProj j z,offProj j hj z,show (0:H) = (0:ℂ) • G z by simp]
    rw [actual_scalar_smul meas (G z) rpos j 0 w,zero_mul]
  have Fae (i : I) (z : E) :
      (fun w => actualScalarWave (q i z) R i.val w) =ᵐ[volume.restrict Aᶜ] F i z :=
    (hQ i.val (P.packets i z)).2
  have cl (i : I) (z : E) : ‖F i z-T z‖ ≤ ε*‖T z‖ := by
    change ‖U _-U _‖≤ε*‖U _‖
    rw [←map_sub,U.norm_map,U.norm_map]
    exact P.error i z
  have massSq (z : E) :
      (∑ j : S,∫ w in Aᶜ,‖actualScalarWave (G z) R j w‖^2) = ‖M z‖^2 := by
    have t := actual_scalar_exterior_mass_normalized hd u unit A meas bound sep hA ma ab rpos (M z)
    change (∑ j : S,∫ w in Aᶜ,‖actualScalarWave (W (M z)) R j w‖^2) = ‖M z‖^2 at t
    rwa [wM] at t
  have selectedNorm (z : E) : ‖b₀ • F i₀ z‖^2 ≤ ‖M z‖^2 := by
    have mass := Finset.single_le_sum
      (f:=fun j : S => ∫ w in Aᶜ, ‖actualScalarWave (G z) R j w‖^2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i₀.val)
    rw [massSq] at mass
    have eq : (∫ w in Aᶜ, ‖actualScalarWave (G z) R i₀.val w‖^2) =
        ‖b i₀ • F i₀ z‖^2 := by
      rw [U22P.normSq_of_rep _ (Lp.coeFn_smul (b i₀) (F i₀ z))]
      apply integral_congr_ae
      filter_upwards [Fae i₀ z] with w h
      simp only [wave,Pi.smul_apply,smul_eq_mul,h]
    rw [eq,norm_smul] at mass
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos b0pos,b₀] using mass
  have half (z : E) : ‖T z‖ ≤ (2 / b₀) * ‖M z‖ := by
    apply packet_target_norm_bound (F i₀ z) (T z) b0pos εhalf.le (norm_nonneg _) (cl i₀ z)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos b0pos] using selectedNorm z
  have Minj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have t := half z
    rw [hz,norm_zero,mul_zero] at t
    have hz0 := norm_eq_zero.mp (le_antisymm t (norm_nonneg _))
    exact P.inj (U.injective (by simpa only [map_zero] using hz0))
  let tag (i : I) (s : Fin k) : ℂ := b i * u i.val.val s
  have tagSum (s : Fin k) : (∑ i : I, tag i s)=0 := by
    have h := congrArg (PiLp.projₗ 2 (fun _ : Fin k => ℂ) s : EuclideanSpace ℂ (Fin k) →ₗ[ℂ]
        ℂ) hnull
    simpa only [map_sum,map_smul,map_zero,PiLp.projₗ_apply,smul_eq_mul,tag] using h
  have tnorm (i : I) (s : Fin k) : ‖tag i s‖≤‖b i‖ := by
    have w : ‖u i.val.val s‖≤1 := (PiLp.norm_apply_le _ _).trans_eq (unit i.val.val)
    simpa only [tag,norm_mul,mul_one] using mul_le_mul_of_nonneg_left w (norm_nonneg (b i))
  let L (z : E) (s : Fin k) : H2 (volume.restrict Aᶜ) := ∑ i : I, tag i s • F i z
  have lae (z : E) (s : Fin k) :
      ⇑(L z s) =ᵐ[volume.restrict Aᶜ] fun w => fullTaggedWave (G z) R u s w := by
    have single (i : I) : ⇑(tag i s • F i z) =ᵐ[volume.restrict Aᶜ]
        fun w => tag i s * actualScalarWave (q i z) R i.val w :=
      (Lp.coeFn_smul (tag i s) (F i z)).trans ((Fae i z).symm.mono fun w hw => by
        simp only [Pi.smul_apply,smul_eq_mul,hw])
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : I => tag i s • F i z),
      Filter.eventually_all.mpr single] with w hsum hw
    change (L z s) w = ∑ i : I, (tag i s • F i z) w at hsum
    rw [hsum,actual_tagged_wave_eq_sum_scalar meas bound (G z) rpos u unit]
    let f (j : S) := u j.val s * actualScalarWave (G z) R j w
    have hIuniv : ∑ j ∈ I, f j = ∑ j : S, f j :=
      Finset.sum_subset (Finset.subset_univ I) (fun j _ hj => by
        dsimp [f]
        rw [waveOff j hj z, mul_zero])
    change _ = ∑ j : S, f j
    rw [←hIuniv,←Finset.sum_finset_coe f I]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw i]
    dsimp only [f]
    rw [wave i z]
    dsimp only [tag]
    ring
  have boundL (z : E) (s : Fin k) : ‖L z s‖ ≤ Cb * (ε * ‖T z‖) :=
    weighted_packet_norm_bound (fun i => tag i s) (fun i => ‖b i‖)
      (fun i => F i z) (T z) ε (tagSum s) (fun i => tnorm i s) (fun i => cl i z)
  have small (z : E) : (⟪M z,B (M z)⟫_ℂ).re≤ε*‖M z‖^2 := by
    have hnorm (s : Fin k) :
        ‖L z s‖ ≤ (Cb*(2/b₀))*ε*‖M z‖ := by
      apply (boundL z s).trans
      have hh := mul_le_mul_of_nonneg_left (half z) (mul_nonneg hCb εpos.le)
      convert hh using 1 <;> ring
    have expr : (⟪M z,B (M z)⟫_ℂ).re = ∑ s : Fin k, ‖L z s‖^2 := by
      have h := (hform R R1 S u unit).1 (M z)
      change (⟪M z,B (M z)⟫_ℂ).re =
        ∑ s : Fin k, ∫ w in Aᶜ, ‖fullTaggedWave (W (M z)) R u s w‖^2 at h
      rw [h,wM]
      exact Finset.sum_congr rfl fun s _ => (U22P.normSq_of_rep _ (lae z s)).symm
    have ell : Dloss*ε^2≤ε := by
      nlinarith only [mul_le_mul_of_nonneg_right eloss.le εpos.le]
    rw [expr]
    calc
      _ ≤ ∑ _s : Fin k, ((Cb*(2/b₀))*ε*‖M z‖)^2 := by
        exact Finset.sum_le_sum fun s _ =>
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hnorm s)
      _ = (Dloss*ε^2)*‖M z‖^2 := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Dloss]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ell (sq_nonneg _)
  obtain ⟨N, v, size, ortho, hrange⟩ := exists_orthonormal_range_frame
    M Minj (c * R ^ (d + 2)) P.dim
  refine ⟨N, v, size, ortho, fun n => ?_⟩
  obtain ⟨z, hz⟩ := hrange n
  change M z = v n at hz
  have out := small z
  rwa [hz,ortho.norm_eq_one n,one_pow,mul_one] at out

end C182FiniteTag
