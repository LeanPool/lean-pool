/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagCollar.ActualCollar
public import LeanPool.C182DirectionalRank.C182FiniteTagTangentEnergy.ActualEnergy
import all LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual Floor -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Module ContinuousLinearMap RCLike FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace Pointwise CStarAlgebra ComplexOrder
    ComplexStarModule ComplexConjugate

namespace C182TriadOp

/-- Finite internal net with a polynomial-in-inverse-radius bound; elementary
disjoint open balls of half the separation bound the size of every packing. -/
private theorem unit_normal_finite_net (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset (Site D), (∀ j ∈ t, ‖j‖=1) ∧
      (t.card : ℝ) ≤ (1+2/ε)^D ∧
      (∀ u : Site D, ‖u‖=1 → ∃ j ∈ t, dist u j ≤ ε) := by
  classical
  let μ : Measure (Site D) := volume
  let B := μ.real (Metric.ball 0 1)
  let A := (1+2/ε)^D
  let good (t : Finset (Site D)) : Prop :=
    (∀ j ∈ t, ‖j‖=1) ∧ (↑t : Set (Site D)).Pairwise fun u v => ε < dist u v
  have hB : 0 < B := ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 zero_lt_one).ne'
    measure_ball_lt_top.ne
  have vol (q : Site D) {c : ℝ} (hc : 0<c) : μ.real (Metric.ball q c) = c^D * B := by
    simp [B,MeasureTheory.measureReal_def,Measure.addHaar_ball_of_pos μ q hc,
      ENNReal.toReal_ofReal (pow_nonneg hc.le _)]
  have bound (t : Finset (Site D)) (ht : good t) : (t.card : ℝ) ≤ A := by
    let C (j : Site D) := Metric.ball j (ε/2)
    have he2 : 0 < ε/2 := by positivity
    have sep : (↑t : Set (Site D)).PairwiseDisjoint C := by
      intro j hj k hk hne
      apply Set.disjoint_left.mpr
      intro x hx hk'
      have h1 : dist x j < ε/2 := hx
      have h2 : dist x k < ε/2 := hk'
      have h3 := dist_triangle_right j k x
      rw [dist_comm j x,dist_comm k x] at h3
      linarith only [h1,h2,h3,ht.2 hj hk hne]
    have sub : (⋃ j ∈ t, C j) ⊆ Metric.ball 0 (1+ε/2) := by
      intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨j,hj,hx⟩ := hx
      have h1 : dist x j < ε/2 := hx
      have h2 : dist j 0 = 1 := (dist_zero_right _).trans (ht.1 j hj)
      change dist x 0 < 1+ε/2
      linarith only [dist_triangle x j 0,h1,h2]
    have hM := measureReal_mono (μ:=μ) sub measure_ball_lt_top.ne
    rw [measureReal_biUnion_finset sep (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne), vol 0 (by positivity : 0 < 1+ε/2)] at hM
    simp only [C, vol _ he2, Finset.sum_const, nsmul_eq_mul] at hM
    have hX : (t.card : ℝ)*(ε/2)^D ≤ (1+ε/2)^D :=
      (mul_le_mul_iff_left₀ hB).mp (by simpa only [mul_assoc] using hM)
    have heq : (1+ε/2)/(ε/2) = 1+2/ε := by
      field_simp [he.ne']; ring
    rw [show A = ((1+ε/2)/(ε/2))^D by rw [heq],div_pow]
    exact (le_div_iff₀ (pow_pos he2 _)).mpr hX
  let N := ⌈A⌉₊
  let P (m : ℕ) := ∃ t : Finset (Site D), good t ∧ t.card = m
  have h0 : P 0 := ⟨∅,by simp [good],rfl⟩
  obtain ⟨t,ht,hcard⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le N) h0
  refine ⟨t,ht.1,bound t ht,fun u hu => ?_⟩
  by_contra! fail
  have notin : u ∉ t := fun huT => (lt_irrefl (0:ℝ))
    (by simpa only [dist_self] using he.trans (fail u huT))
  let s := insert u t
  have hs : good s := by
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with e|hT
      · simpa only [e] using hu
      · exact ht.1 j hT
    · intro j hj k hk hne
      rcases Finset.mem_insert.mp hj with rfl|hT
      · rcases Finset.mem_insert.mp hk with rfl|hKt
        · exact (hne rfl).elim
        · exact fail k hKt
      · rcases Finset.mem_insert.mp hk with rfl|hKt
        · rw [dist_comm]; exact fail j hT
        · exact ht.2 hT hKt hne
  have hc : s.card ≤ N := by
    have H := (bound s hs).trans (Nat.le_ceil A)
    exact_mod_cast H
  have notmax : Nat.findGreatest P N < s.card := by
    dsimp only [s]
    rw [Finset.card_insert_of_notMem notin,hcard]
    exact Nat.lt_succ_self _
  exact (Nat.findGreatest_is_greatest notmax hc) ⟨s,hs,rfl⟩

-- Exact orthogonal-axis chart construction from the checked AffineNative source.
private theorem floor_round_axis {d : ℕ} (u : Site (d + 2)) (hu : ‖u‖ = 1) :
    ∃ J : ChartAxis d, J u = WithLp.toLp 2 (0,1) := by
  let K : Submodule ℝ (Site (d+2)) := ℝ ∙ u
  have un : u ≠ 0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  let _ : Fact (finrank ℝ (Site (d+2)) = (d+1)+1) := ⟨finrank_euclideanSpace_fin⟩
  let l : ℝ →ₗᵢ[ℝ] K :=
    { toLinearMap := (LinearIsometry.toSpanSingleton ℝ (Site (d+2)) hu).toLinearMap.codRestrict K
        (fun r => K.smul_mem r (Submodule.mem_span_singleton_self u))
      norm_map' := fun r => (LinearIsometry.toSpanSingleton ℝ (Site (d+2)) hu).norm_map r }
  have sl : Function.Surjective l := by
    intro x
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨r, Subtype.ext hr⟩
  let L := LinearIsometryEquiv.ofSurjective l sl
  let T := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) (d+1) un).repr
  let J := K.orthogonalDecomposition.trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ K Kᗮ).trans
      (LinearIsometryEquiv.withLpProdCongr 2 T L.symm))
  refine ⟨J,?_⟩
  have hp : K.orthogonalProjectionOnto u = L 1 := by
    apply Subtype.ext
    change K.starProjection u = (1:ℝ) • u
    rw [Submodule.starProjection_unit_singleton ℝ hu]
    simp [hu]
  have hz : Kᗮ.orthogonalProjectionOnto u=0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜:=ℝ) u
  simp [J,Submodule.orthogonalDecomposition_apply,hp,hz]


private theorem tangent_coordinate {d : ℕ} (u x : Site (d + 2))
    (J : ChartAxis d) (hJ : J u = WithLp.toLp 2 (0, 1)) :
    ⟪u,x⟫_ℝ = (J x).ofLp.2 := by
  rw [← J.inner_map_map, hJ, WithLp.prod_inner_apply]
  simp

/-- The retained cover uses the actual open tangent half-spaces at radius a.
Only the number of directions is estimated coarsely, since the paper requires
a polynomial count, not a sharp entropy exponent. -/
private theorem actual_tangent_cap_cover {d : ℕ} (a R : ℝ) (ha : 0 < a) (hR : 1 ≤ R) :
    ∃ (t : Finset (Site (d+2))) (J : t → ChartAxis d),
      (t.card : ℝ) ≤ (5+4*a)^(d+2) * R^(3*(d+2)) ∧
      (∀ (x : Site (d+2)), a+(R^3)⁻¹ ≤ ‖x‖ → ∃ j : t, a < (J j x).ofLp.2) ∧
      (∀ (j : t) (x : Site (d+2)), a < (J j x).ofLp.2 → a ≤ ‖x‖) := by
  classical
  let δ := (R^3)⁻¹
  let ε := δ/(2*(a+δ))
  have Rpos : 0 < R := zero_lt_one.trans_le hR
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith only [ha,hδ])
  obtain ⟨t,ht,hcount,hnet⟩ := unit_normal_finite_net (d+2) he
  have charts : ∀ j : t, ∃ J : ChartAxis d, J j.val = WithLp.toLp 2 (0,1) :=
    fun j => floor_round_axis j.val (ht j.val j.property)
  choose J hJ using charts
  refine ⟨t,J,?_,?_,?_⟩
  · have hi : 1+2/ε = 5+4*a*R^3 := by
      dsimp [ε,δ]
      field_simp [Rpos.ne', (show 0 < a+ (R^3)⁻¹ by positivity).ne']; ring
    have hR3 : 1 ≤ R^3 := one_le_pow₀ hR
    calc
      _ ≤ (1+2/ε)^(d+2) := hcount
      _ = (5+4*a*R^3)^(d+2) := by rw [hi]
      _ ≤ ((5+4*a)*R^3)^(d+2) := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [hR3]
      _ = _ := by rw [mul_pow, ← pow_mul]
  · intro x hx
    have hn : 0 < ‖x‖ := (add_pos ha hδ).trans_le hx
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp [u,norm_smul,hn.ne']
    obtain ⟨v,hv,hdist⟩ := hnet u hu
    let j : t := ⟨v,hv⟩
    refine ⟨j,?_⟩
    rw [← tangent_coordinate j.val x (J j) (hJ j)]
    have diff : ‖u-v‖ ≤ ε := by
      simpa only [dist_eq_norm] using hdist
    have hInnerDiff : |⟪u,u-v⟫_ℝ| ≤ ε := by
      have H := abs_real_inner_le_norm u (u-v)
      rw [hu,one_mul] at H
      exact H.trans diff
    have huv : 1-ε ≤ ⟪v,u⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow] at hInnerDiff
      rw [real_inner_comm]
      linarith only [(abs_le.mp hInnerDiff).2]
    have hU : ‖x‖ • u = x := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    calc
      a < (a+δ)*(1-ε) := by
        have hε : ε*(a+δ) = δ/2 := by dsimp [ε]; field_simp [(add_pos ha hδ).ne']
        nlinarith only [hε,hδ]
      _ ≤ ‖x‖*⟪v,u⟫_ℝ := mul_le_mul hx huv (sub_nonneg.mpr he1.le) hn.le
      _ = ⟪v,x⟫_ℝ := by rw [← real_inner_smul_right,hU]
  · intro j x hx
    rw [← tangent_coordinate j.val x (J j) (hJ j)] at hx
    have hi := abs_real_inner_le_norm j.val x
    rw [ht j.val j.property,one_mul] at hi
    exact (hx.trans_le ((le_abs_self _).trans hi)).le

end C182TriadOp

namespace C182FiniteTag
open C182TriadOp
variable {d m k : ℕ} {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}

private theorem native_projected_scalar_ae (meas : ∀ i, MeasurableSet (Ω i))
    (g : H2 (probeMeasure S Ω)) (i j : S) :
    pocketZero ((actualTagBlocks S Ω).P i g) j =ᵐ[volume]
      (if j=i then pocketZero g j else 0) := by
  classical
  let μ := (Measure.count : Measure S).prod (volume : Measure (Site d))
  let D := taggedSet S Ω
  have hD : MeasurableSet D := taggedSet_measurable S Ω meas
  have h := markProj_rep (m:=probeMeasure S Ω) i g
  change (∀ᵐ z ∂ μ.restrict D, markProj i g z = if z.1=i then g z else 0) at h
  have hM := (ae_restrict_iff' hD).mp h
  have hJ := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hM) j
  filter_upwards [hJ] with x hx
  change (Ω j.val).indicator (fun y => markProj i g (j,y)) x =
    (if j=i then pocketZero g j else 0) x
  by_cases hΩ : x∈Ω j.val
  · rw [indicator_of_mem hΩ,hx (show (j,x)∈D from hΩ)]
    by_cases he : j=i
    · simp only [ite_eq_left he,pocketZero,indicator_of_mem hΩ]
    · simp only [ite_eq_right he,Pi.zero_apply]
  · rw [indicator_of_notMem hΩ]
    by_cases he : j=i
    · simp only [ite_eq_left he,pocketZero,indicator_of_notMem hΩ]
    · simp only [ite_eq_right he,Pi.zero_apply]

private theorem native_projected_wave_eq (meas : ∀ i, MeasurableSet (Ω i))
    (g : H2 (probeMeasure S Ω)) {R : ℝ} (hR : 0 < R) (i j : S) (x : Site d) :
    actualScalarWave ((actualTagBlocks S Ω).P i g) R j x =
      if j=i then actualScalarWave g R j x else 0 := by
  classical
  rw [actual_scalar_scaled _ hR j x]
  have h := Real.fourierInv_congr_ae (native_projected_scalar_ae meas g i j) ((R/(2*Real.pi)) • x)
  rw [h]
  by_cases he : j=i
  · simp only [he,ite_true,actual_scalar_scaled _ hR]
  · simp only [he,ite_false,Real.fourierInv_eq,Pi.zero_apply,smul_zero,integral_zero,mul_zero]

private theorem actual_scalar_exterior_mass_normalized (hd : 0 < d)
    (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (A : Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    {R : ℝ} (hR : 0 < R) (f : H2 (probeMeasure S Ω)) :
    let p := actualTagBlocks S Ω
    let K := actualModeCovariance u unit S Ω A bound hA R
    let W := p.blockInverseRoot K
    (∑ i : S, ∫ x in Aᶜ, ‖actualScalarWave (W f) R i x‖^2) = ‖f‖^2 := by
  classical
  dsimp only
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let p := actualTagBlocks S Ω
  let W := p.blockInverseRoot K
  let D := p.blockDeficiency K
  let g := W f
  have hX : ‖X‖<1 :=
    actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab hR u unit
  have hK : 0≤K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖<1 := by
    change ‖X.adjoint.comp X‖ < 1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have row (i : S) (s : Fin k) (x : Site d) : fullTaggedWave (p.P i g) R u s x =
      u i.val s * actualScalarWave g R i x := by
    rw [actual_tagged_wave_eq_sum_scalar meas bound (p.P i g) hR u unit,
      Finset.sum_eq_single i]
    · rw [native_projected_wave_eq meas g hR i i x,ite_eq_left rfl]
    · intro j _ hj
      rw [native_projected_wave_eq meas g hR i j x,ite_eq_right hj,mul_zero]
    · intro him
      exact (him (Finset.mem_univ i)).elim
  have mass (i : S) : (∫ x in Aᶜ, ‖actualScalarWave g R i x‖^2) =
      (⟪g,(p.P i * (1-K) * p.P i) g⟫_ℂ).re := by
    have h := raw_actual_exterior_form u unit S Ω A meas bound sep hA ma hR (p.P i g)
    have phaseNorm := EuclideanSpace.norm_sq_eq (u i.val)
    rw [unit i.val,one_pow] at phaseNorm
    simp_rw [row i,norm_mul,mul_pow,integral_const_mul,←Finset.sum_mul,←phaseNorm,one_mul] at h
    rw [←h]
    have hs : (p.P i).adjoint = p.P i := p.selfAdjoint i
    have hsym := (adjoint_inner_right (p.P i) g ((1-K) (p.P i g))).symm
    rw [hs] at hsym
    exact congrArg Complex.re hsym
  have hWDW : W*D*W=1 := p.inverseRoot_mul_diag_mul_inverseRoot K
    (p.blockDeficiency_strict K hK hKn)
  have ws : W.adjoint=W := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  change (∑ i : S, ∫ x in Aᶜ, ‖actualScalarWave g R i x‖^2) = _
  simp_rw [mass]
  rw [←Complex.re_sum,←inner_sum,←sum_apply]
  change (⟪W f,D (W f)⟫_ℂ).re = _
  rw [←adjoint_inner_right W,ws]
  change (⟪f,(W*D*W) f⟫_ℂ).re = _
  rw [hWDW,one_apply_eq_self]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) f

private theorem spectrum_ge_of_real_ray {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) (β : ℝ) (ray : ∀ f : H, β*‖f‖^2 ≤ (⟪f,B f⟫_ℂ).re) :
    ∀ σ ∈ spectrum ℝ B, β≤σ := by
  let x := algebraMap ℝ (H →L[ℂ] H) β
  have hx : IsSelfAdjoint x := by
    have hc : IsSelfAdjoint (β:ℂ) := Complex.conj_ofReal β
    have he : algebraMap ℂ (H →L[ℂ] H) (β:ℂ) = x :=
      (IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) β).symm
    rw [←he]
    exact IsSelfAdjoint.algebraMap _ hc
  have hpos : (B-x).IsPositive := by
    rw [isPositive_def']
    refine ⟨hB.sub hx,?_⟩
    intro f
    rw [reApplyInnerSelf_apply,sub_apply,inner_sub_left,map_sub,sub_nonneg]
    have ex : RCLike.re ⟪x f,f⟫_ℂ = β*‖f‖^2 := by
      change RCLike.re ⟪(algebraMap ℝ (H →L[ℂ] H) β) f,f⟫_ℂ = _
      rw [Algebra.algebraMap_eq_smul_one,←algebraMap_smul ℂ β (1:H →L[ℂ] H),
        smul_apply,one_apply_eq_self,inner_smul_left,RCLike.algebraMap_eq_ofReal,
        conj_ofReal,re_ofReal_mul,inner_self_eq_norm_sq]
    have hf := (isSelfAdjoint_iff_isSymmetric.mp hB) f f
    change ⟪B f,f⟫_ℂ = ⟪f,B f⟫_ℂ at hf
    rw [ex,hf]
    exact ray f
  exact (algebraMap_le_iff_le_spectrum hB).mp (sub_nonneg.mp (nonneg_iff_isPositive.mpr hpos))

/-- On the literal round aperture with arbitrary finite tags, the printed
line-visible independence gives a genuine polynomial lower spectral floor
for the exact normalized exterior Gram, via the checked cap count. -/
theorem actual_visible_independent_round_polynomial_floor {D : ℕ}
    (a : ℝ) (ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site (D + 2))) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (ind : ∀ x v : Site (D+2), ‖v‖=1 →
      LinearIndependent ℂ (fun i : actualLineVisible S Ω x v => u i.val.val)) :
    ∃ b : ℝ, 0<b ∧ ∀ᶠ R : ℝ in atTop,
      let A : Set (Site (D+2)) := Metric.ball 0 a
      let hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ:=volume)).ne
      let B := actualNormalizedB u unit S Ω A bound hA R
      ∀ σ ∈ spectrum ℝ B, b/R^(3*(D+2)) ≤ σ := by
  classical
  let A : Set (Site (D+2)) := Metric.ball 0 a
  let hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ:=volume)).ne
  have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have ab : Bornology.IsBounded A := Metric.isBounded_ball
  have hd : 0<D+2 := by omega
  obtain ⟨K,hK,collar⟩ := actual_arbitrary_mark_relative_collar hd a ha u unit S Ω meas bound
  obtain ⟨γ,hγ,tang⟩ := actual_visible_whitened_tangent_energy u unit S Ω meas bound ind
  obtain ⟨_,_,form⟩ := actual_normalized_native_floor hd Ω A meas bound sep hA ma ab
  let L := (5+4*a)^(D+2)
  have hL : 0<L := by dsimp [L]; positivity
  refine ⟨γ/(2*L),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*K)] with R hR hRK
  dsimp only
  have hR1 : 1≤R := (by norm_num : (1:ℝ)≤2).trans hR
  have rpos : 0<R := zero_lt_one.trans_le hR1
  let X := apertureX u unit S Ω A bound hA R
  let N := actualModeCovariance u unit S Ω A bound hA R
  let p := actualTagBlocks S Ω
  let W := p.blockInverseRoot N
  let B := actualNormalizedB u unit S Ω A bound hA R
  let β := γ/(2*L) / R^(3*(D+2))
  have hN : 0≤N := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hX : ‖X‖<1 := actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab rpos u unit
  have hNn : ‖N‖<1 := by
    change ‖X.adjoint.comp X‖<1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have hB : IsSelfAdjoint B := (p.normalizedGram_strict N hN hNn).isSelfAdjoint
  apply spectrum_ge_of_real_ray B hB β
  intro f
  let F (i : S) (x : Site (D+2)) := ‖actualScalarWave (W f) R i x‖^2
  let G (s : Fin k) (x : Site (D+2)) := ‖fullTaggedWave (W f) R u s x‖^2
  let M : Measure (Site (D+2)) := volume.restrict Aᶜ
  let δ := (R^3)⁻¹
  let outer := {x : Site (D+2) | a+δ ≤ ‖x‖}
  let shell := {x : Site (D+2) | x ∉ A ∧ ‖x‖ < a+δ}
  have outSub : outer ⊆ Aᶜ := by
    intro x hx
    change a+δ ≤ ‖x‖ at hx
    rw [mem_compl_iff,Metric.mem_ball,dist_zero_right]
    exact not_lt_of_ge ((le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg rpos.le _))).trans hx)
  have shellSub : shell ⊆ Aᶜ := fun _ hx => hx.1
  have outerMeas : MeasurableSet outer := measurable_norm measurableSet_Ici
  have partition : Aᶜ = shell ∪ outer := by
    ext x
    constructor
    · intro h
      by_cases H : ‖x‖<a+δ
      · exact Or.inl ⟨h,H⟩
      · exact Or.inr (le_of_not_gt H)
    · rintro (h|h)
      · exact h.1
      · exact outSub h
  have disj : Disjoint shell outer := Set.disjoint_left.mpr fun _ hx ho => not_lt_of_ge ho hx.2
  obtain ⟨t,J,ht,hCover,hMember⟩ := actual_tangent_cap_cover a R ha hR1
  let cap (j : t) := {x : Site (D+2) | a < (J j x).ofLp.2}
  have capSub (j : t) : cap j ⊆ Aᶜ := by
    intro x hx
    rw [mem_compl_iff,Metric.mem_ball,dist_zero_right]
    exact not_lt_of_ge (hMember j x hx)
  have capMeas (j : t) : MeasurableSet (cap j) :=
    (measurable_snd.comp ((WithLp.volume_preserving_ofLp (HalfSpaceTransverse D) ℝ).measurable.comp
      (J j).continuous.measurable)) measurableSet_Ioi
  have covered (h : Site (D+2) → ℝ) (hi : Integrable h M) (hn : ∀ x, 0≤h x) :
      (∫ x in outer,h x) ≤ ∑ j : t,∫ x in cap j,h x := by
    have po : ∀ x, outer.indicator h x ≤ ∑ j : t, (cap j).indicator h x := by
      intro x
      by_cases hx : x∈outer
      · obtain ⟨j,hj⟩ := hCover x hx
        rw [indicator_of_mem hx]
        calc
          _ = (cap j).indicator h x := (indicator_of_mem hj _).symm
          _ ≤ _ := Finset.single_le_sum
            (f:=fun k : t => (cap k).indicator h x)
            (fun k _ => indicator_nonneg (fun y _ => hn y) x) (Finset.mem_univ j)
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun y _ => hn y) x
    have hI (j : t) : Integrable ((cap j).indicator h) M := hi.indicator (capMeas j)
    have H := integral_mono (hi.indicator outerMeas) (integrable_finsetSum _ fun j _ => hI j) po
    rw [integral_indicator outerMeas,Measure.restrict_restrict_of_subset outSub] at H
    calc
      _ ≤ ∫ x, ∑ j : t, (cap j).indicator h x ∂M := H
      _ = _ := by
        rw [integral_finsetSum Finset.univ (fun j _ => hI j)]
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_indicator (capMeas j),Measure.restrict_restrict_of_subset (capSub j)]
  have hFi (i : S) : Integrable (F i) M := by
    obtain ⟨h₁,h₂⟩ := cycle_density_L1_L2 meas bound (W f) rpos i
    exact ((C182Rank.inverse_memLp_of_L1_L2 h₁ h₂).mono_measure
      Measure.restrict_le_self).integrable_norm_pow (p:=2) (by norm_num)
  have hGi (s : Fin k) : Integrable (G s) M := by
    have sc (i : S) : MemLp (actualScalarWave (W f) R i) 2 volume := by
      obtain ⟨h₁,h₂⟩ := cycle_density_L1_L2 meas bound (W f) rpos i
      exact C182Rank.inverse_memLp_of_L1_L2 h₁ h₂
    have gg : MemLp (fullTaggedWave (W f) R u s) 2 volume := by
      rw [funext (actual_tagged_wave_eq_sum_scalar meas bound (W f) rpos u unit s)]
      exact memLp_finsetSum _ (fun i _ => (sc i).const_mul (u i.val s))
    exact (gg.mono_measure Measure.restrict_le_self).integrable_norm_pow (p:=2) (by norm_num)
  have Fmass : (∑ i : S, ∫ x in Aᶜ, F i x) = ‖f‖^2 :=
    actual_scalar_exterior_mass_normalized hd u unit A meas bound sep hA ma ab rpos f
  have Fouter (i : S) : (1/2:ℝ)*(∫ x in Aᶜ, F i x) ≤ ∫ x in outer, F i x := by
    have h := collar R hR f i
    change (∫ x in shell,F i x) ≤ K/R * (∫ x in Aᶜ,F i x) at h
    have hfrac : K/R≤(1/2:ℝ) := (div_le_iff₀ rpos).mpr (by linarith)
    have hsum : (∫ x in Aᶜ,F i x) = (∫ x in shell,F i x)+(∫ x in outer,F i x) := by
      nth_rw 1 [partition]
      exact setIntegral_union disj outerMeas
        ((hFi i).mono_measure (Measure.restrict_mono shellSub le_rfl))
        ((hFi i).mono_measure (Measure.restrict_mono outSub le_rfl))
    linarith only [hsum,h.trans (mul_le_mul_of_nonneg_right hfrac
      (integral_nonneg fun _ => sq_nonneg _))]
  have Fcap : (1/2:ℝ)*‖f‖^2 ≤ ∑ j : t,∑ i : S, ∫ x in cap j,F i x := by
    rw [←Fmass,Finset.mul_sum,Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => (Fouter i).trans (covered (F i) (hFi i) (fun _ => sq_nonneg
        _))
  have cur (j : t) : γ * (∑ i : S, ∫ x in cap j,F i x) ≤
      ∑ s : Fin k, ∫ x in cap j,G s x := tang A hA R rpos (J j) a f
  have along : γ * (∑ j : t,∑ i : S, ∫ x in cap j,F i x) ≤
      ∑ j : t,∑ s : Fin k, ∫ x in cap j,G s x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cur j
  have Gmass : (∑ s : Fin k, ∫ x in Aᶜ,G s x) = (⟪f,B f⟫_ℂ).re :=
    ((form R hR1 S u unit).1 f).symm
  have Gcap (j : t) (s : Fin k) : (∫ x in cap j,G s x) ≤ ∫ x in Aᶜ,G s x :=
    setIntegral_mono_set (hGi s) (.of_forall fun _ => sq_nonneg _)
      (.of_forall fun _ hx => capSub j hx)
  have total : (γ/2) * ‖f‖^2 ≤ (L*R^(3*(D+2)))*(⟪f,B f⟫_ℂ).re := by
    have nn : 0≤(⟪f,B f⟫_ℂ).re := by
      rw [←Gmass]
      exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    calc
      _ = γ*((1/2:ℝ)*‖f‖^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left Fcap hγ.le).trans along
      _ ≤ ∑ _j : t,∑ s : Fin k, ∫ x in Aᶜ,G s x :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => Gcap j s
      _ = (t.card:ℝ)*(⟪f,B f⟫_ℂ).re := by simp [Gmass]
      _ ≤ _ := mul_le_mul_of_nonneg_right ht nn
  have hDeno : 0<L*R^(3*(D+2)) := by positivity
  change β * ‖f‖^2 ≤ _
  rw [show β = (γ/2)/(L*R^(3*(D+2))) by dsimp only [β]; field_simp [hL.ne',rpos.ne'],
    div_mul_eq_mul_div,div_le_iff₀ hDeno]
  exact total.trans_eq (mul_comm _ _)

end C182FiniteTag
