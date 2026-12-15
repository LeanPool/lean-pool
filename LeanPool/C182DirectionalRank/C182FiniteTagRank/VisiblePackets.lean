/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22PFinite.SharedExterior
public import LeanPool.C182DirectionalRank.C182FiniteTagTangentEnergy.ActualEnergy
public import LeanPool.C182DirectionalRank.C182Normalized.AffineNative
import all LeanPool.C182DirectionalRank.C182Normalized.AffineNative
import all LeanPool.C182DirectionalRank.C182FiniteTagTangentEnergy.ActualEnergy
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact original C182 round geometry specialized on the *actual* visible
marks of the chosen directed affine line. This closes chart incidence
and true supported packets, not transport back to the native marked L² space. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter U22P
open scoped ENNReal InnerProductSpace Pointwise
namespace C182FiniteTag
open C182TriadOp
variable {d m : ℕ}

/-- The exact physical angular pocket in the oriented cycle-frequency chart. -/
def nativeAffinePocket (Ω : Set (Site (d + 2))) (R : ℝ) (J : ChartAxis d)
    (k₀ : Site (d + 2)) : Set (ChartCart d) :=
  (fun z : ChartCart d => k₀ + (2*Real.pi) • J.symm (WithLp.toLp 2 z)) ⁻¹' (R • Ω)

/-- The displaced isometric chart image of the true aperture exterior. -/
def nativeAffineExterior (A : Set (Site (d + 2))) (J : ChartAxis d)
    (x₀ : Site (d + 2)) : Set (ChartCart d) :=
  (fun x : Site (d+2) => (J (x-x₀)).ofLp) '' Aᶜ

private theorem native_affinePocket_meas (Ω : Set (Site (d + 2))) (h : MeasurableSet Ω)
    (R : ℝ) (hR : 0 < R) (J : ChartAxis d) (k₀ : Site (d + 2)) : MeasurableSet (nativeAffinePocket
        Ω R J k₀) := by
  have hK : MeasurableSet (R • Ω) := by
    have hEq : R • Ω = (fun k : Site (d+2) => R⁻¹ • k) ⁻¹' Ω := by
      ext k; exact mem_smul_set_iff_inv_smul_mem₀ hR.ne' _ _
    rw [hEq]
    exact h.preimage (show Continuous (fun k : Site (d+2) => R⁻¹ • k) by fun_prop).measurable
  apply hK.preimage
  exact (show Continuous (fun z : ChartCart d =>
      k₀ + (2*Real.pi) • J.symm (WithLp.toLp 2 z)) from
    (continuous_const (y:=k₀)).add
      ((J.symm.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)).const_smul
          (2*Real.pi))).measurable

private theorem native_round_exterior_norm (J : ChartAxis d) (u : Site (d + 2))
    (hJ : J u = WithLp.toLp 2 (0, 1)) (a₀ η : ℝ)
    (z : ChartCart d) :
    z ∈ nativeAffineExterior (Metric.ball 0 a₀) J ((a₀-η) • u) ↔
      a₀ ≤ ‖WithLp.toLp 2 (z.1,z.2 + (a₀-η))‖ := by
  let x₀ := (a₀-η) • u
  let x := J.symm (WithLp.toLp 2 z) + x₀
  have hz : (J (x-x₀)).ofLp = z := by simp [x]
  have Jx : J x = WithLp.toLp 2 (z.1,z.2 + (a₀-η)) := by
    rw [show J x = WithLp.toLp 2 z + (a₀-η) • J u by simp [x,x₀],hJ]
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact Prod.ext (add_zero _) rfl
  have bnorm : x∈(Metric.ball (0 : Site (d+2)) a₀)ᶜ ↔ a₀≤‖x‖ := by
    simp [Metric.mem_ball, dist_zero_right]
  change z ∈ (fun y => (J (y-x₀)).ofLp) '' (Metric.ball (0 : Site (d+2)) a₀)ᶜ ↔ _
  rw [← Jx,J.norm_map,←bnorm]
  constructor
  · rintro ⟨y,hy,eq⟩
    have e : y=x := by
      exact sub_left_inj.mp (J.injective (WithLp.ofLp_injective 2 (eq.trans hz.symm)))
    exact e ▸ hy
  · intro hx
    exact ⟨x,hx,hz⟩

private theorem native_round_cap_from_smallness (J : ChartAxis d) (u : Site (d + 2))
    (hJ : J u = WithLp.toLp 2 (0, 1)) {a₀ t C S : ℝ}
    (ha₀ : 0 < a₀) (ht : 0 < t) (hts : t ^ 4 < S)
    (hS : S ≤ a₀ / 4) (hS1 : S ≤ 1) (hCS : C * S ≤ a₀ / 4)
    (cpos : 0 < C) (hC : a₀ * C = 2 * (d + 1 : ℕ)) :
    capExterior (d+1) (t^6) (C*t^12) S (nativeAffineExterior (Metric.ball 0 a₀) J ((a₀-C*t^12) •
        u)) := by
  let η := C*t^12
  have npos : (0:ℝ) < (d+1:ℕ) := by positivity
  have sw : 0≤S := le_trans (pow_nonneg ht.le _) hts.le
  have hs3 : S^3≤S := by simpa only [pow_one] using
    (pow_le_pow_of_le_one sw hS1 (by norm_num : (1:ℕ)≤3))
  have t12 : t^12≤S := by
    calc
      _ = (t^4)^3 := by ring
      _ ≤ S^3 := by gcongr
      _ ≤ S := hs3
  have epos : 0≤η := mul_nonneg cpos.le (pow_nonneg ht.le _)
  have el : η≤a₀/4 := (mul_le_mul_of_nonneg_left t12 cpos.le).trans hCS
  have hr (z : ChartCart d) :
      z ∈ nativeAffineExterior (Metric.ball 0 a₀) J ((a₀-η) • u) ↔
      a₀ ≤ ‖WithLp.toLp 2 (z.1,z.2+(a₀-η))‖ :=
    native_round_exterior_norm J u hJ a₀ η z
  have ns (z : ChartCart d) :
      ‖(WithLp.toLp 2 (z.1,z.2+(a₀-η)) : capChart d)‖^2 =
        (∑ j : Fin (d+1), (z.1 j)^2) + (z.2+(a₀-η))^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.real_norm_sq_eq,Real.norm_eq_abs,sq_abs]
    rfl
  refine ⟨?_,?_,?_⟩
  · have sqset :
        nativeAffineExterior (Metric.ball 0 a₀) J ((a₀-η) • u) =
          {z | a₀ ≤ ‖(WithLp.toLp 2 (z.1,z.2+(a₀-η)) : capChart d)‖} :=
        Set.ext hr
    rw [sqset]
    apply measurableSet_le measurable_const
    exact ((WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).norm.measurable
  · intro z hz
    apply (hr z).mpr
    have hz' : η<z.2 := hz.2
    apply (sq_le_sq₀ ha₀.le (norm_nonneg _)).mp
    rw [ns]
    have hn : 0 ≤ ∑ j : Fin (d+1), (z.1 j)^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith only [hz',ha₀,hn,sq_nonneg (z.2-η)]
  · intro z hz hzn
    by_contra! bad
    have hw : ∀ j : Fin (d+1), |z.1 j| < t^6 := by
      intro j
      apply lt_of_not_ge
      intro hh
      apply bad.2
      exact ⟨j, by simpa [C182Rank.transverseTail,one_div] using hh⟩
    have hsum : (∑ j : Fin (d+1), (z.1 j)^2) ≤ (d+1:ℕ) * t^12 := by
      calc
        _ ≤ ∑ _j : Fin (d+1), (t^6)^2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [←sq_abs (z.1 j)]
          exact (sq_le_sq₀ (abs_nonneg _) (pow_nonneg ht.le _)).2 (hw j).le
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul]; ring
    have low : 0≤z.2+(a₀-η) := by linarith only [bad.1,hS,el,ha₀]
    have high : z.2+(a₀-η)≤a₀-η := by linarith only [hzn]
    have hsq := (sq_le_sq₀ low (by linarith only [el,ha₀] : 0≤a₀-η)).2 high
    have hzlower := (sq_le_sq₀ ha₀.le (norm_nonneg _)).2 ((hr z).mp hz)
    rw [ns] at hzlower
    have e1 : η^2 ≤ (a₀/4)*η := by nlinarith only [mul_le_mul_of_nonneg_right el epos]
    have e2 : a₀*η = 2*(d+1:ℕ)*t^12 := by dsimp [η]; rw [←mul_assoc,hC]
    have hstrict : 0 < (↑(d+1):ℝ)*t^12 := mul_pos npos (pow_pos ht _)
    nlinarith only [hsum,hsq,hzlower,e1,e2,hstrict]

private theorem native_interior_box (Ω : Set (Site (d + 2))) (R : ℝ) (hR : 0 < R) (J : ChartAxis
    d) (u c₀ : Site (d + 2))
    (hJ : J u = WithLp.toLp 2 (0, 1)) (p H A ρ : ℝ)
    (hρ : 0 < ρ) (hH : H = ρ / 4) (hA : A = ρ / (4 * β * (↑(d + 1) : ℝ)))
    (hB : Metric.ball (c₀ + p • u) ρ ⊆ Ω) :
    cyclePocket d A R p H ⊆ nativeAffinePocket Ω R J (R • c₀) := by
  intro z hz
  change (∀ l, z.1 l ∈ Icc (-(A*R)) (A*R)) ∧
    β*z.2-R*p∈Ioc (-(R*H)) (R*H) at hz
  let w := c₀ + (R⁻¹*β) • J.symm (WithLp.toLp 2 z)
  have hw : R • w = R • c₀ + β • J.symm (WithLp.toLp 2 z) := by
    simp [w,smul_add,smul_smul,hR.ne']
  change R • c₀ + β • J.symm (WithLp.toLp 2 z) ∈ R • Ω
  rw [←hw]
  refine Set.smul_mem_smul_set (hB ?_)
  rw [Metric.mem_ball,dist_eq_norm]
  let q := R⁻¹*β
  have qpos : 0<q := mul_pos (inv_pos.mpr hR) βpos
  let m : ℝ := (d+1:ℕ)
  have m1 : 1≤m := by norm_num [m]
  have mpos : 0<m := by linarith
  have Jw : J (w-(c₀+p • u)) =
      WithLp.toLp 2 (q • z.1,q*z.2-p) := by
    have hcancel : w - (c₀ + p • u) = q • J.symm (WithLp.toLp 2 z) - p • u := by
      simp only [w, q, add_sub_add_left_eq_sub]
    rw [hcancel, map_sub, map_smul, map_smul, J.apply_symm_apply, hJ]
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact Prod.ext (sub_zero _) rfl
  have n : ‖w-(c₀+p • u)‖^2 =
      (∑ l : Fin (d+1), (q*z.1 l)^2)+(q*z.2-p)^2 := by
    rw [← J.norm_map (w-(c₀+p • u)),Jw,WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq,Real.norm_eq_abs,sq_abs]
    rfl
  have transBound (l : Fin (d+1)) : |q*z.1 l|≤ρ/(4*m) := by
    rw [abs_mul,abs_of_pos qpos]
    calc
      _ ≤ q*(A*R) := mul_le_mul_of_nonneg_left (abs_le.mpr (hz.1 l)) qpos.le
      _ = _ := by unfold q m; rw [hA]; field_simp [hR.ne',βpos.ne']
  have normalBound : |q*z.2-p|≤ρ/4 := by
    have h : q*z.2-p=R⁻¹*(β*z.2-R*p) := by unfold q; field_simp [hR.ne']
    rw [h,abs_mul,abs_of_pos (inv_pos.mpr hR)]
    have hb := abs_le.mpr ⟨hz.2.1.le,hz.2.2⟩
    calc
      _ ≤ R⁻¹*(R*H) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hR.le)
      _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ hR.ne',one_mul,hH]
  have hxy : (∑ l : Fin (d+1), (q*z.1 l)^2) ≤ (ρ/4)^2 := by
    calc
      _ ≤ ∑ _l : Fin (d+1), (ρ/(4*m))^2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [←sq_abs (q*z.1 l)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (transBound l)
      _ = (ρ/4)^2/m := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        change m*(ρ/(4*m))^2 = (ρ/4)^2/m
        field_simp [mpos.ne']
      _ ≤ _ := div_le_self (sq_nonneg _) m1
  have hzz : (q*z.2-p)^2 ≤ (ρ/4)^2 := by
    rw [←sq_abs (q*z.2-p)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 normalBound
  apply (sq_lt_sq₀ (norm_nonneg _) hρ.le).mp
  rw [n]
  nlinarith only [hxy,hzz,sq_pos_of_pos hρ]

/-- On the actual chosen directed line, construct exact-support exterior
packets simultaneously for every visible pocket of the original round
aperture. The normal coordinate is oriented along the given unit vector,
not replaced by its absolute value. This result remains in the exact affine
chart; it does not assert an inverse marked lift or spectral lower rate. -/
theorem actual_visible_round_incidence_shared_packets
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site (d + 2))) (op : ∀ i, IsOpen (Ω i))
    (x ν : Site (d + 2)) (hν : ‖ν‖ = 1)
    (hvis : (actualLineVisible S Ω x ν).Nonempty) :
    let I := actualLineVisible S Ω x ν
    ∃ (J : ChartAxis d) (η c γ : ℝ),
      J ν = WithLp.toLp 2 (0,1) ∧ 0≤η ∧ 0<c ∧ 0<γ ∧
      ∀ᶠ R : ℝ in atTop,
        Nonempty (FiniteSharedExterior d R c γ
          (fun i : I => nativeAffinePocket (Ω i.val.val) R J (R • x))
          (nativeAffineExterior (Metric.ball 0 a₀) J ((a₀-η) • ν))) := by
  classical
  dsimp only
  let I := actualLineVisible S Ω x ν
  let : Nonempty I := by
    obtain ⟨j,hj⟩ := hvis
    exact ⟨⟨j,hj⟩⟩
  choose p hit using fun i : I => (actualLineVisible_mem S Ω x ν i.val).mp i.property
  obtain ⟨J,hJ⟩ := round_axis ν hν
  choose r rh rs using fun i : I => Metric.isOpen_iff.mp (op i.val.val) _ (hit i)
  let ρ := Finset.univ.inf' Finset.univ_nonempty r
  have hρ : 0<ρ := (Finset.lt_inf'_iff _).2 fun i _ => rh i
  have hρle (i : I) : ρ≤r i := Finset.inf'_le _ (Finset.mem_univ i)
  let W := ρ/(4*β*(↑(d+1):ℝ))
  let H := ρ/4
  let C := 2*(↑(d+1):ℝ)/a₀
  let capDepth := min (a₀/4) (min 1 (a₀/(4*C)))
  let P := ∑ i : I, |p i|
  have Wpos : 0<W := by dsimp [W]; positivity [βpos]
  have Hpos : 0<H := by dsimp [H]; positivity
  have cpos : 0<C := by dsimp [C]; positivity
  have spos : 0<capDepth := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have Pnonneg : 0≤P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp (i : I) : |p i|≤2*P := by
    have h : |p i|≤P := Finset.single_le_sum (f:=fun j : I => |p j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith only [h,Pnonneg]
  have hS : capDepth≤a₀/4 := min_le_left _ _
  have hS1 : capDepth≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hSC : C*capDepth≤a₀/4 := by
    have sub : capDepth≤a₀/(4*C) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) cpos)).mp sub
    linarith only [h]
  have hC : a₀*C=2*(d+1:ℕ) := by unfold C; field_simp [ha₀.ne']
  obtain ⟨t,c,γ,ht,hts,hc,hγ,hpack⟩ :=
    finite_aligned_shared_exterior_modes_with_smallness d p Wpos Hpos spos cpos.le Pnonneg hp
  let η := C*t^12
  have hη : 0≤η := mul_nonneg cpos.le (pow_nonneg ht.le _)
  refine ⟨J,η,c,γ,hJ,hη,hc,hγ,?_⟩
  filter_upwards [hpack,eventually_gt_atTop (0:ℝ)] with R pack hR
  refine pack _ _ (fun i => native_affinePocket_meas _ (op i.val.val).measurableSet R hR J _) ?_ ?_
  · intro i
    apply native_interior_box _ R hR J ν x hJ (p i) H W ρ hρ rfl rfl
    exact (Metric.ball_subset_ball (hρle i)).trans (rs i)
  · exact native_round_cap_from_smallness J ν hJ ha₀ ht hts hS hS1 hSC cpos hC

end C182FiniteTag
