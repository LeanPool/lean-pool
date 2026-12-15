/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ProductExteriorMatch

/-! Actual linear common target into the Hilbert space of the full exterior.
The Gaussian window gives a positive lower singular bound on arbitrary row
arrays, and hence injectivity and the exact range dimension at every R>0. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set U22V.Laguerre
variable {Y ι : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] [Fintype ι]
/-- Complex L² space for the product of `μ` and volume restricted to the exterior set `B`. -/
abbrev exteriorL2 (μ : Measure Y) (B : Set (Y × ℝ)) := Lp ℂ 2 ((μ.prod volume).restrict B)

/-- Lift a linear map of functions to L² given square-integrability of every output. -/
def intoL2 {E X : Type*} [AddCommGroup E] [Module ℂ E] [MeasurableSpace X] {ν : Measure X}
    (F : E →ₗ[ℂ] (X → ℂ)) (hf : ∀ v, MemLp (F v) 2 ν) : E →ₗ[ℂ] Lp ℂ 2 ν where
  toFun v := (hf v).toLp (F v)
  map_add' x y := by rw [←MemLp.toLp_add (hf x) (hf y)]; apply MemLp.toLp_congr; rw [map_add]
  map_smul' t v := by
    rw [RingHom.id_apply,←MemLp.toLp_const_smul t (hf v)]; apply MemLp.toLp_congr; rw [map_smul]

/-- Linear map from row coefficients to the target field on the positive normal half-line,
extended by zero to the product space. -/
def targetRawMap (u : ι → Lp ℂ 2 μ) (n : ℕ) (R b η : ℝ) :
    (ι → Fin (n+1) → ℂ) →ₗ[ℂ] (Y × ℝ → ℂ) where
  toFun C := productTarget u C R b η
  map_add' C D := by
    ext p
    by_cases hp : 0<p.2
    · simp only [productTarget,Set.indicator_of_mem (show p∈(univ : Set Y) ×ˢ Ioi (0:ℝ) from
        ⟨mem_univ _,hp⟩),Pi.add_apply,rowField,rowMix,normalTarget,packet,
        add_mul,mul_add,Finset.sum_add_distrib]
    · simp [productTarget,Set.indicator_of_notMem (show p∉(univ : Set Y) ×ˢ Ioi (0:ℝ) from fun h
        => hp h.2)]
  map_smul' t C := by
    ext p
    by_cases hp : 0<p.2
    · have hpProd : p ∈ (univ : Set Y) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, hp⟩
      simp only [productTarget, Set.indicator_of_mem hpProd, RingHom.id_apply, Pi.smul_apply,
        smul_eq_mul, rowField, rowMix, normalTarget, packet]
      simp_rw [mul_assoc t,←Finset.mul_sum,mul_left_comm _ t,←mul_assoc t,mul_assoc t,
          ←Finset.mul_sum]
    · simp [productTarget,Set.indicator_of_notMem (show p∉(univ : Set Y) ×ˢ Ioi (0:ℝ) from fun h
        => hp h.2)]

theorem normalTarget_memLp {n : ℕ} (c : Fin (n + 1) → ℂ) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (η :
    ℝ) :
    MemLp (normalTarget c R b η) 2 (volume : Measure ℝ) := by
  rw [←funext (normalTarget_eq c R b η)]
  exact (normalField_L1_L2 _ 0 hR hb.le (r:=1/2) (by norm_num) (by norm_num)).2

/-- Linear map from row coefficients to the target field in the exterior L² space. -/
def commonTargetMap (u : ι → Lp ℂ 2 μ) (n : ℕ) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (η : ℝ)
    (B : Set (Y × ℝ)) : (ι → Fin (n+1) → ℂ) →ₗ[ℂ] exteriorL2 μ B :=
  intoL2 (targetRawMap u n R b η) fun C => ((rowField_memLp u (fun j => normalTarget_memLp (C j)
      hR hb η)).indicator
     (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet).restrict B

theorem normSq_of_rep {X : Type*} [MeasurableSpace X] {ν : Measure X} (v : Lp ℂ 2 ν) {f : X →
    ℂ} (he : ⇑v =ᵐ[ν] f) :
    ‖v‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,
      ←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)]
  apply integral_congr_ae; filter_upwards [he] with x hx
  rw [hx]; exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

/-- Lower-bound factor for the squared exterior norm in terms of the squared coefficient norm. -/
def targetLow (n : ℕ) (R b η : ℝ) :=
  (2*b*R)⁻¹*Real.exp (-R*b^2-2*R*b*η-R*(η+window n/(2*b*R))^2)*(3/4)

theorem target_coercive (u : ι → Lp ℂ 2 μ) (ho : Orthonormal ℂ u) (n : ℕ) {R b η : ℝ} (hR : 0 <
    R) (hb : 0 < b) (hη : 0 ≤ η)
    (B : Set (Y × ℝ)) (upper : univ ×ˢ Ioi η ⊆ B) (C : ι → Fin (n + 1) → ℂ) :
    targetLow n R b η*(∑ j, ∑ l, ‖C j l‖^2) ≤ ‖commonTargetMap u n hR hb η B C‖^2 := by
  let W := targetWindow n R b η
  let P := (univ : Set Y) ×ˢ Ioi (0:ℝ)
  let h := fun i => normalTarget (C i) R b η
  have hi := rowField_memLp u (fun j => normalTarget_memLp (C j) hR hb η)
  have bound := mass_window_exterior (μ:=μ.prod volume) B P (univ ×ˢ W)
    (fun p hx => upper ⟨hx.1,hx.2.1⟩) (fun p hx => ⟨hx.1,lt_of_le_of_lt hη hx.2.1⟩)
    (MeasurableSet.univ.prod measurableSet_Ioi) (MeasurableSet.univ.prod measurableSet_Ioc)
    (rowField u h) ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
  rw [rowField_rect_iso u ho (fun j => normalTarget_memLp (C j) hR hb η)] at bound
  have norm := normSq_of_rep (commonTargetMap u n hR hb η B C) (f:=productTarget u C R b
      η) (((hi.indicator (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet).restrict
      B).coeFn_toLp)
  rw [norm]; apply bound.trans'
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [show massOn volume W (h j)=windowEnergy (C j) R b η from window_energy_eq _ _ _ _]
  apply (gaussianTarget_window (C j) hR hb hη).trans'
  unfold targetLow; exact le_of_eq (by ring)

theorem target_injective (u : ι → Lp ℂ 2 μ) (ho : Orthonormal ℂ u) (n : ℕ) {R b η : ℝ} (hR : 0 <
    R) (hb : 0 < b)
    (hη : 0 ≤ η) (B : Set (Y × ℝ)) (upper : univ ×ˢ Ioi η ⊆ B) :
    Function.Injective (commonTargetMap u n hR hb η B) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro C hc
  have h := target_coercive u ho n hR hb hη B upper C
  rw [hc,norm_zero,zero_pow (by decide : 2≠0)] at h
  have pos : 0<targetLow n R b η := by unfold targetLow; positivity
  have neg := nonpos_of_mul_nonpos_right h pos
  ext j l
  have lo := Finset.single_le_sum (f:=fun j => ∑ i, ‖C j i‖^2)
    (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have loo := Finset.single_le_sum (f:=fun i => ‖C j i‖^2) (fun i _ => sq_nonneg
      _) (Finset.mem_univ l)
  have eq := le_antisymm (loo.trans (lo.trans neg)) (sq_nonneg _)
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [sq] using eq))

end U22P
