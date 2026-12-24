/-
Adapted from gpartin/C19Core at commit 08d4e14fc0b26857a08f631224cb58794a5abeae.
The upstream source is MIT-licensed; this downstream copy preserves the source attribution.
-/

/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.LongWaveEquations

/-! LeanPool C19Core coarse-graining module. -/

set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option linter.style.openClassical false

@[expose] public section
namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: VectorLayer. -/
abbrev VectorLayer (Site : Type) := Site → SiteVector

/-- Exported C19Core declaration: vectorLayer. -/
def vectorLayer (q : State Site) : VectorLayer Site := atSite q

/-- Exported C19Core declaration: stateOfLayer. -/
def stateOfLayer (q : VectorLayer Site) : State Site :=
  ⟨fun i => (q i).1, fun i => (q i).2⟩

@[simp] theorem stateOfLayer_vectorLayer (q : State Site) : stateOfLayer (vectorLayer q) = q :=
  by cases q; rfl

@[simp] theorem vectorLayer_stateOfLayer (q : VectorLayer Site) : vectorLayer (stateOfLayer q) = q :=
  by funext i; exact Prod.eta _

/-- These are the two transported channels of the native action. -/
def channels (p : SiteVector) : SiteVector := (wedge p.2 p.1, p.2)

/-- Response of the two native rows to an exterior-area difference and a χ spring difference. -/
def transportResponse (p : SiteVector) (d : SiteVector) : SiteVector :=
  (c3ScaleReal (1 / (19:ℝ)^2) (wedgeAdjoint p.2 d.1),
    -c3ScaleReal (1 / (19:ℝ)^2) (wedgeAdjoint p.1 d.1) + d.2)

/-- Exported C19Core declaration: transportResponseAdd. -/
def transportResponseAdd (p : SiteVector) : SiteVector →+ SiteVector where
  toFun := transportResponse p
  map_zero' := by
    apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [transportResponse, c3ScaleReal, wedgeAdjoint]
  map_add' a b := by
    apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [transportResponse, c3ScaleReal, wedgeAdjoint] <;> ring

/-- Exported C19Core declaration: endpoint_eq_transport. -/
theorem endpoint_eq_transport (q : State Site) (e : Bond Site) (i : Site) :
    endpointGradient q e i = transportResponseAdd (atSite q i)
      (e.weight • (channels (atSite q e.source) - channels (atSite q e.target))) := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [transportResponseAdd, transportResponse, channels, atSite, endpointGradient,
      areaGradient, springGradient, bondAreaDifference, chiBondDifference, difference_eq_sub,
      c3ScaleReal, wedgeAdjoint, Complex.real_smul] <;> ring

/-- Exported C19Core declaration: vectorStencil. -/
def vectorStencil (g : C19Lattice Site) (u : VectorLayer Site) (i : Site) : SiteVector :=
  ∑ n, (2 * c19Weight n) • (u (g.neighbor i n) - u i)

/-- Exported C19Core declaration: localForce. -/
def localForce (p : SiteVector) : SiteVector :=
  -onsiteGradient (stateOfLayer (fun _ : Unit => p)) ()

/-- Exported C19Core declaration: vectorForce. -/
def vectorForce (g : C19Lattice Site) (q : VectorLayer Site) : VectorLayer Site :=
  fun i => localForce (q i) + transportResponse (q i) (vectorStencil g (channels ∘ q) i)

/-- Exported C19Core declaration: directed_stencil. -/
private theorem directed_stencil [Fintype Site] [DecidableEq Site] (g : C19Lattice Site)
    (u : VectorLayer Site) (i : Site) :
    (∑ e : C19Edge Site,
      ((if (c19Bond g e).source = i then
        (c19Bond g e).weight • (u (c19Bond g e).source - u (c19Bond g e).target) else 0) -
       (if (c19Bond g e).target = i then
        (c19Bond g e).weight • (u (c19Bond g e).source - u (c19Bond g e).target) else 0))) =
      -vectorStencil g u i := by
  classical
  let edge := fun e : C19Edge Site => c19Bond g e
  let amount := fun e => (edge e).weight • (u (edge e).source - u (edge e).target)
  let out := fun e => if (edge e).source = i then amount e else 0
  let incoming := fun e => if (edge e).target = i then amount e else 0
  let rev : C19Edge Site ≃ C19Edge Site :=
    { toFun := reverseC19Edge g
      invFun := reverseC19Edge g
      left_inv := fun e => reverse_edge_involutive g e
      right_inv := fun e => reverse_edge_involutive g e }
  have hrev (e : C19Edge Site) : incoming (rev e) = -out e := by
    have hre : rev e = reverseC19Edge g e := rfl
    rw [hre]
    dsimp only [incoming, out, amount, edge]
    rw [c19_reverse_bond_source, c19_reverse_bond_target, c19_reverse_bond_weight]
    split
    · rw [← smul_neg, neg_sub]
    · simp
  have hin : (∑ e, incoming e) = -(∑ e, out e) := by
    rw [← rev.sum_comp incoming]
    simp_rw [hrev, Finset.sum_neg_distrib]
  have hout : (∑ e, out e) = -(∑ n, c19Weight n • (u (g.neighbor i n) - u i)) := by
    change (∑ e : Site × C19Neighbor,
      if e.1 = i then c19Weight e.2 • (u e.1 - u (g.neighbor e.1 e.2)) else 0) = _
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [← smul_neg, neg_sub]
  change (∑ e, (out e - incoming e)) = _
  rw [Finset.sum_sub_distrib, hin, hout, vectorStencil]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [two_mul, add_smul]
  abel

/-- Exported C19Core declaration: native_vector_force. -/
theorem native_vector_force [Fintype Site] (g : C19Lattice Site) (q : State Site) :
    vectorLayer (LeanGauge.acceleration q (c19Bond g)) = vectorForce g (vectorLayer q) := by
  classical
  funext i
  change atSite (LeanGauge.acceleration q (c19Bond g)) i = _
  rw [acceleration_eq_neg_gradient, siteGradient]
  let u := channels ∘ vectorLayer q
  let T := transportResponseAdd (atSite q i)
  have he (e : C19Edge Site) (b : Prop) [Decidable b] :
      (if b then endpointGradient q (c19Bond g e) i else 0) =
        T (if b then (c19Bond g e).weight •
          (u (c19Bond g e).source - u (c19Bond g e).target) else 0) := by
    split <;> simp [T, u, vectorLayer, endpoint_eq_transport]
  simp only [he, ← map_sub, ← map_sum, neg_add]
  rw [directed_stencil]
  simp only [map_neg, neg_neg]
  rfl

/-- Exported C19Core declaration: native_vector_step. -/
theorem native_vector_step [Fintype Site] (g : C19Lattice Site) (h : ℝ) (old now : State Site) :
    vectorLayer (LeanGauge.advance h (c19Bond g) old now) =
      2 • vectorLayer now - vectorLayer old + h^2 • vectorForce g (vectorLayer now) := by
  rw [← native_vector_force g now]
  funext i
  apply Prod.ext <;> funext j <;>
    simp [LeanGauge.advance, vectorLayer, atSite, Complex.real_smul, two_mul]

/-- Exported C19Core declaration: ChannelHessian. -/
abbrev ChannelHessian := Fin 3 → Fin 3 → SiteVector

/-- Exported C19Core declaration: channelTrace. -/
def channelTrace (H : ChannelHessian) : SiteVector := ∑ a, H a a

/-- Exported C19Core declaration: channelCurvature. -/
def channelCurvature (H : ChannelHessian) (n : C19Neighbor) : SiteVector :=
  ∑ a, ∑ b, ((c19Coord a n : ℝ) * (c19Coord b n : ℝ)) • H a b

/-- Exported C19Core declaration: channel_curvature_sum. -/
theorem channel_curvature_sum (H : ChannelHessian) :
    ∑ n, c19Weight n • channelCurvature H n = (12:ℝ) • channelTrace H := by
  classical
  have hm (a b : Fin 3) :
      ∑ n : C19Neighbor, c19Weight n * ((c19Coord a n : ℝ) * (c19Coord b n : ℝ)) =
        if a = b then 12 else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (c19_second_moment_isotropic a b)
    simp only [c19SecondMoment, Int.cast_sum, Int.cast_mul,
      ← c19_weight_is_integer_weight, mul_assoc] at h
    by_cases hab : a = b <;> simpa [hab] using h
  unfold channelCurvature channelTrace
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := C19Neighbor), ← Finset.sum_smul, hm]
  simp [ite_smul]

/-- Exported C19Core declaration: vectorSymmetric. -/
def vectorSymmetric (g : C19Lattice Site) (u : VectorLayer Site) (i : Site)
    (n : C19Neighbor) : SiteVector :=
  (u (g.neighbor i n) - u i) + (u (g.neighbor i (c19Reverse n)) - u i)

/-- Exported C19Core declaration: vectorStencil_eq_symmetric. -/
theorem vectorStencil_eq_symmetric (g : C19Lattice Site) (u : VectorLayer Site) (i : Site) :
    vectorStencil g u i = ∑ n, c19Weight n • vectorSymmetric g u i n := by
  let rev : C19Neighbor ≃ C19Neighbor :=
    ⟨c19Reverse, c19Reverse, c19_reverse_involutive, c19_reverse_involutive⟩
  have h := rev.sum_comp (fun n => c19Weight n • (u (g.neighbor i n) - u i))
  change (∑ n, c19Weight (c19Reverse n) • (u (g.neighbor i (c19Reverse n)) - u i)) = _ at h
  simp_rw [c19_reverse_weight] at h
  unfold vectorStencil vectorSymmetric
  simp_rw [two_mul, add_smul, smul_add, Finset.sum_add_distrib, h]

/-- Exported C19Core declaration: ChannelTaylor. -/
def ChannelTaylor (g : C19Lattice Site) (ε M : ℝ) (u : VectorLayer Site)
    (H : Site → ChannelHessian) : Prop :=
  ∀ i n, ‖vectorSymmetric g u i n - ε^2 • channelCurvature (H i) n‖ ≤ M*ε^4

/-- Exported C19Core declaration: vector_stencil_consistency. -/
theorem vector_stencil_consistency (g : C19Lattice Site) (ε M : ℝ)
    (u : VectorLayer Site) (H : Site → ChannelHessian) (hT : ChannelTaylor g ε M u H) (i : Site) :
    ‖vectorStencil g u i - (12*ε^2) • channelTrace (H i)‖ ≤ 24*M*ε^4 := by
  have ht : (12*ε^2) • channelTrace (H i) =
      ∑ n, c19Weight n • (ε^2 • channelCurvature (H i) n) := by
    simp_rw [smul_smul, mul_comm (c19Weight _) (ε^2), ← smul_smul, ← Finset.smul_sum]
    rw [channel_curvature_sum]
    simp only [smul_smul, mul_comm]
  rw [vectorStencil_eq_symmetric, ht, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ n, ‖c19Weight n •
        (vectorSymmetric g u i n - ε^2 • channelCurvature (H i) n)‖ := norm_sum_le _ _
    _ ≤ ∑ n : C19Neighbor, c19Weight n * (M*ε^4) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (c19_weight_positive n)]
      exact mul_le_mul_of_nonneg_left (hT i n) (c19_weight_positive n).le
    _ = _ := by rw [← Finset.sum_mul, weights_sum]; ring

/-- Exported C19Core declaration: norm_adjoint. -/
private theorem norm_adjoint (p d : C3) : ‖wedgeAdjoint p d‖ ≤ 2*‖p‖*‖d‖ := by
  have hp (j : Fin 3) : ‖star (p j)‖ ≤ ‖p‖ :=
    (norm_star (p j)).le.trans (norm_le_pi_norm p j)
  have hd (j : Fin 3) : ‖d j‖ ≤ ‖d‖ := norm_le_pi_norm d j
  have hm (a b : Fin 3) : ‖star (p a) * d b‖ ≤ ‖p‖*‖d‖ := by
    rw [norm_mul]
    gcongr <;> first | exact hp a | exact hd b
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  fin_cases j <;> simp only [wedgeAdjoint]
  · calc
      _ ≤ ‖-(star (p 1) * d 0)‖ + ‖star (p 2) * d 1‖ := by
        rw [← neg_mul]
        exact norm_sub_le _ _
      _ ≤ _ := by rw [norm_neg, two_mul, add_mul]; exact add_le_add (hm _ _) (hm _ _)
  · exact (norm_sub_le _ _).trans (by rw [two_mul, add_mul]; exact add_le_add (hm _ _) (hm _ _))
  · exact (norm_add_le _ _).trans (by rw [two_mul, add_mul]; exact add_le_add (hm _ _) (hm _ _))

/-- Exported C19Core declaration: scale_norm. -/
private theorem scale_norm (r : ℝ) (u : C3) : ‖c3ScaleReal r u‖ = |r| * ‖u‖ := by
  have he : c3ScaleReal r u = r • u := by funext j; rfl
  rw [he, norm_smul, Real.norm_eq_abs]

/-- Exported C19Core declaration: response_bound. -/
theorem response_bound (p d : SiteVector) (M : ℝ) (hM : 0 ≤ M) (hp : ‖p‖ ≤ M) :
    ‖transportResponse p d‖ ≤ (1+2*M/19^2)*‖d‖ := by
  have hbound (u : C3) (hu : ‖u‖ ≤ M) :
      ‖c3ScaleReal (1/(19:ℝ)^2) (wedgeAdjoint u d.1)‖ ≤ (2*M/19^2)*‖d‖ := by
    rw [scale_norm, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1/19^2 : ℝ) * (2*‖u‖*‖d.1‖) :=
        mul_le_mul_of_nonneg_left (norm_adjoint u d.1) (by positivity)
      _ ≤ (1/19^2 : ℝ) * (2*M*‖d‖) := by
        gcongr
        exact norm_fst_le d
      _ = _ := by ring
  change max ‖c3ScaleReal (1/19^2) (wedgeAdjoint p.2 d.1)‖
    ‖-c3ScaleReal (1/19^2) (wedgeAdjoint p.1 d.1)+d.2‖ ≤ _
  apply max_le_iff.mpr
  have hd : 0 ≤ ‖d‖ := norm_nonneg _
  refine ⟨(hbound p.2 ((norm_snd_le p).trans hp)).trans (by linarith), ?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, add_mul, one_mul, add_comm ‖d‖]
  exact add_le_add (hbound p.1 ((norm_fst_le p).trans hp)) (norm_snd_le d)

/-- Both rows of the first spatially corrected continuum force. Its channels
are the Laplacians of χ ∧ Ψ and χ on the macro coordinate. -/
def effectiveVectorForce (ε : ℝ) (q : VectorLayer Site)
    (H : Site → ChannelHessian) : VectorLayer Site := fun i =>
  localForce (q i) + transportResponse (q i) ((12*ε^2) • channelTrace (H i))

/-- Exported C19Core declaration: effectiveVectorForce_rows. -/
theorem effectiveVectorForce_rows (ε : ℝ) (q : VectorLayer Site)
    (H : Site → ChannelHessian) (i : Site) :
    let p := (q i).1
    let c := (q i).2
    let lap := channelTrace (H i)
    (effectiveVectorForce ε q H i).1 =
      c3ScaleReal (-(density p + density c)) p +
        c3ScaleReal (12*ε^2/19^2) (wedgeAdjoint c lap.1) ∧
    (effectiveVectorForce ε q H i).2 =
      c3ScaleReal (-(density p + 3*(density c-19^2)^5/19^8)) c -
        c3ScaleReal (12*ε^2/19^2) (wedgeAdjoint p lap.1) +
        c3ScaleReal (12*ε^2) lap.2 := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [effectiveVectorForce, localForce, onsiteGradient, stateOfLayer, transportResponse,
      wedgeAdjoint, c3ScaleReal, Complex.real_smul] <;> ring

/-- Exported C19Core declaration: full_spatial_consistency. -/
theorem full_spatial_consistency [Fintype Site] (g : C19Lattice Site)
    (ε Mx M : ℝ) (q : VectorLayer Site) (H : Site → ChannelHessian)
    (hM : 0 ≤ M) (hMx : 0 ≤ Mx) (hq : ‖q‖ ≤ M)
    (hT : ChannelTaylor g ε Mx (channels ∘ q) H) :
    ‖vectorForce g q - effectiveVectorForce ε q H‖ ≤ (1+2*M/19^2)*24*Mx*ε^4 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖localForce (q i) + transportResponseAdd (q i) _ -
    (localForce (q i) + transportResponseAdd (q i) _)‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← map_sub]
  refine (response_bound (q i) _ M hM ((norm_le_pi_norm q i).trans hq)).trans ?_
  have he := vector_stencil_consistency g ε Mx (channels ∘ q) H hT i
  calc
    _ ≤ (1+2*M/19^2)*(24*Mx*ε^4) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end
end C19Core.CoarseGraining
