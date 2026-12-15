/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.ProjectiveRay
import LeanPool.C179Clock.C179Fold.CompleteGate
public import LeanPool.C179Clock.C179Analytic.OriginalFourChart

/-! # Native Window

Support for the physical clock synchronization theorem. -/

@[expose] public section
noncomputable section
namespace C179Winding.NativeWindow
open A62U5.Deck C179Winding.ProjectiveRay Matrix UpperHalfPlane Set Metric MeasureTheory Polynomial
open C179Analytic.OriginalFourChart C179Analytic.FiveTermClock
  C179Analytic.QuadraticClockSameMeasurement
open scoped UpperHalfPlane MatrixGroups ENNReal
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel
section IntrinsicGap
variable {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
  [IsIsometricSMul Γ X] [ProperlyDiscontinuousSMul Γ X]

omit [IsIsometricSMul Γ X] in
/-- Proper discontinuity and torsion-freeness force a free action. -/
theorem stabilizer_trivial [IsMulTorsionFree Γ] (g : Γ) (x : X) (h : g • x = x) : g = 1 :=
  A62U5.Deck.stabilizer_trivial g x h

/-- One positive displacement bound, independent of both the nonidentity
element and the point. Compactness is of the actual orbit quotient, not of X. -/
theorem uniform_gap [LocallyCompactSpace X] [IsMulTorsionFree Γ]
    [CompactSpace (Quotient (MulAction.orbitRel Γ X))] :
    ∃ ε : ℝ, 0<ε ∧ ∀ g : Γ, g≠1 → ∀ x : X, ε ≤ dist x (g • x) :=
  A62U5.Deck.uniform_gap (Γ := Γ) (X := X)

end IntrinsicGap
/-- A sequence consisting of two geometric terms and a constant. -/
def boost (a b eta r s : ℝ) (k : Nat) : ℝ := a*r^k + b*s^k + eta
/-- Apply a positive real dilation to an upper-half-plane port. -/
def scalePt (s : ℝ) (hs : 0 < s) (v : ℍ) : ℍ :=
  ⟨⟨s*v.re, s*v.im⟩, mul_pos hs v.im_pos⟩

/-- The coefficient of positive powers of the dilation factor in the distance cosh. -/
def plusCoeff (u v : ℍ) := (v.re^2 + v.im^2)/(2*u.im*v.im)
/-- The coefficient of negative powers of the dilation factor in the distance cosh. -/
def minusCoeff (u v : ℍ) := (u.re^2 + u.im^2)/(2*u.im*v.im)
/-- The term of the distance cosh independent of the dilation. -/
def transverse (u v : ℍ) := -(u.re*v.re)/(u.im*v.im)

theorem plusCoeff_pos (u v : ℍ) : 0 < plusCoeff u v := by
  have := u.im_pos; have := v.im_pos
  unfold plusCoeff; positivity

theorem minusCoeff_pos (u v : ℍ) : 0 < minusCoeff u v := by
  have := u.im_pos; have := v.im_pos
  unfold minusCoeff; positivity

theorem scale_cosh_distance (u v : ℍ) {s : ℝ} (hs : 0 < s) :
    Real.cosh (dist u (scalePt s hs v)) =
       plusCoeff u v*s + minusCoeff u v*s⁻¹ + transverse u v := by
  rw [UpperHalfPlane.cosh_dist']
  change ((u.re-s*v.re)^2 + u.im^2 + (s*v.im)^2)/(2*u.im*(s*v.im)) = _
  unfold plusCoeff minusCoeff transverse
  field_simp [u.im_ne_zero,v.im_ne_zero,hs.ne']; ring

/-- Distance between the first port and the second port after `k` winding steps. -/
def wind (r : ℝ) (hr : 0 < r) (u v : ℍ) (k : ℕ) : ℝ :=
  dist u (scalePt (r^k) (pow_pos hr _) v)

theorem wind_boost {r : ℝ} (hr : 0 < r) (u v : ℍ) (k : ℕ) :
    Real.cosh (wind r hr u v k) =
      boost (plusCoeff u v) (minusCoeff u v) (transverse u v) r r⁻¹ k := by
  simpa [wind,boost,inv_pow] using scale_cosh_distance u v (pow_pos hr k)
theorem boost_strict_of_first {a b r s : ℝ} (eta : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (hr1 : r ≠ 1)
    (h0 : boost a b eta r s 0 < boost a b eta r s 1) :
    StrictMono (boost a b eta r s) := by
  apply strictMono_nat_of_lt_succ
  intro k; induction k with
  | zero => exact h0
  | succ k ih =>
    have hpos : 0 < a*r^k*(r-1)^2 :=
      mul_pos (mul_pos ha (pow_pos hr k)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1))
    have hnn : 0 ≤ b*s^k*(s-1)^2 := by positivity
    simp only [boost,pow_succ] at ih ⊢
    nlinarith [hpos,hnn]

theorem reciprocal_gt_two {r : ℝ} (hr : 1 < r) : 2 < r+r⁻¹ := by
  have h : 0 < r := by linarith
  have he : r*(r+r⁻¹-2) = (r-1)^2 := by
    field_simp [h.ne']; ring
  have hp : 0 < (r-1)^2 := sq_pos_of_pos (sub_pos.mpr hr)
  have := pos_of_mul_pos_right (he ▸ hp) h.le
  linarith

/-- The orientation is selected after fixing the actual ports. All subsequent
distances for that orientation are strictly increasing. -/
theorem wind_monotone_direction {r : ℝ} (hr : 1 < r) (u v : ℍ) :
    let h : 0<r := by linarith
    StrictMono (wind r h u v) ∨ StrictMono (wind r⁻¹ (inv_pos.mpr h) u v) := by
  dsimp only
  have h : 0<r := by linarith
  have hs := inv_pos.mpr h
  let a := plusCoeff u v; let b := minusCoeff u v; let t := transverse u v
  have ha := plusCoeff_pos u v; have hb := minusCoeff_pos u v
  have hab : 0 < (a+b)*(r+r⁻¹-2) :=
    mul_pos (add_pos ha hb) (sub_pos.mpr (reciprocal_gt_two hr))
  have firsts : boost a b t r r⁻¹ 0 < boost a b t r r⁻¹ 1 ∨
      boost a b t r⁻¹ r 0 < boost a b t r⁻¹ r 1 := by
    simp only [boost, pow_zero, pow_one, mul_one, add_lt_add_iff_right]
    by_contra! h'; nlinarith
  have liftM {s : ℝ} (hs : 0<s) (hm : StrictMono (boost a b t s s⁻¹)) :
      StrictMono (wind s hs u v) := by
    intro i j hij
    have h' := hm hij
    change boost (plusCoeff u v) (minusCoeff u v) (transverse u v) s s⁻¹ i <
      boost (plusCoeff u v) (minusCoeff u v) (transverse u v) s s⁻¹ j at h'
    rw [←wind_boost hs,←wind_boost hs] at h'
    simpa only [Real.cosh_lt_cosh,abs_of_nonneg (dist_nonneg : 0 ≤ dist _ _),wind] using h'
  rcases firsts with hf | hr'
  · exact Or.inl (liftM h (boost_strict_of_first t ha hb h hs hr.ne' hf))
  · apply Or.inr; apply liftM hs; rw [inv_inv]
    apply boost_strict_of_first t ha hb hs h _ hr'
    exact fun he => hr.ne' (inv_eq_one.mp he)
private theorem ordered_roots (t : ℝ) (h : 4 < t ^ 2) :
    ∃ l m : ℝ, l+m=t ∧ l*m=1 ∧ l≠m ∧ 1<l/m := by
  let s := Real.sqrt (t^2-4)
  have hs : 0<s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s^2=t^2-4 := Real.sq_sqrt (by linarith)
  let l := (t+s)/2; let m := (t-s)/2
  have sum : l+m=t := by dsimp [l,m]; ring
  have prod : l*m=1 := by dsimp [l,m]; nlinarith
  have ne : l≠m := by dsimp [l,m]; linarith
  have hmn : m≠0 := by intro he; simp [he] at prod
  have hln : l≠0 := by intro he; simp [he] at prod
  have hrat : 0 < l / m := by
    rw [div_eq_mul_inv, show m⁻¹ = l from (eq_inv_of_mul_eq_one_left prod).symm]
    exact mul_self_pos.mpr hln
  rcases lt_or_gt_of_ne (show l/m≠1 by simpa [div_eq_iff hmn] using ne) with hl|hr
  · refine ⟨m,l,by rwa [add_comm],by rwa [mul_comm],ne.symm,?_⟩
    simpa using (one_lt_inv₀ hrat).mpr hl
  · exact ⟨l,m,sum,prod,ne,hr⟩

private theorem cyclic_vector (a b c d : ℝ) (hd : a * d - b * c = 1) (ht : 4 < (a + d) ^ 2) :
    ∃ x y : ℝ, x*(c*x+d*y)-y*(a*x+b*y)≠0 := by
  by_cases hc : c=0
  · by_cases hb : b=0
    · have hne : d ≠ a := by
        intro he
        rw [he] at ht hd
        rw [hb, hc] at hd
        nlinarith
      exact ⟨1, 1, by simpa [hb, hc] using sub_ne_zero.mpr hne⟩
    · use 0,1; simpa using hb
  · use 1,0; simpa using hc

private theorem intertwining (a b c d x y l m : ℝ) (hd : a * d - b * c = 1)
    (hs : l + m = a + d) (hp : l * m = 1) :
    let X := a*x+b*y
    let Y := c*x+d*y
    !![a,b;c,d] * !![X-m*x,X-l*x;Y-m*y,Y-l*y] =
      !![X-m*x,X-l*x;Y-m*y,Y-l*y] * !![l,0;0,m] := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination (a*x+b*y)*(-hs) + x*(hp-hd)
  · linear_combination (a*x+b*y)*(-hs) + x*(hp-hd)
  · linear_combination (c*x+d*y)*(-hs) + y*(hp-hd)
  · linear_combination (c*x+d*y)*(-hs) + y*(hp-hd)

private theorem diag_scale (l m : ℝ) (hp : l * m = 1) (hr : 0 < l / m) (z : ℍ) :
    let D : RGL := GeneralLinearGroup.mkOfDetNeZero !![l,0;0,m] (by simp [Matrix.det_fin_two,hp])
    D • z=scalePt (l/m) hr z := by
  dsimp only
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by simp [GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,hp])]
  have value : (l : ℂ) * (z : ℂ) / (m : ℂ) = ⟨l / m * z.re, l / m * z.im⟩ := by
    apply Complex.ext <;> simp
      [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    all_goals field_simp [show m ≠ 0 by intro he; simp [he] at hp]
  simpa [num, denom, scalePt] using value

/-- From a positive displacement gap and a determinant-one representative,
construct the two real eigenlines and a coordinate change with multiplier r>1. -/
theorem axis_of_gap (g : RGL) (hd : g.det.val = 1)
    {ε : ℝ} (hε : 0 < ε) (hg : ∀ z : ℍ, ε≤dist z (g • z)) :
    ∃ (P : RGL) (r : ℝ) (hr : 0<r), 1<r ∧ ∀ z : ℍ, g • (P • z)=P • (scalePt r hr z) := by
  let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
  have detg : a*d-b*c=1 := by simpa [GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,a,b,c,d]
    using hd
  have H := discr_pos (a+d) 1 (by norm_num) (by
    intro z hz he
    apply ProjectiveRay.not_gap_of_unit_root g (by simp [hd]) hz _ hε hg
    simp [Matrix.det_fin_two]
    dsimp [a,d] at he; push_cast at he
    have det' := congrArg (fun r : ℝ => (r:ℂ)) detg
    dsimp [a,b,c,d] at det'; push_cast at det'
    linear_combination he+det')
  have tpos : 4<(a+d)^2 := by linarith
  obtain ⟨l,m,hs,hp,hne,hr⟩ := ordered_roots (a+d) tpos
  obtain ⟨x,y,hcyc⟩ := cyclic_vector a b c d detg tpos
  let X := a*x+b*y
  let Y := c*x+d*y
  let M : Mat2 ℝ := !![X-m*x,X-l*x;Y-m*y,Y-l*y]
  have dm : M.det≠0 := by
    have H : M.det=(l-m)*(x*Y-y*X) := by simp [M,Matrix.det_fin_two]; ring
    rw [H]; exact mul_ne_zero (sub_ne_zero.mpr hne) hcyc
  let P : RGL := GeneralLinearGroup.mkOfDetNeZero M dm
  let D : RGL := GeneralLinearGroup.mkOfDetNeZero !![l,0;0,m] (by simp [Matrix.det_fin_two,hp])
  have GM : g.val=!![a,b;c,d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have GD : g*P=P*D := by
    apply Units.ext
    change g.val*M=M*!![l,0;0,m]
    rw [GM]; exact intertwining a b c d x y l m detg hs hp
  refine ⟨P,l/m,by linarith,hr,?_⟩
  intro z; rw [←mul_smul,GD,mul_smul,diag_scale l m hp (by linarith)]
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- Both actual ports arbitrary; select the generator or its inverse *after*
the ports and winding seed are fixed. Strict monotonicity starts at mark zero. -/
theorem guest_direction (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)]
    (g : Γ) (hne : g ≠ 1) (hs : ProjGenLinGroup.signDet g.val = 1) (u v : ℍ) :
    StrictMono (fun n : ℕ => dist u (g^n • v)) ∨
    StrictMono (fun n : ℕ => dist u (g⁻¹^n • v)) :=
  A62U5.Deck.guest_direction Γ g hne hs u v

attribute [local instance] surfaceCont

theorem orbit_net (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    {D : ℝ} (hD : DiamLe Γ D) (u v : ℍ) : ∃ g : Γ, dist u (g • v) ≤ D :=
  A62U5.Deck.orbit_net Γ hD u v

theorem radial_point (u : ℍ) (r : ℝ) (hr : 0 ≤ r) : ∃ z : ℍ, dist u z=r :=
  A62U5.Deck.radial_point u r hr

/-- A nonidentity guest deck element displacing u at most 2D.
The exact constant (no +epsilon) follows from a finite minimum. -/
theorem short_element (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    {D : ℝ} (hD : DiamLe Γ D) (h0 : 0 ≤ D) (u : ℍ) :
    ∃ g : Γ, g≠1 ∧ dist u (g • u) ≤ 2*D :=
  A62U5.Deck.short_element Γ hD h0 u

/-- One seed mark in every forward interval [t,t+2D]. -/
theorem gate_seed (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    {D t : ℝ} (hD : DiamLe Γ D) (h0 : 0 ≤ D) (ht : 0 ≤ t) (u v : ℍ) :
    ∃ g : Γ, dist u (g • v) ∈ Icc t (t+2*D) :=
  A62U5.Deck.gate_seed Γ hD h0 ht u v

/-- From the actual quotient diameter bound, construct a single seed and
a single positive generator producing all L+3 consecutive, strictly increasing
guest distances within the prescribed gate (arbitrary starting t≥0). -/
theorem acquire_gate (Δ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Δ]
    [ProperlyDiscontinuousSMul Δ ℍ] [CompactSpace (HostSurface Δ)]
    {D t : ℝ} (hD : DiamLe Δ D) (h0 : 0 ≤ D) (ht : 0 ≤ t)
    (o : Bool) (orient : o = true → PositiveHost Δ) (a b : ℍ) (L : ℕ) :
    ∃ g w : Δ, ProjGenLinGroup.signDet g.val=1 ∧
      StrictMono (fun k : ℕ => dist a (g^k • (w • b))) ∧
      ∀ i, i<L+3 → dist a (g^i • (w • b)) ∈ Icc t (t+gateWidth o L D) :=
  A62U5.Deck.acquire_gate Δ hD h0 ht o orient a b L

private theorem clock_strict (P : ℝ[X]) (hP : P.natDegree ≤ 2)
    (dP : ∀ t, 0 ≤ t → 0 < P.derivative.eval t) : StrictMonoOn (fun t => P.eval t) (Ici 0) := by
  obtain ⟨h₁,h₂⟩ := monotone_clock_coefficients P hP dP
  have ep : P = C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2 :=
    (P.as_sum_range_C_mul_X_pow' (n := 3) (by omega)).trans (by simp [Finset.sum_range_succ])
  have e (x : ℝ) : P.eval x = P.coeff 0+P.coeff 1*x+P.coeff 2*x^2 := by
    calc P.eval x = (C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2).eval x :=
           congrArg (fun T : ℝ[X] => T.eval x) ep
         _ = _ := by simp
  intro x hx y hy hxy
  have hs : x^2≤y^2 := (sq_le_sq₀ hx hy).mpr hxy.le
  change P.eval x < P.eval y
  rw [e,e]
  linarith only [mul_lt_mul_of_pos_left hxy h₁,mul_le_mul_of_nonneg_left hs h₂]

/-- The entire forward *unmarked complete window* supplies a single native
guest axis progression, 13 physical host labels, and all three inverse-site
separation and analytic/algebraic-germ conditions, through the original
fit. No winding, recurrence, normalized coefficients, good-port certificate,
or section is supplied. Kept separate from the still-needed Ax/affine readback. -/
theorem printed_unlabelled_window_to_original_germs (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (s : Set Chart) :
    ∀ᵐ z ∂(((chartLeb.restrict s).withDensity (fun x => ENNReal.ofReal (((x.val 1*x.val
      3)^2)⁻¹))).map
      (quotientPorts Γ)), ∀ (u v : ℍ), Quotient.mk _ u=z.1 → Quotient.mk _ v=z.2 →
      ∀ (Δ : Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (HostSurface Δ)] (D t : ℝ), DiamLe Δ D → 0≤D → 0≤t →
      ∀ (o : Bool), (o=true → PositiveHost Δ) → ∀ (a b : ℍ) (P Q : ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ r, 0≤r → 0<P.derivative.eval r) →
        (∀ r, 0≤r → 0<Q.derivative.eval r) →
        let width := if o then 26*D else 50*D
        (∀ h : Δ, dist a (h • b) ∈ Icc t (t+width) →
          ∃ k : Γ, P.eval (dist u (k • v))=Q.eval (dist a (h • b))) →
        ∃ (g w : Δ) (k : Fin 13 → Γ) (τ : ℝ),
          let y := fun n : ℕ => dist a (g^n • (w • b))
          let x := fun i : Fin 13 => dist u (k i • v)
          let p := fun i => (k i)⁻¹ • u
          StrictMono y ∧ StrictMono x ∧ (∀ i : Fin 13, y i.val ∈ Icc t (t+width) ∧
            P.eval (x i)=Q.eval (y i.val)) ∧
          (∀ n, Real.cosh (y (n+3))-Real.cosh (y n)=τ*(Real.cosh (y (n+2))-Real.cosh (y (n+1)))) ∧
          (∀ i, v.re≠(p i).re) ∧ (∀ i j, v.re≠((p i).re+(p j).re)/2) ∧ Function.Injective p ∧
          OriginalGerms (fun i => (k i).val) u v (fun i => y i.val) P Q := by
  filter_upwards [printed_chart_all_same_marks Γ s] with z hz
  intro u v hu hv Δ _ _ _ D t hD h0 ht o ho a b P Q hP hQ dP dQ
  dsimp only
  intro gate
  have hw : gateWidth o 10 D = if o then 26*D else 50*D := by cases o <;> simp [gateWidth,stepCost]
    <;> ring
  obtain ⟨g,w,sg,mono,loc⟩ := acquire_gate Δ hD h0 ht o ho a b 10
  rw [hw] at loc
  let y := fun n : ℕ => dist a (g^n • (w • b))
  have get (i : Fin 13) : ∃ k : Γ, P.eval (dist u (k • v))=Q.eval (y i.val) := by
    obtain ⟨k,hk⟩ := gate (g^i.val*w) (by simpa only [mul_smul] using loc i.val i.isLt)
    exact ⟨k,by simpa only [mul_smul] using hk⟩
  choose k hm using get
  obtain ⟨τ,rec⟩ := ProjectiveRay.guest_trace g.val sg
  have rec' (n : ℕ) : Real.cosh (y (n+3))-Real.cosh (y n)=τ*(Real.cosh (y (n+2))-Real.cosh (y
    (n+1))) :=
    rec a (w • b) n
  have hx : StrictMono (fun i => dist u (k i • v)) := by
    intro i j hij
    have hlt : Q.eval (y i.val)<Q.eval (y j.val) := clock_strict Q hQ dQ dist_nonneg dist_nonneg
      (mono hij)
    rw [←hm i,←hm j] at hlt
    exact ((clock_strict P hP dP).lt_iff_lt dist_nonneg dist_nonneg).mp hlt
  refine ⟨g,w,k,τ,mono,hx,fun i => ⟨loc i.val i.isLt,hm i⟩,rec',?_⟩
  exact hz u v hu hv k (fun i => y i.val) τ P Q hP hQ dQ (fun _ => dist_nonneg)
    (fun _ _ hij => mono hij) hm (fun n => rec' n.val)


end C179Winding.NativeWindow
