/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.Cells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The faces and the edges of `{p, q}` are cells

For the three systems of mirrors of `LeanPool.RegularTilings.Mirrors`, the base face is homeomorphic
to the plane and the base edge to the line, for all `p, q ≠ 1`, infinite orders included. With
`LeanPool.RegularTilings.Cells` this shows that the tiling `{p, q}` is a cell decomposition of the
sphere, of the plane or of the upper half-plane, in which every face has `p` edges and every vertex
is on `q` edges.

## Main results

* `plane_hasCells`, `hyp_hasCells`, `sph_hasCells`: the base face and the base edge are cells.
* `sph_isCellular`, `plane_isCellular`, `hyp_isCellular`: the tiling is a cell decomposition.

## Implementation notes

The base face and the base edge are defined by strict inequalities between linear combinations of
the equations of the three mirrors. In each geometry there is a chart in which these equations are
affine up to a positive factor: the plane itself, the map `z ↦ (re z, |z|²)` on the half-plane, and
on the sphere the central projection from the centre of the face, which contains the face in its
open hemisphere. So the face and the edge are open convex sets in the chart.
-/

@[expose] public section

namespace LeanPool.RegularTilings

open Real Topology MirrorSystem

/-- The end of a path is in the closure of a set which contains the other points of the path. -/
theorem mem_closure_of_path {X : Type*} [TopologicalSpace X] {T : Set X} {c : ℝ → X}
    (hc : ContinuousAt c 1) (h : ∀ r, 0 ≤ r → r < 1 → c r ∈ T) : c 1 ∈ closure T :=
  mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ)) (hc.mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr => h r hr.1.le hr.2)

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type*} [Group W]
  (cs : CoxeterSystem (schlafliMatrix hp hq) W)

/-! ### The plane -/

section Plane

variable (h : coeff p ^ 2 + coeff q ^ 2 = 4)

theorem plane_hasCells : HasCells cs (planeMirrors hp hq h) := by
  have hS := planeMirrors_isTame hp hq h
  have hf : ∀ j z, (planeMirrors hp hq h).f j z = Plane.eqn (coeff p / 2) (coeff q / 2) j z :=
    fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x _ y _
    have hc : Continuous fun r : ℝ => ((1 - r : ℝ) : ℂ) * x + (r : ℂ) * y := by fun_prop
    have h1 := mem_closure_of_path (T := {z | ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ i,
      (planeMirrors hp hq h).f i z = a * (planeMirrors hp hq h).f i x +
        b * (planeMirrors hp hq h).f i y}) hc.continuousAt fun r hr hr1 =>
      ⟨1 - r, r, sub_pos.2 hr1, hr, fun i => ?_⟩
    · simpa using h1
    · rw [hf, hf, hf]
      simp only [Plane.eqn, Plane.form, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      ring
  · refine Nonempty.map (Homeomorph.setCongr (Set.univ_inter _).symm).trans ?_
    refine exists_homeomorph_star cs hS ((Set.univ_inter _).symm ▸ hS.baseFace_nonempty cs) id id
      isOpen_univ convex_univ continuousOn_id (fun _ _ => Set.mem_univ _) continuousOn_id
      (fun _ _ => rfl) (fun _ _ => ⟨Set.mem_univ _, rfl⟩) (planeMirrors hp hq h).f ?_
      (fun _ => 1) (fun _ _ => one_pos) (fun _ _ _ => (one_mul _).symm)
    intro j x y s t hst
    rw [hf, hf, hf]
    simp only [Plane.eqn, Plane.form, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    linear_combination -(Plane.coef (coeff p / 2) (coeff q / 2) j).2.2 * hst
  · refine exists_homeomorph_star cs hS (hS.baseEdge_nonempty cs) Complex.im (fun t : ℝ => ⟨0, t⟩)
      isOpen_univ convex_univ ?_ (fun t _ => ?_) Complex.continuous_im.continuousOn
      (fun _ _ => rfl) (fun x hx => ⟨Set.mem_univ _, ?_⟩)
      ![fun t => t, fun t => 1 - coeff p / 2 * t, fun _ => 0] ?_
      (fun _ => 1) (fun _ _ => one_pos) (fun j t _ => ?_)
    · exact (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    · exact Plane.eqn_two _ _ _
    · refine Complex.ext ?_ rfl
      have := hx.1
      exact ((Plane.eqn_two _ _ _).symm.trans this).symm
    · intro j x y s t hst
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      · linear_combination -hst
      · ring
    · rw [hf, one_mul]
      fin_cases j
      · exact Plane.eqn_zero _ _ _
      · refine (Plane.eqn_one _ _ _).trans ?_
        change 1 - coeff q / 2 * 0 - coeff p / 2 * t = 1 - coeff p / 2 * t
        ring
      · exact Plane.eqn_two _ _ _

end Plane

/-! ### The half-plane -/

section HalfPlane

open UpperHalfPlane

variable (h : 4 < coeff p ^ 2 + coeff q ^ 2)

/-- The point of the half-plane with real part `v.1` and square of the modulus `v.2`. In the chart
`z ↦ (re z, |z|²)` the geodesics are segments of lines. -/
noncomputable def hypPoint (v : ℝ × ℝ) : ℍ := ofComplex ⟨v.1, √(v.2 - v.1 ^ 2)⟩

theorem hypPoint_re {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) : (hypPoint v).re = v.1 := by
  rw [hypPoint, ofComplex_apply_of_im_pos (sqrt_pos.2 (sub_pos.2 hv))]
  rfl

theorem hypPoint_im {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) : (hypPoint v).im = √(v.2 - v.1 ^ 2) := by
  rw [hypPoint, ofComplex_apply_of_im_pos (sqrt_pos.2 (sub_pos.2 hv))]
  rfl

theorem hypPoint_im_sq {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) :
    (hypPoint v).im ^ 2 = v.2 - v.1 ^ 2 := by
  rw [hypPoint_im hv, sq_sqrt (sub_pos.2 hv).le]

theorem hypPoint_chart (z : ℍ) : hypPoint (z.re, z.re ^ 2 + z.im ^ 2) = z := by
  have hz : z.re ^ 2 < z.re ^ 2 + z.im ^ 2 := lt_add_of_pos_right _ (pow_pos z.im_pos 2)
  refine UpperHalfPlane.ext (Complex.ext (hypPoint_re hz) ?_)
  refine (hypPoint_im hz).trans ?_
  rw [add_sub_cancel_left, sqrt_sq z.im_pos.le]
  rfl

theorem continuousOn_hypPoint : ContinuousOn hypPoint {v | v.1 ^ 2 < v.2} := by
  have h1 : Continuous fun v : ℝ × ℝ => (⟨v.1, √(v.2 - v.1 ^ 2)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk
      (continuous_sqrt.comp (continuous_snd.sub (continuous_fst.pow 2))))
  rw [isEmbedding_coe.isInducing.continuousOn_iff]
  exact h1.continuousOn.congr fun v hv => Complex.ext (hypPoint_re hv) (hypPoint_im hv)

theorem convex_hyp : Convex ℝ {v : ℝ × ℝ | v.1 ^ 2 < v.2} := by
  rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy s t hs ht hst
  change x ^ 2 < x' at hx
  change y ^ 2 < y' at hy
  change (s * x + t * y) ^ 2 < s * x' + t * y'
  have h1 : (s * x + t * y) ^ 2 = s * x ^ 2 + t * y ^ 2 - s * t * (x - y) ^ 2 := by
    obtain rfl : t = 1 - s := by linarith
    ring
  have h2 := mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst
    subst hst
    linarith
  · have h3 := mul_lt_mul_of_pos_left hx hs'
    have h4 := mul_le_mul_of_nonneg_left hy.le ht
    linarith

/-- The equations of the three mirrors in the chart, up to a factor. -/
def hypAff (a b t : ℝ) : Fin 3 → ℝ × ℝ → ℝ :=
  ![fun v => v.2 - 1, fun v => (t - a) * v.2 - 2 * b * v.1 + a + t, fun v => 2 * v.1]

theorem hypAff_affine (a b t : ℝ) (j : Fin 3) (x y : ℝ × ℝ) (r s : ℝ) (hrs : r + s = 1) :
    hypAff a b t j (r • x + s • y) = r * hypAff a b t j x + s * hypAff a b t j y := by
  fin_cases j <;> simp only [hypAff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · linear_combination hrs
  · linear_combination -(a + t) * hrs
  · ring

theorem eqn_hypPoint (a b t : ℝ) (j : Fin 3) {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) :
    HalfPlane.eqn a b t j (hypPoint v) = (√(v.2 - v.1 ^ 2))⁻¹ * hypAff a b t j v := by
  have h1 := hypPoint_re hv
  have h2 := hypPoint_im_sq hv
  have h3 := hypPoint_im hv
  fin_cases j
  · refine (HalfPlane.eqn_zero _ _ _ _).trans ?_
    rw [h1, h2, h3, div_eq_inv_mul, add_sub_cancel]
    rfl
  · refine (HalfPlane.eqn_one _ _ _ _).trans ?_
    rw [h1, h2, h3, div_eq_inv_mul, add_sub_cancel]
    rfl
  · refine (HalfPlane.eqn_two _ _ _ _).trans ?_
    rw [h1, h3, div_eq_inv_mul]
    rfl

theorem hyp_hasCells : HasCells cs (hypMirrors hp hq h) := by
  have hS := hypMirrors_isTame hp hq h
  have hf : ∀ j z, (hypMirrors hp hq h).f j z =
      HalfPlane.eqn (coeff p / 2) (coeff q / 2) (hypT p q) j z := fun _ _ => rfl
  have ht := hypT_pos h
  have hre : ∀ z : ℍ, (hypMirrors hp hq h).f 2 z = 0 → z.re = 0 := fun z hz => by
    rw [hf, HalfPlane.eqn_two, div_eq_zero_iff, or_iff_left z.im_pos.ne'] at hz
    linarith
  have hhom : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  refine ⟨?_, ?_, ?_⟩
  · intro x _ y _
    let v : ℍ → ℝ × ℝ := fun z => (z.re, z.re ^ 2 + z.im ^ 2)
    have hv : ∀ z, v z ∈ {v : ℝ × ℝ | v.1 ^ 2 < v.2} := fun z =>
      lt_add_of_pos_right _ (pow_pos z.im_pos 2)
    have hopen : IsOpen {v : ℝ × ℝ | v.1 ^ 2 < v.2} :=
      isOpen_lt (continuous_fst.pow 2) continuous_snd
    have hs : ∀ z, 0 < √((v z).2 - (v z).1 ^ 2) := fun z => sqrt_pos.2 (sub_pos.2 (hv z))
    have hA : ∀ i z, hypAff (coeff p / 2) (coeff q / 2) (hypT p q) i (v z) =
        √((v z).2 - (v z).1 ^ 2) * (hypMirrors hp hq h).f i z := fun i z => by
      have h1 := eqn_hypPoint (coeff p / 2) (coeff q / 2) (hypT p q) i (hv z)
      rw [hypPoint_chart] at h1
      rw [hf, h1, mul_inv_cancel_left₀ (hs z).ne']
    let l : ℝ → ℝ × ℝ := fun r => (1 - r) • v x + r • v y
    have hl : Continuous l := by fun_prop
    have hl1 : l 1 = v y := by simp [l]
    have hc : ContinuousAt (fun r => hypPoint (l r)) 1 :=
      ContinuousAt.comp (g := hypPoint) (f := l)
        (hl1.symm ▸ continuousOn_hypPoint.continuousAt (hopen.mem_nhds (hv y))) hl.continuousAt
    have h1 := mem_closure_of_path (T := {z | ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ i,
      (hypMirrors hp hq h).f i z = a * (hypMirrors hp hq h).f i x +
        b * (hypMirrors hp hq h).f i y}) hc fun r hr hr1 => ?_
    · change hypPoint (l 1) ∈ _ at h1
      rwa [hl1, hypPoint_chart] at h1
    · have hr2 : 0 < 1 - r := sub_pos.2 hr1
      have hlr := convex_hyp (hv x) (hv y) hr2.le hr (sub_add_cancel 1 r)
      have hρ := inv_pos.2 (sqrt_pos.2 (sub_pos.2 hlr))
      refine ⟨_, _, mul_pos hρ (mul_pos hr2 (hs x)), mul_nonneg hρ.le (mul_nonneg hr (hs y).le),
        fun i => ?_⟩
      rw [hf]
      refine (eqn_hypPoint _ _ _ i hlr).trans ?_
      rw [hypAff_affine _ _ _ i _ _ _ _ (sub_add_cancel 1 r), hA, hA]
      ring
  · refine Nonempty.map (fun e : _ ≃ₜ ℝ × ℝ => (Homeomorph.setCongr (Set.univ_inter _).symm).trans
      (e.trans hhom)) ?_
    refine exists_homeomorph_star cs hS ((Set.univ_inter _).symm ▸ hS.baseFace_nonempty cs)
      (fun z : ℍ => (z.re, z.re ^ 2 + z.im ^ 2)) hypPoint
      (isOpen_lt (continuous_fst.pow 2) continuous_snd) convex_hyp continuousOn_hypPoint
      (fun _ _ => Set.mem_univ _) (Continuous.continuousOn ?_) (fun v hv => Prod.ext ?_ ?_)
      (fun z _ => ⟨lt_add_of_pos_right _ (pow_pos z.im_pos 2), hypPoint_chart z⟩)
      (hypAff (coeff p / 2) (coeff q / 2) (hypT p q)) (hypAff_affine _ _ _)
      (fun v => (√(v.2 - v.1 ^ 2))⁻¹) (fun v hv => inv_pos.2 (sqrt_pos.2 (sub_pos.2 hv)))
      (fun j v hv => eqn_hypPoint _ _ _ j hv)
    · exact continuous_re.prodMk ((continuous_re.pow 2).add (continuous_im.pow 2))
    · exact hypPoint_re hv
    · change (hypPoint v).re ^ 2 + (hypPoint v).im ^ 2 = v.2
      rw [hypPoint_re hv, hypPoint_im_sq hv, add_sub_cancel]
  · have hs : ∀ s : ℝ, 0 < s → ((0, s) : ℝ × ℝ).1 ^ 2 < ((0, s) : ℝ × ℝ).2 := fun s hs => by
      simpa using hs
    refine exists_homeomorph_star cs hS (hS.baseEdge_nonempty cs) (fun z : ℍ => z.im ^ 2)
      (fun s => hypPoint (0, s)) isOpen_Ioi (convex_Ioi 0)
      (continuousOn_hypPoint.comp (continuous_const.prodMk continuous_id).continuousOn hs)
      (fun s h0 => ?_) (continuous_im.pow 2).continuousOn (fun s h0 => ?_)
      (fun z hz => ⟨pow_pos z.im_pos 2, ?_⟩)
      (fun j s => hypAff (coeff p / 2) (coeff q / 2) (hypT p q) j (0, s)) ?_
      (fun s => (√(s - 0 ^ 2))⁻¹)
      (fun s h0 => inv_pos.2 (sqrt_pos.2 (sub_pos.2 (hs s h0))))
      (fun j s h0 => eqn_hypPoint _ _ _ j (hs s h0))
    · refine (eqn_hypPoint _ _ _ 2 (hs s h0)).trans ?_
      simp [hypAff]
    · refine (hypPoint_im_sq (hs s h0)).trans ?_
      simp
    · have h1 := hypPoint_chart z
      rwa [hre z hz.1, zero_pow two_ne_zero, zero_add] at h1
    · intro j x y r s hrs
      refine Eq.trans ?_ (hypAff_affine _ _ _ j (0, x) (0, y) r s hrs)
      simp

end HalfPlane

/-! ### The sphere -/

section Sphere

open MirrorSystem

variable (h : coeff p ^ 2 + coeff q ^ 2 < 4)

/-- The point of the sphere on the half-line of a vector. -/
noncomputable def sphPoint (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) : Sphere.S2 :=
  ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩

theorem sphPoint_apply (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) (i : Fin 3) :
    (sphPoint w hw).val i = ‖w‖⁻¹ * w i := rfl

theorem sphPoint_eq {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c)
    (x : Sphere.S2) (hx : w = c • x.val) : sphPoint w hw = x := by
  have h1 : ‖w‖ = c := by
    rw [hx, norm_smul, mem_sphere_zero_iff_norm.1 x.property, mul_one, norm_of_nonneg hc.le]
  refine Subtype.ext ?_
  change ‖w‖⁻¹ • w = x.val
  rw [h1, hx, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem continuous_sphPoint {E : Type*} [TopologicalSpace E] {w : E → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ v, w v ≠ 0) (hc : Continuous w) : Continuous fun v => sphPoint (w v) (hw v) :=
  ((hc.norm.inv₀ fun v => norm_ne_zero_iff.2 (hw v)).smul hc).subtype_mk _

theorem continuous_vec {E : Type*} [TopologicalSpace E] {f g k : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : Continuous k) :
    Continuous fun v => (!₂[f v, g v, k v] : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> assumption

theorem continuous_coord (i : Fin 3) : Continuous fun x : Sphere.S2 => x.val i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (by fun_prop)

/-- The scalar product with the centre `(t, 0, b)` of the base face. -/
noncomputable def height (a b t : ℝ) (x : Sphere.S2) : ℝ := (t ^ 2 + b ^ 2) * Sphere.eqn a b t 2 x +
  b * Sphere.eqn a b t 1 x + a * b * Sphere.eqn a b t 0 x

theorem height_eq (a b t : ℝ) (x : Sphere.S2) :
    height a b t x = t * (t * x.val 0 + b * x.val 2) := by
  rw [height, Sphere.eqn_zero, Sphere.eqn_one, Sphere.eqn_two]
  ring

/-- The base face is in the open hemisphere around its centre. -/
theorem height_pos {x : Sphere.S2} (hx : x ∈ baseFace cs (sphMirrors hp hq h)) :
    0 < sphT p q * x.val 0 + coeff q / 2 * x.val 2 := by
  have hS := sphMirrors_isTame hp hq h
  have ht := sphT_pos h
  have ht2 := sphT_sq h
  set S := sphMirrors hp hq h with hSdef
  have hf : ∀ j x, Sphere.eqn (coeff p / 2) (coeff q / 2) (sphT p q) j x = S.f j x :=
    fun _ _ => rfl
  have hinv : ∀ g ∈ cs.parabolic {0, 1}, ∀ x,
      height (coeff p / 2) (coeff q / 2) (sphT p q) (S.act cs g x) =
        height (coeff p / 2) (coeff q / 2) (sphT p q) x := by
    intro g hg x
    refine parabolic_induction cs (P := fun g => height (coeff p / 2) (coeff q / 2) (sphT p q)
      (S.act cs g x) = height (coeff p / 2) (coeff q / 2) (sphT p q) x) (by simp)
      (fun i hi g ih => ?_) hg
    rw [← ih, S.act_mul_apply, S.act_simple, height, height, hf, hf, hf, hf, hf, hf, S.f_r, S.f_r,
      S.f_r, two_mul_cos hp hq, two_mul_cos hp hq, two_mul_cos hp hq]
    rcases hi with rfl | rfl
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination coeff q * S.f 1 (S.act cs g x) * ht2
  obtain ⟨g, hg, y, hy, h2, rfl⟩ := (hS.star_eq _).1 hx
  have h3 := hinv g hg y
  rw [height_eq] at h3
  refine pos_of_mul_pos_right (a := sphT p q) (h3 ▸ ?_) ht.le
  rw [height, hf, hf, hf]
  have h4 := h2 2 (by decide)
  have h5 := hy 0
  have h6 := hy 1
  have h7 := coeff_nonneg hq
  have h8 := coeff_nonneg hp
  positivity

/-- The equations of the three mirrors in the chart of the base face, up to a factor. -/
noncomputable def sphAff (a b t : ℝ) : Fin 3 → ℝ × ℝ → ℝ :=
  ![fun v => v.1, fun v => (t ^ 2 + b ^ 2) * v.2 - a * v.1, fun v => t - b * v.2]

theorem sph_hasCells : HasCells cs (sphMirrors hp hq h) := by
  have hS := sphMirrors_isTame hp hq h
  have hpos := fun x => height_pos cs h (x := x)
  have ht := sphT_pos h
  have hf : ∀ j z, (sphMirrors hp hq h).f j z =
      Sphere.eqn (coeff p / 2) (coeff q / 2) (sphT p q) j z := fun _ _ => rfl
  have hhom : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  generalize ha : coeff p / 2 = a at hf
  generalize hb : coeff q / 2 = b at hf hpos
  have ha0 : 0 ≤ a := by rw [← ha]; linarith [coeff_nonneg hp]
  generalize sphT p q = t at *
  have hN : 0 < t ^ 2 + b ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => |1 - r| • x.val + |r| • y.val
    have hwc : Continuous w := by fun_prop
    have hin : ∀ i r, inner ℝ (Sphere.coef a b t i) (w r) =
        |1 - r| * (sphMirrors hp hq h).f i x + |r| * (sphMirrors hp hq h).f i y := fun i r => by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hf, hf]
      rfl
    have hw0 : ∀ r, w r ≠ 0 := fun r h0 => by
      have h1 : ∀ i, |1 - r| * (sphMirrors hp hq h).f i x = 0 ∧
          |r| * (sphMirrors hp hq h).f i y = 0 := fun i => by
        refine (add_eq_zero_iff_of_nonneg (mul_nonneg (abs_nonneg _) (hx i))
          (mul_nonneg (abs_nonneg _) (hy i))).1 ?_
        rw [← hin, h0, inner_zero_right]
      obtain ⟨i, hi⟩ := hS.ne_zero x
      obtain ⟨j, hj⟩ := hS.ne_zero y
      have h2 := (mul_eq_zero.1 (h1 i).1).resolve_right hi
      have h3 := (mul_eq_zero.1 (h1 j).2).resolve_right hj
      rw [abs_eq_zero] at h2 h3
      linarith
    have h1 := mem_closure_of_path (T := {z | ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ i,
      (sphMirrors hp hq h).f i z = a * (sphMirrors hp hq h).f i x +
        b * (sphMirrors hp hq h).f i y}) (continuous_sphPoint hw0 hwc).continuousAt
      fun r hr hr1 => ?_
    · rwa [sphPoint_eq (hw0 1) one_pos y (by simp [w])] at h1
    · have hs : 0 < ‖w r‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hw0 r))
      refine ⟨_, _, mul_pos hs (abs_pos.2 (sub_pos.2 hr1).ne'),
        mul_nonneg hs.le (abs_nonneg r), fun i => ?_⟩
      rw [mul_assoc, mul_assoc, ← mul_add, ← hin, hf]
      exact real_inner_smul_right _ _ _
  · let w : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v => !₂[t - b * v.2, v.1, b + t * v.2]
    have hw : ∀ v, t * w v 0 + b * w v 2 = t ^ 2 + b ^ 2 := fun v => by
      change t * (t - b * v.2) + b * (b + t * v.2) = _
      ring
    have hw0 : ∀ v, w v ≠ 0 := fun v h0 => by
      have h1 := hw v
      rw [h0, PiLp.zero_apply, PiLp.zero_apply] at h1
      linarith
    have hwc : Continuous w := continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)
    refine Nonempty.map (fun e : _ ≃ₜ ℝ × ℝ => (Homeomorph.setCongr
      (Set.univ_inter _).symm).trans (e.trans hhom)) ?_
    refine exists_homeomorph_star cs hS ((Set.univ_inter _).symm ▸ hS.baseFace_nonempty cs)
      (fun x : Sphere.S2 => ((t ^ 2 + b ^ 2) * x.val 1 / (t * x.val 0 + b * x.val 2),
        (t * x.val 2 - b * x.val 0) / (t * x.val 0 + b * x.val 2)))
      (fun v => sphPoint (w v) (hw0 v)) isOpen_univ convex_univ
      (continuous_sphPoint hw0 hwc).continuousOn
      (fun _ _ => Set.mem_univ _) ?_ (fun v _ => ?_)
      (fun x hx => ⟨Set.mem_univ _, ?_⟩) (sphAff a b t) (fun j x y r s hrs => ?_)
      (fun v => ‖w v‖⁻¹) (fun v _ => inv_pos.2 (norm_pos_iff.2 (hw0 v))) (fun j v _ => ?_)
    · have h0 := continuous_coord 0
      have h1 := continuous_coord 1
      have h2 := continuous_coord 2
      refine ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) <;>
      exact fun x hx => (hpos x hx.2).ne'
    · have hs : 0 < ‖w v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hw0 v))
      simp only [sphPoint_apply]
      rw [show t * (‖w v‖⁻¹ * w v 0) + b * (‖w v‖⁻¹ * w v 2) = ‖w v‖⁻¹ * (t ^ 2 + b ^ 2) by
        rw [← hw v]; ring]
      refine Prod.ext ?_ ?_
      · change (t ^ 2 + b ^ 2) * (‖w v‖⁻¹ * v.1) / _ = v.1
        rw [div_eq_iff (by positivity)]
        ring
      · change (t * (‖w v‖⁻¹ * (b + t * v.2)) - b * (‖w v‖⁻¹ * (t - b * v.2))) / _ = v.2
        rw [div_eq_iff (by positivity)]
        ring
    · have hl := hpos x hx.2
      refine sphPoint_eq _ (div_pos hN hl) x (PiLp.ext fun i => ?_)
      rw [PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · change t - b * ((t * x.val 2 - b * x.val 0) / (t * x.val 0 + b * x.val 2)) =
          (t ^ 2 + b ^ 2) / (t * x.val 0 + b * x.val 2) * x.val 0
        field_simp
        ring
      · change (t ^ 2 + b ^ 2) * x.val 1 / (t * x.val 0 + b * x.val 2) =
          (t ^ 2 + b ^ 2) / (t * x.val 0 + b * x.val 2) * x.val 1
        ring
      · change b + t * ((t * x.val 2 - b * x.val 0) / (t * x.val 0 + b * x.val 2)) =
          (t ^ 2 + b ^ 2) / (t * x.val 0 + b * x.val 2) * x.val 2
        field_simp
        ring
    · fin_cases j <;> simp only [sphAff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · ring
      · linear_combination -t * hrs
    · rw [hf]
      fin_cases j
      · exact Sphere.eqn_zero _ _ _ _
      · refine (Sphere.eqn_one _ _ _ _).trans ?_
        simp only [sphPoint_apply]
        change t * (‖w v‖⁻¹ * (b + t * v.2)) - b * (‖w v‖⁻¹ * (t - b * v.2)) -
          a * (‖w v‖⁻¹ * v.1) = ‖w v‖⁻¹ * ((t ^ 2 + b ^ 2) * v.2 - a * v.1)
        ring
      · exact Sphere.eqn_two _ _ _ _
  · let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[0, s, 1]
    have hw0 : ∀ s, w s ≠ 0 := fun s h0 => by
      have h1 : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      exact one_ne_zero h1
    have hwc : Continuous w := continuous_vec continuous_const continuous_id continuous_const
    have hpos2 : ∀ x ∈ baseEdge cs (sphMirrors hp hq h), x.val 0 = 0 ∧ 0 < x.val 2 := fun x hx => by
      have h2 : x.val 0 = 0 := (Sphere.eqn_two a b t x).symm.trans hx.1
      refine ⟨h2, ?_⟩
      have h1 := hx.2 1 (one_mem _) 1 (by decide)
      have h3 := hx.2 _ (cs.simple_mem_parabolic (i := 0) (by simp)) 1 (by decide)
      rw [map_one, IsometryEquiv.coe_one, id, hf, Sphere.eqn_one, h2] at h1
      rw [act_simple, (sphMirrors hp hq h).f_r, two_mul_cos hp hq, hf, hf, Sphere.eqn_one,
        Sphere.eqn_zero, h2] at h3
      have h4 : (!![-2, coeff p, 0; coeff p, -2, coeff q; 0, coeff q, -2] : Matrix _ _ ℝ) 0 1 =
        2 * a := by rw [← ha]; exact (mul_div_cancel₀ _ two_ne_zero).symm
      rw [h4] at h3
      exact pos_of_mul_pos_right (a := t) (by linarith) ht.le
    refine exists_homeomorph_star cs hS (hS.baseEdge_nonempty cs)
      (fun x : Sphere.S2 => x.val 1 / x.val 2)
      (fun s => sphPoint (w s) (hw0 s)) isOpen_univ convex_univ
      (continuous_sphPoint hw0 hwc).continuousOn (fun s _ => ?_)
      ((continuous_coord 1).continuousOn.div (continuous_coord 2).continuousOn
        fun x hx => (hpos2 x hx).2.ne') (fun s _ => ?_) (fun x hx => ⟨Set.mem_univ _, ?_⟩)
      ![fun s => s, fun s => t - a * s, fun _ => 0] (fun j x y r s hrs => ?_)
      (fun v => ‖w v‖⁻¹) (fun v _ => inv_pos.2 (norm_pos_iff.2 (hw0 v))) (fun j s _ => ?_)
    · refine (Sphere.eqn_two a b t _).trans ?_
      rw [sphPoint_apply]
      exact mul_zero _
    · have hs : ‖w s‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hw0 s))
      change ‖w s‖⁻¹ * s / (‖w s‖⁻¹ * 1) = s
      rw [mul_one, mul_div_cancel_left₀ _ hs]
    · obtain ⟨h0, h2⟩ := hpos2 x hx
      refine sphPoint_eq _ (inv_pos.2 h2) x (PiLp.ext fun i => ?_)
      rw [PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · change (0 : ℝ) = (x.val 2)⁻¹ * x.val 0
        rw [h0, mul_zero]
      · exact div_eq_inv_mul _ _
      · exact (inv_mul_cancel₀ h2.ne').symm
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      · linear_combination -t * hrs
      · ring
    · rw [hf]
      fin_cases j
      · exact Sphere.eqn_zero _ _ _ _
      · refine (Sphere.eqn_one _ _ _ _).trans ?_
        simp only [sphPoint_apply]
        change t * (‖w s‖⁻¹ * 1) - b * (‖w s‖⁻¹ * 0) - a * (‖w s‖⁻¹ * s) = ‖w s‖⁻¹ * (t - a * s)
        ring
      · refine (Sphere.eqn_two _ _ _ _).trans ?_
        change ‖w s‖⁻¹ * 0 = ‖w s‖⁻¹ * 0
        rfl

end Sphere

/-! ### The three cases -/

/-- The spherical tiling `{p, q}` is a cell decomposition of the sphere. -/
theorem sph_isCellular (h : coeff p ^ 2 + coeff q ^ 2 < 4) : IsCellular cs (sphMirrors hp hq h) :=
  (sph_hasCells cs h).isCellular (sphMirrors_isTame hp hq h)

/-- The Euclidean tiling `{p, q}` is a cell decomposition of the plane. -/
theorem plane_isCellular (h : coeff p ^ 2 + coeff q ^ 2 = 4) :
    IsCellular cs (planeMirrors hp hq h) :=
  (plane_hasCells cs h).isCellular (planeMirrors_isTame hp hq h)

/-- The hyperbolic tiling `{p, q}` is a cell decomposition of the upper half-plane. -/
theorem hyp_isCellular (h : 4 < coeff p ^ 2 + coeff q ^ 2) : IsCellular cs (hypMirrors hp hq h) :=
  (hyp_hasCells cs h).isCellular (hypMirrors_isTame hp hq h)

end LeanPool.RegularTilings
