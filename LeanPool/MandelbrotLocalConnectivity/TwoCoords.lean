/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocalAtTarget
public import LeanPool.MandelbrotLocalConnectivity.Passage
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import LeanPool.MandelbrotLocalConnectivity.Chains
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The incoming coordinate and the outgoing function at the root

Section 18 of [Jas26b] (pages 104-111), for a family of satellite components at their roots `r_H`.

Final statements (section `family`): `RootHyp.lemma_18_1bc`, `prop_18_2`, `lemma_18_3`,
`prop_18_4`, `lemma_18_5`,
`lemma_18_6`, `prop_18_7_family`, `prop_18_8_family`; `lemma_18_1a` is Lemma 18.1(a).
`chains_root` and `chains_julia`
give the hypotheses `Chains.Root` and (up to its two ACCEPTED fields) `Chains.Julia` of Section 21.

Hypotheses: `RootHyp` (with `Passage.PassageHyp`, `Basins`, Lemma 10.2(b)), `Centers` (Lemma 2.4,
for Lemma 18.5 only) and
`RiemannMapping` (for Lemma 18.6 only). All constants are chosen before the component; "for large
`k`" is `k₀ ≤ k`, and
every `o(1)` is a cutoff.

Differences from the proofs in the paper:
* 18.1(b): one turn contracts the positions near `0` and `1` (`contr_aux`), in place of the flow
  of Lemma 16.1.
* 18.2(b): `P = F_*^j(P₀)` with `P₀ ∈ D₀`, so no change of the origin is needed, and (18.1) holds
  on `|x| < 1/200`.
* 18.3(b): by the size of the steps, in place of (16.3); this gives `cΩ = 1/(8000 C0)` (`cOm`).
* 18.5: an ultrafilter in place of the diagonal argument.
* 18.6: the branches on an exhaustion of `V` are glued by the identity theorem, in place of the
  monodromy theorem.
* 18.8: conformal lifts of the maps of the half-plane, in place of the Riemann-Hurwitz formula and
  Jordan curves.
`Conf φ V` says that `φ` maps the half-plane conformally onto `V`, and `hypDist` is the hyperbolic
distance (curvature
`-1`) that such maps give. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real UpperHalfPlane

namespace MLC.Two

/-! ## Conformal parametrizations by the half-plane, and the hyperbolic metric -/

/-- The upper half-plane as a set. -/
def Hp : Set ℂ := {z | 0 < z.im}

lemma isOpen_Hp : IsOpen Hp := isOpen_lt continuous_const continuous_im
lemma convex_Hp : Convex ℝ Hp := convex_halfSpace_im_gt 0
lemma coe_mem (a : ℍ) : (a : ℂ) ∈ Hp := a.im_pos
lemma I_mem : (I : ℂ) ∈ Hp := by simp [Hp]

/--
`φ` is a conformal map of the half-plane onto `V`. A domain `V` has such a `φ` exactly if it is
simply connected
and not the whole plane (Riemann). -/
structure Conf (φ : ℂ → ℂ) (V : Set ℂ) : Prop where
  diff : DifferentiableOn ℂ φ Hp
  inj : InjOn φ Hp
  img : φ '' Hp = V

/-- The hyperbolic distance of a simply connected domain `V`, transported from the half-plane by a
Riemann map
(curvature `-1`, density `2/(1-|z|²)` in the disk, as in the paper). `Conf.hypDist_eq` shows that
it does not depend
on the Riemann map. -/
noncomputable def hypDist (V : Set ℂ) (z w : ℂ) : ℝ :=
  sInf {d | ∃ (φ : ℂ → ℂ) (a b : ℍ), Conf φ V ∧ φ a = z ∧ φ b = w ∧ d = dist a b}

/-- The Cayley map from the disk to the half-plane. -/
noncomputable def cay (w : ℂ) : ℂ := I * (1 + w) / (1 - w)
/-- Its inverse. -/
noncomputable def chi (z : ℂ) : ℂ := (z - I) / (z + I)

lemma one_sub_ne {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := by linear_combination -h
  simp [this] at hw

lemma add_I_ne {z : ℂ} (hz : z ∈ Hp) : z + I ≠ 0 := by
  intro h
  have := congrArg im h
  simp only [add_im, I_im, zero_im] at this
  have h2 : 0 < z.im := hz
  linarith

lemma cay_im (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : (cay w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h := one_sub_ne hw
  have h2 : normSq (1 - w) ≠ 0 := by simpa using h
  rw [cay, div_im, Complex.sq_norm, Complex.sq_norm]
  field_simp
  simp [normSq_apply]; ring

lemma cay_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : cay w ∈ Hp := by
  have h := norm_pos_iff.2 (one_sub_ne hw)
  have h1 : ‖w‖ < 1 := by simpa using hw
  change 0 < (cay w).im
  rw [cay_im w hw]
  exact div_pos (by nlinarith [norm_nonneg w]) (by positivity)

lemma chi_cay {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : chi (cay w) = w := by
  have h := one_sub_ne hw
  have h2 := add_I_ne (cay_mem hw)
  rw [chi, div_eq_iff h2, cay]; field_simp; ring

lemma chi_norm (a : ℍ) : ‖chi a‖ = Real.tanh (dist a UpperHalfPlane.I / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, chi, norm_div, dist_eq_norm, dist_eq_norm]
  simp

lemma chi_mem {z : ℂ} (hz : z ∈ Hp) : chi z ∈ ball (0 : ℂ) 1 := by
  have := chi_norm ⟨z, hz⟩
  rw [mem_ball_zero_iff]
  exact this ▸ Real.tanh_lt_one _

lemma cay_chi {z : ℂ} (hz : z ∈ Hp) : cay (chi z) = z := by
  have h := one_sub_ne (chi_mem hz)
  have h2 := add_I_ne hz
  have h3 : 1 - chi z = 2 * I / (z + I) := by rw [chi]; field_simp; ring
  rw [cay, h3, chi]; field_simp; ring_nf

lemma cay_diff : DifferentiableOn ℂ cay (ball 0 1) := fun w hw => by
  have := one_sub_ne hw
  unfold cay; fun_prop (disch := assumption)

lemma chi_diff : DifferentiableOn ℂ chi Hp := fun w hw => by
  have := add_I_ne hw
  unfold chi; fun_prop (disch := assumption)

lemma cay_inj : InjOn cay (ball 0 1) := fun a ha b hb h => by rw [← chi_cay ha, h, chi_cay hb]
lemma chi_inj : InjOn chi Hp := fun a ha b hb h => by rw [← cay_chi ha, h, cay_chi hb]
lemma cay_zero : cay 0 = I := by simp [cay]
lemma chi_I : chi I = 0 := by simp [chi]

/-- The distance to `i` in the disk coordinate. -/
lemma dist_I (a : ℍ) : dist a UpperHalfPlane.I = Real.log ((1 + ‖chi a‖) / (1 - ‖chi a‖)) :=
  by
  rw [chi_norm, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set d := dist a UpperHalfPlane.I
  have h1 := Real.exp_pos (d / 2)
  have h2 := Real.exp_pos (-(d / 2))
  have :
    (1 +
          (Real.exp (d / 2) - Real.exp (-(d / 2))) / 2 /
            ((Real.exp (d / 2) + Real.exp (-(d / 2))) / 2)) /
        (1 -
          (Real.exp (d / 2) - Real.exp (-(d / 2))) / 2 /
            ((Real.exp (d / 2) + Real.exp (-(d / 2))) / 2)) =
      Real.exp (d / 2) / Real.exp (-(d / 2)) :=
    by field_simp; ring
  rw [this, ← Real.exp_sub, Real.log_exp]; ring

lemma dist_I_mono {a b : ℍ} (h : ‖chi a‖ ≤ ‖chi b‖) :
    dist a UpperHalfPlane.I ≤ dist b UpperHalfPlane.I :=
  by
  have hb : ‖chi b‖ < 1 := by simpa using chi_mem (coe_mem b)
  rw [dist_I, dist_I]
  refine Real.log_le_log (div_pos (by positivity) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The affine map of the half-plane that sends `i` to `p`. -/
noncomputable def aff (p : ℍ) (z : ℂ) : ℂ := p.re + p.im * z

lemma aff_mem (p : ℍ) {z : ℂ} (hz : z ∈ Hp) : aff p z ∈ Hp := by
  change 0 < (aff p z).im
  have : (aff p z).im = p.im * z.im := by simp [aff]
  rw [this]; exact mul_pos p.im_pos hz

lemma aff_I (p : ℍ) : aff p I = p := by
  apply Complex.ext <;> simp [aff]

/-- `aff p` as a map of `ℍ`. -/
noncomputable def affH (p a : ℍ) : ℍ := ⟨aff p a, aff_mem p (coe_mem a)⟩

lemma coe_affH (p a : ℍ) : (affH p a : ℂ) = aff p a := rfl

lemma affH_dist (p a b : ℍ) : dist (affH p a) (affH p b) = dist a b :=
  by
  have h : ∀ a : ℍ, affH p a = p.re +ᵥ ((⟨p.im, p.im_pos⟩ : { x : ℝ // 0 < x }) • a) :=
    fun a => by
    apply UpperHalfPlane.ext
    rw [coe_affH, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul, aff]
    simp
  rw [h, h, (UpperHalfPlane.isometry_real_vadd _).dist_eq,
    (UpperHalfPlane.isometry_pos_mul _).dist_eq]

lemma affH_I (p : ℍ) : affH p UpperHalfPlane.I = p :=
  UpperHalfPlane.ext (by rw [coe_affH, UpperHalfPlane.coe_I, aff_I])

/-- The inverse of `aff p`. -/
noncomputable def affi (p : ℍ) (z : ℂ) : ℂ := (z - p.re) / p.im

lemma im_ne (p : ℍ) : (p.im : ℂ) ≠ 0 := by exact_mod_cast p.im_pos.ne'

lemma aff_affi (p : ℍ) (z : ℂ) : aff p (affi p z) = z := by
  have := im_ne p
  rw [aff, affi]; field_simp; ring

lemma affi_mem (p : ℍ) {z : ℂ} (hz : z ∈ Hp) : affi p z ∈ Hp := by
  have h1 : (aff p (affi p z)).im = p.im * (affi p z).im := by simp [aff]
  rw [aff_affi] at h1
  have h2 : 0 < z.im := hz
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 p.im_pos.le

lemma aff_diff (p : ℍ) : Differentiable ℂ (aff p) := by unfold aff; fun_prop
lemma affi_diff (p : ℍ) : Differentiable ℂ (affi p) := by unfold affi; fun_prop

lemma aff_image (p : ℍ) : aff p '' Hp = Hp := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact aff_mem p hw
  · intro hz; exact ⟨affi p z, affi_mem p hz, aff_affi p z⟩

lemma aff_inj (p : ℍ) : Function.Injective (aff p) := fun a b h => by
  have := im_ne p
  simp only [aff] at h
  exact mul_left_cancel₀ this (add_left_cancel h)

/-- **Schwarz-Pick** in the half-plane. -/
theorem schwarz_pick {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q Hp) (hm : MapsTo q Hp Hp)
    (a b : ℍ) : dist (⟨q a, hm (coe_mem a)⟩ : ℍ) ⟨q b, hm (coe_mem b)⟩ ≤ dist a b := by
  -- recenter `b` and `q b` at `i`
  set p : ℍ := ⟨q b, hm (coe_mem b)⟩ with hp
  set F : ℂ → ℂ := fun w => chi (affi p (q (aff b (cay w))))
  have hF : DifferentiableOn ℂ F (ball 0 1) :=
    by
    refine
      chi_diff.comp
        ((affi_diff p).comp_differentiableOn
          (hq.comp ((aff_diff b).comp_differentiableOn cay_diff) fun w hw =>
            aff_mem b (cay_mem hw)))
        fun w hw => ?_
    exact affi_mem p (hm (aff_mem b (cay_mem hw)))
  have hFm : MapsTo F (ball 0 1) (closedBall 0 1) := fun w hw =>
    ball_subset_closedBall (chi_mem (affi_mem p (hm (aff_mem b (cay_mem hw)))))
  have hbI : affi p (q b) = I := aff_inj p (by rw [aff_affi, aff_I])
  have hF0 : F 0 = 0 := by
    change chi (affi p (q (aff b (cay 0)))) = 0
    rw [cay_zero, aff_I, hbI, chi_I]
      -- the point
  set a' : ℍ := ⟨affi b a, affi_mem b (coe_mem a)⟩ with ha'
  have haa : affH b a' = a := UpperHalfPlane.ext (by rw [coe_affH]; exact aff_affi b a)
  set qa : ℍ := ⟨affi p (q a), affi_mem p (hm (coe_mem a))⟩
  have hqa : affH p qa = ⟨q a, hm (coe_mem a)⟩ :=
    UpperHalfPlane.ext (by rw [coe_affH]; exact aff_affi p _)
  have h1 :=
    Complex.norm_le_norm_of_mapsTo_ball hF hFm hF0 (z := chi a')
      (by simpa using chi_mem (coe_mem a'))
  have h2 : F (chi a') = chi qa :=
    by
    change chi (affi p (q (aff b (cay (chi a'))))) = _
    rw [cay_chi (coe_mem a')]
    have : aff b a' = a := aff_affi b a
    rw [this]
  rw [h2] at h1
  have h3 := dist_I_mono (a := qa) (b := a') h1
  have h4 : dist (⟨q a, hm (coe_mem a)⟩ : ℍ) p = dist qa UpperHalfPlane.I :=
    by
    have := affH_dist p qa UpperHalfPlane.I
    rwa [affH_I, hqa] at this
  have h5 : dist a b = dist a' UpperHalfPlane.I :=
    by
    have := affH_dist b a' UpperHalfPlane.I
    rwa [affH_I, haa] at this
  rw [h4, h5]; exact h3

namespace Conf
variable {φ ψ : ℂ → ℂ} {V W : Set ℂ}

lemma isOpen (h : Conf φ V) : IsOpen V := by
  rw [← h.img, isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := Koebe.deriv_ne_zero_of_injOn isOpen_Hp h.diff h.inj hz
  have h2 := (h.diff.analyticOnNhd isOpen_Hp z hz).hasStrictDerivAt.map_nhds_eq h1
  rw [← h2]; exact image_mem_map (isOpen_Hp.mem_nhds hz)

lemma mem (h : Conf φ V) {z : ℂ} (hz : z ∈ Hp) : φ z ∈ V := h.img ▸ mem_image_of_mem φ hz

lemma isPreconnected (h : Conf φ V) : IsPreconnected V := by
  rw [← h.img]; exact convex_Hp.isPreconnected.image _ h.diff.continuousOn

/-- The inverse map. -/
noncomputable def inv (φ : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn φ Hp

lemma inv_mem (h : Conf φ V) {z : ℂ} (hz : z ∈ V) : inv φ z ∈ Hp :=
  Function.invFunOn_mem (by rw [← h.img] at hz; exact hz)

lemma map_inv (h : Conf φ V) {z : ℂ} (hz : z ∈ V) : φ (inv φ z) = z :=
  Function.invFunOn_eq (by rw [← h.img] at hz; exact hz)

lemma inv_map (h : Conf φ V) {z : ℂ} (hz : z ∈ Hp) : inv φ (φ z) = z :=
  h.inj (h.inv_mem (h.mem hz)) hz (h.map_inv (h.mem hz))

lemma inv_hasDerivAt (h : Conf φ V) {z : ℂ} (hz : z ∈ V) :
    HasDerivAt (inv φ) (deriv φ (inv φ z))⁻¹ z :=
  by
  have hm := h.inv_mem hz
  have h1 := Koebe.deriv_ne_zero_of_injOn isOpen_Hp h.diff h.inj hm
  have h2 := (h.diff.analyticOnNhd isOpen_Hp _ hm).hasStrictDerivAt
  refine HasDerivAt.of_local_left_inverse ?_ h2.hasDerivAt h1 ?_
  · -- continuity: `φ` is open
    rw [ContinuousAt, tendsto_def]
    intro s hs
    have h3 : φ '' (s ∩ Hp) ∈ 𝓝 z :=
      by
      have h4 := h2.map_nhds_eq h1
      rw [h.map_inv hz] at h4
      rw [← h4]; exact image_mem_map (inter_mem hs (isOpen_Hp.mem_nhds hm))
    filter_upwards [h3] with y hy
    obtain ⟨x, ⟨hx, hxH⟩, rfl⟩ := hy
    rw [mem_preimage, h.inv_map hxH]; exact hx
  · filter_upwards [h.isOpen.mem_nhds hz] with y hy using h.map_inv hy

lemma inv_diff (h : Conf φ V) : DifferentiableOn ℂ (inv φ) V := fun _ hz =>
  (h.inv_hasDerivAt hz).differentiableAt.differentiableWithinAt

/-- Two Riemann maps give the same distances. -/
lemma dist_eq (h : Conf φ V) (h' : Conf ψ V) {a b a' b' : ℍ} (ha : φ a = ψ a') (hb : φ b = ψ b') :
    dist a b = dist a' b' := by
  have key : ∀ {φ ψ : ℂ → ℂ}, Conf φ V → Conf ψ V → ∀ {a b a' b' : ℍ}, φ a = ψ a' → φ b = ψ b' →
      dist a' b' ≤ dist a b := by
    intro φ ψ h h' a b a' b' ha hb
    have hq : DifferentiableOn ℂ (inv ψ ∘ φ) Hp := h'.inv_diff.comp h.diff fun z hz => h.mem hz
    have hm : MapsTo (inv ψ ∘ φ) Hp Hp := fun z hz => h'.inv_mem (h.mem hz)
    have := schwarz_pick hq hm a b
    have e1 : (⟨(inv ψ ∘ φ) a, hm (coe_mem a)⟩ : ℍ) = a' :=
      UpperHalfPlane.ext (by change inv ψ (φ a) = a'; rw [ha, h'.inv_map (coe_mem a')])
    have e2 : (⟨(inv ψ ∘ φ) b, hm (coe_mem b)⟩ : ℍ) = b' :=
      UpperHalfPlane.ext (by change inv ψ (φ b) = b'; rw [hb, h'.inv_map (coe_mem b')])
    rwa [e1, e2] at this
  exact le_antisymm (key h' h ha.symm hb.symm) (key h h' ha hb)

theorem hypDist_eq (h : Conf φ V) (a b : ℍ) : hypDist V (φ a) (φ b) = dist a b :=
  by
  have :
    {d | ∃ (ψ : ℂ → ℂ) (a' b' : ℍ), Conf ψ V ∧ ψ a' = φ a ∧ ψ b' = φ b ∧ d = dist a' b'} =
      {dist a b} :=
    by
    ext d; constructor
    · rintro ⟨ψ, a', b', hψ, ha, hb, rfl⟩; exact hψ.dist_eq h ha hb
    · rintro rfl; exact ⟨φ, a, b, h, rfl, rfl, rfl⟩
  rw [hypDist, this, csInf_singleton]

/-- Recentering. -/
lemma aff (h : Conf φ V) (p : ℍ) : Conf (φ ∘ aff p) V where
  diff := h.diff.comp (aff_diff p).differentiableOn fun _ hz => aff_mem p hz
  inj := fun a ha b hb hab => aff_inj p (h.inj (aff_mem p ha) (aff_mem p hb) hab)
  img := by rw [image_comp, aff_image, h.img]

lemma exists_center (h : Conf φ V) {z : ℂ} (hz : z ∈ V) : ∃ ψ, Conf ψ V ∧ ψ I = z :=
  ⟨_, h.aff ⟨inv φ z, h.inv_mem hz⟩, by rw [Function.comp, aff_I]; exact h.map_inv hz⟩

/-- A univalent function on `V` transports the parametrization. -/
lemma image (h : Conf φ V) (hd : DifferentiableOn ℂ ψ V) (hi : InjOn ψ V) :
    Conf (ψ ∘ φ) (ψ '' V)
    where
  diff := hd.comp h.diff fun _ hz => h.mem hz
  inj := hi.comp h.inj fun _ hz => h.mem hz
  img := by rw [image_comp, h.img]

end Conf

/-- A univalent map of the disk gives a parametrization. -/
lemma conf_of_disk {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1)) :
    Conf (ψ ∘ chi) (ψ '' ball 0 1) where
  diff := hd.comp chi_diff fun _ hz => chi_mem hz
  inj := hi.comp chi_inj fun _ hz => chi_mem hz
  img := by
    rw [image_comp]; congr 1
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact chi_mem hz
    · intro hw; exact ⟨cay w, cay_mem hw, chi_cay hw⟩

/-! ## Pulling back a Riemann map by a polynomial (covering theory and Riemann-Hurwitz) -/

lemma fiber_finite (P : Polynomial ℂ) (hP : P.natDegree ≠ 0) (y : ℂ) :
    ({z : ℂ | P.eval z = y}).Finite :=
  by
  have h2 : P - Polynomial.C y ≠ 0 := fun h =>
    hP (by rw [sub_eq_zero.1 h, Polynomial.natDegree_C])
  refine ((P - Polynomial.C y).roots.toFinset.finite_toSet).subset fun z hz => ?_
  have hz' : P.eval z = y := hz
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots h2, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
    hz', sub_self]

/--
A closed map with finite fibers restricts to a covering map on a component of the preimage of an
open set, if it is
a local homeomorphism there. -/
lemma comp_covering {F : ℂ → ℂ} (hFc : Continuous F) (hcl : IsClosedMap F)
    (hfin : ∀ y, ({z | F z = y}).Finite) {V' : Set ℂ} (hV' : IsOpen V') {p : ℂ}
    (hp : F p ∈ V') (hloc : IsLocalHomeomorphOn F (connectedComponentIn (F ⁻¹' V') p)) :
    IsCoveringMap
      (fun x : connectedComponentIn (F ⁻¹' V') p =>
        (⟨F x, connectedComponentIn_subset (F ⁻¹' V') p x.property⟩ : V')) :=
  by
  set V := connectedComponentIn (F ⁻¹' V') p with hV
  have hVo : IsOpen V := (hV'.preimage hFc).connectedComponentIn
  have hVs : V ⊆ F ⁻¹' V' := connectedComponentIn_subset _ _
  set q : V → V' := fun x => ⟨F x, hVs x.property⟩ with hq
  have hqc : Continuous q := (hFc.comp continuous_subtypeVal).subtype_mk _
  have hclosed : IsClosedMap q :=
    by
    have h1 : IsClosedMap (V'.restrictPreimage F) := hcl.restrictPreimage V'
    have h2 : IsClosedMap (inclusion hVs) :=
      by
      refine (IsClosedEmbedding.mk (IsEmbedding.inclusion hVs) ?_).isClosedMap
      rw [range_inclusion]
      have : {x : (F ⁻¹' V' : Set ℂ) | (x : ℂ) ∈ V} = connectedComponent ⟨p, hp⟩ :=
        by
        ext x
        rw [hV, connectedComponentIn_eq_image (show p ∈ F ⁻¹' V' from hp)]
        simp only [mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.property, h⟩⟩
      rw [this]; exact isClosed_connectedComponent
    exact h1.comp h2
  have hf : ∀ x ∈ (univ : Set V'), (q ⁻¹' { x }).Finite := fun x _ =>
    ((hfin x).preimage (f := ((↑) : V → ℂ)) Subtype.val_injective.injOn).subset fun z hz =>
      congrArg Subtype.val hz
  have hl : IsLocalHomeomorph q :=
    by
    refine
      IsLocalHomeomorph.of_comp (g := ((↑) : V' → ℂ)) ?_
        hV'.isOpenEmbedding_subtypeVal.isLocalHomeomorph hqc
    have h2 :=
      hloc.comp (f := ((↑) : V → ℂ)) (s := univ)
        hVo.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.property)
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 h2
  exact
    isCoveringMap_iff_isCoveringMapOn_univ.2
      (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hf
        (by rw [preimage_univ]; exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hl))

/--
The component of a preimage, over a domain with a Riemann map, that contains no critical point:
the Riemann map
lifts. -/
theorem lift_component (P : Polynomial ℂ) (hP : P.natDegree ≠ 0) {φ : ℂ → ℂ} {V' : Set ℂ}
    (hφ : Conf φ V') {p : ℂ} (hp : P.eval p ∈ V')
    (hne : ∀ x ∈ connectedComponentIn (P.eval ⁻¹' V') p, P.derivative.eval x ≠ 0) :
    ∃ ψ,
      Conf ψ (connectedComponentIn (P.eval ⁻¹' V') p) ∧
        (∀ w ∈ Hp, P.eval (ψ w) = φ w) ∧ ψ (Conf.inv φ (P.eval p)) = p :=
  by
  classical
  set V := connectedComponentIn (P.eval ⁻¹' V') p with hV
  have hPc : Continuous fun x => P.eval x := P.continuous
  have hpre : IsOpen (P.eval ⁻¹' V') := hφ.isOpen.preimage hPc
  have hVo : IsOpen V := hpre.connectedComponentIn
  have hVs : V ⊆ P.eval ⁻¹' V' := connectedComponentIn_subset _ _
  have hpV : p ∈ V := mem_connectedComponentIn hp
  let q : V → V' := fun x => ⟨P.eval x, hVs x.property⟩
  have hcov : IsCoveringMap q :=
    comp_covering hPc P.isClosedMap_eval (fiber_finite P hP) hφ.isOpen hp fun x hx =>
      ⟨((P.hasStrictDerivAt x).hasStrictFDerivAt_equiv (hne x hx)).toOpenPartialHomeomorph
          _,
        ((P.hasStrictDerivAt x).hasStrictFDerivAt_equiv
            (hne x hx)).mem_toOpenPartialHomeomorph_source,
        by rfl⟩
        -- the lift
  have : ContractibleSpace Hp := convex_Hp.contractibleSpace ⟨I, I_mem⟩
  have : LocallyPathConnectedSpace Hp := isOpen_Hp.locallyPathConnectedSpace
  let g : C(Hp, V') :=
    ⟨fun w => ⟨φ w, hφ.mem w.property⟩,
      (continuousOn_iff_continuous_domRestrict.1 hφ.diff.continuousOn).subtype_mk _⟩
  have ha : Conf.inv φ (P.eval p) ∈ Hp := hφ.inv_mem hp
  obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts g ⟨_, ha⟩ ⟨p, hpV⟩
      (Subtype.ext (hφ.map_inv hp).symm)
  let ψ : ℂ → ℂ := fun w => if h : w ∈ Hp then (Λ ⟨w, h⟩ : ℂ) else 0
  have hψ : ∀ w (h : w ∈ Hp), ψ w = Λ ⟨w, h⟩ := fun w h => dite_eq_left h
  have hψV : ∀ w ∈ Hp, ψ w ∈ V := fun w h => by rw [hψ w h]; exact (Λ ⟨w, h⟩).property
  have hPψ : ∀ w ∈ Hp, P.eval (ψ w) = φ w := fun w h => by
    rw [hψ w h]
    exact congrArg Subtype.val (congrFun hΛ ⟨w, h⟩)
  have hψc : ContinuousOn ψ Hp :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp Λ.continuous).congr fun y => ?_
    rw [domRestrict_apply, hψ _ y.property]; rfl
  have hψi : InjOn ψ Hp := fun a ha b hb h => hφ.inj ha hb (by rw [← hPψ a ha, h, hPψ b hb])
  have hψd : DifferentiableOn ℂ ψ Hp := fun w hw => by
    -- `P ∘ ψ = φ` with `P' ≠ 0`
    have h0 := hne _ (hψV w hw)
    have hs := (P.hasStrictDerivAt (ψ w)).hasStrictFDerivAt_equiv h0
    set R := hs.localInverse P.eval _ _
    have hR : HasStrictDerivAt R (P.derivative.eval (ψ w))⁻¹ (P.eval (ψ w)) :=
      (P.hasStrictDerivAt (ψ w)).to_localInverse h0
    have h1 : ∀ᶠ x in 𝓝 (ψ w), R (P.eval x) = x := hs.eventually_left_inverse
    have h2 : ∀ᶠ y in 𝓝 w, R (φ y) = ψ y :=
      by
      filter_upwards [(hψc.continuousAt (isOpen_Hp.mem_nhds hw)).eventually h1,
        isOpen_Hp.mem_nhds hw] with y hy hyH
      rw [← hPψ y hyH]; exact hy
    have h3 : DifferentiableAt ℂ (fun y => R (φ y)) w :=
      by
      refine
        DifferentiableAt.comp (g := R) w ?_
          (hφ.diff.differentiableAt (isOpen_Hp.mem_nhds hw))
      rw [← hPψ w hw]; exact hR.hasDerivAt.differentiableAt
    exact (h3.congr_of_eventuallyEq (h2.mono fun y hy => hy.symm)).differentiableWithinAt
  refine
    ⟨ψ, ⟨hψd, hψi, ?_⟩, hPψ, by rw [hψ _ ha, hΛ0]⟩
      -- surjectivity
  have hUo : IsOpen (ψ '' Hp) := (Conf.mk hψd hψi rfl).isOpen
  refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hψV w hw) ?_
  set θ : ℂ → ℂ := fun z => ψ (Conf.inv φ (P.eval z)) - z with hθ
  have hθc : ContinuousOn θ V := by
    refine
      ContinuousOn.sub
        (hψc.comp (hφ.inv_diff.continuousOn.comp hPc.continuousOn fun z hz => hVs hz)
          fun z hz => hφ.inv_mem (hVs hz))
        continuousOn_id
  have hO : IsOpen (V ∩ θ ⁻¹' {0}ᶜ) := hθc.isOpen_inter_preimage hVo isOpen_compl_singleton
  refine
    (isPreconnected_connectedComponentIn (F := P.eval ⁻¹' V') (x :=
          p)).subset_left_of_subset_union
      hUo hO ?_ ?_ ?_
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨-, h⟩
    refine h ?_
    change ψ (Conf.inv φ (P.eval (ψ w))) - ψ w = 0
    rw [hPψ w hw, hφ.inv_map hw, sub_self]
  · intro z hz
    by_cases h : θ z = 0
    · exact Or.inl ⟨_, hφ.inv_mem (hVs hz), sub_eq_zero.1 h⟩
    · exact Or.inr ⟨hz, h⟩
  · exact ⟨p, hpV, _, ha, by rw [hψ _ ha, hΛ0]⟩

/-- The branched step: `F(z) = Q(z²)`, and `V` is the component of `F⁻¹(V')` that contains the
critical point `0`. In
the disk coordinates centered at `0` and `F(0)` the map is `w ↦ w²`. -/
theorem lift_branch (Q : Polynomial ℂ) (hQ : Q.natDegree ≠ 0) {φ : ℂ → ℂ} {V' : Set ℂ}
    (hφ : Conf φ V')
    (h0 : φ I = Q.eval 0)
    (hne : ∀ x ∈ connectedComponentIn (Q.eval ⁻¹' V') 0, Q.derivative.eval x ≠ 0) :
    ∃ ψ, Conf ψ (connectedComponentIn ((fun z => Q.eval (z ^ 2)) ⁻¹' V') 0) ∧ ψ I = 0 ∧
      ∀ w ∈ Hp, Q.eval (ψ w ^ 2) = φ (cay (chi w ^ 2)) := by
  have hp : Q.eval 0 ∈ V' := h0 ▸ hφ.mem I_mem
  obtain ⟨φW, hW, hWQ, hW0⟩ := lift_component Q hQ hφ hp hne
  rw [← h0, hφ.inv_map I_mem] at hW0
  set W := connectedComponentIn (Q.eval ⁻¹' V') 0
  -- in the disk
  set f : ℂ → ℂ := φW ∘ cay with hf
  have hfd : DifferentiableOn ℂ f (ball 0 1) := hW.diff.comp cay_diff fun _ h => cay_mem h
  have hfi : InjOn f (ball 0 1) := hW.inj.comp cay_inj fun _ h => cay_mem h
  have hf0 : f 0 = 0 := by rw [hf, Function.comp, cay_zero, hW0]
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set g := dslope f 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds
      hb0)).2 hfd
  have hfg : ∀ w, f w = w * g w := fun w => by
    have := sub_smul_dslope f 0 w
    rw [hf0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hg0 : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ 0 := fun w hw h => by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hg, dslope_same] at h
      exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hfd hfi hb0 h
    · exact hw0 (hfi hw hb0 (by rw [hfg w, h, mul_zero, hf0]))
  obtain ⟨l, -, hl', hlg⟩ := Koebe.exists_log hgd hg0
  have hl : DifferentiableOn ℂ l (ball 0 1) := fun z hz => (hl' z
      hz).differentiableAt.differentiableWithinAt
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) two_pos
  have hs00 : s₀ ≠ 0 := fun h => hg0 0 hb0 (by rw [← hs₀, h]; simp)
  have hsq : ∀ w ∈ ball (0 : ℂ) 1, w ^ 2 ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  set κ : ℂ → ℂ := fun w => w * (s₀ * Complex.exp (l (w ^ 2) / 2)) with hκ
  have hκ2 : ∀ w ∈ ball (0 : ℂ) 1, κ w ^ 2 = f (w ^ 2) := fun w hw => by
    rw [hfg, hκ]; dsimp only
    have h1 : Complex.exp (l (w ^ 2) / 2) ^ 2 = g (w ^ 2) / g 0 := by
      rw [← hlg _ (hsq w hw), ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, h1, hs₀, mul_div_cancel₀ _ (hg0 0 hb0)]
  have hκd : DifferentiableOn ℂ κ (ball 0 1) :=
    differentiableOn_id.mul ((((hl.comp (differentiableOn_pow 2) hsq).div_const 2).cexp).const_mul
        s₀)
  have hκn : ∀ w, κ (-w) = -κ w := fun w => by simp [hκ]
  have hκ0 : ∀ w, κ w = 0 → w = 0 := fun w h => by simpa [hκ, Complex.exp_ne_zero, hs00] using h
  have hκi : InjOn κ (ball 0 1) := fun a ha b hb h => by
    have h1 : a ^ 2 = b ^ 2 := hfi (hsq a ha) (hsq b hb) (by rw [← hκ2 a ha, h, hκ2 b hb])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact h2
    · rw [h2, hκn] at h
      have h3 : b = 0 := hκ0 b (by linear_combination -h / 2)
      rw [h2, h3, neg_zero]
  have himg : κ '' ball 0 1 = connectedComponentIn ((fun z => Q.eval (z ^ 2)) ⁻¹' V') 0 := by
    apply Subset.antisymm
    · refine ((convex_ball (0 : ℂ) 1).isPreconnected.image κ
        hκd.continuousOn).subset_connectedComponentIn
        ⟨0, hb0, by simp [hκ]⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      change Q.eval (κ w ^ 2) ∈ V'
      rw [hκ2 w hw]
      have h1 : f (w ^ 2) ∈ W := hW.mem (cay_mem (hsq w hw))
      have h2 : W ⊆ Q.eval ⁻¹' V' := connectedComponentIn_subset _ _
      exact h2 h1
    · intro z hz
      have h1 : z ^ 2 ∈ W := by
        have h2 : IsPreconnected ((fun z : ℂ => z ^ 2) '' connectedComponentIn ((fun z => Q.eval
            (z ^ 2)) ⁻¹' V') 0) :=
          isPreconnected_connectedComponentIn.image _ (continuous_pow 2).continuousOn
        refine h2.subset_connectedComponentIn ⟨0, mem_connectedComponentIn (by simpa using hp),
            by simp⟩ ?_
          (mem_image_of_mem _ hz)
        rintro _ ⟨x, hx, rfl⟩
        have h3 : connectedComponentIn ((fun z => Q.eval (z ^ 2)) ⁻¹' V') 0 ⊆ (fun z => Q.eval (z
            ^ 2)) ⁻¹' V' :=
          connectedComponentIn_subset _ _
        exact h3 hx
      rw [← hW.img] at h1
      obtain ⟨x, hx, hxz⟩ := h1
      -- a square root of the disk coordinate
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (chi x) two_pos
      have hwb : w ∈ ball (0 : ℂ) 1 := by
        have := chi_mem hx
        rw [← hw, mem_ball_zero_iff, norm_pow] at this
        rw [mem_ball_zero_iff]
        by_contra h; push Not at h
        exact absurd this (not_lt.2 (one_le_pow₀ h))
      have h3 : κ w ^ 2 = z ^ 2 := by
        rw [hκ2 w hwb, hw, hf, Function.comp, cay_chi hx, hxz]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact ⟨w, hwb, h4⟩
      · exact ⟨-w, by simpa using hwb, by rw [hκn, h4, neg_neg]⟩
  refine ⟨κ ∘ chi, himg ▸ conf_of_disk hκd hκi, by simp [chi_I, hκ], fun w hw => ?_⟩
  rw [Function.comp, hκ2 _ (chi_mem hw)]
  exact hWQ _ (cay_mem (hsq _ (chi_mem hw)))

/-- The model of the branched step costs at most `log 2`: `log ((1+t)²/(1+t²)) ≤ log 2`. -/
lemma dist_sq_le (w b : ℍ) (h : (b : ℂ) = cay (chi w ^ 2)) :
    dist w UpperHalfPlane.I ≤ dist b UpperHalfPlane.I + Real.log 2 := by
  have hw : ‖chi w‖ < 1 := by simpa using chi_mem (coe_mem w)
  have h0 := norm_nonneg (chi w)
  have h1 : chi w ^ 2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ h0 hw two_ne_zero
  have h2 : ‖chi w‖ ^ 2 < 1 := pow_lt_one₀ h0 hw two_ne_zero
  rw [dist_I w, dist_I b, h, chi_cay h1, norm_pow,
    ← Real.log_mul (div_pos (by positivity) (by linarith)).ne' two_ne_zero]
  refine Real.log_le_log (div_pos (by positivity) (by linarith)) ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hw.le) (sq_nonneg (1 - ‖chi w‖))]

/-! ## Proposition 18.8 -/

/-- The bookkeeping in the proof of Proposition 18.8. `D j X`: the diameter of `K_j` in `V_j` is
at most `X`; `R j X`:
the distances from `0` in `V_j` to `K_j` are at most `X`; `br j`: the step `j` branches. At most
`2 CB` branching steps
double the diameter; over the block of the other branching steps it at most doubles and increases
by `4 m log 7`. -/
lemma recursion {a m CB L : ℕ} (hma : m < a) {D R : ℕ → ℝ → Prop} {br : ℕ → Prop}
    (hD : ∀ j X Y, D j X → X ≤ Y → D j Y) (hR : ∀ j X Y, R j X → X ≤ Y → R j Y)
    (h0 : D 0 (2 * Real.log (4 * m + 1)))
    (hc : ∀ j < L, ¬ br (j + 1) → ∀ X, D j X → D (j + 1) X)
    (hb : ∀ j < L, br (j + 1) → (a ≤ j + 1 + m ∧ j + 1 ≤ a + m) ∧ ∀ X, D j X → R (j + 1)
        (X + Real.log 2))
    (hRD : ∀ j ≤ L, br j → ∀ X, R j X → D j (2 * X))
    (hin : ∀ j < L, 1 ≤ j → a + CB ≤ j + m → j + CB ≤ a + m → br (j + 1) →
      br j ∧ ∀ X, R j X → R (j + 1) (X + Real.log 7)) :
    ∀ j ≤ L, D j (2 ^ (2 * CB + 1) * (2 * Real.log (4 * m + 1) + 4 * m * Real.log 7 + 3 * Real.log
        2)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have l4 : 0 ≤ Real.log (4 * m + 1) := Real.log_nonneg (by linarith)
  set M0 := 2 * Real.log (4 * m + 1) + 3 * Real.log 2 with hM0
  have hM0p : 0 < M0 := by positivity
  have hm7 : 0 ≤ 4 * m * Real.log 7 := by positivity
  -- a branching step: `Δ + 3 log 2` at most doubles
  have dbl : ∀ j < L, br (j + 1) → ∀ X, D j (X - 3 * Real.log 2) → D (j + 1) (2 * X - 3 * Real.log
      2) :=
    fun j hj hbr X hX => hD _ _ _ (hRD _ hj hbr _ ((hb j hj hbr).2 _ hX)) (by linarith)
  have pm : ∀ {i k : ℕ}, i ≤ k → (2 : ℝ) ^ i ≤ 2 ^ k := fun h => pow_le_pow_right₀ (by norm_num) h
  rcases lt_or_ge m CB with hCB | hCB
  · -- no block
    have inv : ∀ j ≤ L, D j (2 ^ (min (j + m + 1 - a) (2 * m + 1)) * M0 - 3 * Real.log 2) := by
      intro j
      induction j with
      | zero => intro _; refine hD _ _ _ h0 ?_
                have : (0 + m + 1 - a) = 0 := by omega
                rw [this]; simp [hM0]
      | succ j ih =>
        intro hj
        have ih := ih (by omega)
        by_cases hbr : br (j + 1)
        · have h1 := (hb j hj hbr).1
          have e : min (j + 1 + m + 1 - a) (2 * m + 1) = min (j + m + 1 - a) (2 * m + 1) + 1 :=
              by omega
          rw [e, pow_succ]
          exact hD _ _ _ (dbl j hj hbr _ ih) (by linarith)
        · refine hD _ _ _ (hc j hj hbr _ ih) ?_
          have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) (2 * m + 1) ≤
            min (j + 1 + m + 1 - a) (2 * m + 1) by omega)) hM0p.le
          linarith
    intro j hj
    refine hD _ _ _ (inv j hj) ?_
    have h1 := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) (2 * m + 1)
        ≤ 2 * CB + 1 by omega)) hM0p.le
    have h2 : 0 ≤ (2 : ℝ) ^ (2 * CB + 1) * (4 * m * Real.log 7) := by positivity
    have : (2 : ℝ) ^ (2 * CB + 1) * (2 * Real.log (4 * m + 1) + 4 * m * Real.log 7 + 3 * Real.log 2)
      = 2 ^ (2 * CB + 1) * M0 + 2 ^ (2 * CB + 1) * (4 * m * Real.log 7) := by rw [hM0]; ring
    linarith
  · set R0 := 2 ^ CB * M0 - 3 * Real.log 2 with hR0
    set B := 2 * (R0 + Real.log 2 + 2 * m * Real.log 7) with hB
    have hone : (1 : ℝ) ≤ 2 ^ CB := one_le_pow₀ (by norm_num)
    have hR0p : 0 ≤ R0 := by
      have : 1 * M0 ≤ 2 ^ CB * M0 := mul_le_mul_of_nonneg_right hone hM0p.le
      linarith
    have hB0 : R0 ≤ B := by rw [hB]; nlinarith
    set lo := a + CB - m with hlo
    set hi := a + m - CB with hhi
    have inv : ∀ j ≤ L, (j < lo → D j (2 ^ (min (j + m + 1 - a) CB) * M0 - 3 * Real.log 2)) ∧
        (lo ≤ j → j ≤ hi → D j B ∧ (br j → R j (R0 + Real.log 2 + (j - lo : ℕ) * Real.log 7))) ∧
        (hi < j → D j (2 ^ (min (j - hi) CB) * (B + 3 * Real.log 2) - 3 * Real.log 2)) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => hD _ _ _ h0 ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        have : (0 + m + 1 - a) = 0 := by omega
        rw [this]; simp [hM0]
      | succ j ih =>
        intro hj
        obtain ⟨i1, i2, i3⟩ := ih (by omega)
        have hs : ∀ {i : ℕ}, i ≤ 2 * m → R0 + Real.log 2 + (i : ℝ) * Real.log 7 ≤ B / 2 := fun {i}
            h => by
          have : (i : ℝ) ≤ 2 * m := by exact_mod_cast h
          rw [hB]; nlinarith
        refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
        · have ih := i1 (by omega)
          by_cases hbr : br (j + 1)
          · have h1 := (hb j hj hbr).1
            have e : min (j + 1 + m + 1 - a) CB = min (j + m + 1 - a) CB + 1 := by omega
            rw [e, pow_succ]
            exact hD _ _ _ (dbl j hj hbr _ ih) (by linarith)
          · refine hD _ _ _ (hc j hj hbr _ ih) ?_
            have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) CB ≤
              min (j + 1 + m + 1 - a) CB by omega)) hM0p.le
            linarith
        · rcases Nat.lt_or_ge j lo with hjl | hjl
          · -- the first index of the block
            have ih : D j R0 := by
              refine hD _ _ _ (i1 hjl) ?_
              have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) CB ≤ CB by omega))
                  hM0p.le
              linarith
            by_cases hbr : br (j + 1)
            · have h1 := (hb j hj hbr).2 _ ih
              have h2 : R (j + 1) (R0 + Real.log 2 + (j + 1 - lo : ℕ) * Real.log 7) :=
                hR _ _ _ h1 (by have : (0 : ℝ) ≤ (j + 1 - lo : ℕ) * Real.log 7 := by positivity
                                linarith)
              exact ⟨hD _ _ _ (hRD _ hj hbr _ h2) (by linarith [hs (i := j + 1 - lo) (by omega)]),
                  fun _ => h2⟩
            · exact ⟨hD _ _ _ (hc j hj hbr _ ih) hB0, fun h => absurd h hbr⟩
          · obtain ⟨ih, ihR⟩ := i2 hjl (by omega)
            by_cases hbr : br (j + 1)
            · obtain ⟨h1, h2⟩ := hin j hj (by omega) (by omega) (by omega) hbr
              have h3 := h2 _ (ihR h1)
              have h4 : R (j + 1) (R0 + Real.log 2 + (j + 1 - lo : ℕ) * Real.log 7) := by
                refine hR _ _ _ h3 (le_of_eq ?_)
                have : j + 1 - lo = (j - lo) + 1 := by omega
                rw [this]; push_cast; ring
              exact ⟨hD _ _ _ (hRD _ hj hbr _ h4) (by linarith [hs (i := j + 1 - lo) (by omega)]),
                  fun _ => h4⟩
            · exact ⟨hc j hj hbr _ ih, fun h => absurd h hbr⟩
        · have ih : D j (2 ^ (min (j - hi) CB) * (B + 3 * Real.log 2) - 3 * Real.log 2) := by
            rcases Nat.lt_or_ge hi j with hjh | hjh
            · exact i3 hjh
            · refine hD _ _ _ (i2 (by omega) hjh).1 ?_
              have : (1 : ℝ) ≤ 2 ^ (min (j - hi) CB) := one_le_pow₀ (by norm_num)
              nlinarith
          have hBp : 0 ≤ B + 3 * Real.log 2 := by linarith
          by_cases hbr : br (j + 1)
          · have h1 := (hb j hj hbr).1
            have e : min (j + 1 - hi) CB = min (j - hi) CB + 1 := by omega
            rw [e, pow_succ]
            exact hD _ _ _ (dbl j hj hbr _ ih) (by linarith)
          · refine hD _ _ _ (hc j hj hbr _ ih) ?_
            have := mul_le_mul_of_nonneg_right (pm (show min (j - hi) CB ≤ min (j + 1 - hi)
                CB by omega)) hBp
            linarith
    intro j hj
    obtain ⟨i1, i2, i3⟩ := inv j hj
    have e : (2 : ℝ) ^ (2 * CB + 1) * (2 * Real.log (4 * m + 1) + 4 * m * Real.log 7 + 3 *
        Real.log 2)
      = 2 ^ CB * (2 * 2 ^ CB) * M0 + 2 ^ CB * (2 * 2 ^ CB) * (4 * m * Real.log 7) := by
      rw [hM0, pow_succ, two_mul, pow_add]; ring
    rw [e]
    set P : ℝ := 2 ^ CB with hP
    have hBv : B + 3 * Real.log 2 = 2 * P * M0 - Real.log 2 + 4 * m * Real.log 7 :=
        by rw [hB, hR0]; ring
    have p1 : P * M0 ≤ P * (2 * P) * M0 := by nlinarith [mul_nonneg (by linarith : 0 ≤ P) hM0p.le]
    have p2 : 4 * m * Real.log 7 ≤ P * (4 * m * Real.log 7) := by nlinarith
    have p3 : P * (4 * m * Real.log 7) ≤ P * (2 * P) * (4 * m * Real.log 7) := by
      have : 0 ≤ P * (4 * m * Real.log 7) := by positivity
      nlinarith
    have hBp : 0 ≤ B + 3 * Real.log 2 := by linarith
    have p4 : P * (B + 3 * Real.log 2) ≤ P * (2 * P) * M0 + P * (4 * m * Real.log 7) := by
      rw [hBv]; nlinarith
    have p5 : B + 3 * Real.log 2 ≤ P * (B + 3 * Real.log 2) := by nlinarith
    rcases Nat.lt_or_ge j lo with h | h
    · refine hD _ _ _ (i1 h) ?_
      have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) CB ≤ CB by omega)) hM0p.le
      linarith
    · rcases Nat.lt_or_ge hi j with h' | h'
      · refine hD _ _ _ (i3 h') ?_
        have := mul_le_mul_of_nonneg_right (pm (show min (j - hi) CB ≤ CB by omega)) hBp
        linarith
      · exact hD _ _ _ (i2 h h').1 (by linarith)

lemma comp_mem_eq {X : Set ℂ} {x : ℂ} {T : Set ℂ} (hT : IsPreconnected T) (hTX : T ⊆ X) {y : ℂ}
    (hy : y ∈ T)
    (hyx : y ∈ connectedComponentIn X x) : T ⊆ connectedComponentIn X x := by
  rw [connectedComponentIn_eq hyx]; exact hT.subset_connectedComponentIn hy hTX

lemma of_mem_comp {F : ℂ → ℂ} {X : Set ℂ} {x z : ℂ}
    (h : z ∈ connectedComponentIn (F ⁻¹' X) x) : F z ∈ X :=
  connectedComponentIn_subset (F ⁻¹' X) x h

/-- Components of iterated preimages, one step at a time. -/
lemma comp_succ {F : ℂ → ℂ} (hF : Continuous F) (j : ℕ) {Ω : Set ℂ} {x : ℂ}
    (hx : F^[j + 1] x ∈ Ω) :
    connectedComponentIn (F^[j + 1] ⁻¹' Ω) x =
      connectedComponentIn (F ⁻¹' connectedComponentIn (F^[j] ⁻¹' Ω) (F x)) x :=
  by
  have hx' : F^[j] (F x) ∈ Ω := by rwa [← Function.iterate_succ_apply]
  apply Subset.antisymm
  · refine
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) ?_
    rw [← image_subset_iff]
    refine
      (isPreconnected_connectedComponentIn.image F
            hF.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have := connectedComponentIn_subset (F^[j + 1] ⁻¹' Ω) x hy
    rwa [mem_preimage, Function.iterate_succ_apply] at this
  · refine
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (mem_connectedComponentIn hx')) fun y hy => ?_
    have h1 :=
      connectedComponentIn_subset (F ⁻¹' connectedComponentIn (F^[j] ⁻¹' Ω) (F x)) x hy
    have h2 := connectedComponentIn_subset (F^[j] ⁻¹' Ω) (F x) h1
    rwa [mem_preimage, ← Function.iterate_succ_apply] at h2

/-- The constant of Proposition 18.8. -/
noncomputable def COm (CB : ℕ) : ℝ := 2 ^ (2 * CB + 1) * (8 + 4 * Real.log 7 + 3 * Real.log 2)

private lemma lift_unbranched_pullback {F φ : ℂ → ℂ} {Q : Polynomial ℂ} {U V : Set ℂ} {x : ℂ}
    (hFQ : ∀ z, F z = Q.eval (z ^ 2)) (hQ : Q.natDegree ≠ 0)
    (hφ : Conf φ U) (hx : F x ∈ U) (hV : V = connectedComponentIn (F ⁻¹' U) x)
    (h0 : (0 : ℂ) ∉ V) (hcrit : ∀ y ∈ V, Q.derivative.eval (y ^ 2) ≠ 0) :
    ∃ ψ, Conf ψ V ∧ ∀ w ∈ Hp, F (ψ w) = φ w := by
  set P := Q.comp (Polynomial.X ^ 2) with hP
  have hPF : ∀ z, P.eval z = F z := fun z => by rw [hP, hFQ]; simp
  have hPF' : (fun z => P.eval z) = F := funext hPF
  have hPd : P.natDegree ≠ 0 := by
    rw [hP, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    omega
  have hpV : P.eval x ∈ U := by rwa [hPF]
  have hVe : connectedComponentIn (P.eval ⁻¹' U) x = V := by rw [hV, ← hPF']
  obtain ⟨ψ, h1, h2, -⟩ := lift_component P hPd hφ hpV (by
    rw [hVe]
    intro y hy hy0
    have h3 : P.derivative.eval y = 2 * y * Q.derivative.eval (y ^ 2) := by
      rw [hP, Polynomial.derivative_comp]
      simp only [Polynomial.derivative_X_pow_succ, Nat.cast_one, map_add, map_one, pow_one,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_pow, mul_eq_mul_right_iff]
      exact Or.inl (Or.inl (by norm_num))
    rw [h3] at hy0
    rcases mul_eq_zero.1 hy0 with h4 | h4
    · have : y = 0 := by simpa using h4
      exact h0 (this ▸ hy)
    · exact hcrit y hy h4)
  exact ⟨ψ, hVe ▸ h1, fun w hw => by rw [← hPF]; exact h2 w hw⟩

private lemma hypDist_le_of_disk {U : Set ℂ} {φ ιB : ℂ → ℂ} (hφ : Conf φ U)
    (hιd : DifferentiableOn ℂ ιB (ball 0 1)) (hB : ιB '' ball 0 1 ⊆ U) (hι0 : ιB 0 = 0) :
    (0 : ℂ) ∈ U ∧ hypDist U (ιB (5 / 9)) 0 ≤ Real.log (7 / 2) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0 : (0 : ℂ) ∈ U := hB ⟨0, h00, hι0⟩
  have h59 : (5 / 9 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have h5mem : ιB (5 / 9) ∈ U := hB (mem_image_of_mem _ h59)
  obtain ⟨ψ, h3, h4⟩ := hφ.exists_center h0
  set q : ℂ → ℂ := fun w => chi (Conf.inv ψ (ιB w)) with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    chi_diff.comp (h3.inv_diff.comp hιd fun w hw => hB (mem_image_of_mem _ hw)) fun w hw =>
      h3.inv_mem (hB (mem_image_of_mem _ hw))
  have hqm : MapsTo q (ball 0 1) (closedBall 0 1) := fun w hw =>
    ball_subset_closedBall (chi_mem (h3.inv_mem (hB (mem_image_of_mem _ hw))))
  have hq0 : q 0 = 0 := by
    rw [hq]
    dsimp only
    have h6 := h3.inv_map I_mem
    rw [h4] at h6
    rw [hι0, h6, chi_I]
  have h5 := Complex.norm_le_norm_of_mapsTo_ball hqd hqm hq0 (z := 5 / 9) (mem_ball_zero_iff.mp h59)
  set w : ℍ := ⟨_, h3.inv_mem h5mem⟩
  have h7 : ‖chi w‖ ≤ 5 / 9 := by
    refine h5.trans (le_of_eq ?_)
    norm_num
  have e1 : ψ w = ιB (5 / 9) := h3.map_inv h5mem
  have e3 : ψ (UpperHalfPlane.I : ℍ) = 0 := by rw [UpperHalfPlane.coe_I, h4]
  refine ⟨h0, ?_⟩
  calc
    hypDist U (ιB (5 / 9)) 0 = dist w UpperHalfPlane.I := by rw [← e1, ← e3, h3.hypDist_eq]
    _ ≤ _ := by
      rw [dist_I]
      have := norm_nonneg (chi w)
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith

private lemma iterate_mem_and_add {F ϕ : ℂ → ℂ} {D : Set ℂ} (hFD : MapsTo F D D)
    (hϕ : ∀ z ∈ D, ϕ (F z) = ϕ z + 1) :
    ∀ z ∈ D, ∀ j : ℕ, F^[j] z ∈ D ∧ ϕ (F^[j] z) = ϕ z + j := fun z hz j => by
  induction j with
  | zero => simp [hz]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨hFD ih.1, by rw [hϕ _ ih.1, ih.2]; push_cast; ring⟩

private lemma nat_bounds_of_norm_sub_lt {a m j : ℕ}
    (hj : ‖(j : ℂ) - a‖ < m + 1 / 2) : a ≤ j + m ∧ j ≤ a + m := by
  have e : (j : ℂ) - a = ((j - a : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hj
  have h1 : (a : ℝ) < j + m + 1 := by linarith [hj.1]
  have h2 : (j : ℝ) < a + m + 1 := by linarith [hj.2]
  have h1' : a < j + m + 1 := by exact_mod_cast h1
  have h2' : j < a + m + 1 := by exact_mod_cast h2
  omega

private lemma norm_sub_le_of_nat_bounds {a m j : ℕ}
    (h1 : a ≤ j + m) (h2 : j ≤ a + m) : ‖(j : ℂ) - a‖ ≤ m := by
  have e : (j : ℂ) - a = ((j - a : ℝ) : ℂ) := by push_cast; ring
  have h1' : (a : ℝ) ≤ j + m := by exact_mod_cast h1
  have h2' : (j : ℝ) ≤ a + m := by exact_mod_cast h2
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith

private lemma scaled_cayley_range {D : Set ℂ} {ϕ Φ : ℂ → ℂ} (hΦ : Conf Φ D)
    {CB : ℕ} (hCB : ∀ ζ : ℍ, dist ζ UpperHalfPlane.I < Real.log 4 → ‖ϕ (Φ ζ)‖ < CB)
    (hBcay : ∀ w ∈ ball (0 : ℂ) 1, (3 / 5 : ℂ) * w ∈ ball (0 : ℂ) 1) :
    ∀ w ∈ ball (0 : ℂ) 1, Φ (cay (3 / 5 * w)) ∈ D ∧ ‖ϕ (Φ (cay (3 / 5 * w)))‖ < CB := fun w hw => by
  have h1 := cay_mem (hBcay w hw)
  refine ⟨hΦ.mem h1, hCB (⟨cay (3 / 5 * w), h1⟩ : ℍ) ?_⟩
  have hw' : ‖w‖ < 1 := by simpa using hw
  rw [dist_I]
  change Real.log ((1 + ‖chi (cay (3 / 5 * w))‖) / (1 - ‖chi (cay (3 / 5 * w))‖)) < _
  rw [chi_cay (hBcay w hw), norm_mul]
  have : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by norm_num
  rw [this]
  have h0 := norm_nonneg w
  refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_lt_iff₀ (by linarith)]; linarith

private lemma lift_branch_pullback (Q : Polynomial ℂ) (hQ : Q.natDegree ≠ 0)
    {F : ℂ → ℂ} (hFQ : ∀ z, F z = Q.eval (z ^ 2))
    {Ω D : Set ℂ} {φ : ℂ → ℂ} (hφ : Conf φ D) (hφI : φ I = F 0)
    {p : ℂ} (h0 : (0 : ℂ) ∈ connectedComponentIn (F ⁻¹' D) p)
    {j : ℕ} (hVs : D ⊆ F^[j] ⁻¹' Ω)
    (hcrit : ∀ z, Q.derivative.eval (z ^ 2) = 0 → F^[j + 1] z ∉ Ω) :
    ∃ ψ, Conf ψ (connectedComponentIn (F ⁻¹' D) p) ∧
      ψ I = 0 ∧ ∀ w ∈ Hp, F (ψ w) = φ (cay (chi w ^ 2)) := by
  have hVe : connectedComponentIn ((fun z => Q.eval (z ^ 2)) ⁻¹' D) 0 =
      connectedComponentIn (F ⁻¹' D) p := by
    rw [← (funext hFQ : F = fun z => Q.eval (z ^ 2))]
    exact (connectedComponentIn_eq h0).symm
  obtain ⟨ψ, h1, h2, h3⟩ := lift_branch Q hQ hφ (by rw [hφI, hFQ]; simp) (by
    intro y hy hy0
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y two_pos
    rw [← hz] at hy0
    have h4 : F z ∈ D := by rw [hFQ, hz]; exact of_mem_comp hy
    have h5 := hVs h4
    rw [mem_preimage, ← Function.iterate_succ_apply] at h5
    exact hcrit z hy0 h5)
  exact ⟨ψ, hVe ▸ h1, h2, fun w hw => by rw [hFQ]; exact h3 w hw⟩

private lemma hypDist_le_of_square_lift {D E : Set ℂ} {F φ ψ : ℂ → ℂ}
    (hφ : Conf φ D) (hφI : φ I = F 0) (hψ : Conf ψ E) (hψI : ψ I = 0)
    (hcomp : ∀ w ∈ Hp, F (ψ w) = φ (cay (chi w ^ 2))) {z : ℂ} (hz : z ∈ E) :
    hypDist E 0 z ≤ hypDist D (F 0) (F z) + Real.log 2 := by
  set w : ℍ := ⟨_, hψ.inv_mem hz⟩ with hw
  have e1 : ψ w = z := hψ.map_inv hz
  have hs : chi w ^ 2 ∈ ball (0 : ℂ) 1 := by
    have := chi_mem (coe_mem w)
    rw [mem_ball_zero_iff] at this ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _)
        this two_ne_zero
  set b : ℍ := ⟨_, cay_mem hs⟩ with hb
  have e2 : φ b = F z := by rw [← e1]; exact (hcomp w (coe_mem w)).symm
  have e3 : ψ (UpperHalfPlane.I : ℍ) = 0 := by rw [UpperHalfPlane.coe_I, hψI]
  have e4 : φ (UpperHalfPlane.I : ℍ) = F 0 := by rw [UpperHalfPlane.coe_I, hφI]
  calc hypDist E 0 z = dist UpperHalfPlane.I w := by rw [← e1, ← e3, hψ.hypDist_eq]
    _ = dist w UpperHalfPlane.I := dist_comm _ _
    _ ≤ dist b UpperHalfPlane.I + Real.log 2 := dist_sq_le w b rfl
    _ = dist UpperHalfPlane.I b + Real.log 2 := by rw [dist_comm]
    _ = _ := by rw [← e2, ← e4, hφ.hypDist_eq]

private lemma hypDist_triangle_and_comm {D : Set ℂ} {φ : ℂ → ℂ} (hφ : Conf φ D)
    {x y z : ℂ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    hypDist D x z ≤ hypDist D x y + hypDist D y z ∧ hypDist D x y = hypDist D y x := by
  have e1 : φ (⟨_, hφ.inv_mem hx⟩ : ℍ) = x := hφ.map_inv hx
  have e2 : φ (⟨_, hφ.inv_mem hy⟩ : ℍ) = y := hφ.map_inv hy
  have e3 : φ (⟨_, hφ.inv_mem hz⟩ : ℍ) = z := hφ.map_inv hz
  rw [← e1, ← e2, ← e3, hφ.hypDist_eq, hφ.hypDist_eq, hφ.hypDist_eq, hφ.hypDist_eq]
  exact ⟨dist_triangle _ _ _, dist_comm _ _⟩

/-- If `ϕ ∘ φ₀ = a + (m + 1/2) χ` in the chart `φ₀` of `Ω`, then the points of `Ω` with
`|ϕ - a| ≤ m` come from the hyperbolic ball of radius `log (4m + 1)` about `i`. -/
private lemma exists_dist_I_le_log {Ω : Set ℂ} {ϕ φ₀ : ℂ → ℂ} (hφ₀ : Conf φ₀ Ω) {a m : ℕ}
    (hφ₀ϕ : ∀ w ∈ Hp, ϕ (φ₀ w) = a + (m + 1 / 2) * chi w) {z : ℂ} (hzΩ : z ∈ Ω)
    (hz : ‖ϕ z - a‖ ≤ m) :
    ∃ w : ℍ, φ₀ w = z ∧ dist w UpperHalfPlane.I ≤ Real.log (4 * m + 1) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨⟨_, hφ₀.inv_mem hzΩ⟩, hφ₀.map_inv hzΩ, ?_⟩
  set w : ℍ := ⟨_, hφ₀.inv_mem hzΩ⟩
  have h1 := hz
  rw [← hφ₀.map_inv hzΩ, hφ₀ϕ _ (hφ₀.inv_mem hzΩ), add_sub_cancel_left, norm_mul] at h1
  have e : ‖(m + 1 / 2 : ℂ)‖ = m + 1 / 2 := by
    have : (m + 1 / 2 : ℂ) = ((m + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [e] at h1
  change (m + 1 / 2) * ‖chi w‖ ≤ m at h1
  have h2 := norm_nonneg (chi w)
  have h3 : ‖chi w‖ < 1 := by simpa using chi_mem (coe_mem w)
  rw [dist_I]
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Proposition 18.8**, the geometric statement. `F(z) = Q(z²)` maps `D` into itself, no
critical point of `F` other
than `0` is ever mapped into `D`, `Φ` is the Riemann map of `D` with `Φ(i) = 0`, `Φ(2i) = F(0)`,
and `|ϕ| < CB` on the
hyperbolic ball of radius `log 4` about `0`. -/
theorem inverse_diameter (Q : Polynomial ℂ) (hQ : Q.natDegree ≠ 0) {F : ℂ → ℂ} (hFQ : ∀ z, F z =
    Q.eval (z ^ 2)) {D : Set ℂ} {ϕ Φ : ℂ → ℂ} (hΦ : Conf Φ D) (hΦI : Φ I = 0) (hΦ2 : Φ (2 * I) = F
    0) (hFD : MapsTo F D D) (hcrit : ∀ z, Q.derivative.eval (z ^ 2) = 0 → ∀ i, F^[i + 1] z ∉ D)
    (hϕ : ∀ z ∈ D, ϕ (F z) = ϕ z + 1) (hϕ0 : ϕ 0 = 0) {CB : ℕ} (hCB : ∀ ζ : ℍ, dist ζ
    UpperHalfPlane.I < Real.log 4 → ‖ϕ (Φ ζ)‖ < CB) {a m : ℕ} (hma : m < a) {Ω : Set ℂ} (hΩ : Ω =
    connectedComponentIn {z | z ∈ D ∧ ϕ z ∈ ball (a : ℂ) (m + 1 / 2)} (F^[a] 0)) (hu : ∀ j : ℕ,
    ‖(j : ℂ) - a‖ < m + 1 / 2 → F^[j] 0 ∈ Ω) {φ₀ : ℂ → ℂ} (hφ₀ : Conf φ₀ Ω) (hφ₀ϕ : ∀ w ∈ Hp, ϕ
    (φ₀ w) = a + (m + 1 / 2) * chi w) (L : ℕ) {p : ℂ} (hp : F^[L] p ∈ Ω) : (∃ φ, Conf φ
    (connectedComponentIn (F^[L] ⁻¹' Ω) p)) ∧ ∀ z ∈ connectedComponentIn (F^[L] ⁻¹' Ω) p, ∀ w ∈
    connectedComponentIn (F^[L] ⁻¹' Ω) p, ‖ϕ (F^[L] z) - a‖ ≤ m → ‖ϕ (F^[L] w) - a‖ ≤ m → hypDist
    (connectedComponentIn (F^[L] ⁻¹' Ω) p) z w ≤ COm CB * (m + 1) := by
  have hFc : Continuous F := by
    have : F = fun z => Q.eval (z ^ 2) := funext hFQ
    rw [this]; exact Q.continuous.comp (continuous_pow 2)
  have hΩs : Ω ⊆ {z | z ∈ D ∧ ϕ z ∈ ball (a : ℂ) (m + 1 / 2)} := hΩ ▸ connectedComponentIn_subset
      _ _
  have h0D : (0 : ℂ) ∈ D := hΦI ▸ hΦ.mem I_mem
  have hiD := iterate_mem_and_add hFD hϕ
  have hϕu : ∀ j, ϕ (F^[j] 0) = j := fun j => by rw [(hiD 0 h0D j).2, hϕ0, zero_add]
  have hint := fun j => nat_bounds_of_norm_sub_lt (a := a) (m := m) (j := j)
  have hint' := fun j => norm_sub_le_of_nat_bounds (a := a) (m := m) (j := j)
  -- the chain of components
  set x : ℕ → ℂ := fun j => F^[L - j] p with hx
  have hxj : ∀ j ≤ L, F^[j] (x j) ∈ Ω := fun j hj => by
    rw [hx]; dsimp only
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj]; exact hp
  have hxs : ∀ j < L, x j = F (x (j + 1)) := fun j hj => by
    have e : L - j = (L - (j + 1)) + 1 := by omega
    change F^[L - j] p = F (F^[L - (j + 1)] p)
    rw [e, Function.iterate_succ_apply']
  set V : ℕ → Set ℂ := fun j => connectedComponentIn (F^[j] ⁻¹' Ω) (x j) with hV
  have hVs : ∀ j, V j ⊆ F^[j] ⁻¹' Ω := fun j => connectedComponentIn_subset _ _
  have hVsucc : ∀ j < L, V (j + 1) = connectedComponentIn (F ⁻¹' V j) (x (j + 1)) := fun j hj => by
    rw [hV]; dsimp only
    rw [comp_succ hFc j (hxj _ hj), ← hxs j hj]
  have hVF : ∀ j < L, ∀ z ∈ V (j + 1), F z ∈ V j := fun j hj z hz => by
    rw [hVsucc j hj] at hz; exact of_mem_comp hz
  -- one step
  have stepc : ∀ j < L, ∀ φ, Conf φ (V j) → (0 : ℂ) ∉ V (j + 1) →
      ∃ ψ, Conf ψ (V (j + 1)) ∧ ∀ w ∈ Hp, F (ψ w) = φ w := by
    intro j hj φ hφ h0
    refine lift_unbranched_pullback hFQ hQ hφ ?_ (hVsucc j hj) h0 ?_
    · rw [← hxs j hj]
      exact mem_connectedComponentIn (hxj j hj.le)
    · intro y hy h
      exact hcrit y h j (hΩs (hVs _ hy)).1
  have stepb : ∀ j < L, ∀ φ, Conf φ (V j) → (0 : ℂ) ∈ V (j + 1) → φ I = F 0 →
      ∃ ψ, Conf ψ (V (j + 1)) ∧ ψ I = 0 ∧ ∀ w ∈ Hp, F (ψ w) = φ (cay (chi w ^ 2)) := by
    intro j hj φ hφ h0 hφI
    rw [hVsucc j hj] at h0 ⊢
    exact lift_branch_pullback Q hQ hFQ hφ hφI h0 (hVs j) (fun z hz h => hcrit z hz j (hΩs h).1)
  have hV0 : V 0 = Ω := by
    have h1 : x 0 ∈ Ω := hxj 0 (Nat.zero_le _)
    have h2 : IsPreconnected Ω := hφ₀.isPreconnected
    rw [hV]; dsimp only
    rw [Function.iterate_zero, preimage_id]
    exact Subset.antisymm (connectedComponentIn_subset _ _) (h2.subset_connectedComponentIn h1
        subset_rfl)
  have hconf : ∀ j ≤ L, ∃ φ, Conf φ (V j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨φ₀, hV0.symm ▸ hφ₀⟩
    | succ j ih =>
      intro hj
      obtain ⟨φ, hφ⟩ := ih (by omega)
      by_cases h0 : (0 : ℂ) ∈ V (j + 1)
      · obtain ⟨φ', h1, h2⟩ := hφ.exists_center (hVF j hj 0 h0)
        obtain ⟨ψ, h3, -⟩ := stepb j hj φ' h1 h0 h2
        exact ⟨ψ, h3⟩
      · obtain ⟨ψ, h3, -⟩ := stepc j hj φ hφ h0
        exact ⟨ψ, h3⟩
  -- the diameters
  set K : ℕ → Set ℂ := fun j => {z | z ∈ V j ∧ ‖ϕ (F^[j] z) - a‖ ≤ m} with hK
  have hKF : ∀ j < L, ∀ z ∈ K (j + 1), F z ∈ K j := fun j hj z hz =>
    ⟨hVF j hj z hz.1, by have := hz.2; rwa [Function.iterate_succ_apply] at this⟩
  have hbr : ∀ j < L, (0 : ℂ) ∈ V (j + 1) → (a ≤ j + 1 + m ∧ j + 1 ≤ a + m) ∧ F 0 ∈ K j := by
    intro j hj h0
    have h1 := (hΩs (hVs _ h0)).2
    rw [hϕu, mem_ball, dist_eq_norm] at h1
    have h2 := hint _ h1
    have h3 := hint' _ h2.1 h2.2
    refine ⟨h2, hVF j hj 0 h0, ?_⟩
    rw [← Function.iterate_succ_apply, hϕu]; exact h3
  have tri : ∀ j ≤ L, ∀ x ∈ V j, ∀ y ∈ V j, ∀ z ∈ V j, hypDist (V j) x z ≤ hypDist (V j) x y +
      hypDist (V j) y z ∧ hypDist (V j) x y = hypDist (V j) y x := by
    intro j hj x hx y hy z hz
    obtain ⟨φ, hφ⟩ := hconf j hj
    exact hypDist_triangle_and_comm hφ hx hy hz
  -- (18.2)
  have h182 : ∀ j < L, (0 : ℂ) ∈ V (j + 1) → ∀ z ∈ V (j + 1),
      hypDist (V (j + 1)) 0 z ≤ hypDist (V j) (F 0) (F z) + Real.log 2 := by
    intro j hj h0 z hz
    obtain ⟨φ, hφ⟩ := hconf j hj.le
    obtain ⟨φ', h1, h2⟩ := hφ.exists_center (hVF j hj 0 h0)
    obtain ⟨ψ, h3, h4, h5⟩ := stepb j hj φ' h1 h0 h2
    exact hypDist_le_of_square_lift h1 h2 h3 h4 h5 hz
  -- the ball `B`
  have h2I : (2 * I : ℂ) = cay (1 / 3) := by rw [cay]; field_simp; ring
  have hBcay : ∀ w ∈ ball (0 : ℂ) 1, (3 / 5 : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [norm_mul]; norm_num; linarith
  set ιB : ℂ → ℂ := fun w => Φ (cay (3 / 5 * w)) with hιB
  have hιd : DifferentiableOn ℂ ιB (ball 0 1) :=
    hΦ.diff.comp (cay_diff.comp (by fun_prop) hBcay) fun w hw => cay_mem (hBcay w hw)
  have hιϕ : ∀ w ∈ ball (0 : ℂ) 1, ιB w ∈ D ∧ ‖ϕ (ιB w)‖ < CB := scaled_cayley_range hΦ hCB hBcay
  have hin : ∀ j ≤ L, 1 ≤ j → a + CB ≤ j + m → j + CB ≤ a + m → F 0 ∈ V j →
      (0 : ℂ) ∈ V j ∧ hypDist (V j) (F 0) 0 ≤ Real.log (7 / 2) := by
    intro j hj hj1 h1 h2 h0
    have hB : ιB '' ball 0 1 ⊆ V j := by
      have hc : IsPreconnected (ιB '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _
          hιd.continuousOn
      have h59 : (5 / 9 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      refine comp_mem_eq hc ?_ ⟨5 / 9, h59, ?_⟩ h0
      · rw [← image_subset_iff, hΩ]
        have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        refine comp_mem_eq (hc.image _ (hFc.iterate j).continuousOn) ?_
          ⟨0, ⟨0, h00, by rw [hιB]; simp [cay_zero, hΦI]⟩, rfl⟩ ?_
        · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          obtain ⟨h3, h4⟩ := hιϕ w hw
          refine ⟨(hiD _ h3 j).1, ?_⟩
          rw [(hiD _ h3 j).2, mem_ball, dist_eq_norm]
          have e : ϕ (ιB w) + j - a = ϕ (ιB w) + ((j - a : ℝ) : ℂ) := by push_cast; ring
          have h5 : |(j - a : ℝ)| ≤ m - CB := by
            have h1' : (a : ℝ) + CB ≤ j + m := by exact_mod_cast h1
            have h2' : (j : ℝ) + CB ≤ a + m := by exact_mod_cast h2
            rw [abs_le]; constructor <;> linarith
          rw [e]
          refine (norm_add_le _ _).trans_lt ?_
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        · rw [← hΩ]
          exact hu j ((hint' j (by omega) (by omega)).trans_lt (by linarith))
      · rw [hιB]; dsimp only
        have : (3 / 5 * (5 / 9) : ℂ) = 1 / 3 := by norm_num
        rw [this, ← h2I, hΦ2]
    have hι0 : ιB 0 = 0 := by rw [hιB]; simp [cay_zero, hΦI]
    have hι5 : ιB (5 / 9) = F 0 := by
      rw [hιB]
      dsimp only
      have : (3 / 5 * (5 / 9) : ℂ) = 1 / 3 := by norm_num
      rw [this, ← h2I, hΦ2]
    obtain ⟨φ, hφ⟩ := hconf j hj
    have h := hypDist_le_of_disk hφ hιd hB hι0
    rwa [hι5] at h
  -- assemble
  refine ⟨by have := hconf L le_rfl; simpa [hV, hx] using this, ?_⟩
  have main := recursion (CB := CB) (L := L) hma (D := fun j X => ∀ z ∈ K j, ∀ w ∈ K j, hypDist (V
    j) z w ≤ X) (R := fun j X => ∀ z ∈ K j, hypDist (V j) 0 z ≤ X) (br := fun j => (0 : ℂ) ∈ V j)
    (fun j X Y h hXY z hz w hw => (h z hz w hw).trans hXY) (fun j X Y h hXY z hz => (h z hz).trans
    hXY) ?_ ?_ ?_ ?_ ?_ L le_rfl
  · intro z hz w hw hz' hw'
    have h1 : V L = connectedComponentIn (F^[L] ⁻¹' Ω) p := by simp [hV, hx]
    rw [← h1] at hz hw ⊢
    refine (main z ⟨hz, hz'⟩ w ⟨hw, hw'⟩).trans ?_
    have e : COm CB * (m + 1) = 2 ^ (2 * CB + 1) * ((8 + 4 * Real.log 7 + 3 * Real.log 2)
        * (m + 1)) := by
      rw [COm]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * m + 1 by linarith)
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have l7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
    nlinarith [mul_nonneg hm0 l2.le]
  · -- the diameter of `K_a(m)` in `Ω`
    have key : ∀ z ∈ K 0, ∃ w : ℍ, φ₀ w = z ∧ dist w UpperHalfPlane.I ≤ Real.log (4 * m + 1) :=
      fun z hz => exists_dist_I_le_log hφ₀ hφ₀ϕ (by have := hz.1; rwa [hV0] at this) hz.2
    intro z hz w hw
    obtain ⟨z', rfl, h1⟩ := key z hz
    obtain ⟨w', rfl, h2⟩ := key w hw
    have := dist_triangle_right z' w' UpperHalfPlane.I
    rw [hV0, hφ₀.hypDist_eq]; linarith
  · intro j hj h0 X hX z hz w hw
    obtain ⟨φ, hφ⟩ := hconf j hj.le
    obtain ⟨ψ, h1, h2⟩ := stepc j hj φ hφ h0
    have e1 : ψ (⟨_, h1.inv_mem hz.1⟩ : ℍ) = z := h1.map_inv hz.1
    have e2 : ψ (⟨_, h1.inv_mem hw.1⟩ : ℍ) = w := h1.map_inv hw.1
    have h3 := hX _ (hKF j hj z hz) _ (hKF j hj w hw)
    rw [← e1, ← e2, h2 _ (coe_mem _), h2 _ (coe_mem _), hφ.hypDist_eq] at h3
    rw [← e1, ← e2, h1.hypDist_eq]; exact h3
  · intro j hj h0
    refine ⟨(hbr j hj h0).1, fun X hX z hz => (h182 j hj h0 z hz.1).trans ?_⟩
    linarith [hX _ (hbr j hj h0).2 _ (hKF j hj z hz)]
  · intro j hj h0 X hX z hz w hw
    have h1 := (tri j hj z hz.1 0 h0 w hw.1)
    have h2 := (tri j hj z hz.1 0 h0 z hz.1).2
    have h3 := hX z hz
    have h4 := hX w hw
    linarith [h1.1]
  · intro j hj hj1 h1 h2 h0
    obtain ⟨h3, h4⟩ := hin j hj.le hj1 h1 h2 (hbr j hj h0).2.1
    refine ⟨h3, fun X hX z hz => (h182 j hj h0 z hz.1).trans ?_⟩
    have h5 := (tri j hj.le _ (hbr j hj h0).2.1 0 h3 _ (hVF j hj z hz.1)).1
    have h6 := hX _ (hKF j hj z hz)
    have h7 : Real.log 7 = Real.log (7 / 2) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith

open MLC.Passage

/-! ## The charts at the turns, at the root -/

/-- What the passage estimates of Section 16 give for one component at the root (`v = 0`), with
constants `C`, `j₀`:
the estimates of Lemma 16.7 (`est`), the incoming and outgoing transitions of Lemma 16.8 (`inn`,
`out`), the change of
the origin from `u_j` to `u_{j+1}` (`shift`), and the contraction of one turn towards the
positions `0` and `1`. -/
structure Base (c : Comp) (C : ℝ) (j₀ : ℕ) : Prop where
  C_pos : 0 < C
  big : 2000 * C0 ≤ j₀
  est : ∀ j, j₀ ≤ j → Est c j 0 (1 / 400)
  inn : ∀ j, j₀ ≤ j → ∀ x ∈ ball (0 : ℂ) (1 / 200),
    ‖c.A (j + 1) 0 (c.F 0 (c.ch j 0 x)) - c.Ax j 0 x‖ ≤ C / j ^ 2
  out : ∀ j, j₀ ≤ j → ∀ x ∈ ball (-1 / 2 : ℂ) (1 / 200),
    (∃ y ∈ ball (-1 / 2 : ℂ) (1 / 50), c.F 0 (c.ch (j + 1) 0 x) = c.ch j 0 y) ∧
      ‖c.b j 0 (c.F 0 (c.ch (j + 1) 0 x)) - c.bx (j + 1) 0 x‖ ≤ C / j ^ 2
  shift : ∀ j, j₀ ≤ j → ∀ x : ℂ, ‖x‖ < 1 / 50 ∨ ‖x - (-1 / 2)‖ < 1 / 50 →
    ‖c.A j 0 (c.ch j 0 x) - c.A (j + 1) 0 (c.ch j 0 x) - 1‖ ≤ C / j ^ 2
  contr : ∀ j, j₀ ≤ j → ∀ p : ℂ, p = 0 ∨ p = 1 → ∀ x : ℂ, ‖x - p‖ ≤ 1 / 50 →
    ∃ y, c.F 0 (c.ch j 0 x) = c.ch (j + 1) 0 y ∧ ‖y - p‖ ≤ (1 - 1 / (2 * j)) * ‖x - p‖

lemma C0_ge : 1 ≤ C0 := by unfold C0; linarith [Real.exp_pos (2 * π)]

lemma D_diff {c : Comp} {j : ℕ} (hF : Differentiable ℂ (c.F 0)) : Differentiable ℂ (c.D j 0) := by
  have h1 : Differentiable ℂ (c.ch j 0) := fun x => (c.ch_deriv j 0 x).differentiableAt
  exact ((hF.comp h1).sub h1).div_const _

lemma g_shift (s : ℂ) (hs : ‖s‖ ≤ 1 / 50) : ‖g 0 s - g 0 0 + s‖ ≤ 0.127 * ‖s‖ :=
  by
  have h1 : ‖(2 * π * I * s : ℂ)‖ = 2 * π * ‖s‖ := by rw [norm_mul, norm_tpi]
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_three
  have h2 :=
    Complex.norm_exp_sub_one_sub_id_le (x := 2 * π * I * s)
      (by rw [h1]; nlinarith [norm_nonneg s])
  have hne := tpi_ne
  have e : g 0 s - g 0 0 + s = -(exp (2 * π * I * s) - 1 - 2 * π * I * s) / (2 * π * I) :=
    by rw [g_zero, g_zero, mul_zero, Complex.exp_zero]; field_simp; ring
  rw [e, norm_div, norm_neg, norm_tpi, div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  rw [h1]
  have : 2 * π * ‖s‖ ≤ 0.126 := by nlinarith [norm_nonneg s]
  nlinarith [norm_nonneg s, mul_nonneg Real.pi_pos.le (norm_nonneg s)]

lemma contr_aux {c : Comp} {j : ℕ} {δ : ℝ} (h : Est c j 0 δ) (hj : (1 : ℝ) ≤ j)
    (hD : ∀ x : ℂ, ‖x‖ ≤ 2 → ‖j * c.D j 0 x - g 0 x‖ ≤ 1 / 1000) {p : ℂ} (hp : p = 0 ∨ p = 1)
        {x : ℂ}
    (hx : ‖x - p‖ ≤ 1 / 50) :
    ∃ y, c.F 0 (c.ch j 0 x) = c.ch (j + 1) 0 y ∧ ‖y - p‖ ≤ (1 - 1 / (2 * j)) * ‖x - p‖ := by
  have hj0 : (0 : ℝ) < j := by linarith
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj0.ne'
  have hp1 : ‖p‖ ≤ 1 := by rcases hp with rfl | rfl <;> simp
  set D := c.D j 0 with hDdef
  set η := D 1 - D 0 with hη
  have hgper : g 0 1 = g 0 0 := by
    rw [g_zero, g_zero, mul_one, mul_zero, Complex.exp_two_pi_mul_I, Complex.exp_zero]
  -- the error term
  set E : ℂ → ℂ := fun x => j * D x - g 0 x with hE
  have hgd : Differentiable ℂ (g 0) := by unfold g; fun_prop
  have hEd : Differentiable ℂ E := ((D_diff h.diff).const_mul _).sub hgd
  have hEs : ‖E x - E p‖ ≤ 2 / 1000 * ‖x - p‖ := by
    have hm : MapsTo E (ball p 1) (closedBall (E p) (2 / 1000)) := fun z hz => by
      have h1 : ‖z‖ ≤ 2 := by
        rw [mem_ball, dist_eq_norm] at hz
        have := norm_le_norm_add_norm_sub' z p; linarith
      rw [mem_closedBall, dist_eq_norm]
      calc ‖E z - E p‖ ≤ ‖E z‖ + ‖E p‖ := norm_sub_le _ _
        _ ≤ 1 / 1000 + 1 / 1000 := add_le_add (hD z h1) (hD p (by linarith))
        _ = _ := by norm_num
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hEd.differentiableOn hm
      (z := x) (by rw [mem_ball, dist_eq_norm]; linarith)
    rwa [dist_eq_norm, dist_eq_norm, div_one] at this
  have hηs : ‖η‖ ≤ 2 / 1000 / j := by
    rw [le_div_iff₀ hj0]
    have e : (j : ℂ) * η = E 1 - E 0 := by simp only [hE, hη, hgper]; ring
    have e2 : ‖η‖ * j = ‖E 1 - E 0‖ := by rw [← e, norm_mul, Complex.norm_natCast, mul_comm]
    rw [e2]
    calc _ ≤ ‖E 1‖ + ‖E 0‖ := norm_sub_le _ _
      _ ≤ 1 / 1000 + 1 / 1000 := add_le_add (hD 1 (by simp)) (hD 0 (by simp))
      _ = _ := by norm_num
  set s := x - p with hs
  have hgs : g 0 x - g 0 p = g 0 s - g 0 0 := by
    rcases hp with rfl | rfl
    · rw [hs, sub_zero]
    · have : 2 * π * I * x = 2 * π * I * s + 2 * π * I := by rw [hs]; ring
      rw [hgper, g_zero, g_zero s, this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set θ := (g 0 s - g 0 0 + s) + (E x - E p) with hθ
  have hθs : ‖θ‖ ≤ 0.129 * ‖s‖ := by
    refine (norm_add_le _ _).trans ?_
    have := g_shift s hx
    linarith
  have hDx : D x - D p = (-s + θ) / j := by
    rw [eq_div_iff hjc]
    have : (j : ℂ) * (D x - D p) = (g 0 x - g 0 p) + (E x - E p) := by simp only [hE]; ring
    rw [mul_comm, this, hgs, hθ]; ring
  have hpη : D p - D 0 = p * η := by rcases hp with rfl | rfl <;> simp [hη]
  have h1η : (1 + η) ≠ 0 := by
    intro h0
    have h1 : η = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one, le_div_iff₀ hj0] at hηs
    linarith
  have hη1 : 1 - 2 / 1000 / j ≤ ‖1 + η‖ := by
    have := norm_sub_le (1 + η) η
    rw [add_sub_cancel_right, norm_one] at this; linarith
  refine ⟨(x + D x - D 0) / (1 + η), ?_, ?_⟩
  · rw [h.F_ch, h.ch_succ]
    congr 1
    have e : 1 + c.D j 0 1 - c.D j 0 0 = 1 + η := by rw [hη]; ring
    rw [e, mul_div_cancel₀ _ h1η]; ring
  · have e : (x + D x - D 0) / (1 + η) - p = (s * (1 - 1 / j) + θ / j) / (1 + η) := by
      rw [div_sub' h1η]
      congr 1
      have : D x = D p + (-s + θ) / j := by rw [← hDx]; ring
      have h2 : D p = D 0 + p * η := by rw [← hpη]; ring
      rw [this, h2]; field_simp; rw [hs]; ring
    have hji : 1 / (j : ℝ) ≤ 1 := by rw [div_le_iff₀ hj0]; linarith
    have hji0 : 0 < 1 / (j : ℝ) := by positivity
    have h3 : ‖s * (1 - 1 / j) + θ / j‖ ≤ (1 - 0.871 * (1 / j)) * ‖s‖ := by
      refine (norm_add_le _ _).trans ?_
      have e1 : (1 - 1 / j : ℂ) = ((1 - 1 / j : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, e1, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_div,
          Complex.norm_natCast]
      have : ‖θ‖ / j ≤ 0.129 * ‖s‖ * (1 / j) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hθs hji0.le
      nlinarith
    have hη2 : 1 - 2 / 1000 * (1 / j) ≤ ‖1 + η‖ := by
      have : (2 / 1000 / j : ℝ) = 2 / 1000 * (1 / j) := by ring
      linarith
    have h4 : 0 < ‖1 + η‖ := by linarith
    rw [e, norm_div, div_le_iff₀ h4]
    refine h3.trans ?_
    have e5 : 1 - 1 / (2 * (j : ℝ)) = 1 - 1 / 2 * (1 / j) := by field_simp
    rw [e5]
    set q := 1 / (j : ℝ)
    have h6 : (1 - 0.871 * q) ≤ (1 - 1 / 2 * q) * ‖1 + η‖ := by
      have : (1 - 1 / 2 * q) * (1 - 2 / 1000 * q) ≤ (1 - 1 / 2 * q) * ‖1 + η‖ :=
        mul_le_mul_of_nonneg_left hη2 (by linarith)
      nlinarith
    calc _ ≤ ((1 - 1 / 2 * q) * ‖1 + η‖) * ‖s‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
      _ = _ := by ring

/-- The constants of `Base` are uniform over the family. -/
theorem exists_base {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r) :
    ∃ C : ℝ, ∃ j₀ k₀ : ℕ, 0 < C ∧ 2000 * C0 ≤ j₀ ∧ ∀ i, k₀ ≤ (S i).k → Base (S i) C j₀ :=
  by
  obtain ⟨C, hC, h6⟩ := lemma_16_6
  obtain ⟨k₁, j₁, hj₁, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨k₂, j₂, hj₂, h2⟩ :=
    prop_16_5a H Real.pi_pos (by linarith [Real.pi_pos]) 2 (δ := 1 / 1000) (by norm_num)
  obtain ⟨j₃, hj₃⟩ := exists_nat_gt (2000 * C0)
  have hC0 := C0_ge
  have h3 : (2000 * C0 : ℝ) ≤ (max j₁ (max j₂ j₃) : ℕ) :=
    hj₃.le.trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  refine
    ⟨128 * C * C0 ^ 2, max j₁ (max j₂ j₃), max k₁ k₂, by positivity, h3, fun i hi => ?_⟩
  have hest : ∀ j, max j₁ (max j₂ j₃) ≤ j → Est (S i) j 0 (1 / 400) := fun j hj =>
    (h1 i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj) 0
        (by simp [cw_pos.le])).2
  have hbig : ∀ j, max j₁ (max j₂ j₃) ≤ j → 2000 * C0 ≤ j := fun j hj =>
    h3.trans (by exact_mod_cast hj)
  refine
    ⟨by positivity, h3, hest, fun j hj x hx => ?_, fun j hj x hx => ?_, fun j hj x hx => ?_,
      fun j hj p hp x hx => ?_⟩
  · have hb := hbig j hj
    exact ((hest j hj).step_in (hest (j + 1) (by omega)) h6 (by linarith) hb hx).2
  · have hb := hbig j hj
    exact (hest j hj).step_out h6 (by linarith) hb hx
  · have hb := hbig j hj
    have hj0 : (0 : ℝ) < j := by linarith
    have h := hest j hj
    obtain ⟨Φ, -, hΦ⟩ := h.exists_prim
    have hxN : x ∈ Nn := by
      rcases hx with hx | hx
      · exact mem_zero (by linarith)
      · exact mem_half (by linarith)
    have m1 : (S i).ch j 0 x ∈ (S i).ch j 0 '' Nn := mem_image_of_mem _ hxN
    have m3 : (S i).u (j + 1) 0 ∈ (S i).ch j 0 '' Nn := by
      rw [h.u_succ]; exact
        mem_image_of_mem _ (mem_zero (by linarith [h.small_D hj0 hb (x := 0) (by simp)]))
    have i2 := h.step_int h6 hj0 (by linarith) zero_mem_Nn
    have hFu : (S i).F 0 ((S i).ch j 0 0) = (S i).u (j + 1) 0 := by
      rw [Est.ch_zero, Comp.u, Comp.u, Function.iterate_succ_apply']
    rw [hFu, Est.ch_zero, hΦ _ Est.u_mem _ m3] at i2
    rw [Comp.A, Comp.A, hΦ _ Est.u_mem _ m1, hΦ _ m3 _ m1]
    have e :
      Φ ((S i).ch j 0 x) - Φ ((S i).u j 0) - (Φ ((S i).ch j 0 x) - Φ ((S i).u (j + 1) 0)) -
          1 =
        Φ ((S i).u (j + 1) 0) - Φ ((S i).u j 0) - 1 :=
      by ring
    rw [e]
    refine i2.trans ?_
    gcongr; norm_num
  · have hb := hbig j hj
    refine contr_aux (hest j hj) (by linarith) (fun x hx => ?_) hp hx
    have :=
      (h2 i ((le_max_right _ _).trans hi) j
              ((le_max_left _ _).trans ((le_max_right _ _).trans hj)) 0
              (by simp; linarith [Real.pi_pos])).2.2
        x hx
    simpa using this

/-! ## The setting of Section 18 -/

/-- The filled Julia set of `z² + c`. -/
def Kf (c : ℂ) : Set ℂ := {z | Bornology.IsBounded (range fun m : ℕ => (f c)^[m] z)}

/--
A satellite component at its root: `k` the last denominator, `n` the period, `h` the shift of
Section 15.3, and
`c = r_H = ψ_H(1)`. -/
structure Root where
  /-- The satellite denominator at the root. -/
  k : ℕ
  /-- The period of the satellite return. -/
  n : ℕ
  /-- The shift index along the satellite orbit. -/
  h : ℕ
  /-- The quadratic parameter at the root of the component. -/
  c : ℂ

namespace Root
variable (R : Root)
/-- The critical orbit `z_m = f^m(0)`. -/
def z (m : ℕ) : ℂ := (f R.c)^[m] 0
/-- The return `F_* = f^n`. -/
def F : ℂ → ℂ := (f R.c)^[R.n]
/-- `D_m`, the component of the interior of the filled Julia set that contains `z_m`. -/
noncomputable def D (m : ℕ) : Set ℂ := connectedComponentIn (interior (Kf R.c)) (R.z m)
end Root

/--
The immediate basins at the root, as far as they are quoted. PROVED where used
(`RootActual.basins_of`; Leau-Fatou theory, [Mil90, Theorem 7.2 and
Corollary 7.10]): each attracting direction has an immediate basin `B t`, a component of the
interior of the filled
Julia set that `F_*` maps into itself, on which the iterates of `F_*` tend to the parabolic point
`β t`, and which
contains a critical point of `F_*`; different directions have different basins. From Lemma 15.1
(NEW, a count of petals):
there are `k` directions at each of the `n₋ = n/k` vertices, so `n` in all, and `f^h` fixes the
vertices because `h` is a
multiple of `n₋`. -/
def Basins (R : Root) : Prop :=
  ∃ (B : Fin R.n → Set ℂ) (β : Fin R.n → ℂ),
    Function.Injective B ∧
      ∀ t,
        (∃ y ∈ interior (Kf R.c), B t = connectedComponentIn (interior (Kf R.c)) y) ∧
          MapsTo R.F (B t) (B t) ∧
            (∃ y ∈ B t, deriv R.F y = 0) ∧
              TendstoLocallyUniformlyOn (fun m => R.F^[m]) (fun _ => β t) atTop (B t) ∧
                (f R.c)^[R.h] (β t) = β t

/-- **Hypotheses of Section 18** for a family `R` of satellite components at their roots. `S i m`
is the component `i`
seen from the phase `m`, as in `Passage.Comp`: `z0 = z_m`, `zh = z_{m+h}`, `w0 = w_m`, `wh =
w_{m+h}`, `w2h = w_{m+2h}`
(indices mod `n`).
* `passage`: the inputs of Section 16 (`PassageHyp`, all NEW), uniformly in the component and in
  the phase.
* `k_eq`, `F_root`, `z0_root`, `zh_root`, `w_link`: notation.
* `basins`: ACCEPTED, with the count of petals from Lemma 15.1.
* `lemma_10_2b`: Lemma 10.2(b) (NEW): a conformal map `Φ₀` of the half-plane onto `D₀` with `Φ₀(i)
  = 0` conjugates
  `g(ζ) = ζ - 1/ζ` to `F_*`.
PROVED where used (`RootActual.rootHyp`); the labels give the origin. -/
structure RootHyp {ι : Type*} (R : ι → Root) (S : ι → ℕ → Comp) (r : ℝ) : Prop where
  h_pos : ∀ i, 0 < (R i).h
  h_lt : ∀ i, (R i).h < (R i).n
  passage : PassageHyp (fun p : {p : ι × ℕ // p.2 < (R p.1).n} => S p.val.1 p.val.2) r
  k_eq : ∀ i m, (S i m).k = (R i).k
  F_root : ∀ i m, (S i m).F 0 = (R i).F
  z0_root : ∀ i m, (S i m).z0 0 = (R i).z m
  zh_root : ∀ i m, (S i m).zh 0 = (R i).z ((m + (R i).h) % (R i).n)
  w_link : ∀ i s, (S i ((R i).n - (R i).h)).wh s = (S i 0).w0 s ∧ (S i ((R i).n - (R i).h)).w2h s
      = (S i 0).wh s
  basins : ∀ i, Basins (R i)
  lemma_10_2b : ∀ i, ∃ Φ, Conf Φ ((R i).D 0) ∧ Φ I = 0 ∧ ∀ ζ ∈ Hp, (R i).F (Φ ζ) = Φ (ζ - 1 / ζ)

/-! ## Polynomials -/

lemma f_cont (c : ℂ) : Continuous (f c) := by unfold f; fun_prop
lemma f_diff (c : ℂ) : Differentiable ℂ (f c) := by unfold f; fun_prop

/-- `f^m` as a polynomial. -/
noncomputable def itP (c : ℂ) (m : ℕ) : Polynomial ℂ :=
  (Polynomial.X ^ 2 + Polynomial.C c).comp^[m] Polynomial.X

lemma itP_eval (c : ℂ) (m : ℕ) (z : ℂ) : (itP c m).eval z = (f c)^[m] z := by
  rw [itP, Polynomial.iterate_comp_eval, Polynomial.eval_X]
  congr 1; funext w; simp [f]

lemma itP_succ (c : ℂ) (m : ℕ) : itP c (m + 1) = (itP c m) ^ 2 + Polynomial.C c := by
  rw [itP, Function.iterate_succ_apply', ← itP]; simp

lemma itP_natDegree (c : ℂ) (m : ℕ) : (itP c m).natDegree = 2 ^ m := by
  induction m with
  | zero => simp [itP]
  | succ m ih =>
    rw [itP_succ, Polynomial.natDegree_add_C, Polynomial.natDegree_pow, ih, pow_succ]; ring

/-- A critical point of `f^m` is mapped to `0` before the time `m`. -/
lemma itP_crit (c : ℂ) (m : ℕ) (z : ℂ) (h : (itP c m).derivative.eval z = 0) :
    ∃ i < m, (f c)^[i] z = 0 := by
  induction m with
  | zero => simp [itP] at h
  | succ m ih =>
    rw [itP_succ] at h
    have h2 : (itP c m).eval z * (itP c m).derivative.eval z = 0 :=
      by
      have h3 : 2 * ((itP c m).eval z * (itP c m).derivative.eval z) = 0 := by
        rw [← h]; simp [Polynomial.derivative_pow]; ring
      simpa using h3
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact ⟨m, by omega, by rw [← itP_eval]; exact h3⟩
    · obtain ⟨i, hi, h4⟩ := ih h3
      exact ⟨i, by omega, h4⟩

lemma iter_mul_n (c : ℂ) (n j : ℕ) : ((f c)^[n])^[j] = (f c)^[n * j] :=
  (Function.iterate_mul _ _ _).symm

/-! ## The filled Julia set -/

lemma Kf_iff {c z : ℂ} (m : ℕ) : (f c)^[m] z ∈ Kf c ↔ z ∈ Kf c :=
  by
  have e : range (fun i : ℕ => (f c)^[i] ((f c)^[m] z)) = (fun i => (f c)^[i] z) '' Ici m :=
    by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i + m, by simp, Function.iterate_add_apply _ _ _ _⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i - m, by dsimp only; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]⟩
  have e2 :
    range (fun i : ℕ => (f c)^[i] z) =
      (fun i => (f c)^[i] z) '' Iio m ∪ (fun i => (f c)^[i] z) '' Ici m :=
    by rw [← image_union, Iio_union_Ici, image_univ]
  constructor
  · intro h
    change Bornology.IsBounded (range fun i : ℕ => (f c)^[i] ((f c)^[m] z)) at h
    rw [e] at h
    change Bornology.IsBounded (range fun i : ℕ => (f c)^[i] z)
    rw [e2]; exact ((finite_Iio m).image _).isBounded.union h
  · intro h
    change Bornology.IsBounded (range fun i : ℕ => (f c)^[i] z) at h
    change Bornology.IsBounded (range fun i : ℕ => (f c)^[i] ((f c)^[m] z))
    rw [e]; exact h.subset (image_subset_range _ _)

lemma it_cont (c : ℂ) (m : ℕ) : Continuous (f c)^[m] := (f_cont c).iterate m
lemma it_diff (c : ℂ) (m : ℕ) : Differentiable ℂ (f c)^[m] := (f_diff c).iterate m

lemma it_open (c : ℂ) (m : ℕ) : IsOpenMap (f c)^[m] := by
  have h1 : IsOpenMap (f c) := by
    intro U hU
    have h2 : AnalyticOnNhd ℂ (f c) univ := fun z _ => (f_diff c).analyticAt z
    rcases h2.is_constant_or_isOpen isPreconnected_univ with h3 | h3
    · obtain ⟨w, hw⟩ := h3
      have h4 := hw 0 (mem_univ _)
      have h5 := hw 1 (mem_univ _)
      simp only [f] at h4 h5
      have : (1 : ℂ) = 0 := by linear_combination h5 - h4
      exact absurd this one_ne_zero
    · exact h3 U (subset_univ _) hU
  induction m with
  | zero => exact IsOpenMap.id
  | succ m ih => rw [Function.iterate_succ]; exact ih.comp h1

lemma int_iff {c z : ℂ} (m : ℕ) : (f c)^[m] z ∈ interior (Kf c) ↔ z ∈ interior (Kf c) :=
  by
  constructor
  · intro h
    refine
      mem_interior.2
        ⟨(f c)^[m] ⁻¹' interior (Kf c), fun x hx => (Kf_iff m).1 (interior_subset hx),
          isOpen_interior.preimage (it_cont c m), h⟩
  · intro h
    refine
      mem_interior.2
        ⟨(f c)^[m] '' interior (Kf c), ?_, it_open c m _ isOpen_interior,
          mem_image_of_mem _ h⟩
    rintro _ ⟨x, hx, rfl⟩; exact (Kf_iff m).2 (interior_subset hx)

/-- The filled Julia set is bounded. -/
lemma Kf_bdd (c : ℂ) : Bornology.IsBounded (Kf c) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := ‖c‖ + 3)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  push Not at h
  have h1 : ∀ m : ℕ, ‖c‖ + 3 + m ≤ ‖(f c)^[m] z‖ := by
    intro m
    induction m with
    | zero => simpa using h.le
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set w := (f c)^[m] z
      have h2 : ‖w‖ ^ 2 - ‖c‖ ≤ ‖f c w‖ := by
        have := norm_sub_le (f c w) c
        rw [f, add_sub_cancel_right, norm_pow] at this
        rw [f]; linarith
      push_cast
      have h3 := norm_nonneg c
      have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
  have hz' : Bornology.IsBounded (range fun m : ℕ => (f c)^[m] z) := hz
  obtain ⟨M, hM⟩ := hz'.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have h2 := hM _ (mem_range_self m)
  have := h1 m
  linarith [norm_nonneg c]

namespace Root
variable {R : Root}

lemma F_cont : Continuous R.F := it_cont _ _
lemma F_iter (j : ℕ) : R.F^[j] = (f R.c)^[R.n * j] := iter_mul_n _ _ _

lemma F_z (j m : ℕ) : R.F^[j] (R.z m) = R.z (j * R.n + m) := by
  rw [F_iter, z, z, ← Function.iterate_add_apply, mul_comm]

end Root

/-! ## Lemma 18.1(a) -/

/-- **Lemma 18.1(a)**: `D_0, …, D_{n-1}` are pairwise disjoint, `F_*(D_i) = D_i`, on `D_i` the
iterates tend locally
uniformly to a vertex, a fixed point of `F_*` and of `f^h`. In particular they are the immediate
basins. -/
theorem lemma_18_1a {R : Root} (hB : Basins R) (hn : 0 < R.n) :
    (∀ m, R.z m ∈ interior (Kf R.c)) ∧
    (∀ m < R.n, ∀ m' < R.n, m ≠ m' → Disjoint (R.D m) (R.D m')) ∧
    (∀ m < R.n, R.F '' R.D m = R.D m) ∧
    ∃ α : ℕ → ℂ, ∀ m < R.n, TendstoLocallyUniformlyOn (fun j => R.F^[j]) (fun _ => α m)
        atTop (R.D m) ∧
      R.F (α m) = α m ∧ (f R.c)^[R.h] (α m) = α m := by
  obtain ⟨B, β, hBi, hB⟩ := hB
  -- each basin is some `D_m`
  have key : ∀ t, ∃ m : Fin R.n, B t = R.D m ∧ R.z m ∈ interior (Kf R.c) := by
    intro t
    obtain ⟨⟨y₀, hy₀, hBt⟩, hm, ⟨y, hy, hy0⟩, -⟩ := hB t
    have hyi : y ∈ interior (Kf R.c) := connectedComponentIn_subset _ _ (hBt ▸ hy)
    have h1 : (itP R.c R.n).derivative.eval y = 0 := by
      have h2 : R.F = fun z => (itP R.c R.n).eval z := by funext z; rw [itP_eval]; rfl
      rw [h2, Polynomial.deriv] at hy0; exact hy0
    obtain ⟨i, hi, h2⟩ := itP_crit _ _ _ h1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h3 : y = 0 := h2
      refine ⟨⟨0, hn⟩, ?_, by rw [h3] at hyi; exact hyi⟩
      rw [hBt] at hy ⊢
      rw [connectedComponentIn_eq hy, h3]; rfl
    · have h3 : R.F y = R.z (R.n - i) := by
        rw [Root.F, Root.z, ← h2, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]
      have h4 := hm hy
      rw [h3] at h4
      refine ⟨⟨R.n - i, by omega⟩, ?_, by rw [hBt] at h4; exact connectedComponentIn_subset _ _ h4⟩
      rw [hBt] at h4 ⊢
      rw [connectedComponentIn_eq h4]; rfl
  choose μ hμ hμz using key
  have hμi : Function.Injective μ := fun t t' h => hBi (by rw [hμ, hμ, h])
  have hμs : Function.Surjective μ := Finite.surjective_of_injective hμi
  have hz0 : R.z 0 ∈ interior (Kf R.c) := by
    obtain ⟨t, ht⟩ := hμs ⟨0, hn⟩
    have := hμz t; rwa [ht] at this
  have hz : ∀ m, R.z m ∈ interior (Kf R.c) := fun m => by
    have : R.z m = (f R.c)^[m] (R.z 0) := rfl
    rw [this]; exact (int_iff m).2 hz0
  refine ⟨hz, fun m hm m' hm' hne => ?_, fun m hm => ?_, ?_⟩
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht⟩ := hμs ⟨m, hm⟩
    obtain ⟨t', ht'⟩ := hμs ⟨m', hm'⟩
    have e : R.D m = R.D m' := by
      unfold Root.D at hx hx' ⊢
      rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']
    have h1 : B t = B t' := by rw [hμ, hμ, ht, ht']; exact e
    have h2 := hBi h1
    rw [h2, ht'] at ht
    exact hne (congrArg Fin.val ht).symm
  · obtain ⟨t, ht⟩ := hμs ⟨m, hm⟩
    have hm1 : MapsTo R.F (R.D m) (R.D m) := by have := (hB t).2.1; rwa [hμ, ht] at this
    refine Subset.antisymm hm1.image_subset ?_
    have hDo : IsOpen (R.D m) := isOpen_interior.connectedComponentIn
    have hDs : R.D m ⊆ interior (Kf R.c) := connectedComponentIn_subset _ _
    have hzD : R.z m ∈ R.D m := mem_connectedComponentIn (hz m)
    -- the image is open, and closed in `D_m`
    have hIo : IsOpen (R.F '' R.D m) := it_open _ _ _ hDo
    have hcl : IsOpen (R.D m ∩ (R.F '' closure (R.D m))ᶜ) := by
      refine hDo.inter (IsClosed.isOpen_compl (self := ?_))
      exact (((Kf_bdd R.c).subset (hDs.trans interior_subset)).isCompact_closure.image
          Root.F_cont).isClosed
    refine (isPreconnected_connectedComponentIn (F := interior (Kf R.c)) (x := R.z
        m)).subset_left_of_subset_union
      hIo hcl ?_ ?_ ?_
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨-, h⟩
      exact h ⟨x, subset_closure hx, rfl⟩
    · intro y hy
      by_cases h : y ∈ R.F '' closure (R.D m)
      · left
        obtain ⟨x, hx, rfl⟩ := h
        have hxi : x ∈ interior (Kf R.c) := (int_iff R.n).1 (hDs hy)
        -- `D_m` is closed in the interior
        have h1 : IsPreconnected (R.D m ∪ {x}) :=
          isPreconnected_connectedComponentIn.subset_closure subset_union_left
            (union_subset subset_closure (singleton_subset_iff.2 hx))
        have h2 := h1.subset_connectedComponentIn (F := interior (Kf R.c)) (Or.inl hzD)
          (union_subset hDs (singleton_subset_iff.2 hxi))
        exact ⟨x, h2 (Or.inr rfl), rfl⟩
      · exact Or.inr ⟨hy, h⟩
    · exact ⟨R.F (R.z m), hm1 hzD, R.z m, hzD, rfl⟩
  · choose s hs using fun m : Fin R.n => hμs m
    refine ⟨fun m => if hm : m < R.n then β (s ⟨m, hm⟩) else 0, fun m hm => ?_⟩
    have e : R.D m = B (s ⟨m, hm⟩) := by rw [hμ, hs]
    obtain ⟨⟨y₀, hy₀, hBt⟩, hmm, -, hc, hv⟩ := hB (s ⟨m, hm⟩)
    simp only [hm, dite_true]
    rw [e]
    refine ⟨hc, ?_, hv⟩
    -- the limit is a fixed point
    have hy : y₀ ∈ B (s ⟨m, hm⟩) := by rw [hBt]; exact mem_connectedComponentIn hy₀
    have h1 := hc.tendsto_at hy
    have h2 := ((Root.F_cont (R := R)).tendsto _).comp h1
    have h3 := h1.comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique h2 (h3.congr fun j => ?_)
    simp only [Function.comp]
    rw [Function.iterate_succ_apply']

namespace Base
variable {c : Comp} {C : ℝ} {j₀ : ℕ} (B : Base c C j₀)
include B

lemma pos {j : ℕ} (hj : j₀ ≤ j) : (2000 : ℝ) ≤ j := by
  have h1 := B.big
  have h2 := C0_ge
  have : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
  linarith

lemma pos0 {j : ℕ} (hj : j₀ ≤ j) : (0 : ℝ) < j := by linarith [B.pos hj]

/-- The orbit of a point near the position `0` or `1`: its positions tend to `0` or `1`, with
`|x_m - p|² ≤ |x - p|² j/(j+m)`. -/
lemma iter {j : ℕ} (hj : j₀ ≤ j) {p : ℂ} (hp : p = 0 ∨ p = 1) {x : ℂ} (hx : ‖x - p‖ ≤ 1 / 50)
    (m : ℕ) :
    ∃ y, (c.F 0)^[m] (c.ch j 0 x) = c.ch (j + m) 0 y ∧ ‖y - p‖ ≤ ‖x - p‖ ∧
      ‖y - p‖ ^ 2 * (j + m) ≤ ‖x - p‖ ^ 2 * j := by
  induction m with
  | zero => exact ⟨x, rfl, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    obtain ⟨y', h4, h5⟩ := B.contr (j + m) (by omega) p hp y (h2.trans hx)
    have hjm := B.pos (j := j + m) (by omega)
    set i : ℝ := ((j + m : ℕ) : ℝ) with hi
    have hi0 : 0 < i := by linarith
    have hq : 0 ≤ 1 - 1 / (2 * i) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hq1 : 1 - 1 / (2 * i) ≤ 1 := by have : 0 < 1 / (2 * i) := by positivity
                                         linarith
    refine ⟨y', by rw [Function.iterate_succ_apply', h1, h4]; rfl, ?_, ?_⟩
    · exact (h5.trans (mul_le_of_le_one_left (norm_nonneg _) hq1)).trans h2
    · have h6 : ‖y' - p‖ ^ 2 ≤ (1 - 1 / (2 * i)) ^ 2 * ‖y - p‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h5 2
      have h7 : (1 - 1 / (2 * i)) ^ 2 * (i + 1) ≤ i := by
        have e : (1 - 1 / (2 * i)) ^ 2 * (i + 1) = i - 3 / (4 * i) + 1 / (4 * i ^ 2) :=
            by field_simp; ring
        have h8 : 1 / (4 * i ^ 2) ≤ 3 / (4 * i) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        rw [e]; linarith
      have e1 : (j : ℝ) + ((m + 1 : ℕ) : ℝ) = i + 1 := by rw [hi]; push_cast; ring
      have e2 : (j : ℝ) + m = i := by rw [hi]; push_cast; ring
      rw [e1]; rw [e2] at h3
      calc _ ≤ (1 - 1 / (2 * i)) ^ 2 * ‖y - p‖ ^ 2 * (i + 1) := mul_le_mul_of_nonneg_right h6 (by
          linarith)
        _ = ‖y - p‖ ^ 2 * ((1 - 1 / (2 * i)) ^ 2 * (i + 1)) := by ring
        _ ≤ ‖y - p‖ ^ 2 * i := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ ≤ _ := h3

end Base

namespace RootHyp
variable {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ} (H : RootHyp R S r)
include H

lemma n_pos (i : ι) : 0 < (R i).n := (H.h_pos i).trans (H.h_lt i)

lemma u_eq (i : ι) (m j : ℕ) : (S i m).u j 0 = (R i).z (j * (R i).n + m) := by
  rw [Comp.u, H.F_root, H.z0_root, Root.F_z]

lemma uh_eq (i : ι) (m j : ℕ) :
    (S i m).uh j 0 = (R i).z (j * (R i).n + (m + (R i).h) % (R i).n) := by
  rw [Comp.uh, H.F_root, H.zh_root, Root.F_z]

/-- The estimates of Section 16 hold in all phases, with common constants. -/
theorem base : ∃ C : ℝ, ∃ j₀ k₀ : ℕ, 0 < C ∧ 2000 * C0 ≤ j₀ ∧
    ∀ i, k₀ ≤ (R i).k → ∀ m < (R i).n, Base (S i m) C j₀ := by
  obtain ⟨C, j₀, k₀, h1, h2, h3⟩ := exists_base H.passage
  exact ⟨C, j₀, k₀, h1, h2, fun i hi m hm => h3 ⟨(i, m), hm⟩ (by rw [H.k_eq]; exact hi)⟩

/-- **Lemma 18.1(b)** at one component. -/
lemma disks {i : ι} {C : ℝ} {j₀ : ℕ} {m : ℕ} (hm : m < (R i).n) (B : Base (S i m) C j₀) {j : ℕ}
    (hj : j₀ ≤ j) {x : ℂ} :
    (‖x‖ < 1 / 100 → (S i m).ch j 0 x ∈ (R i).D m) ∧
      (‖x - 1‖ < 1 / 100 → (S i m).ch j 0 x ∈ (R i).D ((m + (R i).h) % (R i).n)) := by
  set c := S i m with hc
  obtain ⟨hz, -, hFD, -⟩ := lemma_18_1a (H.basins i) (H.n_pos i)
  have he := (B.est j hj).he
  -- the disks lie in the filled Julia set
  have key : ∀ p : ℂ, p = 0 ∨ p = 1 → ∀ m' < (R i).n, c.ch j 0 p = (R i).z (j * (R i).n + m') →
      ∀ x : ℂ, ‖x - p‖ < 1 / 100 → c.ch j 0 x ∈ (R i).D m' := by
    intro p hp m' hm' hpz x hx
    have hchc : Continuous (c.ch j 0) := by unfold Comp.ch; fun_prop
    set T := c.ch j 0 '' ball p (1 / 100) with hT
    have hTo : IsOpen T := by
      have : T = (fun z => (z - c.u j 0) / c.e j 0) ⁻¹' ball p (1 / 100) := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; rw [mem_preimage, (B.est j hj).pos_ch]; exact hy
        · intro h; exact ⟨_, h, (B.est j hj).ch_pos z⟩
      rw [this]; exact isOpen_ball.preimage (by fun_prop)
    have hTK : T ⊆ Kf (R i).c := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball, dist_eq_norm] at hy
      -- the orbit under the return is bounded
      obtain ⟨M, hM⟩ := (Kf_bdd (R i).c).exists_norm_le
      have hzM : ∀ l, ‖(R i).z l‖ ≤ M := fun l => hM _ (interior_subset (hz l))
      have h1 : ∀ l, ‖(R i).F^[l] (c.ch j 0 y)‖ ≤ 7 * M := fun l => by
        obtain ⟨y', h2, h3, -⟩ := B.iter hj hp (x := y) (by linarith) l
        rw [← H.F_root i m, h2, Comp.ch, Comp.e, H.u_eq, H.uh_eq]
        have hp1 : ‖p‖ ≤ 1 := by rcases hp with rfl | rfl <;> simp
        have hy' : ‖y'‖ ≤ 2 := by have := norm_le_norm_add_norm_sub' y' p; linarith
        have h4 := hzM ((j + l) * (R i).n + m)
        have h5 := hzM ((j + l) * (R i).n + (m + (R i).h) % (R i).n)
        have hM0 : 0 ≤ M := (norm_nonneg _).trans h4
        calc _ ≤ ‖(R i).z ((j + l) * (R i).n + m)‖ + ‖(R i).z ((j + l) * (R i).n + (m + (R i).h)
            % (R i).n) -
              (R i).z ((j + l) * (R i).n + m)‖ * ‖y'‖ := by rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ M + (M + M) * 2 := add_le_add h4 (mul_le_mul ((norm_sub_le _ _).trans (add_le_add h5
              h4)) hy'
              (norm_nonneg _) (by linarith))
          _ ≤ _ := by linarith
      -- so is the orbit under `f`
      by_contra hK
      apply hK
      have hcont : ∀ s : ℕ, ∃ N, ∀ w, ‖w‖ ≤ 7 * M → ‖(f (R i).c)^[s] w‖ ≤ N := fun s => by
        obtain ⟨N, hN⟩ := ((isCompact_closedBall (0 : ℂ) (7 * M)).image (it_cont (R i).c
            s)).isBounded.exists_norm_le
        exact ⟨N, fun w hw => hN _ (mem_image_of_mem _ (by simpa using hw))⟩
      choose N hN using hcont
      refine (isBounded_iff_forall_norm_le.2 ⟨∑ s ∈ Finset.range (R i).n, |N s|, ?_⟩ :
        Bornology.IsBounded (range fun l : ℕ => (f (R i).c)^[l] (c.ch j 0 y)))
      rintro _ ⟨l, rfl⟩
      have hs : l % (R i).n < (R i).n := Nat.mod_lt _ (H.n_pos i)
      have e : (f (R i).c)^[l] (c.ch j 0 y) = (f (R i).c)^[l % (R i).n] ((R i).F^[l / (R i).n]
          (c.ch j 0 y)) := by
        rw [Root.F_iter, ← Function.iterate_add_apply, Nat.mod_add_div]
      dsimp only
      rw [e]
      exact ((hN _ _ (h1 _)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun s => |N s|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2
            hs))
    have hTp : IsPreconnected T := (convex_ball p _).isPreconnected.image _ hchc.continuousOn
    have hTi : T ⊆ interior (Kf (R i).c) := interior_maximal hTK hTo
    refine comp_mem_eq hTp hTi ⟨p, mem_ball_self (by norm_num), rfl⟩ ?_ ⟨x, by rwa [mem_ball,
        dist_eq_norm], rfl⟩
    -- the center
    rw [hpz, ← Root.F_z]
    have h3 : (R i).z m' ∈ (R i).D m' := mem_connectedComponentIn (hz m')
    have h4 : MapsTo (R i).F ((R i).D m') ((R i).D m') := fun y hy => (hFD m' hm')
        ▸ mem_image_of_mem _ hy
    exact h4.iterate j h3
  constructor
  · intro hx
    exact key 0 (Or.inl rfl) m hm (by rw [Est.ch_zero, H.u_eq]) x (by simpa using hx)
  · intro hx
    refine key 1 (Or.inr rfl) _ (Nat.mod_lt _ (H.n_pos i)) ?_ x hx
    rw [← H.uh_eq, hc]; simp [Comp.ch, Comp.e]

/-- The step `ϱ_j → 1` in the proof of Lemma 18.1(c): the maximum principle on `|jv| ≤ 1`. -/
theorem rho {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) : ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (R i).k → ∀ j : ℕ,
    j₀ ≤ j →
    (S i ((R i).n - (R i).h)).e j 0 ≠ 0 ∧ (S i 0).e j 0 ≠ 0 ∧
    ‖(S i ((R i).n - (R i).h)).e j 0 / (S i 0).e j 0 - 1‖ ≤ 10 * δ := by
  have hpi := Real.pi_gt_three
  -- the circle `|a| = 1` in the logarithmic coordinate
  set K : Set ℂ := (fun t : ℝ => (t : ℂ) * I) '' Icc (-π) π with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKs : K ⊆ cover := by
    rintro _ ⟨t, -, rfl⟩
    change ((t : ℂ) * I).re < Real.log (2 * π)
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]
    exact Real.log_pos (by linarith)
  obtain ⟨k₁, J₁, h1⟩ := e_div_d0 H.passage hKc hKs one_pos le_rfl hδ
  obtain ⟨k₂, η, hη, h2⟩ := H.passage.prop_15_5b δ hδ
  obtain ⟨k₃, J₃, h3⟩ := H.passage.lemma_16_4 1 one_pos (by linarith)
  have hr := H.passage.r_pos
  obtain ⟨J₄, hJ₄⟩ := exists_nat_gt (max (1 / η) (1 / r))
  refine ⟨max k₁ (max k₂ k₃), max 1 (max J₁ (max J₃ J₄)), fun i hi j hj => ?_⟩
  simp only [max_le_iff] at hi hj
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨hj1, hjJ1, hjJ3, hjJ4⟩ := hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj0.ne'
  have hj4 : max (1 / η) (1 / r) < j := hJ₄.trans_le (by exact_mod_cast hjJ4)
  have hjη : 1 / (j : ℝ) < η := by
    rw [one_div_lt hj0 hη]; exact (le_max_left _ _).trans_lt hj4
  have hjr : 1 / (j : ℝ) < r := by
    rw [one_div_lt hj0 hr]; exact (le_max_right _ _).trans_lt hj4
  have hh := H.h_pos i
  have hhn := H.h_lt i
  have hnh : (R i).n - (R i).h < (R i).n := by omega
  set p0 : {p : ι × ℕ // p.2 < (R p.1).n} := ⟨(i, 0), H.n_pos i⟩
  set p1 : {p : ι × ℕ // p.2 < (R p.1).n} := ⟨(i, (R i).n - (R i).h), hnh⟩
  set c0 := S i 0
  set c1 := S i ((R i).n - (R i).h)
  have hk0 : k₁ ≤ c0.k ∧ k₂ ≤ c0.k ∧ k₃ ≤ c0.k := by rw [H.k_eq]; exact ⟨hi1, hi2, hi3⟩
  have hk1 : k₁ ≤ c1.k ∧ k₂ ≤ c1.k ∧ k₃ ≤ c1.k := by rw [H.k_eq]; exact ⟨hi1, hi2, hi3⟩
  have hv : ∀ v ∈ closedBall (0 : ℂ) (1 / j), ‖(j : ℂ) * v‖ ≤ 2 * π - 1 := fun v hv => by
    rw [mem_closedBall_zero_iff, le_div_iff₀ hj0] at hv
    rw [norm_mul, Complex.norm_natCast]; linarith
  have he0 : ∀ v ∈ closedBall (0 : ℂ) (1 / j), c0.e j v ≠ 0 := fun v h => h3 p0 hk0.2.2 j hjJ3 v
      (hv v h)
  have he1 : ∀ v ∈ closedBall (0 : ℂ) (1 / j), c1.e j v ≠ 0 := fun v h => h3 p1 hk1.2.2 j hjJ3 v
      (hv v h)
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / j) := mem_closedBall_self (by positivity)
  refine ⟨he1 0 h00, he0 0 h00, ?_⟩
  have hsub : closedBall (0 : ℂ) (1 / j) ⊆ ball 0 r := closedBall_subset_ball hjr
  have hd : DifferentiableOn ℂ (fun v => c1.e j v / c0.e j v - 1) (closedBall 0 (1 / j)) :=
      fun v hv =>
    (((e_an H.passage p1 j v (hsub hv)).div (e_an H.passage p0 j v (hsub hv)) (he0 v hv)).sub
      analyticAt_const).differentiableAt.differentiableWithinAt
  have hj1' : (1 / (j : ℝ)) ≠ 0 := by positivity
  refine norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (1 / j)) (f :=
      fun v => c1.e j v / c0.e j v - 1)
    isBounded_ball ?_ ?_ (by rw [closure_ball _ hj1']; exact h00)
  · exact (hd.mono (by rw [closure_ball _ hj1'])).diffContOnCl
  · intro v hv
    rw [frontier_ball _ hj1', mem_sphere_zero_iff_norm] at hv
    have hv0 : v ≠ 0 := by rw [← norm_pos_iff, hv]; positivity
    set s := Complex.log v with hs
    have hexp : exp s = v := Complex.exp_log hv0
    have hsK : s + Real.log j ∈ K := by
      have h4 : s + Real.log j = Complex.log (j * v) := by rw [hs]; exact log_natMul hj1 hv0
      rw [h4]
      have h5 : (Complex.log (j * v)).re = 0 := by
        rw [Complex.log_re, norm_mul, Complex.norm_natCast, hv, mul_one_div_cancel hj0.ne',
            Real.log_one]
      refine ⟨(Complex.log (j * v)).im, ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩,
          ?_⟩
      apply Complex.ext <;> simp [h5]
    have a0 := (h1 p0 hk0.1 j hjJ1 s hsK j (by simp) le_rfl).1
    have a1 := (h1 p1 hk1.1 j hjJ1 s hsK j (by simp) le_rfl).1
    have a2 := h2 p1 hk1.2.1 s (by rw [hexp, hv]; exact hjη.le)
    change ‖c0.e j (exp s) / c0.d0 s - 1‖ ≤ δ at a0
    change ‖c1.e j (exp s) / c1.d0 s - 1‖ ≤ δ at a1
    change ‖c1.dh s / c1.d0 s - 1‖ ≤ δ at a2
    have hdh : c1.dh s = c0.d0 s := by rw [Comp.dh, Comp.d0, (H.w_link i s).1, (H.w_link i s).2]
    rw [hdh] at a2
    have hlt : ‖exp s‖ < r := by rw [hexp, hv]; exact hjr
    have d0 : c0.d0 s ≠ 0 := H.passage.d0_ne p0 s hlt
    have d1 : c1.d0 s ≠ 0 := H.passage.d0_ne p1 s hlt
    rw [hexp] at a0 a1
    have e0 := he0 v (by rw [mem_closedBall_zero_iff, hv])
    set A := c1.e j v / c1.d0 s
    set B := c0.d0 s / c1.d0 s
    set C := c0.e j v / c0.d0 s
    have hBC : c1.e j v / c0.e j v = A / (B * C) := by simp only [A, B, C]; field_simp
    have hB1 : ‖B * C - 1‖ ≤ 3 * δ := by
      have : B * C - 1 = (B - 1) * (C - 1) + (B - 1) + (C - 1) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have h6 := norm_add_le ((B - 1) * (C - 1)) (B - 1)
      rw [norm_mul] at h6
      have h7 : ‖B - 1‖ * ‖C - 1‖ ≤ δ * 1 := mul_le_mul a2 (a0.trans (by linarith))
          (norm_nonneg _) hδ.le
      linarith
    have hB2 : 7 / 10 ≤ ‖B * C‖ := by
      have := norm_sub_le (B * C) (B * C - 1)
      rw [sub_sub_cancel, norm_one] at this; linarith
    have hBC0 : B * C ≠ 0 := by rw [← norm_pos_iff]; linarith
    rw [hBC, div_sub_one hBC0, norm_div, div_le_iff₀ (by linarith)]
    have : A - B * C = (A - 1) - (B * C - 1) := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    nlinarith

/-- **Lemma 18.1(b), (c)**, with cutoffs that do not depend on the component. -/
theorem lemma_18_1bc : ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (R i).k → ∀ j : ℕ, j₀ ≤ j →
    (∀ m < (R i).n, ∀ x : ℂ, (‖x‖ < 1 / 100 → (S i m).ch j 0 x ∈ (R i).D m) ∧
      (‖x - 1‖ < 1 / 100 → (S i m).ch j 0 x ∈ (R i).D ((m + (R i).h) % (R i).n))) ∧
    ∀ x : ℂ, ‖x + 1‖ < 1 / 200 → (S i 0).ch j 0 x ∈ (R i).D ((R i).n - (R i).h) := by
  obtain ⟨C, j₁, k₁, -, -, h1⟩ := H.base
  obtain ⟨k₂, j₂, h2⟩ := H.rho (δ := 1 / 5000) (by norm_num) (by norm_num)
  refine ⟨max k₁ k₂, max j₁ j₂, fun i hi j hj => ?_⟩
  simp only [max_le_iff] at hi hj
  have hb := h1 i hi.1
  refine ⟨fun m hm x => H.disks hm (hb m hm) hj.1, fun x hx => ?_⟩
  have hh := H.h_pos i
  have hhn := H.h_lt i
  have hm : (R i).n - (R i).h < (R i).n := by omega
  obtain ⟨e1, e0, h3⟩ := h2 i hi.2 j hj.2
  set c0 := S i 0
  set c1 := S i ((R i).n - (R i).h) with hc1
  set ϱ := c1.e j 0 / c0.e j 0 with hϱ
  -- `u_j` is the second visit of the chart in the phase `n - h`
  have hu : c1.uh j 0 = c0.u j 0 := by
    rw [H.uh_eq, H.u_eq, Nat.sub_add_cancel hhn.le, Nat.mod_self]
  have hx' : c0.ch j 0 x = c1.ch j 0 ((x + ϱ) / ϱ) := by
    have h4 : c0.u j 0 = c1.u j 0 + c1.e j 0 := by rw [← hu, Comp.e]; ring
    rw [Comp.ch, Comp.ch, h4, hϱ]; field_simp; ring
  have hϱ1 : 499 / 500 ≤ ‖ϱ‖ := by
    have := norm_sub_le ϱ (ϱ - 1)
    rw [sub_sub_cancel, norm_one] at this; linarith
  rw [hx']
  refine (H.disks hm (hb _ hm) hj.1).1 ?_
  rw [norm_div, div_lt_iff₀ (by linarith)]
  have : x + ϱ = (x + 1) + (ϱ - 1) := by ring
  rw [this]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

end RootHyp

/-! ## The orbit of `g(ζ) = ζ - 1/ζ` -/

/-- `g(ζ) = ζ - 1/ζ`. -/
noncomputable def gm (ζ : ℂ) : ℂ := ζ - 1 / ζ

lemma gm_im (ζ : ℂ) : (gm ζ).im = ζ.im * (1 + 1 / normSq ζ) := by
  rw [gm, sub_im, one_div, inv_im]; ring

lemma ne_zero_of_Hp {ζ : ℂ} (h : ζ ∈ Hp) : ζ ≠ 0 := by
  rintro rfl; simp [Hp] at h

lemma gm_mem {ζ : ℂ} (h : ζ ∈ Hp) : gm ζ ∈ Hp ∧ ζ.im ≤ (gm ζ).im := by
  have h0 : 0 < ζ.im := h
  have h1 : 0 < normSq ζ := normSq_pos.2 (ne_zero_of_Hp h)
  have h2 : 0 < 1 / normSq ζ := by positivity
  have h3 : ζ.im ≤ (gm ζ).im := by rw [gm_im]; nlinarith
  exact ⟨h0.trans_le h3, h3⟩

private lemma distance_imaginary_le_of_square_bound {z : ℂ} {y R : ℝ}
    (hy : 0 < y) (hz : 0 < z.im) (hR : ‖z ^ 2 + (y : ℂ) ^ 2‖ ≤ R) :
    ‖z - y * I‖ ≤ R / y := by
  have e : z ^ 2 + (y : ℂ) ^ 2 = (z - y * I) * (z + y * I) := by
    linear_combination (y : ℂ) ^ 2 * I_sq
  have h5 : y ≤ ‖z + y * I‖ :=
    by
    have h6 : (z + y * I).im = (z).im + y := by simp
    have h7 := (le_abs_self _).trans (abs_im_le_norm (z + y * I))
    rw [h6] at h7
    have : 0 < (z).im := hz
    linarith
  rw [le_div_iff₀ hy]
  calc
    _ ≤ ‖z - y * I‖ * ‖z + y * I‖ := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
    _ = ‖z ^ 2 + (y : ℂ) ^ 2‖ := by rw [e, norm_mul]
    _ ≤ _ := hR

private lemma square_norm_lower_of_orbit_growth {s : ℕ → ℂ} {N : ℕ → ℝ} {Cb M K b : ℝ}
    (hK0 : 0 < K) (hCb : Cb = M + K * (|b| + Real.log 2))
    (grow : ∀ j : ℕ, -(s j ^ 2).re + K * N j + 1 ≤ -(s (j + 1) ^ 2).re + K * N (j + 1))
    (h2 : ∀ j, N j ≤ Real.log 2) (h3 : -|b| ≤ N 0) (h5 : (s 0 ^ 2).re ≤ M) :
    ∀ j : ℕ, (j : ℝ) - Cb ≤ ‖s j ^ 2‖ := fun j => by
  have h1 : ∀ j : ℕ, -(s 0 ^ 2).re + K * N 0 + j ≤ -(s j ^ 2).re + K * N j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => have := grow j; push_cast; linarith
  have h4 : -(s j ^ 2).re ≤ ‖s j ^ 2‖ := by
    have := abs_re_le_norm (s j ^ 2)
    have := neg_abs_le (s j ^ 2).re; linarith
  have h6 := h1 j
  have h7 := mul_le_mul_of_nonneg_left (h2 j) hK0.le
  have h8 := mul_le_mul_of_nonneg_left h3 hK0.le
  have h9 : Cb = M + K * |b| + K * Real.log 2 := by rw [hCb]; ring
  rw [h9]; linarith

/--
The estimate of the orbits of `g` in the proof of Proposition 18.2(a): the orbit of a point within
the hyperbolic
distance `b` of `i` satisfies `|ζ_j - i y_j| ≤ W/y_j` with `i y_j = g^j(i)` and `y_j² ≥ 1 + 2j`.
-/
theorem g_orbit (b : ℝ) : ∃ W : ℝ, 0 < W ∧ ∀ ζ : ℍ, dist ζ UpperHalfPlane.I ≤ b → ∀ j : ℕ,
              gm^[j] ζ ∈ Hp ∧
                ∃ y : ℝ,
                  0 < y ∧
                    gm^[j] I = y * I ∧
                      1 + 2 * (j : ℝ) ≤ y ^ 2 ∧ ‖gm^[j] ζ - y * I‖ ≤ W / y :=
  by
  set m := Real.exp (-b) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := 1 / m ^ 2 / Real.log 2 with hK
  have hK0 : 0 < K := by positivity
  set M := (Real.exp b + 1) * (Real.exp b + 2) with hM
  have hM0 : 0 < M := by positivity
  set Cb := M + K * (|b| + Real.log 2) with hCb
  have hCb0 : 0 < Cb := by positivity
  set κ := min (m ^ 2 / (2 * (Cb + 1))) (1 / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set D := 1 / κ with hD
  have hD0 : 0 < D := by positivity
  refine ⟨M * Real.exp (2 * D), by positivity, fun ζ hζ => ?_⟩
  set s : ℕ → ℂ := fun j => gm^[j] ζ with hs
  have ssucc : ∀ j, s (j + 1) = gm (s j) := fun j =>
    Function.iterate_succ_apply' _ _
      _
        -- the start
  have i0 : m ≤ (ζ : ℂ).im :=
    by
    have h1 := UpperHalfPlane.im_div_exp_dist_le UpperHalfPlane.I ζ
    rw [dist_comm, UpperHalfPlane.I_im, one_div, ← Real.exp_neg] at h1
    exact (Real.exp_le_exp.2 (by linarith)).trans h1
  have hd : ‖(ζ : ℂ) - I‖ ≤ Real.exp b + 1 :=
    by
    have h1 := UpperHalfPlane.dist_coe_le ζ UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul, UpperHalfPlane.coe_I, dist_eq_norm] at h1
    have := Real.exp_le_exp.2 hζ; linarith
  have hw0 : ‖(ζ : ℂ) ^ 2 + 1‖ ≤ M :=
    by
    have e : (ζ : ℂ) ^ 2 + 1 = (ζ - I) * ((ζ - I) + 2 * I) := by linear_combination I_sq
    rw [e, norm_mul]
    refine mul_le_mul hd ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    have h1 := UpperHalfPlane.dist_coe_le ζ UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul, UpperHalfPlane.coe_I, dist_eq_norm] at h1
    have h2 := Real.exp_le_exp.2 hζ
    have : ‖(2 * I : ℂ)‖ = 2 := by simp
    rw [this];
    linarith
      -- the imaginary parts
  have him : ∀ j, s j ∈ Hp ∧ m ≤ (s j).im := fun j => by
    induction j with
    | zero => exact ⟨coe_mem ζ, i0⟩
    | succ j ih => rw [ssucc]; exact ⟨(gm_mem ih.1).1, ih.2.trans (gm_mem ih.1).2⟩
  have hsq : ∀ j, m ^ 2 ≤ ‖s j ^ 2‖ := fun j =>
    by
    rw [norm_pow]
    exact
      pow_le_pow_left₀ hm0.le ((him j).2.trans ((le_abs_self _).trans (abs_im_le_norm _))) 2
  have hsq' : ∀ j, s (j + 1) ^ 2 = s j ^ 2 - 2 + 1 / s j ^ 2 := fun j =>
    by
    have := ne_zero_of_Hp (him j).1
    rw [ssucc, gm]; field_simp;
    ring
      -- `-Re s_j` grows
  set N : ℕ → ℝ := fun j => min (Real.log (s j).im) (Real.log 2) with hN
  have grow : ∀ j, -(s j ^ 2).re + K * N j + 1 ≤ -(s (j + 1) ^ 2).re + K * N (j + 1) :=
    fun j => by
    have h0 := ne_zero_of_Hp (him j).1
    have hpos : 0 < (s j).im := (him j).1
    have hnorm : 0 < ‖s j ^ 2‖ := by rw [norm_pow]; positivity
    have h1 : -(s (j + 1) ^ 2).re = -(s j ^ 2).re + 2 - (1 / s j ^ 2).re := by
      rw [hsq']; simp; ring
    have h2 : (1 / s j ^ 2).re ≤ 1 / ‖s j ^ 2‖ := by
      refine (re_le_norm _).trans (le_of_eq ?_); rw [norm_div, norm_one]
    have him' := (gm_mem (him j).1).2
    rw [← ssucc] at him'
    have hNm : N j ≤ N (j + 1) := min_le_min_right _ (Real.log_le_log hpos him')
    rw [h1]
    by_cases h3 : 1 ≤ ‖s j‖
    · have h4 : 1 / ‖s j ^ 2‖ ≤ 1 := by
        rw [div_le_one hnorm, norm_pow]
        exact one_le_pow₀ h3
      have h5 := mul_le_mul_of_nonneg_left hNm hK0.le
      linarith
    · push Not at h3
      have h4 : 1 / ‖s j ^ 2‖ ≤ 1 / m ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (hsq j)
      have h5 : (s j).im < 1 := ((le_abs_self _).trans (abs_im_le_norm _)).trans_lt h3
      have h6 : 2 * (s j).im ≤ (s (j + 1)).im :=
        by
        rw [ssucc, gm_im]
        have h7 : normSq (s j) ≤ 1 := by
          rw [normSq_eq_norm_sq]
          exact pow_le_one₀ (norm_nonneg _) h3.le
        have h8 : 1 ≤ 1 / normSq (s j) := by rw [le_div_iff₀ (normSq_pos.2 h0)]; linarith
        nlinarith
      have h7 : N j + Real.log 2 ≤ N (j + 1) :=
        by
        have h8 : N j = Real.log (s j).im :=
          min_eq_left (Real.log_le_log hpos (by linarith))
        rw [h8]
        refine le_min ?_ ?_
        · rw [← Real.log_mul hpos.ne' two_ne_zero]
          exact Real.log_le_log (by positivity) (by linarith)
        · have := Real.log_nonpos hpos.le h5.le; linarith
      have h8 : K * Real.log 2 = 1 / m ^ 2 := by rw [hK]; field_simp
      have h9 := mul_le_mul_of_nonneg_left h7 hK0.le
      rw [mul_add] at h9
      linarith
  have hN0 : -|b| ≤ N 0 := by
    refine le_min ?_ (by linarith [abs_nonneg b])
    have h4 := Real.log_le_log hm0 i0
    rw [hm, Real.log_exp] at h4
    exact (neg_le_neg (le_abs_self b)).trans h4
  have hM_init : (s 0 ^ 2).re ≤ M := by
    have h6 : (s 0 ^ 2).re = ((ζ : ℂ) ^ 2 + 1).re - 1 := by simp [hs]
    rw [h6]
    have := re_le_norm ((ζ : ℂ) ^ 2 + 1)
    linarith
  have low := square_norm_lower_of_orbit_growth hK0 hCb grow (fun _ => min_le_right _ _) hN0 hM_init
  have low' : ∀ j : ℕ, κ * (j + 1) ≤ ‖s j ^ 2‖ := fun j =>
    by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rcases le_total ((j : ℝ) + 1) (2 * (Cb + 1)) with h | h
    · refine le_trans ?_ (hsq j)
      calc
        κ * (j + 1) ≤ m ^ 2 / (2 * (Cb + 1)) * (2 * (Cb + 1)) :=
          mul_le_mul (min_le_left _ _) h (by positivity) (by positivity)
        _ = _ := by field_simp
    · refine le_trans ?_ (low j)
      have : κ * (j + 1) ≤ 1 / 2 * (j + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      linarith
  -- the orbit of `i`, and the comparison
  have main : ∀ j : ℕ, ∃ y : ℝ, 0 < y ∧ gm^[j] I = y * I ∧ 1 + 2 * (j : ℝ) ≤ y ^ 2 ∧
              ‖s j ^ 2 + y ^ 2‖ ≤ M * Real.exp (2 * D - 2 * D / (j + 1)) :=
    by
    intro j
    induction j with
    | zero =>
      refine ⟨1, one_pos, by simp, by simp, ?_⟩
      simpa [hs] using hw0
    | succ j ih =>
      obtain ⟨y, h1, h2, h3, h4⟩ := ih
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hy : (y : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
      have hsj := ne_zero_of_Hp (him j).1
      have h5 : (y + 1 / y) ^ 2 = y ^ 2 + 2 + 1 / y ^ 2 := by field_simp; ring
      refine ⟨y + 1 / y, by positivity, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h2, gm]
        push_cast; field_simp; ring_nf; simp; ring
      · rw [h5]; push_cast; have : 0 < 1 / y ^ 2 := by positivity
        linarith
      · have e :
          s (j + 1) ^ 2 + ((y + 1 / y : ℝ) : ℂ) ^ 2 =
            (s j ^ 2 + y ^ 2) * (1 + 1 / (s j ^ 2 * y ^ 2)) :=
          by rw [hsq']; push_cast; field_simp; ring
        have h6 : ‖(1 + 1 / (s j ^ 2 * y ^ 2) : ℂ)‖ ≤ 1 + D / ((j : ℝ) + 1) ^ 2 :=
          by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_div, norm_one, norm_mul]
          have h7 : ‖((y : ℂ)) ^ 2‖ = y ^ 2 := by
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h1.le]
          rw [h7]
          have h8 : κ * ((j : ℝ) + 1) ^ 2 ≤ ‖s j ^ 2‖ * y ^ 2 := by
            calc
              κ * ((j : ℝ) + 1) ^ 2 = (κ * (j + 1)) * (j + 1) := by ring
              _ ≤ _ := mul_le_mul (low' j) (by linarith) (by positivity) (norm_nonneg _)
          have h9 : D / ((j : ℝ) + 1) ^ 2 = 1 / (κ * ((j : ℝ) + 1) ^ 2) := by
            rw [hD]
            field_simp
          rw [h9]
          have := one_div_le_one_div_of_le (by positivity) h8
          linarith
        rw [e, norm_mul]
        have h7 :
          1 + D / ((j : ℝ) + 1) ^ 2 ≤
            Real.exp (2 * D / (j + 1) - 2 * D / ((j + 1 : ℕ) + 1)) :=
          by
          refine le_trans ?_ (Real.exp_le_exp.2 (?_ : D / ((j : ℝ) + 1) ^ 2 ≤ _))
          · have := Real.add_one_le_exp (D / ((j : ℝ) + 1) ^ 2); linarith
          · have e2 :
              2 * D / ((j : ℝ) + 1) - 2 * D / ((j + 1 : ℕ) + 1) =
                2 * D / ((j + 1) * (j + 2)) :=
              by push_cast; field_simp; ring
            rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
            have : ((j : ℝ) + 1) * (j + 2) ≤ 2 * (j + 1) ^ 2 := by nlinarith
            nlinarith
        calc
          _ ≤
              (M * Real.exp (2 * D - 2 * D / (j + 1))) *
                Real.exp (2 * D / (j + 1) - 2 * D / ((j + 1 : ℕ) + 1)) :=
            mul_le_mul h4 (h6.trans h7) (norm_nonneg _) (by positivity)
          _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  intro j
  obtain ⟨y, h1, h2, h3, h4⟩ := main j
  refine ⟨(him j).1, y, h1, h2, h3, ?_⟩
  apply distance_imaginary_le_of_square_bound h1 (him j).1
  refine h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0.le)
  have : 0 ≤ 2 * D / ((j : ℝ) + 1) := by positivity
  linarith

/-- Koebe's quarter and growth theorems on the disk of radius `ρ`. -/
lemma koebe_disk {f : ℂ → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (ball a ρ))
    (hi : InjOn f (ball a ρ)) : ball (f a) (ρ * ‖deriv f a‖ / 4) ⊆ f '' ball a ρ ∧
      ∀ t : ℝ, t < 1 → ∀ w, ‖w - a‖ ≤ t * ρ → ‖f w - f a‖ ≤ ρ * ‖deriv f a‖ * t / (1 - t) ^ 2 := by
  refine ⟨koebe.quarter hρ hd hi, fun t ht w hw => ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set q : ℂ → ℂ := fun z => f (a + ρ * z) with hq
  have h1 : DifferentiableOn ℂ q (ball 0 1) := Chart.scale_diff hρ hd
  have h2 : InjOn q (ball 0 1) := Chart.scale_inj hρ hi
  have h3 : deriv q 0 = ρ * deriv f a := by
    have := Chart.scale_deriv hρ hd (mem_ball_self (x := (0 : ℂ)) one_pos)
    simpa using this
  set z := (w - a) / ρ with hz
  have hzn : ‖z‖ ≤ t := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]; exact hw
  have h6 := Koebe.growth h1 h2 (hzn.trans_lt ht)
  have e1 : q z = f w := by simp only [hq, hz]; congr 1; field_simp; ring
  have e2 : q 0 = f a := by simp [hq]
  rw [e1, e2, h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h6
  refine h6.trans ?_
  have h7 : 0 < 1 - t := by linarith
  have h8 : 1 - t ≤ 1 - ‖z‖ := by linarith
  have h9 : 0 ≤ t := (norm_nonneg z).trans hzn
  gcongr

/-- A sequence with steps `C/j²` converges with the error `2C/j`. -/
lemma tail_sum {a : ℕ → ℂ} {C : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hC : 0 ≤ C)
    (h : ∀ j, J ≤ j → ‖a (j + 1) - a j‖ ≤ C / j ^ 2) :
    (∀ j, J ≤ j → ∀ m, ‖a (j + m) - a j‖ ≤ 2 * C / j) ∧
      ∃ L, Tendsto a atTop (𝓝 L) ∧ ∀ j, J ≤ j → ‖L - a j‖ ≤ 2 * C / j :=
  by
  have key : ∀ j, J ≤ j → ∀ m : ℕ, ‖a (j + m) - a j‖ ≤ 2 * C / j - 2 * C / (j + m) :=
    by
    intro j hj m
    have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hJ.trans hj
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := h (j + m) (by omega)
      have hx : (1 : ℝ) ≤ j + m :=
        by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have e : a (j + (m + 1)) - a j = (a (j + m + 1) - a (j + m)) + (a (j + m) - a j) := by
        rw [← add_assoc]; ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add h1 ih).trans ?_)
      push_cast
      rw [← add_assoc]
      set x : ℝ := j + m
      have h2 : C / x ^ 2 ≤ 2 * C / x - 2 * C / (x + 1) :=
        by
        have e2 : 2 * C / x - 2 * C / (x + 1) = C * (2 / (x * (x + 1))) := by field_simp; ring
        rw [e2, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  have key' : ∀ j, J ≤ j → ∀ m : ℕ, ‖a (j + m) - a j‖ ≤ 2 * C / j := fun j hj m =>
    (key j hj m).trans (sub_le_self _ (by positivity))
  refine ⟨key', ?_⟩
  have hcs : CauchySeq a :=
    by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨max J N, fun m hm => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h0 : (0 : ℝ) < (max J N : ℕ) := by exact_mod_cast (le_max_left J N).trans' hJ
    rw [dist_eq_norm]
    refine (key' _ (le_max_left _ _) d).trans_lt ?_
    have h1 : (N : ℝ) ≤ (max J N : ℕ) := by exact_mod_cast le_max_right _ _
    rw [div_lt_iff₀ h0]; rw [div_lt_iff₀ hε] at hN; nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, hL, fun j hj => ?_⟩
  have h2 : Tendsto (fun m => a (j + m) - a j) atTop (𝓝 (L - a j)) :=
    by
    have := (tendsto_add_atTop_iff_nat j).2 hL
    exact (this.congr fun m => by rw [add_comm]).sub_const _
  exact le_of_tendsto h2.norm (Eventually.of_forall (key' j hj))

/--
The facts on one component that the rest of the section uses: the chart in phase 0 (`c`), the
constants of `Base`,
and the results of Lemma 18.1. `OC` is a second basin (`D_{n-h}`). -/
structure Loc (R : Root) (c : Comp) (C : ℝ) (j₀ : ℕ) : Prop where
  base : Base c C j₀
  one : 1 ≤ j₀
  F_eq : c.F 0 = R.F
  u_eq : ∀ j, c.u j 0 = R.F^[j] 0
  open_D : IsOpen (R.D 0)
  surj : R.F '' R.D 0 = R.D 0
  zero_mem : (0 : ℂ) ∈ R.D 0
  disk : ∀ j, j₀ ≤ j → ∀ x : ℂ, ‖x‖ < 1 / 100 → c.ch j 0 x ∈ R.D 0
  other :
    ∃ D' : Set ℂ,
      Disjoint (R.D 0) D' ∧
        MapsTo R.F D' D' ∧ ∀ j, j₀ ≤ j → ∀ x : ℂ, ‖x + 1‖ < 1 / 200 → c.ch j 0 x ∈ D'
  conj : ∃ Φ, Conf Φ (R.D 0) ∧ Φ I = 0 ∧ ∀ ζ ∈ Hp, R.F (Φ ζ) = Φ (gm ζ)
  vertex :
    ∃ α : ℂ,
      TendstoLocallyUniformlyOn (fun j => R.F^[j]) (fun _ => α) atTop (R.D 0) ∧
        R.F α = α ∧
          Tendsto (fun j => c.u j 0) atTop (𝓝 α) ∧ Tendsto (fun j => c.e j 0) atTop (𝓝 0)

theorem RootHyp.loc {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ}
    (H : RootHyp R S r) :
    ∃ C : ℝ, ∃ j₀ k₀ : ℕ, ∀ i, k₀ ≤ (R i).k → Loc (R i) (S i 0) C j₀ :=
  by
  obtain ⟨C, j₁, k₁, hC, h2, h1⟩ := H.base
  obtain ⟨k₂, j₂, h3⟩ := H.lemma_18_1bc
  refine ⟨C, max 1 (max j₁ j₂), max k₁ k₂, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  have hB := h1 i hi.1 0 (H.n_pos i)
  have h3 := h3 i hi.2
  have hh := H.h_pos i
  have hhn := H.h_lt i
  obtain ⟨hz, hdis, hFD, α, hα⟩ := lemma_18_1a (H.basins i) (H.n_pos i)
  have hz0 : (0 : ℂ) = (R i).z 0 := rfl
  have h0D : (0 : ℂ) ∈ (R i).D 0 := mem_connectedComponentIn (hz 0)
  have hm : (R i).n - (R i).h < (R i).n := by omega
  have hle : ∀ j, max 1 (max j₁ j₂) ≤ j → j₁ ≤ j ∧ j₂ ≤ j := fun j hj => by
    simp only [max_le_iff] at hj; exact ⟨hj.2.1, hj.2.2⟩
  have hu : ∀ j, (S i 0).u j 0 = (R i).F^[j] 0 := fun j => by
    rw [Comp.u, H.F_root, H.z0_root]; rfl
  refine
    ⟨⟨hC, h2.trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)),
        fun j hj => hB.est j (hle j hj).1, fun j hj => hB.inn j (hle j hj).1, fun j hj =>
        hB.out j (hle j hj).1, fun j hj => hB.shift j (hle j hj).1, fun j hj =>
        hB.contr j (hle j hj).1⟩,
      le_max_left _ _, H.F_root i 0, hu, isOpen_interior.connectedComponentIn,
      hFD 0 (H.n_pos i), h0D, fun j hj x hx => ((h3 j (hle j hj).2).1 0 (H.n_pos i) x).1 hx,
      ⟨(R i).D ((R i).n - (R i).h), hdis 0 (H.n_pos i) _ hm (by omega), fun x hx =>
        (hFD _ hm) ▸ mem_image_of_mem _ hx, fun j hj => (h3 j (hle j hj).2).2⟩,
      H.lemma_10_2b i, ⟨α 0, (hα 0 (H.n_pos i)).1, (hα 0 (H.n_pos i)).2.1, ?_, ?_⟩⟩
  · exact ((hα 0 (H.n_pos i)).1.tendsto_at h0D).congr fun j => (hu j).symm
  · have t1 := (hα 0 (H.n_pos i)).1.tendsto_at h0D
    have t2 := ((it_cont (R i).c (R i).h).tendsto _).comp t1
    rw [(hα 0 (H.n_pos i)).2.2] at t2
    have t3 := t2.sub t1
    rw [sub_self] at t3
    refine t3.congr fun j => ?_
    rw [Comp.e, H.u_eq, H.uh_eq, zero_add, Nat.mod_eq_of_lt hhn]
    have : (R i).F^[j] 0 = (R i).z (j * (R i).n + 0) := by rw [← Root.F_z]; rfl
    simp only [Function.comp, this]
    congr 1
    rw [Root.z, ← Function.iterate_add_apply, Root.z]; congr 1; ring

end MLC.Two

namespace MLC
open Two

/-- The attracting Fatou coordinate `ϕ(z) = lim A_j(F_*^j(z))` of Proposition 18.2(a). -/
noncomputable def Passage.Comp.phi (c : Passage.Comp) (z : ℂ) : ℂ :=
  limUnder atTop fun j => c.A j 0 ((c.F 0)^[j] z)

namespace Two
open MLC.Passage

lemma tanh_lt_iff {x y : ℝ} : Real.tanh x < Real.tanh y ↔ x < y := by
  have := Real.artanh_lt_artanh_iff (x := Real.tanh x) (y := Real.tanh y)
    ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩ ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩
  rw [Real.artanh_tanh, Real.artanh_tanh] at this
  exact this.symm

namespace Loc
variable {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀)
include L

lemma est {j : ℕ} (hj : j₀ ≤ j) : Est c j 0 (1 / 400) := L.base.est j hj
lemma he {j : ℕ} (hj : j₀ ≤ j) : c.e j 0 ≠ 0 := (L.est hj).he
lemma mapsD : MapsTo R.F (R.D 0) (R.D 0) := fun _ hx => L.surj ▸ mem_image_of_mem _ hx
omit L in
lemma v0 (j : ℕ) : ‖(j : ℂ) * 0‖ ≤ 2 * cw := by simp [cw_pos.le]

lemma orbit_conj {Φ : ℂ → ℂ} (hc : ∀ ζ ∈ Hp, R.F (Φ ζ) = Φ (gm ζ)) {ζ : ℂ} (hζ : ζ ∈ Hp) (j : ℕ) :
    gm^[j] ζ ∈ Hp ∧ R.F^[j] (Φ ζ) = Φ (gm^[j] ζ) := by
  have _ := L.one
  induction j with
  | zero => exact ⟨hζ, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2, hc _ ih.1]
    exact ⟨(gm_mem ih.1).1, rfl⟩

/-- Positions of the forward orbits of a hyperbolic ball about `0`. -/
lemma orbit_pos {Φ : ℂ → ℂ} (hΦ : Conf Φ (R.D 0)) (hI : Φ I = 0)
    (hc : ∀ ζ ∈ Hp, R.F (Φ ζ) = Φ (gm ζ)) {W : ℝ} (hW : 0 < W) {j : ℕ} (hj : j₀ ≤ j)
    (hWj : 2 * W ≤ 1 + 2 * (j : ℝ)) {ζ : ℂ} (hζ : ζ ∈ Hp) {y : ℝ} (hy : 0 < y)
    (hy1 : gm^[j] I = y * I) (hy2 : 1 + 2 * (j : ℝ) ≤ y ^ 2)
    (hyW : ‖gm^[j] ζ - y * I‖ ≤ W / y) :
    ∃ x, R.F^[j] (Φ ζ) = c.ch j 0 x ∧ ‖x‖ ≤ 8 * W / j :=
  by
  have hj0 := L.base.pos0 hj
  have he := norm_pos_iff.2 (L.he hj)
  obtain ⟨-, h1⟩ := L.orbit_conj hc hζ j
  have h2 := (L.orbit_conj hc I_mem j).2
  rw [hI, ← L.u_eq, hy1] at h2
  have hsub : ball ((y : ℂ) * I) y ⊆ Hp := fun w hw =>
    by
    rw [mem_ball, dist_eq_norm] at hw
    have h3 := (abs_im_le_norm (w - y * I)).trans_lt hw
    have h4 : (w - y * I).im = w.im - y := by simp
    rw [h4, abs_lt] at h3
    change 0 < w.im; linarith [h3.1]
  obtain ⟨k1, k2⟩ := koebe_disk hy (hΦ.diff.mono hsub) (hΦ.inj.mono hsub)
  rw [← h2] at k1 k2
  have k3 : y * ‖deriv Φ (y * I)‖ / 4 ≤ ‖c.e j 0‖ :=
    by
    by_contra hlt
    push Not at hlt
    obtain ⟨D', hD', -, hD2⟩ := L.other
    have h5 : c.ch j 0 (-1) ∈ D' := hD2 j hj _ (by norm_num)
    have h6 : c.ch j 0 (-1) ∈ R.D 0 :=
      by
      obtain ⟨w, hw, hw'⟩ :=
        k1 (show c.ch j 0 (-1) ∈ _ by rw [mem_ball, dist_eq_norm, Comp.ch]; simpa using hlt)
      rw [← hw']; exact hΦ.mem (hsub hw)
    exact disjoint_left.1 hD' h6 h5
  set t := W / (1 + 2 * (j : ℝ)) with ht
  have hp : 0 < 1 + 2 * (j : ℝ) := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hp]; linarith
  have k4 :=
    k2 t (by linarith) (gm^[j] ζ)
      (hyW.trans
        (by
          rw [div_le_iff₀ hy, ht]
          have : W / (1 + 2 * (j : ℝ)) * y * y = W * (y ^ 2 / (1 + 2 * j)) := by ring
          rw [this]
          have h3 : 1 ≤ y ^ 2 / (1 + 2 * (j : ℝ)) := by rwa [le_div_iff₀ hp, one_mul]
          nlinarith))
  rw [← h1] at k4
  refine ⟨(R.F^[j] (Φ ζ) - c.u j 0) / c.e j 0, ((L.est hj).ch_pos _).symm, ?_⟩
  rw [norm_div, div_le_iff₀ he]
  refine k4.trans ?_
  have h5 : 1 / 4 ≤ (1 - t) ^ 2 := by nlinarith
  have h6 : t ≤ W / (2 * j) := by rw [ht]; gcongr; linarith
  have hd : 0 ≤ y * ‖deriv Φ (y * I)‖ := by positivity
  have h7 : y * ‖deriv Φ (y * I)‖ ≤ 4 * ‖c.e j 0‖ := by linarith
  calc
    _ ≤ (4 * ‖c.e j 0‖) * t / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h7 ht0.le) (by norm_num) h5
    _ = 16 * ‖c.e j 0‖ * t := by ring
    _ ≤ 16 * ‖c.e j 0‖ * (W / (2 * j)) := by gcongr
    _ = _ := by field_simp; ring

lemma A_diffAt {j : ℕ} (hj : j₀ ≤ j) {x : ℂ} (hx : x ∈ Nn) :
    DifferentiableAt ℂ (c.A j 0) (c.ch j 0 x) :=
  by
  have h := L.est hj
  have h1 : c.A j 0 = fun P => c.Ax j 0 ((P - c.u j 0) / c.e j 0) := by
    funext P; rw [Comp.Ax, h.ch_pos]
  have h2 : DifferentiableAt ℂ (c.Ax j 0) ((c.ch j 0 x - c.u j 0) / c.e j 0) := by
    rw [h.pos_ch]; exact (h.Ax_deriv hx).differentiableAt
  generalize c.ch j 0 x = P at h2 ⊢
  rw [h1]
  generalize c.Ax j 0 = G at h2 ⊢
  generalize c.u j 0 = u at h2 ⊢
  generalize c.e j 0 = e at h2 ⊢
  exact DifferentiableAt.comp (g := G) (f := fun P => (P - u) / e) P h2 (by fun_prop)

omit L in
lemma F_diff : Differentiable ℂ R.F := it_diff _ _

end Loc

/--
**Proposition 18.2(a)**, uniform part: on the hyperbolic ball of radius `b` about `0` the limit
exists, uniformly,
and `|ϕ| ≤ Cb`. The position of `F_*^j(z)` at the turn `j` is at most `Cb/j`. The constants do not
depend on the
component. -/
theorem ball_18_2 (C : ℝ) (j₀ : ℕ) (b : ℝ) :
    ∃ Cb : ℝ,
      ∃ J : ℕ,
        0 < Cb ∧
          j₀ ≤ J ∧
            ∀ (R : Root) (c : Comp),
              Loc R c C j₀ →
                ∀ Φ,
                  Conf Φ (R.D 0) →
                    Φ I = 0 →
                      (∀ ζ ∈ Hp, R.F (Φ ζ) = Φ (gm ζ)) →
                        ∀ ζ : ℍ,
                          dist ζ UpperHalfPlane.I ≤ b →
                            (∀ j,
                                J ≤ j →
                                  ∃ x,
                                    R.F^[j] (Φ ζ) = c.ch j 0 x ∧
                                      ‖x‖ ≤ Cb / j ∧ ‖x‖ < 1 / 200) ∧
                              Tendsto (fun j => c.A j 0 (R.F^[j] (Φ ζ))) atTop
                                  (𝓝 (c.phi (Φ ζ))) ∧
                                (∀ j,
                                    J ≤ j →
                                      ‖c.phi (Φ ζ) - c.A j 0 (R.F^[j] (Φ ζ))‖ ≤ Cb / j) ∧
                                  ‖c.phi (Φ ζ)‖ ≤ Cb :=
  by
  obtain ⟨W, hW, h1⟩ := g_orbit b
  obtain ⟨J, hJ⟩ := exists_nat_gt (1600 * W)
  refine
    ⟨100 * W + 2 * |C|, max j₀ (J + 1), by positivity, le_max_left _ _,
      fun R c L Φ hΦ hI hc ζ hζ => ?_⟩
  have hC := L.base.C_pos
  rw [abs_of_pos hC]
  have p1 :
    ∀ j,
      max j₀ (J + 1) ≤ j →
        ∃ x, R.F^[j] (Φ ζ) = c.ch j 0 x ∧ ‖x‖ ≤ 8 * W / j ∧ ‖x‖ < 1 / 200 :=
    by
    intro j hj
    have hj1 : j₀ ≤ j := (le_max_left _ _).trans hj
    have hj2 : (J : ℝ) ≤ j := by
      exact_mod_cast (Nat.le_succ J).trans ((le_max_right _ _).trans hj)
    have hj0 := L.base.pos0 hj1
    obtain ⟨-, y, hy, a1, a2, a3⟩ := h1 ζ hζ j
    obtain ⟨x, h2, h3⟩ := L.orbit_pos hΦ hI hc hW hj1 (by linarith) (coe_mem ζ) hy a1 a2 a3
    refine ⟨x, h2, h3, h3.trans_lt ?_⟩
    rw [div_lt_iff₀ hj0]; linarith
  have p2 :
    ∀ j,
      max j₀ (J + 1) ≤ j →
        ‖c.A (j + 1) 0 (R.F^[j + 1] (Φ ζ)) - c.A j 0 (R.F^[j] (Φ ζ))‖ ≤ C / j ^ 2 :=
    by
    intro j hj
    obtain ⟨x, h2, -, h4⟩ := p1 j hj
    have := L.base.inn j ((le_max_left _ _).trans hj) x (by rwa [mem_ball_zero_iff])
    rwa [L.F_eq, Comp.Ax, ← h2, ← Function.iterate_succ_apply' (f := R.F)] at this
  obtain ⟨-, l, hl, hl2⟩ :=
    tail_sum (a := fun j => c.A j 0 (R.F^[j] (Φ ζ)))
      ((Nat.le_add_left 1 J).trans (le_max_right _ _)) hC.le p2
  have hphi : c.phi (Φ ζ) = l := by rw [Comp.phi, L.F_eq]; exact hl.limUnder_eq
  rw [hphi]
  have hbd : ∀ j, max j₀ (J + 1) ≤ j → ‖c.A j 0 (R.F^[j] (Φ ζ))‖ ≤ 100 * W :=
    by
    intro j hj
    obtain ⟨x, h2, h3, h4⟩ := p1 j hj
    have hj1 : j₀ ≤ j := (le_max_left _ _).trans hj
    have hj0 := L.base.pos0 hj1
    have :=
      ((L.est hj1).Ax_lips hj0 (Loc.v0 j) (x := x) (y := 0)
          (by rw [mem_ball_zero_iff]; linarith) (mem_ball_self (by norm_num))).2
    rw [Est.Ax_zero, sub_zero, sub_zero, Comp.Ax, ← h2] at this
    refine this.trans ?_
    calc
      _ ≤ 3 * π * j * (8 * W / j) := by gcongr
      _ = 24 * π * W := by field_simp; ring
      _ ≤ _ := by nlinarith [Real.pi_lt_d2]
  refine ⟨fun j hj => ?_, hl, fun j hj => ?_, ?_⟩
  · obtain ⟨x, h2, h3, h4⟩ := p1 j hj
    exact ⟨x, h2, h3.trans (by gcongr; linarith), h4⟩
  · exact (hl2 j hj).trans (by gcongr; linarith)
  · refine (le_of_tendsto hl.norm (eventually_atTop.2 ⟨_, hbd⟩)).trans (by linarith)

namespace Loc
variable {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀)
include L

/-- **Proposition 18.2(a)**: the limit exists on `D₀`, locally uniformly, `ϕ` is holomorphic, `ϕ ∘
F_* = ϕ + 1` and
`ϕ(0) = 0`, so `ϕ(u_j) = j`. (The bound on the hyperbolic balls is `ball_18_2`.) -/
theorem prop_18_2a :
    (∀ z ∈ R.D 0, Tendsto (fun j => c.A j 0 (R.F^[j] z)) atTop (𝓝 (c.phi z))) ∧
    TendstoLocallyUniformlyOn (fun j z => c.A j 0 (R.F^[j] z)) c.phi atTop (R.D 0) ∧
    DifferentiableOn ℂ c.phi (R.D 0) ∧ (∀ z ∈ R.D 0, c.phi (R.F z) = c.phi z + 1) ∧ c.phi 0 = 0 ∧
    ∀ j, c.phi (R.F^[j] 0) = j := by
  obtain ⟨Φ, hΦ, hI, hc⟩ := L.conj
  -- a ball about `0` around every point
  have cover : ∀ z ∈ R.D 0, ∃ Cb : ℝ, ∃ J : ℕ, ∃ U : Set ℂ, j₀ ≤ J ∧ IsOpen U ∧ U ⊆ R.D 0 ∧ z ∈ U
      ∧ ∀ w ∈ U,
      (∀ j, J ≤ j → ∃ x, R.F^[j] w = c.ch j 0 x ∧ ‖x‖ < 1 / 200) ∧
      Tendsto (fun j => c.A j 0 (R.F^[j] w)) atTop (𝓝 (c.phi w)) ∧
      ∀ j, J ≤ j → ‖c.phi w - c.A j 0 (R.F^[j] w)‖ ≤ Cb / j := by
    intro z hz
    set ζ : ℍ := ⟨Conf.inv Φ z, hΦ.inv_mem hz⟩
    obtain ⟨Cb, J, hCb, hJ, h⟩ := ball_18_2 C j₀ (dist ζ UpperHalfPlane.I + 1)
    set T : Set ℂ := {w ∈ Hp | ‖chi w‖ < Real.tanh ((dist ζ UpperHalfPlane.I + 1) / 2)} with hT
    have hTo : IsOpen T := by
      have := chi_diff.continuousOn.isOpen_inter_preimage isOpen_Hp
        (isOpen_ball (x := (0 : ℂ)) (ε := Real.tanh ((dist ζ UpperHalfPlane.I + 1) / 2)))
      convert this using 1
      ext w; simp [hT]
    have hUo : IsOpen (Φ '' T) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨w, hw, rfl⟩
      have h1 := Koebe.deriv_ne_zero_of_injOn isOpen_Hp hΦ.diff hΦ.inj hw.1
      have h2 := (hΦ.diff.analyticOnNhd isOpen_Hp w hw.1).hasStrictDerivAt.map_nhds_eq h1
      rw [← h2]; exact image_mem_map (hTo.mem_nhds hw)
    refine ⟨Cb, J, Φ '' T, hJ, hUo, ?_, ⟨ζ, ⟨coe_mem ζ, ?_⟩, hΦ.map_inv hz⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; exact hΦ.mem hw.1
    · rw [chi_norm]
      exact tanh_lt_iff.2 (by linarith)
    · rintro _ ⟨w, ⟨hw, hw2⟩, rfl⟩
      have h3 := h R c L Φ hΦ hI hc ⟨w, hw⟩ (by
        have := chi_norm ⟨w, hw⟩
        rw [show ((⟨w, hw⟩ : ℍ) : ℂ) = w from rfl] at this
        rw [this, tanh_lt_iff] at hw2
        linarith)
      exact ⟨fun j hj => (h3.1 j hj).imp fun x hx => ⟨hx.1, hx.2.2⟩, h3.2.1, h3.2.2.1⟩
  have lim : ∀ z ∈ R.D 0, Tendsto (fun j => c.A j 0 (R.F^[j] z)) atTop (𝓝 (c.phi z)) :=
      fun z hz => by
    obtain ⟨Cb, J, U, -, -, -, hzU, h⟩ := cover z hz
    exact (h z hzU).2.1
  have unif : TendstoLocallyUniformlyOn (fun j z => c.A j 0 (R.F^[j] z)) c.phi atTop (R.D 0) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨Cb, J, U, -, hUo, -, hzU, h⟩ := cover z hz
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hzU), ?_⟩
    have t1 : Tendsto (fun j : ℕ => Cb / (j : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat Cb
    filter_upwards [eventually_ge_atTop J, t1.eventually (gt_mem_nhds hε)] with j hj hj2 w hw
    rw [dist_eq_norm]; exact ((h w hw).2.2 j hj).trans_lt hj2
  have hdiff : DifferentiableOn ℂ c.phi (R.D 0) := by
    intro z hz
    obtain ⟨Cb, J, U, hJ, hUo, hUD, hzU, h⟩ := cover z hz
    have h1 : DifferentiableOn ℂ c.phi U := by
      refine (unif.mono hUD).differentiableOn ?_ hUo
      filter_upwards [eventually_ge_atTop J] with j hj w hw
      obtain ⟨x, hx, hx2⟩ := (h w hw).1 j hj
      have h2 : DifferentiableAt ℂ (c.A j 0) (R.F^[j] w) := by
        rw [hx]; exact L.A_diffAt (hJ.trans hj) (mem_zero (by linarith))
      exact (h2.comp w (((Loc.F_diff (R := R)).iterate j) w)).differentiableWithinAt
    exact (h1.differentiableAt (hUo.mem_nhds hzU)).differentiableWithinAt
  have hadd : ∀ z ∈ R.D 0, c.phi (R.F z) = c.phi z + 1 := by
    intro z hz
    obtain ⟨Cb, J, U, hJ, -, -, hzU, h⟩ := cover _ (L.mapsD hz)
    have t1 := lim _ (L.mapsD hz)
    have t2 := ((lim z hz).comp (tendsto_add_atTop_nat 1)).add_const 1
    refine tendsto_nhds_unique t1 (t2.congr_dist ?_)
    have t3 : Tendsto (fun j : ℕ => C / (j : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
          tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ t3
    filter_upwards [eventually_ge_atTop J] with j hj
    obtain ⟨x, hx, hx2⟩ := (h _ hzU).1 j hj
    have h1 := L.base.shift j (hJ.trans hj) x (Or.inl (by linarith))
    rw [← hx] at h1
    rw [dist_comm, dist_eq_norm]
    simp only [Function.comp, Function.iterate_succ_apply]
    convert h1 using 2; ring
  have h0 : c.phi 0 = 0 := by
    refine tendsto_nhds_unique (lim 0 L.zero_mem) (tendsto_const_nhds.congr fun j => ?_)
    rw [← L.u_eq, ← Est.ch_zero, ← Comp.Ax, Est.Ax_zero]
  refine ⟨lim, unif, hdiff, hadd, h0, fun j => ?_⟩
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [Function.iterate_succ_apply', hadd _ (L.mapsD.iterate j L.zero_mem), ih]; push_cast; ring

lemma phi_iter {z : ℂ} (hz : z ∈ R.D 0) (j : ℕ) : c.phi (R.F^[j] z) = c.phi z + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', L.prop_18_2a.2.2.2.1 _ (L.mapsD.iterate j hz), ih];
    push_cast; ring

/-- **Proposition 18.2(b)**, (18.1): on the whole disk `|x| < 1/200` of the chart at the turn `j`,
`|ϕ(P) - j - A_j(P)| ≤ 2C/j`. The condition `|A_j(P)| ≤ c'_ω j/4` of the paper is not needed. -/
theorem prop_18_2b {j : ℕ} (hj : j₀ ≤ j) {x : ℂ} (hx : ‖x‖ < 1 / 200) :
    ‖c.phi (c.ch j 0 x) - j - c.A j 0 (c.ch j 0 x)‖ ≤ 2 * C / j := by
  -- `P = F^j(P₀)` with `P₀` in `D₀`
  have hP : c.ch j 0 x ∈ R.D 0 := L.disk j hj x (by linarith)
  have hs : ∀ m : ℕ, R.F^[m] '' R.D 0 = R.D 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ, image_comp, L.surj, ih]
  obtain ⟨P₀, hP₀, hP₁⟩ := (hs j).symm ▸ hP
  have h1 : c.phi (c.ch j 0 x) - j = c.phi P₀ := by rw [← hP₁, L.phi_iter hP₀]; ring
  set a : ℕ → ℂ := fun m => c.A m 0 (R.F^[m] P₀) with ha
  have h2 : ∀ m, j ≤ m → ‖a (m + 1) - a m‖ ≤ C / m ^ 2 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨y, h3, h4, -⟩ := L.base.iter hj (Or.inl rfl) (x := x) (by rw [sub_zero]; linarith) d
    rw [L.F_eq, ← hP₁, ← Function.iterate_add_apply, add_comm d j] at h3
    rw [sub_zero, sub_zero] at h4
    have := L.base.inn (j + d) (by omega) y (by rw [mem_ball_zero_iff]; linarith)
    rwa [L.F_eq, Comp.Ax, ← h3, ← Function.iterate_succ_apply' (f := R.F)] at this
  obtain ⟨-, l, hl, hl2⟩ := tail_sum (L.one.trans hj) L.base.C_pos.le h2
  have h3 : c.phi P₀ = l := tendsto_nhds_unique (L.prop_18_2a.1 P₀ hP₀) hl
  have := hl2 j le_rfl
  rw [h1, h3]
  simpa only [ha, hP₁] using this

end Loc

end Two
end MLC

namespace MLC.Two
open MLC.Passage

lemma open_image' {φ : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U)
    (hi : InjOn φ U) (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (φ '' V) :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have h1 := Koebe.deriv_ne_zero_of_injOn hU hd hi (hVU hw)
  have h2 := (hd.analyticOnNhd hU w (hVU hw)).hasStrictDerivAt.map_nhds_eq h1
  rw [← h2]; exact image_mem_map (hV.mem_nhds hw)

/-- A small error on a disk is a small perturbation in the Lipschitz sense on the half disk.
-/
lemma cauchy_lip {E : ℂ → ℂ} {p : ℂ} {ρ ε : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ E (ball p (2 * ρ))) (hE : ∀ x ∈ ball p (2 * ρ), ‖E x‖ ≤ ε)
    {x y : ℂ} (hx : x ∈ ball p ρ) (hy : y ∈ ball p ρ) : ‖E x - E y‖ ≤ 2 * ε / ρ * ‖x - y‖ :=
  by
  refine
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := ball p ρ) (fun z hz => ?_)
      (fun z hz => ?_) (convex_ball _ _) hy hx
  · exact
      (hd z (ball_subset_ball (by linarith) hz)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
  · have hsub : closedBall z (ρ / 2) ⊆ ball p (2 * ρ) := fun w hw =>
      by
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hw
      have := dist_triangle w z p; linarith
    have h1 :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (f := E) (C := ε)
        (half_pos hρ)
        (hd.mono (by rw [closure_ball _ (half_pos hρ).ne']; exact hsub)).diffContOnCl
        fun w hw => hE w (hsub (sphere_subset_closedBall hw))
    refine h1.trans (le_of_eq ?_); field_simp

/-- Change of the chart from the turn `m` to the turn `j ≤ m`. -/
lemma Base.change {c : Comp} {C : ℝ} {j₀ : ℕ} (B : Base c C j₀) {j : ℕ} (hj : j₀ ≤ j) (i : ℕ)
    (hi : i * C0 / j ≤ 1 / 8) : ∃ t s : ℂ, (∀ x, c.ch (j + i) 0 x = c.ch j 0 (t + s * x)) ∧
      ‖t‖ ≤ 2 * (i * C0 / j) ∧ ‖s - 1‖ ≤ 4 * (i * C0 / j) := by
  have hj0 := B.pos0 hj
  have hC0 := C0_ge
  induction i with
  | zero => exact ⟨0, 1, by simp, by simp, by simp⟩
  | succ i ih =>
    set δ := C0 / j with hδ
    have hδ0 : 0 < δ := by positivity
    have e : ∀ i : ℕ, i * C0 / j = i * δ := fun i => by rw [hδ]; ring
    rw [e] at hi ⊢
    push_cast at hi ⊢
    obtain ⟨t, s, h1, h2, h3⟩ := ih (by rw [e]; nlinarith)
    rw [e] at h2 h3
    have h := B.est (j + i) (by omega)
    have hD : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖c.D (j + i) 0 x‖ ≤ δ := fun x hx => (h.hD x hx).trans (by
      rw [hδ]; gcongr; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith)
    have d0 := hD 0 (by simp)
    have d1 := hD 1 (by simp)
    set d := c.D (j + i) 0 0
    set d' := c.D (j + i) 0 1
    have hs : ‖s‖ ≤ 3 / 2 := by
      have := norm_le_norm_add_norm_sub' s 1
      rw [norm_one] at this; nlinarith
    refine ⟨t + s * d, s * (1 + d' - d), fun x => ?_, ?_, ?_⟩
    · rw [← add_assoc, h.ch_succ, h1]; congr 1; simp only [d, d']; ring
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖s‖ * ‖d‖ ≤ 3 / 2 * δ := mul_le_mul hs d0 (norm_nonneg _) (by norm_num)
      linarith
    · have e2 : s * (1 + d' - d) - 1 = (s - 1) + s * (d' - d) := by ring
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h5 : ‖d' - d‖ ≤ 2 * δ := (norm_sub_le _ _).trans (by linarith)
      have : ‖s‖ * ‖d' - d‖ ≤ 3 / 2 * (2 * δ) := mul_le_mul hs h5 (norm_nonneg _) (by norm_num)
      linarith

/-- `cΩ` of Lemma 18.3. -/
noncomputable def cOm : ℝ := 1 / (8000 * C0)

lemma cOm_pos : 0 < cOm := by have := C0_ge; unfold cOm; positivity
lemma cOm_le : cOm ≤ 1 / 8000 := by
  have := C0_ge; unfold cOm; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- `Ω_a(r)`, the component of `ϕ⁻¹(D(a,r))` that contains `u_a` (Lemma 18.3). -/
noncomputable def Om (D : Set ℂ) (c : Comp) (a : ℕ) (r : ℝ) : Set ℂ :=
  connectedComponentIn {z ∈ D | c.phi z ∈ ball (a : ℂ) r} (c.u a 0)

namespace Loc
variable {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀)
include L

/-- The position of `u_j` in the chart at the turn `a`. -/
lemma u_pos {a j : ℕ} (ha : 2 * j₀ ≤ a) (h : |(j : ℝ) - a| ≤ 2 * cOm * a) :
    ∃ x, c.u j 0 = c.ch a 0 x ∧ ‖x‖ ≤ 1 / 500 :=
  by
  have ha0 : (0 : ℝ) < a := L.base.pos0 (by omega)
  have hC0 := C0_ge
  have hc1 := cOm_le
  have hc0 := cOm_pos
  have ec : cOm * C0 = 1 / 8000 := by unfold cOm; field_simp
  rcases le_total a j with haj | haj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le haj
    have h1 : (i : ℝ) ≤ 2 * cOm * a := by
      have := (le_abs_self _).trans h; push_cast at this; linarith
    have h2 : i * C0 / a ≤ 1 / 4000 :=
      by
      rw [div_le_iff₀ ha0]
      calc
        (i : ℝ) * C0 ≤ 2 * cOm * a * C0 := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = 2 * (cOm * C0) * a := by ring
        _ = _ := by rw [ec]; ring
    obtain ⟨t, s, h3, h4, -⟩ := L.base.change (j := a) (by omega) i (by linarith)
    exact ⟨t, by rw [← Est.ch_zero, h3]; simp, by linarith⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le haj
    have h1 : (i : ℝ) ≤ 2 * cOm * (j + i : ℕ) := by
      have := (neg_abs_le _).trans' (neg_le_neg h); push_cast at this ⊢; linarith
    have hj : ((j + i : ℕ) : ℝ) ≤ 2 * j :=
      by
      have : 2 * cOm * ((j + i : ℕ) : ℝ) ≤ 1 / 2 * ((j + i : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) ha0.le
      push_cast at this h1 ⊢; linarith
    have hj1 : j₀ ≤ j :=
      by
      have h2 : ((j + i : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by push_cast at hj ⊢; linarith
      have h3 : j + i ≤ 2 * j := by exact_mod_cast h2
      omega
    have hj0 := L.base.pos0 hj1
    have h2 : i * C0 / j ≤ 1 / 2000 :=
      by
      rw [div_le_iff₀ hj0]
      calc
        (i : ℝ) * C0 ≤ 2 * cOm * (2 * j) * C0 :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hj (by linarith)))
            (by linarith)
        _ = 4 * (cOm * C0) * j := by ring
        _ = _ := by rw [ec]; ring
    obtain ⟨t, s, h3, h4, h5⟩ := L.base.change (j := j) hj1 i (by linarith)
    have hs : 1 / 2 ≤ ‖s‖ := by
      have := norm_sub_le s (s - 1)
      rw [sub_sub_cancel, norm_one] at this; linarith
    have hs0 : s ≠ 0 := by rw [← norm_pos_iff]; linarith
    refine ⟨-t / s, by rw [h3, ← Est.ch_zero]; congr 1; field_simp; ring, ?_⟩
    rw [norm_div, norm_neg, div_le_iff₀ (by linarith)]
    linarith

lemma ch_diffAt (j : ℕ) (x : ℂ) : DifferentiableAt ℂ (c.ch j 0) x := by
  have _ := L.one
  exact (c.ch_deriv j 0 x).differentiableAt

/--
`ϕ` in the chart at the turn `a`: holomorphic on `|x| < 1/200`, and `|ϕ(x) - ϕ(y)| ≥ 3a|x-y|` on
the half disk.
-/
lemma phi_chart {a : ℕ} (ha : j₀ ≤ a) (haC : 32000 * C ≤ a) :
    DifferentiableOn ℂ (fun x => c.phi (c.ch a 0 x)) (ball 0 (1 / 200)) ∧
      ∀ x ∈ ball (0 : ℂ) (1 / 400),
        ∀ y ∈ ball (0 : ℂ) (1 / 400),
          3 * a * ‖x - y‖ ≤ ‖c.phi (c.ch a 0 x) - c.phi (c.ch a 0 y)‖ :=
  by
  have ha0 := L.base.pos0 ha
  have ha1 := L.base.pos ha
  have hd : DifferentiableOn ℂ (fun x => c.phi (c.ch a 0 x)) (ball 0 (1 / 200)) :=
    fun x hx => by
    rw [mem_ball_zero_iff] at hx
    have h1 :=
      (L.prop_18_2a.2.2.1 _ (L.disk a ha x (by linarith))).differentiableAt
        (L.open_D.mem_nhds (L.disk a ha x (by linarith)))
    exact (h1.comp x (L.ch_diffAt a x)).differentiableWithinAt
  refine ⟨hd, fun x hx y hy => ?_⟩
  set E : ℂ → ℂ := fun x => c.phi (c.ch a 0 x) - a - c.Ax a 0 x with hE
  have h200 : (1 / 200 : ℝ) = 2 * (1 / 400) := by norm_num
  have hEd : DifferentiableOn ℂ E (ball 0 (2 * (1 / 400))) :=
    by
    rw [← h200]
    refine (hd.sub_const _).sub fun x hx => ?_
    rw [mem_ball_zero_iff] at hx
    exact
      ((L.est ha).Ax_deriv (mem_zero (by linarith))).differentiableAt.differentiableWithinAt
  have h1 :=
    cauchy_lip (by norm_num) hEd (ε := 2 * C / a)
      (fun x hx => by rw [← h200, mem_ball_zero_iff] at hx; exact L.prop_18_2b ha hx) hx hy
  have h2 :=
    ((L.est ha).Ax_lips ha0 (v0 a) (ball_subset_ball (by norm_num) hx)
        (ball_subset_ball (by norm_num) hy)).1
  have h3 : 2 * (2 * C / a) / (1 / 400) ≤ 1 / 10 * a :=
    by
    have e : 2 * (2 * C / a) / (1 / 400) = 1600 * C / a := by ring
    rw [e, div_le_iff₀ ha0]
    nlinarith
  have h4 :
    ‖c.Ax a 0 x - c.Ax a 0 y‖ ≤ ‖c.phi (c.ch a 0 x) - c.phi (c.ch a 0 y)‖ + ‖E x - E y‖ :=
    by
    have e :
      c.Ax a 0 x - c.Ax a 0 y = (c.phi (c.ch a 0 x) - c.phi (c.ch a 0 y)) - (E x - E y) :=
      by simp only [hE]; ring
    rw [e]; exact norm_sub_le _ _
  have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (x - y))
  have h6 : 3.1 * a * ‖x - y‖ ≤ π * a * ‖x - y‖ := by gcongr; linarith [Real.pi_gt_d2]
  linarith

/-- **Lemma 18.3(a)**: for `a ≥ aΩ` and `0 < r ≤ 2 cΩ a` the map `ϕ` takes `Ω_a(r)` conformally
onto `D(a,r)`, and
`Ω_a(r)` lies in the disk `|x| < 1/400` of the chart at the turn `a` (`rϕ = 1/200`). -/
theorem lemma_18_3a {a : ℕ} (ha : 2 * j₀ ≤ a) (haC : 32000 * C ≤ a) {r : ℝ} (hr : 0 < r)
    (hra : r ≤ 2 * cOm * a) :
    IsOpen (Om (R.D 0) c a r) ∧ Om (R.D 0) c a r ⊆ R.D 0 ∧ c.u a 0 ∈ Om (R.D 0) c a r ∧
    InjOn c.phi (Om (R.D 0) c a r) ∧ c.phi '' Om (R.D 0) c a r = ball (a : ℂ) r ∧
    Om (R.D 0) c a r = c.ch a 0 '' {x ∈ ball (0 : ℂ) (1 / 400) | c.phi (c.ch a 0 x) ∈ ball (a : ℂ)
        r} := by
  have ha1 : j₀ ≤ a := by omega
  have ha0 := L.base.pos0 ha1
  obtain ⟨hd, hlip⟩ := L.phi_chart ha1 haC
  set h : ℂ → ℂ := fun x => c.phi (c.ch a 0 x) with hh
  have hE := L.est ha1
  have h0 : h 0 = a := by
    have := L.prop_18_2a.2.2.2.2.2 a
    rw [← L.u_eq] at this
    simp only [hh, Est.ch_zero, this]
  have hinj : InjOn h (ball 0 (1 / 400)) := fun x hx y hy hxy => by
    have := hlip x hx y hy
    rw [show c.phi (c.ch a 0 x) = c.phi (c.ch a 0 y) from hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))
  have hd' : DifferentiableOn ℂ h (ball 0 (1 / 400)) := hd.mono (ball_subset_ball (by norm_num))
  -- everything happens in the closed disk of radius `1/500`
  have hr' : r ≤ a / 4000 := by have := cOm_le; nlinarith
  have hsmall : ∀ x ∈ ball (0 : ℂ) (1 / 400), h x ∈ closedBall (a : ℂ) r → x ∈ closedBall (0 : ℂ)
      (1 / 500) := by
    intro x hx hx2
    have h1 := hlip x hx 0 (mem_ball_self (by norm_num))
    change _ ≤ ‖h x - h 0‖ at h1
    rw [mem_closedBall, dist_eq_norm] at hx2
    rw [h0, sub_zero] at h1
    rw [mem_closedBall_zero_iff]
    have h2 : 3 * a * ‖x‖ ≤ a / 4000 := h1.trans (hx2.trans hr')
    by_contra hlt
    push Not at hlt
    nlinarith
  have hsub : closedBall (0 : ℂ) (1 / 500) ⊆ ball 0 (1 / 400) := closedBall_subset_ball (by
      norm_num)
  have hK : IsCompact (h '' closedBall 0 (1 / 500)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hd'.continuousOn.mono hsub)
  have himo : IsOpen (h '' ball 0 (1 / 400)) := open_image' isOpen_ball hd' hinj isOpen_ball
      Subset.rfl
  have hsurj : ball (a : ℂ) r ⊆ h '' ball 0 (1 / 400) := by
    refine (convex_ball (a : ℂ) r).isPreconnected.subset_left_of_subset_union
      (himo) (isOpen_ball.inter hK.isClosed.isOpen_compl) ?_ ?_ ?_ (v := ball (a : ℂ)
          r ∩ (h '' closedBall 0 (1 / 500))ᶜ)
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨h1, h2⟩
      exact h2 ⟨x, hsmall x hx (ball_subset_closedBall h1), rfl⟩
    · intro w hw
      by_cases h1 : w ∈ h '' closedBall 0 (1 / 500)
      · exact Or.inl (image_mono hsub h1)
      · exact Or.inr ⟨hw, h1⟩
    · exact ⟨a, mem_ball_self hr, 0, mem_ball_self (by norm_num), h0⟩
  set T : Set ℂ := {x ∈ ball (0 : ℂ) (1 / 400) | h x ∈ ball (a : ℂ) r} with hT
  have hTo : IsOpen T := hd'.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  -- `T` is connected
  set g := Function.invFunOn h (ball 0 (1 / 400)) with hg
  have g1 : ∀ w ∈ ball (a : ℂ) r, g w ∈ ball (0 : ℂ) (1 / 400) ∧ h (g w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (hsurj hw), Function.invFunOn_eq (hsurj hw)⟩
  have hgc : ContinuousOn g (ball (a : ℂ) r) := by
    have : LipschitzOnWith (Real.toNNReal (1 / (3 * a))) g (ball (a : ℂ) r) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have h1 := hlip _ (g1 x hx).1 _ (g1 y hy).1
      change _ ≤ ‖h (g x) - h (g y)‖ at h1
      rw [(g1 x hx).2, (g1 y hy).2] at h1
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div,
          one_mul,
        le_div_iff₀ (by positivity)]
      linarith
    exact this.continuousOn
  have hTg : T = g '' ball (a : ℂ) r := by
    ext x; constructor
    · rintro ⟨hx, hx2⟩
      exact ⟨h x, hx2, hinj (g1 _ hx2).1 hx (g1 _ hx2).2⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨(g1 w hw).1, by rw [(g1 w hw).2]; exact hw⟩
  have hTc : IsPreconnected T := by
    rw [hTg]; exact (convex_ball _ _).isPreconnected.image _ hgc
  -- the chart
  have hchc : Continuous (c.ch a 0) := continuous_iff_continuousAt.2 fun x => (L.ch_diffAt a
      x).continuousAt
  have hcho : ∀ U : Set ℂ, IsOpen U → IsOpen (c.ch a 0 '' U) := fun U hU => by
    have : c.ch a 0 '' U = (fun z => (z - c.u a 0) / c.e a 0) ⁻¹' U := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; rw [mem_preimage, hE.pos_ch]; exact hy
      · intro h; exact ⟨_, h, hE.ch_pos z⟩
    rw [this]; exact hU.preimage (by fun_prop)
  have h0T : (0 : ℂ) ∈ T := ⟨mem_ball_self (by norm_num), by rw [h0]; exact mem_ball_self hr⟩
  have hTX : c.ch a 0 '' T ⊆ {z ∈ R.D 0 | c.phi z ∈ ball (a : ℂ) r} := by
    rintro _ ⟨x, ⟨hx, hx2⟩, rfl⟩
    rw [mem_ball_zero_iff] at hx
    exact ⟨L.disk a ha1 x (by linarith), hx2⟩
  have huX : c.u a 0 ∈ {z ∈ R.D 0 | c.phi z ∈ ball (a : ℂ) r} := by
    rw [← Est.ch_zero]; exact hTX (mem_image_of_mem _ h0T)
  have hXo : IsOpen {z ∈ R.D 0 | c.phi z ∈ ball (a : ℂ) r} :=
    L.prop_18_2a.2.2.1.continuousOn.isOpen_inter_preimage L.open_D isOpen_ball
  have key : Om (R.D 0) c a r = c.ch a 0 '' T := by
    apply Subset.antisymm
    · have hKc : IsCompact (c.ch a 0 '' closedBall 0 (1 / 500)) := (isCompact_closedBall _
        _).image hchc
      have h1 : Om (R.D 0) c a r ⊆ c.ch a 0 '' T := by
        refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hcho T hTo)
          (v := {z ∈ R.D 0 | c.phi z ∈ ball (a : ℂ) r} ∩ (c.ch a 0 '' closedBall 0 (1 / 500))ᶜ)
          (hXo.inter hKc.isClosed.isOpen_compl) ?_ ?_ ?_
        · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨-, h2⟩
          exact h2 ⟨x, hsmall x hx.1 (ball_subset_closedBall hx.2), rfl⟩
        · intro z hz
          have hzX := connectedComponentIn_subset _ _ hz
          by_cases h2 : z ∈ c.ch a 0 '' closedBall 0 (1 / 500)
          · obtain ⟨x, hx, rfl⟩ := h2
            exact Or.inl ⟨x, ⟨hsub hx, hzX.2⟩, rfl⟩
          · exact Or.inr ⟨hzX, h2⟩
        · exact ⟨c.u a 0, mem_connectedComponentIn huX, 0, h0T, Est.ch_zero⟩
      exact h1
    · refine (hTc.image _ hchc.continuousOn).subset_connectedComponentIn ⟨0, h0T, Est.ch_zero⟩ hTX
  refine ⟨hXo.connectedComponentIn, fun z hz => (connectedComponentIn_subset _ _ hz).1,
      mem_connectedComponentIn huX,
    ?_, ?_, key⟩
  · rw [key]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hinj hx.1 hy.1 hxy]
  · rw [key]; ext w; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx.2
    · intro hw
      exact ⟨_, ⟨g w, ⟨(g1 w hw).1, by rw [(g1 w hw).2]; exact hw⟩, rfl⟩, (g1 w hw).2⟩

/-- **Lemma 18.3(b)**: `u_j ∈ Ω_a(r)` for every integer `j` with `|j - a| < r`. -/
theorem lemma_18_3b {a : ℕ} (ha : 2 * j₀ ≤ a) (haC : 32000 * C ≤ a) {r : ℝ} (hr : 0 < r)
    (hra : r ≤ 2 * cOm * a) {j : ℕ} (hj : |(j : ℝ) - a| < r) : c.u j 0 ∈ Om (R.D 0) c a r :=
  by
  obtain ⟨x, h1, h2⟩ := L.u_pos ha (hj.le.trans hra)
  rw [(L.lemma_18_3a ha haC hr hra).2.2.2.2.2, h1]
  refine ⟨x, ⟨by rw [mem_ball_zero_iff]; linarith, ?_⟩, rfl⟩
  rw [← h1, L.u_eq, L.prop_18_2a.2.2.2.2.2, mem_ball, dist_eq_norm]
  have : (j : ℂ) - a = ((j - a : ℝ) : ℂ) := by push_cast; ring
  rwa [this, Complex.norm_real]

/-- **Lemma 18.3(c)**: `Ω_{a'}(r') ⊂ Ω_a(r)` if `D(a',r') ⊂ D(a,r)`. -/
theorem lemma_18_3c {a a' : ℕ} (ha : 2 * j₀ ≤ a) (haC : 32000 * C ≤ a) {r r' : ℝ}
    (hr : 0 < r) (hra : r ≤ 2 * cOm * a) (hr' : 0 < r')
    (hsub : ball (a' : ℂ) r' ⊆ ball (a : ℂ) r) (ha' : c.u a' 0 ∈ Om (R.D 0) c a' r') :
    Om (R.D 0) c a' r' ⊆ Om (R.D 0) c a r :=
  by
  have h1 : |(a' : ℝ) - a| < r :=
    by
    have := hsub (mem_ball_self hr')
    rw [mem_ball, dist_eq_norm] at this
    have e : (a' : ℂ) - a = ((a' - a : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real] at this
  refine
    comp_mem_eq isPreconnected_connectedComponentIn ?_ ha' (L.lemma_18_3b ha haC hr hra h1)
  exact (connectedComponentIn_subset _ _).trans fun z hz => ⟨hz.1, hsub hz.2⟩

end Loc

end MLC.Two

namespace MLC
/--
`P_l(y)`, the point within `1/200` of `-1/2` in the chart at the turn `l` with `b_l(P_l(y)) = y`
(Section 18.3).
-/
noncomputable def Passage.Comp.P (c : Passage.Comp) (l : ℕ) (y : ℂ) : ℂ :=
  c.ch l 0 (c.xout l y 0)
/-- One outgoing transition in the coordinate: `b_j(F(P_{j+1}(y)))`. -/
noncomputable def Passage.Comp.tau (c : Passage.Comp) (j : ℕ) (y : ℂ) : ℂ :=
  c.b j 0 (c.F 0 (c.P (j + 1) y))
/-- The outgoing transitions from the turn `l+i` to the turn `l`, in the coordinate. -/
noncomputable def Passage.Comp.B (c : Passage.Comp) (l : ℕ) : ℕ → ℂ → ℂ
  | 0, y => y
  | i + 1, y => Passage.Comp.B c l i (c.tau (l + i) y)
/-- The limit of `B l i` as `i → ∞`: `b_l(Ψ_l(y))`. -/
noncomputable def Passage.Comp.Bi (c : Passage.Comp) (l : ℕ) (y : ℂ) : ℂ :=
  limUnder atTop fun i => c.B l i y
/-- The outgoing function `Ψ(y) = lim F_*^m(P_m(y))` of Proposition 18.4. -/
noncomputable def Passage.Comp.psi (c : Passage.Comp) (y : ℂ) : ℂ :=
  limUnder atTop fun m => (c.F 0)^[m] (c.P m y)

namespace Two
open MLC.Passage

/-- The size conditions on the turn in Section 18.3. -/
structure Big (C : ℝ) (j₀ l : ℕ) : Prop where
  ge : 2 * j₀ ≤ l
  C_le : 32000 * C ≤ l

lemma Big.mono {C : ℝ} {j₀ l m : ℕ} (h : Big C j₀ l) (hm : l ≤ m) : Big C j₀ m :=
  ⟨h.ge.trans hm, h.C_le.trans (by exact_mod_cast hm)⟩

lemma exists_big (C : ℝ) (j₀ : ℕ) (N : ℕ) : ∃ l, N ≤ l ∧ Big C j₀ l := by
  obtain ⟨m, hm⟩ := exists_nat_gt (32000 * C)
  exact ⟨max N (max (2 * j₀) m), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    hm.le.trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))⟩

namespace Loc
variable {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀)
include L

lemma big_num {l : ℕ} (h : Big C j₀ l) :
    j₀ ≤ l ∧
      (2000 : ℝ) ≤ l ∧ 0 < C ∧ C / l ≤ 1 / 32000 ∧ C / l ^ 2 ≤ C / l ∧ C0 / l ≤ 1 / 2000 :=
  by
  have h1 : j₀ ≤ l := by have := h.ge; omega
  have h2 := L.base.pos h1
  have hC := L.base.C_pos
  have h3 := L.base.big
  have h4 : (j₀ : ℝ) ≤ l := by exact_mod_cast h1
  refine ⟨h1, h2, hC, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith [h.C_le]
  · gcongr; nlinarith
  · rw [div_le_iff₀ (by linarith)]; linarith

lemma xout_diffAt {l : ℕ} (hl : j₀ ≤ l) {y : ℂ} (hy : ‖y‖ < l / 100) :
    c.xout l y 0 ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
      c.bx l 0 (c.xout l y 0) = y ∧
        HasDerivAt (fun y => c.xout l y 0) (deriv (c.bx l 0) (c.xout l y 0))⁻¹ y ∧
          deriv (c.bx l 0) (c.xout l y 0) ≠ 0 :=
  by
  have hl0 := L.base.pos0 hl
  have hE := L.est hl
  obtain ⟨h1, h2⟩ := hE.xout_spec hl0 (v0 l) hy
  have hs : ball (-1 / 2 : ℂ) (1 / 200) ⊆ ball (-1 / 2) (1 / 50) :=
    ball_subset_ball (by norm_num)
  have hs2 : ball (-1 / 2 : ℂ) (1 / 50) ⊆ Nn := fun x hx =>
    mem_half (by rw [mem_ball, dist_eq_norm] at hx; linarith)
  have hd : DifferentiableOn ℂ (c.bx l 0) (ball (-1 / 2) (1 / 50)) := fun x hx =>
    (hE.bx_deriv (hs2 hx)).differentiableAt.differentiableWithinAt
  have h3 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hd (hE.bx_inj hl0 (v0 l)) (hs h1)
  refine ⟨h1, h2, ?_, h3⟩
  have hc : ContinuousAt (fun y => c.xout l y 0) y :=
    by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hO : {w : ℂ | ‖w‖ < l / 100} ∈ 𝓝 y :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hy
    obtain ⟨δ, hδ, hδ2⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨min δ ε, by positivity, fun {w} hw => ?_⟩
    obtain ⟨g1, g2⟩ := hE.xout_spec hl0 (v0 l) (hδ2 (hw.trans_le (min_le_left _ _)))
    have g3 := (hE.bx_lips hl0 (v0 l) (hs g1) (hs h1)).1
    rw [g2, h2] at g3
    rw [dist_eq_norm] at hw ⊢
    have g4 : 1 ≤ π * l := by nlinarith [Real.pi_gt_three, L.base.pos hl]
    have g5 := hw.trans_le (min_le_right _ _)
    nlinarith [norm_nonneg (c.xout l w 0 - c.xout l y 0)]
  refine
    HasDerivAt.of_local_left_inverse (f := c.bx l 0) (g := fun y => c.xout l y 0) hc ?_ h3
      ?_
  · exact ((hd _ (hs h1)).differentiableAt (isOpen_ball.mem_nhds (hs h1))).hasDerivAt
  · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with w hw
    exact (hE.xout_spec hl0 (v0 l) hw).2

lemma P_diffAt {l : ℕ} (hl : j₀ ≤ l) {y : ℂ} (hy : ‖y‖ < l / 100) : DifferentiableAt ℂ (c.P l) y :=
  (L.ch_diffAt l _).comp y (L.xout_diffAt hl hy).2.2.1.differentiableAt

/-- One outgoing transition. -/
lemma tau_spec {j : ℕ} (h : Big C j₀ j) {y : ℂ} (hy : ‖y‖ < j / 200) :
    c.F 0 (c.P (j + 1) y) = c.P j (c.tau j y) ∧
      ‖c.tau j y - y‖ ≤ C / j ^ 2 ∧ DifferentiableAt ℂ (c.tau j) y :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  have hy' : ‖y‖ < ((j + 1 : ℕ) : ℝ) / 100 := by push_cast; linarith
  obtain ⟨h1, h2, h3, -⟩ := L.xout_diffAt (l := j + 1) (by omega) hy'
  obtain ⟨⟨x, hx, hx2⟩, h4⟩ := L.base.out j n1 _ h1
  rw [h2] at h4
  change ‖c.tau j y - y‖ ≤ _ at h4
  change c.F 0 (c.P (j + 1) y) = _ at hx2
  have h5 : c.bx j 0 x = c.tau j y := by rw [Comp.tau, hx2]; rfl
  have h6 : ‖c.tau j y‖ < j / 100 := by
    have := norm_le_norm_add_norm_sub' (c.tau j y) y; linarith
  have h7 := (L.est n1).eq_xout (L.base.pos0 n1) (v0 j) hx (by rw [h5]; exact h6)
  rw [h5] at h7
  refine
    ⟨by rw [hx2, h7]; rfl, h4, ?_⟩
      -- holomorphy
  have h8 : DifferentiableAt ℂ (c.b j 0) (c.F 0 (c.P (j + 1) y)) :=
    by
    rw [hx2]
    exact
      ((L.A_diffAt n1
              (mem_half (by rw [mem_ball, dist_eq_norm] at hx; linarith))).neg).sub_const
        _
  have h9 : DifferentiableAt ℂ (fun y => c.F 0 (c.P (j + 1) y)) y :=
    ((L.est n1).diff _).comp y (L.P_diffAt (l := j + 1) (by omega) hy')
  exact DifferentiableAt.comp (g := c.b j 0) (f := fun y => c.F 0 (c.P (j + 1) y)) y h8 h9

/-- The transitions from the turn `l+i` to the turn `l`. -/
lemma B_spec {l : ℕ} (h : Big C j₀ l) (i : ℕ) :
    ∀ y : ℂ,
      ‖y‖ + (2 * C / l - 2 * C / (l + i)) < l / 300 →
        (c.F 0)^[i] (c.P (l + i) y) = c.P l (c.B l i y) ∧
          ‖c.B l i y - y‖ ≤ 2 * C / l - 2 * C / (l + i) ∧ DifferentiableAt ℂ (c.B l i) y :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  induction i with
  | zero => intro y hy; exact ⟨rfl, by simp [Comp.B], differentiableAt_id⟩
  | succ i ih =>
    intro y hy
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hli : ((l + i : ℕ) : ℝ) = l + i := by push_cast; ring
    set x : ℝ := l + i with hx
    have hx1 : (l : ℝ) ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hst : C / x ^ 2 ≤ 2 * C / x - 2 * C / (x + 1) :=
      by
      have e2 : 2 * C / x - 2 * C / (x + 1) = C * (2 / (x * (x + 1))) := by field_simp; ring
      rw [e2, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ n3.le
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have e3 : (l : ℝ) + ((i + 1 : ℕ) : ℝ) = x + 1 := by rw [hx]; push_cast; ring
    rw [e3] at hy ⊢
    have hle : 2 * C / (x + 1) ≤ 2 * C / l := by gcongr; linarith
    obtain ⟨t1, t2, t3⟩ :=
      L.tau_spec (h.mono (Nat.le_add_right l i)) (y := y) (by rw [hli]; linarith)
    rw [hli] at t2
    have hn : ‖c.tau (l + i) y‖ ≤ ‖y‖ + C / x ^ 2 := by
      have := norm_le_norm_add_norm_sub' (c.tau (l + i) y) y; linarith
    obtain ⟨i1, i2, i3⟩ := ih (c.tau (l + i) y) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, ← add_assoc, t1, i1]; rfl
    · have e :
        c.B l (i + 1) y - y =
          (c.B l i (c.tau (l + i) y) - c.tau (l + i) y) + (c.tau (l + i) y - y) :=
        by rw [Comp.B]; ring
      rw [e]; refine (norm_add_le _ _).trans ?_; linarith
    · exact DifferentiableAt.comp (g := c.B l i) (f := c.tau (l + i)) y i3 t3

/-- `B l i` is 2-Lipschitz. -/
lemma B_lip {l : ℕ} (h : Big C j₀ l) (i : ℕ) {x y : ℂ} (hx : ‖x‖ < l / 800)
    (hy : ‖y‖ < l / 800) : ‖c.B l i x - c.B l i y‖ ≤ 2 * ‖x - y‖ :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  have hl0 : (0 : ℝ) < l := by linarith
  have hp : 0 ≤ 2 * C / (l + i) := by positivity
  have e0 : 2 * C / l = 2 * (C / l) := by ring
  have hin :
    ∀ z ∈ ball (0 : ℂ) (2 * (l / 800)), ‖z‖ + (2 * C / l - 2 * C / (l + i)) < l / 300 :=
    fun z hz => by rw [mem_ball_zero_iff] at hz; linarith
  have h1 :=
    cauchy_lip (E := fun z => c.B l i z - z) (ρ := l / 800) (p := 0) (ε := 2 * C / l)
      (by positivity)
      (fun z hz =>
        (((L.B_spec h i z (hin z hz)).2.2).sub differentiableAt_id).differentiableWithinAt)
      (fun z hz => (L.B_spec h i z (hin z hz)).2.1.trans (by linarith)) (x := x) (y := y)
      (by simpa using hx) (by simpa using hy)
  have h2 : 2 * (2 * C / l) / (l / 800) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (x - y))
  have e : c.B l i x - c.B l i y = ((c.B l i x - x) - (c.B l i y - y)) + (x - y) := by ring
  rw [e]; refine (norm_add_le _ _).trans ?_; linarith

/-- The limit of the transitions. -/
lemma Bi_spec {l : ℕ} (h : Big C j₀ l) {y : ℂ} (hy : ‖y‖ < l / 1000) :
    Tendsto (fun i => c.B l i y) atTop (𝓝 (c.Bi l y)) ∧
      ∀ i : ℕ, ‖c.Bi l y - c.B l i y‖ ≤ 4 * C / (l + i) :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 :
    ∀ j,
      l ≤ j →
        ‖(fun j => c.B l (j - l) y) (j + 1) - (fun j => c.B l (j - l) y) j‖ ≤
          2 * C / j ^ 2 :=
    by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have e1 : l + i + 1 - l = i + 1 := by omega
    have e2 : l + i - l = i := by omega
    simp only [e1, e2]
    have hli : (l : ℝ) ≤ (l + i : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    obtain ⟨-, t2, -⟩ := L.tau_spec (h.mono (Nat.le_add_right l i)) (y := y) (by linarith)
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := L.big_num (h.mono (Nat.le_add_right l i))
    have hn := norm_le_norm_add_norm_sub' (c.tau (l + i) y) y
    refine
      (L.B_lip h i (x := c.tau (l + i) y) (y := y) (by linarith) (by linarith)).trans ?_
    rw [mul_div_assoc]; linarith
  obtain ⟨-, lim, hl, hl2⟩ :=
    tail_sum (a := fun j => c.B l (j - l) y) (J := l) (by have := L.one; omega)
      (mul_nonneg zero_le_two L.base.C_pos.le) h1
  have h2 : Tendsto (fun i => c.B l i y) atTop (𝓝 lim) :=
    by
    refine ((tendsto_add_atTop_iff_nat l).2 hl).congr fun i => ?_
    rw [Nat.add_sub_cancel]
  have h3 : c.Bi l y = lim := h2.limUnder_eq
  refine ⟨h3 ▸ h2, fun i => ?_⟩
  have := hl2 (l + i) (by omega)
  have e2 : l + i - l = i := by omega
  simp only [e2] at this
  rw [h3]
  refine this.trans (le_of_eq ?_)
  push_cast; ring

/-- `b_l(Ψ_l(y)) = y + O(1/l)`, holomorphic, with derivative `1 + O(l⁻²)`. -/
lemma Bi_est {l : ℕ} (h : Big C j₀ l) :
    DifferentiableOn ℂ (c.Bi l) (ball 0 (l / 1000)) ∧
      (∀ y : ℂ, ‖y‖ < l / 1000 → ‖c.Bi l y - y‖ ≤ 4 * C / l) ∧
        ∀ x y : ℂ,
          ‖x‖ < l / 2000 →
            ‖y‖ < l / 2000 →
              ‖(c.Bi l x - x) - (c.Bi l y - y)‖ ≤ 16000 * C / l ^ 2 * ‖x - y‖ :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 : ∀ y : ℂ, ‖y‖ < l / 1000 → ‖c.Bi l y - y‖ ≤ 4 * C / l := fun y hy =>
    by
    have := (L.Bi_spec h hy).2 0
    simpa [Comp.B] using this
  have h2 : DifferentiableOn ℂ (c.Bi l) (ball 0 (l / 1000)) :=
    by
    have hu :
      TendstoUniformlyOn (fun i y => c.B l i y) (c.Bi l) atTop (ball 0 (l / 1000)) :=
      by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have t : Tendsto (fun i : ℕ => 4 * C / ((l : ℝ) + i)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
      filter_upwards [t.eventually (gt_mem_nhds hε)] with i hi y hy
      rw [dist_eq_norm]
      exact ((L.Bi_spec h (by simpa using hy)).2 i).trans_lt hi
    refine
      hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun i y hy => ?_)
        isOpen_ball
    rw [mem_ball_zero_iff] at hy
    have hp : 0 ≤ 2 * C / (l + i) := by positivity
    have e0 : 2 * C / l = 2 * (C / l) := by ring
    exact (L.B_spec h i y (by linarith)).2.2.differentiableWithinAt
  refine ⟨h2, h1, fun x y hx hy => ?_⟩
  have e1 : (l / 1000 : ℝ) = 2 * (l / 2000) := by ring
  have h3 :=
    cauchy_lip (E := fun z => c.Bi l z - z) (ρ := l / 2000) (p := 0) (ε := 4 * C / l)
      (by positivity) (by rw [← e1]; exact h2.sub differentiableOn_id)
      (fun z hz => h1 z (by rw [← e1] at hz; simpa using hz)) (x := x) (y := y)
      (by simpa using hx) (by simpa using hy)
  refine h3.trans (le_of_eq ?_)
  field_simp; ring

/-- `F_*^m(P_{m+d}(y))` converges, and the limit in the chart at any large turn `l`. -/
lemma lim_P {l d : ℕ} (h : Big C j₀ l) (hd : d ≤ l) {y : ℂ} (hy : ‖y‖ < l / 1000) :
    Tendsto (fun m => R.F^[m] (c.P (m + d) y)) atTop (𝓝 (R.F^[l - d] (c.P l (c.Bi l y)))) :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  obtain ⟨h1, h2⟩ := L.Bi_spec h hy
  have h3 : ‖c.Bi l y‖ < l / 100 :=
    by
    have := (L.Bi_est h).2.1 y hy
    have h4 := norm_le_norm_add_norm_sub' (c.Bi l y) y
    have : 4 * C / l = 4 * (C / l) := by ring
    linarith
  have h5 :
    Tendsto (fun i => R.F^[l - d] (c.P l (c.B l i y))) atTop
      (𝓝 (R.F^[l - d] (c.P l (c.Bi l y)))) :=
    ((Root.F_cont (R := R)).iterate (l - d)).continuousAt.tendsto.comp
      ((L.P_diffAt n1 h3).continuousAt.tendsto.comp h1)
  refine (tendsto_add_atTop_iff_nat (l - d)).1 (h5.congr fun i => ?_)
  have hp : 0 ≤ 2 * C / (l + i) := by positivity
  have e0 : 2 * C / l = 2 * (C / l) := by ring
  rw [← (L.B_spec h i y (by linarith)).1, L.F_eq, ← Function.iterate_add_apply,
    add_comm (l - d) i]
  congr 2; omega

/-- The change of the outgoing coordinate from the turn `m+1` to the turn `m`. -/
lemma P_shift {m : ℕ} (h : Big C j₀ m) {y : ℂ} (hy : ‖y‖ < m / 300) :
    ∃ y', c.P (m + 1) y = c.P m y' ∧ ‖y' - (y + 1)‖ ≤ C / m ^ 2 :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  obtain ⟨h1, h2, -, -⟩ :=
    L.xout_diffAt (l := m + 1) (y := y) (by omega) (by push_cast; linarith)
  set x := c.xout (m + 1) y 0
  obtain ⟨t, s, h3, h4, h5⟩ := L.base.change n1 1 (by rw [Nat.cast_one, one_mul]; linarith)
  rw [Nat.cast_one, one_mul] at h4 h5
  rw [mem_ball, dist_eq_norm] at h1
  have hx1 : ‖x‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' x (-1 / 2)
    have e : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have h6 : ‖t + s * x - (-1 / 2)‖ < 1 / 50 :=
    by
    have e : t + s * x - (-1 / 2) = t + (s - 1) * x + (x - (-1 / 2)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    have h7 := norm_add_le t ((s - 1) * x)
    rw [norm_mul] at h7
    have h8 : ‖s - 1‖ * ‖x‖ ≤ ‖s - 1‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
    linarith
  have h7 := L.base.shift m n1 _ (Or.inr h6)
  have e1 : c.P (m + 1) y = c.ch m 0 (t + s * x) := h3 x
  rw [← h3 x] at h7
  set y' := c.bx m 0 (t + s * x) with hy'
  have e2 :
    y' - (y + 1) = -(c.A m 0 (c.ch (m + 1) 0 x) - c.A (m + 1) 0 (c.ch (m + 1) 0 x) - 1) :=
    by rw [hy', ← h2, Comp.bx, Comp.bx, Comp.b, Comp.b, ← h3 x]; push_cast; ring
  have h8 : ‖y' - (y + 1)‖ ≤ C / m ^ 2 := by rw [e2, norm_neg]; exact h7
  refine ⟨y', ?_, h8⟩
  have h9 : ‖y'‖ < m / 100 :=
    by
    have h10 := norm_le_norm_add_norm_sub' y' (y + 1)
    have h11 := norm_add_le y 1
    rw [norm_one] at h11
    linarith
  rw [e1, Comp.P, ←
    (L.est n1).eq_xout (L.base.pos0 n1) (v0 m) (x := t + s * x)
      (by rw [mem_ball, dist_eq_norm]; exact h6) h9]

/-- The two descriptions of the same limit. -/
lemma Bi_shift {l : ℕ} (h : Big C j₀ l) {y : ℂ} (hy : ‖y‖ < l / 1000) (hy' : ‖y + 1‖ < l / 1000) :
    c.P (l + 1) (c.Bi (l + 1) y) = c.P l (c.Bi l (y + 1)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  have h' := h.mono (Nat.le_succ l)
  have t1 := L.lim_P h' le_rfl (y := y) (by push_cast; linarith)
  rw [Nat.sub_self, Function.iterate_zero, id] at t1
  obtain ⟨b1, b2⟩ := L.Bi_spec h hy'
  choose! q hq1 hq2 using fun (i : ℕ) => L.P_shift (h.mono (Nat.le_add_right l i)) (y := y)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
  have t2 : Tendsto (fun i => c.B l i (q i) - c.B l i (y + 1)) atTop (𝓝 0) := by
    have t3 : Tendsto (fun i : ℕ => 2 * (C / ((l + i : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun i : ℕ => ((l + i : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_natCast_atTop_atTop.comp ?_
        exact (tendsto_add_atTop_nat l).congr fun i => add_comm i l
      have := (tendsto_const_nhds (x := C)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp this)
      simpa using this.const_mul 2
    refine squeeze_zero_norm (fun i => ?_) t3
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := L.big_num (h.mono (Nat.le_add_right l i))
    refine (L.B_lip h i ?_ (by linarith)).trans (mul_le_mul_of_nonneg_left (hq2 i) two_pos.le)
    have h4 := norm_le_norm_add_norm_sub' (q i) (y + 1)
    have := hq2 i
    linarith
  have t4 : Tendsto (fun i => c.B l i (q i)) atTop (𝓝 (c.Bi l (y + 1))) := by
    have := t2.add b1; rw [zero_add] at this; exact this.congr fun i => by ring
  have h3 : ‖c.Bi l (y + 1)‖ < l / 100 := by
    have := (L.Bi_est h).2.1 _ hy'
    have h4 := norm_le_norm_add_norm_sub' (c.Bi l (y + 1)) (y + 1)
    have : 4 * C / l = 4 * (C / l) := by ring
    linarith
  have t5 := (L.P_diffAt n1 h3).continuousAt.tendsto.comp t4
  refine tendsto_nhds_unique t1 (t5.congr fun i => ?_)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := L.big_num (h.mono (Nat.le_add_right l i))
  have hp : 0 ≤ 2 * C / (l + i) := by positivity
  have e0 : 2 * C / l = 2 * (C / l) := by ring
  have h4 := norm_le_norm_add_norm_sub' (q i) (y + 1)
  have h5 := hq2 i
  simp only [Function.comp]
  rw [← (L.B_spec h i (q i) (by linarith)).1, L.F_eq, ← hq1 i]
  congr 2; omega

/-- `Ψ(d+y)` in the chart at any turn `l ≥ d` with `|y| < l/1000`. -/
lemma psi_eq (d : ℕ) : ∀ (y : ℂ) (l : ℕ), Big C j₀ l → d ≤ l → ‖y‖ < l / 1000 →
    c.psi (d + y) = R.F^[l - d] (c.P l (c.Bi l y)) := by
  induction d with
  | zero =>
    intro y l h hd hy
    have := (L.lim_P h (Nat.zero_le l) hy).limUnder_eq
    rw [Comp.psi, L.F_eq]; simpa using this
  | succ d ih =>
    intro y l h hd hy
    -- go to a larger turn
    obtain ⟨N, hN⟩ := exists_nat_gt (1000 * (‖y‖ + 1))
    set m := max l N with hm
    have hm' := h.mono (le_max_left l N)
    have hmN : 1000 * (‖y‖ + 1) < m := hN.trans_le (by exact_mod_cast le_max_right l N)
    have hy1 := norm_add_le y 1
    rw [norm_one] at hy1
    have h1 := ih (y + 1) m hm' (by have := le_max_left l N; omega) (by linarith)
    have e : ((d + 1 : ℕ) : ℂ) + y = d + (y + 1) := by push_cast; ring
    rw [e, h1, ← L.Bi_shift hm' (by linarith) (by linarith)]
    have a1 := L.lim_P h hd hy
    have a2 := L.lim_P (d := d + 1) (hm'.mono (Nat.le_succ m)) (by have := le_max_left l N; omega)
        (y := y)
      (by push_cast; linarith)
    have := tendsto_nhds_unique a2 a1
    rwa [Nat.succ_sub_succ] at this

/--
**Proposition 18.4**: with `c'₂ = 1/2000`, for every `l` with `2j₀ ≤ l` and `32000 C ≤ l`:
(a) for `|y| < l/1000` the limit `Ψ_l(y)` of `F_*^{m-l}(P_m(y))` exists; it is `Ψ(l+y)`, the point
at the position
`x`, `|x + 1/2| < 1/200`, with `b_l = β`, and `|β - y| ≤ 4C/l`; the convergence is uniform (rate
`4C/m` in the
coordinate `b_l`). -/
theorem prop_18_4a {l : ℕ} (h : Big C j₀ l) {y : ℂ} (hy : ‖y‖ < l / 1000) :
    Tendsto (fun i => R.F^[i] (c.P (l + i) y)) atTop (𝓝 (c.psi (l + y))) ∧
      (∃ x, c.psi (l + y) = c.ch l 0 x ∧ ‖x - (-1 / 2)‖ < 1 / 200 ∧ c.bx l 0 x = c.Bi l y) ∧
        ‖c.Bi l y - y‖ ≤ 4 * C / l ∧
          ∀ i : ℕ,
            ∃ β,
              R.F^[i] (c.P (l + i) y) = c.P l β ∧
                ‖β‖ < l / 200 ∧ ‖c.Bi l y - β‖ ≤ 4 * C / (l + i) :=
  by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  have h1 := L.psi_eq l y l h le_rfl hy
  rw [Nat.sub_self, Function.iterate_zero, id] at h1
  have h2 := L.lim_P h le_rfl hy
  rw [Nat.sub_self, Function.iterate_zero, id, ← h1] at h2
  have h4 := (L.Bi_est h).2.1 y hy
  have e1 : 4 * C / l = 4 * (C / l) := by ring
  have h3 : ‖c.Bi l y‖ < l / 100 :=
    by
    have h4' := norm_le_norm_add_norm_sub' (c.Bi l y) y
    linarith
  obtain ⟨x1, x2, -⟩ := L.xout_diffAt n1 h3
  rw [mem_ball, dist_eq_norm] at x1
  refine
    ⟨h2.congr fun i => by rw [add_comm], ⟨_, h1, x1, x2⟩, h4, fun i =>
      ⟨c.B l i y, ?_, ?_, (L.Bi_spec h hy).2 i⟩⟩
  · have hp : 0 ≤ 2 * C / (l + i) := by positivity
    have e0 : 2 * C / l = 2 * (C / l) := by ring
    rw [← (L.B_spec h i y (by linarith)).1, L.F_eq]
  · have hp : 0 ≤ 2 * C / (l + i) := by positivity
    have e0 : 2 * C / l = 2 * (C / l) := by ring
    have h5 := (L.B_spec h i y (by linarith)).2.1
    have h6 := norm_le_norm_add_norm_sub' (c.B l i y) y
    linarith

/-- The derivative estimate of (a): `d/dy b_l(Ψ_l(y)) = 1 + O(l⁻²)`, for `|y| < c'₂ l`. -/
theorem prop_18_4a' {l : ℕ} (h : Big C j₀ l) {y : ℂ} (hy : ‖y‖ < l / 2000) :
    DifferentiableAt ℂ (c.Bi l) y ∧ ‖deriv (c.Bi l) y - 1‖ ≤ 16000 * C / l ^ 2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  obtain ⟨d1, -, d3⟩ := L.Bi_est h
  have hd := (d1 y (by rw [mem_ball_zero_iff]; linarith)).differentiableAt
    (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
  refine ⟨hd, ?_⟩
  have h1 := (hd.hasDerivAt.sub (hasDerivAt_id y))
  refine h1.le_of_lip' (by positivity) ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with x hx
  exact d3 x y hx hy

/-- **Proposition 18.4(b)**: `Ψ` is entire and `F_*(Ψ(y+1)) = Ψ(y)`. -/
theorem prop_18_4b : Differentiable ℂ c.psi ∧ ∀ y, R.F (c.psi (y + 1)) = c.psi y :=
  by
  have key : ∀ y : ℂ, ∃ l : ℕ, Big C j₀ l ∧ 1 ≤ l ∧ ‖y‖ < l / 1000 := fun y =>
    by
    obtain ⟨N, hN⟩ := exists_nat_gt (1000 * ‖y‖)
    obtain ⟨l, hl, h⟩ := exists_big C j₀ (max 1 N)
    have : (N : ℝ) ≤ l := by exact_mod_cast (le_max_right 1 N).trans hl
    exact ⟨l, h, (le_max_left 1 N).trans hl, by linarith⟩
  constructor
  · intro y
    obtain ⟨l, h, -, hy⟩ := key y
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
    have e1 : 4 * C / l = 4 * (C / l) := by ring
    have h3 : ‖c.Bi l y‖ < l / 100 :=
      by
      have h4 := (L.Bi_est h).2.1 y hy
      have h4' := norm_le_norm_add_norm_sub' (c.Bi l y) y
      linarith
    have h1 : DifferentiableAt ℂ (fun y => R.F^[l] (c.P l (c.Bi l y))) y :=
      by
      have h5 : DifferentiableAt ℂ (c.Bi l) y :=
        ((L.Bi_est h).1 y (by rwa [mem_ball_zero_iff])).differentiableAt
          (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))
      have h6 : DifferentiableAt ℂ (fun y => c.P l (c.Bi l y)) y :=
        DifferentiableAt.comp (g := c.P l) (f := c.Bi l) y (L.P_diffAt n1 h3) h5
      exact
        DifferentiableAt.comp (g := R.F^[l]) (f := fun y => c.P l (c.Bi l y)) y
          (((F_diff (R := R)).iterate l) _) h6
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with x hx
    have := L.psi_eq 0 x l h (Nat.zero_le _) hx
    simpa using this
  · intro y
    obtain ⟨l, h, h1, hy⟩ := key y
    have a1 := L.psi_eq 1 y l h h1 hy
    have a0 := L.psi_eq 0 y l h (Nat.zero_le _) hy
    rw [Nat.cast_one, add_comm] at a1
    rw [Nat.cast_zero, zero_add, Nat.sub_zero] at a0
    rw [a1, a0, ← Function.iterate_succ_apply' (f := R.F)]
    congr 2; omega

lemma psi_iter (j : ℕ) (y : ℂ) : R.F^[j] (c.psi (y + j)) = c.psi y := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    have e : y + ((j + 1 : ℕ) : ℂ) = (y + j) + 1 := by push_cast; ring
    rw [Function.iterate_succ_apply, e, L.prop_18_4b.2, ih]

/-- **Proposition 18.4(c)**: `y ↦ Ψ(l+y)` is univalent on `|y| < c'₂ l`, with a derivative of
modulus between
`|e_l|/(4πl)` and `|e_l|/l`. -/
theorem prop_18_4c {l : ℕ} (h : Big C j₀ l) : InjOn c.psi (ball (l : ℂ) (l / 2000)) ∧
    ∀ y ∈ ball (l : ℂ) (l / 2000), ‖c.e l 0‖ / (4 * π * l) ≤ ‖deriv c.psi y‖ ∧ ‖deriv c.psi y‖ ≤
        ‖c.e l 0‖ / l := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
  have hl0 : (0 : ℝ) < l := by linarith
  obtain ⟨d1, d2, d3⟩ := L.Bi_est h
  have hE := L.est n1
  have he := L.he n1
  have e1 : 4 * C / l = 4 * (C / l) := by ring
  have hsm : 16000 * C / l ^ 2 ≤ 1 / 100 := by
    have : 16000 * C / l ^ 2 = 16000 * (C / l ^ 2) := by ring
    have h5 : C / l ^ 2 ≤ 1 / 32000 / 2000 := by
      have : C / l ^ 2 = C / l / l := by rw [div_div]; ring_nf
      rw [this]; exact div_le_div₀ (by norm_num) n4 (by norm_num) n2
    linarith
  have hb : ∀ y : ℂ, ‖y‖ < l / 2000 → ‖c.Bi l y‖ < l / 100 := fun y hy => by
    have h4 := d2 y (by linarith)
    have h4' := norm_le_norm_add_norm_sub' (c.Bi l y) y
    linarith
  have hps : ∀ y : ℂ, ‖y‖ < l / 2000 → c.psi (l + y) = c.P l (c.Bi l y) := fun y hy => by
    simpa using L.psi_eq l y l h le_rfl (by linarith)
  have hin : ∀ y ∈ ball (l : ℂ) (l / 2000), ‖y - l‖ < l / 2000 := fun y hy => by rwa [mem_ball,
      dist_eq_norm] at hy
  constructor
  · intro y hy z hz hyz
    have h1 := hps _ (hin y hy)
    have h2 := hps _ (hin z hz)
    rw [add_sub_cancel] at h1 h2
    rw [h1, h2] at hyz
    have h3 : c.xout l (c.Bi l (y - l)) 0 = c.xout l (c.Bi l (z - l)) 0 := by
      have := congrArg (fun P => (P - c.u l 0) / c.e l 0) hyz
      simpa only [Comp.P, hE.pos_ch] using this
    have h4 := congrArg (c.bx l 0) h3
    rw [(L.xout_diffAt n1 (hb _ (hin y hy))).2.1, (L.xout_diffAt n1 (hb _ (hin z hz))).2.1] at h4
    have h5 := d3 _ _ (hin y hy) (hin z hz)
    rw [h4] at h5
    have e2 : (c.Bi l (z - l) - (y - l)) - (c.Bi l (z - l) - (z - l)) = -((y - l) - (z - l)) :=
        by ring
    rw [e2, norm_neg] at h5
    have h6 : ‖(y - l) - (z - (l : ℂ))‖ = 0 := by
      have := mul_le_mul_of_nonneg_right hsm (norm_nonneg ((y - l) - (z - (l : ℂ))))
      nlinarith [norm_nonneg ((y - l) - (z - (l : ℂ)))]
    have := norm_eq_zero.1 h6
    linear_combination this
  · intro y hy
    have hy' := hin y hy
    obtain ⟨x1, x2, x3, x4⟩ := L.xout_diffAt n1 (hb _ hy')
    obtain ⟨b1, b2⟩ := L.prop_18_4a' h hy'
    set w := y - (l : ℂ)
    set x := c.xout l (c.Bi l w) 0
    set D := deriv (c.bx l 0) x
    -- the derivative of `Ψ`
    have h1 : HasDerivAt (fun y => c.P l (c.Bi l (y - l))) (c.e l 0 * (D⁻¹ * deriv (c.Bi l) w))
        y := by
      have a1 : HasDerivAt (fun y : ℂ => y - (l : ℂ)) 1 y := (hasDerivAt_id y).sub_const _
      have a2 : HasDerivAt (fun y => c.Bi l (y - l)) (deriv (c.Bi l) w * 1) y :=
        HasDerivAt.comp (h₂ := c.Bi l) (h := fun y : ℂ => y - (l : ℂ)) y b1.hasDerivAt a1
      have a3 : HasDerivAt (fun y => c.xout l (c.Bi l (y - l)) 0) (D⁻¹ * (deriv (c.Bi l) w * 1))
          y :=
        HasDerivAt.comp (h₂ := fun y => c.xout l y 0) (h := fun y => c.Bi l (y - l)) y x3 a2
      have a4 := HasDerivAt.comp (h₂ := c.ch l 0) (h := fun y => c.xout l (c.Bi l (y - l)) 0)
          y (c.ch_deriv l 0 x) a3
      rw [mul_one] at a4; exact a4
    have h2 : deriv c.psi y = c.e l 0 * (D⁻¹ * deriv (c.Bi l) w) := by
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [← hps _ (hin z hz), add_sub_cancel]
    -- the derivative of `b_l`
    have hs : ball (-1 / 2 : ℂ) (1 / 200) ⊆ ball (-1 / 2) (1 / 50) := ball_subset_ball (by norm_num)
    have hs2 : x ∈ Nn := mem_half (by rw [mem_ball, dist_eq_norm] at x1; linarith)
    have h3 : HasDerivAt (c.bx l 0) D x := (hE.bx_deriv hs2).differentiableAt.hasDerivAt
    have hnb : ∀ᶠ z in 𝓝 x, z ∈ ball (-1 / 2 : ℂ) (1 / 50) := isOpen_ball.mem_nhds (hs x1)
    have h4 : ‖D‖ ≤ 3 * π * l := h3.le_of_lip' (by positivity) (by
      filter_upwards [hnb] with z hz; exact (hE.bx_lips hl0 (v0 l) hz (hs x1)).2)
    have h5 : π * l ≤ ‖D‖ := by
      have t1 := h3.tendsto_slope.norm
      refine ge_of_tendsto t1 ?_
      filter_upwards [nhdsWithin_le_nhds hnb, self_mem_nhdsWithin] with z hz hzx
      have hne : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
      rw [slope_def_field, norm_div, le_div_iff₀ hne]
      exact (hE.bx_lips hl0 (v0 l) hz (hs x1)).1
    have h6 : ‖deriv (c.Bi l) w‖ ≤ 101 / 100 := by
      have := norm_le_norm_add_norm_sub' (deriv (c.Bi l) w) 1
      rw [norm_one] at this; linarith
    have h7 : 99 / 100 ≤ ‖deriv (c.Bi l) w‖ := by
      have := norm_sub_le (deriv (c.Bi l) w) (deriv (c.Bi l) w - 1)
      rw [sub_sub_cancel, norm_one] at this; linarith
    have hpi := Real.pi_gt_three
    have hD0 : 0 < ‖D‖ := norm_pos_iff.2 x4
    have hen := norm_pos_iff.2 he
    rw [h2, norm_mul, norm_mul, norm_inv]
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ ‖D‖⁻¹ * ‖deriv (c.Bi l) w‖ * (4 * π * l) := by
        rw [inv_mul_eq_div, div_mul_eq_mul_div, one_le_div hD0]
        have : 99 / 100 * (4 * π * l) ≤ ‖deriv (c.Bi l) w‖ * (4 * π * l) :=
          mul_le_mul_of_nonneg_right h7 (by positivity)
        have : 0 < π * l := by positivity
        linarith
      calc ‖c.e l 0‖ = ‖c.e l 0‖ * 1 := (mul_one _).symm
        _ ≤ ‖c.e l 0‖ * (‖D‖⁻¹ * ‖deriv (c.Bi l) w‖ * (4 * π * l)) := mul_le_mul_of_nonneg_left
            this hen.le
        _ = _ := by ring
    · rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hen.le
      rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ hD0 hl0]
      nlinarith

/-- **Proposition 18.4(d)**: `Ψ(l+y) → α` as `l → ∞`, uniformly in `|y| < c'₂ l`. -/
theorem prop_18_4d {α : ℂ} (hu : Tendsto (fun j => c.u j 0) atTop (𝓝 α))
    (he : Tendsto (fun j => c.e j 0) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ y ∈ ball (l : ℂ) (l / 2000), ‖c.psi y - α‖ < ε :=
  by
  obtain ⟨l₁, -, h1⟩ := exists_big C j₀ 0
  have h2 := (Metric.tendsto_atTop.1 hu) (ε / 2) (half_pos hε)
  have h3 := (Metric.tendsto_atTop.1 he) (ε / 2) (half_pos hε)
  obtain ⟨l₂, h2⟩ := h2
  obtain ⟨l₃, h3⟩ := h3
  refine ⟨max l₁ (max l₂ l₃), fun l hl y hy => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hl
  have hb := h1.mono hl.1
  rw [mem_ball, dist_eq_norm] at hy
  obtain ⟨n1, n2, -⟩ := L.big_num hb
  obtain ⟨-, ⟨x, h4, h5, -⟩, -⟩ := L.prop_18_4a hb (y := y - l) (by linarith)
  rw [add_sub_cancel] at h4
  have h6 := h2 l hl.2.1
  have h7 := h3 l hl.2.2
  rw [dist_eq_norm] at h6 h7
  rw [sub_zero] at h7
  have hx1 : ‖x‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' x (-1 / 2)
    have e : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have e : c.psi y - α = (c.u l 0 - α) + c.e l 0 * x := by rw [h4, Comp.ch]; ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_left hx1 (norm_nonneg (c.e l 0))
  linarith

end Loc
end Two
end MLC

namespace MLC.Two
open MLC.Passage

lemma inv_holo {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U)
    (hi : InjOn φ U) :
    (∀ z ∈ φ '' U, Function.invFunOn φ U z ∈ U ∧ φ (Function.invFunOn φ U z) = z) ∧
      DifferentiableOn ℂ (Function.invFunOn φ U) (φ '' U) :=
  by
  have h1 : ∀ z ∈ φ '' U, Function.invFunOn φ U z ∈ U ∧ φ (Function.invFunOn φ U z) = z :=
    fun z hz => ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  refine ⟨h1, fun z hz => ?_⟩
  obtain ⟨hm, he⟩ := h1 z hz
  set w := Function.invFunOn φ U z
  have h2 := Koebe.deriv_ne_zero_of_injOn hU hd hi hm
  have hO : IsOpen (φ '' U) := open_image' hU hd hi hU Subset.rfl
  refine
    (HasDerivAt.of_local_left_inverse (f := φ) (f' := deriv φ w) ?_ ?_ h2
        ?_).differentiableAt.differentiableWithinAt
  · rw [ContinuousAt, Filter.tendsto_def]
    intro N hN
    obtain ⟨N', hN', hNo, hwN⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hU.mem_nhds hm))
    have h3 : IsOpen (φ '' N') := open_image' hU hd hi hNo fun x hx => (hN' hx).2
    refine mem_of_superset (h3.mem_nhds ⟨w, hwN, he⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h4 := h1 _ (mem_image_of_mem φ (hN' hx).2)
    rw [mem_preimage, hi h4.1 (hN' hx).2 h4.2]; exact (hN' hx).1
  · exact (hd.differentiableAt (hU.mem_nhds hm)).hasDerivAt
  · filter_upwards [hO.mem_nhds hz] with y hy using (h1 y hy).2

/-- The part of `V` at the hyperbolic distance less than `log((1+t)/(1-t))` from `φ(i)`. -/
def Tt (φ : ℂ → ℂ) (t : ℝ) : Set ℂ := φ '' {w ∈ Hp | ‖chi w‖ < t}

lemma Tt_facts {φ : ℂ → ℂ} {V : Set ℂ} (h : Conf φ V) (t : ℝ) : IsOpen (Tt φ t) ∧ IsPreconnected
    (Tt φ t) ∧
    Tt φ t ⊆ V := by
  have hTo : IsOpen {w ∈ Hp | ‖chi w‖ < t} := by
    have := chi_diff.continuousOn.isOpen_inter_preimage isOpen_Hp (isOpen_ball (x := (0 : ℂ))
        (ε := t))
    convert this using 1
    ext w; simp
  refine ⟨open_image' isOpen_Hp h.diff h.inj hTo fun _ hw => hw.1, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ (h.diff.continuousOn.mono fun _ hw => hw.1)
    have : {w ∈ Hp | ‖chi w‖ < t} = cay '' (ball 0 1 ∩ ball 0 t) := by
      ext w; constructor
      · rintro ⟨hw, h2⟩; exact ⟨chi w, ⟨chi_mem hw, by simpa using h2⟩, cay_chi hw⟩
      · rintro ⟨x, ⟨hx, h2⟩, rfl⟩; exact ⟨cay_mem hx, by rw [chi_cay hx]; simpa using h2⟩
    rw [this]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
        (cay_diff.continuousOn.mono inter_subset_left)
  · rintro _ ⟨w, hw, rfl⟩; exact h.mem hw.1

lemma cay_deriv : HasDerivAt cay (2 * I) 0 :=
  by
  have h1 : HasDerivAt (fun w : ℂ => I * (1 + w)) (I * 1) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_add 1).const_mul I
  have h2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).const_sub 1
  have h3 := h1.div h2 (by simp)
  refine h3.congr_deriv ?_
  simp; ring

/-- Growth for a conformal map of the half-plane, around `i`. -/
lemma conf_growth {ψ : ℂ → ℂ} {V : Set ℂ} (h : Conf ψ V) {t : ℝ} (ht : t < 1) {w : ℂ}
    (hw : w ∈ Hp) (hwt : ‖chi w‖ < t) : ‖ψ w - ψ I‖ ≤ 2 * ‖deriv ψ I‖ * t / (1 - t) ^ 2 :=
  by
  have h1 : DifferentiableOn ℂ (ψ ∘ cay) (ball 0 1) :=
    h.diff.comp cay_diff fun _ hz => cay_mem hz
  have h2 : InjOn (ψ ∘ cay) (ball 0 1) := h.inj.comp cay_inj fun _ hz => cay_mem hz
  have h3 : deriv (ψ ∘ cay) 0 = deriv ψ I * (2 * I) :=
    by
    have h4 : HasDerivAt ψ (deriv ψ I) (cay 0) := by
      rw [cay_zero]; exact (h.diff.differentiableAt (isOpen_Hp.mem_nhds I_mem)).hasDerivAt
    exact (HasDerivAt.comp (h₂ := ψ) (h := cay) 0 h4 cay_deriv).deriv
  have h5 := Koebe.growth h1 h2 (z := chi w) (hwt.trans ht)
  rw [h3, Function.comp, Function.comp, cay_chi hw, cay_zero, norm_mul] at h5
  have h6 : ‖(2 * I : ℂ)‖ = 2 := by simp
  rw [h6] at h5
  refine h5.trans ?_
  have h7 : 0 < 1 - t := by linarith
  have h8 : 1 - t ≤ 1 - ‖chi w‖ := by linarith
  have h9 : 0 ≤ t := (norm_nonneg _).trans hwt.le
  rw [mul_comm ‖deriv ψ I‖ 2]
  gcongr

/-- The critical points of `F_*^L` are mapped by it to some `z_m`, `m ≥ 1`. -/
lemma crit_FL {R : Root} (l : ℕ) {x : ℂ} (h : (itP R.c (R.n * l)).derivative.eval x = 0) :
    ∃ m ≥ 1, R.F^[l] x = (f R.c)^[m] 0 := by
  obtain ⟨i, hi, h2⟩ := itP_crit _ _ _ h
  refine ⟨R.n * l - i, by omega, ?_⟩
  rw [Root.F_iter, ← h2, ← Function.iterate_add_apply]; congr 1; omega

namespace Loc
variable {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀)
include L

/-- **Lemma 18.6**, for a domain `V` with a conformal parametrization `φ` by the half-plane (that
is, `V` simply
connected and not the plane, by the Riemann mapping theorem): if `V` does not meet the closure of
`{z_m : m ≥ 1}` and
`Ψ(y₀) ∈ V`, then `Ψ'(y₀) ≠ 0` and `Ψ` has a holomorphic inverse branch on `V` with the value `y₀`
at `Ψ(y₀)`. -/
theorem lemma_18_6 {V : Set ℂ} (hV : ∃ φ, Conf φ V) (hdis : Disjoint V (closure {z | ∃ m ≥ 1, z =
    (f R.c)^[m] 0}))
    {y₀ : ℂ} (hy : c.psi y₀ ∈ V) : deriv c.psi y₀ ≠ 0 ∧
      ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ V ∧ Λ (c.psi y₀) = y₀ ∧ ∀ z ∈ V, c.psi (Λ z) = z := by
  obtain ⟨φ₀, hφ₀⟩ := hV
  obtain ⟨φ, hφ, hφI⟩ := hφ₀.exists_center hy
  obtain ⟨hΨ, -⟩ := L.prop_18_4b
  -- the inverse branch of `F^l`
  have key : ∀ l : ℕ, Big C j₀ l → ‖y₀‖ < l / 4000 → deriv c.psi y₀ ≠ 0 ∧ ∃ ψ : ℂ → ℂ, (∃ V',
      Conf ψ V') ∧
      (∀ w ∈ Hp, R.F^[l] (ψ w) = φ w) ∧ ψ I = c.psi (y₀ + l) ∧
      ‖deriv ψ I‖ * ‖deriv c.psi y₀‖ = ‖deriv φ I‖ * ‖deriv c.psi (y₀ + l)‖ := by
    intro l hl hyl
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hl
    have hP : ∀ z, (itP R.c (R.n * l)).eval z = R.F^[l] z := fun z => by rw [itP_eval, Root.F_iter]
    have hp : (itP R.c (R.n * l)).eval (c.psi (y₀ + l)) = c.psi y₀ := by rw [hP, L.psi_iter]
    have hne : ∀ x, (itP R.c (R.n * l)).eval x ∈ V → (itP R.c (R.n * l)).derivative.eval x ≠ 0 := by
      intro x hx h0
      obtain ⟨m, hm, h1⟩ := crit_FL l h0
      rw [hP] at hx
      exact disjoint_left.1 hdis hx (subset_closure ⟨m, hm, h1⟩)
    obtain ⟨ψ, h1, h2, h3⟩ := lift_component (itP R.c (R.n * l))
        (by rw [itP_natDegree]; positivity) hφ
      (p := c.psi (y₀ + l)) (by rw [hp]; exact hy) (fun x hx => hne x (of_mem_comp hx))
    rw [hp, ← hφI, hφ.inv_map I_mem] at h3
    set P := itP R.c (R.n * l)
    set p := c.psi (y₀ + l)
    have d1 : deriv c.psi y₀ = P.derivative.eval p * deriv c.psi (y₀ + l) := by
      have a1 : c.psi = fun y => P.eval (c.psi (y + l)) := by funext y; rw [hP, L.psi_iter]
      have a2 : HasDerivAt (fun y => c.psi (y + l)) (deriv c.psi (y₀ + l)) y₀ :=
        (hΨ (y₀ + l)).hasDerivAt.comp_add_const y₀ l
      have a3 := HasDerivAt.comp (h₂ := fun z => P.eval z) (h := fun y => c.psi (y + l))
          y₀ (P.hasDerivAt p) a2
      have a4 : deriv c.psi y₀ = deriv (fun y => P.eval (c.psi (y + l))) y₀ := by rw [← a1]
      rw [a4]; exact a3.deriv
    have d2 : deriv φ I = P.derivative.eval p * deriv ψ I := by
      have a1 : HasDerivAt ψ (deriv ψ I) I := (h1.diff.differentiableAt (isOpen_Hp.mem_nhds
          I_mem)).hasDerivAt
      have a2 := HasDerivAt.comp (h₂ := fun z => P.eval z) (h := ψ) I (P.hasDerivAt (ψ I)) a1
      rw [h3] at a2
      refine (a2.congr_of_eventuallyEq ?_).deriv
      filter_upwards [isOpen_Hp.mem_nhds I_mem] with w hw
      exact (h2 w hw).symm
    have hmem : y₀ + l ∈ ball (l : ℂ) (l / 2000) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; linarith
    have d3 : deriv c.psi (y₀ + l) ≠ 0 := by
      have h5 := ((L.prop_18_4c hl).2 _ hmem).1
      have h6 := norm_pos_iff.2 (L.he n1)
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le (by positivity) h5
    refine ⟨?_, ψ, ⟨_, h1⟩, fun w hw => by rw [← hP]; exact h2 w hw, h3, ?_⟩
    · rw [d1]; exact mul_ne_zero (hne p (by rw [hp]; exact hy)) d3
    · rw [d1, d2, norm_mul, norm_mul]; ring
  have hd0 : deriv c.psi y₀ ≠ 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4000 * ‖y₀‖)
    obtain ⟨l, hl, h⟩ := exists_big C j₀ N
    have : (N : ℝ) ≤ l := by exact_mod_cast hl
    exact (key l h (by linarith)).1
  refine ⟨hd0, ?_⟩
  set z₀ := c.psi y₀ with hz₀
  -- the branch on `Tt φ t`
  have branch : ∀ t : ℝ, 0 < t → t < 1 → ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (Tt φ t) ∧ Λ z₀ = y₀ ∧
      ∀ z ∈ Tt φ t, c.psi (Λ z) = z := by
    intro t ht0 ht1
    set K := ‖deriv φ I‖ / ‖deriv c.psi y₀‖ with hK
    have hd0' := norm_pos_iff.2 hd0
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4000 * ‖y₀‖) (16000 * (2 * K * t / (1 - t) ^ 2)))
    obtain ⟨l, hl, h⟩ := exists_big C j₀ N
    have hNl : (N : ℝ) ≤ l := by exact_mod_cast hl
    have hyl : ‖y₀‖ < l / 4000 := by have := (le_max_left _ _).trans_lt hN; linarith
    have hKl : 2 * K * t / (1 - t) ^ 2 < l / 16000 :=
      by have := (le_max_right _ _).trans_lt hN; linarith
    obtain ⟨-, ψ, ⟨V', hψ⟩, h2, h3, h4⟩ := key l h hyl
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num h
    have hl0 : (0 : ℝ) < l := by linarith
    -- the disk on which `Ψ` is univalent
    set U := ball (y₀ + l) ((l : ℝ) / 4000) with hU
    have hUs : U ⊆ ball (l : ℂ) (l / 2000) := fun x hx => by
      rw [hU, mem_ball, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm]
      have : x - l = (x - (y₀ + l)) + y₀ := by ring
      rw [this]; refine (norm_add_le _ _).trans_lt ?_; linarith
    have hUi : InjOn c.psi U := (L.prop_18_4c h).1.mono hUs
    obtain ⟨g1, g2⟩ := inv_holo isOpen_ball hΨ.differentiableOn hUi
    have hq := (koebe_disk (f := c.psi) (a := y₀ + l) (ρ := l / 4000) (by positivity)
        hΨ.differentiableOn hUi).1
    have hsub : ∀ w ∈ Hp, ‖chi w‖ < t → ψ w ∈ c.psi '' U := by
      intro w hw hwt
      refine hq ?_
      rw [mem_ball, dist_eq_norm, ← h3]
      have h5 := conf_growth hψ ht1 hw hwt
      have h6 : ‖deriv ψ I‖ = K * ‖deriv c.psi (y₀ + l)‖ := by
        rw [hK]; field_simp; exact h4
      have hmem : y₀ + l ∈ ball (l : ℂ) (l / 2000) := hUs (mem_ball_self (by positivity))
      have h7 : 0 < ‖deriv c.psi (y₀ + l)‖ := by
        have h5 := ((L.prop_18_4c h).2 _ hmem).1
        have h6 := norm_pos_iff.2 (L.he n1)
        exact lt_of_lt_of_le (by positivity) h5
      rw [h6] at h5
      refine h5.trans_lt ?_
      have e1 : 2 * (K * ‖deriv c.psi (y₀ + l)‖) * t / (1 - t) ^ 2
          = 2 * K * t / (1 - t) ^ 2 * ‖deriv c.psi (y₀ + l)‖ := by ring
      have e2 : (l : ℝ) / 4000 * ‖deriv c.psi (y₀ + l)‖ / 4 = l / 16000 * ‖deriv c.psi (y₀ + l)‖
          := by ring
      rw [e1, e2]; exact mul_lt_mul_of_pos_right hKl h7
    have hT : ∀ z ∈ Tt φ t, Conf.inv φ z ∈ Hp ∧ ‖chi (Conf.inv φ z)‖ < t ∧ φ (Conf.inv φ z) = z :=
        by
      rintro _ ⟨w, hw, rfl⟩
      rw [hφ.inv_map hw.1]; exact ⟨hw.1, hw.2, rfl⟩
    refine ⟨fun z => Function.invFunOn c.psi U (ψ (Conf.inv φ z)) - l, ?_, ?_, ?_⟩
    · refine DifferentiableOn.sub_const ?_ _
      refine g2.comp (hψ.diff.comp (hφ.inv_diff.mono (Tt_facts hφ t).2.2) fun z hz => (hT z hz).1)
          fun z hz => ?_
      exact hsub _ (hT z hz).1 (hT z hz).2.1
    · have h5 : Conf.inv φ z₀ = I := by rw [← hφI]; exact hφ.inv_map I_mem
      have hmem : y₀ + l ∈ U := mem_ball_self (by positivity)
      have h6 := g1 _ (mem_image_of_mem c.psi hmem)
      dsimp only
      rw [h5, h3, hUi h6.1 hmem h6.2]; ring
    · intro z hz
      obtain ⟨a1, a2, a3⟩ := hT z hz
      have h6 := g1 _ (hsub _ a1 a2)
      dsimp only
      rw [← L.psi_iter l, sub_add_cancel, h6.2, h2 _ a1, a3]
  choose! Λ hΛ1 hΛ2 hΛ3 using branch
  -- two branches agree
  have hz0T : ∀ t, 0 < t → z₀ ∈ Tt φ t := fun t ht => ⟨I, ⟨I_mem, by rw [chi_I]; simpa using ht⟩,
      hφI⟩
  have agree : ∀ s t, 0 < s → s ≤ t → t < 1 → EqOn (Λ s) (Λ t) (Tt φ s) := by
    intro s t hs hst ht
    have ht0 := hs.trans_le hst
    have hsub : Tt φ s ⊆ Tt φ t := image_mono fun w hw => ⟨hw.1, hw.2.trans_le hst⟩
    obtain ⟨To, Tc, -⟩ := Tt_facts hφ s
    refine ((hΛ1 s hs (hst.trans_lt ht)).analyticOnNhd To).eqOn_of_preconnected_of_eventuallyEq
      (((hΛ1 t ht0 ht).mono hsub).analyticOnNhd To) Tc (hz0T s hs) ?_
    -- `Ψ` is injective near `y₀`
    have hst' : HasStrictDerivAt c.psi (deriv c.psi y₀) y₀ :=
      (hΨ.analyticAt y₀).hasStrictDerivAt
    obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 y₀, InjOn c.psi U := by
      have e := hst'.hasStrictFDerivAt_equiv hd0
      refine ⟨(e.toOpenPartialHomeomorph c.psi).source, (e.toOpenPartialHomeomorph
          c.psi).open_source.mem_nhds
        e.mem_toOpenPartialHomeomorph_source, ?_⟩
      have := (e.toOpenPartialHomeomorph c.psi).injOn
      rwa [e.toOpenPartialHomeomorph_coe] at this
    have c1 : ContinuousAt (Λ s) z₀ := ((hΛ1 s hs (hst.trans_lt ht)).differentiableAt (To.mem_nhds
        (hz0T s hs))).continuousAt
    have c2 : ContinuousAt (Λ t) z₀ :=
      ((hΛ1 t ht0 ht).differentiableAt ((Tt_facts hφ t).1.mem_nhds (hz0T t ht0))).continuousAt
    rw [ContinuousAt, hΛ2 s hs (hst.trans_lt ht)] at c1
    rw [ContinuousAt, hΛ2 t ht0 ht] at c2
    filter_upwards [c1 hU, c2 hU, To.mem_nhds (hz0T s hs)] with z h1 h2 h3
    exact hUi h1 h2 (by rw [hΛ3 s hs (hst.trans_lt ht) z h3, hΛ3 t ht0 ht z (hsub h3)])
  -- gluing
  set τ : ℂ → ℝ := fun z => (1 + ‖chi (Conf.inv φ z)‖) / 2 with hτ
  have hτ1 : ∀ z ∈ V, 0 < τ z ∧ τ z < 1 ∧ z ∈ Tt φ (τ z) := fun z hz => by
    have h1 : ‖chi (Conf.inv φ z)‖ < 1 := by simpa using chi_mem (hφ.inv_mem hz)
    have h0 := norm_nonneg (chi (Conf.inv φ z))
    exact ⟨by simp only [hτ]; linarith, by simp only [hτ]; linarith, _, ⟨hφ.inv_mem hz,
        by simp only [hτ]; linarith⟩, hφ.map_inv hz⟩
  refine ⟨fun z => Λ (τ z) z, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hτ1 z hz
    have hTo := (Tt_facts hφ (τ z)).1
    have h1 := (hΛ1 _ a1 a2).differentiableAt (hTo.mem_nhds a3)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hTo.mem_nhds a3] with w hw
    obtain ⟨b1, b2, b3⟩ := hτ1 w ((Tt_facts hφ (τ z)).2.2 hw)
    rcases le_total (τ w) (τ z) with h | h
    · exact agree _ _ b1 h a2 b3
    · exact (agree _ _ a1 h b2 hw).symm
  · obtain ⟨a1, a2, a3⟩ := hτ1 z₀ hy
    exact hΛ2 _ a1 a2
  · obtain ⟨a1, a2, a3⟩ := hτ1 z hz
    exact hΛ3 _ a1 a2 z a3

end Loc

/--
The estimates of Section 16 at `v = 0` with a smaller error `δ`: Lemma 16.7(a) and Proposition
16.5(a) on `|x| ≤ 4`.
-/
def Fine (c : Comp) (δ : ℝ) (J : ℕ) : Prop :=
  ∀ l, J ≤ l → Est c l 0 δ ∧ ∀ x : ℂ, ‖x‖ ≤ 4 → ‖l * c.D l 0 x - g 0 x‖ ≤ δ

theorem exists_fine {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J k₀ : ℕ, ∀ i, k₀ ≤ (S i).k → Fine (S i) δ J := by
  obtain ⟨k₁, j₁, hj₁, h1⟩ := exists_est H hδ
  obtain ⟨k₂, j₂, hj₂, h2⟩ := prop_16_5a H Real.pi_pos (by linarith [Real.pi_pos]) 4 hδ
  refine ⟨max j₁ j₂, max k₁ k₂, fun i hi l hl => ?_⟩
  simp only [max_le_iff] at hi hl
  refine ⟨(h1 i hi.1 l hl.1 0 (by simp [cw_pos.le])).2, fun x hx => ?_⟩
  have := (h2 i hi.2 l hl.2 0 (by simp; linarith [Real.pi_pos])).2.2 x hx
  simpa using this

/-- A bound for `2 g₀` and its derivative on `|x| ≤ 4`. -/
noncomputable def Cg7 : ℝ := 2 * Real.exp (8 * π) + 2

lemma g0_bound {x : ℂ} (hx : ‖x‖ ≤ 4) :
    ‖exp (2 * π * I * x)‖ ≤ Real.exp (8 * π) ∧
      Real.exp (-(8 * π)) ≤ ‖exp (2 * π * I * x)‖ ∧
        ‖g 0 x‖ ≤ Real.exp (8 * π) ∧ Real.exp (-(8 * π)) / (2 * π) ≤ ‖g 0 x‖ :=
  by
  have hpi := Real.pi_gt_three
  have h1 := (abs_le.1 ((abs_im_le_norm x).trans hx))
  have h2 : ‖exp (2 * π * I * x)‖ ≤ Real.exp (8 * π) := by
    rw [norm_exp_tpi, Real.exp_le_exp]; nlinarith
  have h3 : Real.exp (-(8 * π)) ≤ ‖exp (2 * π * I * x)‖ := by
    rw [norm_exp_tpi, Real.exp_le_exp]; nlinarith
  have h4 : ‖g 0 x‖ = ‖exp (2 * π * I * x)‖ / (2 * π) := by
    rw [g_zero, norm_div, norm_neg, norm_tpi]
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [h4, div_le_iff₀ (by positivity)]
    have := Real.exp_pos (8 * π); nlinarith
  · rw [h4]; gcongr

lemma Cg7_ge : 2 ≤ Cg7 := by unfold Cg7; linarith [Real.exp_pos (8 * π)]

lemma g0_diff : Differentiable ℂ (g 0) := by unfold g; fun_prop

lemma g0_deriv (x : ℂ) : HasDerivAt (fun x => 2 * g 0 x) (-2 * exp (2 * π * I * x)) x :=
  by
  have h1 : (fun x => 2 * g 0 x) = fun x => 2 * (-exp (2 * π * I * x) / (2 * π * I)) := by
    funext x; rw [g_zero]
  rw [h1]
  have h2 :
    HasDerivAt (fun x : ℂ => exp (2 * π * I * x)) (exp (2 * π * I * x) * (2 * π * I)) x :=
    by
    have h3 : HasDerivAt (fun x : ℂ => 2 * π * I * x) (2 * π * I) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π * I : ℂ)
    exact h3.cexp
  refine ((h2.neg.div_const (2 * π * I)).const_mul 2).congr_deriv ?_
  have := tpi_ne
  field_simp

/-- `2l` steps in the chart at the turn `l` follow the flow of `g₀` for the time 2. -/
lemma follow {c : Comp} {δ : ℝ} {l : ℕ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hD : ∀ x : ℂ, ‖x‖ ≤ 4 → ‖l * c.D l 0 x - g 0 x‖ ≤ δ)
    (hsm : Real.exp Cg7 * (2 * δ + Cg7 ^ 2 / (2 * l)) ≤ 1 / 1000) {X : ℝ → ℂ}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (2 * g 0 (X s)) (Icc 0 1) s)
    (hXb : ∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ 3) (m : ℕ) (hm : m ≤ 2 * l) :
    ‖(fun x => x + c.D l 0 x)^[m] (X 0) - X (m / (2 * l))‖ ≤ 1 / 1000 :=
  by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hC := Cg7_ge
  have hnh : ∀ y ∈ pathNhd X 1 (2 * (1 / 8)), ‖y‖ ≤ 4 :=
    by
    intro y hy
    obtain ⟨t, ht, h1⟩ := hy
    have := norm_le_norm_add_norm_sub' y (X t)
    have := hXb t ht
    linarith
  have :=
    lemma_16_1a (x := X) (g := fun x => 2 * g 0 x) (G := fun x => x + c.D l 0 x) (s₁ := 1)
      (ϱ := 1 / 8) (Cg := Cg7) (η := 2 * δ) (d₀ := 0) (N := 2 * l) (U := univ) isOpen_univ
      le_rfl (by linarith) hX (subset_univ _) (g0_diff.const_mul 2).differentiableOn
      (by linarith)
      (fun y hy => by
        rw [norm_mul, Complex.norm_ofNat]; have := (g0_bound (hnh y hy)).2.2.1; unfold Cg7;
            linarith)
      (fun y hy => by
        rw [(g0_deriv y).deriv, norm_mul]
        have := (g0_bound (hnh y hy)).1
        have e : ‖(-2 : ℂ)‖ = 2 := by norm_num
        rw [e]; unfold Cg7; linarith)
      (by linarith)
      (fun y hy => by
        have h1 := hD y (hnh y hy)
        have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
        have e :
          y + c.D l 0 y - y - 2 * g 0 y / ((2 * l : ℝ) : ℂ) = (l * c.D l 0 y - g 0 y) / l :=
          by push_cast; field_simp; ring
        rw [e, norm_div, Complex.norm_natCast, mul_div_mul_left _ _ two_ne_zero]
        exact div_le_div_of_nonneg_right h1 hl0.le)
      (y₀ := X 0) (by simp) (by rw [zero_add]; linarith) m
      (by rw [mul_one]; exact_mod_cast hm)
  rw [zero_add] at this
  exact this.trans hsm

/-- The sum of the step integrals along `m` steps in the chart at the turn `l`. -/
lemma sum_steps :
    ∃ K : ℝ,
      0 < K ∧
        ∀ (c : Comp) (l : ℕ) (δ : ℝ),
          Differentiable ℂ (c.F 0) →
            c.e l 0 ≠ 0 →
              K ≤ l →
                δ ≤ Real.exp (-(8 * π)) / (4 * π) →
                  (∀ x : ℂ, ‖x‖ ≤ 4 → ‖l * c.D l 0 x - g 0 x‖ ≤ δ) →
                    ∀ (x : ℂ) (M : ℕ),
                      M ≤ 2 * l →
                        (∀ m ≤ M, ‖(fun x => x + c.D l 0 x)^[m] x‖ ≤ 7 / 2) →
                          ‖c.A l 0 (c.ch l 0 ((fun x => x + c.D l 0 x)^[M] x)) -
                                  c.A l 0 (c.ch l 0 x) -
                                M‖ ≤
                            K / l :=
  by
  obtain ⟨C, hC, h6⟩ := lemma_16_6
  set M₁ := Real.exp (8 * π) + 1 with hM₁
  have hM0 : 1 ≤ M₁ := by rw [hM₁]; linarith [Real.exp_pos (8 * π)]
  refine
    ⟨128 * C * M₁ ^ 2 + 64 * M₁, by positivity, fun c l δ hF he hl hδ hD x M hM hx => ?_⟩
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  have hpi := Real.pi_gt_three
  have hen := norm_pos_iff.2 he
  have hexp1 : Real.exp (-(8 * π)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hδ1 : δ ≤ 1 := hδ.trans (by rw [div_le_one (by positivity)]; linarith)
  have cp : ∀ z, c.ch l 0 ((z - c.u l 0) / c.e l 0) = z := fun z => by
    rw [Comp.ch]
    field_simp
    ring
  have cF : ∀ x, c.F 0 (c.ch l 0 x) = c.ch l 0 (x + c.D l 0 x) := fun x => by
    rw [Comp.D, Comp.ch, Comp.ch]; field_simp; ring
  have hDb : ∀ x : ℂ, ‖x‖ ≤ 4 → ‖c.D l 0 x‖ ≤ M₁ / l := fun x hx =>
    by
    rw [le_div_iff₀ hl0]
    have h1 := norm_le_norm_add_norm_sub' (l * c.D l 0 x) (g 0 x)
    rw [norm_mul, Complex.norm_natCast] at h1
    have h2 := (g0_bound hx).2.2.1
    have h3 := hD x hx
    rw [hM₁]; linarith
  have hD0 : ∀ x : ℂ, ‖x‖ ≤ 4 → c.D l 0 x ≠ 0 := fun x hx h0 =>
    by
    have h1 := hD x hx
    rw [h0, mul_zero, zero_sub, norm_neg] at h1
    have h2 := (g0_bound hx).2.2.2
    have h3 : Real.exp (-(8 * π)) / (4 * π) < Real.exp (-(8 * π)) / (2 * π) := by
      have := Real.exp_pos (-(8 * π)); gcongr; linarith
    linarith
      -- a primitive of `ω` on the disk `|x| < 4` of the chart
  set U : Set ℂ := ball (c.u l 0) (4 * ‖c.e l 0‖) with hU
  have hUm : ∀ x : ℂ, ‖x‖ < 4 → c.ch l 0 x ∈ U := fun x hx => by
    rw [hU, mem_ball, dist_eq_norm, Comp.ch, add_sub_cancel_left, norm_mul]; nlinarith
  have hUi : ∀ z ∈ U, ‖(z - c.u l 0) / c.e l 0‖ < 4 := fun z hz =>
    by
    rw [hU, mem_ball, dist_eq_norm] at hz
    rw [norm_div, div_lt_iff₀ hen]; exact hz
  have hFne : ∀ z ∈ U, c.F 0 z ≠ z := fun z hz h0 =>
    by
    refine hD0 _ (hUi z hz).le ?_
    rw [Comp.D, cp, h0, sub_self, zero_div]
  have hod := om_diffOn isOpen_ball hF.differentiableOn hFne
  obtain ⟨Φ, hΦ⟩ := exists_primitive (convex_ball _ _) isOpen_ball hod
  have hseg : ∀ z ∈ U, ∀ w ∈ U, segInt (om (c.F 0)) z w = Φ w - Φ z := fun z hz w hw =>
    segInt_eq (convex_ball _ _) hod.continuousOn hΦ hz hw
  have huU : c.u l 0 ∈ U := mem_ball_self (by positivity)
  have hA : ∀ x : ℂ, ‖x‖ < 4 → c.A l 0 (c.ch l 0 x) = Φ (c.ch l 0 x) - Φ (c.u l 0) :=
    fun x hx => hseg _ huU _ (hUm x hx)
  have hη : 8 * M₁ / l ≤ 1 / 8 := by
    rw [div_le_iff₀ hl0]
    have : 0 < 128 * C * M₁ ^ 2 := by positivity
    linarith
      -- one step
  have step :
    ∀ x : ℂ,
      ‖x‖ ≤ 7 / 2 →
        ‖x + c.D l 0 x‖ ≤ 7 / 2 →
          ‖Φ (c.ch l 0 (x + c.D l 0 x)) - Φ (c.ch l 0 x) - 1‖ ≤ 64 * C * M₁ ^ 2 / l ^ 2 :=
    by
    intro x hx hx'
    have :=
      h6 (c.F 0) (c.ch l 0 x) (‖c.e l 0‖ / 8) (8 * M₁ / l) (by positivity) hη
        hF.differentiableOn (fun z hz => ?_) (hFne _ (hUm x (by linarith)))
    · rw [cF, hseg _ (hUm x (by linarith)) _ (hUm _ (by linarith))] at this
      refine this.trans (le_of_eq ?_); field_simp; ring
    · set y := (z - c.u l 0) / c.e l 0 with hy
      have hz' : c.ch l 0 y = z := cp z
      have h1 : ‖y‖ ≤ 4 :=
        by
        rw [mem_ball, dist_eq_norm, ← hz', Comp.ch, Comp.ch] at hz
        have e : c.u l 0 + c.e l 0 * y - (c.u l 0 + c.e l 0 * x) = c.e l 0 * (y - x) := by
          ring
        rw [e, norm_mul] at hz
        have h2 : ‖y - x‖ < 1 / 8 := by by_contra h; push Not at h; nlinarith
        have := norm_le_norm_add_norm_sub' y x; linarith
      have h2 : c.F 0 z - z = c.e l 0 * c.D l 0 y := by rw [← hz', cF, Comp.ch, Comp.ch]; ring
      rw [h2, norm_mul]
      calc
        _ ≤ ‖c.e l 0‖ * (M₁ / l) := mul_le_mul_of_nonneg_left (hDb y h1) hen.le
        _ = _ := by field_simp
  have total :
    ∀ m ≤ M,
      ‖Φ (c.ch l 0 ((fun x => x + c.D l 0 x)^[m] x)) - Φ (c.ch l 0 x) - m‖ ≤
        m * (64 * C * M₁ ^ 2 / l ^ 2) :=
    by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 :=
        step _ (hx m (by omega))
          (by have := hx (m + 1) hm; rwa [Function.iterate_succ_apply'] at this)
      rw [Function.iterate_succ_apply']
      set y := (fun x => x + c.D l 0 x)^[m] x
      have e :
        Φ (c.ch l 0 (y + c.D l 0 y)) - Φ (c.ch l 0 x) - ((m + 1 : ℕ) : ℂ) =
          (Φ (c.ch l 0 (y + c.D l 0 y)) - Φ (c.ch l 0 y) - 1) +
            (Φ (c.ch l 0 y) - Φ (c.ch l 0 x) - m) :=
        by push_cast; ring
      rw [e]; refine (norm_add_le _ _).trans ?_
      push_cast; linarith
  rw [hA _ (by linarith [hx M le_rfl]),
    hA x (by have := hx 0 (Nat.zero_le _); simp at this; linarith)]
  have h1 := total M le_rfl
  have e : ∀ a b d : ℂ, a - d - (b - d) - M = a - b - M := fun a b d => by ring
  rw [e]
  refine h1.trans ?_
  have h2 : (M : ℝ) ≤ 2 * l := by exact_mod_cast hM
  calc
    (M : ℝ) * (64 * C * M₁ ^ 2 / l ^ 2) ≤ 2 * l * (64 * C * M₁ ^ 2 / l ^ 2) := by gcongr
    _ = 128 * C * M₁ ^ 2 / l := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

/-! ### The flow in the coordinate `ϖ = exp(-2πix)` -/

/-- The bound on the lift. -/
lemma path_norm {w : ℂ} (h1 : 1 / 12000 ≤ |w.im|) (h2 : ‖w‖ ≤ 4) :
    ‖I * Complex.log w / (2 * π)‖ ≤ 5 / 2 :=
  by
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have h3 : 1 / 12000 ≤ ‖w‖ := h1.trans (abs_im_le_norm w)
  have h4 : |Real.log ‖w‖| ≤ 12 := by
    rw [abs_le]
    have he : (12000 : ℝ) ≤ Real.exp 12 :=
      by
      have a1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have a2 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [a2]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a1 12)
    constructor
    · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      refine le_trans ?_ he
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    · rw [Real.log_le_iff_le_exp (by linarith)]; linarith
  have h5 : ‖Complex.log w‖ ≤ 12 + π :=
    by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    exact add_le_add h4 (Complex.abs_arg_le_pi w)
  have e : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [norm_div, norm_mul, norm_I, one_mul, e, div_le_iff₀ (by positivity)]
  linarith

/-- The lift of the segment `ϖ₀ + [0,2]` that passes above 0, and its ends. -/
lemma path_low {x₀ : ℂ} (hx : ‖x₀ - (-1 / 2)‖ < 1 / 200)
    (him : 1 / 12000 ≤ (exp (-(2 * π * I * x₀))).im)
    (hn : ‖exp (-(2 * π * I * x₀)) + 1‖ ≤ 1 / 1000) :
    ∃ X : ℝ → ℂ,
      X 0 = x₀ ∧
        ‖X 1‖ ≤ 1 / 1000 ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ 3) ∧
            ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (2 * g 0 (X s)) (Icc 0 1) s :=
  by
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set ϖ := exp (-(2 * π * I * x₀)) with hϖ
  have him' : ∀ s : ℝ, (ϖ + 2 * s).im = ϖ.im := fun s => by simp
  have hsl : ∀ s : ℝ, ϖ + 2 * s ∈ slitPlane := fun s => Or.inr (by rw [him']; linarith)
  refine
    ⟨fun s => I * Complex.log (ϖ + 2 * s) / (2 * π), ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · -- the start
    have hre : -1 / 2 - 1 / 200 < x₀.re ∧ x₀.re < -1 / 2 + 1 / 200 :=
      by
      have h1 := (abs_lt.1 ((abs_re_le_norm _).trans_lt hx))
      have e : (x₀ - (-1 / 2)).re = x₀.re + 1 / 2 := by simp; norm_num
      rw [e] at h1; constructor <;> linarith [h1.1, h1.2]
    have him2 : (-(2 * π * I * x₀)).im = -(2 * π * x₀.re) := by simp
    have h3 : (-(2 * π * I * x₀)).im ≤ π :=
      by
      rw [him2]
      by_contra h; push Not at h
      have h4 : ϖ.im = Real.exp (-(2 * π * I * x₀)).re * Real.sin (-(2 * π * x₀.re)) := by
        rw [hϖ, Complex.exp_im, him2]
      have h5 : Real.sin (-(2 * π * x₀.re)) ≤ 0 :=
        by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by linarith)
      have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(2 * π * I * x₀)).re).le h5
      rw [← h4] at this; linarith
    have h6 : Complex.log ϖ = -(2 * π * I * x₀) :=
      Complex.log_exp (by rw [him2]; nlinarith) h3
    simp only [ofReal_zero, mul_zero, add_zero]
    rw [h6]; field_simp
    linear_combination (-x₀) * I_sq
  · have h1 := Complex.norm_log_one_add_half_le_self (z := ϖ + 1) (by linarith)
    have e : ϖ + 2 * (1 : ℝ) = 1 + (ϖ + 1) := by push_cast; ring
    have e2 : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    dsimp only
    rw [e, norm_div, norm_mul, norm_I, one_mul, e2, div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : ‖ϖ + 2 * s‖ ≤ 4 :=
      by
      have e : ϖ + 2 * s = (ϖ + 1) + ((2 * s - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e]; refine (norm_add_le _ _).trans ?_
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    exact
      (path_norm (by rw [him', abs_of_pos (by linarith)]; exact him) h1).trans (by norm_num)
  · have h1 : HasDerivAt (fun s : ℝ => ϖ + 2 * (s : ℂ)) (2 * 1) s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 : ℂ)).const_add ϖ
    have h2 := ((h1.clog_real (hsl s)).const_mul I).div_const (2 * π : ℂ)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    have hne := slitPlane_ne_zero (hsl s)
    have h3 : exp (2 * π * I * (I * Complex.log (ϖ + 2 * s) / (2 * π))) = (ϖ + 2 * s)⁻¹ :=
      by
      have e :
        2 * π * I * (I * Complex.log (ϖ + 2 * s) / (2 * π)) = -Complex.log (ϖ + 2 * s) := by
        field_simp; linear_combination Complex.log (ϖ + 2 * s) * I_sq
      rw [e, Complex.exp_neg, Complex.exp_log hne]
    rw [g_zero, h3]
    have := I_ne_zero
    field_simp
    linear_combination I_sq

/-- The lift of the segment `ϖ₀ + [0,2]` that passes below 0, and its ends. -/
lemma path_up {x₀ : ℂ} (hx : ‖x₀ - (-1 / 2)‖ < 1 / 200)
    (him : (exp (-(2 * π * I * x₀))).im ≤ -(1 / 12000))
    (hn : ‖exp (-(2 * π * I * x₀)) + 1‖ ≤ 1 / 1000) :
    ∃ X : ℝ → ℂ,
      X 0 = x₀ ∧
        ‖X 1 + 1‖ ≤ 1 / 1000 ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ 3) ∧
            ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (2 * g 0 (X s)) (Icc 0 1) s :=
  by
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set ϖ := exp (-(2 * π * I * x₀)) with hϖ
  have him' : ∀ s : ℝ, (-(ϖ + 2 * s)).im = -ϖ.im := fun s => by simp
  have hsl : ∀ s : ℝ, -(ϖ + 2 * s) ∈ slitPlane := fun s => Or.inr (by rw [him']; linarith)
  refine
    ⟨fun s => I * Complex.log (-(ϖ + 2 * s)) / (2 * π) - 1 / 2, ?_, ?_, fun s hs => ?_,
      fun s hs => ?_⟩
  · have hre : -1 / 2 - 1 / 200 < x₀.re ∧ x₀.re < -1 / 2 + 1 / 200 :=
      by
      have h1 := (abs_lt.1 ((abs_re_le_norm _).trans_lt hx))
      have e : (x₀ - (-1 / 2)).re = x₀.re + 1 / 2 := by simp; norm_num
      rw [e] at h1; constructor <;> linarith [h1.1, h1.2]
    have him2 : (-(2 * π * I * (x₀ + 1 / 2))).im = -(2 * π * (x₀.re + 1 / 2)) := by simp
    have h5 : -ϖ = exp (-(2 * π * I * (x₀ + 1 / 2))) :=
      by
      have : -(2 * π * I * (x₀ + 1 / 2)) = -(2 * π * I * x₀) - π * I := by ring
      rw [this, Complex.exp_sub, Complex.exp_pi_mul_I, hϖ]; ring
    have h6 : Complex.log (-ϖ) = -(2 * π * I * (x₀ + 1 / 2)) := by
      rw [h5]; exact Complex.log_exp (by rw [him2]; nlinarith) (by rw [him2]; nlinarith)
    simp only [ofReal_zero, mul_zero, add_zero]
    rw [h6]; field_simp
    linear_combination (-(2 * x₀ + 1)) * I_sq
  · have h1 := Complex.norm_log_one_add_half_le_self (z := ϖ + 1) (by linarith)
    have e : -(ϖ + 2 * (1 : ℝ)) = -(1 + (ϖ + 1)) := by push_cast; ring
    have e2 : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    set w := 1 + (ϖ + 1) with hw
    have hwim : w.im < 0 := by simp [hw]; linarith
    have hw0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    have h7 : Complex.log (-w) = Complex.log w + π * I :=
      by
      have h8 : -w = exp (Complex.log w + π * I) := by
        rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_pi_mul_I]; ring
      have h9 : (Complex.log w + π * I).im = arg w + π := by simp [Complex.log_im]
      have h10 := Complex.arg_neg_iff.2 hwim
      have h11 := Complex.neg_pi_lt_arg w
      conv_lhs => rw [h8]
      exact Complex.log_exp (by rw [h9]; linarith) (by rw [h9]; linarith)
    have e3 : I * Complex.log (-w) / (2 * π) - 1 / 2 + 1 = I * Complex.log w / (2 * π) := by
      rw [h7]; field_simp; linear_combination π * I_sq
    dsimp only
    rw [e, e3, norm_div, norm_mul, norm_I, one_mul, e2, div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : ‖-(ϖ + 2 * s)‖ ≤ 4 :=
      by
      have e : ϖ + 2 * s = (ϖ + 1) + ((2 * s - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_neg, e]; refine (norm_add_le _ _).trans ?_
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    refine (norm_sub_le _ _).trans ?_
    have := path_norm (by rw [him', abs_of_pos (by linarith)]; linarith) h1
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e]; linarith
  · have h1 : HasDerivAt (fun s : ℝ => -(ϖ + 2 * (s : ℂ))) (-(2 * 1)) s :=
      (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 : ℂ)).const_add ϖ).fun_neg
    have h2 :=
      (((h1.clog_real (hsl s)).const_mul I).div_const (2 * π : ℂ)).sub_const (1 / 2)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    have hne := slitPlane_ne_zero (hsl s)
    have h3 :
      exp (2 * π * I * (I * Complex.log (-(ϖ + 2 * s)) / (2 * π) - 1 / 2)) =
        -(-(ϖ + 2 * s))⁻¹ :=
      by
      have e :
        2 * π * I * (I * Complex.log (-(ϖ + 2 * s)) / (2 * π) - 1 / 2) =
          -Complex.log (-(ϖ + 2 * s)) - π * I :=
        by field_simp; linear_combination Complex.log (-(ϖ + 2 * s)) * I_sq
      rw [e, Complex.exp_sub, Complex.exp_neg, Complex.exp_log hne, Complex.exp_pi_mul_I];
      ring
    rw [g_zero, h3]
    have := I_ne_zero
    generalize -(ϖ + 2 * (s : ℂ)) = q at hne ⊢
    field_simp
    linear_combination (-1 : ℂ) * I_sq

/--
The error in the estimates of Section 16 that the proof of Proposition 18.7 needs; it is absolute.
-/
noncomputable def δ7 : ℝ :=
  min (1 / 100000) (min (Real.exp (-(8 * π)) / (4 * π)) (Real.exp (-Cg7) / 4000))

lemma δ7_pos : 0 < δ7 := by unfold δ7; have := Real.pi_pos; positivity

private lemma exponential_step_error {l : ℕ}
    (hl1l : 1000 * Real.exp Cg7 * Cg7 ^ 2 ≤ l) (hl0 : (0 : ℝ) < l) :
    Real.exp Cg7 * (2 * δ7 + Cg7 ^ 2 / (2 * l)) ≤ 1 / 1000 := by
    have hδ3 : δ7 ≤ Real.exp (-Cg7) / 4000 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have a0 := Real.exp_pos Cg7
    have a1 : Real.exp Cg7 * δ7 ≤ 1 / 4000 := by
      calc _ ≤ Real.exp Cg7 * (Real.exp (-Cg7) / 4000) := mul_le_mul_of_nonneg_left hδ3 a0.le
        _ = _ := by rw [Real.exp_neg]; field_simp
    have a2 : Real.exp Cg7 * (Cg7 ^ 2 / (2 * l)) ≤ 1 / 2000 := by
      rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) hl0)]
      linarith
    rw [mul_add]; linarith

private lemma im_shift_bound {ϖ β y : ℂ} {l : ℕ} (hl0 : (0 : ℝ) < l)
    (q1 : ‖1 + β / l + ϖ‖ ≤ δ7) (hδ1 : δ7 ≤ 1 / 100000)
    (hβ : ‖β - y‖ ≤ (l : ℝ) / 200000) : |ϖ.im + y.im / l| ≤ 1 / 50000 := by
  have e : ϖ.im + y.im / l = (1 + β / l + ϖ).im - ((β - y) / l).im := by
    rw [Complex.div_natCast_im]; simp only [add_im, one_im, Complex.div_natCast_im,
        sub_im]; ring
  rw [e]
  have a1 := (abs_im_le_norm (1 + β / l + ϖ)).trans q1
  have a2 := abs_im_le_norm ((β - y) / l)
  have a3 : ‖(β - y) / l‖ ≤ 1 / 200000 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hl0]; linarith
  have := abs_sub (1 + β / l + ϖ).im ((β - y) / l).im
  linarith

/-- **Proposition 18.7**, with `E` and `G` written out: `y ∈ E` if `F_*^j(Ψ(y)) ∈ D₀` for some
`j`, and
`G(y) = y + ϕ(F_*^j(Ψ(y))) - j`. The constants `Y` and `C₇` do not depend on the component. -/
theorem prop_18_7 (C : ℝ) (j₀ J : ℕ) : ∃ Y C₇ : ℝ, 1 ≤ Y ∧ 0 < C₇ ∧ C₇ ≤ Y ∧ ∀ (R : Root) (c :
    Comp), Loc R c C j₀ → Fine c δ7 J → (∀ y : ℂ, Y < y.im → ∀ j : ℕ, R.F^[j] (c.psi y) ∉ R.D 0) ∧
    ∀ y : ℂ, y.im < -Y → (∃ j : ℕ, R.F^[j] (c.psi y) ∈ R.D 0) ∧ ∀ j : ℕ, R.F^[j] (c.psi y) ∈ R.D 0
    → ‖y + c.phi (R.F^[j] (c.psi y)) - j‖ ≤ C₇ / |y.im| ∧ ‖y + c.phi (R.F^[j] (c.psi y)) - j‖ ≤ 1
    := by
  obtain ⟨K, hK, hsum⟩ := sum_steps
  have hCg := Cg7_ge
  set l₁ : ℝ := 1000 * Real.exp Cg7 * Cg7 ^ 2 with hl₁
  obtain ⟨N, hN⟩ := exists_nat_gt (max l₁ K)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, (max N J) ≤ L₀ ∧ Big C j₀ L₀ := exists_big C j₀ _
  have hδ1 : δ7 ≤ 1 / 100000 := min_le_left _ _
  have hδ2 : δ7 ≤ Real.exp (-(8 * π)) / (4 * π) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ0 := δ7_pos
  set C₇ := K + 6 * |C| with hC₇
  have hC₇0 : 0 < C₇ := by positivity
  refine ⟨max (max 1 L₀) C₇, C₇, (le_max_left _ _).trans (le_max_left _ _), hC₇0,
      le_max_right _ _, fun R c L hf => ?_⟩
  have hC := L.base.C_pos
  -- the main estimate at the turn `l`
  have main : ∀ y : ℂ, max (max 1 (L₀ : ℝ)) C₇ < |y.im| → 0 ≤ y.re → y.re < 1 → ∃ l : ℕ,
      |y.im| ≤ l ∧
      (0 < y.im → ∃ x, c.psi (y - l) = c.ch l 0 x ∧ ‖x + 1‖ < 1 / 200 ∧ j₀ ≤ l) ∧
      (y.im < 0 → c.psi (y - l) ∈ R.D 0 ∧ ‖(y - l) + c.phi (c.psi (y - l))‖ ≤ C₇ / l) := by
    intro y hy hre hre1
    set h := |y.im| with hh
    have hh1 : 1 < h := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hy)
    have hhL : (L₀ : ℝ) < h := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hy)
    set l := ⌈4000 * h⌉₊ with hl
    have l1 : 4000 * h ≤ l := Nat.le_ceil _
    have l2 : (l : ℝ) ≤ 8000 * h := by
      have := Nat.ceil_lt_add_one (a := 4000 * h) (by linarith)
      linarith
    have hL₀l : L₀ ≤ l := by exact_mod_cast (by linarith : (L₀ : ℝ) ≤ l)
    have hbig := hL₀.2.mono hL₀l
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hbig
    have hl0 : (0 : ℝ) < l := by linarith
    have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
    have hNl : (N : ℝ) ≤ l := by exact_mod_cast ((le_max_left N J).trans hL₀.1).trans hL₀l
    have hJl : J ≤ l := ((le_max_right N J).trans hL₀.1).trans hL₀l
    have hKl : K ≤ l := ((le_max_right l₁ K).trans hN.le).trans hNl
    have hl1l : l₁ ≤ l := ((le_max_left l₁ K).trans hN.le).trans hNl
    obtain ⟨hE, hD⟩ := hf l hJl
    have hyn : ‖y‖ ≤ l / 2000 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im y
      rw [abs_of_nonneg hre] at h1; linarith
    obtain ⟨-, ⟨x₀, p1, p2, p3⟩, p4, -⟩ := L.prop_18_4a hbig (y := y) (by linarith)
    set β := c.Bi l y with hβ
    have hx0N : x₀ ∈ Nn := mem_half (by linarith)
    set ϖ := exp (-(2 * π * I * x₀)) with hϖ
    have q1 : ‖1 + β / l + ϖ‖ ≤ δ7 := by
      have h1 := hE.Ax_est hx0N
      rw [mul_zero, norm_zero, mul_zero, zero_add] at h1
      have h2 : c.Ax l 0 x₀ = -β - 2 * l := by rw [← p3, Comp.bx, Comp.b, Comp.Ax]; ring
      have e : -c.Ax l 0 x₀ / l - E x₀ = 1 + β / l + ϖ := by rw [h2, E, hϖ]; field_simp; ring
      rwa [e] at h1
    have hCl : 4 * C / l = 4 * (C / l) := by ring
    have q2 : ‖β / l‖ ≤ 1 / 2000 + 1 / 100000 := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hl0]
      have := norm_le_norm_add_norm_sub' β y
      linarith
    have q3 : ‖ϖ + 1‖ ≤ 1 / 1000 := by
      have e : ϖ + 1 = (1 + β / l + ϖ) - β / l := by ring
      rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
    have q4 := im_shift_bound (y := y) hl0 q1 hδ1 (by linarith)
    have q5 : 1 / 8000 ≤ h / l := by rw [div_le_div_iff₀ (by norm_num) hl0]; linarith
    have hsm := exponential_step_error (by simpa only [hl₁] using hl1l) hl0
    have hl1n : 1 ≤ l := by exact_mod_cast (by linarith : (1 : ℝ) ≤ l)
    -- the end of the `2l` steps
    have cF : ∀ m : ℕ, ∀ x, R.F^[m] (c.ch l 0 x) = c.ch l 0 ((fun x => x + c.D l 0 x)^[m] x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih,
          ← L.F_eq, hE.F_ch]
    have hend : c.psi (y - l) = c.ch l 0 ((fun x => x + c.D l 0 x)^[2 * l] x₀) := by
      rw [← cF, ← p1, ← L.psi_iter (2 * l) (y - l)]
      congr 2; push_cast; ring
    refine ⟨l, by linarith, fun hpos => ?_, fun hneg => ?_⟩
    · have him : ϖ.im ≤ -(1 / 12000) := by
        have e : h = y.im := abs_of_pos hpos
        rw [e] at q5; have := (abs_le.1 q4).2; linarith
      obtain ⟨X, X1, X2, X3, X4⟩ := path_up p2 him q3
      have h1 := follow hl1n hδ0.le hD hsm X4 X3 (2 * l) le_rfl
      have e : ((2 * l : ℕ) : ℝ) / (2 * l) = 1 := by push_cast; field_simp
      rw [e, X1] at h1
      refine ⟨_, hend, ?_, n1⟩
      set x₁ := (fun x => x + c.D l 0 x)^[2 * l] x₀
      have e2 : x₁ + 1 = (x₁ - X 1) + (X 1 + 1) := by ring
      rw [e2]; refine (norm_add_le _ _).trans_lt ?_; linarith
    · have him : 1 / 12000 ≤ ϖ.im := by
        have e : h = -y.im := abs_of_neg hneg
        rw [e] at q5; have := (abs_le.1 q4).1
        have e2 : -y.im / l = -(y.im / l) := by ring
        rw [e2] at q5; linarith
      obtain ⟨X, X1, X2, X3, X4⟩ := path_low p2 him q3
      have h1 := follow hl1n hδ0.le hD hsm X4 X3
      have h2 := hsum c l δ7 hE.diff hE.he hKl hδ2 hD x₀ (2 * l) le_rfl (fun m hm => by
        have a1 := h1 m hm
        rw [X1] at a1
        have a2 := X3 (m / (2 * l)) ⟨by positivity, by
          rw [div_le_one (by positivity)]; exact_mod_cast hm⟩
        have a3 := norm_le_norm_add_norm_sub' ((fun x => x + c.D l 0 x)^[m] x₀) (X (m / (2 * l)))
        linarith)
      have h1 := h1 (2 * l) le_rfl
      have e : ((2 * l : ℕ) : ℝ) / (2 * l) = 1 := by push_cast; field_simp
      rw [e, X1] at h1
      rw [hend]
      set x₁ := (fun x => x + c.D l 0 x)^[2 * l] x₀
      have hx1 : ‖x₁‖ < 1 / 200 := by
        have := norm_le_norm_add_norm_sub' x₁ (X 1); linarith
      refine ⟨L.disk l n1 x₁ (by linarith), ?_⟩
      have h3 := L.prop_18_2b n1 hx1
      have h4 : c.A l 0 (c.ch l 0 x₀) = -β - 2 * l := by rw [← p3, Comp.bx, Comp.b]; ring
      have e3 : (y - l) + c.phi (c.ch l 0 x₁) = (c.phi (c.ch l 0 x₁) - l - c.A l 0 (c.ch l 0 x₁))
          + (c.A l 0 (c.ch l 0 x₁) - c.A l 0 (c.ch l 0 x₀) - ((2 * l : ℕ) : ℂ)) - (β - y) := by
        rw [h4]; push_cast; ring
      rw [e3]
      refine (norm_sub_le _ _).trans ?_
      have h5 := norm_add_le (c.phi (c.ch l 0 x₁) - l - c.A l 0 (c.ch l 0 x₁))
        (c.A l 0 (c.ch l 0 x₁) - c.A l 0 (c.ch l 0 x₀) - ((2 * l : ℕ) : ℂ))
      have e4 : C₇ / l = 2 * C / l + K / l + 4 * C / l := by rw [hC₇, abs_of_pos hC]; ring
      rw [e4]; linarith
  -- `F^j(Ψ(y)) = Ψ(y - j)`
  have back : ∀ (y : ℂ) (j : ℕ), R.F^[j] (c.psi y) = c.psi (y - j) := fun y j => by
    rw [← L.psi_iter j (y - j), sub_add_cancel]
  -- the reduced point
  have red : ∀ y : ℂ, 0 ≤ (y - (⌊y.re⌋ : ℂ)).re ∧ (y - (⌊y.re⌋ : ℂ)).re < 1 ∧ (y - (⌊y.re⌋ :
      ℂ)).im = y.im := fun y => by
    have e : (y - (⌊y.re⌋ : ℂ)).re = y.re - (⌊y.re⌋ : ℝ) := by rw [sub_re, Complex.intCast_re]
    refine ⟨?_, ?_, by simp⟩
    · rw [e]; linarith [Int.floor_le y.re]
    · rw [e]; linarith [Int.lt_floor_add_one y.re]
  constructor
  · intro y hy j hj
    have hy0 : 0 < y.im := lt_of_le_of_lt (by positivity) hy
    obtain ⟨r1, r2, r3⟩ := red y
    set y' := y - (⌊y.re⌋ : ℂ) with hy'
    obtain ⟨l, -, h1, -⟩ := main y' (by rw [r3, abs_of_pos hy0]; exact hy) r1 r2
    obtain ⟨x, h2, h3, h4⟩ := h1 (by rw [r3]; exact hy0)
    obtain ⟨D', hD', hD1, hD2⟩ := L.other
    have h5 : c.psi (y' - l) ∈ D' := by rw [h2]; exact hD2 l h4 x h3
    rw [back] at hj
    -- a common image
    obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (y - j) - a = (y' - l) - b := by
      set d : ℤ := (l : ℤ) + ⌊y.re⌋ - j with hd
      refine ⟨d.toNat, (-d).toNat, ?_⟩
      have h6 : ((d.toNat : ℤ) : ℂ) - (((-d).toNat : ℤ) : ℂ) = (d : ℂ) := by
        rw [← Int.cast_sub]; congr 1; omega
      push_cast at h6
      rw [hd] at h6 ⊢
      push_cast at h6
      rw [hy']; linear_combination -h6
    have h7 := L.mapsD.iterate a hj
    have h8 := hD1.iterate b h5
    rw [back] at h7 h8
    rw [hab] at h7
    exact disjoint_left.1 hD' h7 h8
  · intro y hy
    have hy0 : y.im < 0 := hy.trans (by
      have : (0 : ℝ) < max (max 1 (L₀ : ℝ)) C₇ := lt_of_lt_of_le hC₇0 (le_max_right _ _)
      linarith)
    obtain ⟨r1, r2, r3⟩ := red y
    set y' := y - (⌊y.re⌋ : ℂ) with hy'
    have habs : max (max 1 (L₀ : ℝ)) C₇ < |y.im| := by rw [abs_of_neg hy0]; linarith
    obtain ⟨l, h0, -, h1⟩ := main y' (by rw [r3]; exact habs) r1 r2
    obtain ⟨h2, h3⟩ := h1 (by rw [r3]; exact hy0)
    rw [r3] at h0
    have hyp : 0 < |y.im| := abs_pos.2 hy0.ne
    -- the function `w + ϕ(Ψ(w))` is invariant
    have inv : ∀ (w : ℂ) (a : ℕ), c.psi w ∈ R.D 0 → c.psi (w - a) ∈ R.D 0 ∧ (w - a)
        + c.phi (c.psi (w - a)) = w + c.phi (c.psi w) := fun w a hw => by
      have := L.mapsD.iterate a hw
      rw [back] at this
      refine ⟨this, ?_⟩
      rw [← back, L.phi_iter hw]; ring
    set d : ℤ := (l : ℤ) + ⌊y.re⌋ with hd
    constructor
    · refine ⟨d.toNat, ?_⟩
      rw [back]
      have h9 := (inv (y' - l) ((d.toNat : ℤ) - d).toNat h2).1
      have e : y' - l - (((d.toNat : ℤ) - d).toNat : ℂ) = y - (d.toNat : ℂ) := by
        have h6 : (((((d.toNat : ℤ) - d).toNat : ℤ)) : ℂ) = ((d.toNat : ℤ) : ℂ) - (d : ℂ) := by
          rw [← Int.cast_sub]; congr 1; omega
        push_cast at h6
        rw [h6, hd, hy']; push_cast; ring
      rwa [e] at h9
    · intro j hj
      rw [back] at hj ⊢
      obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (y - j) - a = (y' - l) - b := by
        refine ⟨(d - j).toNat, (-(d - j)).toNat, ?_⟩
        have h6 : (((d - j).toNat : ℤ) : ℂ) - (((-(d - j)).toNat : ℤ) : ℂ) = ((d - j : ℤ) : ℂ) := by
          rw [← Int.cast_sub]; congr 1; omega
        push_cast at h6
        rw [hd] at h6 ⊢
        push_cast at h6
        rw [hy']; linear_combination -h6
      have h4 := (inv _ a hj).2
      have h5 := (inv _ b h2).2
      rw [hab, h5] at h4
      have e : y + c.phi (c.psi (y - j)) - j = (y - j) + c.phi (c.psi (y - j)) := by ring
      rw [e, ← h4]
      have h6 : C₇ / l ≤ C₇ / |y.im| := by gcongr
      refine ⟨h3.trans h6, (h3.trans h6).trans ?_⟩
      rw [div_le_one hyp]; exact ((le_max_right _ _).trans_lt habs).le

/-- Lemma 2.4 as it is used in Lemma 18.5 (NEW): for `N ≥ N₀` the component attached to the
component `i` at the
internal angle `1/N` has a center `c_N = ψ(e^v)`, with the coordinate `T = 2πi/v = N + τ` and `|τ|
≤ C₂₄`. At the
center the critical point has the period `N n`, so `u_N = F^N(0) = 0`. The constant `C₂₄` is
absolute. -/
def Centers {ι : Type*} (S : ι → ℕ → Comp) (C₂₄ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ i, ∀ N : ℕ, N₀ ≤ N → ∃ v τ : ℂ, 2 * π * I / v = N + τ ∧ ‖τ‖ ≤ C₂₄ ∧ (S i 0).u N v = 0

lemma iter_tendsto {G : ℂ → ℂ → ℂ} {l : Filter ℕ} {v p : ℕ → ℂ}
    (hG : ∀ z, ContinuousAt (fun q : ℂ × ℂ => G q.1 q.2) (0, z)) (hv : Tendsto v l (𝓝 0)) (m : ℕ) :
    ∀ {z : ℂ}, Tendsto p l (𝓝 z) → Tendsto (fun N => (G (v N))^[m] (p N)) l (𝓝 ((G 0)^[m] z)) := by
  induction m with
  | zero => intro z hp; exact hp
  | succ m ih =>
    intro z hp
    simp only [Function.iterate_succ_apply']
    exact (hG _).tendsto.comp (hv.prodMk_nhds (ih hp))

private lemma parameter_tendsto_zero {v τ : ℕ → ℂ} {N₀ : ℕ} {C₂₄ : ℝ}
    (a1 : ∀ N ≥ N₀, 2 * π * I / v N = (N : ℂ) + τ N)
    (a2 : ∀ N ≥ N₀, ‖τ N‖ ≤ C₂₄) : Tendsto v atTop (𝓝 0) := by
  have hvn : ∀ N : ℕ, N₀ ≤ N → C₂₄ < N → ‖v N‖ ≤ 2 * π / (N - C₂₄) := by
    intro N hN hN2
    have e1 : (N : ℝ) - C₂₄ ≤ ‖(N : ℂ) + τ N‖ := by
      have := norm_sub_le ((N : ℂ) + τ N) (τ N)
      rw [add_sub_cancel_right, Complex.norm_natCast] at this
      linarith [a2 N hN]
    have e2 : v N ≠ 0 := by
      intro h0
      have := a1 N hN
      rw [h0, div_zero] at this
      rw [← this, norm_zero] at e1; linarith
    have e3 : ‖(N : ℂ) + τ N‖ * ‖v N‖ = 2 * π := by
      rw [← norm_mul, ← a1 N hN, div_mul_cancel₀ _ e2, norm_tpi]
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right e1 (norm_nonneg (v N))
    linarith
  refine squeeze_zero_norm' (a := fun N : ℕ => 2 * π / ((N : ℝ) - C₂₄)) ?_ ?_
  · obtain ⟨M, hM⟩ := exists_nat_gt C₂₄
    filter_upwards [eventually_ge_atTop (max N₀ M)] with N hN
    simp only [max_le_iff] at hN
    exact hvn N hN.1 (hM.trans_le (by exact_mod_cast hN.2))
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)

/-- **Lemma 18.5**: for large `k` there is `τ_*` with `Ψ(τ_*) = 0` and `|τ_*| ≤ C₂₄`, the constant
of Lemma 2.4. -/
theorem lemma_18_5 {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ} (H : RootHyp R S r)
    {C₂₄ : ℝ} {N₀ : ℕ}
    (hN : Centers S C₂₄ N₀) : ∃ k₀ : ℕ, ∀ i, k₀ ≤ (R i).k → ∃ τ : ℂ, ‖τ‖ ≤ C₂₄ ∧ (S i 0).psi τ =
        0 := by
  obtain ⟨C, j₀, k₁, h1⟩ := H.loc
  obtain ⟨c₂, C', l₀, k₂, hc0, hc1, hC', h2⟩ := prop_16_9 H.passage
  obtain ⟨k₃, j₃, hj₃, h3⟩ := exists_est H.passage (δ := 1 / 400) (by norm_num)
  refine ⟨max k₁ (max k₂ k₃), fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  have L := h1 i hi.1
  set p : {p : ι × ℕ // p.2 < (R p.1).n} := ⟨(i, 0), H.n_pos i⟩
  have h2 := h2 p (by rw [H.k_eq]; exact hi.2.1)
  have h3 := h3 p (by rw [H.k_eq]; exact hi.2.2)
  set c := S i 0 with hc
  change ∀ q j l : ℕ, _ at h2
  have hN := hN i
  choose! v τ a1 a2 a3 using hN
  have hC0 : 0 ≤ C₂₄ := (norm_nonneg _).trans (a2 N₀ le_rfl)
  have hr := H.passage.r_pos
  have hcw := cw_pos
  -- `v_N → 0`
  have hv0 := parameter_tendsto_zero a1 a2
  -- the turns
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max (C₂₄ / c₂) (max (2000 * C₂₄) (2000 * C')))
  obtain ⟨lt, hlt, hbig⟩ := exists_big C j₀ (max (max l₀ j₃) M₁)
  have hlts : ∀ l, lt ≤ l → l₀ ≤ l ∧ j₃ ≤ l ∧ C₂₄ ≤ c₂ * l ∧ 2000 * C₂₄ < l ∧ 2000 * C' < l := by
    intro l hl
    have b0 := hlt.trans hl
    simp only [max_le_iff] at b0
    have b1 : (M₁ : ℝ) ≤ l := by exact_mod_cast b0.2
    have b2 := hM₁.trans_le b1
    simp only [max_lt_iff] at b2
    refine ⟨b0.1.1, b0.1.2, ?_, b2.2.1, b2.2.2⟩
    have := b2.1; rw [div_lt_iff₀ hc0] at this; linarith
  -- the passages
  have pass : ∀ l, lt ≤ l → ∀ᶠ N in atTop, ∃ y : ℂ, y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N) y - τ N‖ ≤ C' / l := by
    intro l hl
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    have hl0 : (0 : ℝ) < l := by linarith
    have e1 : ∀ᶠ N in atTop, ‖(l : ℂ) * v N‖ ≤ 2 * cw := by
      have : Tendsto (fun N => ‖(l : ℂ) * v N‖) atTop (𝓝 0) := by
        have := (hv0.const_mul (l : ℂ)).norm; simpa using this
      exact (this.eventually (gt_mem_nhds (by positivity : 0 < 2 * cw))).mono fun _ h => h.le
    obtain ⟨M, hM⟩ := exists_nat_gt ((l : ℝ) / c₂)
    filter_upwards [e1, eventually_ge_atTop (max N₀ (max M (2 * l)))] with N e2 e3
    simp only [max_le_iff] at e3
    have e4 : (l : ℝ) ≤ c₂ * N := by
      have : (l : ℝ) / c₂ < N := hM.trans_le (by exact_mod_cast e3.2.1)
      rw [div_lt_iff₀ hc0] at this; linarith
    obtain ⟨x, ⟨⟨x1, x2⟩, ⟨y, y1, y2⟩, y3⟩, -⟩ := (h2 N l l b1 le_rfl e4 (v N) (τ N) (a1 N e3.1)
      ((a2 N e3.1).trans b3)).1 0 (by simp only [norm_zero]; positivity)
        (by rw [sub_zero]; exact (a2 N e3.1).trans b3)
    have hE := (h3 l b2 (v N) e2).2
    have x3 : x = 0 := hE.Ax_inj hl0 e2 (ball_subset_ball (by norm_num) x1) (mem_ball_self (by
        norm_num))
      (by rw [Est.Ax_zero]; exact x2)
    rw [x3, Est.ch_zero] at y2 y3
    have e5 : (c.F (v N))^[N - l - l] (c.u l (v N)) = c.u (N - l) (v N) := by
      rw [Comp.u, Comp.u, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    refine ⟨y, ball_subset_closedBall y1, by rw [← e5]; exact y2, ?_⟩
    rw [sub_zero] at y3
    have e6 : c.bx l (v N) y = c.b l (v N) ((c.F (v N))^[N - l - l] (c.u l (v N))) := by
      rw [Comp.bx]; exact congrArg _ y2.symm
    rw [e6]; exact y3
  have pick : ∀ l N : ℕ, ∃ y : ℂ, (∃ y : ℂ, y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N) y - τ N‖ ≤ C' / l) →
      y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧ c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N)
          y - τ N‖ ≤ C' / l := by
    intro l N
    by_cases h : ∃ y : ℂ, y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) y ∧ ‖c.bx l (v N) y - τ N‖ ≤ C' / l
    · obtain ⟨y, hy⟩ := h; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Y hY using pick
  -- all limits at once, along an ultrafilter
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hvU : Tendsto v 𝒰 (𝓝 0) := hv0.mono_left hU
  have cpt : ∀ (K : Set ℂ) (q : ℕ → ℂ), IsCompact K → (∀ᶠ N in (𝒰 : Filter ℕ), q N ∈ K) → ∃ x ∈ K,
      Tendsto q 𝒰 (𝓝 x) := by
    intro K q hK hq
    exact hK.ultrafilter_le_nhds' (𝒰.map q) hq
  obtain ⟨τs, hτs, hτlim⟩ := cpt (closedBall 0 C₂₄) τ (isCompact_closedBall _ _)
    (hU (by filter_upwards [eventually_ge_atTop N₀] with N hN; simpa using a2 N hN))
  have hevY : ∀ l, lt ≤ l → ∀ᶠ N in (𝒰 : Filter ℕ), Y l N ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧
      c.u (N - l) (v N) = c.ch l (v N) (Y l N) ∧ ‖c.bx l (v N) (Y l N) - τ N‖ ≤ C' / l :=
          fun l hl =>
    hU ((pass l hl).mono fun N hN => hY l N hN)
  have limY : ∀ l, ∃ y : ℂ, lt ≤ l → y ∈ closedBall (-1 / 2 : ℂ) (1 / 200) ∧ Tendsto (Y l) 𝒰 (𝓝 y)
      := fun l => by
    by_cases hl : lt ≤ l
    · obtain ⟨y, h1, h2⟩ := cpt _ (Y l) (isCompact_closedBall _ _) ((hevY l hl).mono fun _ h => h.1)
      exact ⟨y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose y hy using limY
  have h0r : ‖(0 : ℂ)‖ < r := by simpa using hr
  -- the limit points
  have limu : ∀ l, lt ≤ l → Tendsto (fun N => c.u (N - l) (v N)) 𝒰 (𝓝 (c.ch l 0 (y l))) :=
      fun l hl => by
    have h4 : ContinuousAt (fun q : ℂ × ℂ => c.ch l q.1 q.2) (0, y l) := (ch_joint H.passage p l
        h0r).continuousAt
    refine (h4.tendsto.comp (hvU.prodMk_nhds (hy l hl).2)).congr' ?_
    filter_upwards [hevY l hl] with N hN using hN.2.1.symm
  have hFc : ∀ z, ContinuousAt (fun q : ℂ × ℂ => c.F q.1 q.2) (0, z) := fun z =>
    (H.passage.analytic p (0, z) ⟨by simpa using hr, mem_univ _⟩).continuousAt
  have chain : ∀ l i, lt ≤ l → (c.F 0)^[i] (c.ch (l + i) 0 (y (l + i))) = c.ch l 0 (y l) := by
    intro l i hl
    have h4 := iter_tendsto hFc hvU i (limu (l + i) (by omega))
    refine tendsto_nhds_unique h4 ((limu l hl).congr' ?_)
    refine hU ?_
    filter_upwards [eventually_ge_atTop (l + i)] with N hN
    rw [Comp.u, Comp.u, ← Function.iterate_add_apply]; congr 2; omega
  have zero : ∀ l, lt ≤ l → (c.F 0)^[l] (c.ch l 0 (y l)) = 0 := by
    intro l hl
    have h4 := iter_tendsto hFc hvU l (limu l hl)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' ?_)
    refine hU ?_
    filter_upwards [eventually_ge_atTop (max N₀ l)] with N hN
    simp only [max_le_iff] at hN
    rw [← a3 N hN.1, Comp.u, Comp.u, ← Function.iterate_add_apply]; congr 2; omega
  have coord : ∀ l, lt ≤ l → ‖c.bx l 0 (y l) - τs‖ ≤ C' / l := by
    intro l hl
    obtain ⟨n1, -⟩ := L.big_num (hbig.mono hl)
    have h5 : y l ∈ Nn := mem_half (by
      have := (hy l hl).1; rw [mem_closedBall, dist_eq_norm] at this; linarith)
    have h4 : ContinuousAt (fun q : ℂ × ℂ => c.bx l q.1 q.2) (0, y l) :=
      ((Ax_joint H.passage p h0r (L.est n1) h5).continuousAt.neg).sub continuousAt_const
    have h6 := ((h4.tendsto.comp (hvU.prodMk_nhds (hy l hl).2)).sub hτlim).norm
    exact le_of_tendsto h6 ((hevY l hl).mono fun N hN => hN.2.2)
  have hτn : ‖τs‖ ≤ C₂₄ := by simpa using hτs
  refine ⟨τs, hτn, ?_⟩
  -- the limit points are `P_l(t_l)`
  set t : ℕ → ℂ := fun l => c.bx l 0 (y l) with ht
  have hsm : ∀ l, lt ≤ l → C' / l ≤ 1 / 2000 := fun l hl => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    rw [div_le_iff₀ (by linarith)]; linarith
  have tn : ∀ l, lt ≤ l → ‖t l‖ < l / 1000 := fun l hl => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    obtain ⟨-, n2, -⟩ := L.big_num (hbig.mono hl)
    have h5 := norm_le_norm_add_norm_sub' (t l) τs
    have h6 := coord l hl
    have h7 := hsm l hl
    change ‖t l - τs‖ ≤ _ at h6
    linarith
  have hPt : ∀ l, lt ≤ l → c.ch l 0 (y l) = c.P l (t l) := fun l hl => by
    obtain ⟨n1, n2, -⟩ := L.big_num (hbig.mono hl)
    have h5 := (hy l hl).1
    have := (L.est n1).eq_xout (L.base.pos0 n1) (Loc.v0 l) (x := y l)
      (closedBall_subset_ball (by norm_num) h5) (by
        have := tn l hl
        simp only [ht] at this
        linarith)
    rw [Comp.P, ← this]
  have hτl : ∀ l, lt ≤ l → ‖τs‖ < l / 1000 := fun l hl => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hlts l hl
    linarith
  -- `P_l^* = Ψ(l + τ_*)`
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hbig
  have b1 := (L.Bi_spec hbig (hτl lt le_rfl)).1
  have hcast : ∀ i : ℕ, (lt : ℝ) ≤ (lt + i : ℕ) := fun i => by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  have tn2 : ∀ i : ℕ, ‖t (lt + i)‖ < lt / 800 := fun i => by
    have h5 := norm_le_norm_add_norm_sub' (t (lt + i)) τs
    have h6 := coord (lt + i) (by omega)
    change ‖t (lt + i) - τs‖ ≤ _ at h6
    have h7 := hsm (lt + i) (by omega)
    have h8 := hτl lt le_rfl
    linarith
  have b2 : Tendsto (fun i => c.B lt i (t (lt + i)) - c.B lt i τs) atTop (𝓝 0) := by
    have t3 : Tendsto (fun i : ℕ => 2 * (C' / ((lt + i : ℕ) : ℝ))) atTop (𝓝 0) := by
      have : Tendsto (fun i : ℕ => ((lt + i : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_natCast_atTop_atTop.comp ?_
        exact (tendsto_add_atTop_nat lt).congr fun i => add_comm i lt
      simpa using ((tendsto_const_nhds (x := C')).div_atTop this).const_mul 2
    refine squeeze_zero_norm (fun i => ?_) t3
    have h8 := hτl lt le_rfl
    exact (L.B_lip hbig i (tn2 i) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (coord (lt + i) (by omega)) two_pos.le)
  have b3 : Tendsto (fun i => c.B lt i (t (lt + i))) atTop (𝓝 (c.Bi lt τs)) := by
    have := b2.add b1; rw [zero_add] at this; exact this.congr fun i => by ring
  have h3 : ‖c.Bi lt τs‖ < lt / 100 := by
    have h7 := (L.Bi_est hbig).2.1 _ (hτl lt le_rfl)
    have h4 := norm_le_norm_add_norm_sub' (c.Bi lt τs) τs
    have h5 := hτl lt le_rfl
    have : 4 * C / lt = 4 * (C / lt) := by ring
    linarith
  have b4 := (L.P_diffAt n1 h3).continuousAt.tendsto.comp b3
  have b5 : c.ch lt 0 (y lt) = c.P lt (c.Bi lt τs) := by
    refine tendsto_nhds_unique tendsto_const_nhds (b4.congr fun i => ?_)
    have hp : 0 ≤ 2 * C / (lt + i) := by positivity
    have e0 : 2 * C / lt = 2 * (C / lt) := by ring
    simp only [Function.comp]
    rw [← (L.B_spec hbig i (t (lt + i)) (by have := tn2 i; linarith)).1, ← hPt _ (by omega),
        chain lt i le_rfl]
  have b6 := L.psi_eq lt τs lt hbig le_rfl (hτl lt le_rfl)
  rw [Nat.sub_self, Function.iterate_zero, id, ← b5] at b6
  rw [← L.psi_iter lt τs, add_comm, b6, ← L.F_eq]
  exact zero lt le_rfl

lemma D_compl {R : Root} (hB : Basins R) (hn : 0 < R.n) {i : ℕ} (hi0 : 0 < i)
    (hin : i < R.n) {z : ℂ} (hz : (f R.c)^[i] z = 0) (m : ℕ) : R.F^[m + 1] z ∉ R.D 0 :=
  by
  obtain ⟨hzi, hdis, hFD, -⟩ := lemma_18_1a hB hn
  have h1 : R.F z = R.z (R.n - i) := by
    rw [Root.F, Root.z, ← hz, ← Function.iterate_add_apply, Nat.sub_add_cancel hin.le]
  have h2 : MapsTo R.F (R.D (R.n - i)) (R.D (R.n - i)) := fun x hx => by
    have := mem_image_of_mem R.F hx; rwa [hFD _ (by omega)] at this
  have h3 : R.z (R.n - i) ∈ R.D (R.n - i) := mem_connectedComponentIn (hzi _)
  rw [Function.iterate_succ_apply, h1]
  exact fun h =>
    disjoint_left.1 (hdis 0 hn (R.n - i) (by omega) (by omega)) h (h2.iterate m h3)

/-- **Proposition 18.8** for the family: with an absolute `CΩ`, for `a ≥ aΩ`, `m' + 1/2 ≤ 2 cΩ a`
and every component `V`
of `F_*^{-L}(Ω_a(m' + 1/2))` (given by a point `p` in it), `V` is conformally a half-plane and
`V ∩ F_*^{-L}(K_a(m'))` has hyperbolic diameter at most `CΩ (m' + 1)` in `V`. -/
theorem prop_18_8 (C : ℝ) (j₀ : ℕ) : ∃ CΩ : ℝ, 0 < CΩ ∧ ∀ (R : Root) (c : Comp), Loc R c C j₀ →
    Basins R → 0 < R.n →
    ∀ a m' L : ℕ, 2 * j₀ ≤ a → 32000 * C ≤ a → (m' : ℝ) + 1 / 2 ≤ 2 * cOm * a →
    ∀ p, R.F^[L] p ∈ Om (R.D 0) c a (m' + 1 / 2) →
      (∃ φ, Conf φ (connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p)) ∧
      ∀ z ∈ connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p,
      ∀ w ∈ connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p,
        ‖c.phi (R.F^[L] z) - a‖ ≤ m' → ‖c.phi (R.F^[L] w) - a‖ ≤ m' →
          hypDist (connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p)
              z w ≤ CΩ * (m' + 1) := by
  obtain ⟨Cb, J, hCb, -, hball⟩ := ball_18_2 C j₀ (Real.log 4)
  obtain ⟨CB, hCB⟩ := exists_nat_gt Cb
  have hl7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨COm CB, by unfold COm; positivity, fun R c Lo hB hn a m' L ha haC hma p hp => ?_⟩
  obtain ⟨Φ, hΦ, hI, hc⟩ := Lo.conj
  have hr : (0 : ℝ) < m' + 1 / 2 := by positivity
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := Lo.lemma_18_3a ha haC hr hma
  have ha0 : (0 : ℝ) < a := by linarith [cOm_pos, show (0 : ℝ) < a from Lo.base.pos0 (by omega : j₀
      ≤ a)]
  set Ω := Om (R.D 0) c a (m' + 1 / 2) with hΩ
  -- the polynomial
  set P := itP R.c (R.n - 1) with hP
  set Q := P.comp (Polynomial.X + Polynomial.C R.c) with hQ
  have hQe : ∀ w, Q.eval w = (f R.c)^[R.n - 1] (w + R.c) := fun w => by
    rw [hQ, Polynomial.eval_comp, hP, itP_eval]; simp
  have hFQ : ∀ z, R.F z = Q.eval (z ^ 2) := fun z => by
    rw [hQe, Root.F]
    conv_lhs => rw [show R.n = (R.n - 1) + 1 by omega, Function.iterate_succ_apply]
    rfl
  have hQd : Q.natDegree ≠ 0 := by
    rw [hQ, Polynomial.natDegree_comp, hP, itP_natDegree, Polynomial.natDegree_X_add_C,
        mul_one]; positivity
  have hcrit : ∀ z, Q.derivative.eval (z ^ 2) = 0 → ∀ i, R.F^[i + 1] z ∉ R.D 0 := by
    intro z hz m
    have h1 : P.derivative.eval (z ^ 2 + R.c) = 0 := by
      rw [hQ, Polynomial.derivative_comp] at hz
      simpa using hz
    obtain ⟨i, hi, h2⟩ := itP_crit _ _ _ h1
    exact D_compl hB hn (i := i + 1) (by omega) (by omega)
      (by rw [Function.iterate_succ_apply]; exact h2) m
  have hΦ2 : Φ (2 * I) = R.F 0 := by
    rw [← hI, hc I I_mem, gm]; congr 1
    rw [one_div, Complex.inv_I]; ring
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := Lo.prop_18_2a
  have hma' : m' < a := by
    have := cOm_le
    have h1 : (m' : ℝ) < a := by nlinarith
    exact_mod_cast h1
  -- the Riemann map of `Ω`
  obtain ⟨g1, g2⟩ := inv_holo o1 (p3.mono o2) o4
  rw [o5] at g1 g2
  set g := Function.invFunOn c.phi Ω
  set r : ℝ := m' + 1 / 2 with hrd
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ x ∈ ball (0 : ℂ) 1, (a : ℂ) + r * x ∈ ball (a : ℂ) r := fun x hx => Chart.scale_mem
      hr hx
  have hψd : DifferentiableOn ℂ (fun x : ℂ => g (a + r * x)) (ball 0 1) := Chart.scale_diff hr g2
  have hgi : InjOn g (ball (a : ℂ) r) := fun x hx y hy h => by rw [← (g1 x hx).2, h, (g1 y hy).2]
  have hψi : InjOn (fun x : ℂ => g (a + r * x)) (ball 0 1) := Chart.scale_inj hr hgi
  have hψ := conf_of_disk hψd hψi
  have him : (fun x : ℂ => g (a + r * x)) '' ball 0 1 = Ω := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact (g1 _ (hm x hx)).1
    · intro hz
      have h1 : c.phi z ∈ ball (a : ℂ) r := o5 ▸ mem_image_of_mem _ hz
      refine ⟨(c.phi z - a) / r, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at h1
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
            div_lt_one hr]; exact h1
      · have e : (a : ℂ) + r * ((c.phi z - a) / r) = c.phi z := by field_simp; ring
        dsimp only
        rw [e]; exact o4 (g1 _ h1).1 hz (g1 _ h1).2
  rw [him] at hψ
  refine inverse_diameter Q hQd hFQ hΦ hI hΦ2 Lo.mapsD hcrit p4 p5 (CB := CB) (fun ζ hζ => ?_)
      hma' (Ω := Ω) ?_ ?_ hψ ?_ L hp
  · exact ((hball R c Lo Φ hΦ hI hc ζ hζ.le).2.2.2).trans_lt hCB
  · rw [hΩ, Om, Lo.u_eq]
  · intro j hj
    rw [← Lo.u_eq]
    refine Lo.lemma_18_3b ha haC hr hma ?_
    have e : (j : ℂ) - a = ((j - a : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real] at hj
  · intro w hw
    have := (g1 _ (hm _ (chi_mem hw))).2
    simp only [Function.comp]
    rw [this, hrd]; push_cast; ring

/-! ## The vertex -/

namespace Loc
variable {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀)
include L

/-- `F_*'(α) = 1` at the vertex. -/
lemma deriv_vertex {α : ℂ} (hu : Tendsto (fun j => c.u j 0) atTop (𝓝 α)) :
    HasDerivAt R.F 1 α :=
  by
  have hd : Differentiable ℂ R.F := F_diff
  have h1 : Continuous (deriv R.F) := (hd.contDiff (n := 1)).continuous_deriv le_rfl
  have t1 := (h1.tendsto α).comp hu
  have t2 : Tendsto (fun j : ℕ => deriv R.F (c.u j 0)) atTop (𝓝 1) :=
    by
    have t3 : Tendsto (fun j : ℕ => C0 / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t3
    filter_upwards [eventually_ge_atTop j₀] with j hj
    have hE := L.est hj
    have he := hE.he
    have h2 : HasDerivAt (c.D j 0) (deriv R.F (c.u j 0) - 1) 0 :=
      by
      have a1 : HasDerivAt (c.F 0) (deriv R.F (c.u j 0)) (c.ch j 0 0) := by
        rw [L.F_eq, Est.ch_zero]; exact (hd _).hasDerivAt
      have a2 := c.ch_deriv j 0 0
      have a3 :=
        ((HasDerivAt.comp (h₂ := c.F 0) (h := c.ch j 0) 0 a1 a2).sub a2).div_const (c.e j 0)
      refine a3.congr_deriv ?_
      field_simp
    have h3 :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (f := c.D j 0) (C :=
        C0 / j) one_pos (D_diff hE.diff).diffContOnCl fun x hx =>
        hE.hD x (by simpa using (mem_sphere_zero_iff_norm.1 hx).le)
    rwa [h2.deriv, div_one] at h3
  have := tendsto_nhds_unique t1 t2
  rw [← this]; exact (hd α).hasDerivAt

/-- The vertex does not lie in `D₀`. -/
lemma vertex_not_mem {α : ℂ} (hu : Tendsto (fun j => c.u j 0) atTop (𝓝 α)) (hα : R.F α = α)
    (hl : TendstoLocallyUniformlyOn (fun j => R.F^[j]) (fun _ => α) atTop (R.D 0)) :
    α ∉ R.D 0 := by
  intro h
  have h1 :=
    (hl.deriv (Eventually.of_forall fun j => ((F_diff (R := R)).iterate j).differentiableOn)
          L.open_D).tendsto_at
      h
  have h2 : ∀ j : ℕ, deriv (R.F^[j]) α = 1 := fun j =>
    by
    have := HasDerivAt.iterate α (L.deriv_vertex hu) hα j
    rw [one_pow] at this; exact this.deriv
  have h3 : deriv (fun _ : ℂ => α) α = 0 := deriv_const _ _
  have h4 : Tendsto (fun j : ℕ => deriv (R.F^[j]) α) atTop (𝓝 0) := by
    have := h1; simp only [Function.comp_def, h3] at this; exact this
  simp only [h2] at h4
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h4)

/-- The facts on the vertex that Section 21 uses. -/
theorem vertex_18 :
    ∃ α,
      R.F α = α ∧
        deriv R.F α = 1 ∧
          ∃ c' > (0 : ℝ),
            (∃ l₀ : ℕ,
                ∀ l ≥ l₀,
                  InjOn c.psi (ball (l : ℂ) (c' * l)) ∧
                    ∀ y ∈ ball (l : ℂ) (c' * l), deriv c.psi y ≠ 0) ∧
              ∀ ε > (0 : ℝ),
                ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ y ∈ ball (l : ℂ) (c' * l), ‖c.psi y - α‖ < ε :=
  by
  obtain ⟨α, h1, h2, h3, h4⟩ := L.vertex
  have e : ∀ l : ℕ, 1 / 2000 * (l : ℝ) = l / 2000 := fun l => by ring
  refine ⟨α, h2, (L.deriv_vertex h3).deriv, 1 / 2000, by norm_num, ?_, fun ε hε => ?_⟩
  · obtain ⟨l₁, -, hb⟩ := exists_big C j₀ 0
    refine ⟨l₁, fun l hl => ?_⟩
    rw [e]
    obtain ⟨a1, a2⟩ := L.prop_18_4c (hb.mono hl)
    obtain ⟨n1, n2, -⟩ := L.big_num (hb.mono hl)
    refine ⟨a1, fun y hy => ?_⟩
    have := norm_pos_iff.2 (L.he n1)
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) (a2 y hy).1
  · obtain ⟨l₀, h⟩ := L.prop_18_4d h3 h4 hε
    exact ⟨l₀, fun l hl => by rw [e]; exact h l hl⟩

end Loc

/-- The closure of the critical orbit meets the grand orbit of `D₀` only in the points `u_i`, `i ≥
1`. -/
theorem post_18 {R : Root} {c : Comp} {C : ℝ} {j₀ : ℕ} (L : Loc R c C j₀) (hB : Basins R)
    (hn : 0 < R.n) :
    ∀ w ∈ closure {z | ∃ m ≥ 1, z = (f R.c)^[m] 0}, ∀ l : ℕ, R.F^[l] w ∈ R.D 0 → ∃ i ≥ 1, w =
        R.F^[i] 0 := by
  obtain ⟨hzi, hdis, hFD, α, hα⟩ := lemma_18_1a hB hn
  have hzD : ∀ m, R.z m ∈ R.D m := fun m => mem_connectedComponentIn (hzi m)
  have hmaps : ∀ m < R.n, MapsTo R.F (R.D m) (R.D m) := fun m hm x hx => (hFD m hm)
      ▸ mem_image_of_mem _ hx
  -- the class of `s + 1`
  have hcl : ∀ s < R.n, R.z (s + 1) ∈ R.D ((s + 1) % R.n) := fun s hs => by
    rcases Nat.lt_or_ge (s + 1) R.n with h | h
    · rw [Nat.mod_eq_of_lt h]; exact hzD _
    · have e : s + 1 = R.n := by omega
      rw [e, Nat.mod_self]
      have := hmaps 0 hn (hzD 0)
      have h2 := R.F_z 1 0
      rw [Function.iterate_one, one_mul, add_zero] at h2
      rwa [h2] at this
  set T : ℕ → Set ℂ := fun s => insert (α ((s + 1) % R.n)) (range fun j => R.F^[j] (R.z (s + 1)))
      with hT
  have hTc : IsClosed (⋃ s ∈ Finset.range R.n, T s) := by
    refine isClosed_biUnion_finset fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    have := (hα _ (Nat.mod_lt (s + 1) hn)).1.tendsto_at (hcl s hs)
    exact this.isCompact_insert_range.isClosed
  have hsub : closure {z | ∃ m ≥ 1, z = (f R.c)^[m] 0} ⊆ ⋃ s ∈ Finset.range R.n, T s := by
    refine closure_minimal ?_ hTc
    rintro _ ⟨m, hm, rfl⟩
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt (m - 1) hn)))
        (Or.inr ⟨(m - 1) / R.n, ?_⟩)
    dsimp only
    rw [R.F_z, Root.z]; congr 2
    have := Nat.div_add_mod (m - 1) R.n
    rw [mul_comm] at this; omega
  intro w hw l hl
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 (hsub hw)
  have hs := Finset.mem_range.1 hs
  obtain ⟨α₀, a1, a2, a3, -⟩ := L.vertex
  rcases hws with rfl | ⟨j, rfl⟩
  · exfalso
    set x := α ((s + 1) % R.n)
    have hfix : R.F x = x := (hα _ (Nat.mod_lt (s + 1) hn)).2.1
    have hit : ∀ j : ℕ, R.F^[j] x = x := fun j => Function.iterate_fixed hfix j
    rw [hit] at hl
    have h1 := a1.tendsto_at hl
    simp only [hit] at h1
    have h2 : x = α₀ := tendsto_nhds_unique tendsto_const_nhds h1
    rw [h2] at hl
    exact L.vertex_not_mem a3 a2 a1 hl
  · dsimp only at hl ⊢
    have h1 := (hmaps _ (Nat.mod_lt (s + 1) hn)).iterate l ((hmaps _ (Nat.mod_lt (s + 1)
        hn)).iterate j (hcl s hs))
    have h2 : (s + 1) % R.n = 0 := by
      by_contra h
      exact disjoint_left.1 (hdis 0 hn _ (Nat.mod_lt (s + 1) hn) (Ne.symm h)) hl h1
    have h3 : s + 1 = R.n := by
      rcases Nat.lt_or_ge (s + 1) R.n with h | h
      · rw [Nat.mod_eq_of_lt h] at h2; omega
      · omega
    refine ⟨j + 1, by omega, ?_⟩
    have h4 : R.F^[j + 1] 0 = R.z ((j + 1) * R.n + 0) := by rw [← R.F_z]; rfl
    rw [h4, R.F_z, h3]; congr 1; ring

/-! ## The results in the form of Section 21 -/

/--
PROVED (`TwoRiemann.riemann`): the Riemann mapping theorem (textbook; Mathlib has only a part of
it at present).
-/
def RiemannMapping : Prop :=
  ∀ V : Set ℂ, IsOpen V → IsSimplyConnected V → V ≠ univ → ∃ φ, Conf φ V

lemma Conf.isSimplyConnected {φ : ℂ → ℂ} {V : Set ℂ} (h : Conf φ V) : IsSimplyConnected V := by
  have h1 : IsSimplyConnected Hp := by
    have : ContractibleSpace Hp := convex_Hp.contractibleSpace ⟨I, I_mem⟩
    exact (inferInstance : SimplyConnectedSpace Hp)
  have h2 : Hp ≃ₜ V :=
    { toFun := fun z => ⟨φ z, h.mem z.property⟩
      invFun := fun z => ⟨Conf.inv φ z, h.inv_mem z.property⟩
      left_inv := fun z => Subtype.ext (h.inv_map z.property)
      right_inv := fun z => Subtype.ext (h.map_inv z.property)
      continuous_toFun := (h.diff.continuousOn.domRestrict).subtype_mk _
      continuous_invFun := (h.inv_diff.continuousOn.domRestrict).subtype_mk _ }
  exact (h2.toHomotopyEquiv.simplyConnectedSpace_iff).1 h1

/-- The rotation about `i` by the angle `t`. -/
lemma Conf.rot {φ : ℂ → ℂ} {V : Set ℂ} (h : Conf φ V) (t : ℝ) :
    Conf (fun z => φ (cay (exp (t * I) * chi z))) V := by
  have hn : ∀ t : ℝ, ∀ x ∈ ball (0 : ℂ) 1, exp (t * I) * x ∈ ball (0 : ℂ) 1 := fun t x hx => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; simpa using hx
  have hm : ∀ z ∈ Hp, cay (exp (t * I) * chi z) ∈ Hp := fun z hz => cay_mem (hn t _ (chi_mem hz))
  refine ⟨?_, ?_, ?_⟩
  · exact h.diff.comp (cay_diff.comp (chi_diff.const_mul _) fun z hz => hn t _ (chi_mem hz)) hm
  · intro x hx y hy hxy
    have h1 := cay_inj (hn t _ (chi_mem hx)) (hn t _ (chi_mem hy)) (h.inj (hm x hx) (hm y hy) hxy)
    exact chi_inj hx hy (mul_left_cancel₀ (Complex.exp_ne_zero _) h1)
  · ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact h.mem (hm x hx)
    · intro hz
      obtain ⟨w, hw, rfl⟩ := (h.img ▸ hz : z ∈ φ '' Hp)
      have h2 := hn (-t) _ (chi_mem hw)
      refine ⟨cay (exp ((-t : ℝ) * I) * chi w), cay_mem h2, ?_⟩
      dsimp only
      rw [chi_cay h2, ← mul_assoc, ← Complex.exp_add]
      have e : (t : ℂ) * I + ((-t : ℝ) : ℂ) * I = 0 := by push_cast; ring
      rw [e, Complex.exp_zero, one_mul, cay_chi hw]

/-- Two points of `V` lie on a geodesic, in the form of `Chains.HypSeg`. -/
theorem hypSeg_of_conf {φ : ℂ → ℂ} {V : Set ℂ} (h : Conf φ V) {z w : ℂ} (hz : z ∈ V)
    (hw : w ∈ V) : ∃ k, Chains.HypSeg V k (hypDist V z w) z w :=
  by
  obtain ⟨φ₁, h1, h1I⟩ := h.exists_center hz
  set b : ℍ := ⟨Conf.inv φ₁ w, h1.inv_mem hw⟩ with hb
  have hbw : φ₁ b = w := h1.map_inv hw
  set L := dist UpperHalfPlane.I b with hL
  have hd : hypDist V z w = L := by rw [← h1I, ← hbw]; exact h1.hypDist_eq UpperHalfPlane.I b
  set t := ‖chi b‖ with ht
  have ht1 : t < 1 := by simpa using chi_mem (coe_mem b)
  have h2 :=
    h1.rot
      (arg (chi b))
        -- the point `e^L i`
  have hexp : Real.exp L = (1 + t) / (1 - t) := by
    rw [hL, dist_comm, dist_I, Real.exp_log (div_pos (by positivity) (by linarith))]
  have hcay : (exp L * I : ℂ) = cay t := by
    rw [← Complex.ofReal_exp, hexp, cay]; push_cast
    ring
  have htb : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)];
    exact ht1
  have him : ∀ s : ℂ, (exp s * I).im = Real.exp s.re * Real.cos s.im := fun s => by
    simp [Complex.exp_re]
  have hsm : ∀ s ∈ Chains.hstrip, exp s * I ∈ Hp := fun s hs =>
    by
    change 0 < (exp s * I).im
    rw [him]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hs))
  rw [hd]
  refine
    ⟨fun s => φ₁ (cay (exp (arg (chi b) * I) * chi (exp s * I))), ?_, ?_, ?_, ?_, ?_,
      dist_nonneg⟩
  · exact h2.diff.comp (by fun_prop) hsm
  · intro x hx y hy hxy
    have h3 := mul_right_cancel₀ I_ne_zero (h2.inj (hsm x hx) (hsm y hy) hxy)
    have hx' := abs_lt.1 (show |x.im| < π / 2 from hx)
    have hy' := abs_lt.1 (show |y.im| < π / 2 from hy)
    have hpi := Real.pi_pos
    rw [← Complex.log_exp (x := x) (by linarith [hx'.1]) (by linarith [hx'.2]), h3,
      Complex.log_exp (by linarith [hy'.1]) (by linarith [hy'.2])]
  · ext q; constructor
    · rintro ⟨s, hs, rfl⟩; exact h2.mem (hsm s hs)
    · intro hq
      obtain ⟨x, hx, rfl⟩ :=
        (h2.img ▸ hq : q ∈ (fun z => φ₁ (cay (exp (arg (chi b) * I) * chi z))) '' Hp)
      have hx0 : 0 < x.im := hx
      have h4 : 0 < (-I * x).re := by simpa using hx0
      refine ⟨Complex.log (-I * x), ?_, ?_⟩
      · change |(Complex.log (-I * x)).im| < π / 2
        rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h4)
      · have h5 : -I * x ≠ 0 := fun h => by rw [h] at h4; simp at h4
        have h6 : exp (Complex.log (-I * x)) * I = x := by
          rw [Complex.exp_log h5]
          linear_combination (-x) * I_sq
        simp only [h6]
  · simp only [Complex.exp_zero, one_mul, chi_I, mul_zero, cay_zero, h1I]
  · rw [hcay, chi_cay htb]
    have : exp (arg (chi b) * I) * t = chi b := by
      rw [mul_comm, ht]
      exact Complex.norm_mul_exp_arg_mul_I _
    rw [this, cay_chi (coe_mem b)]; exact hbw

/-- **All results of Section 18 that Section 21 uses**, in its form (`Chains.Root`), with
constants `cΩ`, `aΩ`, `CΩ`, `Y`
that do not depend on the component. -/
theorem chains_root {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ}
    (H : RootHyp R S r) (hRM : RiemannMapping) :
    ∃ aΩ CΩ Y : ℝ, ∃ k₀ : ℕ, ∀ i, k₀ ≤ (R i).k →
      Chains.Root (f (R i).c) (R i).n (S i 0).psi (S i 0).phi ((R i).D 0)
        (fun a r => Om ((R i).D 0) (S i 0) a.toNat r) cOm aΩ CΩ Y := by
  obtain ⟨C, j₀, k₁, h1⟩ := H.loc
  obtain ⟨J, k₂, h2⟩ := exists_fine H.passage δ7_pos
  obtain ⟨Y, C₇, hY, hC₇, -, h7⟩ := prop_18_7 C j₀ J
  obtain ⟨CΩ, hCΩ, h8⟩ := prop_18_8 C j₀
  refine ⟨max (max 1 (2 * j₀)) (32000 * C), CΩ, Y, max k₁ k₂, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  have L := h1 i hi.1
  have hn := H.n_pos i
  have hf := h2 ⟨(i, 0), hn⟩ (by rw [H.k_eq]; exact hi.2)
  obtain ⟨u1, u2⟩ := h7 (R i) (S i 0) L hf
  set c := S i 0
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := L.prop_18_2a
  obtain ⟨q1, q2⟩ := L.prop_18_4b
  -- integers `a ≥ aΩ`
  have int : ∀ a : ℤ, max (max 1 (2 * (j₀ : ℝ))) (32000 * C) ≤ a →
      2 * j₀ ≤ a.toNat ∧ 32000 * C ≤ a.toNat ∧
        ((a.toNat : ℕ) : ℝ) = a ∧ ((a.toNat : ℕ) : ℂ) = a := by
    intro a ha
    simp only [max_le_iff] at ha
    have h0 : (0 : ℤ) ≤ a := by
      have : (0 : ℝ) ≤ a := by linarith [ha.1.1]
      exact_mod_cast this
    have e : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h0
    have e1 : ((a.toNat : ℕ) : ℝ) = a := by exact_mod_cast e
    have e2 : ((a.toNat : ℕ) : ℂ) = a := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) e
    refine ⟨?_, by rw [e1]; exact ha.2, e1, e2⟩
    have h3 : ((2 * j₀ : ℕ) : ℝ) ≤ (a.toNat : ℕ) := by rw [e1]; push_cast; exact ha.1.2
    exact_mod_cast h3
  have hG : ∀ z : ℂ, z.im < -Y → z ∈ Chains.hornDom (R i).F c.psi ((R i).D 0) ∧
      ‖Chains.hornG (R i).F c.psi c.phi ((R i).D 0) z‖ ≤ C₇ / |z.im| ∧
      ‖Chains.hornG (R i).F c.psi c.phi ((R i).D 0) z‖ ≤ 1 := by
    intro z hz
    obtain ⟨a1, a2⟩ := u2 z hz
    refine ⟨a1, ?_⟩
    classical
    rw [Chains.hornG, dite_eq_left a1]
    exact a2 _ (Nat.find_spec a1)
  exact
  { f_diff := f_diff _
    isOpen_D₀ := L.open_D
    maps := L.mapsD
    zero_mem := L.zero_mem
    φ_diff := p3
    φ_zero := p5
    φ_add := p4
    Ω_open := fun a r ha hr hra => by
      obtain ⟨i1, i2, i3, i4⟩ := int a ha
      have := L.lemma_18_3a i1 i2 hr (by rw [i3]; exact hra)
      exact ⟨this.1, this.2.1⟩
    Ω_conf := fun a r ha hr hra => by
      obtain ⟨i1, i2, i3, i4⟩ := int a ha
      have := L.lemma_18_3a i1 i2 hr (by rw [i3]; exact hra)
      exact ⟨this.2.2.2.1, by rw [this.2.2.2.2.1, i4]⟩
    Ω_mono := fun a a' r r' ha hr hra ha' hr' hra' hs => by
      obtain ⟨i1, i2, i3, i4⟩ := int a ha
      obtain ⟨i1', i2', i3', i4'⟩ := int a' ha'
      exact L.lemma_18_3c i1 i2 hr (by rw [i3]; exact hra) hr' (by rw [i4, i4']; exact hs)
        (L.lemma_18_3a i1' i2' hr' (by rw [i3']; exact hra')).2.2.1
    Ψ_diff := q1
    Ψ_semi := q2
    branch := fun V hVo hVs hdis y₀ hy => by
      refine L.lemma_18_6 (hRM V hVo hVs ?_) hdis hy
      rintro rfl
      exact disjoint_left.1 hdis (mem_univ ((f (R i).c)^[1] 0)) (subset_closure ⟨1, le_rfl, rfl⟩)
    one_le := hY
    upper := fun z hz ⟨j, hj⟩ => u1 z hz j hj
    lower := fun z hz => ⟨(hG z hz).1, (hG z hz).2.2⟩
    decay := ⟨C₇, fun z hz => (hG z hz).2.1⟩
    pull := fun a m' l ha hm hma p hp => by
      obtain ⟨i1, i2, i3, i4⟩ := int a ha
      obtain ⟨⟨φ, hφ⟩, hd⟩ := h8 (R i) c L (H.basins i) hn a.toNat m' l i1 i2
        (by rw [i3]; exact hma) p hp
      refine ⟨hφ.isSimplyConnected, fun z hz w hw => ?_⟩
      obtain ⟨k, hk⟩ := hypSeg_of_conf hφ hz.1 hw.1
      exact ⟨k, _, hk, hd z hz.1 w hw.1 (by rw [i4]; exact hz.2.2) (by rw [i4]; exact hw.2.2)⟩
    post := post_18 L (H.basins i) hn }

/--
The facts of Section 18 in `Chains.Julia`; the first two (compactness of the filled Julia set and
connectedness of
its complement) are the ACCEPTED fields of that structure. -/
theorem chains_julia {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ}
    (H : RootHyp R S r) :
    ∃ k₀ : ℕ,
      ∀ i,
        k₀ ≤ (R i).k →
          IsCompact (Kf (R i).c) →
            IsPreconnected (Kf (R i).c)ᶜ →
              Chains.Julia (f (R i).c) (R i).n (S i 0).psi ((R i).D 0) :=
  by
  obtain ⟨C, j₀, k₁, h1⟩ := H.loc
  exact ⟨k₁, fun i hi hK hK' => ⟨hK, hK', rfl, (h1 i hi).vertex_18⟩⟩

/-! ## The statements for the family

`S i 0` is the component `i` in phase 0: `ch j 0 x` is the point with the position `x` in the
chart at the turn `j`,
`A j 0`, `b j 0` are the incoming and outgoing coordinates `A_j`, `b_j` at the root. All constants
are chosen before the
component `i`. "For large `k`" is `k₀ ≤ k`. -/

section family
variable {ι : Type*} {R : ι → Root} {S : ι → ℕ → Comp} {r : ℝ} (H : RootHyp R S r)
include H

/--
**Proposition 18.2.** (a) The limit `ϕ(z) = lim A_j(F_*^j(z))` exists on `D₀`, locally uniformly;
`ϕ` is holomorphic,
`ϕ ∘ F_* = ϕ + 1`, `ϕ(0) = 0`, `ϕ(u_j) = j`, and `|ϕ| ≤ C_b` on the hyperbolic ball of radius `b`
about `0`.
(b) (18.1) on the disk `|x| < 1/200` of the chart at the turn `j ≥ jϕ`, so `rϕ = 1/200` (the paper
has `1/(1200π)`).
-/
theorem prop_18_2 :
    ∃ k₀ : ℕ,
      (∀ i,
          k₀ ≤ (R i).k →
            (∀ z ∈ (R i).D 0,
                Tendsto (fun j => (S i 0).A j 0 ((R i).F^[j] z)) atTop
                  (𝓝 ((S i 0).phi z))) ∧
              TendstoLocallyUniformlyOn (fun j z => (S i 0).A j 0 ((R i).F^[j] z))
                  (S i 0).phi atTop ((R i).D 0) ∧
                DifferentiableOn ℂ (S i 0).phi ((R i).D 0) ∧
                  (∀ z ∈ (R i).D 0, (S i 0).phi ((R i).F z) = (S i 0).phi z + 1) ∧
                    (S i 0).phi 0 = 0 ∧ ∀ j, (S i 0).phi ((R i).F^[j] 0) = j) ∧
        (∀ b : ℝ,
            ∃ Cb : ℝ,
              ∀ i,
                k₀ ≤ (R i).k →
                  ∀ z ∈ (R i).D 0, hypDist ((R i).D 0) 0 z ≤ b → ‖(S i 0).phi z‖ ≤ Cb) ∧
          ∃ Cϕ : ℝ,
            ∃ jϕ : ℕ,
              ∀ i,
                k₀ ≤ (R i).k →
                  ∀ j,
                    jϕ ≤ j →
                      ∀ x : ℂ,
                        ‖x‖ < 1 / 200 →
                          (S i 0).ch j 0 x ∈ (R i).D 0 ∧
                            ‖(S i 0).phi ((S i 0).ch j 0 x) - j -
                                  (S i 0).A j 0 ((S i 0).ch j 0 x)‖ ≤
                              Cϕ / j :=
  by
  obtain ⟨C, j₀, k₀, h⟩ := H.loc
  refine
    ⟨k₀, fun i hi => (h i hi).prop_18_2a, fun b => ?_, 2 * C, j₀, fun i hi j hj x hx =>
      ⟨(h i hi).disk j hj x (by linarith), (h i hi).prop_18_2b hj hx⟩⟩
  obtain ⟨Cb, J, -, -, h2⟩ := ball_18_2 C j₀ b
  refine ⟨Cb, fun i hi z hz hzb => ?_⟩
  obtain ⟨Φ, h3, h4, h5⟩ := (h i hi).conj
  have e := h3.map_inv hz
  set ζ : ℍ := ⟨Conf.inv Φ z, h3.inv_mem hz⟩
  have e' : Φ ζ = z := e
  have h6 := h3.hypDist_eq UpperHalfPlane.I ζ
  rw [e', show Φ (UpperHalfPlane.I : ℍ) = 0 from h4] at h6
  rw [h6, dist_comm] at hzb
  have := (h2 (R i) (S i 0) (h i hi) Φ h3 h4 h5 ζ hzb).2.2.2
  rwa [e'] at this

/--
**Lemma 18.3**, with `Ω_a(r) = Om D₀ c a r`, the component of `ϕ⁻¹(D(a,r))` in `D₀` that contains
`u_a`.
-/
theorem lemma_18_3 :
    ∃ aΩ k₀ : ℕ,
      ∀ i,
        k₀ ≤ (R i).k →
          ∀ a : ℕ,
            aΩ ≤ a →
              ∀ r : ℝ,
                0 < r →
                  r ≤ 2 * cOm * a →
                    (InjOn (S i 0).phi (Om ((R i).D 0) (S i 0) a r) ∧
                        (S i 0).phi '' Om ((R i).D 0) (S i 0) a r = ball (a : ℂ) r ∧
                          Om ((R i).D 0) (S i 0) a r ⊆ (S i 0).ch a 0 '' ball 0 (1 / 400)) ∧
                      (∀ j : ℕ,
                          |(j : ℝ) - a| < r → (R i).F^[j] 0 ∈ Om ((R i).D 0) (S i 0) a r) ∧
                        ∀ a' : ℕ,
                          aΩ ≤ a' →
                            ∀ r' : ℝ,
                              0 < r' →
                                r' ≤ 2 * cOm * a' →
                                  ball (a' : ℂ) r' ⊆ ball (a : ℂ) r →
                                    Om ((R i).D 0) (S i 0) a' r' ⊆
                                      Om ((R i).D 0) (S i 0) a r :=
  by
  obtain ⟨C, j₀, k₀, h⟩ := H.loc
  obtain ⟨aΩ, -, hb⟩ := exists_big C j₀ 0
  refine ⟨aΩ, k₀, fun i hi a ha r hr hra => ?_⟩
  have L := h i hi
  have hba := hb.mono ha
  obtain ⟨-, -, -, h4, h5, h6⟩ := L.lemma_18_3a hba.ge hba.C_le hr hra
  refine
    ⟨⟨h4, h5, by rw [h6]; exact image_mono fun x hx => hx.1⟩, fun j hj => ?_,
      fun a' ha' r' hr' hra' hs => ?_⟩
  · rw [← L.u_eq]; exact L.lemma_18_3b hba.ge hba.C_le hr hra hj
  · have hba' := hb.mono ha'
    exact
      L.lemma_18_3c hba.ge hba.C_le hr hra hr' hs
        (L.lemma_18_3a hba'.ge hba'.C_le hr' hra').2.2.1

/--
**Proposition 18.4**, with `c'₂ = 1/2000`: (a) existence of `Ψ_l(y) = lim F_*^{m-l}(P_m(y))`, its
place in the chart at
the turn `l`, `b_l(Ψ_l(y)) = y + O(1/l)` with the derivative `1 + O(l⁻²)`; (b) `Ψ` is entire,
`Ψ(l+y) = Ψ_l(y)` and
`F_*(Ψ(y+1)) = Ψ(y)`; (c) univalence and the derivative on `|y| < c'₂ l`; (d) `Ψ(l+y) → α`.
-/
theorem prop_18_4 :
    ∃ C₁₈ : ℝ,
      ∃ lΨ k₀ : ℕ,
        ∀ i,
          k₀ ≤ (R i).k →
            (Differentiable ℂ (S i 0).psi ∧
                ∀ y, (R i).F ((S i 0).psi (y + 1)) = (S i 0).psi y) ∧
              (∀ l : ℕ,
                  lΨ ≤ l →
                    (∀ y : ℂ,
                        ‖y‖ < l / 2000 →
                          Tendsto (fun m => (R i).F^[m] ((S i 0).P (l + m) y)) atTop
                              (𝓝 ((S i 0).psi (l + y))) ∧
                            (∃ x,
                                (S i 0).psi (l + y) = (S i 0).ch l 0 x ∧
                                  ‖x - (-1 / 2)‖ < 1 / 200 ∧
                                    (S i 0).bx l 0 x = (S i 0).Bi l y) ∧
                              ‖(S i 0).Bi l y - y‖ ≤ C₁₈ / l ∧
                                DifferentiableAt ℂ ((S i 0).Bi l) y ∧
                                  ‖deriv ((S i 0).Bi l) y - 1‖ ≤ C₁₈ / l ^ 2) ∧
                      InjOn (S i 0).psi (ball (l : ℂ) (l / 2000)) ∧
                        ∀ y ∈ ball (l : ℂ) (l / 2000),
                          ‖(S i 0).e l 0‖ / (4 * π * l) ≤ ‖deriv (S i 0).psi y‖ ∧
                            ‖deriv (S i 0).psi y‖ ≤ ‖(S i 0).e l 0‖ / l) ∧
                ∃ α,
                  (R i).F α = α ∧
                    Tendsto (fun j => (R i).F^[j] 0) atTop (𝓝 α) ∧
                      ∀ ε > (0 : ℝ),
                        ∃ l₀ : ℕ,
                          ∀ l ≥ l₀,
                            ∀ y ∈ ball (l : ℂ) (l / 2000), ‖(S i 0).psi y - α‖ < ε :=
  by
  obtain ⟨C, j₀, k₀, h⟩ := H.loc
  obtain ⟨lΨ, -, hb⟩ := exists_big C j₀ 0
  refine ⟨16000 * C, lΨ, k₀, fun i hi => ?_⟩
  have L := h i hi
  refine ⟨L.prop_18_4b, fun l hl => ⟨fun y hy => ?_, L.prop_18_4c (hb.mono hl)⟩, ?_⟩
  · have hbl := hb.mono hl
    obtain ⟨n1, n2, n3, -⟩ := L.big_num hbl
    obtain ⟨a1, a2, a3, -⟩ := L.prop_18_4a hbl (y := y) (by linarith)
    obtain ⟨a5, a6⟩ := L.prop_18_4a' hbl hy
    exact ⟨a1, a2, a3.trans (by gcongr; linarith), a5, a6⟩
  · obtain ⟨α, -, h2, h3, h4⟩ := L.vertex
    exact ⟨α, h2, h3.congr fun j => L.u_eq j, fun ε hε => L.prop_18_4d h3 h4 hε⟩

/-- **Lemma 18.6**, with the Riemann mapping theorem as a hypothesis. -/
theorem lemma_18_6 (hRM : RiemannMapping) :
    ∃ k₀ : ℕ,
      ∀ i,
        k₀ ≤ (R i).k →
          ∀ V : Set ℂ,
            IsOpen V →
              IsSimplyConnected V →
                Disjoint V (closure {z | ∃ m ≥ 1, z = (f (R i).c)^[m] 0}) →
                  ∀ y₀,
                    (S i 0).psi y₀ ∈ V →
                      deriv (S i 0).psi y₀ ≠ 0 ∧
                        ∃ Λ : ℂ → ℂ,
                          DifferentiableOn ℂ Λ V ∧
                            Λ ((S i 0).psi y₀) = y₀ ∧ ∀ z ∈ V, (S i 0).psi (Λ z) = z :=
  by
  obtain ⟨aΩ, CΩ, Y, k₀, h⟩ := chains_root H hRM
  exact ⟨k₀, fun i hi => (h i hi).branch⟩

/-- **Proposition 18.7** for the family; `y ∈ E` means `F_*^j(Ψ(y)) ∈ D₀` for some `j`, and then
`G(y) = y + ϕ(F_*^j(Ψ(y))) - j` for every such `j`. -/
theorem prop_18_7_family : ∃ Y C₇ : ℝ, ∃ k₀ : ℕ, 1 ≤ Y ∧ ∀ i, k₀ ≤ (R i).k →
    (∀ y : ℂ, Y < y.im → ∀ j : ℕ, (R i).F^[j] ((S i 0).psi y) ∉ (R i).D 0) ∧
    ∀ y : ℂ, y.im < -Y → (∃ j : ℕ, (R i).F^[j] ((S i 0).psi y) ∈ (R i).D 0) ∧
      ∀ j : ℕ, (R i).F^[j] ((S i 0).psi y) ∈ (R i).D 0 →
        ‖y + (S i 0).phi ((R i).F^[j] ((S i 0).psi y)) - j‖ ≤ C₇ / |y.im| ∧
        ‖y + (S i 0).phi ((R i).F^[j] ((S i 0).psi y)) - j‖ ≤ 1 := by
  obtain ⟨C, j₀, k₁, h1⟩ := H.loc
  obtain ⟨J, k₂, h2⟩ := exists_fine H.passage δ7_pos
  obtain ⟨Y, C₇, hY, -, -, h7⟩ := prop_18_7 C j₀ J
  refine ⟨Y, C₇, max k₁ k₂, hY, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  exact h7 (R i) (S i 0) (h1 i hi.1) (h2 ⟨(i, 0), H.n_pos i⟩ (by rw [H.k_eq]; exact hi.2))

/-- **Proposition 18.8** for the family. -/
theorem prop_18_8_family :
    ∃ CΩ : ℝ,
      ∃ aΩ k₀ : ℕ,
        ∀ i,
          k₀ ≤ (R i).k →
            ∀ a m' L : ℕ,
              aΩ ≤ a →
                (m' : ℝ) + 1 / 2 ≤ 2 * cOm * a →
                  ∀ p,
                    (R i).F^[L] p ∈ Om ((R i).D 0) (S i 0) a (m' + 1 / 2) →
                      let V :=
                        connectedComponentIn
                          ((R i).F^[L] ⁻¹' Om ((R i).D 0) (S i 0) a (m' + 1 / 2)) p
                      (∃ φ, Conf φ V) ∧
                        ∀ z ∈ V,
                          ∀ w ∈ V,
                            ‖(S i 0).phi ((R i).F^[L] z) - a‖ ≤ m' →
                              ‖(S i 0).phi ((R i).F^[L] w) - a‖ ≤ m' →
                                hypDist V z w ≤ CΩ * (m' + 1) :=
  by
  obtain ⟨C, j₀, k₀, h⟩ := H.loc
  obtain ⟨CΩ, -, h8⟩ := prop_18_8 C j₀
  obtain ⟨aΩ, -, hb⟩ := exists_big C j₀ 0
  exact
    ⟨CΩ, aΩ, k₀, fun i hi a m' L ha hm p hp =>
      h8 (R i) (S i 0) (h i hi) (H.basins i) (H.n_pos i) a m' L (hb.mono ha).ge
        (hb.mono ha).C_le hm p hp⟩

end family

end MLC.Two
