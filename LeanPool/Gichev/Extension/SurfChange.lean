/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfLoop

/-!
# Effect of a smooth coordinate change on degree and order
-/

@[expose] public section

/-! A smooth coordinate transition has local degree equal to its orientation
sign. Composition with it preserves the finite order and pulls back the
first nonzero Taylor term by the differential at the centre. -/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real unitInterval
open scoped ContDiff

/-- The coordinate map is smooth on a neighborhood of the origin. -/
def SmoothMap (g : ℂ → ℂ) : Prop := ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ g z

/-- Signed Jacobian determinant of the real differential at zero. -/
def jac (g : ℂ → ℂ) := cross (fderiv ℝ g 0 1) (fderiv ℝ g 0 Complex.I)

variable {u p : Plane} {g f : ℂ → ℂ} {k : ℕ} {D : ℤ}

lemma linear_profile (s : Smooth u) (h : u 0 = 0) :
    ∃ v F, u =ᶠ[𝓝 0] v ∧ Division v 1 F ∧ ∀ z, F 0 z = fderiv ℝ u 0 z := by
  obtain ⟨v, t, e⟩ := s.extend
  have v0 : v 0 = 0 := e.eq_of_nhds.symm.trans h
  obtain ⟨F, H⟩ := division_of_jets (k := 1) t (by
    intro i hi
    have iz : i = 0 := by omega
    subst i
    ext z
    simp [v0])
  refine ⟨v, F, e, H, ?_⟩
  intro z
  rw [← H.top t, taylorTerm, (e.fderiv (𝕜 := ℝ)).eq_of_nhds]
  simp

lemma SmoothMap.cont (h : SmoothMap g) : ContinuousGerm g :=
  h.mono fun _ a => a.continuousAt

lemma SmoothMap.diff (h : SmoothMap g) : DifferentiableAt ℝ g 0 :=
  (Filter.Eventually.self_of_nhds h).differentiableAt (by simp)

lemma SmoothMap.profile (h : SmoothMap g) (g0 : g 0 = 0) :
    ∃ G : ℝ → ℂ → ℂ, Continuous (Function.uncurry G) ∧ G 0 = fderiv ℝ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (r : ℝ) (w : ℂ), z = r • w → g z = r • G r w := by
  have d (A : ℂ →L[ℝ] ℝ) : Smooth (A ∘ g) :=
    h.mono fun z s => A.contDiff.contDiffAt.comp z s
  have e (A : ℂ →L[ℝ] ℝ) : fderiv ℝ (A ∘ g) 0 = A.comp (fderiv ℝ g 0) :=
    (A.hasFDerivAt.comp (0 : ℂ) h.diff.hasFDerivAt).fderiv
  obtain ⟨u, F, a, b, c⟩ := linear_profile (d Complex.reCLM) (by simp [g0])
  obtain ⟨v, K, r, s, t⟩ := linear_profile (d Complex.imCLM) (by simp [g0])
  let G (x : ℝ) (z : ℂ) : ℂ := ⟨F x z, K x z⟩
  refine ⟨G, joined_cont b.smooth.continuous s.smooth.continuous, ?_, ?_⟩
  · funext z
    apply Complex.ext <;> simp [G, c, t, e]
  filter_upwards [a, r] with z az rz x w eq
  subst z
  have ax : (g (x • w)).re = x * F x w := by simpa using az.trans (b.eqn x w)
  have ay : (g (x • w)).im = x * K x w := by simpa using rz.trans (s.eqn x w)
  apply Complex.ext
  · simpa [G] using ax
  simpa [G] using ay

lemma linear_coords (L : Endomorphism) (z : ℂ) :
    L z = lin (L 1) (L Complex.I) (z.re, z.im) := by
  have e : z.re • (1 : ℂ) + z.im • Complex.I = z := by simp
  calc L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L e.symm
       _ = _ := by rw [map_add, map_smul, map_smul];simp [lin, mul_comm]

lemma jacobian_surj (a : jac g ≠ 0) : Function.Surjective (fderiv ℝ g 0) := by
  change Function.Surjective (fderiv ℝ g 0).toLinearMap
  apply LinearMap.injective_iff_surjective.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change fderiv ℝ g 0 z = 0 at hz
  rw [linear_coords] at hz
  by_contra ne
  exact lin_ne_zero a (v := (z.re, z.im)) (fun e =>
    ne (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))) hz

lemma SmoothMap.degree (h : SmoothMap g) (g0 : g 0 = 0) (a : jac g ≠ 0) :
    LocalDegree g (sgn (jac g)) := by
  obtain ⟨G, c, z, e⟩ := h.profile g0
  let L (r : ℝ) (t : I) := G r (phase (2 * π * t))
  have lc : Continuous (Function.uncurry L) := c.comp
    (show Continuous (fun w : ℝ × I => (w.1, phase (2 * π * w.2))) by unfold phase;fun_prop)
  have le (r : ℝ) : L r 1 = L r 0 := by simp [L, phase]
  have hw : Winds (L 0) (sgn (jac g)) := by
    have eq : L 0 = fun t =>
        lin (fderiv ℝ g 0 1) (fderiv ℝ g 0 Complex.I) (around 0 1 t) := by
      funext t
      unfold L
      rw [z, linear_coords]
      simp only [phase, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, around]
      simp
    rw [eq]
    exact lin_center a one_pos
  filter_upwards [all_small_circles e, self_mem_nhdsWithin,
    (winds_near L 0 lc le hw.1).filter_mono nhdsWithin_le_nhds] with r re hr near
  have rp : 0 < r := hr
  have W := (Winds.const (Complex.ofReal_ne_zero.mpr rp.ne')).mul ((near _).mp hw)
  have eq : (fun t => g (ringPt r t)) = fun t => (r : ℂ) * L r t := by
    funext t
    rw [←Complex.real_smul]
    exact re (2 * π * t) r (phase (2 * π * t)) Complex.real_smul.symm
  rw [eq, ← zero_add (sgn (jac g))]
  exact W

lemma SmoothMap.compose (h : SmoothMap g) (g0 : g 0 = 0) (s : Smooth u) : Smooth (u ∘ g) := by
  have t := (Filter.Eventually.self_of_nhds h.cont).tendsto
  rw [g0] at t
  filter_upwards [h, t.eventually s] with z hz hs
  exact hs.comp z hz

lemma RayLimits.compose_smooth (r : RayLimits u k p) (s : Smooth u)
    (h : SmoothMap g) (g0 : g 0 = 0) : RayLimits (u ∘ g) k (p ∘ fderiv ℝ g 0) := by
  obtain ⟨G, c, z, e⟩ := h.profile g0
  obtain ⟨v, F, m, _, H, rfl⟩ := germ_division s r
  intro w
  have cg : Continuous (fun t => G t w) :=
    c.comp (show Continuous (fun t : ℝ => (t, w)) by fun_prop)
  have cf : Continuous (fun t => F t (G t w)) := H.smooth.continuous.comp
    (continuous_id'.prodMk cg)
  have t : Tendsto (fun r : ℝ => r • w) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => r • w) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have b := (Filter.Eventually.self_of_nhds h.cont).tendsto
  rw [g0] at b
  rw [Function.comp_apply, ← z]
  apply (cf.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin, t.eventually e, (b.comp t).eventually m] with x hx h1 h2
  have xp : 0 < x := hx
  simp only [Function.comp_apply] at h2
  rw [Function.comp_apply, h2, h1 x w rfl, H.eqn, mul_div_cancel_left₀ _ (by positivity)]

theorem order_change (s : Smooth u) (o : JetOrder u k) (h : SmoothMap g) (g0 : g 0 = 0)
    (a : jac g ≠ 0) : JetOrder (u ∘ g) k ∧
      taylorTerm (u ∘ g) k = taylorTerm u k ∘ fderiv ℝ g 0 := by
  obtain ⟨r, n⟩ := o.limits s
  have H := r.compose_smooth s h g0
  have t := h.compose g0 s
  have j := (order_iff t).mpr ⟨_, H, nonzero_linear n (jacobian_surj a)⟩
  exact ⟨j, funext fun z => tendsto_nhds_unique ((j.limits t).1 z) (H z)⟩

theorem degree_change (c : ContinuousGerm f) (d : LocalDegree f D)
    (h : SmoothMap g) (g0 : g 0 = 0) (a : jac g ≠ 0) :
    LocalDegree (f ∘ g) (sgn (jac g) * D) :=
  degree_comp_signed c d h.cont g0 a (h.degree g0 a)

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
