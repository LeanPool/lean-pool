/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UrysohnsLemma
public import TauCeti.Analysis.Convex.SimplyConnected
public import TauCeti.Topology.Circle.Degree

/-!
# Continuous logarithms and winding numbers of maps in the plane

Let `f` be a continuous complex function without zeros on a punctured neighbourhood of `a`, or in
the neighbourhood of infinity. It can be written `f(w) = (w - a)ⁿ exp(l(w))` with `l` continuous,
and the integer `n` is the winding number of `f` around `0` along the circles with centre `a`. This
file develops this normal form, `HasWindingNumber F a f n`, for a filter `F`; the cases of interest
are `F = 𝓝[≠] a` and `F = cocompact ℂ`.

* `exists_continuousOn_log`: a continuous function without zeros on a convex open set of `ℂ` has a
  continuous logarithm.
* `exists_zpow_mul_exp_annulus`: the normal form exists on an annulus with centre `a`.
* `HasWindingNumber.unique`: the integer `n` is unique.
* `HasWindingNumber.exists_mem_forall_degree_eq`: it is the degree of the loop
  `t ↦ f(a + r e^{2πit}) / |f(a + r e^{2πit})|`, in the sense of `Circle.degree`.
* `HasWindingNumber.comp`: the winding number of a composition is the product of the winding
  numbers.
* `exists_prod_zpow_mul_exp`: a continuous function without zeros on a convex open set but for a
  finite set `Z` is `∏_{z ∈ Z} (w - z)^{n_z} exp(l(w))`, `n_z` being the winding number at `z`.
-/

@[expose] public noncomputable section

namespace LeanPool.PeriodicPlaneHomeomorphisms

open Complex Set Filter Topology
open scoped Real

/-! ### Logarithms -/

section Log

variable {X : Type*} [TopologicalSpace X]

/-- Two continuous functions with the same exponential on a preconnected space, equal at one point,
are equal. -/
theorem eq_of_exp_eq [PreconnectedSpace X] {l m : X → ℂ} (hl : Continuous l) (hm : Continuous m)
    (h : ∀ x, exp (l x) = exp (m x)) (x₀ : X) (h₀ : l x₀ = m x₀) : l = m :=
  isCoveringMap_exp.eq_of_comp_eq hl hm (funext fun x => Subtype.ext (h x)) x₀ h₀

/-- Two continuous functions with the same exponential on a preconnected set, equal at one point,
are equal. -/
theorem eqOn_of_exp_eq {s : Set X} (hs : IsPreconnected s) {l m : X → ℂ} (hl : ContinuousOn l s)
    (hm : ContinuousOn m s) (h : ∀ x ∈ s, exp (l x) = exp (m x)) {x₀ : X} (hx : x₀ ∈ s)
    (h₀ : l x₀ = m x₀) : EqOn l m s := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  intro x hx'
  exact congrFun (eq_of_exp_eq hl.domRestrict hm.domRestrict (fun y => h y y.property) ⟨x₀, hx⟩ h₀)
    ⟨x, hx'⟩

/-- A continuous function on a preconnected set, with constant exponential, is constant. -/
theorem eq_of_exp_eq_const {s : Set X} (hs : IsPreconnected s) {l : X → ℂ} (hl : ContinuousOn l s)
    {c : ℂ} (h : ∀ x ∈ s, exp (l x) = c) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : l x = l y :=
  (eqOn_of_exp_eq hs hl continuousOn_const (fun z hz => (h z hz).trans (h x hx).symm) hx rfl
    hy).symm

/-- A continuous function without zeros on a convex open set of `ℂ` has a continuous
logarithm. -/
theorem exists_continuousOn_log {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (h0 : ∀ w ∈ U, f w ≠ 0) :
    ∃ l : ℂ → ℂ, ContinuousOn l U ∧ ∀ w ∈ U, f w = exp (l w) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  obtain ⟨l, hl, hl'⟩ := exists_continuousOn_eqOn_exp_comp (hc.isSimplyConnected hne) hU hf
    fun ⟨w, hw, h⟩ => h0 w hw h
  exact ⟨l, hl, fun w hw => (hl' hw).symm⟩

end Log

/-! ### Winding numbers -/

/-- The function `f` has winding number `n` around `0` along the filter `F`, for the centre `a`:
`f(w) = (w - a)ⁿ exp(l(w))` for `w` in a set of `F`, with `l` continuous. For `F = 𝓝[≠] a` it is
the number of turns of `f(w)` around `0` when `w` turns once around `a` on a small circle; for
`F = cocompact ℂ`, on a large one. -/
def HasWindingNumber (F : Filter ℂ) (a : ℂ) (f : ℂ → ℂ) (n : ℤ) : Prop :=
  ∃ l : ℂ → ℂ, ∀ᶠ w in F, ContinuousAt l w ∧ f w = (w - a) ^ n * exp (l w)

/-- The filter `F` avoids `a`, and each set of `F` contains a circle with centre `a`. -/
structure IsCircularFilter (F : Filter ℂ) (a : ℂ) : Prop where
  ne : ∀ᶠ w in F, w ≠ a
  circle : ∀ s ∈ F, ∃ r > 0, Metric.sphere a r ⊆ s

theorem isCircularFilter_nhdsNE (a : ℂ) : IsCircularFilter (𝓝[≠] a) a where
  ne := eventually_mem_nhdsWithin
  circle s hs := by
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 hs
    refine ⟨r / 2, half_pos hr, fun w hw => h ⟨?_, fun h' => ?_⟩⟩
    · rw [Metric.mem_ball, Metric.mem_sphere.1 hw]
      exact half_lt_self hr
    · rw [Metric.mem_sphere, show w = a from h', dist_self] at hw
      exact (half_pos hr).ne hw

theorem isCircularFilter_cocompact (a : ℂ) : IsCircularFilter (cocompact ℂ) a where
  ne := by
    have := (isCompact_singleton (x := a)).compl_mem_cocompact
    exact this
  circle s hs := by
    obtain ⟨r, -, h⟩ := (Metric.hasBasis_cobounded_compl_closedBall a).mem_iff.1
      (Metric.cobounded_eq_cocompact (α := ℂ) ▸ hs)
    refine ⟨max r 0 + 1, by positivity, fun w hw => h ?_⟩
    rw [mem_compl_iff, Metric.mem_closedBall, Metric.mem_sphere.1 hw, not_le]
    exact (le_max_left _ _).trans_lt (lt_add_one _)

variable {F G : Filter ℂ} {a b : ℂ} {f g : ℂ → ℂ} {m n : ℤ}

theorem HasWindingNumber.congr (h : HasWindingNumber F a f n) (hfg : f =ᶠ[F] g) :
    HasWindingNumber F a g n := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, (hl.and hfg).mono fun w hw => ⟨hw.1.1, hw.2.symm.trans hw.1.2⟩⟩

theorem HasWindingNumber.mono (h : HasWindingNumber F a f n) (hG : G ≤ F) :
    HasWindingNumber G a f n := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, hl.filter_mono hG⟩

theorem HasWindingNumber.mul (hF : IsCircularFilter F a) (hf : HasWindingNumber F a f m)
    (hg : HasWindingNumber F a g n) : HasWindingNumber F a (fun w => f w * g w) (m + n) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨k, hk⟩ := hg
  refine ⟨fun w => l w + k w, (hF.ne.and (hl.and hk)).mono
    fun w ⟨hw, h1, h2⟩ => ⟨h1.1.add h2.1, ?_⟩⟩
  beta_reduce
  rw [h1.2, h2.2, exp_add, zpow_add₀ (sub_ne_zero.2 hw)]
  ring

theorem HasWindingNumber.zpow (hf : HasWindingNumber F a f m) (n : ℤ) :
    HasWindingNumber F a (fun w => f w ^ n) (m * n) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨fun w => n * l w, hl.mono fun w h1 => ⟨continuousAt_const.mul h1.1, ?_⟩⟩
  beta_reduce
  rw [h1.2, mul_zpow, ← zpow_mul, exp_intCast_mul]

theorem hasWindingNumber_exp {l : ℂ → ℂ} (hl : ∀ᶠ w in F, ContinuousAt l w) :
    HasWindingNumber F a (fun w => exp (l w)) 0 :=
  ⟨l, hl.mono fun w h => ⟨h, by rw [zpow_zero, one_mul]⟩⟩

theorem hasWindingNumber_id : HasWindingNumber F a (fun w => w - a) 1 :=
  ⟨0, .of_forall fun w => ⟨continuousAt_const, by simp⟩⟩

theorem hasWindingNumber_const {c : ℂ} (hc : c ≠ 0) : HasWindingNumber F a (fun _ => c) 0 :=
  (hasWindingNumber_exp (l := fun _ => log c) (.of_forall fun _ => continuousAt_const)).congr
    (.of_forall fun _ => exp_log hc)

/-- A function which is near to a nonzero constant has winding number `0`. -/
theorem hasWindingNumber_of_tendsto {c : ℂ} (hc : c ≠ 0) (hf : ∀ᶠ w in F, ContinuousAt f w)
    (h : Tendsto f F (𝓝 c)) : HasWindingNumber F a f 0 := by
  refine ⟨fun w => log c + log (f w / c), ?_⟩
  have h1 : Tendsto (fun w => f w / c) F (𝓝 1) := by
    simpa [div_self hc] using h.div_const c
  have h2 := h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  refine (hf.and h2).mono fun w hw => ⟨?_, ?_⟩
  · exact continuousAt_const.add ((hw.1.div_const c).clog hw.2)
  · rw [exp_add, exp_log hc, exp_log (slitPlane_ne_zero hw.2), zpow_zero, one_mul,
      mul_div_cancel₀ _ hc]

/-- The winding number is unique. -/
theorem HasWindingNumber.unique (hF : IsCircularFilter F a) (h : HasWindingNumber F a f m)
    (h' : HasWindingNumber F a f n) : m = n := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  obtain ⟨r, hr, hs⟩ := hF.circle _ (hl.and hk)
  let c (t : ℝ) : ℂ := a + exp (Real.log r + t * I)
  have hc : Continuous c := by fun_prop
  have hc' : ∀ t, c t ∈ Metric.sphere a r := fun t => by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_exp]
    simp [Real.exp_log hr]
  let d (t : ℝ) : ℂ := (m - n) * (Real.log r + t * I) + (l (c t) - k (c t))
  have hd : Continuous d := by
    refine Continuous.add (by fun_prop) (Continuous.sub ?_ ?_)
    · exact continuous_iff_continuousAt.2 fun t =>
        ContinuousAt.comp (hs (hc' t)).1.1 hc.continuousAt
    · exact continuous_iff_continuousAt.2 fun t =>
        ContinuousAt.comp (hs (hc' t)).2.1 hc.continuousAt
  have h1 : ∀ t, exp (d t) = 1 := fun t => by
    have h2 := (hs (hc' t)).1.2.symm.trans (hs (hc' t)).2.2
    rw [show c t - a = exp (Real.log r + t * I) from add_sub_cancel_left _ _, ← exp_intCast_mul,
      ← exp_intCast_mul, ← exp_add, ← exp_add] at h2
    rw [show d t = (m * (Real.log r + t * I) + l (c t)) - (n * (Real.log r + t * I) + k (c t)) by
      simp only [d]; ring, exp_sub, h2, div_self (exp_ne_zero _)]
  have h3 : d 0 = d (2 * π) := eq_of_exp_eq_const isPreconnected_univ hd.continuousOn
    (fun t _ => h1 t) (mem_univ _) (mem_univ _)
  have h4 : c (2 * π) = c 0 := by
    simp only [c]
    push_cast
    rw [exp_add, exp_two_pi_mul_I, exp_add, zero_mul, exp_zero]
  simp only [d, h4] at h3
  have h5 : ((m : ℂ) - n) * (2 * π * I) = 0 := by
    push_cast at h3
    linear_combination -h3
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact_mod_cast sub_eq_zero.1 h6
  · exact (two_pi_I_ne_zero h6).elim

/-- The winding number of a composition is the product of the winding numbers. -/
theorem HasWindingNumber.comp (hf : HasWindingNumber G b f m)
    (hg : HasWindingNumber F a (fun w => g w - b) n) (h : Tendsto g F G)
    (hc : ∀ᶠ w in F, ContinuousAt g w) : HasWindingNumber F a (fun w => f (g w)) (n * m) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨k, hk⟩ := hg
  refine ⟨fun w => m * k w + l (g w), (hk.and ((h.eventually hl).and hc)).mono
    fun w ⟨h1, h2, h3⟩ => ⟨(continuousAt_const.mul h1.1).add
      (ContinuousAt.comp h2.1 h3), ?_⟩⟩
  have h4 : g w - b = (w - a) ^ n * exp (k w) := h1.2
  beta_reduce
  rw [h2.2, h4, mul_zpow, ← zpow_mul, exp_add, exp_intCast_mul, mul_assoc]

/-- The winding number is the degree of the loop of the directions of `f` on the circles with
centre `a` which are in a certain set of `F`. -/
theorem HasWindingNumber.exists_mem_forall_degree_eq (h : HasWindingNumber F a f n) :
    ∃ s ∈ F, ∀ r > 0, Metric.sphere a r ⊆ s → ∀ {x : Circle} (γ : Path x x),
      (∀ t : unitInterval, (γ t : ℂ) = f (circleMap a r (2 * π * t)) /
        ‖f (circleMap a r (2 * π * t))‖) → Circle.degree γ = n := by
  obtain ⟨l, hl⟩ := h
  refine ⟨_, hl, fun r hr hs x γ hγ => ?_⟩
  let c (t : unitInterval) : ℂ := circleMap a r (2 * π * t)
  have hcs : ∀ t, c t ∈ Metric.sphere a r := fun t => circleMap_mem_sphere a hr.le _
  have hc : Continuous c := by
    simp only [c, circleMap]
    fun_prop
  have hlc : Continuous fun t => l (c t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (hs (hcs t)).1 hc.continuousAt
  let θ (t : unitInterval) : ℝ := n * (2 * π * t) + (l (c t)).im
  have hθ : Continuous θ := by
    refine Continuous.add (by fun_prop) (continuous_im.comp hlc)
  refine Circle.degree_eq_of_sub_eq γ hθ (fun t => ?_) ?_
  · have h1 : f (c t) = (r ^ n * Real.exp (l (c t)).re : ℝ) * exp (θ t * I) := by
      have h2 : c t - a = r * exp ((2 * π * t : ℝ) * I) := by simp [c, circleMap]
      rw [(hs (hcs t)).2, h2, mul_zpow, ← exp_intCast_mul]
      conv_lhs => rw [← re_add_im (l (c t)), exp_add]
      simp only [θ]
      push_cast
      rw [add_mul, exp_add]
      ring_nf
    have h2 : 0 < r ^ n * Real.exp (l (c t)).re := by positivity
    ext
    rw [hγ t, Circle.coe_exp]
    change _ = f (c t) / ‖f (c t)‖
    rw [h1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg h2.le,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.2 h2.ne')]
  · have h1 : c 1 = c 0 := by simp [c, circleMap]
    simp only [θ, h1]
    push_cast
    simp

/-! ### Existence of the winding number -/

private theorem periodic_int {M : ℂ → ℂ} {S : Set ℂ}
    (hS : ∀ s ∈ S, ∀ k : ℤ, s + k * (2 * π * I) ∈ S)
    (h : ∀ s ∈ S, M (s + 2 * π * I) = M s) (s : ℂ) (hs : s ∈ S) (k : ℤ) :
    M (s + k * (2 * π * I)) = M s := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [← ih, ← h _ (hS s hs i)]
    congr 1
    push_cast
    ring
  | pred i ih =>
    rw [← ih, ← h _ (hS s hs (-i - 1))]
    congr 1
    push_cast
    ring

/-- A continuous function without zeros on the set of the `w ≠ a` with `log |w - a| ∈ J`, for an
open interval `J`, is `(w - a)ⁿ exp(l(w))`. -/
theorem exists_zpow_mul_exp_annulus {J : Set ℝ} (hJ : IsOpen J) (hc : OrdConnected J)
    (hne : J.Nonempty) (a : ℂ) (hf : ContinuousOn f {w | w ≠ a ∧ Real.log ‖w - a‖ ∈ J})
    (h0 : ∀ w, w ≠ a → Real.log ‖w - a‖ ∈ J → f w ≠ 0) :
    ∃ (n : ℤ) (l : ℂ → ℂ), ContinuousOn l {w | w ≠ a ∧ Real.log ‖w - a‖ ∈ J} ∧
      ∀ w, w ≠ a → Real.log ‖w - a‖ ∈ J → f w = (w - a) ^ n * exp (l w) := by
  let S : Set ℂ := {s | s.re ∈ J}
  have hSo : IsOpen S := hJ.preimage continuous_re
  have hSc : Convex ℝ S := hc.convex.linear_preimage reLm
  have hS : ∀ s ∈ S, ∀ k : ℤ, s + k * (2 * π * I) ∈ S := fun s hs k => by
    simpa [S] using hs
  have hlog : ∀ s : ℂ, a + exp s ≠ a ∧ Real.log ‖a + exp s - a‖ = s.re := fun s =>
    ⟨by simp, by rw [add_sub_cancel_left, norm_exp, Real.log_exp]⟩
  have hmaps : MapsTo (fun s => a + exp s) S {w | w ≠ a ∧ Real.log ‖w - a‖ ∈ J} := fun s hs =>
    ⟨(hlog s).1, (hlog s).2.symm ▸ hs⟩
  obtain ⟨L, hL, hL'⟩ := exists_continuousOn_log hSo hSc (f := fun s => f (a + exp s))
    (hf.comp (by fun_prop) hmaps) fun s hs => h0 _ (hmaps hs).1 (hmaps hs).2
  have hone : ∀ s ∈ S, s + 2 * π * I ∈ S := fun s hs => by simpa [S] using hs
  -- the number of turns
  have hD : ContinuousOn (fun s => L (s + 2 * π * I) - L s) S :=
    (hL.comp (by fun_prop) hone).sub hL
  have hD1 : ∀ s ∈ S, exp (L (s + 2 * π * I) - L s) = 1 := fun s hs => by
    rw [exp_sub, ← hL' s hs, ← hL' _ (hone s hs), exp_add, exp_two_pi_mul_I, mul_one,
      div_self (h0 _ (hmaps hs).1 (hmaps hs).2)]
  obtain ⟨j, hj⟩ := hne
  have hjS : (j : ℂ) ∈ S := by simpa [S] using hj
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (hD1 _ hjS)
  have hn' : ∀ s ∈ S, L (s + 2 * π * I) - L s = n * (2 * π * I) := fun s hs =>
    (eq_of_exp_eq_const hSc.isPreconnected hD hD1 hs hjS).trans hn
  let M (s : ℂ) : ℂ := L s - n * s
  have hM : ContinuousOn M S := hL.sub (by fun_prop)
  have hMp : ∀ s ∈ S, M (s + 2 * π * I) = M s := fun s hs => by
    simp only [M]
    linear_combination hn' s hs
  have hMe : ∀ s ∈ S, ∀ t, exp t = exp s → M t = M s := fun s hs t h => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
    rw [hk]
    exact periodic_int hS hMp s hs k
  refine ⟨n, fun w => M (log (w - a)), ?_, fun w hw hw' => ?_⟩
  · rintro w₀ ⟨hw₀, hw₀'⟩
    have h1 := sub_ne_zero.2 hw₀
    have hs₀ : log (w₀ - a) ∈ S := by simpa [S, log_re] using hw₀'
    refine ContinuousAt.continuousWithinAt ?_
    let s (w : ℂ) : ℂ := log (w₀ - a) + log ((w - a) / (w₀ - a))
    have hsc : ContinuousAt s w₀ := by
      refine continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_)
      rw [div_self h1]
      exact one_mem_slitPlane
    have hs : s w₀ = log (w₀ - a) := by simp [s, div_self h1]
    have h2 : ContinuousAt (fun w => M (s w)) w₀ :=
      ContinuousAt.comp (hM.continuousAt (hSo.mem_nhds (hs.symm ▸ hs₀))) hsc
    refine h2.congr ?_
    filter_upwards [hsc.preimage_mem_nhds (hSo.mem_nhds (hs.symm ▸ hs₀)),
      isOpen_ne.mem_nhds hw₀] with w h3 h4
    have h5 := sub_ne_zero.2 (show w ≠ a from h4)
    refine (hMe _ h3 _ ?_).symm
    rw [exp_log h5, exp_add, exp_log h1, exp_log (div_ne_zero h5 h1), mul_div_cancel₀ _ h1]
  · have h1 := sub_ne_zero.2 hw
    have h2 := hL' (log (w - a)) (by simpa [S, log_re] using hw')
    simp only [exp_log h1, add_sub_cancel] at h2
    simp only [M]
    rw [h2, exp_sub, exp_intCast_mul, exp_log h1, mul_div_cancel₀ _ (zpow_ne_zero _ h1)]

/-- The case of the plane without the point `a`. -/
theorem exists_zpow_mul_exp_compl (a : ℂ) (hf : ContinuousOn f {a}ᶜ) (h0 : ∀ w ≠ a, f w ≠ 0) :
    ∃ (n : ℤ) (l : ℂ → ℂ), ContinuousOn l {a}ᶜ ∧ ∀ w ≠ a, f w = (w - a) ^ n * exp (l w) := by
  have h : {w | w ≠ a ∧ Real.log ‖w - a‖ ∈ univ} = {a}ᶜ := by ext; simp
  obtain ⟨n, l, hl, hl'⟩ := exists_zpow_mul_exp_annulus isOpen_univ ordConnected_univ
    univ_nonempty a (by rwa [h]) fun w hw _ => h0 w hw
  exact ⟨n, l, by rwa [h] at hl, fun w hw => hl' w hw (mem_univ _)⟩

/-- A function which is continuous without zeros on a punctured neighbourhood of `a` has a winding
number at `a`. -/
theorem exists_hasWindingNumber_nhdsNE (hf : ∀ᶠ w in 𝓝[≠] a, ContinuousAt f w ∧ f w ≠ 0) :
    ∃ n, HasWindingNumber (𝓝[≠] a) a f n := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 hf
  have key : ∀ w, w ≠ a → Real.log ‖w - a‖ ∈ Iio (Real.log r) → w ∈ Metric.ball a r ∩ {a}ᶜ :=
    fun w hw h1 => ⟨by
      rw [mem_ball_iff_norm]
      exact (Real.log_lt_log_iff (norm_pos_iff.2 (sub_ne_zero.2 hw)) hr).1 h1, hw⟩
  obtain ⟨n, l, hl, hl'⟩ := exists_zpow_mul_exp_annulus (f := f)
    (isOpen_Iio (a := Real.log r)) ordConnected_Iio ⟨_, sub_one_lt _⟩ a
    (fun w hw => (h (key w hw.1 hw.2)).1.continuousWithinAt)
      fun w hw h1 => (h (key w hw h1)).2
  refine ⟨n, l, ?_⟩
  filter_upwards [inter_mem_nhdsWithin {a}ᶜ (Metric.ball_mem_nhds a hr)] with w ⟨hw, hw'⟩
  have h2 : ∀ w, w ≠ a → w ∈ Metric.ball a r → Real.log ‖w - a‖ ∈ Iio (Real.log r) :=
    fun w hw hw' => Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hw)) (mem_ball_iff_norm.1 hw')
  refine ⟨hl.continuousAt ?_, hl' w hw (h2 w hw hw')⟩
  filter_upwards [isOpen_ne.mem_nhds hw, Metric.isOpen_ball.mem_nhds hw'] with v hv hv'
  exact ⟨hv, h2 v hv hv'⟩

/-! ### Functions with finitely many zeros -/

theorem hasWindingNumber_zero_of_continuousAt {z : ℂ} (hf : ∀ᶠ w in 𝓝 z, ContinuousAt f w)
    (h : f z ≠ 0) : HasWindingNumber (𝓝[≠] z) z f 0 :=
  hasWindingNumber_of_tendsto h (hf.filter_mono nhdsWithin_le_nhds)
    (hf.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds)

/-- One can take away the point `a` from the zeros of `f`. -/
theorem exists_remove_zero {U Z : Set ℂ} (hU : IsOpen U) (hZ : IsClosed Z) (haU : a ∈ U)
    (haZ : a ∉ Z) (hf : ContinuousOn f (U \ insert a Z)) (h0 : ∀ w ∈ U \ insert a Z, f w ≠ 0)
    (h : HasWindingNumber (𝓝[≠] a) a f n) :
    ∃ k f' : ℂ → ℂ, (∀ w ≠ a, ContinuousAt k w) ∧ ContinuousOn f' (U \ Z) ∧
      (∀ w ∈ U \ Z, f' w ≠ 0) ∧ ∀ w ≠ a, f' w = f w * (w - a) ^ (-n) * exp (-k w) := by
  classical
  obtain ⟨l, hl⟩ := h
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 hl
  obtain ⟨χ, h1, h2, -⟩ := exists_continuous_zero_one_of_isClosed
    (Metric.isOpen_ball (x := a) (ε := r / 2)).isClosed_compl
    (Metric.isClosed_closedBall (x := a) (ε := r / 3)) (by
      refine disjoint_left.2 fun w hw hw' => hw ?_
      exact Metric.closedBall_subset_ball (by linarith) hw')
  let k (w : ℂ) : ℂ := χ w * l w
  have hk : ∀ w ≠ a, ContinuousAt k w := fun w hw => by
    by_cases hw' : w ∈ Metric.ball a r
    · exact (continuous_ofReal.comp χ.continuous).continuousAt.mul (h ⟨hw', hw⟩).1
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      have h3 : w ∈ (Metric.closedBall a (r / 2))ᶜ := fun h4 =>
        hw' (Metric.closedBall_subset_ball (half_lt_self hr) h4)
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h3] with v hv
      have h4 : χ v = 0 := h1 fun h5 => hv (Metric.ball_subset_closedBall h5)
      simp [k, h4]
  let f' (w : ℂ) : ℂ := if w = a then 1 else f w * (w - a) ^ (-n) * exp (-k w)
  have hf' : ∀ w ≠ a, f' w = f w * (w - a) ^ (-n) * exp (-k w) := fun w hw => ite_eq_right hw
  refine ⟨k, f', hk, fun w hw => ?_, fun w hw => ?_, hf'⟩
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hwa : w = a
    · subst hwa
      refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds w (show 0 < r / 3 by linarith)] with v hv
      by_cases hv' : v = w
      · exact (ite_eq_left hv').symm
      · have h3 : χ v = 1 := h2 (Metric.ball_subset_closedBall hv)
        have h4 := (h ⟨Metric.ball_subset_ball (by linarith) hv, hv'⟩).2
        have h5 : (v - w) ^ n * (v - w) ^ (-n) = 1 := by
          rw [← zpow_add₀ (sub_ne_zero.2 hv'), add_neg_cancel, zpow_zero]
        have h6 : exp (l v) * exp (-k v) = 1 := by
          rw [← exp_add, show k v = l v by simp [k, h3], add_neg_cancel, exp_zero]
        rw [hf' v hv', h4]
        linear_combination -exp (l v) * exp (-k v) * h5 - h6
    · have h3 : w ∈ U \ insert a Z := ⟨hw.1, fun h4 => h4.elim hwa hw.2⟩
      have h4 : IsOpen (U \ insert a Z) := hU.sdiff (isClosed_singleton.union hZ)
      have h5 : ContinuousAt (fun w => f w * (w - a) ^ (-n) * exp (-k w)) w :=
        ((hf.continuousAt (h4.mem_nhds h3)).mul ((continuousAt_id.sub continuousAt_const).zpow₀ _
          (Or.inl (sub_ne_zero.2 hwa)))).mul (hk w hwa).neg.cexp
      refine h5.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hwa] with v hv
      exact (hf' v hv).symm
  · by_cases hwa : w = a
    · rw [show f' w = 1 from ite_eq_left hwa]
      exact one_ne_zero
    · rw [hf' w hwa]
      exact mul_ne_zero (mul_ne_zero (h0 w ⟨hw.1, fun h4 => h4.elim hwa hw.2⟩)
        (zpow_ne_zero _ (sub_ne_zero.2 hwa))) (exp_ne_zero _)

/-- A continuous function without zeros on `U ∖ Z`, `U` a convex open set and `Z` a finite subset
of `U`, is `∏_{z ∈ Z} (w - z)^{n_z} exp(l(w))`, `n_z` the winding number at `z`. -/
theorem exists_prod_zpow_mul_exp {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) (n : ℂ → ℤ)
    (Z : Finset ℂ) (f : ℂ → ℂ) (hZU : ↑Z ⊆ U) (hf : ContinuousOn f (U \ Z))
    (h0 : ∀ w ∈ U \ (Z : Set ℂ), f w ≠ 0) (hn : ∀ z ∈ Z, HasWindingNumber (𝓝[≠] z) z f (n z)) :
    ∃ l : ℂ → ℂ, ContinuousOn l (U \ Z) ∧
      ∀ w ∈ U \ (Z : Set ℂ), f w = (∏ z ∈ Z, (w - z) ^ n z) * exp (l w) := by
  classical
  induction Z using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.coe_empty, sdiff_empty] at hf h0
    obtain ⟨l, hl, hl'⟩ := exists_continuousOn_log hU hc hf h0
    exact ⟨l, by simpa using hl, fun w hw => by simpa using hl' w hw.1⟩
  | insert a Z ha ih =>
    rw [Finset.coe_insert] at hZU hf h0
    have ha' : a ∉ (Z : Set ℂ) := by simpa using ha
    obtain ⟨k, f', hk, hf', h0', hkf⟩ := exists_remove_zero hU Z.finite_toSet.isClosed
      (hZU (mem_insert _ _)) ha' hf h0 (hn a (Finset.mem_insert_self _ _))
    obtain ⟨l, hl, hl'⟩ := ih f' ((subset_insert _ _).trans hZU) hf' h0' fun z hz => by
      have hza : z ≠ a := fun h => ha (h ▸ hz)
      have h1 : HasWindingNumber (𝓝[≠] z) z (fun w => (w - a) ^ (-n a)) 0 := by
        refine hasWindingNumber_zero_of_continuousAt ?_ (zpow_ne_zero _ (sub_ne_zero.2 hza))
        filter_upwards [isOpen_ne.mem_nhds hza] with w hw
        exact (continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl (sub_ne_zero.2 hw))
      have h2 : HasWindingNumber (𝓝[≠] z) z (fun w => exp (-k w)) 0 := by
        refine hasWindingNumber_exp (Eventually.filter_mono nhdsWithin_le_nhds ?_)
        filter_upwards [isOpen_ne.mem_nhds hza] with w hw
        exact (hk w hw).neg
      have h3 := ((hn z (Finset.mem_insert_of_mem hz)).mul (isCircularFilter_nhdsNE z) h1).mul
        (isCircularFilter_nhdsNE z) h2
      rw [add_zero, add_zero] at h3
      refine h3.congr (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      filter_upwards [isOpen_ne.mem_nhds hza] with w hw
      exact (hkf w hw).symm
    rw [Finset.coe_insert]
    refine ⟨fun w => k w + l w, fun w hw => ?_, fun w hw => ?_⟩
    · have hwa : w ≠ a := fun h => hw.2 (mem_insert_iff.2 (Or.inl h))
      exact ((hk w hwa).continuousWithinAt).add ((hl w ⟨hw.1, fun h => hw.2 (Or.inr h)⟩).mono
        (sdiff_subset_sdiff_right (subset_insert _ _)))
    · have hwa : w ≠ a := fun h => hw.2 (mem_insert_iff.2 (Or.inl h))
      have h1 := hl' w ⟨hw.1, fun h => hw.2 (Or.inr h)⟩
      rw [hkf w hwa] at h1
      have h2 : f w = f w * (w - a) ^ (-n a) * exp (-k w) * ((w - a) ^ n a * exp (k w)) := by
        have h3 : (w - a) ^ (-n a) * (w - a) ^ n a = 1 := by
          rw [← zpow_add₀ (sub_ne_zero.2 hwa), neg_add_cancel, zpow_zero]
        have h4 : exp (-k w) * exp (k w) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        linear_combination -f w * exp (-k w) * exp (k w) * h3 - f w * h4
      rw [h2, h1, Finset.prod_insert ha, exp_add]
      ring

/-- The product `∏ (w - z)^{n_z}` has winding number `∑ n_z` at infinity. -/
theorem hasWindingNumber_prod (n : ℂ → ℤ) (Z : Finset ℂ) :
    HasWindingNumber (cocompact ℂ) a (fun w => ∏ z ∈ Z, (w - z) ^ n z) (∑ z ∈ Z, n z) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa using hasWindingNumber_const (F := cocompact ℂ) (a := a) one_ne_zero
  | insert b Z hb ih =>
    simp only [Finset.prod_insert hb, Finset.sum_insert hb]
    refine HasWindingNumber.mul (isCircularFilter_cocompact a) ?_ ih
    have h1 : HasWindingNumber (cocompact ℂ) a (fun w => w - b) 1 := by
      have h2 : HasWindingNumber (cocompact ℂ) a (fun w => 1 + (a - b) / (w - a)) 0 := by
        refine hasWindingNumber_of_tendsto one_ne_zero ?_ ?_
        · filter_upwards [(isCircularFilter_cocompact a).ne] with w hw
          exact continuousAt_const.add (continuousAt_const.div (by fun_prop) (sub_ne_zero.2 hw))
        · have h3 : Tendsto (fun w : ℂ => (w - a)⁻¹) (cocompact ℂ) (𝓝 0) :=
            (tendsto_inv₀_cobounded.mono_left Metric.cobounded_eq_cocompact.ge).comp
              (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact
          simpa [div_eq_mul_inv] using (h3.const_mul (a - b)).const_add 1
      refine ((hasWindingNumber_id (a := a)).mul (isCircularFilter_cocompact a) h2).congr ?_
      filter_upwards [(isCircularFilter_cocompact a).ne] with w hw
      field_simp [sub_ne_zero.2 hw]
      ring
    simpa using h1.zpow (n b)

end LeanPool.PeriodicPlaneHomeomorphisms
