/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootActual
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimC
public import LeanPool.MandelbrotLocalConnectivity.PrimModel
public import LeanPool.MandelbrotLocalConnectivity.AlignModel
public import LeanPool.MandelbrotLocalConnectivity.CoverH

/-!
# The structure of a superattracting quadratic polynomial, I: centers, charts, internal rays

`f_a^p(0) = 0`. Every bounded Fatou component that is eventually mapped onto a component `U_i` of
the critical basin contains exactly one point whose orbit meets the critical cycle (`cen_unique`),
and it has a
chart on the closed disk that takes `0` to this point (`chart_exists`): for `U_i` by
Carathéodory's theorem, for the others by lifting. In any such charts `f` and `z ↦ -z` are `b ↦ u
b^d`, `|u| = 1` (`chart_map`), so
they map internal rays into internal rays. Hypotheses, all ACCEPTED: `Ident.RiemannMapping`,
`CoverFacts.Caratheodory`, `CoverFacts.HypJordan`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open MLC.Thurston (z)

namespace MLC.MFacts
open MLC.Prim MLC.CoverFacts MLC.Centers MLC.Delay MLC.FinOrb

variable {a : ℂ} {p : ℕ} {V W : Set ℂ}

lemma fill_eq (a : ℂ) : fill a = {w | Gr a w = 0} := RootActual.Kf_eq a
lemma int_fill (a : ℂ) : interior (fill a) = intK a := RootActual.int_Kf a
lemma fill_cpt (a : ℂ) : IsCompact (fill a) := RootActual.Kf_compact a

lemma comp_cp (hV : Prim.Comp (fill a) V) {w : ℂ} (hw : w ∈ V) : V = cp a w := by
  rw [hV.eq_comp hw, int_fill]; rfl

lemma U_eq (a : ℂ) (i : ℕ) : Prim.U a i = cp a (z a i) := by unfold Prim.U; rw [int_fill]; rfl

/-- a component without `0` contains no point with its negative, and `f` is injective on it
-/
lemma comp_neg (hRM : Ident.RiemannMapping) (hV : Prim.Comp (fill a) V) (h0 : (0 : ℂ) ∉ V)
    {u : ℂ} (hu : u ∈ V) : -u ∉ V := by
  rw [comp_cp hV hu] at h0 ⊢
  exact neg_notMem hRM h0 (mem_cp (by rw [← int_fill]; exact hV.sub_int hu))
lemma comp_inj (hRM : Ident.RiemannMapping) (hV : Prim.Comp (fill a) V) (h0 : (0 : ℂ) ∉ V) :
    InjOn (f a) V := fun u hu v hv h =>
  by
  rcases Prim.f_eq h with h | h
  · exact h
  · exact absurd (h ▸ hu) (comp_neg hRM hV h0 hv)

/-- the image of a component under an iterate is a component -/
lemma comp_iter (hV : Prim.Comp (fill a) V) (n : ℕ) : Prim.Comp (fill a) ((f a)^[n] '' V) := by
  induction n with
  | zero => simpa using hV
  | succ n ih => rw [iterate_succ', image_comp]; exact ih.image (fill_cpt a)

section Super
variable (hp : 0 < p) (h0 : z a p = 0)
include hp h0

lemma der0 (i : ℕ) : ‖deriv (f a)^[p] (z a i)‖ < 1 := by
  have h1 : deriv (f a)^[p] (z a i) = 0 := by
    rw [← z_mod h0 i, (hasDerivAt_iterate p a _).deriv]
    set j := i % p with hj
    have hjp : j < p := Nat.mod_lt _ hp
    rcases Nat.eq_zero_or_pos j with h | h
    · refine Finset.prod_eq_zero (Finset.mem_range.2 hp) ?_
      rw [h]; simp [z]
    · refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : p - j < p)) ?_
      rw [← z_add, Nat.sub_add_cancel hjp.le, h0, mul_zero]
  rw [h1, norm_zero]; exact one_pos

lemma z_intK (i : ℕ) : z a i ∈ intK a := by rw [← int_fill]; exact z_int hp h0 i

lemma U_step (i : ℕ) : f a '' Prim.U a i = Prim.U a (i + 1) := by
  rw [U_eq, U_eq, f_cp (z_intK hp h0 i)]; congr 1; exact (iterate_succ_apply' _ _ _).symm

lemma U_steps (i n : ℕ) : (f a)^[n] '' Prim.U a i = Prim.U a (i + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ', image_comp, ih, U_step hp h0]; rfl

/-- the point of the cycle in `U_i` is unique -/
lemma z_unique (hRM : Ident.RiemannMapping) {i j : ℕ} (h : z a j ∈ Prim.U a i) : z a j = z a i := by
  rw [U_eq] at h
  exact fix_unique hRM (z_fix h0 i) (z_intK hp h0 i) (der0 hp h0 i) h (z_fix h0 j)

omit hp h0 in
/-- if `f(V)` contains `a`, then `0 ∈ V` -/
lemma zero_mem (h : a ∈ f a '' V) : (0 : ℂ) ∈ V := by
  obtain ⟨v, hv, h⟩ := h
  have : v = 0 := by
    have h1 : f a v = f a 0 := by rw [h]; simp [f]
    rcases Prim.f_eq h1 with h | h <;> simpa using h
  exact this ▸ hv

omit hp h0 in
lemma eq_U0 (hV : Prim.Comp (fill a) V) (h : (0 : ℂ) ∈ V) : V = Prim.U a 0 := by
  rw [U_eq]; exact comp_cp hV h

/--
**The center of a component is unique**: at most one point has an orbit that meets the critical
cycle.
-/
theorem cen_unique (hRM : Ident.RiemannMapping) :
    ∀ (n : ℕ) (V : Set ℂ),
      Prim.Comp (fill a) V →
        ∀ u ∈ V, ∀ v ∈ V, (∃ i, (f a)^[n] u = z a i) → (∃ i, (f a)^[n] v = z a i) → u = v :=
  by
  intro n
  induction n with
  | zero =>
    rintro V hV u hu v hv ⟨i, hi⟩ ⟨j, hj⟩
    simp only [iterate_zero, id] at hi hj
    subst hi hj
    refine (z_unique hp h0 hRM ?_).symm
    rw [U_eq, ← comp_cp hV hu]; exact hv
  | succ n ih =>
    rintro V hV u hu v hv hi hj
    simp only [iterate_succ_apply] at hi hj
    have hW := hV.image (fill_cpt a)
    have key :
      ∀ x ∈ V,
        ∀ y ∈ V,
          (∃ i, (f a)^[n] (f a x) = z a i) →
            (∃ i, (f a)^[n] (f a y) = z a i) → f a x = f a y :=
      fun x hx y hy h1 h2 =>
      ih _ hW _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) h1 h2
    by_cases h : (0 : ℂ) ∈ V
    · have e0 : ∀ x ∈ V, (∃ i, (f a)^[n] (f a x) = z a i) → x = 0 := fun x hx h1 =>
        by
        have h2 := key x hx 0 h h1 ⟨n + 1, (iterate_succ_apply (f a) n 0).symm⟩
        rcases Prim.f_eq h2 with h | h <;> simpa using h
      rw [e0 u hu hi, e0 v hv hj]
    · exact comp_inj hRM hV h hu hv (key u hu v hv hi hj)

end Super

/-- `c` is the center of `V` -/
def Cen (a : ℂ) (V : Set ℂ) (c : ℂ) : Prop := c ∈ V ∧ ∃ n i, (f a)^[n] c = z a i

lemma Cen.at {c : ℂ} (_h : Cen a V c) {N : ℕ} (hN : ∃ n ≤ N, ∃ i, (f a)^[n] c = z a i) :
    ∃ i, (f a)^[N] c = z a i := by
  obtain ⟨n, hn, i, hi⟩ := hN
  exact
    ⟨N - n + i, by
      rw [← Nat.sub_add_cancel hn, iterate_add_apply, hi, ← z_add, Nat.sub_add_cancel hn]⟩

section Super
variable (hp : 0 < p) (h0 : z a p = 0)
include hp h0

lemma Cen.unique (hRM : Ident.RiemannMapping) (hV : Prim.Comp (fill a) V) {c c' : ℂ}
    (h : Cen a V c) (h' : Cen a V c') : c = c' :=
  by
  obtain ⟨n, i, hi⟩ := h.2
  obtain ⟨m, j, hj⟩ := h'.2
  exact
    cen_unique hp h0 hRM (max n m) V hV c h.1 c' h'.1 (h.at ⟨n, le_max_left _ _, i, hi⟩)
      (h'.at ⟨m, le_max_right _ _, j, hj⟩)

omit hp h0 in
lemma Cen.image {c : ℂ} (h : Cen a V c) : Cen a (f a '' V) (f a c) :=
  by
  obtain ⟨h1, n, i, hi⟩ := h
  refine ⟨mem_image_of_mem _ h1, n, i + 1, ?_⟩
  rw [← iterate_succ_apply, iterate_succ_apply', hi]
  exact (iterate_succ_apply' _ _ _).symm

omit hp h0 in
lemma Cen.neg {c : ℂ} (h : Cen a V c) : Cen a ((fun w => -w) '' V) (-c) :=
  by
  obtain ⟨h1, n, i, hi⟩ := h
  refine ⟨mem_image_of_mem _ h1, n + 1, i + 1, ?_⟩
  rw [iterate_succ_apply, Prim.f_neg, ← iterate_succ_apply, iterate_succ_apply', hi];
  exact (iterate_succ_apply' _ _ _).symm

lemma cen_U (i : ℕ) : Cen a (Prim.U a i) (z a i) := ⟨z_mem_U hp h0 i, 0, i, rfl⟩

omit hp h0 in
/-- a component that is mapped onto a component with a center has a center -/
lemma cen_back {n : ℕ} {c : ℂ} (h : Cen a ((f a)^[n] '' V) c) :
    ∃ c', Cen a V c' ∧ (f a)^[n] c' = c :=
  by
  obtain ⟨⟨c', h1, h2⟩, m, i, hi⟩ := h
  exact ⟨c', ⟨h1, m + n, i, by rw [iterate_add_apply, h2, hi]⟩, h2⟩

end Super

/-- a centered chart of `V` on the closed disk -/
structure Ch (a : ℂ) (V : Set ℂ) (g : ℂ → ℂ) : Prop where
  J : JordanChart g
  im : g '' ball 0 1 = V
  cen : Cen a V (g 0)

lemma Ch.cl {g : ℂ → ℂ} (h : Ch a V g) : g '' closedBall 0 1 = closure V := by
  rw [ParamFacts.jordan_closure h.J, h.im]

lemma Ch.rm {g : ℂ → ℂ} (h : Ch a V g) : RiemannMap g V (g 0) := ⟨h.J.diff, h.J.inj', h.im, rfl⟩

/-- the points of the circle are not in the component -/
lemma Ch.mem {g : ℂ → ℂ} (h : Ch a V g) {b : ℂ} (hb : b ∈ closedBall (0 : ℂ) 1)
    (hb' : g b ∈ V) : b ∈ ball (0 : ℂ) 1 :=
  by
  rw [← h.im] at hb'
  obtain ⟨b', h1, h2⟩ := hb'
  exact h.J.inj (ball_subset_closedBall h1) hb h2 ▸ h1

/--
`f` has a continuous inverse branch along a continuous map of the closed disk that omits `a`
-/
lemma exists_root {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (ha : ∀ b ∈ closedBall (0 : ℂ) 1, g b ≠ a) {v : ℂ} (hv : f a v = g 0) :
    ∃ s : ℂ → ℂ,
      ContinuousOn s (closedBall 0 1) ∧
        s 0 = v ∧ ∀ b ∈ closedBall (0 : ℂ) 1, f a (s b) = g b :=
  by
  set r : ℂ → ℂ := fun b => ((max 1 ‖b‖)⁻¹ : ℝ) * b with hr
  have hm : ∀ b : ℂ, 0 < max 1 ‖b‖ := fun b => one_pos.trans_le (le_max_left _ _)
  have hrc : Continuous r :=
    (continuous_ofReal.comp
          ((continuous_const.max continuous_norm).inv₀ fun b => (hm b).ne')).mul
      continuous_id
  have hrm : ∀ b, r b ∈ closedBall (0 : ℂ) 1 := fun b => by
    rw [mem_closedBall_zero_iff, hr, norm_mul, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (hm b).le), inv_mul_le_iff₀ (hm b), mul_one];
    exact le_max_right _ _
  have hri : ∀ b ∈ closedBall (0 : ℂ) 1, r b = b := fun b hb => by
    rw [mem_closedBall_zero_iff] at hb; simp [hr, max_eq_left hb]
  have h1 : (closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨s, s1, s2, s3⟩ :=
    Surf.exists_lift ((AlignM.double_f a).cov_iter 1) (convex_univ (𝕜 := ℝ) (E := ℂ))
      isOpen_univ (f := fun b => g (r b)) (hg.comp_continuous hrc hrm).continuousOn
      (fun b _ => by
        rintro ⟨k, hk, h⟩
        have hk : k = 0 := by simpa using hk
        subst hk
        exact ha _ (hrm b) (by simpa [f] using h.symm))
      (mem_univ 0) (e := v) (by simpa [hri 0 (by simp)] using hv)
  exact
    ⟨s, s1.mono (subset_univ _), s2, fun b hb => by have := s3 b (mem_univ _); rwa [hri b hb]
        at this⟩

section Super
variable (hp : 0 < p) (h0 : z a p = 0)
include hp h0

/-- **Centered charts exist** -/
theorem chart_exists (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan) :
    ∀ (m : ℕ) (V : Set ℂ),
      Prim.Comp (fill a) V → (∃ i, (f a)^[m] '' V = Prim.U a i) → ∃ g, Ch a V g :=
  by
  have base : ∀ i, ∃ g, Ch a (Prim.U a i) g := fun i =>
    by
    obtain ⟨φ, H⟩ := exists_cp hRM (mem_cp (z_intK hp h0 i))
    obtain ⟨g, g1, g2, g3⟩ := exists_ext hC hJ hp (z_fix h0 i) (der0 hp h0 i) H
    have e0 : g 0 = z a i := by rw [g3 (mem_ball_self one_pos), H.zero]
    refine ⟨g, ⟨g1, g2, H.diff.congr g3⟩, by rw [g3.image_eq, H.image, U_eq], ?_⟩
    rw [e0]
    exact cen_U hp h0 i
  intro m
  induction m with
  | zero => rintro V hV ⟨i, hi⟩; rw [iterate_zero, image_id] at hi; rw [hi]; exact base i
  | succ m ih =>
    rintro V hV ⟨i, hi⟩
    by_cases hz : (0 : ℂ) ∈ V
    · rw [eq_U0 hV hz]; exact base 0
    have hW := hV.image (fill_cpt a)
    obtain ⟨g, G⟩ := ih (f a '' V) hW ⟨i, by rw [← hi, iterate_succ, image_comp]⟩
    have haU : a ∈ interior (fill a) := by have := z_int hp h0 1; simpa [z, f] using this
    have hane : ∀ b ∈ closedBall (0 : ℂ) 1, g b ≠ a := fun b hb h =>
      by
      have h1 : a ∈ closure (f a '' V) := by rw [← G.cl, ← h]; exact mem_image_of_mem _ hb
      exact hz (zero_mem (hW.mem_of_int h1 haU))
    obtain ⟨v, hv, hv'⟩ := cen_back (n := 1) (V := V) (by simpa using G.cen)
    obtain ⟨s, s1, s2, s3⟩ := exists_root G.J.cont hane (v := v) (by simpa using hv')
    have hint : ∀ b ∈ ball (0 : ℂ) 1, s b ∈ interior (fill a) := fun b hb => by
      rw [← int_iff, s3 b (ball_subset_closedBall hb)];
      exact hW.sub_int (by rw [← G.im]; exact mem_image_of_mem _ hb)
    have hsV : s '' ball 0 1 ⊆ V :=
      hV.absorb ((convex_ball _ _).isPreconnected.image _ (s1.mono ball_subset_closedBall))
        (by rintro _ ⟨b, hb, rfl⟩; exact hint b hb)
        ⟨v, ⟨0, mem_ball_self one_pos, s2⟩, hv.1⟩
    refine
      ⟨s,
        ⟨s1, fun b hb b' hb' h => G.J.inj hb hb' (by rw [← s3 b hb, ← s3 b' hb', h]),
          fun b hb => ?_⟩,
        Subset.antisymm hsV fun u hu => ?_, by rwa [s2]⟩
    · -- holomorphic
      have hb0 : s b ≠ 0 := fun h => hz (h ▸ hsV (mem_image_of_mem _ hb))
      have hsc : ContinuousAt s b :=
        (s1.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hb)
      have hgd := (G.J.diff.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
      have h2 : (2 : ℂ) * s b ≠ 0 := mul_ne_zero two_ne_zero hb0
      have hsum : Tendsto (fun y => s y + s b) (𝓝[≠] b) (𝓝 (2 * s b)) := by
        rw [two_mul]
        exact (hsc.tendsto.add_const (s b)).mono_left nhdsWithin_le_nhds
      have : HasDerivAt s (deriv g b / (2 * s b)) b :=
        by
        rw [hasDerivAt_iff_tendsto_slope]
        refine ((hasDerivAt_iff_tendsto_slope.1 hgd).div hsum h2).congr' ?_
        filter_upwards [hsum.eventually_ne h2, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hb),
          self_mem_nhdsWithin] with y y1 y2 y3
        have y3 : y - b ≠ 0 := sub_ne_zero.2 y3
        rw [Pi.div_apply, slope_def_field, slope_def_field, ←
          s3 y (ball_subset_closedBall y2), ← s3 b (ball_subset_closedBall hb)]
        unfold f; field_simp; ring
      exact this.differentiableAt.differentiableWithinAt
    · have h1 : f a u ∈ g '' ball 0 1 := by rw [G.im]; exact mem_image_of_mem _ hu
      obtain ⟨b, hb, h2⟩ := h1
      rw [← s3 b (ball_subset_closedBall hb)] at h2
      have h3 : s b ∈ V := hsV (mem_image_of_mem _ hb)
      exact ⟨b, hb, comp_inj hRM hV hz h3 hu h2⟩

end Super

/-- **The maps in centered charts**: a proper holomorphic map between two components that takes
only the center to the center is `b ↦ u b^d` in centered charts. -/
theorem chart_map {T : ℂ → ℂ} {g h : ℂ → ℂ} (hT : Differentiable ℂ T) (G : Ch a V g)
    (H : Ch a W h) (hTV : MapsTo T V W) (hcl : ∀ w ∈ closure V, T w ∈ W → w ∈ V)
    (hc : ∀ w ∈ V, T w = h 0 ↔ w = g 0) : ∃ (u : ℂ) (d : ℕ), ‖u‖ = 1 ∧ 0 < d ∧ ∀ b ∈ closedBall (0
        : ℂ) 1, T (g b) = h (u * b ^ d) := by
  obtain ⟨χ, X⟩ := H.rm.inv
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcl1 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨χ', x1, x2⟩ := exists_inv (isCompact_closedBall (0 : ℂ) 1) H.J.cont H.J.inj
  rw [H.cl] at x1
  have hTc : MapsTo T (closure V) (closure W) := fun w hw => (closure_mono hTV.image_subset)
      (hT.continuous.continuousOn.image_closure (mem_image_of_mem _ hw))
  have hgV : ∀ b ∈ ball (0 : ℂ) 1, g b ∈ V := fun b hb => G.im ▸ mem_image_of_mem _ hb
  have hgcl : ∀ b ∈ closedBall (0 : ℂ) 1, g b ∈ closure V := fun b hb => G.cl ▸ mem_image_of_mem _
      hb
  -- the map in the charts
  set B : ℂ → ℂ := fun b => χ' (T (g b)) with hB
  have hBc : ContinuousOn B (closedBall 0 1) := x1.comp (hT.continuous.comp_continuousOn G.J.cont)
      fun b hb => hTc (hgcl b hb)
  have hBh : ∀ b ∈ closedBall (0 : ℂ) 1, B b ∈ closedBall (0 : ℂ) 1 ∧ h (B b) = T (g b) :=
      fun b hb => by
    have h1 := hTc (hgcl b hb)
    rw [← H.cl] at h1
    obtain ⟨b', h2, h3⟩ := h1
    rw [hB]; simp only []; rw [← h3, x2 b' h2]; exact ⟨h2, rfl⟩
  have hBm : ∀ b ∈ ball (0 : ℂ) 1, B b ∈ ball (0 : ℂ) 1 := fun b hb => by
    have h1 := hBh b (ball_subset_closedBall hb)
    exact H.mem h1.1 (by rw [h1.2]; exact hTV (hgV b hb))
  have hBχ : ∀ b ∈ ball (0 : ℂ) 1, B b = χ (T (g b)) := fun b hb => by
    rw [← (hBh b (ball_subset_closedBall hb)).2, X.left _ (hBm b hb)]
  have hBd : DifferentiableOn ℂ B (ball 0 1) := (X.diff.comp (hT.comp_differentiableOn G.J.diff)
      fun b hb => hTV (hgV b hb)).congr hBχ
  have hB1 : ∀ b : ℂ, ‖b‖ = 1 → ‖B b‖ = 1 := fun b hb => by
    have hb1 : b ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hb.le
    obtain ⟨h1, h2⟩ := hBh b hb1
    refine le_antisymm (mem_closedBall_zero_iff.1 h1) (not_lt.1 fun h3 => ?_)
    have h4 : T (g b) ∈ W := by rw [← h2, ← H.im]; exact mem_image_of_mem _ (mem_ball_zero_iff.2 h3)
    have := mem_ball_zero_iff.1 (G.mem hb1 (hcl _ (hgcl b hb1) h4))
    linarith
  have hBz : ∀ b ∈ ball (0 : ℂ) 1, B b = 0 ↔ b = 0 := fun b hb => by
    have h1 := (hBh b (ball_subset_closedBall hb)).2
    constructor
    · intro h2
      rw [h2] at h1
      exact G.J.inj' hb h00 ((hc _ (hgV b hb)).1 h1.symm)
    · rintro rfl
      exact H.J.inj' (hBm 0 h00) h00 (h1.trans ((hc _ (hgV 0 h00)).2 rfl))
  -- divide by the power
  have hBa : AnalyticAt ℂ B 0 := hBd.analyticAt (isOpen_ball.mem_nhds h00)
  have hne : ¬ ∀ᶠ b in 𝓝 (0 : ℂ), B b = 0 := fun h1 => by
    have h2 : ∀ᶠ b in 𝓝 (0 : ℂ), b = 0 := by
      filter_upwards [h1, isOpen_ball.mem_nhds h00] with b h3 h4 using (hBz b h4).1 h3
    have h3 : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
    obtain ⟨b, h4, h5⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {(0 :
        ℂ)}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
    exact h5 h4
  obtain ⟨d, k, k1, k2, k3⟩ := hBa.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  simp only [sub_zero, smul_eq_mul] at k3
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h1
    · have := k3.self_of_nhds
      rw [(hBz 0 h00).2 rfl, pow_zero, one_mul] at this; exact absurd this.symm k2
    · exact h1
  set Q : ℂ → ℂ := fun b => if b = 0 then k 0 else B b / b ^ d with hQ
  have hQk : Q =ᶠ[𝓝 0] k := by
    filter_upwards [k3] with b hb
    by_cases h1 : b = 0
    · simp [hQ, h1]
    · simp only [hQ, h1, ite_false]; rw [hb, mul_div_cancel_left₀ _ (pow_ne_zero _ h1)]
  have hBQ : ∀ b ∈ ball (0 : ℂ) 1, B b = Q b * b ^ d := fun b hb => by
    by_cases h1 : b = 0
    · rw [h1, (hBz 0 h00).2 rfl, zero_pow hd.ne', mul_zero]
    · simp only [hQ, h1, ite_false]; rw [div_mul_cancel₀ _ (pow_ne_zero _ h1)]
  have hQd : DifferentiableOn ℂ Q (ball 0 1) := fun b hb => by
    by_cases h1 : b = 0
    · subst h1; exact (k1.differentiableAt.congr_of_eventuallyEq hQk).differentiableWithinAt
    · have h2 : Q =ᶠ[𝓝 b] fun b => B b / b ^ d := by
        filter_upwards [isOpen_ne.mem_nhds h1] with y hy; simp only [hQ]; rw [ite_eq_right hy]
      exact (((hBd.differentiableAt (isOpen_ball.mem_nhds hb)).fun_div (differentiableAt_id.pow d)
          (pow_ne_zero _ h1)).congr_of_eventuallyEq h2).differentiableWithinAt
  have hQ0 : ∀ b ∈ ball (0 : ℂ) 1, Q b ≠ 0 := fun b hb h1 => by
    by_cases h2 : b = 0
    · apply k2
      simpa only [h2, hQ, ite_eq_left rfl] using h1
    · have := hBQ b hb; rw [h1, zero_mul] at this; exact h2 ((hBz b hb).1 this)
  obtain ⟨u, hu, hu'⟩ := const_norm hQd hQ0 fun ε e0 e1 => by
    -- `|Q|` is close to `1` at the circle
    have hK : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere _ _
    set q : ℂ → ℝ := fun b => ‖B b‖ / ‖b‖ ^ d with hq
    have hbdd : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ b : ℂ, r < ‖b‖ → ‖b‖ < 1 → 1 - ε ≤ q b ∧ q b ≤ 1 + ε :=
        by
      by_contra! hcon
      have hs : ∀ n : ℕ, ∃ b : ℂ, 1 - 1 / ((n : ℝ) + 2) < ‖b‖ ∧ ‖b‖ < 1 ∧ (1 - ε ≤ q b → 1 + ε < q
          b) := fun n => by
        have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have h3 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          have := n.cast_nonneg (α := ℝ)
          linarith
        obtain ⟨b, b1, b2, b3⟩ := hcon (1 - 1 / ((n : ℝ) + 2)) (by linarith) (by linarith)
        exact ⟨b, b1, b2, b3⟩
      choose b b1 b2 b3 using hs
      obtain ⟨y, hy, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n =>
          mem_closedBall_zero_iff.2 (b2 n).le
      have hy1 : ‖y‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 hy) ?_
        have l1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
          simpa using this.const_sub 1
        exact le_of_tendsto_of_tendsto (l1.comp hψ.tendsto_atTop) hlim.norm (Eventually.of_forall
            fun n => (b1 _).le)
      have hqc : ContinuousWithinAt q (closedBall 0 1) y := (hBc y hy).norm.div
          (continuous_norm.pow d).continuousWithinAt (by simp [hy1])
      have hqy : q y = 1 := by simp [hq, hB1 y hy1, hy1]
      have l2 : Tendsto (fun n => q (b (ψ n))) atTop (𝓝 1) := by
        rw [← hqy]
        exact hqc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
            mem_closedBall_zero_iff.2 (b2 _).le⟩)
      obtain ⟨n, n1, n2⟩ := ((l2.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).and
          (l2.eventually (gt_mem_nhds (show 1 < 1 + ε by linarith)))).exists
      exact lt_asymm n2 (b3 _ n1.le)
    obtain ⟨r, r0, r1, hr⟩ := hbdd
    refine ⟨r, r1, fun b b1 b2 => ?_⟩
    have hb0 : b ≠ 0 := norm_pos_iff.1 (r0.trans b1)
    have e : ‖Q b‖ = q b := by simp only [hQ, hb0, ite_false, hq]; rw [norm_div, norm_pow]
    obtain ⟨h1, h2⟩ := hr b b1 b2
    rw [e]
    exact ⟨h1, by nlinarith⟩
  refine ⟨u, d, hu, hd, fun b hb => ?_⟩
  have hE : EqOn B (fun b => u * b ^ d) (closedBall 0 1) := by
    rw [← hcl1]
    exact EqOn.of_subset_closure (s := ball 0 1) (fun b hb => by rw [hBQ b hb, hu' b hb])
        (by rwa [hcl1]) (by fun_prop) subset_closure Subset.rfl
  rw [← (hBh b hb).2, hE hb]

end MLC.MFacts
