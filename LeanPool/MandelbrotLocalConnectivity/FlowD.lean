/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlowC
public import LeanPool.MandelbrotLocalConnectivity.RootMap
public import LeanPool.MandelbrotLocalConnectivity.CoverF
public import LeanPool.MandelbrotLocalConnectivity.NoTwins

/-!
# The Leau-Fatou flower theorem for the iterates of `z² + c`

**`flower : RootMap.Flower`**, without hypotheses. The petals and the Fatou coordinates come from
`Par.leau_fatou` (for germs); new here is
* `lift_comp`: a map of a disk into the interior of `K_c` can be lifted under `f_c^L`, if the
  critical point is not in the components that the lift passes through;
* `crit_basin`: **the immediate basin of a petal contains a critical point of `f_c^n`**. If not,
  `χ(· + m)`, for the inverse `χ` of the Fatou coordinate, has lifts under `f_c^(nm)` to disks of
  radius `m` with
  values in `K_c`; by Cauchy's estimate `χ' = 0`.

The proof is written out in `notes-review/Flower-proof.md`, section 4.
-/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.Flw
open MLC.ParaJ (Par)
open MLC.FinOrb MLC.Delay MLC.Centers MLC.CoverFacts MLC.RootMap

variable {c α v : ℂ} {n N : ℕ}

/-! ## 1. Basins -/

/--
the direction of the orbits is constant on the components of the interior of the filled Julia set
(`RootMap.dir_const`, from the first two fields of `Flow`)
-/
lemma dir_cp {a : ℂ}
    (hdir :
      ∀ z,
        Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝 α) →
          (∀ k, (f c)^[n * k] z ≠ α) → ∃ v, N * a * v ^ N = -1 ∧ Dir c α n N v z)
    (hopn : ∀ v, N * a * v ^ N = -1 → IsOpen {z | Dir c α n N v z}) (hN : 0 < N)
    (hd : HasDerivAt (f c)^[n] 1 α) (hα : (f c)^[n] α = α) {z₀ : ℂ} (h0 : z₀ ∈ intK c)
    (hv : N * a * v ^ N = -1) (hz : Dir c α n N v z₀) : cp c z₀ ⊆ {z | Dir c α n N v z} :=
  by
  have v0 : v ≠ 0 := fun h => by rw [h, zero_pow hN.ne', mul_zero] at hv; norm_num at hv
  have hne : ∀ k, (f c)^[n * k] z₀ ≠ α := fun k hk =>
    by
    refine v0 (tendsto_nhds_unique hz (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [mul_add, Nat.add_comm (n * k), iterate_add_apply, hk, iter_mul, iterate_fixed hα,
      sub_self, mul_zero]
  have hJ : α ∉ intK c := notMem_intK hd hα (hz.lim hN) hne
  have h0V := mem_cp h0
  have hAo := hopn v hv
  have h1 :=
    vitali cp_open cp_conn cp_sub h0V (S := {z | Dir c α n N v z})
      (Eventually.frequently (mem_nhdsWithin_of_mem_nhds (hAo.mem_nhds hz))) fun x hx =>
      Dir.lim hx hN
  refine
    IsPreconnected.subset_left_of_subset_union (v :=
      ⋃ v' ∈ {v' : ℂ | v' ≠ v ∧ N * a * v' ^ N = -1}, {z | Dir c α n N v' z}) hAo
      (isOpen_biUnion fun v' hv' => hopn v' hv'.2) ?_ (fun z hz => ?_) ⟨z₀, h0V, hz⟩ cp_conn
  · rw [Set.disjoint_left]; intro z h2 h3
    obtain ⟨v', hv', h4⟩ := mem_iUnion₂.1 h3
    exact hv'.1 (tendsto_nhds_unique h4 h2)
  · obtain ⟨v', h2, h3⟩ :=
      hdir z (h1.tendsto_at hz) fun k hk => hJ (by rw [← hk]; exact iter_intK (cp_sub hz) _)
    by_cases e : v' = v
    · subst e; exact Or.inl h3
    · exact Or.inr (mem_iUnion₂.2 ⟨v', ⟨e, h2⟩, h3⟩)

/-! ## 2. Lifts -/

lemma int_pre {z : ℂ} (h : f c z ∈ intK c) : z ∈ intK c :=
  by
  refine
    interior_maximal (t := f c ⁻¹' intK c) (fun w hw => ?_)
      ((isOpen_intK c).preimage (differentiable_f c).continuous) h
  have h1 : Gr c (f c w) = 0 := interior_subset hw
  have h2 := Gr_iter c w 1
  rw [iterate_one, h1] at h2
  change Gr c w = 0; linarith

/-- **Lifts of disks under the iterates**, along components without the critical point -/
lemma lift_comp {a : ℂ} {r : ℝ} (hr : 0 < r) (L : ℕ) : ∀ {T : ℂ → ℂ} {y : ℂ},
    DifferentiableOn ℂ T (ball a r) → MapsTo T (ball a r) (intK c) → y ∈ intK c → T a =
    (f c)^[L] y →
    (∀ i < L, 0 ∉ cp c ((f c)^[i] y)) → ∃ T' : ℂ → ℂ, DifferentiableOn ℂ T' (ball a r)
        ∧ MapsTo T' (ball a r) (intK c) ∧ T' a = y ∧ ∀ w ∈ ball a r, (f c)^[L] (T' w) = T w := by
  have haB : a ∈ ball a r := mem_ball_self hr
  induction L with
  | zero => exact fun {T y} h1 h2 _ h4 _ => ⟨T, h1, h2, h4, fun _ _ => rfl⟩
  | succ L ih =>
    intro T y h1 h2 h3 h4 h5
    set y' := (f c)^[L] y with hy'
    have hy'K : y' ∈ intK c := iter_intK h3 L
    rw [iterate_succ_apply'] at h4
    -- `T` does not take the critical value
    have h6 : ∀ w ∈ ball a r, T w - c ≠ 0 := fun w hw e => by
      have h7 : T '' ball a r ⊆ cp c (f c y') := cp_max ((convex_ball a
          r).isPreconnected.image _ h1.continuousOn) (mem_image_of_mem T haB)
          (by rw [h4]; exact mem_cp (f_intK hy'K)) (image_subset_iff.2 h2)
      have h9 := h7 (mem_image_of_mem T hw)
      rw [sub_eq_zero.1 e] at h9
      have h8 : c ∈ f c '' cp c y' := by rw [f_cp hy'K]; exact h9
      obtain ⟨u, hu, hu'⟩ := h8
      have hu0 : u = 0 := by
        have : u ^ 2 + c = c := hu'
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination this)
      exact h5 L (Nat.lt_succ_self L) (hu0 ▸ hu)
    obtain ⟨s, s1, s2⟩ := Quad.NT.exists_sqrt hr (h1.sub_const c) h6
    obtain ⟨q, q1, q2, q3⟩ : ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball a r) ∧ (∀ w ∈ ball a r,
        q w ^ 2 = T w - c) ∧ q a = y' := by
      have h7 : s a ^ 2 = y' ^ 2 := by rw [s2 a haB, h4, f, add_sub_cancel_right]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h7 with h | h
      · exact ⟨s, s1, s2, h⟩
      · exact ⟨fun u => -s u, s1.neg, fun u hu => by rw [neg_sq]; exact s2 u hu,
          by beta_reduce; rw [h, neg_neg]⟩
    have q4 : ∀ w ∈ ball a r, f c (q w) = T w := fun w hw => by rw [f, q2 w hw, sub_add_cancel]
    obtain ⟨T', t1, t2, t3, t4⟩ := ih q1 (fun w hw => int_pre (by rw [q4 w hw]; exact h2 hw))
        h3 q3 fun i hi => h5 i (by omega)
    exact ⟨T', t1, t2, t3, fun w hw => by rw [iterate_succ_apply', t4 w hw, q4 w hw]⟩

/-! ## 3. The critical point in the immediate basin -/

/-- **The immediate basin contains a critical point of `f_c^n`.** `χ` is the inverse of a Fatou
coordinate. -/
theorem crit_basin (hn : 0 < n) {χ : ℂ → ℂ} {R : ℝ} (hχ : DifferentiableOn ℂ χ {w | R < w.re})
    (hg : ∀ w : ℂ, R < w.re → (f c)^[n] (χ w) = χ (w + 1)) (hK : ∀ w : ℂ, R < w.re → χ w ∈ intK c)
    (hnf : ∀ w : ℂ, R < w.re → χ (w + 1) ≠ χ w) {w₀ : ℂ} (hw₀ : R < w₀.re) : ∃ κ ∈ cp c (χ w₀),
        deriv (f c)^[n] κ = 0 := by
  by_contra! hcr
  have hHo : IsOpen {w : ℂ | R < w.re} := isOpen_lt continuous_const continuous_re
  have hHc : Convex ℝ {w : ℂ | R < w.re} := convex_halfSpace_re_gt R
  -- all values are in one component
  have hU : ∀ w : ℂ, R < w.re → χ w ∈ cp c (χ w₀) := fun w hw =>
    cp_max (hHc.isPreconnected.image _ hχ.continuousOn) (mem_image_of_mem χ hw₀) (mem_cp (hK w₀
        hw₀)) (by rintro _ ⟨u, hu, rfl⟩; exact hK u hu) (mem_image_of_mem χ hw)
  have hit : ∀ w : ℂ, R < w.re → ∀ m : ℕ, (f c)^[n * m] (χ w) = χ (w + m) := fun w hw m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : R < (w + m).re := by rw [add_re, natCast_re]; have :
        (0 : ℝ) ≤ m := m.cast_nonneg; linarith
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, hg _ hm]; congr 1; push_cast; ring
  -- the critical point is in none of the components
  have hno : ∀ w : ℂ, R < w.re → ∀ i : ℕ, 0 ∉ cp c ((f c)^[i] (χ w)) := fun w hw i h0 => by
    have e1 : (f c)^[i] (χ w) = (f c)^[i % n] (χ (w + (i / n : ℕ))) := by rw [← hit w hw,
        ← iterate_add_apply, Nat.mod_add_div]
    have hm : R < (w + (i / n : ℕ)).re := by rw [add_re, natCast_re]; have : (0 : ℝ)
        ≤ ((i / n : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
    rw [e1, ← iter_cp (hK _ hm), ← cp_eq (hU _ hm)] at h0
    obtain ⟨κ, h1, h2⟩ := h0
    refine hcr κ h1 ?_
    rw [(FinOrb.iter_deriv c κ n).deriv]
    exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.mod_lt i hn)) (by rw [h2, mul_zero])
  obtain ⟨M, hM⟩ := (intK_bdd c).exists_norm_le
  -- the derivative vanishes
  have hder : ∀ w : ℂ, R < w.re → deriv χ w = 0 := fun w hw => by
    have key : ∀ m : ℕ, 0 < m → ‖deriv χ w‖ ≤ 2 * M / m := fun m hm => by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hsh : ∀ u ∈ ball w (m : ℝ), R < (u + m).re := fun u hu => by
        have := (abs_le.1 ((abs_re_le_norm _).trans (mem_ball_iff_norm.1 hu).le)).1
        rw [sub_re] at this; rw [add_re, natCast_re]; linarith
      have hT : DifferentiableOn ℂ (fun u => χ (u + m)) (ball w m) := hχ.comp (by fun_prop) hsh
      obtain ⟨T, t1, t2, t3, t4⟩ := lift_comp hm0 (n * m) hT (fun u hu => hK _ (hsh u hu))
          (hK w hw) (hit w hw m).symm fun i _ => hno w hw i
      have hwB : w ∈ ball w (m : ℝ) := mem_ball_self hm0
      -- the chain rule
      have hF := (((differentiable_f c).iterate (n * m)) (χ w)).hasDerivAt
      have d1 := hF.comp w ((hχ.differentiableAt (hHo.mem_nhds hw)).hasDerivAt)
      have d2 : HasDerivAt ((f c)^[n * m] ∘ T) (deriv (f c)^[n * m] (χ w) * deriv T w) w := by
        have := (t1.differentiableAt (isOpen_ball.mem_nhds hwB)).hasDerivAt
        exact HasDerivAt.comp w (by rw [t3]; exact hF) this
      have d3 := d2.unique (d1.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hwB, hHo.mem_nhds hw] with u h1 h2
        simp only [comp_apply]; rw [t4 u h1, hit u h2]))
      have d4 : deriv (f c)^[n * m] (χ w) ≠ 0 := fun h => by
        rw [(FinOrb.iter_deriv c (χ w) (n * m)).deriv, Finset.prod_eq_zero_iff] at h
        obtain ⟨i, -, h⟩ := h
        have h7 : (f c)^[i] (χ w) = 0 := (mul_eq_zero.1 h).resolve_left two_ne_zero
        have h8 := hno w hw i
        have h9 := mem_cp (iter_intK (hK w hw) i)
        rw [h7] at h8 h9; exact h8 h9
      rw [← mul_left_cancel₀ d4 d3]
      refine Complex.norm_deriv_le_div_of_mapsTo_ball (f := T) t1 (fun u hu => ?_) hm0
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le (T u) (T w); have := hM _ (t2 hu); have := hM _ (t2 hwB); linarith
    have h1 : Tendsto (fun m : ℕ => 2 * M / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
    exact norm_le_zero_iff.1 (ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun m hm => key m hm))
  have h1 : R < (w₀ + 1).re := by rw [add_re, one_re]; linarith
  exact hnf w₀ hw₀ (hHc.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hχ (fun x hx => by
    have h2 := (hχ.differentiableAt (hHo.mem_nhds hx)).hasDerivAt
    rw [hder x hx] at h2
    rw [fderivWithin_of_isOpen hHo hx, h2.hasFDerivAt.fderiv]; ext; simp) h1 hw₀)

/-! ## 4. The flower theorem -/

/-- **The Leau-Fatou flower theorem with Fatou coordinates**, `RootMap.Flower`. -/
theorem flower : RootMap.Flower := fun c α n N a hn hN ha hO => by
  have hent : Differentiable ℂ (f c)^[n] := (differentiable_f c).iterate n
  let P : ℂ → ℂ := fun u => (f c)^[n] (α + u) - α
  have hPd : Differentiable ℂ P := (hent.comp (by fun_prop : Differentiable ℂ fun u : ℂ => α +
      u)).sub_const α
  obtain ⟨g, E⟩ : ∃ g, Par P g N a := par_of_bigO hN ha (hPd.analyticAt 0) hO
  have hα : (f c)^[n] α = α := by
    have := E.P0
    simp only [P, add_zero] at this
    exact sub_eq_zero.1 this
  have hit : ∀ (k : ℕ) (u : ℂ), P^[k] u = (f c)^[n * k] (α + u) - α := fun k u => by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, Nat.mul_succ, Nat.add_comm,
        iterate_add_apply]; simp only [P, add_sub_cancel]
  have hDr : ∀ v z, Dir c α n N v z ↔ Dr P N v (z - α) := fun v z => by
    unfold Dir Dr; simp only [hit, add_sub_cancel]
  -- the multiplier
  have hd : HasDerivAt (f c)^[n] 1 α := by
    have h1 : HasDerivAt (fun u => u + u ^ (N + 1) * g u) (1 + (((N + 1 : ℕ) : ℂ)
        * 0 ^ N * g 0 + 0 ^ (N + 1) * deriv g 0)) 0 :=
      (hasDerivAt_id (0 : ℂ)).add ((hasDerivAt_pow (N + 1) (0 : ℂ)).mul
          E.an.differentiableAt.hasDerivAt)
    have h2 := (h1.congr_of_eventuallyEq (f₁ := P) E.eq)
    have h3 : HasDerivAt P (deriv (f c)^[n] α) 0 := by
      have h4 : HasDerivAt (f c)^[n] (deriv (f c)^[n] α) (α + 0) := by rw [add_zero]; exact (hent
          α).hasDerivAt
      exact (h4.comp_const_add α 0).sub_const α
    have h5 := h3.unique h2
    simp only [zero_pow hN.ne', zero_pow (Nat.succ_ne_zero N), mul_zero, zero_mul, add_zero] at h5
    rw [← h5]; exact (hent α).hasDerivAt
  obtain ⟨R, φ, R', ψ, F, hR', U, hU, hcov, hback, hrep⟩ := Par.leau_fatou E
  have v0 : ∀ v, Att N a v → v ≠ 0 := fun v hv => hv.ne hN
  -- an orbit in the petal of `v` has the direction `v`
  have hshift : ∀ v z (k : ℕ), Dir c α n N v ((f c)^[n * k] z) → Tendsto (fun k => (f c)^[n * k]
      z) atTop (𝓝 α) := fun v z k h => by
    rw [← tendsto_add_atTop_iff_nat k]
    refine (h.lim hN).congr fun i => ?_
    rw [← iterate_add_apply, ← mul_add]
  have hnl : ∀ v, Att N a v → ∀ z, Dir c α n N v z → ∀ k, (f c)^[n * k] z ≠ α := fun v hv z h k hk
      => by
    refine v0 v hv (tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [mul_add, Nat.add_comm (n * k), iterate_add_apply, hk, iter_mul, iterate_fixed hα,
        sub_self, mul_zero]
  -- the directions of `z` and of `f^(nk) z` agree
  have hdsh : ∀ v z (k : ℕ), Dir c α n N v ((f c)^[n * k] z) → Dir c α n N v z := fun v z k h => by
    have h1 : Tendsto (fun i : ℕ => ((((i + k : ℕ) : ℝ) ^ (1 / (N : ℝ)) / (i : ℝ) ^ (1 / (N : ℝ))
        : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun i : ℕ => ((i + k : ℕ) : ℝ) / i) atTop (𝓝 1) := by
        have h3 := (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_add 1
        rw [add_zero] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with i hi
        have : (i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
        push_cast; field_simp
      have h3 := h2.rpow_const (p := 1 / (N : ℝ)) (Or.inl one_ne_zero)
      rw [Real.one_rpow] at h3
      have h4 := (continuous_ofReal.tendsto 1).comp h3
      rw [ofReal_one] at h4
      refine h4.congr fun i => ?_
      simp only [comp_apply]; rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    unfold Dir; rw [← tendsto_add_atTop_iff_nat k]
    have h5 := h1.mul h
    rw [one_mul] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have h6 := dir_ne (N := N) hi
    rw [← iterate_add_apply, ← mul_add]; push_cast at h6 ⊢; field_simp
  have hent' : ∀ z, Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝 α) → (∀ k, (f c)^[n * k] z ≠ α)
      → ∃ v, Att N a v ∧ ∀ᶠ k in atTop, (f c)^[n * k] z - α ∈ Pet N v R := fun z h1 h2 =>
    F.absorb (fun k => (f c)^[n * k] z - α) (fun k => by simp only [P, add_sub_cancel]; rw
        [Nat.mul_succ, Nat.add_comm, iterate_add_apply]) (fun k => sub_ne_zero.2 (h2 k))
        (by have := h1.sub_const α; rwa [sub_self] at this)
  have hpetD : ∀ v, Att N a v → ∀ z, z - α ∈ Pet N v R → Dir c α n N v z := fun v hv z hz => (hDr
      v z).2 (F.dir v hv _ hz)
  have hdir : ∀ z, Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝 α) → (∀ k, (f c)^[n * k] z ≠ α)
      → ∃ v, N * a * v ^ N = -1 ∧ Dir c α n N v z := fun z h1 h2 => by
    obtain ⟨v, hv, h3⟩ := hent' z h1 h2
    obtain ⟨k, hk⟩ := h3.exists
    exact ⟨v, hv, hdsh v z k (hpetD v hv _ hk)⟩
  have hin : ∀ v, Att N a v → ∀ z, Dir c α n N v z → ∀ᶠ k in atTop, (f c)^[n * k]
      z - α ∈ Pet N v R := fun v hv z h => by
    obtain ⟨v', hv', h3⟩ := hent' z (h.lim hN) (hnl v hv z h)
    obtain ⟨k, hk⟩ := h3.exists
    rwa [tendsto_nhds_unique h (hdsh v' z k (hpetD v' hv' _ hk))]
  have hPo : ∀ v, Att N a v → IsOpen {z | z - α ∈ Pet N v R} := fun v hv => (Pet_open hN hv
      F.R0.le).preimage (f := fun z : ℂ => z - α) (by fun_prop)
  have hopn : ∀ v, N * a * v ^ N = -1 → IsOpen {z | Dir c α n N v z} := fun v hv => by
    have h1 : {z | Dir c α n N v z} = ⋃ k : ℕ, (f c)^[n * k] ⁻¹' {z | z - α ∈ Pet N v R} := by
      ext z
      rw [mem_iUnion]
      exact ⟨fun h => (hin v hv z h).exists, fun ⟨k, hk⟩ => hdsh v z k (hpetD v hv _ hk)⟩
    rw [h1]; exact isOpen_iUnion fun k => (hPo v hv).preimage ((differentiable_f c).iterate
        _).continuous
  have hDK : ∀ v, Att N a v → {z | Dir c α n N v z} ⊆ intK c := fun v hv => interior_maximal (fun
      z hz => Gr_of_lim hn hα (Dir.lim hz hN)) (hopn v hv)
  refine ⟨hdir, hopn, fun v hv => ?_, ?_⟩
  · -- the attracting petal
    have hv : Att N a v := hv
    obtain ⟨R₁, hR₁⟩ := F.half
    set W := Pet N v R with hW
    have hWo : IsOpen W := Pet_open hN hv F.R0.le
    let χ₀ : ℂ → ℂ := invFunOn (φ v) W
    have e1 : ∀ w : ℂ, R₁ < w.re → χ₀ w ∈ W ∧ φ v (χ₀ w) = w := fun w hw => ⟨invFunOn_mem (hR₁ v
        hv w hw), invFunOn_eq (hR₁ v hv w hw)⟩
    have e2 : ∀ u ∈ W, χ₀ (φ v u) = u := fun u hu => (F.inj v hv).leftInvOn_invFunOn hu
    have e3 : ∀ u ∈ W, P u ∈ W := fun u hu => F.maps v hv hu
    let χ : ℂ → ℂ := fun w => α + χ₀ w
    have c1 : DifferentiableOn ℂ χ {w | R₁ < w.re} := by
      have h1 := (F.hol v hv).invFunOn hWo (F.inj v hv)
      exact (h1.mono fun w hw => ⟨χ₀ w, e1 w hw⟩).const_add α
    have c2 : ∀ w : ℂ, R₁ < w.re → (f c)^[n] (χ w) = χ (w + 1) := fun w hw => by
      have h1 : χ₀ (w + 1) = P (χ₀ w) := by
        conv_lhs => rw [← (e1 w hw).2, ← F.abel v hv _ (e1 w hw).1]
        exact e2 _ (e3 _ (e1 w hw).1)
      change _ = α + χ₀ (w + 1)
      rw [h1]; simp only [P, χ]; ring
    have c3 : ∀ w : ℂ, R₁ < w.re → Dir c α n N v (χ w) := fun w hw => hpetD v hv _ (by
        simp only [χ, add_sub_cancel_left]; exact (e1 w hw).1)
    refine ⟨χ, R₁, c1, c2, c3, fun z hz => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := (hin v hv z hz).exists
      have h1 : ∀ i : ℕ, (f c)^[n * (k + i)] z - α ∈ W ∧ φ v ((f c)^[n * (k + i)] z - α) =
          φ v ((f c)^[n * k] z - α) + i := fun i => by
        induction i with
        | zero => exact ⟨hk, by simp⟩
        | succ i ih =>
          have h2 : (f c)^[n * (k + (i + 1))] z - α = P ((f c)^[n * (k + i)] z - α) := by
            simp only [P, add_sub_cancel]; rw [← add_assoc, Nat.mul_succ, Nat.add_comm,
                iterate_add_apply]
          rw [h2, F.abel v hv _ ih.1, ih.2]
          exact ⟨e3 _ ih.1, by push_cast; ring⟩
      obtain ⟨i, hi⟩ := exists_nat_gt (R₁ - (φ v ((f c)^[n * k] z - α)).re)
      refine ⟨k + i, φ v ((f c)^[n * (k + i)] z - α), ?_, ?_⟩
      · rw [(h1 i).2, add_re, natCast_re]; linarith
      · change _ = α + χ₀ _
        rw [e2 _ (h1 i).1]; ring
    · have hw₀ : R₁ < (((R₁ + 1 : ℝ) : ℂ)).re := by rw [ofReal_re]; linarith
      obtain ⟨κ, h1, h2⟩ := crit_basin hn c1 c2 (fun w hw => hDK v hv (c3 w hw)) (fun w hw h =>
          hnl v hv _ (c3 w hw) 0 (by
        -- a fixed point with a direction is `α`
        have h3 : (f c)^[n] (χ w) = χ w := by rw [c2 w hw, h]
        have h4 := (c3 w hw).lim hN
        have h5 : ∀ k, (f c)^[n * k] (χ w) = χ w := fun k => by rw [iter_mul, iterate_fixed h3]
        simp only [h5] at h4
        simpa using tendsto_nhds_unique tendsto_const_nhds h4)) hw₀
      refine ⟨κ, ?_, h2⟩
      exact cp_conn.subset_connectedComponentIn (mem_cp (hDK v hv (c3 _ hw₀))) (dir_cp hdir hopn
          hN hd hα (hDK v hv (c3 _ hw₀)) hv (c3 _ hw₀)) h1
  · -- the repelling petals
    obtain ⟨e, he, hee⟩ := att_enum hN (neg_ne_zero.2 ha)
    have hea : ∀ j, Att N (-a) (e j) := fun j => (hee _).2 ⟨j, rfl⟩
    have hsub : ∀ z, P (z - α) = (f c)^[n] z - α := fun z => by simp only [P, add_sub_cancel]
    refine ⟨fun j => {z | z - α ∈ Pet N (e j) R'}, fun j z => ψ (e j) (z - α), {z | z - α ∈ U},
        ?_, fun j => ?_, fun i j hij => ?_, fun z hz hzα => ?_, fun j z hz h => ?_, fun j => ⟨?_,
        ?_, ?_⟩⟩
    · have h1 : ContinuousAt (fun z : ℂ => z - α) α := by fun_prop
      exact h1.preimage_mem_nhds (by rw [sub_self]; exact hU)
    · exact (Pet_open hN (hea j) hR'.le).preimage (f := fun z : ℂ => z - α) (by fun_prop)
    · exact (Pet_disj hN (hea i) (hea j) hR'.le (he.ne hij)).preimage fun z : ℂ => z - α
    · rcases hcov (z - α) hz (sub_ne_zero.2 hzα) with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
      · exact Or.inl ⟨v, hv, hpetD v hv z h⟩
      · obtain ⟨j, rfl⟩ := (hee v).1 hv
        exact Or.inr ⟨j, h⟩
    · exact hback (e j) (hea j) _ hz (by rw [hsub]; exact h)
    · exact (hrep (e j) (hea j)).1.continuousOn.comp (by fun_prop) fun z hz => hz
    · exact fun z hz z' hz' h => sub_left_injective ((hrep (e j) (hea j)).2.1 hz hz' h)
    · intro z hz h
      have := (hrep (e j) (hea j)).2.2 _ hz (by rw [hsub]; exact h)
      rwa [hsub] at this

end MLC.Flw
