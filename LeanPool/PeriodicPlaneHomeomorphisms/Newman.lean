/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import LeanPool.PeriodicPlaneHomeomorphisms.EquivariantZeros
public import LeanPool.PeriodicPlaneHomeomorphisms.Orientation

/-!
# Newman's theorem for the homeomorphisms of the plane

An orientation preserving homeomorphism of finite order of `ℂ` with two fixed points is the
identity (`eq_one_of_two_fixed`). It follows that a homeomorphism of finite order of `ℂ` which fixes
every point of a nonempty open set is the identity (`eq_one_of_forall_mem_open`): this is the case
of the plane of a theorem of M. H. A. Newman on the periodic transformations of manifolds.

The proof is Newman's. Let `g` be of prime order `p`, and `a` a fixed point, so that
`g(w) - a = (w - a) exp(l(w))`. The mean of the logarithms of the powers of `g` gives a map
`h = logMean g l a p` of degree `1` with `h ∘ g = h`, which on the fixed points of `g` is
`w ↦ w - a`. If `g` moves `c`, then `h - (c - a)` can be deformed so as to have finitely many zeros,
on which `g` operates without fixed point. The winding number at infinity is the sum of the
winding numbers at the zeros, and is a multiple of `p`, which is a contradiction.

## References

* M. H. A. Newman, *A theorem on periodic transformations of spaces*, Quart. J. Math. Oxford 2
  (1931), 1–8.
-/

@[expose] public noncomputable section

namespace LeanPool.PeriodicPlaneHomeomorphisms

open Complex Set Filter Topology
open scoped Real

variable {a : ℂ}

/-! ### Invariant functions on a finite set with a free operation -/

/-- If `σ` operates without fixed point on a finite set, with `σ^p = 1` for a prime number `p`,
the sum of an invariant function on this set is a multiple of `p`. -/
theorem dvd_sum_of_forall_ne {p : ℕ} (hp : p.Prime) {σ : ℂ → ℂ} (Z : Finset ℂ)
    (hσ : ∀ z ∈ Z, σ z ∈ Z) (hσp : ∀ z ∈ Z, σ^[p] z = z) (hf : ∀ z ∈ Z, σ z ≠ z) (F : ℂ → ℤ)
    (hF : ∀ z ∈ Z, F (σ z) = F z) : (p : ℤ) ∣ ∑ z ∈ Z, F z := by
  classical
  rw [Finset.sum_comp (fun m : ℤ => m) F]
  refine Finset.dvd_sum fun m _ => ?_
  have h1 : p ∣ (Z.filter fun z => F z = m).card := by
    let Y := Z.filter fun z => F z = m
    have hY : ∀ z ∈ Y, σ z ∈ Y := fun z hz => by
      have h2 := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hσ z h2.1, (hF z h2.1).trans h2.2⟩
    let τ (y : Y) : Y := ⟨σ y, hY y y.property⟩
    have h2 : ∀ (k : ℕ) (y : Y), (τ^[k] y : ℂ) = σ^[k] y := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun y => by rw [Function.iterate_succ_apply, ih]; rfl
    have := Fact.mk hp
    have h3 : τ^[p ^ 1] = id := funext fun y => Subtype.ext (by
      rw [pow_one, h2, hσp y (Finset.mem_filter.1 y.property).1, id])
    have h4 := Equiv.Perm.card_fixedPoints_modEq h3
    have h5 : IsEmpty (Function.fixedPoints τ) := ⟨fun y =>
      hf y.val (Finset.mem_filter.1 y.val.property).1 (congrArg Subtype.val y.property)⟩
    rw [Fintype.card_coe, Fintype.card_eq_zero (α := Function.fixedPoints τ)] at h4
    exact (Nat.modEq_zero_iff_dvd).1 h4
  rw [nsmul_eq_mul]
  exact (Int.natCast_dvd_natCast.2 h1).mul_right m

/-! ### The mean of the powers -/

section Mean

variable {p : ℕ} {l : ℂ → ℂ}

/-- The sum of `l` on the first `k` points of an orbit. -/
def orbitSum (g : ℂ → ℂ) (l : ℂ → ℂ) (k : ℕ) (w : ℂ) : ℂ := ∑ j ∈ Finset.range k, l (g^[j] w)

theorem orbitSum_add (g l : ℂ → ℂ) (i j : ℕ) (w : ℂ) :
    orbitSum g l (i + j) w = orbitSum g l i w + orbitSum g l j (g^[i] w) := by
  simp only [orbitSum, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [← Function.iterate_add_apply, add_comm k i]

theorem iterate_ne {g : ℂ ≃ₜ ℂ} (ha : g a = a) (k : ℕ) {w : ℂ} (hw : w ≠ a) : g^[k] w ≠ a :=
  fun h => hw (g.injective.iterate k (h.trans (Function.iterate_fixed ha k).symm))

theorem iterate_eq {g : ℂ ≃ₜ ℂ} (ha : g a = a) (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w))
    (k : ℕ) {w : ℂ} (hw : w ≠ a) : g^[k] w - a = (w - a) * exp (orbitSum g l k w) := by
  induction k with
  | zero => simp [orbitSum]
  | succ k ih =>
    rw [Function.iterate_succ_apply', hl _ (iterate_ne ha k hw), ih, orbitSum, orbitSum,
      Finset.sum_range_succ, exp_add, mul_assoc]

theorem continuousOn_orbitSum {g : ℂ ≃ₜ ℂ} (ha : g a = a) (hl : ContinuousOn l {a}ᶜ) (k : ℕ) :
    ContinuousOn (orbitSum g l k) {a}ᶜ :=
  continuousOn_finsetSum _ fun j _ => hl.comp (g.continuous.iterate j).continuousOn
    fun _ hw => iterate_ne ha j hw

/-- The mean of the powers of `g` around the fixed point `a`. -/
def logMean (g : ℂ → ℂ) (l : ℂ → ℂ) (a : ℂ) (p : ℕ) (w : ℂ) : ℂ :=
  (w - a) * exp ((p : ℂ)⁻¹ * ∑ k ∈ Finset.range p, orbitSum g l k w)

theorem norm_logMean {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) {w : ℂ} (hw : w ≠ a) :
    ‖logMean g l a p w‖ ^ p = ∏ k ∈ Finset.range p, ‖g^[k] w - a‖ := by
  have h1 : (logMean g l a p w) ^ p = ∏ k ∈ Finset.range p, (g^[k] w - a) := by
    rw [Finset.prod_congr rfl fun k _ => iterate_eq ha hl k hw, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, ← exp_sum, logMean, mul_pow, ← exp_natCast_mul,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne')]
  rw [← norm_pow, h1, norm_prod]

theorem continuous_logMean {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a) (hc : ContinuousOn l {a}ᶜ)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) : Continuous (logMean g l a p) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = a
  · subst hw
    have h0 : logMean g l w p w = 0 := by simp [logMean]
    rw [ContinuousAt, h0, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ v in 𝓝 w, ∀ k ∈ Finset.range p, ‖g^[k] v - w‖ < ε / 2 := by
      refine (Finset.eventually_all _).2 fun k _ => ?_
      have h2 : Continuous fun v => ‖g^[k] v - w‖ :=
        ((g.continuous.iterate k).sub continuous_const).norm
      refine h2.continuousAt.eventually_lt continuousAt_const ?_
      rw [Function.iterate_fixed ha, sub_self, norm_zero]
      exact half_pos hε
    filter_upwards [h1] with v hv
    rw [dist_zero_right]
    by_cases hvw : v = w
    · rw [hvw, h0, norm_zero]
      exact hε
    · refine lt_of_le_of_lt (le_of_pow_le_pow_left₀ hp.ne' (half_pos hε).le ?_)
        (half_lt_self hε)
      rw [norm_logMean hp ha hl hvw]
      calc _ ≤ ∏ _k ∈ Finset.range p, ε / 2 :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => (hv k hk).le
        _ = (ε / 2) ^ p := by rw [Finset.prod_const, Finset.card_range]
  · have h1 : ContinuousOn (logMean g l a p) {a}ᶜ := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.cexp ?_)
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
        continuousOn_orbitSum ha hc k)
    exact h1.continuousAt (isOpen_ne.mem_nhds hw)

theorem tendsto_logMean {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) :
    Tendsto (logMean g l a p) (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded,
    Metric.cobounded_eq_cocompact, tendsto_atTop]
  intro M
  have h1 : ∀ᶠ v in cocompact ℂ, ∀ k ∈ Finset.range p, max M 0 ≤ ‖g^[k] v - a‖ := by
    refine (Finset.eventually_all _).2 fun k _ => ?_
    have hG := coe_pow g k
    have h2 : Tendsto (fun v => (g ^ k) v - a) (cocompact ℂ) (cocompact ℂ) :=
      (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact.comp (tendsto_cocompact (g ^ k))
    rw [← hG]
    exact (tendsto_norm_cocompact_atTop.comp h2).eventually_ge_atTop _
  filter_upwards [h1, (isCircularFilter_cocompact a).ne] with v hv hva
  refine (le_max_left M 0).trans (le_of_pow_le_pow_left₀ hp.ne' (norm_nonneg _) ?_)
  rw [norm_logMean hp ha hl hva]
  calc max M 0 ^ p = ∏ _k ∈ Finset.range p, max M 0 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) hv

theorem logMean_apply {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (ha : g a = a)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) (h0 : ∀ w ≠ a, orbitSum g l p w = 0) (w : ℂ) :
    logMean g l a p (g w) = logMean g l a p w := by
  by_cases hw : w = a
  · rw [hw, ha]
  have h1 : ∀ k, orbitSum g l k (g w) = orbitSum g l (k + 1) w - l w := fun k => by
    rw [add_comm, orbitSum_add]
    simp [orbitSum]
  have h2 : ∑ k ∈ Finset.range p, orbitSum g l (k + 1) w =
      ∑ k ∈ Finset.range p, orbitSum g l k w := by
    have h3 := Finset.sum_range_succ (fun k => orbitSum g l k w) p
    rw [Finset.sum_range_succ', h0 w hw] at h3
    simpa [orbitSum] using h3
  rw [logMean, logMean, hl w hw, mul_assoc, ← exp_add]
  congr 2
  simp only [h1, Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  field_simp
  ring

theorem logMean_fixed {g : ℂ ≃ₜ ℂ} (hp : 0 < p) (h0 : ∀ w ≠ a, orbitSum g l p w = 0) {w : ℂ}
    (hw : g w = w) : logMean g l a p w = w - a := by
  by_cases hwa : w = a
  · simp [logMean, hwa]
  have h1 : ∀ k, orbitSum g l k w = k * l w := fun k => by
    simp [orbitSum, Function.iterate_fixed hw]
  have h2 : l w = 0 := by
    have h3 := (h1 p).symm.trans (h0 w hwa)
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hp.ne')
  simp [logMean, h1, h2]

end Mean

/-! ### The theorem -/

/-- The case of prime order. -/
theorem eq_id_of_prime {g : ℂ ≃ₜ ℂ} {p : ℕ} (hp : p.Prime) (hg : ∀ z, g^[p] z = z)
    (hd : degree g = 1) (ha : g a = a) {l : ℂ → ℂ} (hc : ContinuousOn l {a}ᶜ)
    (hl : ∀ w ≠ a, g w - a = (w - a) * exp (l w)) (h0 : ∀ w ≠ a, orbitSum g l p w = 0) (c : ℂ) :
    g c = c := by
  by_contra hgc
  have hp0 := hp.pos
  have hprime : ∀ z k, 0 < k → k < p → g^[k] z = z → g z = z := fun z k hk hk' h => by
    have h1 := Function.IsPeriodicPt.gcd (f := g) (m := k) (n := p) h (hg z)
    rwa [((Nat.coprime_of_lt_prime hk.ne' hk' hp).symm).gcd_eq_one] at h1
  have hh := continuous_logMean hp0 ha hc hl
  have ht := tendsto_logMean hp0 ha hl
  let f (w : ℂ) : ℂ := logMean g l a p w - (c - a)
  have hf : Continuous f := hh.sub continuous_const
  have hK : IsCompact {z ∈ (univ : Set ℂ) | f z = 0} := by
    have h1 := (ht.eventually (isCircularFilter_cocompact (c - a)).ne)
    obtain ⟨K, hK, h2⟩ := mem_cocompact.1 h1
    refine hK.of_isClosed_subset ?_ fun z hz => by_contra fun h3 => h2 h3 (sub_eq_zero.1 hz.2)
    simpa using isClosed_eq hf continuous_const
  obtain ⟨f', k1, k2, k3, k4, k5⟩ := exists_finite_zeros (ζ := 1) hp0 hg (one_pow p) one_ne_zero
    hf (fun z => by rw [one_mul]; simp only [f]; rw [logMean_apply hp0 ha hl h0]) isClosed_univ
    (fun _ _ => mem_univ _) hK fun z _ hz k hk hk' h => by
      have h1 := hprime z k hk hk' h
      have h2 : z - a - (c - a) = 0 := by rw [← logMean_fixed hp0 h0 h1]; exact hz
      rw [sub_sub_sub_cancel_right, sub_eq_zero] at h2
      exact hgc (h2 ▸ h1)
  simp only [one_mul] at k2
  -- the winding numbers at the zeros
  let Z := k3.toFinset
  have hZ : ∀ z, z ∈ Z ↔ f' z = 0 := fun z => by simp [Z]
  have h1 : ∀ z, ∃ n, HasWindingNumber (𝓝[≠] z) z f' n := fun z =>
      exists_hasWindingNumber_nhdsNE (by
    have h2 : ∀ᶠ w in 𝓝[≠] z, w ∉ (Z : Set ℂ) \ {z} := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      exact (Z.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h2, (isCircularFilter_nhdsNE z).ne] with w hw hw'
    exact ⟨k1.continuousAt, fun h3 => hw ⟨(hZ w).2 h3, hw'⟩⟩)
  choose n hn using h1
  have hng : ∀ z, n (g z) = n z := fun z => by
    have h2 := (hn (g z)).comp_homeomorph hd
    simp only [k2] at h2
    exact h2.unique (isCircularFilter_nhdsNE z) (hn z)
  -- the winding number at infinity
  obtain ⟨m, hm, hm'⟩ := exists_prod_zpow_mul_exp isOpen_univ convex_univ n Z f' (subset_univ _)
    k1.continuousOn (fun w hw h2 => hw.2 ((hZ w).2 h2)) fun z _ => hn z
  have hZc : ∀ᶠ w in cocompact ℂ, w ∈ univ \ (Z : Set ℂ) := by
    filter_upwards [Z.finite_toSet.isCompact.compl_mem_cocompact] with w hw
    exact ⟨mem_univ _, hw⟩
  have h2 : HasWindingNumber (cocompact ℂ) a f' (∑ z ∈ Z, n z) := by
    have h3 := (hasWindingNumber_prod (a := a) n Z).mul (isCircularFilter_cocompact a)
      (hasWindingNumber_exp (l := m)
      (hZc.mono fun w hw => hm.continuousAt
        ((isOpen_univ.sdiff Z.finite_toSet.isClosed).mem_nhds hw)))
    rw [add_zero] at h3
    exact h3.congr (hZc.mono fun w hw => (hm' w hw).symm)
  have h3 : HasWindingNumber (cocompact ℂ) a (logMean g l a p) 1 := by
    refine ⟨fun w => (p : ℂ)⁻¹ * ∑ k ∈ Finset.range p, orbitSum g l k w,
      (isCircularFilter_cocompact a).ne.mono fun w hw => ⟨?_, by rw [zpow_one]; rfl⟩⟩
    exact (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
      continuousOn_orbitSum ha hc k)).continuousAt (isOpen_ne.mem_nhds hw)
  have h4 := (h3.sub_const ht (.of_forall fun _ => hh.continuousAt) (c - a)).congr
    (k5.mono fun w hw => hw.symm)
  have h5 := h2.unique (isCircularFilter_cocompact a) h4
  have h6 : (p : ℤ) ∣ 1 := h5 ▸ dvd_sum_of_forall_ne hp Z
    (fun z hz => (hZ _).2 (by rw [k2]; exact (hZ z).1 hz)) (fun z _ => hg z)
    (fun z hz => k4 z (mem_univ _) ((hZ z).1 hz) 1 one_pos hp.one_lt) n fun z _ => hng z
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h6)

/-- An orientation preserving homeomorphism `g` of finite order which fixes `a`, with
`g(w) - a = (w - a) exp(l(w))` and `l` of sum zero on the orbits, is the identity. -/
theorem eq_id_of_orbitSum {m : ℕ} (hm : 0 < m) :
    ∀ {g : ℂ ≃ₜ ℂ}, (∀ z, g^[m] z = z) → degree g = 1 → g a = a → ∀ {l : ℂ → ℂ},
      ContinuousOn l {a}ᶜ → (∀ w ≠ a, g w - a = (w - a) * exp (l w)) →
      (∀ w ≠ a, orbitSum g l m w = 0) → ∀ c, g c = c := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg hd ha l hc hl h0
    rcases Nat.lt_or_ge 1 m with h1 | h1
    swap
    · obtain rfl : m = 1 := le_antisymm h1 hm
      exact hg
    obtain ⟨q, hq⟩ := Nat.minFac_dvd m
    have hp := Nat.minFac_prime h1.ne'
    set p := m.minFac
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hq; omega
    have hqm : q < m := by
      rw [hq]
      exact lt_mul_of_one_lt_left hq0 hp.one_lt
    obtain ⟨G, hG, hGd⟩ : ∃ G : ℂ ≃ₜ ℂ, ⇑G = g^[q] ∧ degree G = 1 :=
      ⟨g ^ q, coe_pow g q, by rw [map_pow, hd, one_pow]⟩
    have hGk : ∀ (k : ℕ) (w : ℂ), G^[k] w = g^[q * k] w := fun k w => by
      rw [hG, Function.iterate_mul]
    have hsum : ∀ (k : ℕ) (w : ℂ), orbitSum G (orbitSum g l q) k w =
        orbitSum g l (q * k) w := fun k => by
      induction k with
      | zero => simp [orbitSum]
      | succ k ih' =>
        intro w
        rw [orbitSum_add, mul_add, mul_one, orbitSum_add g l, ← ih', ← hGk]
        simp [orbitSum]
    have h2 : ∀ w, g^[q] w = w := fun w => by
      rw [← hG]
      refine eq_id_of_prime hp (fun z => by rw [hGk, mul_comm, ← hq, hg]) hGd
        (by rw [hG, Function.iterate_fixed ha]) (continuousOn_orbitSum ha hc q)
        (fun v hv => by rw [hG, iterate_eq ha hl q hv]) (fun v hv => ?_) w
      rw [hsum, mul_comm, ← hq, h0 v hv]
    refine ih q hqm hq0 h2 hd ha hc hl fun w hw => ?_
    have h3 := (hsum p w).trans (by rw [mul_comm, ← hq, h0 w hw])
    have h4 : ∀ k, G^[k] w = w := fun k => Function.iterate_fixed (by rw [hG, h2]) k
    simp only [orbitSum, h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hp.pos.ne')

theorem exists_iterate_eq {g : ℂ ≃ₜ ℂ} (hg : IsOfFinOrder g) :
    ∃ m, 0 < m ∧ ∀ z, g^[m] z = z := by
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  exact ⟨m, hm, fun z => by rw [← coe_pow, h]; rfl⟩

/-- An orientation preserving homeomorphism of finite order of `ℂ` with two fixed points is the
identity. -/
theorem eq_one_of_two_fixed {g : ℂ ≃ₜ ℂ} (hg : IsOfFinOrder g) (hd : degree g = 1) {a x : ℂ}
    (hax : x ≠ a) (ha : g a = a) (hx : g x = x) : g = 1 := by
  obtain ⟨m, hm, hg⟩ := exists_iterate_eq hg
  obtain ⟨l, hc, hl⟩ := exists_mul_exp hd a
  rw [ha] at hl
  have h1 : exp (l x) = 1 := by
    have h2 := hl x hax
    rw [hx] at h2
    exact (mul_eq_left₀ (sub_ne_zero.2 hax)).1 h2.symm
  let l' (w : ℂ) : ℂ := l w - l x
  have hc' : ContinuousOn l' {a}ᶜ := hc.sub continuousOn_const
  have hl' : ∀ w ≠ a, g w - a = (w - a) * exp (l' w) := fun w hw => by
    rw [exp_sub, h1, div_one, hl w hw]
  refine Homeomorph.ext (eq_id_of_orbitSum hm hg hd ha hc' hl' fun v hv => ?_)
  have h2 : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) a).isPreconnected
  rw [eq_of_exp_eq_const h2 (continuousOn_orbitSum ha hc' m) (c := 1) (fun z hz => ?_) hv hax]
  · simp [orbitSum, Function.iterate_fixed hx, l']
  · have h3 := iterate_eq ha hl' m hz
    rw [hg] at h3
    exact (mul_eq_left₀ (sub_ne_zero.2 hz)).1 h3.symm

/-- **Newman's theorem** for the plane: a homeomorphism of finite order of `ℂ` which fixes every
point of a nonempty open set is the identity. -/
theorem eq_one_of_forall_mem_open {g : ℂ ≃ₜ ℂ} (hg : IsOfFinOrder g) {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ z ∈ U, g z = z) : g = 1 := by
  obtain ⟨a, ha⟩ := hne
  have h1 : ∀ᶠ w in 𝓝[≠] a, w ∈ U := Eventually.filter_mono nhdsWithin_le_nhds (hU.mem_nhds ha)
  have h2 : HasWindingNumber (𝓝[≠] a) a (fun w => g w - g a) 1 :=
    hasWindingNumber_id.congr (h1.mono fun w hw => by
      beta_reduce
      rw [h w hw, h a ha])
  have hd : degree g = 1 := Units.ext
    ((hasWindingNumber_nhdsNE_degree g a).unique (isCircularFilter_nhdsNE a) h2)
  obtain ⟨x, hx, hxa⟩ := (h1.and (isCircularFilter_nhdsNE a).ne).exists
  exact eq_one_of_two_fixed hg hd hxa (h a ha) (h x hx)

end LeanPool.PeriodicPlaneHomeomorphisms
