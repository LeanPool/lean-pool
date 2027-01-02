/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.SharpLoop
public import LeanPool.Gichev.Angular.Realization

/-!
# Sharpness at a pole for prescribed orders
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Real Filter Topology unitInterval Angular.Cartesian
open Angular (Coeff mode wave q radialPart base_endpoint)
variable {n : ℕ}

private def lead (j : Fin n) (s : ℝ) := (q j).eval (cos s) / (q j).eval 1

private theorem lead_cont (j : Fin n) : Continuous (lead j) :=
  ((q j).continuous.comp continuous_cos).div_const _

private theorem lead_zero (j : Fin n) : lead j 0 = 1 := by
  rw [lead, cos_zero, div_self (show (q j).eval 1 ≠ 0 from base_endpoint _ _)]

private theorem lead_pos (j : Fin n) : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < lead j s :=
  (lead_cont j).continuousAt.eventually (eventually_gt_nhds (by rw [lead_zero]; exact one_pos))

private theorem sin_pos_small : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < sin s := by
  filter_upwards [(eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hπ hpos
  exact sin_pos_of_pos_of_lt_pi hpos hπ

private theorem nz_leading {A : Fin n → Coeff} {j : Fin n} {f : Form}
    (h : Represents n f A) (hj : First A j) : f ≠ 0 := by
  obtain ⟨t, ht⟩ := mode_nonzero hj.1 _ (Nat.succ_ne_zero j.val)
  have hc : Continuous (fun s => profile A j s t) := by
    have he := (profile_cont A j).comp (show Continuous (fun s : ℝ => (s, t)) by fun_prop)
    exact he
  have h0 : profile A j 0 t ≠ 0 := by
    rw [profile_zero hj]; exact mul_ne_zero (base_endpoint (n - (j.val + 1)) (j.val + 1)) ht
  obtain ⟨s, hs, hh⟩ := (sin_pos_small.and
    ((hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds)).exists
  intro he
  have hx := profile_eq h hj s t
  rw [he, map_zero] at hx
  exact (mul_ne_zero (pow_ne_zero _ hs.ne') hh) hx.symm

private theorem two_modes (j r : Fin n) (hj : j < r) (b : ℝ) :
    ∃ f, Harmonic n f ∧ orderAt 0 f = j.val + 1 ∧ onChart f 0 = 0 ∧
      ∀ s t, eval (polarPoint s t) f =
        (sin s ^ (j.val + 1) * lead j s) * sin ((j.val + 1 : ℕ) * t) +
        b * (sin s ^ (r.val + 1) * lead r s) * cos ((r.val + 1 : ℕ) * t) := by
  let A (i : Fin n) : Coeff := if i = j then ⟨0, ((q j).eval 1)⁻¹⟩
    else if i = r then ⟨b / (q r).eval 1, 0⟩ else ⟨0, 0⟩
  have hA : First A j := by
    refine ⟨Or.inr (by simp [A, q, base_endpoint]), ?_⟩
    intro i hi
    by_cases h : i = j
    · exact h.ge
    by_cases h' : i = r
    · exact (hj.trans_eq h'.symm).le
    simp [A, h, h', active] at hi
  obtain ⟨f, hf, he⟩ := realize (n := n) ⟨0, A⟩
  have hu : Represents n f A := by
    intro z hz t; simp [he z hz t, Angular.Expansion.value]
  refine ⟨f, hf, order_first hf (nz_leading hu hA) hu hA, ?_, ?_⟩
  · rw [onChart, ← point_pole 0, hu _ (by constructor <;> norm_num), Angular.harmonic_pole]
  intro s t
  rw [polar_eval hu, wave]
  have sub : ({j, r} : Finset (Fin n)) ⊆ univ := subset_univ _
  rw [← sum_subset sub ?_, sum_pair hj.ne]
  · simp [A, hj.ne', radialPart, mode, lead, div_eq_mul_inv]
    ring
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [A, hi.1, hi.2, mode]

private theorem winds_diag (F G : I → ℝ) (cf : Continuous F) (cg : Continuous G)
    (lf : F 1 = F 0) (lg : G 1 = G 0) {d : ℤ}
    (hw : Winds (fun t => (⟨F t, G t⟩ : ℂ)) d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Winds (fun t => (⟨a * F t, b * G t⟩ : ℂ)) d := by
  refine hw.close (joined_cont cf cg)
    (joined_cont (continuous_const.mul cf) (continuous_const.mul cg))
    (by rw [lf, lg]) (by rw [lf, lg]) ?_
  intro t
  change 0 < a * F t * F t + b * G t * G t
  rw [mul_assoc, mul_assoc b, ← sq, ← sq]
  by_cases h : F t = 0
  · have hn : G t ≠ 0 := fun h' => hw.1 t (Complex.ext h h')
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

private def small_weight (i r : Fin n) (s : ℝ) :=
  sin s ^ (r.val - i.val) * lead r s / lead i s

private theorem weight_limit (i r : Fin n) (hi : i < r) :
    Tendsto (small_weight i r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hc : ContinuousAt (small_weight i r) 0 :=
    ((continuous_sin.continuousAt.pow _).mul (lead_cont r).continuousAt).div
      (lead_cont i).continuousAt (by rw [lead_zero]; exact one_ne_zero)
  have he : small_weight i r 0 = 0 := by
    have hu : r.val - i.val ≠ 0 := by omega
    simp [small_weight, hu]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hh := hc.tendsto
    rw [he] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  · filter_upwards [sin_pos_small, (lead_pos r).filter_mono nhdsWithin_le_nhds,
      (lead_pos i).filter_mono nhdsWithin_le_nhds] with s hsin hr hi
    exact div_pos (mul_pos (pow_pos hsin _) hr) hi

private theorem weight_mul (i r : Fin n) (hi : i < r) (s : ℝ) (hp : 0 < lead i s) :
    sin s ^ (i.val + 1) * lead i s * small_weight i r s =
      sin s ^ (r.val + 1) * lead r s := by
  rw [small_weight, mul_assoc, mul_div_cancel₀ _ hp.ne', ← mul_assoc, ← pow_add,
    show i.val + 1 + (r.val - i.val) = r.val + 1 by omega]

/-- Winding on a geodesic circle about the north pole. -/
def polarTrace (f g : Form) (s : ℝ) (t : I) : ℂ :=
  ⟨eval (polarPoint s (((2 : ℕ) : ℝ) * π * t)) f, eval (polarPoint s (((2 : ℕ) : ℝ) * π * t)) g⟩

private theorem on_turn (k : ℕ) : sin (k * (2 * π)) = 0 := by
  simpa using sin_add_nat_mul_two_pi 0 k

/-- Sharpness, with both polynomials harmonic and of the same degree.
The assertion is local at (0, 0, 1). -/
theorem sharp_orders (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ∃ (N : ℕ) (f g : Form), 0 < N ∧ Harmonic N f ∧ Harmonic N g ∧
      onChart f 0 = 0 ∧ onChart g 0 = 0 ∧ orderAt 0 f = k ∧ orderAt 0 g = l ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), Winds (polarTrace f g s) (-(Nat.gcd k l : ℤ)) := by
  let N := (2 * l + 1) * k
  have hn : k < N := by unfold N; nlinarith
  have hm : l < N := by unfold N; nlinarith
  let i : Fin N := ⟨k - 1, by omega⟩
  let j : Fin N := ⟨l - 1, by omega⟩
  let r : Fin N := ⟨N - 1, by omega⟩
  have hi : i.val + 1 = k := by unfold i; simp [Nat.sub_add_cancel hk]
  have hj : j.val + 1 = l := by unfold j; simp [Nat.sub_add_cancel hl]
  have hr : r.val + 1 = N := by unfold r; simp; omega
  have hir : i < r := by omega
  have hjr : j < r := by omega
  obtain ⟨f, hf, of', zf, ef⟩ := two_modes i r hir 0
  obtain ⟨g, hg, og, zg, eg⟩ := two_modes j r hjr 1
  refine ⟨N, f, g, by omega, hf, hg, zf, zg, of'.trans hi, og.trans hj, ?_⟩
  filter_upwards [sin_pos_small, (lead_pos i).filter_mono nhdsWithin_le_nhds,
    (lead_pos j).filter_mono nhdsWithin_le_nhds,
    (weight_limit j r hjr).eventually (sharp_loop k l l hk hl)] with s hsin hki hlj hw
  let a := sin s ^ k * lead i s
  let b := sin s ^ l * lead j s
  let e := small_weight j r s
  let F (t : I) := sin (k * (2 * π * t))
  let G (t : I) := sin (l * (2 * π * t)) + e * cos (N * (2 * π * t))
  have ew : b * e = sin s ^ N * lead r s := by
    have hh := weight_mul j r hjr s hlj
    rw [hj, hr] at hh
    exact hh
  have he : polarTrace f g s = fun t : I => (⟨a * F t, b * G t⟩ : ℂ) := by
    funext t
    apply Complex.ext
    · change eval (polarPoint s (2 * π * t)) f = _
      rw [ef, hi, zero_mul, zero_mul, add_zero]
    · change eval (polarPoint s (2 * π * t)) g = b * G t
      unfold G
      rw [eg, hj, hr, one_mul, mul_add b, ← mul_assoc b e, ew]
  rw [he]
  refine winds_diag F G (by unfold F; fun_prop) (by unfold G; fun_prop) ?_ ?_ hw
    (show 0 < a from mul_pos (pow_pos hsin _) hki) (show 0 < b from mul_pos (pow_pos hsin _) hlj)
  · simp [F, on_turn]
  · simp [G, on_turn, cos_nat_mul_two_pi]

end ForgetDB.Harmonics.Signed.Gichev
end
