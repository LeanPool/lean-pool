/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DynRE
public import LeanPool.MandelbrotLocalConnectivity.BoettC
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import LeanPool.MandelbrotLocalConnectivity.DynRC

/-!
# Dynamic rays for all parameters, VI: parameter rays with periodic angles

`Φ` is the exterior map of `M`: `Y z (Φ z) = Φ z`, the critical value of `f_c`, `c = Φ(z)`, has
the Böttcher coordinate `z`.

* `dyr_M`, `lands_M`: for `c ∈ M` the rays are those of `Pseudo.Rays`;
* `param_def`: for `c` on the parameter ray of angle `τ` the dynamic rays that exist down to the
  potential `0` are those of the angles `θ` with `2^(k+1) θ ≠ τ` for all `k ≥ 0`;
* `par_finite`: there are finitely many parameters with a fixed point of `f_c^n` of multiplier `1`
  (the resultant of `f_c^n(z) - z` and its derivative is a polynomial in `c` that is not `0` at `c
  = 0`);
* `avoid_param`: if the dynamic ray of a periodic angle `θ` of `f_{c₀}` lands at a repelling
  point, `c₀` has a neighborhood without points of the parameter rays of angles `2^k θ`;
* `param_lands`: **the parameter ray of a periodic angle `θ` lands, at a parameter `r` for which
  the dynamic ray of angle `θ` lands at a point of multiplier `1`** (Douady-Hubbard; [Mil00b,
  Theorem 3.1, first part of the proof]).
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.DynR
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire
open MLC.Crossing (rayG)

variable {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {c c₀ : ℂ} {θ τ g : ℝ} {n : ℕ}

/-! ## 1. Finitely many parabolic parameters of a given period -/

section
open Polynomial

/-- `f_c^k(z)` as a polynomial in `z` over the polynomials in `c` -/
noncomputable def itP : ℕ → ℂ[X][X]
  | 0 => X
  | k + 1 => itP k ^ 2 + C X

lemma itP_eval (c z : ℂ) (k : ℕ) : ((itP k).map (evalRingHom c)).eval z = (f c)^[k] z := by
  induction k with
  | zero => simp [itP]
  | succ k
    ih =>
    rw [Function.iterate_succ_apply', itP, Polynomial.map_add, Polynomial.map_pow, eval_add,
      eval_pow, ih]
    simp [f]

lemma itP_monic (k : ℕ) : (itP k).Monic ∧ (itP k).natDegree = 2 ^ k := by
  induction k with
  | zero => exact ⟨monic_X, by simp [itP]⟩
  | succ k ih =>
    have h1 : (itP k ^ 2).Monic := ih.1.pow 2
    have h2 : (itP k ^ 2).natDegree = 2 ^ (k + 1) := by
      rw [ih.1.natDegree_pow, ih.2, pow_succ, mul_comm]
    have h3 : (C X : ℂ[X][X]).degree < (itP k ^ 2).degree :=
      by
      refine degree_C_le.trans_lt ?_
      rw [degree_eq_natDegree h1.ne_zero, h2]; exact_mod_cast Nat.two_pow_pos (k + 1)
    exact ⟨h1.add_of_left h3, by rw [itP, natDegree_add_eq_left_of_degree_lt h3, h2]⟩

/-- **There are finitely many parameters with a fixed point of `f_c^n` of multiplier `1`.**
-/
theorem par_finite (hn : 0 < n) :
    {c : ℂ | ∃ w, (f c)^[n] w = w ∧ deriv (f c)^[n] w = 1}.Finite :=
  by
  let P : ℂ[X][X] := itP n - X
  have hX : (X : ℂ[X][X]).degree < (itP n).degree :=
    by
    rw [degree_X, degree_eq_natDegree (itP_monic n).1.ne_zero, (itP_monic n).2]
    exact_mod_cast Nat.one_lt_two_pow hn.ne'
  have hPm : P.Monic := (itP_monic n).1.sub_of_left hX
  let D : ℂ[X] := resultant P (derivative P)
  have hD :
    ∀ c : ℂ,
      D.eval c =
        ((P.map (evalRingHom c)).roots.map
            (derivative (P.map (evalRingHom c))).eval).prod :=
    fun c =>
    by
    have h1 :=
      resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree
        (evalRingHom c)
    have hm := hPm.map (evalRingHom c)
    have h2 :=
      resultant_eq_prod_eval (P.map (evalRingHom c)) (derivative (P.map (evalRingHom c)))
        (derivative P).natDegree (by rw [derivative_map]; exact natDegree_map_le)
        (IsAlgClosed.splits _)
    rw [hm.leadingCoeff, one_pow, one_mul, hPm.natDegree_map, derivative_map] at h2
    rw [derivative_map, ← h2, h1]; rfl
  have hroot : ∀ c z : ℂ, z ∈ (P.map (evalRingHom c)).roots ↔ (f c)^[n] z = z := fun c z =>
    by
    rw [mem_roots (hPm.map _).ne_zero, IsRoot.def, Polynomial.map_sub, eval_sub, itP_eval,
      Polynomial.map_X, eval_X, sub_eq_zero]
  have hder :
    ∀ c z : ℂ, (derivative (P.map (evalRingHom c))).eval z = deriv (f c)^[n] z - 1 :=
    fun c z =>
    by
    have h1 : (fun z => (P.map (evalRingHom c)).eval z) = fun z => (f c)^[n] z - z :=
      funext fun z => by
        rw [Polynomial.map_sub, eval_sub, itP_eval, Polynomial.map_X, eval_X]
    rw [← Polynomial.deriv, h1]
    exact (((iter_diff c n z).hasDerivAt).sub (hasDerivAt_id z)).deriv
  have hD0 : D ≠ 0 := fun e => by
    have h1 := hD 0
    rw [e, eval_zero] at h1
    obtain ⟨z, hz, h2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1.symm)
    rw [hroot] at hz
    rw [hder, sub_eq_zero] at h2
    have h3 : (f 0)^[n] = fun z : ℂ => z ^ 2 ^ n :=
      funext fun z => by
        clear * -
        induction n with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]; simp [f]
    rw [h3] at hz h2
    have h4 : (2 ^ n : ℕ) = 2 ^ n - 1 + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    have h5 := (hasDerivAt_pow (2 ^ n) z).deriv
    have h6 : z * z ^ (2 ^ n - 1) = z := by rw [← pow_succ', ← h4]; exact hz
    have h7 : (((2 ^ n : ℕ) : ℂ)) * z ^ (2 ^ n - 1) = 1 := h5.symm.trans h2
    have h8 : (((2 ^ n : ℕ) : ℂ)) * z = z := by
      linear_combination z * h7 - ((2 ^ n : ℕ) : ℂ) * h6
    have h9 : (2 : ℕ) ≤ 2 ^ n := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
    have h10 : (((2 ^ n : ℕ) : ℂ)) ≠ 1 := by exact_mod_cast (by omega : (2 ^ n : ℕ) ≠ 1)
    have h11 : z = 0 :=
      by
      have h12 : ((((2 ^ n : ℕ) : ℂ)) - 1) * z = 0 := by linear_combination h8
      exact (mul_eq_zero.1 h12).resolve_left (sub_ne_zero.2 h10)
    rw [h11, zero_pow (by omega), mul_zero] at h7
    exact zero_ne_one h7
  refine (D.roots.toFinset.finite_toSet).subset fun c hc => ?_
  obtain ⟨w, h1, h2⟩ := hc
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hD0, IsRoot.def, hD]
  exact
    Multiset.prod_eq_zero
      (Multiset.mem_map.2 ⟨w, (hroot c w).2 h1, by rw [hder, h2, sub_self]⟩)

end

/-! ## 2. Parameters in `M` and outside `M` -/

/-- for `c ∈ M` the rays are the rays `R` of `Pseudo.Rays` -/
lemma dyr_M (hY : Boe Y) {R : ℂ → ℝ → ℝ → ℂ}
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t) (hc : c ∈ M)
    {t : ℝ} (ht : 0 < t) : dyr Y c θ t = R c θ t := by
  rw [hRY c hc θ t ht, dyr_conn hY (Gr_eq_zero hc) ht]

lemma lands_M (hY : Boe Y) {R : ℂ → ℝ → ℝ → ℂ}
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t) (hc : c ∈ M)
    {w : ℂ} : Pseudo.Lands (dyr Y) c θ w ↔ Pseudo.Lands R c θ w :=
  tendsto_congr'
    (by filter_upwards [self_mem_nhdsWithin] with t ht using dyr_M hY hRY hc ht)

section
variable (hΦ : Crossing.ExtMap Φ)
include hΦ

lemma param_gr (τ : ℝ) (hg : 0 < g) : Gr (rayG Φ τ g) 0 = g / 2 :=
  ((isGreen_iff _ _).1 (Crossing.isGreen_rayG hΦ τ hg)).symm

variable (hY : Boe Y) (dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z)
include hY dh

omit hΦ hY in
/--
the critical value of the parameter at potential `g` on the parameter ray of angle `τ` is on the
dynamic ray of angle `τ`, at potential `g`
-/
lemma param_top (τ : ℝ) (hg : 0 < g) : top Y (rayG Φ τ g) τ g = rayG Φ τ g :=
  dh _ (by rw [Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 hg)

/-- **The rays that exist for a parameter on the parameter ray of angle `τ`.** -/
theorem param_def (hg : 0 < g) :
    Def Y (rayG Φ τ g) θ 0 ↔ ∀ (k : ℕ) (m : ℤ), 2 ^ (k + 1) * θ ≠ τ + m :=
  def_iff hY (by rw [param_gr hΦ τ hg]; linarith) (param_top dh τ hg)

/--
**A parameter for which the ray of the periodic angle `θ` lands at a repelling point is not near
the parameter rays of angles `2^k θ`.**
-/
theorem avoid_param (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) (h : Def Y c₀ θ 0)
    {w : ℂ} (hw : Pseudo.Lands (dyr Y) c₀ θ w) (hrep : 1 < ‖deriv (f c₀)^[n] w‖) :
    ∀ᶠ c in 𝓝 c₀, ∀ (k : ℕ) (g : ℝ), 0 < g → c ≠ rayG Φ (2 ^ k * θ) g :=
  by
  obtain ⟨v, -, -, h1, -⟩ := stab_per hY hn hθ h hw hrep
  filter_upwards [h1] with c hc k g hg e
  have h2 := hc.1
  rw [e, param_def hΦ hY dh hg] at h2
  obtain ⟨m, hm⟩ := hθ
  refine h2 (k + n - 1) (2 ^ k * m) ?_
  rw [Nat.sub_add_cancel (by omega), pow_add, mul_assoc, hm]; push_cast; ring

/-! ## 3. Parameter rays land -/

/--
**Parameter rays with periodic angles land.** The landing point `r` of the parameter ray of angle
`θ`, `2^n θ = θ` in `ℝ/ℤ`, is a parameter in `M` for which the dynamic ray of angle `θ` lands at a
fixed point of `f_r^n` of
multiplier `1`. -/
theorem param_lands (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) :
    ∃ r ∈ M,
      Fib.PLands Φ θ r ∧
        ∃ w, Pseudo.Lands (dyr Y) r θ w ∧ (f r)^[n] w = w ∧ deriv (f r)^[n] w = 1 :=
  by
  let Z : Set ℂ :=
    {r | r ∈ M ∧ ∃ w, Pseudo.Lands (dyr Y) r θ w ∧ (f r)^[n] w = w ∧ deriv (f r)^[n] w = 1}
  have hZ : Z.Finite := (par_finite hn).subset fun r hr => hr.2.imp fun w h => h.2
  have hc : Continuous fun s : ℝ => rayG Φ θ (Real.exp s) :=
    by
    refine
      hΦ.diff.continuousOn.comp_continuous (f := fun s : ℝ =>
        exp ((Real.exp s : ℝ) + 2 * π * I * θ)) (by fun_prop) fun s => ?_
    rw [mem_ofPred_eq, Crossing.norm_exp_ray];
    exact
      Real.one_lt_exp_iff.2
        (Real.exp_pos s)
          -- a parameter outside `Z` has a neighborhood that the ray leaves
  have key : ∀ c₀ ∉ Z, ∃ U ∈ 𝓝 c₀, ∃ S : ℝ, ∀ s ≤ S, rayG Φ θ (Real.exp s) ∉ U :=
    fun c₀ hc₀ => by
    by_cases hM : c₀ ∈ M
    · have h0 : Gr c₀ 0 = 0 := Gr_eq_zero hM
      have hD := def_conn hY h0 θ
      obtain ⟨w, h1, h2, h3⟩ := lands hY hD hn hθ
      have h4 :=
        avoid_param hΦ hY dh hn hθ hD h1 (h3.resolve_right fun h => hc₀ ⟨hM, w, h1, h2, h⟩)
      refine ⟨_, h4, 0, fun s _ hs => hs 0 (Real.exp s) (Real.exp_pos s) ?_⟩
      rw [pow_zero, one_mul]
    · have h0 : 0 < Gr c₀ 0 :=
        lt_of_le_of_ne (Gr_nonneg _ _) fun h => hM (Btt.mem_M_of_Gr h.symm)
      refine
        ⟨{c | Gr c₀ 0 / 2 < Gr c 0},
          (isOpen_lt continuous_const Btt.Gr0_cont).mem_nhds (half_lt_self h0),
          Real.log (Gr c₀ 0), fun s hs h => ?_⟩
      have h1 : Gr c₀ 0 / 2 < Gr (rayG Φ θ (Real.exp s)) 0 := h
      rw [param_gr hΦ θ (Real.exp_pos s)] at h1
      have h2 := Real.exp_le_exp.2 hs
      rw [Real.exp_log h0] at h2; linarith
  obtain ⟨r, hr, h1⟩ :=
    RayL.tendsto_of_finite hc hZ fun ε hε =>
      by
      let K : Set ℂ := closedBall 0 (2 + 2 * Real.exp 1) ∩ {c | ∀ z ∈ Z, ε ≤ ‖c - z‖}
      have hK : IsCompact K :=
        by
        refine (isCompact_closedBall _ _).inter_right ?_
        simp only [ofPred_forall]
        exact
          isClosed_iInter fun z =>
            isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
      have h2 : ∀ᶠ s in atBot, rayG Φ θ (Real.exp s) ∉ K :=
        by
        refine
          hK.induction_on (p := fun A => ∀ᶠ s : ℝ in atBot, rayG Φ θ (Real.exp s) ∉ A)
            (by simp) (fun A B hAB hB => hB.mono fun s hs h => hs (hAB h))
            (fun A B hA hB => by
              filter_upwards [hA, hB] with s h1 h2 h3 using h3.elim h1 h2)
            fun x hx => ?_
        obtain ⟨U, hU, S, hS⟩ :=
          key x fun h => by have := hx.2 x h; rw [sub_self, norm_zero] at this; linarith
        exact ⟨U, nhdsWithin_le_nhds hU, (eventually_le_atBot S).mono hS⟩
      filter_upwards [h2, eventually_le_atBot 0] with s h3 h4
      by_contra! h5
      refine h3 ⟨mem_closedBall_zero_iff.2 (Btt.bdd_of_Gr ?_), h5⟩
      rw [param_gr hΦ θ (Real.exp_pos s)]
      have := Real.exp_le_one_iff.2 h4; linarith
  exact ⟨r, hr.1, lands_iff.2 h1, hr.2⟩

end

end MLC.DynR
