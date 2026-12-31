/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootPB
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Perturbed parabolic points, III: the expansion of the perturbed map

Paper proof: notes-review/WakeRoot-proof.md, Section 3.2.
* `coeff_zero`: over a commutative ring, a power of the composition of `F = λ X + ...` with `λ^q =
  1`, `λ^j - 1` a unit for `0 < j < q`, is `X + O(X^(q+1))`; stated for a polynomial `G` that
  commutes with `F`;
* `Pn c z k`: the polynomial `u ↦ f_c^k (z + u) - z`;
* `coeff_bound`: for fixed points `z` of `f_c^p` near `y` the coefficients of order `2, ..., q` of
  `f_c^(pq)` at `z` are `O(s)`, `1 + s` the multiplier; no normal form is used;
* `err_of`: **the expansion `f_c^(pq) (z + u) = z + u (1 + s + a u^q + small)`**, the field `err`
  of `Fam`.
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics Polynomial

namespace MLC.RootP

/-! ## 1. Algebra -/

section
variable {R : Type*} [CommRing R]

/-- **A polynomial `G = X + ...` that commutes with `F = λ X + ...`** has no terms of order `2,
..., q` if `λ` is a unit and `λ^j - 1` are units for `0 < j < q`. -/
theorem coeff_zero {F G : R[X]} {q : ℕ} (hF : F.coeff 0 = 0) (hG : G.coeff 0 = 0)
    (hG1 : G.coeff 1 = 1) (hc : F.comp G = G.comp F) (h0 : IsUnit (F.coeff 1)) (hu : ∀ j,
    0 < j → j < q → IsUnit (F.coeff 1 ^ j - 1)) :
    ∀ i, 2 ≤ i → i ≤ q → G.coeff i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hiq
    -- `G = X + X^i K`
    obtain ⟨K, hK⟩ : X ^ i ∣ G - X := by
      refine X_pow_dvd_iff.2 fun d hd => ?_
      rw [coeff_sub]
      rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | h
      · rw [hG, coeff_X_zero, sub_zero]
      · rw [hG1, coeff_X_one, sub_self]
      · rw [ih d hd h (by omega), coeff_X_of_ne_one (by omega), sub_zero]
    have hGe : G = X + X ^ i * K := by rw [← hK]; ring
    have hg : G.coeff i = K.coeff 0 := by
      rw [hGe, coeff_add, coeff_X_of_ne_one (by omega), zero_add]
      have := coeff_X_pow_mul K i 0
      rwa [zero_add] at this
    obtain ⟨F₁, hF₁⟩ : X ∣ F := X_dvd_iff.2 hF
    have hl : F.coeff 1 = F₁.coeff 0 := by rw [hF₁]; have := coeff_X_mul F₁ 0; rwa [zero_add]
        at this
    -- the coefficient of `G ∘ F`
    have h1 : (G.comp F).coeff i = F.coeff i + F.coeff 1 ^ i * G.coeff i := by
      rw [hg]
      conv_lhs => rw [hGe]
      rw [add_comp, X_comp, mul_comp, X_pow_comp, coeff_add]
      congr 1
      have h2 : F ^ i * K.comp F = X ^ i * (F₁ ^ i * K.comp F) := by
        have : F ^ i = X ^ i * F₁ ^ i := by conv_lhs => rw [hF₁, mul_pow]
        rw [this]; ring
      rw [h2]
      have h3 := coeff_X_pow_mul (F₁ ^ i * K.comp F) i 0
      rw [zero_add] at h3
      rw [h3, mul_coeff_zero, hl, coeff_zero_eq_eval_zero (F₁ ^ i), eval_pow, ←
          coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero (K.comp F), eval_comp,
          ← coeff_zero_eq_eval_zero F, hF, ← coeff_zero_eq_eval_zero]
    -- the coefficient of `F ∘ G`
    have h2 : (F.comp G).coeff i = F.coeff i + F.coeff 1 * G.coeff i := by
      obtain ⟨k, hk⟩ := (F.map C).binom_expansion X (X ^ i * K)
      have e1 : F.comp G = (F.map C).eval (X + X ^ i * K) := by rw [← hGe, eval_map]; rfl
      have e2 : (F.map C).eval X = F := by rw [eval_map]; exact eval₂_C_X
      have e3 : (derivative (F.map C)).eval X = derivative F :=
          by rw [derivative_map, eval_map]; exact eval₂_C_X
      rw [e1, hk, e2, e3, hg]
      have e4 : F + derivative F * (X ^ i * K) + k * (X ^ i * K) ^ 2 = F + X ^ i * (derivative F *
          K) + X ^ (i + 1) * (X ^ (i - 1) * (k * K ^ 2)) := by
        have : (X : R[X]) ^ (i + 1) * X ^ (i - 1) = X ^ i * X ^ i :=
            by rw [← pow_add, ← pow_add]; congr 1; omega
        linear_combination -(k * K ^ 2) * this
      rw [e4, coeff_add, coeff_add]
      have h3 := coeff_X_pow_mul (derivative F * K) i 0
      rw [zero_add] at h3
      rw [h3, coeff_X_pow_mul', ite_eq_right (by omega), add_zero, mul_coeff_zero, coeff_derivative]
      simp
    rw [hc, h1] at h2
    have h3 : F.coeff 1 * ((F.coeff 1 ^ (i - 1) - 1) * G.coeff i) = 0 := by
      have : F.coeff 1 ^ i = F.coeff 1 * F.coeff 1 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this] at h2; linear_combination h2
    exact (hu (i - 1) (by omega) (by omega)).mul_right_eq_zero.1 (h0.mul_right_eq_zero.1 h3)

/-- `f_c^k (z + X)` -/
noncomputable def Itp (c z : R) : ℕ → R[X]
  | 0 => X + C z
  | k + 1 => Itp c z k ^ 2 + C c

/-- `f_c^k (z + X) - z` -/
noncomputable def Pn (c z : R) (k : ℕ) : R[X] := Itp c z k - C z

lemma itp_comp (c z : R) (k j : ℕ) : (Itp c z k).comp (Pn c z j) = Itp c z (k + j) := by
  induction k with
  | zero => rw [Itp, zero_add, add_comp, X_comp, C_comp, Pn, sub_add_cancel]
  | succ k ih => rw [Itp, add_comp, pow_comp, ih, C_comp, show k + 1 + j = (k + j) + 1 by ring, Itp]

lemma pn_comp (c z : R) (k j : ℕ) : (Pn c z k).comp (Pn c z j) = Pn c z (k + j) := by
  rw [Pn, sub_comp, itp_comp, C_comp, Pn]

lemma itp_map {S : Type*} [CommRing S] (φ : R →+* S) (c z : R) (k : ℕ) :
    (Itp c z k).map φ = Itp (φ c) (φ z) k := by
  induction k with
  | zero => simp [Itp]
  | succ k ih => simp [Itp, ih]

lemma pn_map {S : Type*} [CommRing S] (φ : R →+* S) (c z : R) (k : ℕ) :
    (Pn c z k).map φ = Pn (φ c) (φ z) k := by simp [Pn, itp_map]

lemma pn_deg (c z : R) (k : ℕ) : (Pn c z k).natDegree ≤ 2 ^ k :=
  by
  have h : (Itp c z k).natDegree ≤ 2 ^ k := by
    induction k with
    | zero => rw [Itp, pow_zero]; exact natDegree_add_C.trans_le natDegree_X_le
    | succ k ih =>
      rw [Itp, natDegree_add_C, pow_succ (2 : ℕ), mul_comm (2 ^ k)];
      exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ih)
  rw [Pn, natDegree_sub_C]; exact h

end

lemma pn_eval (c z u : ℂ) (k : ℕ) : (Pn c z k).eval u = (f c)^[k] (z + u) - z := by
  have h : (Itp c z k).eval u = (f c)^[k] (z + u) := by
    induction k with
    | zero => simp [Itp, add_comm]
    | succ k ih => rw [Function.iterate_succ_apply', Itp, eval_add, eval_pow, ih, eval_C, f]
  rw [Pn, eval_sub, h, eval_C]

lemma pn_zero (c z : ℂ) (k : ℕ) : (Pn c z k).coeff 0 = (f c)^[k] z - z := by
  rw [coeff_zero_eq_eval_zero, pn_eval, add_zero]

lemma pn_one (c z : ℂ) (k : ℕ) : (Pn c z k).coeff 1 = deriv (f c)^[k] z :=
  by
  have h1 : (derivative (Pn c z k)).eval 0 = (Pn c z k).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  rw [← h1, ← Polynomial.deriv,
    show (fun x => (Pn c z k).eval x) = fun u => (f c)^[k] (z + u) - z from
      funext fun u => pn_eval c z u k]
  have h2 : HasDerivAt (f c)^[k] (deriv (f c)^[k] z) (z + 0) := by
    rw [add_zero]; exact DynR.iter_hd k c z
  have h3 := (h2.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)).sub_const z
  rw [mul_one] at h3
  exact h3.deriv

/-- a polynomial that is `O(u^m)` at `0` has no coefficients of order below `m` -/
lemma coeff_of_bigO {P : ℂ[X]} {m : ℕ}
    (h : (fun u => P.eval u) =O[𝓝 0] fun u : ℂ => u ^ m) : ∀ i < m, P.coeff i = 0 :=
  by
  rw [← X_pow_dvd_iff]
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    obtain ⟨C, hC⟩ := h.bound
    have h0 : P.eval 0 = 0 := by
      have := hC.self_of_nhds
      rw [zero_pow (Nat.succ_ne_zero m), norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    obtain ⟨Q, rfl⟩ : X ∣ P := X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero, h0])
    rw [pow_succ', mul_dvd_mul_iff_left X_ne_zero]
    refine ih (IsBigO.of_bound C ?_)
    have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ‖Q.eval u‖ ≤ C * ‖u ^ m‖ :=
      by
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with u hu hu0
      have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
      rw [eval_mul, eval_X, pow_succ', norm_mul, norm_mul] at hu
      refine le_of_mul_le_mul_left ?_ hu0
      linarith
    have h2 : ‖Q.eval 0‖ ≤ C * ‖(0 : ℂ) ^ m‖ :=
      by
      have c1 : Continuous fun u : ℂ => ‖Q.eval u‖ := Q.continuous.norm
      have c2 : Continuous fun u : ℂ => C * ‖u ^ m‖ := by fun_prop
      exact
        le_of_tendsto_of_tendsto ((c1.tendsto 0).mono_left nhdsWithin_le_nhds)
          ((c2.tendsto 0).mono_left nhdsWithin_le_nhds) h1
    rw [← nhdsNE_sup_pure]
    exact Filter.eventually_sup.2 ⟨h1, h2⟩

/-! ## 2. The coefficients of the perturbed map -/

variable {c₀ y a : ℂ} {p q : ℕ}

/-- a coefficient of `f_c^k (z + u) - z`, as a function of `(c, z)` -/
noncomputable def Cf (k i : ℕ) (x : ℂ × ℂ) : ℂ := (Pn x.1 x.2 k).coeff i

/-- the functions of the parameters that are continuous at `(c₀, y)` -/
def Ac (c₀ y : ℂ) : Subring (ℂ × ℂ → ℂ) where
  carrier := {x | ContinuousAt x (c₀, y)}
  mul_mem' h h' := ContinuousAt.mul h h'
  one_mem' := continuousAt_const
  add_mem' h h' := ContinuousAt.add h h'
  zero_mem' := continuousAt_const
  neg_mem' h := ContinuousAt.neg h

/-- the ideal of the functions that are `O(s)` along `l` -/
def Io (c₀ y : ℂ) (l : Filter (ℂ × ℂ)) (hl : l ≤ 𝓝 (c₀, y)) (s : ℂ × ℂ → ℂ) : Ideal (Ac c₀ y) where
  carrier := {x | (x : ℂ × ℂ → ℂ) =O[l] s}
  add_mem' h h' := IsBigO.add h h'
  zero_mem' := isBigO_zero _ _
  smul_mem' b x hx := by
    have h1 : (b : ℂ × ℂ → ℂ) =O[l] fun _ => (1 : ℂ) :=
        (Tendsto.mono_left b.property hl).isBigO_one ℂ
    exact (h1.mul hx).congr_right fun t => one_mul _

/-- the two coordinates as elements of the ring -/
def Fs (c₀ y : ℂ) : Ac c₀ y := ⟨Prod.fst, continuousAt_fst⟩
/-- the two coordinates as elements of the ring -/
def Sn (c₀ y : ℂ) : Ac c₀ y := ⟨Prod.snd, continuousAt_snd⟩

lemma cf_eq (k i : ℕ) (x : ℂ × ℂ) :
    ((Pn (Fs c₀ y) (Sn c₀ y) k).coeff i : ℂ × ℂ → ℂ) x = Cf k i x :=
  by
  let φ : Ac c₀ y →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) x).comp (Ac c₀ y).subtype
  have h := pn_map φ (Fs c₀ y) (Sn c₀ y) k
  have h1 := congrArg (fun P : ℂ[X] => P.coeff i) h
  simp only [coeff_map] at h1
  exact h1

lemma cf_cont (k i : ℕ) : ContinuousAt (Cf k i) (c₀, y) :=
  by
  have h := ((Pn (Fs c₀ y) (Sn c₀ y) k).coeff i).property
  rwa [show (((Pn (Fs c₀ y) (Sn c₀ y) k).coeff i : Ac c₀ y) : ℂ × ℂ → ℂ) = Cf k i from
      funext (cf_eq k i)] at
    h

/-- the multiplier of the `q`-th iterate at a fixed point -/
lemma mult_pow {c z : ℂ} (h : (f c)^[p] z = z) (q : ℕ) :
    deriv (f c)^[p * q] z = deriv (f c)^[p] z ^ q :=
  by
  rw [Function.iterate_mul]
  exact (HasDerivAt.iterate z (DynR.iter_hd p c z) h q).deriv

/--
**The coefficients of order `2, ..., q` are `O(s)`**, `s` the multiplier of `f_c^(pq)` minus `1`.
-/
theorem coeff_bound {l : Filter (ℂ × ℂ)} (hl : l ≤ 𝓝 (c₀, y))
    (hfix : ∀ᶠ x in l, (f x.1)^[p] x.2 = x.2) (hq : 0 < q)
    (h1 : ∀ j, 0 < j → j < q → deriv (f c₀)^[p] y ^ j ≠ 1) :
    ∀ i, 2 ≤ i → i ≤ q → Cf (p * q) i =O[l] Ms (p * q) :=
  by
  intro i hi hiq
  let I := Io c₀ y l hl (Ms (p * q))
  let π := Ideal.Quotient.mk I
  let F := Pn (π (Fs c₀ y)) (π (Sn c₀ y)) p
  let G := Pn (π (Fs c₀ y)) (π (Sn c₀ y)) (p * q)
  have co :
    ∀ k i,
      (Pn (π (Fs c₀ y)) (π (Sn c₀ y)) k).coeff i = π ((Pn (Fs c₀ y) (Sn c₀ y) k).coeff i) :=
    fun k i => by rw [← pn_map, coeff_map]
  have mem : ∀ x : Ac c₀ y, ((x : ℂ × ℂ → ℂ) =O[l] Ms (p * q)) → π x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 hx
  have ev : ∀ x : Ac c₀ y, (∀ᶠ t in l, (x : ℂ × ℂ → ℂ) t = 0) → π x = 0 := fun x hx =>
    mem x
      ((isBigO_zero _ _).congr' (by filter_upwards [hx] with t ht using ht.symm)
        EventuallyEq.rfl)
        -- the multiplier of `f_c^p`
  let L : Ac c₀ y := (Pn (Fs c₀ y) (Sn c₀ y) p).coeff 1
  have hL : ∀ x, (L : ℂ × ℂ → ℂ) x = deriv (f x.1)^[p] x.2 := fun x => by
    rw [cf_eq, Cf, pn_one]
  have hLq : π L ^ q = 1 :=
    by
    rw [← map_pow, ← sub_eq_zero, ← map_one π, ← map_sub]
    refine mem _ (IsBigO.congr' (isBigO_refl _ _) ?_ EventuallyEq.rfl)
    filter_upwards [hfix] with x hx
    change Ms (p * q) x = (L : ℂ × ℂ → ℂ) x ^ q - 1
    rw [hL, Ms, mult_pow hx]
  have hun : ∀ j, 0 < j → j < q → IsUnit (π L ^ j - 1) := fun j hj hjq =>
    by
    have h2 : deriv (f c₀)^[p] y ^ j - 1 ≠ 0 := sub_ne_zero.2 (h1 j hj hjq)
    have h3 : ContinuousAt (fun x => (L : ℂ × ℂ → ℂ) x ^ j - 1) (c₀, y) :=
      (ContinuousAt.pow L.property j).sub continuousAt_const
    have h4 : (fun x => (L : ℂ × ℂ → ℂ) x ^ j - 1) (c₀, y) ≠ 0 := by simp only [hL]; exact h2
    let B : Ac c₀ y := ⟨fun x => ((L : ℂ × ℂ → ℂ) x ^ j - 1)⁻¹, h3.inv₀ h4⟩
    refine IsUnit.of_mul_eq_one (π B) ?_
    rw [← map_pow, ← map_one π, ← map_sub, ← map_mul, ← sub_eq_zero, ← map_sub]
    refine ev _ ?_
    filter_upwards [hl (h3.eventually_ne h4)] with x hx
    change ((L : ℂ × ℂ → ℂ) x ^ j - 1) * ((L : ℂ × ℂ → ℂ) x ^ j - 1)⁻¹ - 1 = 0
    rw [mul_inv_cancel₀ hx, sub_self]
  have hzero :
    ∀ k,
      (∀ᶠ x in l, (f x.1)^[k] x.2 = x.2) → (Pn (π (Fs c₀ y)) (π (Sn c₀ y)) k).coeff 0 = 0 :=
    fun k hk => by
    rw [co]
    refine ev _ ?_
    filter_upwards [hk] with x hx
    rw [cf_eq, Cf, pn_zero, hx, sub_self]
  have hfix' : ∀ᶠ x in l, (f x.1)^[p * q] x.2 = x.2 :=
    by
    filter_upwards [hfix] with x hx
    rw [Function.iterate_mul]; exact Function.iterate_fixed hx q
  have key :=
    coeff_zero (F := F) (G := G) (q := q) (hzero p hfix) (hzero _ hfix')
      (by
        change (Pn _ _ _).coeff 1 = 1
        rw [co, ← sub_eq_zero, ← map_one π, ← map_sub]
        refine mem _ (IsBigO.congr' (isBigO_refl _ _) ?_ EventuallyEq.rfl)
        filter_upwards with x
        change Ms (p * q) x = ((Pn (Fs c₀ y) (Sn c₀ y) (p * q)).coeff 1 : ℂ × ℂ → ℂ) x - 1
        rw [cf_eq, Cf, pn_one, Ms])
      (by rw [pn_comp, pn_comp, add_comm])
      (by
        change IsUnit ((Pn _ _ _).coeff 1)
        rw [co]; exact IsUnit.of_pow_eq_one hLq hq.ne')
      (fun j hj hjq => by
        change IsUnit ((Pn _ _ _).coeff 1 ^ j - 1)
        rw [co]; exact hun j hj hjq)
      i hi hiq
  have h5 : (Pn (π (Fs c₀ y)) (π (Sn c₀ y)) (p * q)).coeff i = 0 := key
  rw [co] at h5
  have h6 :
    (((Pn (Fs c₀ y) (Sn c₀ y) (p * q)).coeff i : Ac c₀ y) : ℂ × ℂ → ℂ) =O[l] Ms (p * q) :=
    Ideal.Quotient.eq_zero_iff_mem.1 h5
  rwa [show
      (((Pn (Fs c₀ y) (Sn c₀ y) (p * q)).coeff i : Ac c₀ y) : ℂ × ℂ → ℂ) = Cf (p * q) i from
      funext (cf_eq _ i)] at
    h6

/-! ## 3. The expansion -/

/-- finitely many estimates on a common ball -/
lemma all_delta {l : Filter (ℂ × ℂ)} {P : ℕ → ℂ × ℂ → ℂ → Prop} (N : ℕ)
    (h : ∀ i < N, ∃ δ > 0, ∀ᶠ x in l, ∀ u : ℂ, ‖u‖ < δ → P i x u) :
    ∃ δ > 0, ∀ᶠ x in l, ∀ u : ℂ, ‖u‖ < δ → ∀ i < N, P i x u := by
  induction N with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ N ih =>
    obtain ⟨δ, hδ, h1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨δ', hδ', h2⟩ := h N (by omega)
    refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
    filter_upwards [h1, h2] with x a b u hu i hi
    rcases (by omega : i < N ∨ i = N) with h | rfl
    · exact a u (hu.trans_le (min_le_left _ _)) i h
    · exact b u (hu.trans_le (min_le_right _ _))

/-- **The expansion of the perturbed map.** -/
theorem err_of {l : Filter (ℂ × ℂ)} (hl : l ≤ 𝓝 (c₀, y)) (hfix : ∀ᶠ x in l, (f x.1)^[p] x.2 =
    x.2) (hq : 0 < q) (h1 : ∀ j, 0 < j → j < q → deriv (f c₀)^[p] y ^ j ≠ 1)
    (ha : a ≠ 0) (hO : (fun u => (f c₀)^[p * q] (y + u) - y - u - a * u ^ (q + 1)) =O[𝓝 0]
        fun u : ℂ => u ^ (q + 2)) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ x in l, ∀ u : ℂ, ‖u‖ < δ → ‖(f x.1)^[p * q] (x.2 + u)
        - x.2 - u - u * (Ms (p * q) x + a * u ^ q)‖ ≤ ε * ‖u‖ * (‖Ms (p * q) x‖ + ‖a * u ^ q‖) := by
  intro ε hε
  have hb := coeff_bound hl hfix hq h1
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hfix' : ∀ᶠ x in l, (f x.1)^[p * q] x.2 = x.2 := by
    filter_upwards [hfix] with x hx
    rw [Function.iterate_mul]; exact Function.iterate_fixed hx q
  -- the coefficient of order `q + 1` at the parabolic point
  have hcq : Cf (p * q) (q + 1) (c₀, y) = a := by
    have h2 := coeff_of_bigO (P := Pn c₀ y (p * q) - X - C a * X ^ (q + 1)) (m := q + 2) (by
      refine hO.congr_left fun u => ?_
      rw [eval_sub, eval_sub, pn_eval, eval_X, eval_mul, eval_C, eval_X_pow]) (q + 1) (by omega)
    rw [coeff_sub, coeff_sub, coeff_X_of_ne_one (by omega), coeff_C_mul, coeff_X_pow_self,
        mul_one, sub_zero, sub_eq_zero] at h2
    exact h2
  set N := 2 ^ (p * q) + (q + 2) with hN
  have hNq : q + 2 ≤ N := Nat.le_add_left _ _
  -- the coefficients of the error
  let e : ℕ → ℂ × ℂ → ℂ := fun i x => Cf (p * q) i x - (if i = 1 then 1 + Ms (p * q) x else 0)
      - if i = q + 1 then a else 0
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  set κ := ε / N with hκ
  have hκ0 : 0 < κ := by positivity
  have hsum : ∀ x : ℂ × ℂ, ∀ u : ℂ, (f x.1)^[p * q] (x.2 + u) - x.2 - u - u * (Ms (p * q)
      x + a * u ^ q) = ∑ i ∈ Finset.range N, e i x * u ^ i := fun x u => by
    have h2 := eval_eq_sum_range' (p := Pn x.1 x.2 (p * q)) (n := N) ((pn_deg _ _ _).trans_lt
        (by omega)) u
    rw [pn_eval] at h2
    simp only [e, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), h2]
    simp only [Cf]; ring
  have hterm : ∀ i < N, ∃ δ > 0, ∀ᶠ x in l, ∀ u : ℂ, ‖u‖ < δ → ‖e i x * u ^ i‖ ≤ κ * ‖u‖ *
      (‖Ms (p * q) x‖ + ‖a * u ^ q‖) := fun i _ => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i ≤ q) ∨ i = q + 1 ∨ q + 2 ≤ i)
        with rfl | rfl | hi | rfl | hi
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [hfix'] with x hx u _
      have : e 0 x = 0 := by simp [e, Cf, pn_zero, hx]
      rw [this, zero_mul, norm_zero]; positivity
    · refine ⟨1, one_pos, Eventually.of_forall fun x u _ => ?_⟩
      have : e 1 x = 0 := by simp [e, Cf, pn_one, Ms, hq.ne']
      rw [this, zero_mul, norm_zero]; positivity
    · obtain ⟨B, hB0, hB⟩ := (hb i hi.1 hi.2).exists_pos
      refine ⟨min 1 (κ / B), lt_min one_pos (by positivity), ?_⟩
      filter_upwards [hB.bound] with x hx u hu
      have e1 : e i x = Cf (p * q) i x := by
        simp only [e]; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
      have hu1 := (hu.trans_le (min_le_left _ _)).le
      have hu2 := (hu.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ hB0] at hu2
      have hp : ‖u‖ ^ i ≤ ‖u‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hu1 hi.1
      rw [e1, norm_mul, norm_pow]
      calc ‖Cf (p * q) i x‖ * ‖u‖ ^ i ≤ (B * ‖Ms (p * q) x‖) * ‖u‖ ^ 2 := mul_le_mul hx hp (by
          positivity) (by positivity)
        _ = (‖u‖ * B) * ‖u‖ * ‖Ms (p * q) x‖ := by ring
        _ ≤ κ * ‖u‖ * ‖Ms (p * q) x‖ := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (a * u ^ q)]) (by positivity)
    · refine ⟨1, one_pos, ?_⟩
      have h2 : Tendsto (Cf (p * q) (q + 1)) l (𝓝 a) := by
        have := (cf_cont (c₀ := c₀) (y := y) (p * q) (q + 1)).tendsto.mono_left hl
        rwa [hcq] at this
      filter_upwards [h2.eventually (ball_mem_nhds a (mul_pos hκ0 ha0))] with x hx u _
      rw [dist_eq_norm] at hx
      have e1 : e (q + 1) x = Cf (p * q) (q + 1) x - a := by simp [e, hq.ne']
      rw [e1, norm_mul, norm_pow, norm_mul, norm_pow]
      calc ‖Cf (p * q) (q + 1) x - a‖ * ‖u‖ ^ (q + 1) ≤ (κ * ‖a‖) * ‖u‖ ^ (q + 1) := by gcongr
        _ = κ * ‖u‖ * (‖a‖ * ‖u‖ ^ q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (Ms (p * q) x)])
            (by positivity)
    · have h2 : ∀ᶠ x in l, ‖Cf (p * q) i x‖ < ‖Cf (p * q) i (c₀, y)‖ + 1 :=
        ((cf_cont (c₀ := c₀) (y := y) (p * q) i).norm.tendsto.mono_left hl).eventually
            (gt_mem_nhds (lt_add_one _))
      set B := ‖Cf (p * q) i (c₀, y)‖ + 1
      have hB0 : 0 < B := by positivity
      refine ⟨min 1 (κ * ‖a‖ / B), lt_min one_pos (by positivity), ?_⟩
      filter_upwards [h2] with x hx u hu
      have e1 : e i x = Cf (p * q) i x := by
        simp only [e]; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
      have hu1 := (hu.trans_le (min_le_left _ _)).le
      have hu2 := (hu.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ hB0] at hu2
      have hp : ‖u‖ ^ i ≤ ‖u‖ ^ (q + 2) := pow_le_pow_of_le_one (norm_nonneg _) hu1 hi
      rw [e1, norm_mul, norm_pow, norm_mul, norm_pow]
      calc ‖Cf (p * q) i x‖ * ‖u‖ ^ i ≤ B * ‖u‖ ^ (q + 2) := mul_le_mul hx.le hp (by
          positivity) hB0.le
        _ = (‖u‖ * B) * (‖u‖ * ‖u‖ ^ q) := by ring
        _ ≤ (κ * ‖a‖) * (‖u‖ * ‖u‖ ^ q) := by gcongr
        _ = κ * ‖u‖ * (‖a‖ * ‖u‖ ^ q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (Ms (p * q) x)])
            (by positivity)
  obtain ⟨δ, hδ, h2⟩ := all_delta N hterm
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h2] with x hx u hu
  rw [hsum]
  refine (norm_sum_le_of_le _ fun i hi => hx u hu i (Finset.mem_range.1 hi)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hκ]; field_simp

end MLC.RootP
