/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Dwork's trick, as an integral crystalline comparison with a uniform denominator. The statement
here is integral over A_max. It uses one multiplier, invertible in B_max, that depends only on the
field and the range of weights, and not on the lattice or its rank. Source: M. Kisin, Crystalline
representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6; M. Kisin, Potentially
semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt, P. Scholze, Prismatic F-crystals
and crystalline Galois representations (2023), proofs of Prop. 5.3 and Thm 7.9.

Part of: Limits of crystalline representations with bounded weights are crystalline (known result;
see Lib.PadicHodge.Limit.LocalLimit).

This file: Dwork's trick: after Frobenius the frame is constant basis times unit over A_max. Uniform
denominator for the integral crystalline comparison over A_max, independent of rank. Limit of
crystalline representations of bounded weights is crystalline (Liu), group-ring form. -/

@[expose] public section

namespace GRH

namespace Lift.Chart

open BPlus Matrix Algebra PowerSeries WittVector Ideal Function NeZero RingHom Finset Nat
variable {p} [ThePrime p] {c : Chart} {d : Type} [Fintype d] {t} (hΛ : c.FixesThetaZ t)

attribute [-simp] isUnit_map_iff smul_of algebraMap_smul RingHom.coe_pow map_smul
  LinearMap.map_smul_of_tower

attribute [local simp] C_eq_algebraMap Subalgebra.algebraMap_def pow_mem extendToBPlus_mul
  extendedCoord_oneIndex_eq_self ite_mem sub_mul Associated.dvd associated_E_xi

lemma tau_mul_z_pow_dvd {n h a} (H : ainfToBPlus (tau * c.z ^ n) ∣ ainfToBPlus (c.E ^ h * a)) :
  tau * c.z ^ n ∣ a := by
  obtain ⟨a, rfl⟩ := @tau_dvd_of_theta_frobEnd _ _ a fun j ↦ by
    grw [c.associated_E_xi.dvd] at H
    obtain _ := theta_iterate_frobEnd_xi j, map_dvd thetaBPlus (map_dvd (frobEnd ^ (j + 1)) H)
    simp_all [coe_pow, ne]
  grw [pow_dvd_of_map _ _ (@z_dvd_of_dvd_E_pow_mul _ _ c h)] <;> simp_all [mul_left_comm,
    mul_dvd_mul_iff_left, ne_zero_of_map c.theta_z_ne_zero]

lemma frobEnd_pow_ainfToBPlus l s : (frobEnd ^ l) (ainfToBPlus s.val) =
    ainfToBPlus ((c.φ ^ l) s).val :=
  coe_φ_pow .. ▸ iterate_frobEnd_algebraMap ..

@[simp] lemma frobEnd_pow_ainfToBPlus_z l : (frobEnd ^ l) (ainfToBPlus c.z) =
  ainfToBPlus c.z ^ p ^ l := by simp [coe_pow, z_eq_teichmuller]

include hΛ

lemma tau_mul_z_dvd_smul_sub {y} (hy : y ∈ c.bicommutant) : ainfToBPlus (tau * c.z) ∣ t • y - y :=
  (c.z_dvd_sub hΛ.1 hy).rec fun b
  h ↦ by grw [h, map_mul, mul_comm, ← dvd_of_thetaBPlus_frobEnd_eq_zero b tau_dvd_of_theta_frobEnd
  fun i ↦ (frobEnd^[i + 1] y).exists_p_pow_mul_eq_amax.rec fun k ⟨a, e⟩ ↦
  (c.exists_pow_mul_extendedCoord_eq_add c.E ⟨0, by simp⟩ a 1).rec fun s ⟨v, _, f⟩ ↦ by
    simpa [← e, Iterate.rec (· ∈ _) hy @c.frobEnd_mem_bicommutant, c.smul_theta_of_fixesThetaZ hΛ,
      mul_add, z_eq_teichmuller, ne, theta_E,
    eq_add_of_sub_eq h, c.z_eq_teichmuller ▸ c.theta_z_ne_zero, -theta_teichmuller, -iterate_succ,
    Commute.iterate_right (smul_frobEnd t) _ _] using congr(thetaBPlus (t • $f - $f))]

omit hΛ

/-- `E` divides `xi - p * b` for some `b` in `Ainf` (for `b = 0`, as `E` and `xi` are
associates). -/
private lemma exists_E_dvd_xi_sub_p_mul : ∃ b : Ainf, c.E.val ∣ xi - p * b :=
  ⟨0, by simp [associated_E_xi, Associated.dvd]⟩

/-- The identity `n - v_p(n!) + 2 = (n + 1 - v_p((n + 1)!)) + v_p(n + 1) + 1` of `p`-adic
valuations, from `v_p((n + 1)!) = v_p(n + 1) + v_p(n!)` and `v_p((n + 1)!) ≤ n + 1`. -/
private lemma sub_padicValNat_factorial_add_two_eq (n : ℕ) :
    n - padicValNat p n ! + 2 = n + 1 - padicValNat p (n + 1)! + padicValNat p (n + 1) + 1 := by
  simp only [padicValNat_def]
  have bound := multiplicity_factorial_le (p := p) n
  have step : multiplicity p (n + 1)! = multiplicity p (n + 1) + multiplicity p n ! := by
    rw [Nat.factorial_succ, Nat.multiplicity_mul n.succ_ne_zero (Nat.factorial_ne_zero n)]
  have bound' := multiplicity_factorial_le (p := p) (n + 1)
  omega

private lemma exists_z_pow_eq {n N : ℕ} (h : c.e * n ≤ N) :
    ∃ y : Amax, ainfToBPlus c.z ^ N = p ^ n * ofId _ _ y := by
  refine ((pow_dvd_pow_of_dvd (by
    simpa [(c.unitSeries.isUnit.map _).map] using dvd_trans ⟨_,
        p_mul_X.symm⟩ (map_dvd _ c.associated_xi.dvd'))
    n).trans (by grw [← pow_mul, h])).imp fun y e ↦ ?_
  simpa using! congr(ofId _ BPlus $e)

/-- Truncation of a power series at order `D`, evaluated at `X = z ^ N / p ^ 2`: after clearing the
denominator `p ^ (2 * D)` the truncation lies in `S` and the tail is a multiple of `z ^ (N * D)`. -/
private lemma exists_p_pow_mul_ev_eq_add_z_pow_mul {N : ℕ} {ev : c.S⟦X⟧ →ₐ[c.S] BPlus}
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (D : ℕ) (G : c.S⟦X⟧) :
    ∃ s : c.S, ∃ G' : c.S⟦X⟧,
      p ^ (2 * D) * ev G = ainfToBPlus s + ainfToBPlus c.z ^ (N * D) * ev G' := by
  induction D with
  | zero => exact ⟨0, G, by simp⟩
  | succ D ih =>
    -- Move the constant term of `G'` into `s`; the factor `p ^ 2` turns `ev X` into `z ^ N`.
    obtain ⟨s, G', hs⟩ := ih
    refine ⟨p ^ 2 * (s + constantCoeff G' * c.z ^ (N * D)),
      .mk fun i ↦ PowerSeries.coeff (i + 1) G', ?_⟩
    rw [G'.eq_X_mul_shift_add_const] at hs
    linear_combination (norm :=
      (simp [pow_mul, hX, C_eq_algebraMap, Subalgebra.algebraMap_def, sub_eq_zero]
       ring) ) p ^ 2 * hs

/-- Values of `ev` at `X = z ^ N / p ^ 2` are fixed by the projection onto `S_B`. -/
private lemma extendedCoord_oneIndex_ev {N : ℕ} (hN : 0 < N) {ev : c.S⟦X⟧ →ₐ[c.S] BPlus}
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (G : c.S⟦X⟧) :
    c.extendedCoord c.oneIndex (ev G) = ev G := by
  -- The projection fixes the truncations, so the difference is divisible by every power of `z`.
  refine sub_eq_zero.mp (c.eq_zero_of_z_pow_dvd fun n ↦ ?_)
  obtain ⟨s, G', hs⟩ := exists_p_pow_mul_ev_eq_add_z_pow_mul hX n G
  grw [Nat.le_mul_of_pos_left n hN, ← (isUnit_p.pow (2 * n)).dvd_mul_left]
  simp [mul_sub, ← map_p_pow_mul, hs, _root_.dvd_sub, extendedCoord_oneIndex_eq_self, pow_mem,
    extendToBPlus_mul]

/-- The vectors `y` over `S` for which `M y` is congruent modulo `E ^ A` to a vector with entries
in `ℕ`. -/
private def natCongruentSet (c : Chart) (M : Matrix d d BPlus) (A : ℕ) : Set (d → c.S) :=
  {y : d → c.S |
    ∃ r : d → ℕ, ∀ i : d, ainfToBPlus c.E ^ A ∣ (M *ᵥ fun k : d ↦ ainfToBPlus (y k)) i - r i}

private lemma mem_natCongruentSet {M : Matrix d d BPlus} {A : ℕ} {y : d → c.S} :
    y ∈ natCongruentSet c M A ↔
      ∃ r : d → ℕ, ∀ i : d, ainfToBPlus c.E ^ A ∣ (M *ᵥ fun k : d ↦ ainfToBPlus (y k)) i - r i :=
  Iff.rfl

/-- Let `ev` evaluate at `X = z ^ N / p ^ 2` with values in `Amax`, and let `V` be a unit over
`S⟦X⟧`. For `e * A ≤ N * δ`, the `y` with `ev V y` congruent to a vector in `ℕ ^ d` modulo `E ^ A`
span a submodule that contains `p ^ (4 * δ) • S ^ d`. -/
private lemma pow_smul_mem_span_of_unit {N : ℕ} (hN : 0 < N) {ev₀ : c.S⟦X⟧ →ₐ[c.S] Amax}
    {ev : c.S⟦X⟧ →ₐ[c.S] BPlus} (h_ev : ∀ G : c.S⟦X⟧, ev G = algebraMap Amax BPlus (ev₀ G))
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (V : (Matrix d d c.S⟦X⟧)ˣ) {A δ : ℕ}
    (h_le : c.e * A ≤ N * δ) (x : d → c.S) :
    p ^ (4 * δ) • x ∈ Submodule.span c.S (natCongruentSet c (V.val.map ev) A) := by
  -- Modulo `E ^ A`, each `p ^ (2 * δ) * ev G` is congruent to an element `s G` of `S`: the tail of
  -- the truncation lies in `p ^ A * Amax` and is fixed by the projection, and `p ^ A` times the
  -- projection of an element of `Amax` lies in `S + E ^ A * S_B`
  -- (`exists_pow_mul_extendedCoord_eq_add`).
  have h_approx (G : c.S⟦X⟧) :
      ∃ s : c.S, ainfToBPlus c.E ^ A ∣ ainfToBPlus s - p ^ (2 * δ) * ev G := by
    obtain ⟨y, hy⟩ := exists_z_pow_eq h_le
    obtain ⟨s, G', hs⟩ := exists_p_pow_mul_ev_eq_add_z_pow_mul hX δ G
    obtain ⟨a, w, -, ha⟩ :=
      c.exists_pow_mul_extendedCoord_eq_add c.E c.exists_E_dvd_xi_sub_p_mul (y * ev₀ G') A
    have h_tail : ainfToBPlus c.z ^ (N * δ) * ev G' = ainfToBPlus a + ainfToBPlus c.E ^ A * w := by
      rw [← extendedCoord_oneIndex_ev hN hX G', ← c.extendToBPlus_mul _ (by simp [pow_mem]), hy]
      simpa [mul_assoc, map_p_pow_mul, h_ev] using ha
    exact ⟨s + a, by simp [hs, h_tail]⟩
  choose s hs using h_approx
  refine Submodule.mem_span.mpr fun L hL ↦ ?_
  simp_rw [natCongruentSet, ← mem_span_singleton, ← Ideal.Quotient.eq] at hs hL
  -- `f` evaluates matrices modulo `E ^ A`, and `g` reduces matrices over `S`.
  let f : Matrix d d (c.S)⟦X⟧ →+* Matrix d d (BPlus ⧸ span {ainfToBPlus c.E ^ A}) :=
    ((Ideal.Quotient.mk (span {ainfToBPlus c.E ^ A})).comp ev.toRingHom).mapMatrix (m := d)
  let g : Matrix d d c.S →+* Matrix d d (BPlus ⧸ span {ainfToBPlus c.E ^ A}) := f.comp C.mapMatrix
  have g_map (F : Matrix d d c.S⟦X⟧) : g (F.map s) = p ^ (2 * δ) • f F := by
    ext i j
    simpa [f, g, C_eq_algebraMap, Subalgebra.algebraMap_def] using hs (F i j)
  -- If `V * M` is congruent to a scalar in `ℕ`, the columns of `M` are among the generators.
  have mem_of_scalar (M : Matrix d d c.S) (r : ℕ) (h_scalar : f V * g M = r) (y : d → c.S) :
      M *ᵥ y ∈ L := by
    have h_cols : Set.range M.col ⊆ (L : Set (d → c.S)) := by
      refine Set.range_subset_iff.mpr fun k ↦ hL ⟨col (r : Matrix d d ℕ) k, fun i ↦ ?_⟩
      simpa [f, g, Matrix.mul_apply, mulVec, dotProduct, Matrix.natCast_apply, apply_ite,
        C_eq_algebraMap, Subalgebra.algebraMap_def] using congrFun₂ h_scalar i k
    exact (range_mulVecLin M).trans_le (L.span_le.mpr h_cols) ⟨y, rfl⟩
  -- `M` and `M'` approximate `p ^ (2 * δ) • V⁻¹` and `p ^ (2 * δ) • V`, so `V * M ≡ p ^ (2 * δ)`
  -- and `V * (p ^ (4 * δ) - M * M') ≡ 0`; `p ^ (4 * δ) • x` is a combination of the columns of
  -- `M` and of `p ^ (4 * δ) - M * M'`.
  let M : Matrix d d c.S := V⁻¹.val.map s
  let M' : Matrix d d c.S := V.val.map s
  have hM : f V * g M = (p ^ (2 * δ) : ℕ) := by
    -- Without `-nsmul_eq_mul` simp loops (maximum recursion depth); the scalar stays as in `g_map`.
    simp [M, g_map, ← f.map_mul, -nsmul_eq_mul, ← nsmul_one]
  have hMM' : f V * g (p ^ (4 * δ) • 1 - M * M') = (0 : ℕ) := by
    simp [M, M', g_map, ← f.map_mul, -nsmul_eq_mul, ← nsmul_one, smul_smul, ← pow_add,
      ← add_mul]
  have h_smul_eq_add : p ^ (4 * δ) • x = (p ^ (4 * δ) • 1 - M * M') *ᵥ x + M *ᵥ M' *ᵥ x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec, sub_add_cancel]
  rw [h_smul_eq_add]
  exact add_mem (mem_of_scalar _ 0 hMM' x) (mem_of_scalar M _ hM _)

/-- One step of the radius lemma. Let `c` be a chart with z = `c.z`, S = `c.S` and
S_B = `c.bicommutant`, and let t ∈ G_p fix Λ and θ(z) (`c.FixesThetaZ t`) with t•z = [ε]z. Let Y
over B⁺ and G over A_inf satisfy t•Y = YG with τ·z dividing every entry of G − 1
(τ = [ε^{1/p}] − 1), fix a row index i, q, n ∈ ℕ and a row W over S_B, and suppose q•Y_i − z^{n+1}·W
is the image of a row over A_inf. Then each entry p^{v+1}·W_j lies in S + z·S_B, where v is the
p-adic valuation of n + 1. -/
private lemma exists_ainfToBPlus_eq_p_pow_mul_sub_z_mul (ht_fixes : c.FixesThetaZ t)
    (ht_z : t • c.z.val = teichmuller p epsTilt * c.z.val)
    {G : Matrix d d Ainf} {Y : Matrix d d BPlus} (hY : t • Y = Y * G.map ainfToBPlus)
    (hG : ∀ i j : d, tau * c.z ∣ (G - 1) i j) {i : d} {n q : ℕ} {A : d → Ainf} {W : d → BPlus}
    (hW : ∀ j : d, W j ∈ c.bicommutant)
    (hA : ∀ j : d, ainfToBPlus (A j) = q • Y i j - ainfToBPlus c.z ^ (n + 1) * W j) (j : d) :
    ∃ s : c.S, ∃ W' ∈ c.bicommutant,
      ainfToBPlus s = p ^ (padicValNat p (n + 1) + 1) * W j - ainfToBPlus c.z * W' := by
  set v : ℕ := padicValNat p (n + 1)
  -- Lifting the exponent for `[ε]`.
  obtain ⟨α, β, hα⟩ :
      ∃ α β : Ainf, tau * c.E * (p ^ v + β * c.z) = α * (teichmuller p epsTilt ^ (n + 1) - 1) :=
    c.exists_tau_mul_E_eq_mul_epsTilt_pow_sub n.succ_ne_zero
  obtain ⟨r, hr⟩ : c.z ∣ c.E - p := c.z_dvd_E_sub_p
  -- Both `G - 1` and `t • W - W` are divisible by `tau * z`.
  obtain ⟨D, hD⟩ : ainfToBPlus (tau * c.z) ∣
      ∑ l : d, W l * ainfToBPlus ((G - 1) l j) - ainfToBPlus (mu + 1) ^ (n + 1) * (t • W j - W j) :=
    (univ.dvd_sum fun l _ ↦ (map_dvd ainfToBPlus (hG l j)).mul_left (W l)).sub
      ((tau_mul_z_dvd_smul_sub ht_fixes (hW j)).mul_left _)
  -- In `A * G - t • A` the terms in `Y` cancel. What is left is `z ^ (n + 1)` times
  -- `([ε] ^ (n + 1) - 1) * W j - tau * z * D`; multiply by `α`, use `hα` and `E = p + z * r`.
  let W'' : BPlus := ainfToBPlus α * D - ainfToBPlus (p ^ v • r + β * c.E) * W j
  have h_lte : ainfToBPlus (tau * c.E * (p ^ v + β * c.z) - p ^ v • tau * (c.E - p : c.S)) =
      ainfToBPlus (α * (teichmuller p epsTilt ^ (n + 1) - 1) - p ^ v • tau * (c.z * r : c.S)) := by
    rw [hα, hr]
  have hY_ij : q • (t • Y) i j = q • (Y * G.map ainfToBPlus) i j := by rw [hY]
  have h_expand : ainfToBPlus (α * (∑ l : d, A l * G l j - t • A j)) =
      ainfToBPlus (tau * c.z ^ (n + 1)) * (p ^ (v + 1) * W j - ainfToBPlus c.z * W'') := by
    linear_combination (norm :=
      (simp [W'', ← smul_algebraMap_eq_algebraMap_smul t (A _), smul_sub, hA, ht_z, mu, mul_sub,
         mul_assoc, Matrix.mul_apply, ← mul_sum, sub_mul, Matrix.one_apply, sub_eq_zero]
       ring) )
      -ainfToBPlus c.z ^ (n + 1) *
          (ainfToBPlus α * hD + W j * h_lte) -
        ainfToBPlus α * hY_ij
  -- Divide by `tau * z ^ (n + 1)` in `Ainf` and apply the `S_B`-linear projection onto `S_B`.
  have h_dvd : ainfToBPlus (tau * c.z ^ (n + 1)) ∣
      ainfToBPlus (c.E ^ 0 * (α * (∑ l : d, A l * G l j - t • A j))) := by
    rw [pow_zero, one_mul]
    exact ⟨_, h_expand⟩
  obtain ⟨x, hx⟩ : tau * c.z ^ (n + 1) ∣ α * (∑ l : d, A l * G l j - t • A j) :=
    tau_mul_z_pow_dvd h_dvd
  have h_quotient : ainfToBPlus x = p ^ (v + 1) * W j - ainfToBPlus c.z * W'' := by
    simpa [hx, ne_zero_of_map c.theta_z_ne_zero] using h_expand
  refine ⟨c.adicBasis.coord c.oneIndex x, _, c.extendedCoord_mem_bicommutant c.oneIndex W'', ?_⟩
  have h_proj : c.extendedCoord c.oneIndex (ainfToBPlus x) =
      c.extendedCoord c.oneIndex (p ^ (v + 1) * W j - ainfToBPlus c.z * W'') := by
    rw [h_quotient]
  simpa [extendToBPlus_ainfToBPlus, map_p_pow_mul, hW, extendedCoord_oneIndex_eq_self,
    extendToBPlus_mul] using h_proj

/-- Let `c` be a chart with z = `c.z`, S = `c.S` and S_B = `c.bicommutant`, and let t ∈ G_p fix Λ
and θ(z) (`c.FixesThetaZ t`) with t•z = [ε]z. Let `ev` : S⟦X⟧ → B⁺ be an S-algebra map with
z^{p^l} = p²·ev(X) and z ∣ ev(X). Let Y, W be matrices over B⁺ and G a matrix over A_inf with
t•Y = YG, with τ·z dividing every entry of G − 1 (τ = [ε^{1/p}] − 1), W over S_B and Y = 1 + z·W.
Then every entry p²·φ^l(W_ij), with φ = `frobEnd`, equals ev(f) for some f ∈ S⟦X⟧. -/
private lemma exists_ev_eq_frobEnd_pow (ht_fixes : c.FixesThetaZ t)
    (ht_z : t • c.z.val = teichmuller p epsTilt * c.z.val) {l : ℕ}
    {ev : c.S⟦X⟧ →ₐ[c.S] BPlus} (hX : ainfToBPlus c.z ^ p ^ l = p ^ 2 * ev X)
    (hz : ainfToBPlus c.z ∣ ev X) {G : Matrix d d Ainf} {Y W : Matrix d d BPlus}
    (hY : t • Y = Y * G.map ainfToBPlus) (hG : ∀ i j : d, tau * c.z ∣ (G - 1) i j)
    (hW : ∀ i j : d, W i j ∈ c.bicommutant) (hYW : Y = 1 + ainfToBPlus c.z • W) (i j : d) :
    ∃ f : c.S⟦X⟧, ev f = p ^ 2 * (frobEnd ^ l) (W i j) := by
  -- Successive approximation in powers of `ev X`, for which `BPlus` is separated as `z ∣ ev X`.
  let : IsHausdorff (span {ev X}) BPlus := by
    refine ⟨fun x hx ↦ c.eq_zero_of_z_pow_dvd fun n ↦ ?_⟩
    grw [hz, smodEq_span_pow_iff_dvd.mp (hx n), sub_zero]
  -- The family: `p ^ (n - v_p n! + 2) * φ ^ l (W' j)` for the rows `W'` over `S_B` such that
  -- `q • Y i - z ^ (n + 1) * W'` is a row over `Ainf`; row `i` of `W` is one, with `n = 0`.
  let Row : Type :=
    {x : ℕ × (d → BPlus) //
      (∀ j : d, x.snd j ∈ c.bicommutant) ∧
      ∃ q : ℕ, ∃ A : d → Ainf, ∀ j : d,
        ainfToBPlus (A j) = q • Y i j - ainfToBPlus c.z ^ (x.fst + 1) * x.snd j}
  let g (x : Row) : BPlus :=
    p ^ (x.val.fst - padicValNat p x.val.fst ! + 2) * (frobEnd ^ l) (x.val.snd j)
  have h_start :
      ∀ k : d, ainfToBPlus (row 1 i k) = 1 • Y i k - ainfToBPlus c.z ^ (0 + 1) * W i k := by
    simp [hYW, apply_ite]
  have h_ev_smul :
      ∀ F : c.S⟦X⟧, ev.toAddMonoidHom ((X : c.S⟦X⟧) • F) = ev X • ev.toAddMonoidHom F := by
    simp
  suffices step : ∀ x : Row, ∃ (f : c.S⟦X⟧) (x' : Row), g x = ev f + ev X * g x' by
    simpa [g] using mem_range_of_approx (π := (X : c.S⟦X⟧)) (π' := ev X) ev.toAddMonoidHom
      h_ev_smul g step ⟨(0, W i), hW i, 1, row 1 i, h_start⟩
  -- Each member is a value of `ev` plus `ev X` times a member with `n + 1` in place of `n`.
  rintro ⟨⟨n, W_row⟩, hW_row, q, A, hA⟩
  choose s W' hW' hs using exists_ainfToBPlus_eq_p_pow_mul_sub_z_mul ht_fixes ht_z hY hG hW_row hA
  set v : ℕ := padicValNat p (n + 1)
  let a : ℕ := n + 1 - padicValNat p (n + 1)!
  -- The exponents match because `v_p (n + 1)! = v + v_p n! ≤ n + 1`.
  have h_exp : n - padicValNat p n ! + 2 = a + v + 1 := sub_padicValNat_factorial_add_two_eq n
  refine ⟨C (p ^ a * (c.φ ^ l) (s j)), ⟨(n + 1, W'), hW', p ^ (v + 1) * q,
    p ^ (v + 1) • A + fun j ↦ c.z.val ^ (n + 1) * s j, fun j ↦ ?_⟩, ?_⟩
  · -- The new row is `p ^ (v + 1) • A + z ^ (n + 1) * s`, and `p ^ (v + 1) * W_row - s = z * W'`.
    suffices h_ring :
        (p : BPlus) ^ (v + 1) * ((q : BPlus) * Y i j - ainfToBPlus c.z ^ (n + 1) * W_row j) +
            ainfToBPlus c.z ^ (n + 1) * ((p : BPlus) ^ (v + 1) * W_row j - ainfToBPlus c.z * W' j) =
          (p : BPlus) ^ (v + 1) * q * Y i j - ainfToBPlus c.z ^ (n + 1 + 1) * W' j by
      simpa [hA, hs] using h_ring
    ring
  · -- Apply `φ ^ l` to `hs j`; the factor `p ^ 2` turns `ev X` into `φ ^ l z`.
    suffices h_ring :
        (p : BPlus) ^ (a + v + 1) * (frobEnd ^ l) (W_row j) =
          (p : BPlus) ^ a *
              ((p : BPlus) ^ (v + 1) * (frobEnd ^ l) (W_row j) -
                (p : BPlus) ^ 2 * ev X * (frobEnd ^ l) (W' j)) +
            ev X * ((p : BPlus) ^ (n + 1 - padicValNat p (n + 1)! + 2) * (frobEnd ^ l) (W' j)) by
      simpa [g, h_exp, ← frobEnd_pow_ainfToBPlus, hX, hs, C_eq_algebraMap,
        Subalgebra.algebraMap_def] using h_ring
    ring

/-- For `3 * e ≤ p ^ l` there is an `S`-algebra map `ev₀ : S⟦X⟧ → Amax` with
`z ^ (p ^ l) = p ^ 2 * ev₀ X` in `BPlus`: it evaluates at `X = p * T`, where
`z ^ (p ^ l) = p ^ 3 * T` with `T` in the `p`-adically complete ring `Amax`. -/
private lemma exists_algHom_z_pow_eq_p_pow_two_mul {l : ℕ} (hl : 3 * c.e ≤ p ^ l) :
    ∃ ev₀ : c.S⟦X⟧ →ₐ[c.S] Amax,
      ainfToBPlus c.z ^ p ^ l = p ^ 2 * algebraMap Amax BPlus (ev₀ X) := by
  obtain ⟨T, hT⟩ := exists_z_pow_eq ((mul_comm c.e 3).trans_le hl)
  obtain ⟨ev₀, h₀⟩ : ∃ ev₀ : c.S⟦X⟧ →ₐ[c.S] Amax, ev₀ X = p * T :=
    exists_algHom_X_eq c.S (mem_span_singleton.mpr (dvd_mul_right (p : Amax) T))
  exact ⟨ev₀, by simp [h₀, hT, pow_succ, mul_assoc]⟩

/-- Let `Z` be a matrix over `S_B` with `Z' * Z = E ^ h`. Then there are a matrix `B` over `BPlus`
whose entries are fixed by every `g` that fixes the constants Λ, and a matrix `W` over `S_B`, with
`B * Z = 1 + z • W`. -/
private lemma exists_mul_eq_one_add_z_smul {Z Z' : Matrix d d BPlus} {h : ℕ}
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hZ' : Z' * Z = c.E ^ h • 1) :
    ∃ B W : Matrix d d BPlus,
      (∀ g : Gp p, FixesLambda c.f g → ∀ i j : d, g • B i j = B i j) ∧
      (∀ i j : d, W i j ∈ c.bicommutant) ∧
      B * Z = 1 + ainfToBPlus c.z • W := by
  obtain ⟨u, hu, hup⟩ := c.exists_bicommutant_mul_p_eq_one
  obtain ⟨q, hq⟩ : c.z ∣ c.E ^ h - p ^ h := c.z_dvd_E_sub_p.trans (sub_dvd_pow_sub_pow _ _ h)
  have hu_fix (g : Gp p) : g • u = u := by
    simpa [mul_assoc, mul_eq_one_symm hup] using congrArg (g • · * u) hup
  -- `B` holds the constant terms of the `S_B`-components of `p⁻¹ ^ h Z'`.
  choose m w y hy h_dec using fun i j ↦
    (c.eventually_exists_pow_mul_eq_add_z_mul
      (c.extendedCoord_mem_bicommutant c.oneIndex (u ^ h * Z' i j))).exists
  let B : Matrix d d BPlus := of fun i j ↦ u ^ m i j * ainfToBPlus (algebraMap _ _ (w i j))
  let W : Matrix d d BPlus := (u ^ h * ainfToBPlus q) • 1 - (of fun i j ↦ u ^ m i j * y i j) * Z
  have hW_mem (i j : d) : W i j ∈ c.bicommutant := by
    simp (maxDischargeDepth := 5) [W, Matrix.mul_apply, sub_mem, _root_.sum_mem, mul_mem,
      hu, hy, hZ, Matrix.one_apply, ite_mem, pow_mem]
  refine ⟨B, W, fun g hg i j ↦ ?_, hW_mem, ?_⟩
  · simp [B, hg, hu_fix]
  · -- Project `Z' Z = E ^ h` to `S_B`, multiply by `u ^ h`, and insert `hq` and `h_dec`.
    ext i j
    have h_proj :
        u ^ h * (c.extendedCoord c.oneIndex ((Z' * Z) i j) +
            ainfToBPlus (c.E ^ h - p ^ h : c.S) * row 1 i j) =
          u ^ h * (c.extendedCoord c.oneIndex ((c.E ^ h • (1 : Matrix d d BPlus)) i j) +
            ainfToBPlus (c.z * q : c.S) * row 1 i j) :=
      by rw [hZ', hq]
    linear_combination (norm :=
      (simp [B, W, Matrix.mul_apply, ← sub_eq_of_eq_add (h_dec _ _), mul_sub, mul_add, ← mul_assoc,
         ← mul_pow, hup, mul_sum, hu, hZ, mul_comm (Z' _ _), smul_def (A := BPlus),
         mul_right_comm _ (Z _ _), pow_mem, extendToBPlus_mul, sub_mul, Matrix.one_apply,
       Subalgebra.algebraMap_def, ite_mem, extendedCoord_oneIndex_eq_self, sub_eq_zero]
       split
       · ring_nf
       · ring_nf) )
      h_proj

include hΛ

/-- Radius lemma. Let t fix Λ, tz = [ε]z, Z'Z = E^h, Z over S_B, tZ = ZG with G over A_inf, 3e ≤
p^l. Then φ^lZ = φ^l(E)^b·CV, V ∈ GL_d(A), C fixed by the fixer of Λ; if eA ≤ p^lδ, the y ∈
S^d with Vy ∈ ℕ^d + E^A(B^+)^d span p^{4δ}S^d at least.

Known result: Dwork's trick: integral crystalline comparison with a uniform denominator. -/
lemma radius_lemma (ht : t • c.z = teichmuller p epsTilt * c.z.val) {Z Z' : Matrix d d BPlus} {h}
  (hZ : ∀ i j, Z i j ∈ c.bicommutant) (e : Z' * Z = c.E ^ h • 1) {G} (hG : t • Z =
  Z * Matrix.map G ainfToBPlus) {l} (hl : 3 * c.e ≤ p ^ l) b : ∃ (V : (Matrix d d Amax)ˣ) (C :
  Matrix d d _), (∀ g : Gp p, FixesLambda c.f g → g • C = C) ∧ Z.map frobEnd^[l] =
  (c.frobE l).val ^ b • (C * V.val.map (algebraMap ..)) ∧ ∀ A δ, c.e * A ≤ p ^ l * δ → ∀ x : d
  → c.S, p ^ (4 * δ) • x ∈ Submodule.span c.S {y | ∃ r : d → ℕ, ∀ i,
      ainfToBPlus c.E ^ A ∣ (V.val.map
  (algebraMap _ BPlus) *ᵥ fun i ↦ ainfToBPlus (y i)) i - r i} := by
  -- Correct `Z` by a matrix `B` of constants so that `B Z ≡ 1` modulo `z`. By
  -- `exists_ev_eq_frobEnd_pow`, `φ ^ l (B Z)` is the value at `X = φ ^ l (z) / p ^ 2` of a unit
  -- `1 + X F` over `S⟦X⟧`; likewise `φ ^ l (E)` is `p` times the value of a unit `ε`.
  -- Write `1 + X F = ε ^ b V` and take `C = (p ^ b φ ^ l (B))⁻¹`.
  obtain ⟨ev₀, h₀⟩ := exists_algHom_z_pow_eq_p_pow_two_mul hl
  let ev : c.S⟦X⟧ →ₐ[c.S] BPlus := (algHom _ _ BPlus).comp ev₀
  have hX : ainfToBPlus c.z ^ p ^ l = p ^ 2 * ev X := by simpa [ev, algHom] using h₀
  have hz : ainfToBPlus c.z ∣ ev X := by
    simpa [hX, (isUnit_p.pow 2).dvd_mul_left] using
      dvd_pow_self (ainfToBPlus c.z) (NeZero.ne (p ^ l))
  obtain ⟨r, hr⟩ := c.z_dvd_E_sub_p
  obtain ⟨B, W, hB_fix, hW_mem, hW⟩ := exists_mul_eq_one_add_z_smul hZ e
  have hBZ : t • (B * Z) = B * Z * G.map ainfToBPlus := by
    rw [Matrix.mul_assoc, ← hG]
    ext i j
    simp [Matrix.mul_apply, smul_sum, smul_mul', hB_fix t hΛ.left]
  -- `E ^ h (G - 1) = Z' (t Z - Z)` is divisible by `tau * z`, hence so is `G - 1`.
  have hG_one (i j : d) : tau * c.z ∣ (G - 1) i j := by
    have h_dvd : ainfToBPlus (tau * c.z) ∣ (Z' * (t • Z - Z)) i j :=
      dvd_sum fun k _ ↦ (tau_mul_z_dvd_smul_sub hΛ (hZ k j)).mul_left _
    rw [← pow_one c.z.val]
    refine tau_mul_z_pow_dvd (h := h) ?_
    -- The entries of `Z' * (t • Z - Z)` are those of `ainfToBPlus (E ^ h * (G - 1))`.
    simpa [mul_sub, ← mul_assoc, e, hG, smul_def (A := BPlus), apply_ite, Matrix.one_apply,
      Subalgebra.algebraMap_def] using h_dvd
  choose F hF using fun i j ↦ exists_ev_eq_frobEnd_pow hΛ ht hX hz hBZ hG_one hW_mem hW i j
  obtain ⟨V', hV'⟩ : IsUnit (1 + (X : c.S⟦X⟧) • of F) := by
    simp [isUnit_iff_isUnit_det, det_one_add_smul X, isUnit_iff_constantCoeff]
  obtain ⟨ε, hε⟩ : IsUnit (1 + X * C (p * (c.φ ^ l) r)) := by simp [isUnit_iff_constantCoeff]
  -- Apply `φ ^ l` to `hW`: `φ ^ l (z) • φ ^ l (W) = ev X • ev F` by `hX` and `hF`.
  have hBZ_frob : B.map (frobEnd ^ l) * Z.map (frobEnd ^ l) = ev.mapMatrix V' := by
    rw [← Matrix.map_mul]
    ext i j
    simp [hW, hV', hX, hF, Matrix.one_apply, mul_assoc, mul_left_comm,
]
  -- Apply `φ ^ l` to `E = p + z * r`.
  have h_pa : ainfToBPlus (c.frobE l) = p * ev ε := by
    simp [frobE, hε, hX, eq_add_of_sub_eq' hr, ← frobEnd_pow_ainfToBPlus, C_eq_algebraMap,
      Subalgebra.algebraMap_def, mul_add, pow_two, mul_assoc, mul_left_comm]
  have h_unit : IsUnit (B.map (frobEnd ^ l) * Z.map (frobEnd ^ l)) := by
    rw [hBZ_frob]
    exact V'.isUnit.map _
  obtain ⟨D, hD_eq⟩ : IsUnit ((isUnit_p.pow b).unit • B.map (frobEnd ^ l)) :=
    (isUnit_of_mul_isUnit_left h_unit).smul _
  obtain ⟨V, rfl⟩ : ∃ V : (Matrix d d c.S⟦X⟧)ˣ, ε ^ b • V = V' := MulAction.surjective _ V'
  refine ⟨V.map ev₀.mapMatrix.toMonoidHom, ↑D⁻¹, fun g hg ↦ ?_, ?_, fun A δ hA x ↦ ?_⟩
  · -- `g` fixes `D`, hence `D⁻¹`: it fixes the entries of `B` and commutes with `φ`
    suffices h_map_D :
        D.map (MulSemiringAction.toRingHom (Gp p) BPlus g).mapMatrix.toMonoidHom = D from
      congrArg (fun U ↦ (U⁻¹).val) h_map_D
    ext
    simp [hD_eq, hB_fix g hg, RingHom.coe_pow, Commute.iterate_right (smul_frobEnd g) l _]
  · -- multiply by `D = p ^ b φ ^ l (B)`, use `hBZ_frob`; `h_pa` accounts for `(p * ev ε) ^ b`
    rw [← mul_smul_comm, D.eq_inv_mul_iff_mul_eq, hD_eq, smul_mul_assoc, ← RingHom.coe_pow,
      hBZ_frob]
    ext
    simp [h_pa, ev, algHom, mul_pow, mul_assoc, smul_def (A := BPlus), Units.smul_def]
  · exact pow_smul_mem_span_of_unit (NeZero.pos _) (fun _ ↦ rfl) hX V hA x

end Lift.Chart

open TensorProduct Matrix Module Submodule MulSemiringAction Function algebraMap MonoidAlgebra
  Finset LinearMap Algebra Lift nsmulRange NeZero ContinuousMap Set Metric IsLocalRing PadicInt
  WittVector

/-- For toGp : Γ → Gp p (from OverGp) with open image and h ≥ 0, some a in A, invertible in B,
serves every crystalline Z_p-lattice T with jumps in [0, h]: a⊗T lies in the A-span of (A⊗T)^Γ, and
UU' = a for matrices over A, U with Γ-invariant columns.

Known result: Dwork's trick: integral crystalline comparison with a uniform denominator. -/
lemma Lift.uniform_period_bound {p} [ThePrime p] Γ [Group Γ] [OverGp Γ p] h : ∃ a : Amax, IsUnit
  (a : Bcris) ∧ ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (e : Basis ι ℤ_[p] T)
  {ρ}, IsCrystallineUpTo h ρ → (∀ t, a ⊗ₜ t ∈ span Amax (fixedPeriods ρ _ ⊤)) ∧ ∃ U U', U * U' =
  a • 1 ∧ ∀ g : Γ, ((ρ g).toMatrix e e).map ((↑) : _ → Amax) * U.map (toGp g • ·) =
  U := let ⟨k, hf, _⟩ := exists_kummer_chart Γ
  let m := (.ofAdd (p.clog (3 * k.e)), 1)
  let α := (algebraMap ..).comp (toRingHom FrobGal _ m)
  ⟨α (k.E * tau) ^ h, by simpa using! (isUnit_smul_of_dvd_mu m k.associated_E_mul_tau_mu.dvd).pow h,
    fun e ρ ⟨c, J⟩ ↦ (iff_and_self.2 fun H t ↦ let b := e.baseChange _
    let ⟨y, M, eV, H⟩ := (reindex_equiv (toLinAlgEquiv b).symm).2.1.1 H
    Eq.subst (by simpa [toLinAlgEquiv_apply, smul_tmul'] using
      congr(toLinAlgEquiv b $eV (1 ⊗ₜ t))) (sum_smul_mem _ _ fun _ _ ↦ subset_span
      (b.equivFun.injective <| (equivFun_tensorAction ..).trans congr(col $(H ·) _)))).1 (by
  choose M H _ U hU eU using by simpa using k.chart_isChartOf.exists_isPeriodMatrix 0 _ c e (J _)
  choose Q L Z _ _ hL hZ _ e' _ _ hG using hU.exists_frame
  choose V C hC eV _ using k.radius_lemma (hf _) (by simpa using
    (k.exists_smul_z 1).choose_spec) hZ e' (hG _ (hf _)) (p.le_pow_clog Fact.out _) 0
  exact let s m := (toRingHom _ _ m).mapMatrix
    let i := RingHom.mapMatrix (algebraMap Amax BPlus)
    let q := (k.E.val ^ h • Q).map α
    have E : i q = s m (U * Z) := Matrix.ext (by
      simp [*, i, s, q, @Algebra.smul_def _ BPlus]
      tauto)
    ⟨q * V.inv, V * _, by simpa [q, mul_assoc, Matrix.map_smul', mul_pow, mul_smul] using
      congr(_ • Matrix.map $hL α), fun g ↦ Matrix.map_injective injective_Amax_BPlus (by
      simpa [map_mul, ← (Matrix.ext fun _ _ ↦ smul_algebraMap_eq_algebraMap_smul (toGp g) (_ :
        Amax) : s _ (i _) = i (.map _ (toGp g • ·))), E, mul_assoc, ← map_mul i, show s (1, _) C =
        C from hC _ (hf g).1, s, m, comp_def, smul_smul, show s m Z =
        C * i V by simpa [← ext_iff, FrobGal.smul_def] using! eV] using! congr(s m
        ($((Matrix.map_injective injective_BPlus_Bcris (by simpa [← eU, comp_def] using! H g) :
      (repMatrix ρ e g).map (↑) * s (1, _) U = U))) * C) : i _ = i _)⟩)⟩


attribute [-simp] map_eq_zero

attribute [-instance] LieRinehartAlgebra.toIsScalarTower

variable {p} [ThePrime p] {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {ι : I → Type} [∀ η, Finite (ι η)] (w : Δ →* ℤ_[p][G])
  (σ : PadicRep G p) {R : PadicRep G p}

/-- For a matrix representation σ: G→GL_m(QBar_p), the Z_p-algebra homomorphism from the group
ring Z_p[G] to m×m matrices over QBar_p extending σ. -/
noncomputable abbrev groupRingHom := lift ℤ_[p] _ _ ((Units.coeHom _).comp σ.rep)

/-- For a multiplicative map w: Δ→Z_p[G] and a matrix representation σ of G over QBar_p, the matrix
representation of Δ sending g to σ(w(g)), σ extended linearly. -/
noncomputable abbrev viaGroupRing := matrixRep ((groupRingHom σ).toMonoidHom.comp w).toHomUnits

variable (Δ) in
/-- For finitely many continuous representations τ_s of a compact group G over QBar_p, there is a
finite free Z_p-algebra T, a quotient of Z_p[G], through which all τ_s factor by jointly
injective algebra maps. -/
lemma exists_finite_groupRing_quotient [Finite κ] {τ : κ → PadicRep G p} (hτ : ∀ s, Continuous
  (τ s).rep) : ∃ (T : AlgCat ℤ_[p]) (q : _ →ₐ[ℤ_[p]] T) (u : ∀ _, T →ₐ[ℤ_[p]] _), Free ℤ_[p] T ∧
  Module.Finite ℤ_[p] T ∧ (⇑q).Surjective ∧ (∀ s y, u s (q y) = groupRingHom (τ s) y) ∧ (∀ y,
  q y = 0 ↔ ∀ s, groupRingHom (τ s) y = 0) ∧ ∀ {h w}, (∀ s, IsCrystallineUpTo (Γ := Δ) h
  (viaGroupRing w (τ s))) → IsCrystallineUpTo h (actionRep ℤ_[p] T (q.toMonoidHom.comp w)) := by
  let Φ := AlgHom.pi (groupRingHom <| τ ·)
  choose O ν P h using (hτ · |> eventually_exists_isLatticeIn |>.exists)
  have := Finite.of_fg ((fg_pi fun s ↦ fg_range (mulLeftRight _ ((P s).val, (P s).inv) ∘ₗ
    (O s).val.val.toLinearMap.mapMatrix)).of_le (S := Φ.range.toSubmodule) fun _ ⟨y, e⟩ s _ ↦
    ⟨y.lift _ _ _ (ν s), by simp [← e, Φ, lift_apply, Finsupp.sum, ← by simpa using h, mul_assoc]⟩)
  have := IsTorsionFree.trans_faithfulSMul ℤ_[p] (PadicAlgCl p)
  let u s := (Pi.evalAlgHom _ _ s).comp Φ.range.val
  let f (s : Σ s, (τ s).Index) := applyVec (u s.1).toLinearMap (Pi.single s.2 1)
  have I t (h : ∀ s, f s t = 0) : t = 0 := by ext s i l; simpa [f] using! congrFun (h ⟨s, l⟩) i
  refine ⟨.of .., _, u, inferInstance, ‹_›, Φ.rangeRestrict_surjective, ?_, ?_, fun C ↦
    ⟨.of_jointly_injective le_top (C ·.1 |>.1) _ ?_ I, fun γ _ h ↦ (exists_jump_of_linearIndependent
    (fun _ ↦ (C _).1.isPotCrys) _ (asSemilinear f) ?_ (linearIndependent_emb_coords f (finBasis ..)
    I) (ext_id _ γ _ ▸ h)).elim (C ·.1.1 |>.2 _ _)⟩⟩ <;> simp [f, u, Φ,
    asSemilinear, -mulVec_single, Subtype.ext_iff, funext_iff]

private lemma linearIndependent_fixedPeriods {c : Chart} (hc : c.IsChartOf (OverGp.toGp (Γ := Δ)))
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bcris (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bcris (algebraMap (WittFq c.f) Ainf a))
    {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Flat ℤ_[p] T]
    {ρ : Representation ℤ_[p] Δ T} {n : Type} [Finite n] {y : n → Amax ⊗[ℤ_[p]] T}
    (hy : ∀ i, y i ∈ fixedPeriods ρ Amax ⊤) (hindep : LinearIndependent (WittFq c.f) y) :
    LinearIndependent Amax y := by
  suffices hB : LinearIndependent Bcris (periodTensorMap Amax Bcris LinearMap.id ∘ y) by
    have hinj : Function.Injective fun r : Amax ↦ r • (1 : Bcris) := by
      simpa [Algebra.smul_def] using! injective_BPlus_Bcris.comp injective_Amax_BPlus
    exact .of_comp (periodTensorMap Amax Bcris .id) (hB.restrict_scalars hinj)
  have hfix (i : n) : (periodTensorMap Amax Bcris LinearMap.id ∘ y) i ∈
      fixedPeriods ρ Bcris ⊤ := fixedPeriods.map (by simp) (hy i)
  let φ : (n →₀ Bcris) →ₗ[Bcris] Bcris ⊗[ℤ_[p]] T :=
    Finsupp.linearCombination Bcris (periodTensorMap Amax Bcris .id ∘ y)
  have hsat : ∀ b ≠ (0 : Bcris), ∀ v : n →₀ Bcris, b • v ∈ ker φ → v ∈ ker φ := by
    simp +contextual
  change Function.Injective φ
  refine ker_eq_bot.mp (bot_unique
    (le_of_fixed_mem_of_saturated (Γ := Δ) le_top hsat (fun a ha g ↦ ?_) fun a ha hinv ↦ ?_))
  · change toGp g • a ∈ ker φ
    erw [mem_ker, ← eventually_tensorAction_eq hfix a g, mem_ker.mp ha, map_zero]
  have hcoef (t : n) : ∃ (m : ℕ) (b : WittFq c.f),
      p ^ m * a t = algebraMap Amax Bcris (algebraMap (WittFq c.f) Amax b) := by
    have hfixed (g : Δ) : (1 : Bcris) * toGp g • a t = toGp g • (1 : Bcris) * a t := by
      simpa using DFunLike.congr_fun (hinv g) t
    simpa [halg] using exists_witt_coeff_of_isChartOf hc one_ne_zero hfixed
  choose m b hb using hcoef
  let := Fintype.ofFinite n
  have hrel : ∑ t : n, (p ^ (univ.sup m - m t) • b t) • y t = 0 := by
    have himage : periodTensorMap Amax Bcris .id
        (∑ t : n, (p ^ (univ.sup m - m t) • b t) • y t) = p ^ univ.sup m • φ a := by
      simp [φ, ← algebraMap_smul (R := Amax) Bcris, ← hb, le_sup, smul_sum,
        ← algebraMap_smul (R := WittFq c.f) Amax, ← smul_assoc, ← pow_add, Finsupp.sum_fintype,
        ← mul_assoc, Finsupp.linearCombination]
    exact periodTensorMap_injective (by rw [himage, mem_ker.mp ha, smul_zero, map_zero])
  have hbzero (t : n) : b t = 0 := by
    simpa [p_ne_zero] using Fintype.linearIndependent_iff.mp hindep _ hrel t
  ext t
  have hp : (p : Bcris) ≠ 0 := (NeZero.of_faithfulSMul ℚ_[p] Bcris p).out
  simpa [hp, hbzero] using hb t

private lemma finiteFree_fixedPeriods {c : Chart} (hc : c.IsChartOf (OverGp.toGp (Γ := Δ)))
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bcris (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bcris (algebraMap (WittFq c.f) Ainf a))
    {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    {ρ : Representation ℤ_[p] Δ T} {D : Submodule (WittFq c.f) (Amax ⊗[ℤ_[p]] T)}
    (hD : ∀ x ∈ D, x ∈ fixedPeriods ρ Amax ⊤) :
    Function.Injective (D.subtype.liftBaseChange Amax) ∧
      Free (WittFq c.f) D ∧ Module.Finite (WittFq c.f) D := by
  let Λ := WittFq c.f
  have : HasUniqueDiv (Amax ⊗[ℤ_[p]] T) := .of_isTorsionFree Amax _
  have independent {n : Type} [Finite n] {y : n → D} (hy : LinearIndependent Λ y) :
      LinearIndependent Amax fun i ↦ (y i).val :=
    linearIndependent_fixedPeriods hc halg (fun i ↦ hD _ (y i).property)
      (hy.map' D.subtype D.ker_subtype)
  have separated : IsHausdorff (Ideal.span {(p : Λ)}) D :=
    isHausdorff_of_injective_pi _ ((finBasis Amax _).equivFun.toLinearMap.restrictScalars Λ ∘ₗ
        D.subtype)
      ((finBasis Amax _).equivFun.injective.comp D.injective_subtype)
  have rankBound : Module.rank Λ D ≤ finrank Amax (Amax ⊗[ℤ_[p]] T) :=
    rank_le fun _ hi ↦ by simpa using (independent hi).fintype_card_le_finrank
  have : (Ideal.span {(p : Λ)}).IsMaximal :=
    (isMaximal_iff Λ).2 (irreducible p).maximalIdeal_eq.symm
  obtain ⟨hfree, hfinite⟩ : Free Λ D ∧ Module.Finite Λ D :=
    free_finite_of_rank_le span_insert_zero.symm separated (by simp [ne, Nat.cast_smul_eq_nsmul Λ])
      _ rankBound (by simp)
  refine ⟨injective_of_linearIndependent ((finBasis ..).baseChange Amax).span_eq ?_, hfree, hfinite⟩
  simpa [Function.comp_def] using independent (finBasis ..).linearIndependent

/-- Limits of crystalline representations. G compact, toGp : Δ → Gp p (from OverGp) of open image,
w: Δ → Z_p[G] multiplicative, R continuous with `IsTraceNondeg`; X finite families of continuous
representations, crystalline along w with jumps in [0, h]. If ‖tr R‖ ≤ ε on the kernel in Z_p[G] of
some family, for each ε > 0, then R∘w is crystalline.

Known result: Limits of crystalline representations with bounded weights are crystalline. -/
lemma isCrystalline_of_trace_limit {h} (hR : Continuous R.rep) (hn : IsTraceNondeg R.rep) {X : ∀ η,
  ι η → _} (hc : ∀ η x, IsCrystallineUpTo h (viaGroupRing w (X η x))) (hX : ∀ η x, Continuous (X η
  x).rep) (H : ∀ ε > 0, ∃ η, ∀ y, (∀ x, groupRingHom (X η x) y = 0) → ‖(groupRingHom R y).trace‖ ≤
  ε) : IsCrystalline (viaGroupRing w R) := by
  obtain ⟨⟨κ, hf, -⟩, ⟨T, q, u, _, _, hs, hu, hi, -⟩, _, e, h₀, E⟩ := exists_kummer_chart Δ,
    exists_finite_groupRing_quotient Δ
    fun _ : Unit ↦ hR, HasUniqueDiv.of_isTorsionFree.{0, 0} Amax, uniform_period_bound Δ h
  let A := Amax; let Λ := WittFq κ.f; let := Algebra.compHom A (ofId Λ Ainf).toRingHom
  let D {T : AlgCat ℤ_[p]} (q : _ →ₐ[ℤ_[p]] T) : Submodule Λ _ := ⟨⟨⟨fixedPeriods (actionRep ℤ_[p] T
    (q.toMonoidHom.comp w)) A ⊤, by simp +contextual [fixedPeriods]⟩, by tauto⟩,
    fun c _ h g ↦ by erw [← algebraMap_smul A, mem_ofPred, tensorAction_smul, h,
    smul_algebraMap_eq_algebraMap_smul (A := Ainf), (hf _).1]; rfl⟩
  have := (isMaximal_iff Λ).2 (irreducible p).maximalIdeal_eq.symm
  have hΛ {T : AlgCat _} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] q :
      (⇑(liftBaseChange A (@D T q).subtype)).Injective ∧ Free Λ (D q) ∧ Module.Finite Λ (D q) :=
    finiteFree_fixedPeriods κ.chart_isChartOf (by intro a; rfl) (fun _ hx ↦ hx)
  obtain ⟨⟨c⟩, F, -, ⟨⟩⟩ := Amax.nonempty_adicBasis Λ rfl, (finBasis ℤ_[p] T).equivFun, hΛ q
  -- traces define the `p`-adic topology on `T`, by compactness
  choose ε K x H using fun k ↦ (nhds_basis_closedBall.mem_iff.1 ((ContinuousMap.curry ⟨_, ((u () ∘ₗ
    F.symm.toLinearMap).continuous_on_pi.fst'.mul (Units.continuous_val.comp hR.snd')).matrix_trace⟩
    ).continuous_toFun.isClosedMap.eventually_nhds_fiber 0 ((F.surjective.comp hs).forall.2 fun z
    n ↦
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_maximalIdeal_pow _ k).mem_nhds (by simp [(hi z).2
    fun _ ↦ hn _ (sum_mem (by simp [smul_of_tower_mem, mem_span_of_mem]) |> (lift_apply ..).substr)
    (by simpa [hu] using congr($n ·))])))).imp (H · |> ·.symm.imp_right)
  choose _ π _ _ _ S _ J Y using (exists_finite_groupRing_quotient Δ fun s : Σ l : Set.Iic ·,
    ι (x l.val) ↦ hX _ s.2)
  let Q := q.toLinearMap.baseChange A; let Q' k := (π k).toLinearMap.baseChange A
  choose n b y he using fun k ↦ mem_span_set'.1 ((span_preimage_eq (f := Q' k) (D _).nonempty fun _
    _ ↦ lTensor_surjective _ (S k) _).ge (x := e ⊗ₜ 1) ((E (finBasis ..) (Y k (hc _ ·.2))).1 _))
  have hker {k v} (h : Q' k v = 0) : Q v ∈ nsmulRange (p ^ k) _ ∧ ∀ i ≤ k, Q' i v = 0 := by
    obtain ⟨v, rfl⟩ := (lTensor_exact _ (exact_subtype_ker_map _) (S k) _).1 h
    exact v.inductionOn (fun a ⟨z, m⟩ ↦ have := by simpa [J, Sigma.forall] using m
      ⟨nsmulRange.map_mem (TensorProduct.mk _ _ _ a) ((Basis.ofEquivFun F).sum_equivFun (q z) ▸
        mem_span_pow_smul_top_iff.1 (sum_mem
        fun i _ ↦ smul_mem_smul (@maximalIdeal_eq_span_p p _ ▸ K k (by simpa [hu,
        norm_le_of_nonempty, this] using (H k <| z * .single · 1)) _ rfl i ⟨⟩) ⟨⟩)), fun l e ↦ by
        simp [Q', (J l z).2 fun s ↦ this _ (s.1.property.trans e) _]⟩) (by
            simp +contextual [add_mem])
  have hP {k v} : Q' k v ∈ D (π k) ↔ _ := forall_congr' fun g ↦ (tensorAction_periodTensorMap
    (g := mulLeft ℤ_[p] (w g)) (by simp) ..).congr_left.trans sub_mem_ker_iff.symm
  have P {M i j} := @isAdicComplete_of_free A M _ i j (.span {↑p}) _
  simp_rw [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff, SModEq.sub_mem,
    mem_span_pow_smul_top_iff] at P
  choose z hz using fun s ↦ P.2 (fun k ↦ Q (∑ i, c.coord s (b k i) • y k i)) @fun k m e ↦
    let v m e := ∑ i, b m i ⊗ₜ[Λ] (⟨_, hP.2 (hP.1 (y m i).property · |> hker |>.2 k e)⟩ : D _)
    Q.map_sub .. ▸ (hker (by simpa [v] using congr((lift (lsmul .. ∘ₗ c.coord s)
      $(@(hΛ _).1 (v _ .refl) (v _ e) (by simpa [v, ← he m] using congr(Q' k $(he k))))).val))).1
  lift z to c.Index → D q using fun s g ↦ (eqLocus_eq_ker_sub _ id).ge (P.1 _ fun k ↦ by
    have admissible : Q' k (∑ i, c.coord s (b k i) • (y k i).val) ∈ D (π k) := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [LinearMap.map_smul_of_tower]
      exact (D (π k)).smul_mem _ (y k i).property
    erw [sub_zero, ← sub_sub_cancel (Q _) (z s), map_sub, LinearMap.sub_apply,
      tensorAction_periodTensorMap (R := ℤ_[p]), ← map_sub] <;>
      first
      | exact sub_mem (hker (hP.1 admissible g)).1 (nsmulRange.map_mem _ (hz ..))
      | simp)
  choose G N using fun k ↦ Filter.eventually_atTop.1 (.all (b k · |> c.eventually_sub_sum_mem <| k))
  let W := partialSups G
  have ⟨ω, hω⟩ := P.2 (∑ s ∈ W ·, c.b s ⊗ₜ[Λ] z s) @fun k _ e ↦ sub_mem_comm_iff.1
    ((sum_sdiff_eq_sub (W.mono e)).subst (sum_mem fun s h ↦ nsmulRange.map_mem (TensorProduct.mk Λ A
    _ _) ((sub_sub_cancel _ (z s).val ▸ sub_mem (nsmulRange.map_mem _ (sum_mem fun i _ ↦
    mem_span_pow_smul_top_iff.1 (smul_mem_smul (by
    simpa [Finsupp.single_apply, mem_sdiff.1 h] using c.coord_sub_mem_pow (f := (W k).sum (.single
      · _)) (by simpa using N k _ (le_partialSups ..) i) s) ⟨⟩))) (hz ..)).rec fun v e ↦ ⟨⟨v, (by
    simpa [← e, ne, -nsmul_eq_mul] using (z s).property ·)⟩, Subtype.ext e⟩)))
  refine isAdmissible_of_one_tmul_mem_span fun v ↦
    (smul_mem_iff_of_isUnit _ h₀).1 (span_subset_span A _ _ ?_)
  simpa [Q, periodTensorMap, Algebra.smul_def] using mapsTo_span (f := periodTensorMap A Bcris
    (applyVec (u ()) v)) (forall_mem_range.2 (fixedPeriods.map (by simp [hu]) ·.property))
    ((range_liftBaseChange A (D _).subtype).le (x := Q (e ⊗ₜ 1)) ⟨ω, sub_eq_zero.1 (P.1 _ fun k ↦ by
    simpa [← he k, sub_smul, sum_smul, smul_sum, smul_sub, univ.sum_comm, smul_comm (c.b _)]
      using sub_mem (sub_mem (sum_mem (t := W k) fun s _ ↦ nsmulRange.map_mem (lsmul _ _ (-c.b s))
      (hz s k)) (nsmulRange.map_mem (liftBaseChange A (D _).subtype) (hω k))) (sum_mem (t := ⊤)
      fun i _ ↦ nsmulRange.map_mem (toSpanSingleton _ _ (Q (y k i))) (mem_span_pow_smul_top_iff.1 (N
      k (W k) (le_partialSups ..) i))))⟩)

end GRH
