/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Product.GlobalIdentity
public import LeanPool.SumOfSquares.Toolkit.Product.Globalness

/-!
# Global hypercontractivity

For a finite probability space `(Ω, μ)` (`SoS.FinProb`), coordinates `ι`, `n = |ι|`, the truth
table `f(w) = X w` of a function on `Ω^ι`, `Q = ‖f‖₂²`, and `R_{S,z} = ‖f_{S→z}‖₂²`:

* **Global hypercontractivity** (`SoS.Derives.global_hypercontractive`): for `q = 2s`, `s ≥ 2`,
  `r ≥ 0`, `ω > 0`, and `ρ ≥ 0` with `(q - 1) (1 + ω)^{q-2} ρ² + (2r)^{q-2} (1 + 1/ω)^q ρ^q ≤ 1`,
  the globalness hypotheses `{R_{S,z} ≤ r^{2|S|} Q}_{S,z}` (`SoS.FinProb.globalSystem`; the
  global functions of [KLLM21]) prove
  `E[(T_ρ f)^q] ≤ Q^s`, in degree `q`, with at most one hypothesis in each term of the proof, and
  size
  `6s (5 + (2 (1 + 1/ω) ρ (1 + r))^q)^n`.

**Proof.** Write `ρ = a θ η` with `a = (1 + ω)^{-(s-1)}`, `θ = (q - 1)^{-1/2}`,
`g = T_η f`, `β = a (1 + 1/ω)`, `w = (βθ)^q`, `m = 4 η² r²`, `c = w m^{s-1}`; then
`(1 + c) η²` is the left side of the condition. By the identity `SoS.FinProb.global_identity`,
`Q^s - E[(T_ρ f)^q]` is the sum of
* `∑_S w^{|S|} E_z A_{S,z}(g)^s - E[(T_{aθ} g)^q]`, a sum of squares by hypercontractivity with
  derivatives (`SoS.FinProb.isSumSq_hypercontractive`) for `g`, with `T_{aθ} T_η = T_ρ`;
* `Q^{s-1} ∑_E (1 - ((1 + c) η²)^{|E|}) Q_E`, a sum of squares;
* `∑_S w^{|S|} E_z [W_{S,z} (M_S - A_{S,z}(g))]`, with `W_{S,z}` a sum of squares and
  `M_S - A_{S,z}(g) = η^{2|S|} ((4r²)^{|S|} Q - A_{S,z}(f)) + (η^{2|S|} A_{S,z}(f) - A_{S,z}(g))`:
  the globalness hypotheses give the first part (`SoS.Derives.derivSq_le_normSq`), and noise
  contracts the second (`SoS.FinProb.isSumSq_derivSq_noise`).

**Size.** Since `‖A_{S,z}(g)‖₁ ≤ (4 η²)^{|S|}`, `‖M_S‖₁ ≤ m^{|S|}`, `‖Q‖₁ ≤ 1`, and
`‖Q_E‖₁ ≤ 4^{|E|}`, the three parts have sizes at most `(1 + w (4 η²)^s)^n + 1`, `5^n`, and
`6 (s - 1) (1 + w (4 η² (1 + r²))^s)^n`, in total at most `6s (5 + w (4 η²)^s (1 + r²)^s)^n`.
At `aθη = ρ`, `w (4 η²)^s = (2 (1 + 1/ω) ρ)^q`, and `(1 + r²)^s ≤ (1 + r)^q`.

## References

* [P. Keevash, N. Lifshitz, E. Long, and D. Minzer, *Global hypercontractivity and its
  applications*][KLLM21]
* [N. Keller, N. Lifshitz, and O. Marcus, *Sharp hypercontractivity for global functions*][KLM26]
* [M. Bafna and D. Minzer, *Solving unique games over globally hypercontractive graphs*][BM24]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-- The size of a globalness term before multiplying by `W_{S,z}`:
`η^{2k} 4^k (r^{2k} + 3) + 2 (4 η²)^k ≤ 6 (4 η² (1 + r²))^k`. -/
private theorem size_term (η r : ℝ) (k : ℕ) :
    η ^ (2 * k) * (4 ^ k * (r ^ (2 * k) + 3)) + 2 * (4 * η ^ 2) ^ k ≤
      6 * (4 * η ^ 2 * (1 + r ^ 2)) ^ k := by
  have hu : η ^ (2 * k) * 4 ^ k = (4 * η ^ 2) ^ k := by rw [mul_pow, pow_mul, mul_comm]
  have hu0 : 0 ≤ (4 * η ^ 2) ^ k := by positivity
  have hv1 : 1 ≤ (1 + r ^ 2) ^ k := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg r))
  have ht : r ^ (2 * k) ≤ (1 + r ^ 2) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg r) (by linarith) k
  have e : η ^ (2 * k) * (4 ^ k * (r ^ (2 * k) + 3)) + 2 * (4 * η ^ 2) ^ k =
      (4 * η ^ 2) ^ k * (r ^ (2 * k) + 5) := by rw [← mul_assoc, hu]; ring
  rw [e, mul_pow (4 * η ^ 2) (1 + r ^ 2)]
  linarith [mul_le_mul_of_nonneg_left (show r ^ (2 * k) + 5 ≤ 6 * (1 + r ^ 2) ^ k by linarith)
    hu0]

/-- `G Y ≤ 6 (s - 1) b^s` for `G ≤ (s - 1) b^{s-1}` and `0 ≤ Y ≤ 6 b`. -/
private theorem size_mul {G Y b : ℝ} {s : ℕ} (hs : 1 ≤ s) (hb : 0 ≤ b)
    (hG : G ≤ ((s - 1 : ℕ) : ℝ) * b ^ (s - 1)) (hY0 : 0 ≤ Y) (hY : Y ≤ 6 * b) :
    G * Y ≤ 6 * ((s - 1 : ℕ) : ℝ) * b ^ s := by
  have hb' : b ^ s = b ^ (s - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hs]
  calc G * Y ≤ (((s - 1 : ℕ) : ℝ) * b ^ (s - 1)) * (6 * b) :=
        mul_le_mul hG hY hY0 (by positivity)
    _ = 6 * ((s - 1 : ℕ) : ℝ) * b ^ s := by rw [hb']; ring

/-- The total size: `(1 + w u^s)^n + 1 + 5^n + 6 (s - 1) (1 + w (u v)^s)^n ≤
6 s (5 + w u^s v^s)^n`, for `w, u ≥ 0` and `v ≥ 1`. -/
private theorem size_total {n s : ℕ} (hs : 1 ≤ s) {w u v : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u)
    (hv : 1 ≤ v) :
    (1 + w * u ^ s) ^ n + 1 + 5 ^ n + 6 * ((s - 1 : ℕ) : ℝ) * (1 + w * (u * v) ^ s) ^ n ≤
      6 * s * (5 + w * u ^ s * v ^ s) ^ n := by
  have hx0 : 0 ≤ w * u ^ s := by positivity
  have hxy : w * u ^ s ≤ w * u ^ s * v ^ s := le_mul_of_one_le_right hx0 (one_le_pow₀ hv)
  have e : w * (u * v) ^ s = w * u ^ s * v ^ s := by rw [mul_pow, mul_assoc]
  rw [e]
  set y := w * u ^ s * v ^ s
  have hP1 : (1 + w * u ^ s) ^ n ≤ (5 + y) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have hP2 : (1 : ℝ) ≤ (5 + y) ^ n := one_le_pow₀ (by linarith)
  have hP3 : (5 : ℝ) ^ n ≤ (5 + y) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
  have hP4 : (1 + y) ^ n ≤ (5 + y) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
  have hs' : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [hs']
  have h4 := mul_le_mul_of_nonneg_left hP4 (show (0 : ℝ) ≤ 6 * (s - 1) by linarith)
  linarith

/-! ### The three parts of the proof -/

/-- The hypercontractivity part, for `g = T_η f` and `w = (βθ)^q`:
`E[(T_{aθη} f)^q] ≤ ∑_S w^{|S|} E_z A_{S,z}(g)^s`, a sum of squares of degree `q` and
`‖·‖₁ ≤ (1 + w (4 η²)^s)^n + 1`. -/
private theorem derives_hypercontractive_noise {s : ℕ} (hs : 2 ≤ s) (r : ℝ) {a ω θ η : ℝ}
    (ha : 0 < a) (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Derives (P.globalSystem (ι := ι) r) (2 * s) 1
      ((1 + (a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2) ^ s) ^ Fintype.card ι + 1)
      (∑ S : Finset ι, C (((a * (1 + ω⁻¹) * θ) ^ (2 * s)) ^ S.card) *
          P.expect (fun z ↦ P.gA η S z ^ s) -
        P.expect (fun x ↦ P.noise (a * θ * η) x ^ (2 * s))) := by
  set w : ℝ := (a * (1 + ω⁻¹) * θ) ^ (2 * s) with hw
  have hw0 : 0 ≤ w := by positivity
  obtain ⟨haθ0, haθ1⟩ := rate_bounds_of_hypercontractive hs ha hω h hθ0 hθ
  have h17 := (P.isSumSq_hypercontractive (ι := ι) hs ha hω h hθ0 hθ).map
    (aeval fun v ↦ P.noise η v)
  have e17 : aeval (fun v ↦ P.noise η v) (∑ S : Finset ι,
      C ((a * (1 + ω⁻¹) * θ) ^ (2 * s * S.card)) * P.expect (fun z ↦ P.derivSq S z ^ s) -
      P.expect (fun x : ι → Ω ↦ P.noise (a * θ) x ^ (2 * s))) =
      ∑ S : Finset ι, C (w ^ S.card) * P.expect (fun z ↦ P.gA η S z ^ s) -
        P.expect (fun x ↦ P.noise (a * θ * η) x ^ (2 * s)) := by
    rw [map_sub, map_sum, P.aeval_expect]
    congr 1
    · refine sum_congr rfl fun S _ ↦ ?_
      rw [map_mul, aeval_C, algebraMap_eq, P.aeval_expect, hw, ← pow_mul]
      simp only [map_pow, gA]
    · simp only [map_pow, P.aeval_noise]
  rw [e17] at h17
  refine Derives.of_isSumSq _ h17 ?_ ?_
  · refine (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun S _ ↦
      (totalDegree_C_mul_le _ _).trans (P.totalDegree_expect_le fun z ↦ ?_))
      (P.totalDegree_expect_le fun x ↦ ?_)).trans_eq (max_self _)
    · exact (totalDegree_pow_le_of_le s (P.totalDegree_derivSq_noise_le η S z)).trans_eq
        (mul_comm _ _)
    · exact (totalDegree_pow_le_of_le (2 * s) (P.totalDegree_noise_le _ x)).trans_eq (mul_one _)
  · refine coeffNorm1_sub_le_of_le ?_ (P.coeffNorm1_expect_le fun x ↦
      (coeffNorm1_pow_le_of_le (P.coeffNorm1_noise_le (mul_nonneg haθ0 hη0)
        ((mul_le_mul haθ1 hη1 hη0 zero_le_one).trans_eq (one_mul 1)) x) _).trans_eq (one_pow _))
    rw [← sum_pow_card (ι := ι) (w * (4 * η ^ 2) ^ s)]
    refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun S _ ↦ ?_)
    rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hw0 _), mul_pow, pow_right_comm _ s]
    exact mul_le_mul_of_nonneg_left (P.coeffNorm1_expect_le fun z ↦
      coeffNorm1_pow_le_of_le (P.coeffNorm1_gA_le hη0 hη1 S z) s) (pow_nonneg hw0 _)

/-- The spectral remainder `Q^{s-1} ∑_E (1 - t^{|E|}) Q_E`, for `0 ≤ t ≤ 1`: a sum of squares of
degree `2s` and `‖·‖₁ ≤ 5^n`. -/
private theorem derives_spectral (A : System (ι → Ω)) {s : ℕ} (hs : 1 ≤ s) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    Derives A (2 * s) 1 (5 ^ Fintype.card ι)
      (P.normSq ^ (s - 1) * ∑ E : Finset ι, C (1 - t ^ E.card) * P.esSq E) := by
  refine Derives.of_isSumSq A ((P.isSumSq_normSq.pow _).mul (IsSumSq.sum fun E _ ↦
    (isSumSq_C (sub_nonneg.2 (pow_le_one₀ ht0 ht1))).mul (P.isSumSq_esSq E))) ?_ ?_
  · refine (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le (s - 1) P.totalDegree_normSq_le)
      (totalDegree_finsetSum_le fun E _ ↦
        (totalDegree_C_mul_le _ _).trans (P.totalDegree_esSq_le E))).trans ?_
    omega
  · refine (coeffNorm1_mul_le_of_le ((coeffNorm1_pow_le_of_le P.coeffNorm1_normSq_le _).trans_eq
      (one_pow _)) ?_).trans_eq (one_mul _)
    rw [show (5 : ℝ) = 1 + 4 by norm_num, ← sum_pow_card (ι := ι) (4 : ℝ)]
    refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun E _ ↦ ?_)
    have hk := pow_le_one₀ ht0 ht1 (n := E.card)
    have hk0 := pow_nonneg ht0 E.card
    rw [coeffNorm1_C_mul]
    exact (mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (P.coeffNorm1_esSq_le E)
      (coeffNorm1_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The globalness terms `∑_S w^{|S|} E_z [W_{S,z} (M_S - A_{S,z}(T_η f))]`, `m = 4 η² r²`, from
the globalness hypotheses, in degree `2s`, with at most one hypothesis in each term of the proof,
and size
`6 (s - 1) (1 + w (4 η² (1 + r²))^s)^n`. -/
private theorem derives_globalness_terms {s : ℕ} (hs : 2 ≤ s) {r η w : ℝ} (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hw0 : 0 ≤ w) :
    Derives (P.globalSystem (ι := ι) r) (2 * s) 1
      (6 * ((s - 1 : ℕ) : ℝ) * (1 + w * (4 * η ^ 2 * (1 + r ^ 2)) ^ s) ^ Fintype.card ι)
      (∑ S : Finset ι, ∑ z : ι → Ω, C (w ^ S.card * ∏ i, P.μ (z i)) *
        (P.gW η (4 * η ^ 2 * r ^ 2) s S z * (P.gM (4 * η ^ 2 * r ^ 2) S - P.gA η S z))) := by
  set m : ℝ := 4 * η ^ 2 * r ^ 2 with hm
  set B : ℝ := 4 * η ^ 2 * (1 + r ^ 2) with hB
  have hm0 : 0 ≤ m := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hG : ∀ S : Finset ι, ∀ z : ι → Ω, Derives (P.globalSystem (ι := ι) r) (2 * s) 1
      (6 * ((s - 1 : ℕ) : ℝ) * (B ^ S.card) ^ s)
      (P.gW η m s S z * (P.gM m S - P.gA η S z)) := fun S z ↦ by
    have h1 := (Derives.derivSq_le_normSq P hr S z).C_mul (c := η ^ (2 * S.card)) (by positivity)
    have hd2 : (C (η ^ (2 * S.card)) * P.derivSq S z -
        aeval (fun w ↦ P.noise η w) (P.derivSq S z)).totalDegree ≤ 2 :=
      (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans (P.totalDegree_derivSq_le S z))
        (P.totalDegree_derivSq_noise_le η S z)).trans_eq (max_self 2)
    have h2 := Derives.of_isSumSq (k := 2) (q := 1) (Z := 2 * (4 * η ^ 2) ^ S.card)
      (P.globalSystem (ι := ι) r) (P.isSumSq_derivSq_noise hη0 hη1 S z) hd2 (by
        refine (coeffNorm1_sub_le _ _).trans ?_
        rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
        have e : η ^ (2 * S.card) * 4 ^ S.card = (4 * η ^ 2) ^ S.card := by
          rw [mul_pow, pow_mul, mul_comm]
        have := mul_le_mul_of_nonneg_left (P.coeffNorm1_derivSq_le S z)
          (by positivity : (0 : ℝ) ≤ η ^ (2 * S.card))
        have := P.coeffNorm1_derivSq_noise_le hη0 hη1 S z
        linarith)
    have h3 := (h1.add h2).congr (show _ = P.gM m S - P.gA η S z by
      simp only [gM, gA, hm, map_mul, map_pow]
      ring)
    have hmB : m ≤ B := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hAB : 4 * η ^ 2 ≤ B :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg r))
    have hW := P.coeffNorm1_gW_le hη0 hη1 hm0 s S z (pow_le_pow_left₀ hm0 hmB S.card)
      (pow_le_pow_left₀ (by positivity) hAB S.card)
    exact (h3.mul_left (P.isSumSq_gW η hm0 s S z)).mono
      (by have := P.totalDegree_gW_le η m hs S z; omega)
      (size_mul (by omega) (pow_nonneg hB0 _) hW h3.size_nonneg (size_term η r S.card))
  have hsum := Derives.sum (univ : Finset (Finset ι)) fun S _ ↦ Derives.sum
    (univ : Finset (ι → Ω)) fun z _ ↦ (hG S z).C_mul (c := w ^ S.card * ∏ i, P.μ (z i))
      (mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ P.nonneg _))
  refine hsum.mono_size (le_of_eq ?_)
  rw [← sum_pow_card, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_mul, ← mul_sum, P.sum_prod_μ, mul_one, pow_right_comm B, mul_pow]
  ring

/-- **Global hypercontractivity, with the parameters of the proof**: for `q = 2s`, `s ≥ 2`,
`r ≥ 0`, `a, ω > 0` with `a² (1 + ω)^{q-2} ≤ 1`, `θ ≥ 0` with `(q - 1) θ² ≤ 1`, and
`0 ≤ η ≤ 1` with `η² (1 + (βθ)^q (4 η² r²)^{s-1}) ≤ 1`, `β = a (1 + 1/ω)`, the globalness
hypotheses prove `E[(T_{aθη} f)^q] ≤ Q^s`, in degree `q`, with at most one hypothesis in each
term of the proof, and size `6s (5 + (βθ)^q (4 η²)^s (1 + r²)^s)^n`, `n = |ι|`. -/
private theorem global_hypercontractive_aux {s : ℕ} (hs : 2 ≤ s) {r a ω θ η : ℝ} (hr : 0 ≤ r)
    (ha : 0 < a) (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hc : η ^ 2 * (1 + (a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2 * r ^ 2) ^ (s - 1)) ≤ 1) :
    Derives (P.globalSystem (ι := ι) r) (2 * s) 1
      (6 * s * (5 + (a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2) ^ s * (1 + r ^ 2) ^ s) ^
        Fintype.card ι)
      (P.normSq ^ s - P.expect (fun x ↦ P.noise (a * θ * η) x ^ (2 * s))) := by
  set w : ℝ := (a * (1 + ω⁻¹) * θ) ^ (2 * s) with hw
  set m : ℝ := 4 * η ^ 2 * r ^ 2 with hm
  have hw0 : 0 ≤ w := by positivity
  have hm0 : 0 ≤ m := by positivity
  have hcη0 : 0 ≤ (1 + w * m ^ (s - 1)) * η ^ 2 := by positivity
  have hcη1 : (1 + w * m ^ (s - 1)) * η ^ 2 ≤ 1 := by linarith
  refine ((((P.derives_hypercontractive_noise hs r ha hω h hθ0 hθ hη0 hη1).add
    (P.derives_spectral _ (by omega) hcη0 hcη1)).add
    (P.derives_globalness_terms hs hr hη0 hη1 hw0)).congr
    (P.global_identity w m η (a * θ * η) (by omega))).mono_size ?_
  exact size_total (by omega) hw0 (by positivity) (le_add_of_nonneg_right (sq_nonneg r))

/-- The parameters of the proof, from the condition of `SoS.Derives.global_hypercontractive`. -/
private theorem params {s : ℕ} (hs : 2 ≤ s) {r ω ρ a θ η : ℝ} (hr : 0 ≤ r) (hω : 0 < ω) (hρ : 0 ≤ ρ)
    (hcond : (2 * s - 1) * (1 + ω) ^ (2 * s - 2) * ρ ^ 2 +
      (2 * r) ^ (2 * s - 2) * (1 + ω⁻¹) ^ (2 * s) * ρ ^ (2 * s) ≤ 1)
    (ha : a = ((1 + ω) ^ (s - 1))⁻¹) (hθ : θ = (Real.sqrt (2 * s - 1))⁻¹)
    (hη : η = ρ * Real.sqrt (2 * s - 1) * (1 + ω) ^ (s - 1)) :
    0 < a ∧ a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1 ∧ 0 ≤ θ ∧ (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1 ∧ 0 ≤ η ∧
      η ≤ 1 ∧
      η ^ 2 * (1 + (a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2 * r ^ 2) ^ (s - 1)) ≤ 1 ∧
      a * θ * η = ρ := by
  have hs1 : (1 : ℝ) ≤ 2 * s - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hsq : Real.sqrt (2 * s - 1) ^ 2 = 2 * s - 1 := Real.sq_sqrt (by linarith)
  have hsqpos : 0 < Real.sqrt (2 * s - 1) := Real.sqrt_pos.2 (by linarith)
  have hω1 : 0 < 1 + ω := by linarith
  have hP : 0 < (1 + ω) ^ (s - 1) := pow_pos hω1 _
  have h2s : 2 * s - 2 = 2 * (s - 1) := by omega
  have ha0 : 0 < a := by rw [ha]; positivity
  have haP : a * (1 + ω) ^ (s - 1) = 1 := by rw [ha, inv_mul_cancel₀ hP.ne']
  have hθs : θ * Real.sqrt (2 * s - 1) = 1 := by rw [hθ, inv_mul_cancel₀ hsqpos.ne']
  have hρ' : a * θ * η = ρ := by
    rw [hη]
    calc a * θ * (ρ * Real.sqrt (2 * s - 1) * (1 + ω) ^ (s - 1))
        = ρ * (a * (1 + ω) ^ (s - 1)) * (θ * Real.sqrt (2 * s - 1)) := by ring
      _ = ρ := by rw [haP, hθs, mul_one, mul_one]
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη2 : η ^ 2 = (2 * s - 1) * (1 + ω) ^ (2 * s - 2) * ρ ^ 2 := by
    rw [hη, h2s, pow_mul]
    have : ((1 + ω) ^ (s - 1)) ^ 2 = ((1 + ω) ^ 2) ^ (s - 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow, mul_pow, hsq, this]
    ring
  have hβθη : a * (1 + ω⁻¹) * θ * η = (1 + ω⁻¹) * ρ := by
    rw [← hρ']; ring
  have hsec : η ^ 2 * ((a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2 * r ^ 2) ^ (s - 1)) =
      (2 * r) ^ (2 * s - 2) * (1 + ω⁻¹) ^ (2 * s) * ρ ^ (2 * s) := by
    have e1 : η ^ 2 * ((a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2 * r ^ 2) ^ (s - 1)) =
        (a * (1 + ω⁻¹) * θ * η) ^ (2 * s) * (4 * r ^ 2) ^ (s - 1) := by
      have : 2 * s = 2 * (s - 1) + 2 := by omega
      rw [this, mul_pow (a * (1 + ω⁻¹) * θ) η, pow_add, pow_add, pow_mul η 2,
        show 4 * η ^ 2 * r ^ 2 = η ^ 2 * (4 * r ^ 2) by ring, mul_pow (η ^ 2)]
      ring
    rw [e1, hβθη, h2s, mul_pow, pow_mul (2 * r), mul_pow 2 r]
    ring
  have hc : η ^ 2 * (1 + (a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2 * r ^ 2) ^ (s - 1)) ≤ 1 := by
    rw [mul_add, mul_one, hsec, hη2]
    exact hcond
  have hsecnn : 0 ≤ (2 * r) ^ (2 * s - 2) * (1 + ω⁻¹) ^ (2 * s) * ρ ^ (2 * s) := by positivity
  have hη1 : η ≤ 1 :=
    (pow_le_one_iff_of_nonneg hη0 two_ne_zero).1 (by rw [hη2]; linarith)
  refine ⟨ha0, ?_, by rw [hθ]; positivity, ?_, hη0, hη1, hc, hρ'⟩
  · rw [h2s, pow_mul, show a ^ 2 * ((1 + ω) ^ 2) ^ (s - 1) = (a * (1 + ω) ^ (s - 1)) ^ 2 by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm],
      haP, one_pow]
  · rw [hθ, inv_pow, hsq, mul_inv_cancel₀ (by linarith)]

/-- The size of `global_hypercontractive_aux` at the parameters of the proof, `aθη = ρ`:
`(βθ)^q (4 η²)^s = (2 (1 + 1/ω) ρ)^q` and `(1 + r²)^s ≤ (1 + r)^q`. -/
private theorem size_global {s n : ℕ} {r ω ρ a θ η : ℝ} (hr : 0 ≤ r) (hω : 0 < ω) (hρ : 0 ≤ ρ)
    (hρ' : a * θ * η = ρ) :
    6 * s * (5 + (a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2) ^ s * (1 + r ^ 2) ^ s) ^ n ≤
      6 * s * (5 + (2 * (1 + ω⁻¹) * ρ * (1 + r)) ^ (2 * s)) ^ n := by
  have e : (a * (1 + ω⁻¹) * θ) ^ (2 * s) * (4 * η ^ 2) ^ s = (2 * (1 + ω⁻¹) * ρ) ^ (2 * s) := by
    rw [← hρ', show (4 * η ^ 2) ^ s = (2 * η) ^ (2 * s) by rw [pow_mul]; ring, ← mul_pow]
    ring
  have hv : (1 + r ^ 2) ^ s ≤ (1 + r) ^ (2 * s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) s
  have hx0 : 0 ≤ (2 * (1 + ω⁻¹) * ρ) ^ (2 * s) := by positivity
  rw [e, mul_pow (2 * (1 + ω⁻¹) * ρ) (1 + r)]
  have h5 : 5 + (2 * (1 + ω⁻¹) * ρ) ^ (2 * s) * (1 + r ^ 2) ^ s ≤
      5 + (2 * (1 + ω⁻¹) * ρ) ^ (2 * s) * (1 + r) ^ (2 * s) := by
    linarith [mul_le_mul_of_nonneg_left hv hx0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h5 n) (by positivity)

end FinProb

namespace Derives

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

/-- **Global hypercontractivity**: for a finite probability space, `q = 2s`, `s ≥ 2`, `r ≥ 0`,
`ω > 0`, and `ρ ≥ 0` with `(q - 1) (1 + ω)^{q-2} ρ² + (2r)^{q-2} (1 + 1/ω)^q ρ^q ≤ 1`, the
globalness hypotheses `{R_{S,z} ≤ r^{2|S|} Q}_{S,z}` prove `E[(T_ρ f)^q] ≤ Q^s`, in degree `q`,
with at most one hypothesis in each term of the proof, and size
`6s (5 + (2 (1 + 1/ω) ρ (1 + r))^q)^n`,
`n = |ι|`.

Extends [KLM26, Theorem 1.3] (every real exponent at least `2`, not an SoS proof): an SoS proof for
every even exponent at least `4`, with the globalness conditions as hypotheses of the proof, and for
`r ≥ 1` a range of `ρ` larger by a factor of at least `4`. [BM24, Theorem 3.17] is an SoS proof of
expansion for pseudorandom functions on noisy Johnson graphs. -/
theorem global_hypercontractive (P : FinProb Ω) {s : ℕ} (hs : 2 ≤ s) {r ω ρ : ℝ} (hr : 0 ≤ r)
    (hω : 0 < ω) (hρ : 0 ≤ ρ)
    (hcond : (2 * s - 1) * (1 + ω) ^ (2 * s - 2) * ρ ^ 2 +
      (2 * r) ^ (2 * s - 2) * (1 + ω⁻¹) ^ (2 * s) * ρ ^ (2 * s) ≤ 1) :
    Derives (P.globalSystem (ι := ι) r) (2 * s) 1
      (6 * s * (5 + (2 * (1 + ω⁻¹) * ρ * (1 + r)) ^ (2 * s)) ^ Fintype.card ι)
      (P.normSq ^ s - P.expect (fun x ↦ P.noise ρ x ^ (2 * s))) := by
  obtain ⟨ha, h, hθ0, hθ, hη0, hη1, hc, hρ'⟩ := FinProb.params hs hr hω hρ hcond rfl rfl rfl
  have := (P.global_hypercontractive_aux (ι := ι) hs hr ha hω h hθ0 hθ hη0 hη1 hc).mono_size
    (FinProb.size_global hr hω hρ hρ')
  rwa [hρ'] at this

end Derives

end SoS
