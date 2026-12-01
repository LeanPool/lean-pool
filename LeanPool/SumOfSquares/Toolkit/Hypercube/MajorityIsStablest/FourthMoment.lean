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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Smoothing
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Hypercontractivity

/-!
# The fourth moments of the martingale differences

For the smoothed truth table `F = T_r (a + L f)` of a function with values in `[0, 1]`
(`SoS.MIS.smoothCoeff`), `0 < r ≤ 1`, `L > 0`, `H = max(1, 3r²)`, and every `d ≥ 1`
(`SoS.Derives.sum_martDiff_pow_four_le`):

  `∑ᵢ E[δᵢ⁴] ≤ (16/3) L⁴ r⁴ H^{2(d-1)} ∑ᵢ (Inf_i^{≤d}[f])² + L⁴ r^{2(d+2)}/6`,

from the box, in degree `4`, with at most two hypotheses in each term of the proof, and size
`64 (n + 1) 16ⁿ (1 + L)⁴ H^{2d}` (`SoS.MIS.fourthMomentSize`).

**Proof.** Split `δᵢ = ℓᵢ + hᵢ`, where `ℓᵢ` keeps the sets `S ∪ {eᵢ}` of size at most `d`. With
`R = L r/2 ≥ |δᵢ|` (`SoS.MIS.derives_martDiff_smoothCoeff`) and `t = 1/2`, the identity

  `A ℓ⁴ + B R² h² - δ⁴ = A (ℓ² - t² δ²)² + (2 A t²/(1 - t)) δ² (ℓ - t δ)² + B h² (R² - δ²)`,

`A = 1/(t³ (2 - t)) = 16/3`, `B = 2/((1 - t)(2 - t)) = 8/3`, bounds `δᵢ⁴` pointwise. The low part
`ℓᵢ = L r T_r pᵢ` has degree `< d`, so `(2, 4)`-hypercontractivity (`SoS.Derives.hypercontractive`
at `min(r, 1/√3)`, after scaling the coefficients by `(r/min(r, 1/√3))^{|S|} ≤ H^{|S|/2}`) gives
`E[ℓᵢ⁴] ≤ L⁴ r⁴ H^{2(d-1)} (E pᵢ²)²` with `E pᵢ² ≤ Inf_i^{≤d}[f]`. The high parts have
`∑ᵢ E[hᵢ²] = L² ∑_{|T| > d} r^{2|T|} f̂(T)² ≤ L² r^{2(d+1)} Var[f] ≤ L² r^{2(d+1)}/4`, as every
nonempty `T` is `S ∪ {eᵢ}` for its last coordinate `eᵢ`, and `Var[f] ≤ 1/4` on the box
(`SoS.MIS.derives_quarter_sub_var`).
-/

@[expose] public section

namespace SoS

namespace MIS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The size of the fourth-moment bound. -/
noncomputable def fourthMomentSize (n d : ℕ) (L r : ℝ) : ℝ :=
  64 * (n + 1) * 16 ^ n * (1 + L) ^ 4 * max 1 (3 * r ^ 2) ^ (2 * d)

/-! ### The low and high parts of a martingale difference -/

/-- The term `χ_S(x) L r^{|S|+1} f̂(S ∪ {eᵢ})` of the martingale difference `δᵢ(x)`. -/
private noncomputable def term (L r : ℝ) (i : Fin (Fintype.card ι)) (x : ι → Bool)
    (S : Finset ι) : MvPolynomial (ι → Bool) ℝ :=
  C (Cube.chi S x) *
    (C (L * r ^ (S.card + 1)) * Cube.coeff (insert ((Fintype.equivFin ι).symm i) S))

/-- The low part `ℓᵢ(x)` of `δᵢ(x)`: the sets `S` with `|S| ≤ d - 1`. -/
private noncomputable def lowPart (d : ℕ) (L r : ℝ) (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    MvPolynomial (ι → Bool) ℝ :=
  ∑ S ∈ (prefixSet (ι := ι) i).powerset with S.card ≤ d - 1, term L r i x S

/-- The high part `hᵢ(x)` of `δᵢ(x)`: the sets `S` with `|S| > d - 1`. -/
private noncomputable def highPart (d : ℕ) (L r : ℝ) (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    MvPolynomial (ι → Bool) ℝ :=
  ∑ S ∈ (prefixSet (ι := ι) i).powerset with ¬S.card ≤ d - 1, term L r i x S

omit [DecidableEq ι] in
private theorem notMem_of_mem_powerset {i : Fin (Fintype.card ι)} {S : Finset ι}
    (hS : S ∈ (prefixSet (ι := ι) i).powerset) : (Fintype.equivFin ι).symm i ∉ S := fun h ↦
  notMem_prefixSet i (mem_powerset.1 hS h)

/-- `δᵢ(x) = ∑_{S ⊆ Dᵢ} χ_S(x) L r^{|S|+1} f̂(S ∪ {eᵢ})`. -/
private theorem martDiff_eq_sum {a L r : ℝ} (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    martDiff (smoothCoeff a L r) i x =
      ∑ S ∈ (prefixSet (ι := ι) i).powerset, term L r i x S := by
  refine sum_congr rfl fun S hS ↦ ?_
  rw [smoothCoeff, ite_eq_right (insert_nonempty _ _).ne_empty,
    card_insert_of_notMem (notMem_of_mem_powerset hS)]
  rfl

/-- `δᵢ = ℓᵢ + hᵢ`. -/
private theorem martDiff_eq {d : ℕ} {a L r : ℝ} (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    martDiff (smoothCoeff a L r) i x = lowPart d L r i x + highPart d L r i x := by
  rw [martDiff_eq_sum, lowPart, highPart, sum_filter_add_sum_filter_not]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeffNorm1_C_mul_le {σ : Type*} {c B : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : coeffNorm1 p ≤ B) : coeffNorm1 (C c * p) ≤ c * B := by
  rw [coeffNorm1_C_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hp hc

private theorem totalDegree_sum_term_le (L r : ℝ) (i : Fin (Fintype.card ι)) (x : ι → Bool)
    (s : Finset (Finset ι)) : (∑ S ∈ s, term L r i x S).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_C_mul_le _ _).trans (Cube.totalDegree_coeff_le _))

/-- A sum of terms of `δᵢ(x)` has `‖·‖₁ ≤ 2ⁿ L`. -/
private theorem coeffNorm1_sum_term_le {L r : ℝ} (hL : 0 ≤ L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (i : Fin (Fintype.card ι)) (x : ι → Bool) {s : Finset (Finset ι)}
    (hs : s ⊆ (prefixSet (ι := ι) i).powerset) :
    coeffNorm1 (∑ S ∈ s, term L r i x S) ≤ 2 ^ Fintype.card ι * L := by
  refine (coeffNorm1_sum_le_card_mul _ _ (b := L) fun S _ ↦ ?_).trans ?_
  · rw [term, coeffNorm1_C_mul, Cube.abs_chi, one_mul, coeffNorm1_C_mul,
      abs_of_nonneg (by positivity)]
    calc L * r ^ (S.card + 1) * coeffNorm1 (Cube.coeff (insert _ S)) ≤ L * 1 * 1 := by
          gcongr
          · exact pow_le_one₀ hr0 hr1
          · exact Cube.coeffNorm1_coeff_le _
      _ = L := by ring
  · gcongr
    have := (card_le_card hs).trans_eq (card_powerset _)
    exact_mod_cast this.trans (Nat.pow_le_pow_right two_pos (card_le_univ _))

/-! ### The pointwise inequality -/

omit [Fintype ι] [DecidableEq ι] in
/-- `A ℓ⁴ + B R² h² - δ⁴ = A (ℓ² - δ²/4)² + A (δ (ℓ - δ/2))² + B h² (R - δ)(R + δ)` for
`δ = ℓ + h`, `A = 16/3`, `B = 8/3`. -/
private theorem pointwise_identity {σ : Type*} {l h δ : MvPolynomial σ ℝ} (hδ : δ = l + h)
    (R : ℝ) :
    C (16 / 3) * l ^ 4 + C (8 / 3 * R ^ 2) * h ^ 2 - δ ^ 4 =
      (C (16 / 3) * (l ^ 2 - C (1 / 4) * δ ^ 2) ^ 2 +
          C (16 / 3) * (δ * (l - C (1 / 2) * δ)) ^ 2) +
        C (8 / 3) * h ^ 2 * ((C R - δ) * (C R + δ)) := by
  subst hδ
  apply MvPolynomial.funext
  intro g
  simp only [map_add, map_sub, map_mul, map_pow, eval_C]
  ring

/-- **The pointwise inequality** `δᵢ(x)⁴ ≤ (16/3) ℓᵢ(x)⁴ + (8/3) (L r/2)² hᵢ(x)²`, from the box. -/
private theorem derives_pointwise {d : ℕ} {a L r : ℝ} (hL : 0 < L) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    Derives (boxSystem (ι → Bool)) 4 2 (32 * (2 ^ Fintype.card ι * L) ^ 4)
      (C (16 / 3) * lowPart d L r i x ^ 4 +
          C (8 / 3 * (L * r / 2) ^ 2) * highPart d L r i x ^ 2 -
        martDiff (smoothCoeff a L r) i x ^ 4) := by
  set M : ℝ := 2 ^ Fintype.card ι * L
  set l := lowPart d L r i x
  set h := highPart d L r i x
  set δ := martDiff (smoothCoeff a L r) i x
  have hl : coeffNorm1 l ≤ M := coeffNorm1_sum_term_le hL.le hr0.le hr1 i x (filter_subset _ _)
  have hh : coeffNorm1 h ≤ M := coeffNorm1_sum_term_le hL.le hr0.le hr1 i x (filter_subset _ _)
  have hδ : coeffNorm1 δ ≤ M := by
    simp only [δ, martDiff_eq_sum]
    exact coeffNorm1_sum_term_le hL.le hr0.le hr1 i x subset_rfl
  have hld : l.totalDegree ≤ 1 := totalDegree_sum_term_le L r i x _
  have hhd : h.totalDegree ≤ 1 := totalDegree_sum_term_le L r i x _
  have hδd : δ.totalDegree ≤ 1 := by
    simp only [δ, martDiff_eq_sum]
    exact totalDegree_sum_term_le L r i x _
  have hM0 : 0 ≤ M := by positivity
  have hLM : L * r ≤ M := (mul_le_of_le_one_right hL.le hr1).trans
    (le_mul_of_one_le_left hL.le (one_le_pow₀ one_le_two))
  have d₁ : (l ^ 2 - C (1 / 4) * δ ^ 2).totalDegree ≤ 2 :=
    (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le 2 hld)
      ((totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le 2 hδd))).trans (by norm_num)
  have d₂ : (δ * (l - C (1 / 2) * δ)).totalDegree ≤ 2 :=
    (totalDegree_mul_le_of_le hδd ((totalDegree_sub_le_of_le hld
      ((totalDegree_C_mul_le _ _).trans hδd)).trans_eq (max_self 1))).trans_eq rfl
  -- The sum of squares `A (ℓ² - δ²/4)² + A (δ (ℓ - δ/2))²`.
  have hS := Derives.of_isSumSq (boxSystem (ι → Bool)) (k := 4) (q := 2)
    ((isSumSq_C_mul (by norm_num : (0 : ℝ) ≤ 16 / 3) (IsSumSq.sq
      (l ^ 2 - C (1 / 4) * δ ^ 2))).add
      (isSumSq_C_mul (by norm_num : (0 : ℝ) ≤ 16 / 3) (IsSumSq.sq (δ * (l - C (1 / 2) * δ)))))
    ((totalDegree_add_le_of_le
      ((totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le 2 d₁))
      ((totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le 2 d₂))).trans (by norm_num))
    (coeffNorm1_add_le_of_le (coeffNorm1_C_mul_le (by norm_num) (coeffNorm1_pow_le_of_le
      (coeffNorm1_sub_le_of_le (coeffNorm1_pow_le_of_le hl 2)
        (coeffNorm1_C_mul_le (by norm_num) (coeffNorm1_pow_le_of_le hδ 2))) 2))
      (coeffNorm1_C_mul_le (by norm_num) (coeffNorm1_pow_le_of_le
        (coeffNorm1_mul_le_of_le hδ (coeffNorm1_sub_le_of_le hl
          (coeffNorm1_C_mul_le (by norm_num) hδ))) 2)))
  -- The box part `B h² (R - δ)(R + δ)`.
  obtain ⟨h₁, h₂⟩ := derives_martDiff_smoothCoeff (a := a) hL hr0.le hr1 i x
  have hbox := (h₁.mul h₂).mul_left (isSumSq_C_mul (by norm_num : (0 : ℝ) ≤ 8 / 3) (IsSumSq.sq h))
  have hsq : coeffNorm1 (C (8 / 3) * h ^ 2) ≤ 8 / 3 * M ^ 2 :=
    coeffNorm1_C_mul_le (by norm_num) (coeffNorm1_pow_le_of_le hh 2)
  refine ((hS.add (hbox.mono_degree ?_)).mono_size ?_).congr
    (pointwise_identity (martDiff_eq i x) _).symm
  · have := (totalDegree_C_mul_le (8 / 3 : ℝ) (h ^ 2)).trans (totalDegree_pow_le_of_le 2 hhd)
    omega
  · have hb : coeffNorm1 (C (8 / 3) * h ^ 2) * (2 * L * r * (2 * L * r)) ≤
        8 / 3 * M ^ 2 * (4 * M ^ 2) := by
      have : 2 * L * r * (2 * L * r) ≤ 4 * M ^ 2 := by nlinarith [mul_pos hL hr0]
      exact mul_le_mul hsq this (by positivity) (by positivity)
    nlinarith [hb]

/-! ### Comparing Fourier weights -/

omit [Fintype ι] [DecidableEq ι] in
/-- If `g` maps `s` injectively into `t` and `v ≤ u` on `s`, then
`u ∑_{T ∈ t} p(T)² - ∑_{a ∈ s} v(a) p(g(a))²` is a sum of squares. -/
private theorem isSumSq_sum_sub_sum {α β κ : Type*} {s : Finset α}
    {t : Finset β} {g : α → β} (hg : Set.InjOn g s) (hst : ∀ a ∈ s, g a ∈ t)
    (p : β → MvPolynomial κ ℝ) {v : α → ℝ} {u : ℝ} (hu : 0 ≤ u) (hv : ∀ a ∈ s, v a ≤ u) :
    IsSumSq (C u * ∑ T ∈ t, p T ^ 2 - ∑ a ∈ s, C (v a) * p (g a) ^ 2) := by
  classical
  have h₁ : ∑ T ∈ t, p T ^ 2 = ∑ T ∈ t \ s.image g, p T ^ 2 + ∑ a ∈ s, p (g a) ^ 2 := by
    rw [← sum_image (f := fun T ↦ p T ^ 2) hg, sum_sdiff (image_subset_iff.2 hst)]
  have h₂ : ∑ a ∈ s, C (u - v a) * p (g a) ^ 2 =
      C u * ∑ a ∈ s, p (g a) ^ 2 - ∑ a ∈ s, C (v a) * p (g a) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [map_sub]
    ring
  have e : C u * ∑ T ∈ t, p T ^ 2 - ∑ a ∈ s, C (v a) * p (g a) ^ 2 =
      C u * ∑ T ∈ t \ s.image g, p T ^ 2 + ∑ a ∈ s, C (u - v a) * p (g a) ^ 2 := by
    linear_combination C u * h₁ - h₂
  rw [e]
  exact (isSumSq_C_mul hu (IsSumSq.sum_sq _ _)).add
    (IsSumSq.sum fun a ha ↦ isSumSq_C_mul (sub_nonneg.2 (hv a ha)) (IsSumSq.sq _))

/-- `u ∑_{T ∈ t} f̂(T)² - ∑_{a ∈ s} v(a) f̂(g(a))² ≥ 0` for `g` mapping `s` injectively into `t`
and `0 ≤ v ≤ u` on `s`, in degree `2` and size `2 u 2ⁿ`. -/
private theorem derives_sum_sub_sum {α : Type*} (A : System (ι → Bool)) {k : ℕ} (hk : 2 ≤ k)
    (q : ℕ) {s : Finset α} {t : Finset (Finset ι)} {g : α → Finset ι} (hg : Set.InjOn g s)
    (hst : ∀ a ∈ s, g a ∈ t) {v : α → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hv : ∀ a ∈ s, 0 ≤ v a ∧ v a ≤ u) :
    Derives A k q (2 * u * 2 ^ Fintype.card ι)
      (C u * ∑ T ∈ t, Cube.coeff T ^ 2 - ∑ a ∈ s, C (v a) * Cube.coeff (g a) ^ 2) := by
  have hts : (s.card : ℝ) ≤ t.card := by
    exact_mod_cast card_le_card_of_injOn g (fun a ha ↦ hst a ha) hg
  have ht : (t.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    exact_mod_cast (card_le_univ t).trans_eq Fintype.card_finset
  have hsq : ∀ T : Finset ι, coeffNorm1 (Cube.coeff T ^ 2) ≤ 1 := fun T ↦
    (coeffNorm1_pow_le_of_le (Cube.coeffNorm1_coeff_le T) 2).trans_eq (one_pow 2)
  refine Derives.of_isSumSq A (isSumSq_sum_sub_sum hg hst _ hu fun a ha ↦ (hv a ha).2) ?_ ?_
  · refine (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_finsetSum_le fun T _ ↦ totalDegree_pow_le_of_le 2 (Cube.totalDegree_coeff_le T)))
      (totalDegree_finsetSum_le fun a _ ↦ (totalDegree_C_mul_le _ _).trans
        (totalDegree_pow_le_of_le 2 (Cube.totalDegree_coeff_le _)))).trans ?_
    simpa using hk
  · refine (coeffNorm1_sub_le_of_le (coeffNorm1_C_mul_le hu
      (coeffNorm1_sum_le_card_mul _ _ fun T _ ↦ hsq T))
      (coeffNorm1_sum_le_card_mul _ _ (b := u) fun a ha ↦ ?_)).trans ?_
    · exact (coeffNorm1_C_mul_le (hv a ha).1 (hsq _)).trans (by linarith [(hv a ha).2])
    · nlinarith

/-- **Parseval** for polynomial coefficients:
`∑ₓ (∑_{S ∈ s} χ_S(x) b(S))² = 2ⁿ ∑_{S ∈ s} b(S)²`. -/
private theorem sum_sq_sum_C_chi_mul {κ : Type*} (s : Finset (Finset ι))
    (b : Finset ι → MvPolynomial κ ℝ) :
    ∑ x : ι → Bool, (∑ S ∈ s, C (Cube.chi S x) * b S) ^ 2 =
      C ((2 : ℝ) ^ Fintype.card ι) * ∑ S ∈ s, b S ^ 2 := by
  calc ∑ x : ι → Bool, (∑ S ∈ s, C (Cube.chi S x) * b S) ^ 2
      = ∑ S ∈ s, ∑ T ∈ s, C (∑ x : ι → Bool, Cube.chi S x * Cube.chi T x) * (b S * b T) := by
        simp_rw [sq, sum_mul_sum, map_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun T _ ↦ sum_congr rfl fun x _ ↦ ?_
        rw [C_mul]
        ring
    _ = C ((2 : ℝ) ^ Fintype.card ι) * ∑ S ∈ s, b S ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS ↦ ?_
        simp only [Cube.sum_chi_mul_chi, apply_ite C, map_zero, ite_mul, zero_mul, sum_ite_eq, hS]
        simp [sq]

/-! ### The high parts -/

/-- `i ≤ j` when `S ∪ {eᵢ} = T ∪ {eⱼ}` with `T ⊆ Dⱼ`. -/
private theorem le_of_insert_eq {i j : Fin (Fintype.card ι)} {S T : Finset ι}
    (hT : T ∈ (prefixSet (ι := ι) j).powerset)
    (h : insert ((Fintype.equivFin ι).symm i) S = insert ((Fintype.equivFin ι).symm j) T) :
    i ≤ j := by
  have hi : (Fintype.equivFin ι).symm i ∈ insert ((Fintype.equivFin ι).symm j) T :=
    h ▸ mem_insert_self _ _
  rcases mem_insert.1 hi with h' | h'
  · exact ((Fintype.equivFin ι).symm.injective h').le
  · have := mem_prefixSet.1 (mem_powerset.1 hT h')
    exact le_of_lt (by simpa using this)

/-- **The high parts** `∑ᵢ E[hᵢ²] ≤ L² r^{2(d+1)} Var[f] ≤ L² r^{2(d+1)}/4`, from the box: every
nonempty `T` is `S ∪ {eᵢ}` for at most one `i` with `S ⊆ Dᵢ`. -/
private theorem derives_high {d : ℕ} {L r : ℝ} (hL : 0 < L) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Derives (boxSystem (ι → Bool)) 4 2 (7 * L ^ 2 * 2 ^ Fintype.card ι)
      (C (L ^ 2 * r ^ (2 * (d + 1)) / 4) -
        ∑ i, C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, highPart d L r i x ^ 2) := by
  set n := Fintype.card ι
  set e : Fin n → ι := fun i ↦ (Fintype.equivFin ι).symm i
  set hs : Fin n → Finset (Finset ι) := fun i ↦
    (prefixSet (ι := ι) i).powerset.filter fun S ↦ ¬S.card ≤ d - 1
  set u : ℝ := L ^ 2 * r ^ (2 * (d + 1))
  set v : (Σ _ : Fin n, Finset ι) → ℝ := fun a ↦ L ^ 2 * r ^ (2 * (a.2.card + 1))
  set g : (Σ _ : Fin n, Finset ι) → Finset ι := fun a ↦ insert (e a.1) a.2
  have hP : ∀ i, C ((2 ^ n : ℝ)⁻¹) * ∑ x : ι → Bool, highPart d L r i x ^ 2 =
      ∑ S ∈ hs i, C (v ⟨i, S⟩) * Cube.coeff (g ⟨i, S⟩) ^ 2 := fun i ↦ by
    simp only [highPart, term]
    rw [sum_sq_sum_C_chi_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [mul_pow, ← map_pow]
    simp only [v, g, e]
    congr 2
    ring
  have hsum : ∑ i, C ((2 ^ n : ℝ)⁻¹) * ∑ x : ι → Bool, highPart d L r i x ^ 2 =
      ∑ a ∈ univ.sigma hs, C (v a) * Cube.coeff (g a) ^ 2 := by
    rw [sum_sigma]
    exact sum_congr rfl fun i _ ↦ hP i
  have hinj : Set.InjOn g (univ.sigma hs) := by
    rintro ⟨i, S⟩ hS ⟨j, T⟩ hT hST
    rw [mem_coe, mem_sigma] at hS hT
    have hS' : S ∈ (prefixSet (ι := ι) i).powerset := (mem_filter.1 hS.2).1
    have hT' : T ∈ (prefixSet (ι := ι) j).powerset := (mem_filter.1 hT.2).1
    have hST' : insert (e i) S = insert (e j) T := hST
    obtain rfl : i = j := le_antisymm (le_of_insert_eq hT' hST') (le_of_insert_eq hS' hST'.symm)
    obtain rfl : S = T := by
      rw [← erase_insert (notMem_of_mem_powerset hS'), hST', erase_insert
        (notMem_of_mem_powerset hT')]
    rfl
  have hv : ∀ a ∈ univ.sigma hs, 0 ≤ v a ∧ v a ≤ u := by
    rintro ⟨i, S⟩ ha
    have hS := (mem_filter.1 (mem_sigma.1 ha).2).2
    refine ⟨by positivity, mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1 (by omega)) (by positivity)⟩
  have h₁ := derives_sum_sub_sum (boxSystem (ι → Bool)) (k := 4) (by norm_num) 2 hinj
    (fun a _ ↦ mem_erase.2 ⟨(insert_nonempty _ _).ne_empty, mem_univ _⟩) (by positivity) hv
  rw [← Cube.var_eq] at h₁
  have h₂ := ((derives_quarter_sub_var (ι := ι)).mono_degree (by norm_num : 2 ≤ 4)).C_mul
    (c := u) (by positivity)
  refine ((h₂.add h₁).mono_size ?_).congr ?_
  · have hu : u ≤ L ^ 2 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1)
    have hN : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    nlinarith
  · rw [hsum, show (C (u / 4) : MvPolynomial (ι → Bool) ℝ) = C u * C (1 / 4) by
      rw [← C_mul, div_eq_mul_one_div]]
    ring

/-! ### The low parts -/

/-- The weight `∑_{S ⊆ Dᵢ, |S| ≤ d - 1} L² r² H^{|S|} f̂(S ∪ {eᵢ})²`, whose square bounds
`E[ℓᵢ⁴]`. -/
private noncomputable def lowWeight (d : ℕ) (L r : ℝ) (i : Fin (Fintype.card ι)) :
    MvPolynomial (ι → Bool) ℝ :=
  ∑ S ∈ (prefixSet (ι := ι) i).powerset with S.card ≤ d - 1,
    C (L ^ 2 * r ^ 2 * max 1 (3 * r ^ 2) ^ S.card) *
      Cube.coeff (insert ((Fintype.equivFin ι).symm i) S) ^ 2

/-- **Hypercontractivity for the low parts**: `E[ℓᵢ⁴] ≤ (∑_S L² r² H^{|S|} f̂(S ∪ {eᵢ})²)²`, at the
noise rate `r/√H` with `3 (r/√H)² ≤ 1`. -/
private theorem derives_lowPart_pow_four {d : ℕ} {L r : ℝ} (hL : 0 < L) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (i : Fin (Fintype.card ι)) :
    Derives (boxSystem (ι → Bool)) 4 2
      (2 * (1 + L) ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1)) * 16 ^ Fintype.card ι)
      (lowWeight d L r i ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, lowPart d L r i x ^ 4) := by
  set H := max 1 (3 * r ^ 2)
  have hH1 : 1 ≤ H := le_max_left _ _
  have hH3 : 3 * r ^ 2 ≤ H := le_max_right _ _
  set q := Real.sqrt H
  have hq2 : q ^ 2 = H := Real.sq_sqrt (by linarith)
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hH1
  have hq0 : 0 < q := by linarith
  set ρ := r / q
  have hρ : (2 * (2 : ℕ) - 1 : ℝ) * ρ ^ 2 ≤ 1 := by
    rw [div_pow, hq2, show (2 * (2 : ℕ) - 1 : ℝ) = 3 by norm_num, ← mul_div_assoc,
      div_le_one (by linarith)]
    exact hH3
  set ls := (prefixSet (ι := ι) i).powerset.filter fun S ↦ S.card ≤ d - 1
  set e := (Fintype.equivFin ι).symm i
  set ψ : Finset ι → MvPolynomial (ι → Bool) ℝ := fun S ↦
    if S ∈ ls then C (L * r * q ^ S.card) * Cube.coeff (insert e S) else 0
  set φ : Fin 2 × Finset ι → MvPolynomial (ι → Bool) ℝ := fun j ↦ ψ j.2
  have hφd : ∀ j, (φ j).totalDegree ≤ 1 := fun j ↦ by
    simp only [φ, ψ]
    split_ifs
    · exact (totalDegree_C_mul_le _ _).trans (Cube.totalDegree_coeff_le _)
    · simp
  have hM : 1 ≤ (1 + L) * q ^ (d - 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hq1)
  have hφn : ∀ j, coeffNorm1 (φ j) ≤ (1 + L) * q ^ (d - 1) := fun j ↦ by
    simp only [φ, ψ]
    split_ifs with h
    · refine (coeffNorm1_C_mul_le (by positivity) (Cube.coeffNorm1_coeff_le _)).trans ?_
      rw [mul_one]
      have h₁ : q ^ j.2.card ≤ q ^ (d - 1) := pow_le_pow_right₀ hq1 (mem_filter.1 h).2
      have h₂ : L * r ≤ 1 + L := by nlinarith
      exact mul_le_mul h₂ h₁ (by positivity) (by positivity)
    · rw [coeffNorm1_zero]
      linarith
  have h := ((Derives.hypercontractive (ι := ι) 2 hρ).subst φ (e := 1) hφd hM hφn).of_subset
    (B := boxSystem (ι → Bool)) (by simp)
  have hV : ∀ S, ψ S ^ 2 = if S ∈ ls then
      C (L ^ 2 * r ^ 2 * H ^ S.card) * Cube.coeff (insert e S) ^ 2 else 0 := fun S ↦ by
    simp only [ψ]
    split_ifs
    · rw [mul_pow, ← map_pow, ← hq2, ← pow_mul, mul_comm 2 S.card, pow_mul]
      congr 2
      ring
    · simp
  have hℓ : ∀ x, ∑ S : Finset ι, C ρ ^ S.card * C (Cube.chi S x) * ψ S = lowPart d L r i x :=
    fun x ↦ by
    simp only [ψ, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter]
    refine sum_congr rfl fun S _ ↦ ?_
    have hρq : ρ ^ S.card * q ^ S.card = r ^ S.card := by
      rw [← mul_pow, div_mul_cancel₀ r hq0.ne']
    have key : C ρ ^ S.card * C (Cube.chi S x) * C (L * r * q ^ S.card) =
        (C (Cube.chi S x) * C (L * r ^ (S.card + 1)) : MvPolynomial (ι → Bool) ℝ) := by
      rw [← map_pow, ← C_mul, ← C_mul, ← C_mul]
      congr 1
      rw [pow_succ]
      linear_combination (Cube.chi S x * L * r) * hρq
    rw [term, ← mul_assoc, key, mul_assoc]
  refine ((h.mono_width (Nat.zero_le 2)).mono (by norm_num) (le_of_eq ?_)).congr ?_
  · rw [mul_pow, ← pow_mul, ← hq2, ← pow_mul, pow_mul (4 : ℝ)]
    norm_num
    ring
  · simp only [map_sub, map_sum, map_pow, map_mul, aeval_X, aeval_C, algebraMap_eq,
      Fin.prod_univ_two, φ, hℓ]
    rw [show ∑ S : Finset ι, ψ S ^ 2 = lowWeight d L r i by
      simp only [hV]
      rw [sum_ite_mem, univ_inter]
      rfl]
    congr 1
    · exact (sq _).symm
    · exact congrArg _ (sum_congr rfl fun x _ ↦ by ring)

/-- The weights of the low parts against the low-degree influences:
`(L² r² H^{d-1} Inf_{eᵢ}^{≤d}[f])² - (∑_{S ⊆ Dᵢ, |S| ≤ d - 1} L² r² H^{|S|} f̂(S ∪ {eᵢ})²)²` is a
sum of squares. -/
private theorem derives_lowInf_sq_sub {d : ℕ} (hd : 1 ≤ d) {L r : ℝ} (hL : 0 < L) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (i : Fin (Fintype.card ι)) :
    Derives (boxSystem (ι → Bool)) 4 2
      (2 * L ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1)) * 4 ^ Fintype.card ι)
      (C (L ^ 4 * r ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1))) *
          Cube.lowInf d ((Fintype.equivFin ι).symm i) ^ 2 - lowWeight d L r i ^ 2) := by
  set H := max 1 (3 * r ^ 2)
  have hH1 : 1 ≤ H := le_max_left _ _
  set e := (Fintype.equivFin ι).symm i
  set ls := (prefixSet (ι := ι) i).powerset.filter fun S ↦ S.card ≤ d - 1
  set u : ℝ := L ^ 2 * r ^ 2 * H ^ (d - 1)
  set V := lowWeight d L r i
  set U := C u * Cube.lowInf d e
  have hu0 : 0 ≤ u := by positivity
  have huL : u ≤ L ^ 2 * H ^ (d - 1) := by
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
    simp only [u]
    gcongr
    nlinarith [sq_nonneg L]
  have hv : ∀ S ∈ ls, 0 ≤ L ^ 2 * r ^ 2 * H ^ S.card ∧ L ^ 2 * r ^ 2 * H ^ S.card ≤ u :=
    fun S hS ↦ ⟨by positivity, mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hH1 (mem_filter.1 hS).2) (by positivity)⟩
  have hinj : Set.InjOn (insert e) (ls : Set (Finset ι)) := fun S hS T hT h ↦ by
    have hS' : S ∈ (prefixSet (ι := ι) i).powerset := (mem_filter.1 hS).1
    have hT' : T ∈ (prefixSet (ι := ι) i).powerset := (mem_filter.1 hT).1
    rw [← erase_insert (notMem_of_mem_powerset hS'), h, erase_insert (notMem_of_mem_powerset hT')]
  have hmaps : ∀ S ∈ ls, insert e S ∈ univ.filter fun T ↦ e ∈ T ∧ T.card ≤ d := fun S hS ↦ by
    have := (mem_filter.1 hS).2
    refine mem_filter.2 ⟨mem_univ _, mem_insert_self _ _, ?_⟩
    rw [card_insert_of_notMem (notMem_of_mem_powerset (mem_filter.1 hS).1)]
    omega
  have hUV : IsSumSq (U - V) :=
    isSumSq_sum_sub_sum hinj hmaps Cube.coeff hu0 fun S hS ↦ (hv S hS).2
  have hVs : IsSumSq V := IsSumSq.sum fun S _ ↦ isSumSq_C_mul (by positivity) (IsSumSq.sq _)
  have hsq : ∀ T : Finset ι, coeffNorm1 (Cube.coeff T ^ 2) ≤ 1 := fun T ↦
    (coeffNorm1_pow_le_of_le (Cube.coeffNorm1_coeff_le T) 2).trans_eq (one_pow 2)
  have hUn : coeffNorm1 U ≤ L ^ 2 * H ^ (d - 1) * 2 ^ Fintype.card ι :=
    (coeffNorm1_C_mul_le hu0 (Cube.coeffNorm1_sum_coeff_sq_le _)).trans
      (mul_le_mul_of_nonneg_right huL (by positivity))
  have hls : (ls.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    have := (card_le_card (filter_subset (fun S : Finset ι ↦ S.card ≤ d - 1) _)).trans_eq
      (card_powerset (prefixSet (ι := ι) i))
    exact_mod_cast this.trans (Nat.pow_le_pow_right two_pos (card_le_univ _))
  have hVn : coeffNorm1 V ≤ L ^ 2 * H ^ (d - 1) * 2 ^ Fintype.card ι := by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := u) fun S hS ↦
      (coeffNorm1_C_mul_le (hv S hS).1 (hsq _)).trans (by linarith [(hv S hS).2])).trans ?_
    rw [mul_comm]
    exact mul_le_mul huL hls (by positivity) (by positivity)
  have hUd : U.totalDegree ≤ 2 :=
    (totalDegree_C_mul_le _ _).trans (Cube.totalDegree_sum_coeff_sq_le _)
  have hVd : V.totalDegree ≤ 2 := totalDegree_finsetSum_le fun S _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le 2 (Cube.totalDegree_coeff_le _))
  refine (Derives.of_isSumSq _ (isSumSq_pow_sub_pow hVs hUV 2) ?_ ?_).congr ?_
  · exact (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le 2 hUd)
      (totalDegree_pow_le_of_le 2 hVd)).trans (by norm_num)
  · refine (coeffNorm1_sub_le_of_le (coeffNorm1_pow_le_of_le hUn 2)
      (coeffNorm1_pow_le_of_le hVn 2)).trans (le_of_eq ?_)
    rw [show (4 : ℝ) ^ Fintype.card ι = (2 ^ Fintype.card ι) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num]
    ring
  · rw [mul_pow, ← map_pow]
    congr 3
    ring

/-- **The low parts**: `E[ℓᵢ⁴] ≤ L⁴ r⁴ H^{2(d-1)} (Inf_{eᵢ}^{≤d}[f])²`, from the box. -/
private theorem derives_low {d : ℕ} (hd : 1 ≤ d) {L r : ℝ} (hL : 0 < L) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (i : Fin (Fintype.card ι)) :
    Derives (boxSystem (ι → Bool)) 4 2
      (4 * (1 + L) ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1)) * 16 ^ Fintype.card ι)
      (C (L ^ 4 * r ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1))) *
          Cube.lowInf d ((Fintype.equivFin ι).symm i) ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, lowPart d L r i x ^ 4) := by
  refine (((derives_lowInf_sq_sub hd hL hr0 hr1 i).add
    (derives_lowPart_pow_four hL hr0 hr1 i)).mono_size ?_).congr (by ring)
  have h₁ : L ^ 4 ≤ (1 + L) ^ 4 := pow_le_pow_left₀ hL.le (by linarith) 4
  have h₂ : (4 : ℝ) ^ Fintype.card ι ≤ 16 ^ Fintype.card ι :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₃ : (0 : ℝ) ≤ max 1 (3 * r ^ 2) ^ (2 * (d - 1)) := by positivity
  nlinarith

/-! ### The size -/

/-- The sizes of the three parts add up to at most `SoS.MIS.fourthMomentSize`. -/
private theorem size_le (n d : ℕ) {L r : ℝ} (hL : 0 < L) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (2 ^ n : ℝ)⁻¹ * (n * (2 ^ n * (32 * (2 ^ n * L) ^ 4))) +
        16 / 3 * (n * (4 * (1 + L) ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1)) * 16 ^ n)) +
        8 / 3 * (L * r / 2) ^ 2 * (7 * L ^ 2 * 2 ^ n) ≤
      fourthMomentSize n d L r := by
  set H := max 1 (3 * r ^ 2)
  set Y : ℝ := 16 ^ n * (1 + L) ^ 4 * H ^ (2 * d)
  have hH1 : 1 ≤ H := le_max_left _ _
  have hHd : H ^ (2 * (d - 1)) ≤ H ^ (2 * d) := pow_le_pow_right₀ hH1 (by omega)
  have hH0 : 1 ≤ H ^ (2 * d) := one_le_pow₀ hH1
  have hL4 : L ^ 4 ≤ (1 + L) ^ 4 := pow_le_pow_left₀ hL.le (by linarith) 4
  have h16 : (2 ^ n : ℝ) ^ 4 = 16 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hN : (2 ^ n : ℝ) ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hY : 16 ^ n * L ^ 4 ≤ Y := by
    simp only [Y, mul_assoc]
    gcongr
    calc L ^ 4 = L ^ 4 * 1 := (mul_one _).symm
      _ ≤ (1 + L) ^ 4 * H ^ (2 * d) := by gcongr
  have t₁ : (2 ^ n : ℝ)⁻¹ * (n * (2 ^ n * (32 * (2 ^ n * L) ^ 4))) ≤ 32 * n * Y := by
    rw [show (2 ^ n : ℝ)⁻¹ * (n * (2 ^ n * (32 * (2 ^ n * L) ^ 4))) =
        32 * n * (16 ^ n * L ^ 4) by
      rw [mul_pow, h16]
      field_simp]
    gcongr
  have t₂ : 16 / 3 * (n * (4 * (1 + L) ^ 4 * H ^ (2 * (d - 1)) * 16 ^ n)) ≤ 64 / 3 * n * Y := by
    simp only [Y]
    have : (1 + L) ^ 4 * H ^ (2 * (d - 1)) * 16 ^ n ≤ (1 + L) ^ 4 * H ^ (2 * d) * 16 ^ n := by
      gcongr
    nlinarith
  have t₃ : 8 / 3 * (L * r / 2) ^ 2 * (7 * L ^ 2 * 2 ^ n) ≤ 14 / 3 * Y := by
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
    have h₁ : 8 / 3 * (L * r / 2) ^ 2 * (7 * L ^ 2 * 2 ^ n) ≤ 14 / 3 * (16 ^ n * L ^ 4) := by
      have : L ^ 2 * r ^ 2 ≤ L ^ 2 := mul_le_of_le_one_right (by positivity) hr2
      have h2 : L ^ 2 * r ^ 2 * (L ^ 2 * 2 ^ n) ≤ L ^ 2 * (L ^ 2 * 16 ^ n) :=
        mul_le_mul this (by gcongr) (by positivity) (by positivity)
      nlinarith
    linarith
  have e : fourthMomentSize n d L r = 64 * (n + 1) * Y := by
    simp only [fourthMomentSize, Y, H]
    ring
  rw [e]
  have hY0 : 0 ≤ Y := by positivity
  nlinarith

end MIS

namespace Derives

open MvPolynomial MIS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The fourth moments of the martingale differences** of a smoothed truth table, bounded by
the squares of the low-degree influences and a high-degree tail. -/
theorem sum_martDiff_pow_four_le {d : ℕ} (hd : 1 ≤ d) {a L r : ℝ} (hL : 0 < L) (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    Derives (boxSystem (ι → Bool)) 4 2 (fourthMomentSize (Fintype.card ι) d L r)
      (C (16 / 3 * L ^ 4 * r ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1))) *
          ∑ i : ι, Cube.lowInf d i ^ 2 + C (L ^ 4 * r ^ (2 * (d + 2)) / 6) -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
          ∑ i, ∑ x : ι → Bool, martDiff (smoothCoeff a L r) i x ^ 4) := by
  set n := Fintype.card ι
  set N : ℝ := 2 ^ n
  set H := max 1 (3 * r ^ 2)
  set c : ℝ := 8 / 3 * (L * r / 2) ^ 2
  set ℓ := lowPart (ι := ι) d L r
  set h := highPart (ι := ι) d L r
  set δ := martDiff (smoothCoeff (ι := ι) a L r)
  have h₁ := (Derives.sum Finset.univ fun i _ ↦ Derives.sum (Finset.univ : Finset (ι → Bool))
    fun x _ ↦ derives_pointwise (d := d) (a := a) hL hr0 hr1 i x).C_mul
    (c := N⁻¹) (by positivity)
  have h₂ := (Derives.sum Finset.univ fun i _ ↦
    derives_low (ι := ι) hd hL hr0 hr1 i).C_mul
    (c := 16 / 3) (by norm_num)
  have h₃ := (derives_high (ι := ι) (d := d) hL hr0 hr1).C_mul
    (c := c) (by positivity)
  refine (((h₁.add h₂).add h₃).mono_size ?_).congr ?_
  · have hcard : (Fintype.card (ι → Bool) : ℝ) = N := by simp [N, n, Fintype.card_bool]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hcard]
    exact size_le n d hL hr0 hr1
  · set Sℓ := ∑ i, ∑ x : ι → Bool, ℓ i x ^ 4
    set Sh := ∑ i, ∑ x : ι → Bool, h i x ^ 2
    set Sδ := ∑ i, ∑ x : ι → Bool, δ i x ^ 4
    set SI := ∑ i, Cube.lowInf d ((Fintype.equivFin ι).symm i) ^ 2
    have e₁ : ∑ i, ∑ x : ι → Bool, (C (16 / 3) * ℓ i x ^ 4 + C c * h i x ^ 2 - δ i x ^ 4) =
        C (16 / 3) * Sℓ + C c * Sh - Sδ := by
      simp only [Sℓ, Sh, Sδ, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e₂ : ∑ i, (C (L ^ 4 * r ^ 4 * H ^ (2 * (d - 1))) *
        Cube.lowInf d ((Fintype.equivFin ι).symm i) ^ 2 - C N⁻¹ * ∑ x : ι → Bool, ℓ i x ^ 4) =
        C (L ^ 4 * r ^ 4 * H ^ (2 * (d - 1))) * SI - C N⁻¹ * Sℓ := by
      simp only [SI, Sℓ, Finset.mul_sum, Finset.sum_sub_distrib]
    have e₃ : ∑ i, C N⁻¹ * ∑ x : ι → Bool, h i x ^ 2 = C N⁻¹ * Sh := by
      simp only [Sh, Finset.mul_sum]
    have eI : ∑ j : ι, Cube.lowInf d j ^ 2 = SI :=
      (Equiv.sum_comp (Fintype.equivFin ι).symm fun j ↦ Cube.lowInf d j ^ 2).symm
    have k₁ : (C (16 / 3 * L ^ 4 * r ^ 4 * H ^ (2 * (d - 1))) : MvPolynomial (ι → Bool) ℝ) =
        C (16 / 3) * C (L ^ 4 * r ^ 4 * H ^ (2 * (d - 1))) := by
      rw [← C_mul]
      ring_nf
    have k₂ : (C c * C (L ^ 2 * r ^ (2 * (d + 1)) / 4) : MvPolynomial (ι → Bool) ℝ) =
        C (L ^ 4 * r ^ (2 * (d + 2)) / 6) := by
      rw [← C_mul]
      congr 1
      simp only [c]
      ring
    rw [e₁, e₂, e₃, eI, k₁, ← k₂]
    ring

end Derives

end SoS
