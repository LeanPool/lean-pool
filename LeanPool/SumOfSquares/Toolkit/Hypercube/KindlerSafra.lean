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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Restriction
public import LeanPool.SumOfSquares.Toolkit.Hypercube.KindlerSafra.Weights

/-!
# The Kindler–Safra theorem

For a function `f` with values `±1` on the hypercube `ι → Bool`, `n = |ι|`, given by its truth
table (the equalities `f(x)² = 1`, `SoS.cubeSystem`), with Fourier coefficients `f̂(S)` and
low-degree influences `Inf_i^{≤d}[f] = ∑_{S ∋ i, |S| ≤ d} f̂(S)²` (`SoS.Cube.lowInf`), and a set
`J` of coordinates:

* **Kindler–Safra** (`SoS.Derives.kindler_safra`): for `d ≥ 1` and `0 ≤ τ` with
  `9^{d-1} τ < 1`, `δ = 1 - 9^{d-1} τ`,
  `{f(x)² = 1}ₓ ∪ {Inf_i^{≤d}[f] ≤ τ}_{i ∉ J} ⊢
    ∑_{S ⊄ J, |S| ≤ d} f̂(S)² ≤ (7 d (δ + 3) / δ²) ∑_{|S| > d} f̂(S)²`,
  in degree `4`, with at most one hypothesis in each term of the proof, and size
  `4400 d (n + 1) 81^{d-1} 32^n / δ²`.

For an actual function with `W^{>d}[f] = ε`, take `J` the coordinates of low-degree influence more
than `τ`, so `|J| ≤ d/τ` since `∑ᵢ Inf_i^{≤d}[f] ≤ d`: with `C = 7 d (δ + 3) / δ²`, all but
`(C + 1) ε` of the Fourier weight of `f` lies on subsets of `J`, so `f` agrees with the sign of
`E[f | x_J]`, a junta on at most `d/τ` coordinates, except on a `(C + 1) ε` fraction of the
points.

**Proof**, by random restrictions. For a set `K` of live coordinates, `K ∩ J = ∅`, and a point
`z` fixing the others, the restriction `y ↦ f(merge K y z)` (`SoS.Cube.merge`) has Fourier
coefficients `A_T(z) = ∑_{S ∩ K = T} f̂(S) χ_{S \ K}(z)` (`SoS.Cube.rcoeff`). Write
`a = A_{i}(z) = b + c`, with `b` and `c` the parts from the sets `S` of size at most and more
than `d`. Then:
* FKN with the constant term for the restriction (`SoS.Derives.fkn_const`):
  `∑ᵢ A_{i}² ≤ 3 ∑_{|T| ≥ 2} A_T² + ∑ᵢ A_{i}⁴` (`certP`);
* the transfer `2 a⁴ ≤ b⁴ + a² + 8 c² + 4 b c`, which is
  `(c (2a - c))² + 6 (a c)² + (a + 2c)² (1 - a²)`, with `1 - a² ≥ 0` from Parseval for the
  restriction (`SoS.DerivesEq.sum_rcoeff_sq_sub_one`) (`certQ`);
* Bonami's lemma for `b`, of degree at most `d - 1` in `z`: `E_z b⁴ ≤ 9^{d-1} v²`, with
  `v = E_z b²`, and `v² ≤ τ v` from the hypothesis `Inf_i^{≤d}[f] ≤ τ` (`certL`, the only use of
  hypotheses);
* averaging twice FKN and the transfers over `z` (`SoS.Cube.sum_rcoeff_mul_rcoeff`), where
  `E_z b c = 0` since `b` and `c` come from different sets `S`, and adding Bonami gives, for each
  `K`, `∑_S gK(S) f̂(S)² ≥ 0` with `gK(S) = 6 [|S ∩ K| ≥ 2] - δ [|S ∩ K| = 1]` for `|S| ≤ d` and
  `6 [|S ∩ K| ≥ 2] + 7 [|S ∩ K| = 1]` for `|S| > d` (`certG`);
* averaging over random `K ⊆ ι \ J`, each coordinate kept with probability `p = δ / (d (δ + 3))`
  (`SoS.KindlerSafra.weight`): a set `S ⊄ J` with `|S| ≤ d` gets average coefficient at most
  `-δ² / (d (δ + 3))` (`SoS.KindlerSafra.le_sum_weight`), and a set with `|S| > d` at most `7`.

**Optimality** (not formalized). Degree `4` is needed, and so is a hypothesis in some product
(`q = 0` does not suffice). In degree `4` the base `9` of the threshold cannot be lowered: for
`d ≥ 2` no threshold `τ ≥ 1/F_{d-1}` works, `F_k = ∑_j C(k, j)² C(2j, j) ≥ 9^k / C(k + 2, 2)`, even
with at most two hypotheses in each term of the proof (a degree-`4` pseudo-expectation with one
coordinate
outside `J`). For `d = 2, 3` a sharper fourth-moment bound for the low part gives the exact
degree-`4` thresholds `1/3` and `1/K`, `K = 3 + 12 ∛12 / ((∛12 - 2)² + 2) ≈ 16.18`. Below the
threshold the constant must be at least `τ F_{d-1} / (1 - τ F_{d-1})`.

## References

* [G. Kindler and S. Safra, *Noise-resistant Boolean functions are juntas*][KS04]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace KindlerSafra

local notation "R" => MvPolynomial (ι → Bool) ℝ

/-- Sums of a function of `S` over the sets `S` with a given trace `T = S ∩ K`, summed over the
traces `T` with `F T`. -/
private theorem sum_sum_inter {M : Type*} [AddCommMonoid M] (K : Finset ι) (F Q : Finset ι → Prop)
    [DecidablePred F] [DecidablePred Q] (h : Finset ι → M) :
    ∑ T with F T, ∑ S with S ∩ K = T ∧ Q S, h S = ∑ S with F (S ∩ K) ∧ Q S, h S := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun S ↦ F (S ∩ K) ∧ Q S)
    (t := univ.filter F) (g := (· ∩ K)) fun S hS ↦ by simp_all]
  refine sum_congr rfl fun T hT ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [mem_filter, mem_univ, true_and] at hT ⊢
  constructor
  · rintro ⟨rfl, hQ⟩
    exact ⟨⟨hT, hQ⟩, rfl⟩
  · rintro ⟨⟨-, hQ⟩, rfl⟩
    exact ⟨rfl, hQ⟩

/-- At most `2^n` sets differ from a given one. -/
private theorem card_univ_erase_le (T : Finset ι) :
    (((univ : Finset (Finset ι)).erase T).card : ℝ) ≤ 2 ^ Fintype.card ι := by
  have : ((univ : Finset (Finset ι)).erase T).card ≤ 2 ^ Fintype.card ι :=
    card_erase_le.trans (by rw [card_univ, Fintype.card_finset])
  exact_mod_cast this

omit [DecidableEq ι] in
/-- Splitting the sum over all sets by size: `∅`, the singletons, and the rest. -/
private theorem sum_split_card (F : Finset ι → R) :
    ∑ T, F T = F ∅ + ∑ i, F {i} + ∑ T with 2 ≤ T.card, F T := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun T : Finset ι ↦ T.card ≤ 1)]
  have h1 : ∑ T with T.card ≤ 1, F T = F ∅ + ∑ i, F {i} := by
    have h : ∀ T : Finset ι, (if T.card ≤ 1 then F T else 0) =
        (if T = ∅ then F T else 0) + (if T.card = 1 then F T else 0) := fun T ↦ by
      by_cases h0 : T = ∅
      · subst h0
        simp
      · have hc : T.card ≠ 0 := fun h ↦ h0 (card_eq_zero.1 h)
        by_cases h1' : T.card = 1
        · simp [h0, h1']
        · have : ¬ T.card ≤ 1 := by omega
          simp [h0, h1', this]
    rw [sum_filter, sum_congr rfl fun T _ ↦ h T, sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    rw [← sum_filter, univ_filter_card_eq, sum_powersetCard_one]
  rw [h1]
  congr 1
  exact sum_congr (filter_congr fun T _ ↦ by omega) fun _ _ ↦ rfl

/-- **FKN for a restriction**: for the restriction `y ↦ f(merge K y z)`, with Fourier coefficients
`A_T = rcoeff K ⊤ T z`, `∑ᵢ A_{i}² ≤ 3 ∑_{|T| ≥ 2} A_T² + ∑ᵢ A_{i}⁴`, from the equalities
`f(x)² = 1`, in degree `4` and size `521 · 2^{5n}`: the FKN theorem with the constant term
(`SoS.Derives.fkn_const`) for the restriction, plus `∑_{T ≠ ∅} (A_∅ A_T)²` and
`(3 - A_∅²) (∑_T A_T² - 1)`, an equality. -/
private theorem certP (K : Finset ι) (z : ι → Bool) :
    Derives (cubeSystem (ι → Bool)) 4 0 (521 * (2 ^ Fintype.card ι) ^ 5)
      (3 * ∑ T with 2 ≤ T.card, Cube.rcoeff K (fun _ ↦ True) T z ^ 2 +
        ∑ i, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 4 -
        ∑ i, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 2) := by
  set n := Fintype.card ι with hndef
  set N : ℝ := 2 ^ n with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  set ψ : (ι → Bool) → R := fun y ↦ X (Cube.merge K y z) with hψ
  set A : Finset ι → R := fun T ↦ Cube.rcoeff K (fun _ ↦ True) T z with hAdef
  have hAψ : ∀ T, aeval ψ (Cube.coeff T) = A T := fun T ↦ Cube.aeval_merge_coeff K T z
  have hAd : ∀ T, (A T).totalDegree ≤ 1 := fun T ↦ Cube.totalDegree_rcoeff_le _ _ _ _
  have hAn : ∀ T, coeffNorm1 (A T) ≤ N := fun T ↦ Cube.coeffNorm1_rcoeff_le _ _ _ _
  have h3 : (3 : R) = C 3 := (map_ofNat C 3).symm
  -- FKN with the constant term for the restriction.
  have hR := ((Derives.fkn_const (ι := ι)).subst ψ (e := 1) (fun y ↦ (totalDegree_X _).le)
    le_rfl (fun y ↦ (coeffNorm1_X _).le)).of_subset (Cube.map_merge_cubeSystem_subset K z)
  -- `∑_{T ≠ ∅} (A_∅ A_T)²`.
  have hc : ((univ.erase (∅ : Finset ι)).card : ℝ) ≤ N := card_univ_erase_le ∅
  have hS := Derives.of_isSumSq (k := 4) (q := 0) (Z := N ^ 5)
    (cubeSystem (ι → Bool))
    (IsSumSq.sum (I := univ.erase ∅) fun T _ ↦ IsSumSq.sq (A ∅ * A T))
    (totalDegree_finsetSum_le fun T _ ↦
      (totalDegree_pow_le_of_le 2 (totalDegree_mul_le_of_le (hAd ∅) (hAd T))).trans (by norm_num))
    ((coeffNorm1_sum_le_card_mul _ _ (b := N ^ 4) fun T _ ↦
      (coeffNorm1_pow_le_of_le (coeffNorm1_mul_le_of_le (hAn ∅) (hAn T)) 2).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)))
  -- `(3 - A_∅²) (∑_T A_T² - 1)`, an equality.
  have hI : Derives (cubeSystem (ι → Bool)) 4 0 ((3 + N ^ 2) * 2)
      ((3 - A ∅ ^ 2) * (∑ T, A T ^ 2 - 1)) := by
    refine ((DerivesEq.sum_rcoeff_sq_sub_one K z).mul_left _).derives.mono ?_ ?_
    · have h30 : (3 : R).totalDegree ≤ 0 := by rw [h3, totalDegree_C]
      have := totalDegree_sub_le_of_le h30 (totalDegree_pow_le_of_le 2 (hAd ∅))
      omega
    · refine mul_le_mul_of_nonneg_right (coeffNorm1_sub_le_of_le ?_
        (coeffNorm1_pow_le_of_le (hAn ∅) 2)) (by norm_num)
      rw [h3, coeffNorm1_C]
      norm_num
  refine (((hR.add hS).add hI).mono_size ?_).congr ?_
  · -- The size.
    have h8 : (8 : ℝ) ^ (Fintype.card ι + 1) = 8 * N ^ 3 := by
      rw [hNdef, pow_succ, ← pow_mul, mul_comm, ← hndef, mul_comm n 3, pow_mul]
      norm_num
    have h3 : N ^ 3 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
    have h2 : N ^ 2 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
    have h0 : 1 ≤ N ^ 5 := one_le_pow₀ hN1
    rw [one_pow, one_mul, h8]
    linarith
  · -- The identity.
    have hsplit := sum_split_card (fun T ↦ A T ^ 2)
    have herase : ∑ T ∈ univ.erase ∅, (A ∅ * A T) ^ 2 = A ∅ ^ 2 * ∑ T, A T ^ 2 - A ∅ ^ 4 := by
      rw [sum_erase_eq_sub (mem_univ _), mul_sum]
      congr 1
      · exact sum_congr rfl fun T _ ↦ by ring
      · ring
    simp only [map_sub, map_add, map_pow, map_sum, map_mul, map_one, hAψ, map_ofNat]
    rw [herase]
    linear_combination 3 * hsplit

/-- **The transfer for a restricted singleton coefficient**: for `a = b + c` the restricted
coefficient at `{i}`, `b` its low part (`|S| ≤ d`), and `c` its high part,
`b⁴ + a² + 8 c² - 2 a⁴ + 4 b c ≥ 0`, from the equalities `f(x)² = 1`, in degree `4` and size
`42 · 2^{5n}`. It equals `(c (2a - c))² + 6 (a c)² + (a + 2c)² (1 - a²)`, with
`1 - a² = ∑_{T ≠ {i}} A_T² - (∑_T A_T² - 1)`, an equality. The term `4 b c` vanishes on averaging
over `z`. -/
private theorem certQ (K : Finset ι) (z : ι → Bool) (d : ℕ) (i : ι) :
    Derives (cubeSystem (ι → Bool)) 4 0 (42 * (2 ^ Fintype.card ι) ^ 5)
      (Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4 + Cube.rcoeff K (fun _ ↦ True) {i} z ^ 2 +
        8 * Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z ^ 2 -
        2 * Cube.rcoeff K (fun _ ↦ True) {i} z ^ 4 +
        4 * (Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z *
          Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z)) := by
  set n := Fintype.card ι with hndef
  set N : ℝ := 2 ^ n with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  set A' : Finset ι → R := fun T ↦ Cube.rcoeff K (fun _ ↦ True) T z with hA'def
  set a : R := A' {i} with hadef
  set b : R := Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z with hbdef
  set c : R := Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z with hcdef
  have hab : a = b + c := Cube.rcoeff_true_eq_add K (fun S ↦ S.card ≤ d) {i} z
  have hAd : ∀ T, (A' T).totalDegree ≤ 1 := fun T ↦ Cube.totalDegree_rcoeff_le _ _ _ _
  have hAn : ∀ T, coeffNorm1 (A' T) ≤ N := fun T ↦ Cube.coeffNorm1_rcoeff_le _ _ _ _
  have hcd : c.totalDegree ≤ 1 := Cube.totalDegree_rcoeff_le _ _ _ _
  have hcn : coeffNorm1 c ≤ N := Cube.coeffNorm1_rcoeff_le _ _ _ _
  have had : a.totalDegree ≤ 1 := hAd {i}
  have han : coeffNorm1 a ≤ N := hAn {i}
  have h2c : coeffNorm1 (C 2 * c) ≤ 2 * N := by
    rw [coeffNorm1_C_mul, abs_two]
    linarith
  have h2a : coeffNorm1 (C 2 * a) ≤ 2 * N := by
    rw [coeffNorm1_C_mul, abs_two]
    linarith
  -- `e = a + 2c` and `g = c (2a - c)`.
  set e : R := a + C 2 * c with hedef
  have hed : e.totalDegree ≤ 1 :=
    (totalDegree_add_le_of_le had ((totalDegree_C_mul_le _ _).trans hcd)).trans_eq (max_self 1)
  have hen : coeffNorm1 e ≤ 3 * N := (coeffNorm1_add_le_of_le han h2c).trans_eq (by ring)
  set g : R := c * (C 2 * a - c) with hgdef
  have hgd : g.totalDegree ≤ 2 := (totalDegree_mul_le_of_le hcd
    ((totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans had) hcd).trans_eq
      (max_self 1))).trans (by norm_num)
  have hgn : coeffNorm1 g ≤ 3 * N ^ 2 :=
    (coeffNorm1_mul_le_of_le hcn (coeffNorm1_sub_le_of_le h2a hcn)).trans_eq (by ring)
  -- The sums of squares.
  have h₁ := Derives.of_isSumSq (k := 4) (q := 0) (Z := 9 * N ^ 4)
    (cubeSystem (ι → Bool)) (IsSumSq.sq g)
    ((totalDegree_pow_le_of_le 2 hgd).trans (by norm_num))
    ((coeffNorm1_pow_le_of_le hgn 2).trans_eq (by ring))
  have h₂ := Derives.of_isSumSq (k := 4) (q := 0) (Z := 6 * N ^ 4)
    (cubeSystem (ι → Bool))
    (isSumSq_C_mul (by norm_num : (0 : ℝ) ≤ 6) (IsSumSq.sq (a * c)))
    ((totalDegree_C_mul_le _ _).trans
      ((totalDegree_pow_le_of_le 2 (totalDegree_mul_le_of_le had hcd)).trans (by norm_num)))
    (by
      rw [coeffNorm1_C_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact (mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le
        (coeffNorm1_mul_le_of_le han hcn) 2) (by norm_num)).trans_eq (by ring))
  have hc : ((univ.erase ({i} : Finset ι)).card : ℝ) ≤ N := card_univ_erase_le {i}
  have h₃ := Derives.of_isSumSq (k := 4) (q := 0) (Z := 9 * N ^ 5)
    (cubeSystem (ι → Bool))
    (IsSumSq.sum (I := univ.erase {i}) fun T _ ↦ IsSumSq.sq (e * A' T))
    (totalDegree_finsetSum_le fun T _ ↦
      (totalDegree_pow_le_of_le 2 (totalDegree_mul_le_of_le hed (hAd T))).trans (by norm_num))
    ((coeffNorm1_sum_le_card_mul _ _ (b := 9 * N ^ 4) fun T _ ↦
      (coeffNorm1_pow_le_of_le (coeffNorm1_mul_le_of_le hen (hAn T)) 2).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)))
  -- The equality `-(a + 2c)² (∑_T A_T² - 1)`.
  have hI : Derives (cubeSystem (ι → Bool)) 4 0 (9 * N ^ 2 * 2)
      (-e ^ 2 * (∑ T, A' T ^ 2 - 1)) := by
    refine ((DerivesEq.sum_rcoeff_sq_sub_one K z).mul_left _).derives.mono ?_ ?_
    · have := totalDegree_pow_le_of_le 2 hed
      rw [totalDegree_neg]
      omega
    · rw [coeffNorm1_neg]
      exact mul_le_mul_of_nonneg_right ((coeffNorm1_pow_le_of_le hen 2).trans_eq (by ring))
        (by norm_num)
  refine ((((h₁.add h₂).add h₃).add hI).mono_size ?_).congr ?_
  · -- The size.
    have h4 : N ^ 4 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
    have h2 : N ^ 2 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  · -- The identity.
    have herase : ∑ T ∈ univ.erase {i}, (e * A' T) ^ 2 = e ^ 2 * (∑ T, A' T ^ 2 - a ^ 2) := by
      rw [sum_erase_eq_sub (mem_univ _), mul_sub, mul_sum]
      congr 1
      · exact sum_congr rfl fun T _ ↦ by ring
      · rw [hadef]
        ring
    rw [herase, hedef, hgdef]
    have hb : b = a - c := by rw [hab]; ring
    rw [hb]
    simp only [map_ofNat]
    ring

/-- **Bonami and the influence hypothesis** for the low part `b(z) = rcoeff K (|·| ≤ d) {i} z`,
`i ∈ K`, a function of degree at most `d - 1` of `z`: `E_z b(z)⁴ ≤ 9^{d-1} v²` (Bonami's lemma)
and `v² ≤ τ v`, from `Inf_i^{≤d}[f] ≤ τ`, where `v = ∑_{S ∩ K = {i}, |S| ≤ d} f̂(S)²`; so
`9^{d-1} τ v - E_z b(z)⁴ ≥ 0`, in degree `4`, with at most one hypothesis in each term of the proof,
and size
`7 · 81^{d-1} · 2^{4n}`: `τ v - v² = v (τ - Inf_i^{≤d}[f]) + v (Inf_i^{≤d}[f] - v)`. -/
private theorem certL {Sys : System (ι → Bool)} {K : Finset ι} {d : ℕ} {i : ι} (hi : i ∈ K)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hmem : C τ - Cube.lowInf d i ∈ Sys.ineq) :
    Derives Sys 4 1 (7 * 81 ^ (d - 1) * (2 ^ Fintype.card ι) ^ 4)
      (C ((9 : ℝ) ^ (d - 1) * τ) * ∑ S with S ∩ K = {i} ∧ S.card ≤ d, Cube.coeff S ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
          ∑ z, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4) := by
  set n := Fintype.card ι with hndef
  set N : ℝ := 2 ^ n with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  set β : ℝ := 9 ^ (d - 1) with hβdef
  have hβ1 : 1 ≤ β := one_le_pow₀ (by norm_num)
  set v : R := ∑ S with S ∩ K = {i} ∧ S.card ≤ d, Cube.coeff S ^ 2 with hvdef
  set rest : R := ∑ S with (i ∈ S ∧ S.card ≤ d) ∧ ¬ S ∩ K = {i}, Cube.coeff S ^ 2 with hrestdef
  have hrbd := Cube.totalDegree_sum_coeff_sq_le
    (fun S : Finset ι ↦ (i ∈ S ∧ S.card ≤ d) ∧ ¬ S ∩ K = {i})
  have hrbn := Cube.coeffNorm1_sum_coeff_sq_le
    (fun S : Finset ι ↦ (i ∈ S ∧ S.card ≤ d) ∧ ¬ S ∩ K = {i})
  have hibd := Cube.totalDegree_sum_coeff_sq_le (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d)
  have hibn := Cube.coeffNorm1_sum_coeff_sq_le (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d)
  have hvsos : IsSumSq v := IsSumSq.sum_sq _ _
  have hrsos : IsSumSq rest := IsSumSq.sum_sq _ _
  have hsplit : Cube.lowInf d i = v + rest := by
    rw [Cube.lowInf, ← sum_filter_add_sum_filter_not _ (fun S : Finset ι ↦ S ∩ K = {i}),
      filter_filter, filter_filter, hvdef, hrestdef]
    congr 1
    refine sum_congr (filter_congr fun S _ ↦ ?_) fun _ _ ↦ rfl
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      have : i ∈ S ∩ K := by rw [h3]; exact mem_singleton_self i
      exact (mem_inter.1 this).1
  -- Bonami's lemma for two copies of `b`.
  have hB0 := (Derives.bonami (ι := ι) 2 (fun _ ↦ d - 1)).subst
    (fun j : Fin 2 × Finset ι ↦ Cube.bcoeff K d i j.2) (e := 1)
    (fun j ↦ Cube.totalDegree_bcoeff_le _ _ _ _) (L := 1) le_rfl
    (fun j ↦ Cube.coeffNorm1_bcoeff_le _ _ _ _)
  have hB : Derives Sys 4 0 (4 * 81 ^ (d - 1) * N ^ 4)
      (C β * v ^ 2 - C N⁻¹ * ∑ z, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4) := by
    refine ((hB0.of_subset (by simp [System.subset_def])).mono (by norm_num) (le_of_eq ?_)).congr ?_
    · simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hNdef, hndef, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show (2 * ((2 : ℕ) : ℝ) - 1) = 3 by norm_num, show (81 : ℝ) = 3 ^ 4 by norm_num,
        ← pow_mul]
      ring_nf
    · simp only [map_sub, map_mul, map_sum, map_pow, aeval_C, aeval_X, algebraMap_eq,
        Fin.prod_univ_two, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Cube.sum_bcoeff_sq hi]
      simp only [Cube.sum_chi_bcoeff hi]
      have h9 : (C 2 * C ((2 : ℕ) : ℝ) - C 1 : R) ^ (2 * (d - 1)) = C β := by
        rw [← map_mul, ← map_sub, ← map_pow, hβdef, pow_mul]
        norm_num
      have h4 : ∑ x, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} x ^ 2 *
          Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} x ^ 2 =
          ∑ z, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4 :=
        sum_congr rfl fun z _ ↦ by ring
      rw [h9, ← hvdef, h4]
      congr 1
      ring
  -- The hypothesis `τ - Inf_i^{≤d}[f] ≥ 0` times `β v`, and `β v (Inf_i^{≤d}[f] - v)`.
  have hβ0 : 0 ≤ β := by linarith
  have hvd : v.totalDegree ≤ 2 :=
    Cube.totalDegree_sum_coeff_sq_le (fun S : Finset ι ↦ S ∩ K = {i} ∧ S.card ≤ d)
  have hvn : coeffNorm1 v ≤ N :=
    Cube.coeffNorm1_sum_coeff_sq_le (fun S : Finset ι ↦ S ∩ K = {i} ∧ S.card ≤ d)
  have hβv : coeffNorm1 (C β * v) ≤ β * N := by
    rw [coeffNorm1_C_mul, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left hvn hβ0
  have hβvd : (C β * v).totalDegree ≤ 2 := (totalDegree_C_mul_le _ _).trans hvd
  have hId : (C τ - Cube.lowInf d i).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; norm_num) hibd)
  have hIn : coeffNorm1 (C τ - Cube.lowInf d i) ≤ 2 * N := by
    refine (coeffNorm1_sub_le _ _).trans ?_
    rw [coeffNorm1_C, abs_of_nonneg hτ0]
    unfold Cube.lowInf
    linarith [hibn]
  have hH := (Derives.of_mem (k := 2) (q := 1) hmem hId).mul_left (isSumSq_C_mul hβ0 hvsos)
  have hS := Derives.of_isSumSq (k := 4) (q := 1) (Z := β * N ^ 2) Sys
    ((isSumSq_C_mul hβ0 hvsos).mul hrsos) ((totalDegree_mul_le_of_le hβvd hrbd).trans (by norm_num))
    ((coeffNorm1_mul_le_of_le hβv hrbn).trans_eq (by ring))
  refine (((hB.mono_width (by norm_num)).add (hH.mono_degree (by omega))).add hS).mono_size ?_
    |>.congr ?_
  · have h1 : coeffNorm1 (C β * v) * coeffNorm1 (C τ - Cube.lowInf d i) ≤ β * N * (2 * N) :=
      mul_le_mul hβv hIn (coeffNorm1_nonneg _) (by positivity)
    have h2 : β ≤ 81 ^ (d - 1) := by
      rw [hβdef]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    have h4 : β * N ^ 2 ≤ 81 ^ (d - 1) * N ^ 4 :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    linarith
  · rw [hsplit]
    simp only [map_mul]
    ring

/-- A filtered sum of squares as a weighted sum over all sets. -/
private theorem sum_filter_eq_sum_C (Q : Finset ι → Prop) [DecidablePred Q] :
    ∑ S with Q S, (Cube.coeff S : R) ^ 2 =
      ∑ S, C (if Q S then (1 : ℝ) else 0) * Cube.coeff S ^ 2 := by
  rw [sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> simp

/-- **Averaging over the fixed coordinates**:
`E_z ∑_{F T} rcoeff K P T z² = ∑_{F (S ∩ K), P S} f̂(S)²`. -/
private theorem avg_sq (K : Finset ι) (P F : Finset ι → Prop) [DecidablePred P]
    [DecidablePred F] :
    C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ z : ι → Bool, ∑ T with F T, Cube.rcoeff K P T z ^ 2 =
      ∑ S, C (if F (S ∩ K) ∧ P S then (1 : ℝ) else 0) * Cube.coeff S ^ 2 := by
  have h : ∀ T, ∑ z : ι → Bool, Cube.rcoeff K P T z ^ 2 =
      C (2 ^ Fintype.card ι) * ∑ S with S ∩ K = T ∧ P S, Cube.coeff S ^ 2 := fun T ↦ by
    have := Cube.sum_rcoeff_mul_rcoeff K P P T
    simp only [← sq, and_self] at this
    exact this
  rw [sum_comm, sum_congr rfl fun T _ ↦ h T, ← mul_sum, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (by positivity), C_1, one_mul, sum_sum_inter K F P (fun S ↦ Cube.coeff S ^ 2),
    sum_filter_eq_sum_C]

/-- **Averaging the singleton coefficients**:
`E_z ∑ᵢ rcoeff K P {i} z² = ∑_{|S ∩ K| = 1, P S} f̂(S)²`. -/
private theorem avg_sq_singleton (K : Finset ι) (P : Finset ι → Prop) [DecidablePred P] :
    C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ z : ι → Bool, ∑ i, Cube.rcoeff K P {i} z ^ 2 =
      ∑ S, C (if (S ∩ K).card = 1 ∧ P S then (1 : ℝ) else 0) * Cube.coeff S ^ 2 := by
  have h : ∀ z : ι → Bool, ∑ i, Cube.rcoeff K P {i} z ^ 2 =
      ∑ T with T.card = 1, Cube.rcoeff K P T z ^ 2 := fun z ↦ by
    rw [univ_filter_card_eq, sum_powersetCard_one]
  simp_rw [h]
  exact avg_sq K P (fun T ↦ T.card = 1)

/-- `∑_{i ∈ K} ∑_{S ∩ K = {i}, Q S} f̂(S)² = ∑_{|S ∩ K| = 1, Q S} f̂(S)²`. -/
private theorem sum_singleton_trace (K : Finset ι) (Q : Finset ι → Prop) [DecidablePred Q] :
    ∑ i ∈ K, ∑ S with S ∩ K = {i} ∧ Q S, (Cube.coeff S : R) ^ 2 =
      ∑ S, C (if (S ∩ K).card = 1 ∧ Q S then (1 : ℝ) else 0) * Cube.coeff S ^ 2 := by
  rw [sum_subset (subset_univ K) fun i _ hi ↦ sum_eq_zero fun S hS ↦ by
    have h := (mem_filter.1 hS).2.1
    have : i ∈ S ∩ K := by rw [h]; exact mem_singleton_self i
    exact absurd (mem_inter.1 this).2 hi]
  have h := sum_powersetCard_one univ fun T ↦ ∑ S with S ∩ K = T ∧ Q S, (Cube.coeff S : R) ^ 2
  rw [← univ_filter_card_eq] at h
  rw [← h, sum_sum_inter, sum_filter_eq_sum_C]

/-- The coefficient of `f̂(S)²` in the certificate for a set `K` of live coordinates:
`6 [|S ∩ K| ≥ 2] - [|S ∩ K| = 1] + B [|S ∩ K| = 1, |S| > d] + c [|S ∩ K| = 1, |S| ≤ d]`. -/
private noncomputable def gK (K : Finset ι) (d : ℕ) (B c : ℝ) (S : Finset ι) : ℝ :=
  6 * (if 2 ≤ (S ∩ K).card then 1 else 0) - (if (S ∩ K).card = 1 then 1 else 0) +
    B * (if (S ∩ K).card = 1 ∧ ¬ S.card ≤ d then 1 else 0) +
    c * (if (S ∩ K).card = 1 ∧ S.card ≤ d then 1 else 0)

/-- **The certificate for one set `K` of live coordinates**, `K ∩ J = ∅`: averaging over the fixed
coordinates `z` twice the FKN inequality for the restriction (`certP`) and the transfer for each
singleton (`certQ`), whose terms `4 b c` average to `0`, and adding Bonami with the influence
hypothesis (`certL`) gives `∑_S gK(S) f̂(S)² ≥ 0` with
`gK(S) = 6 [|S ∩ K| ≥ 2] - [|S ∩ K| = 1] + 8 [|S ∩ K| = 1, |S| > d] +
9^{d-1} τ [|S ∩ K| = 1, |S| ≤ d]`, in degree `4`, with at most one hypothesis in each
term of the proof. -/
private theorem certG {J K : Finset ι} (hK : K ⊆ univ \ J) {d : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    Derives ((cubeSystem (ι → Bool)) ∪
        System.ineqs ((fun i ↦ C τ - Cube.lowInf d i) '' ↑(univ \ J))) 4 1
      (2 * (521 * (2 ^ Fintype.card ι) ^ 5) + Fintype.card ι * (42 * (2 ^ Fintype.card ι) ^ 5) +
        Fintype.card ι * (7 * 81 ^ (d - 1) * (2 ^ Fintype.card ι) ^ 4))
      (∑ S, C (gK K d 8 (9 ^ (d - 1) * τ) S) * Cube.coeff S ^ 2) := by
  set n := Fintype.card ι with hndef
  set N : ℝ := 2 ^ n with hNdef
  have hNpos : 0 < N := by positivity
  set Sys : System (ι → Bool) := (cubeSystem (ι → Bool)) ∪
    System.ineqs ((fun i ↦ C τ - Cube.lowInf d i) '' ↑(univ \ J)) with hSys
  have hsub : (cubeSystem (ι → Bool)) ⊆ Sys := System.subset_union_left
  have hmem : ∀ i ∈ K, C τ - Cube.lowInf d i ∈ Sys.ineq := fun i hi ↦
    Set.mem_union_right _ (Set.mem_image_of_mem _ (Finset.mem_coe.2 (hK hi)))
  have hcardX : ((univ : Finset (ι → Bool)).card : ℝ) = N := by simp [hNdef, hndef]
  have hKn : (K.card : ℝ) ≤ n := by exact_mod_cast card_le_univ K
  have hPQ : ∀ z ∈ (univ : Finset (ι → Bool)), Derives Sys 4 1
      (2 * (521 * N ^ 5) + ∑ _i ∈ K, 42 * N ^ 5) _ := fun z _ ↦
    ((((certP K z).C_mul (c := 2) (by norm_num)).add (Derives.sum K fun i _ ↦
      certQ K z d i)).of_subset hsub).mono_width (by norm_num)
  have hGP := (Derives.sum univ hPQ).C_mul (inv_nonneg.2 hNpos.le)
  have hGL := Derives.sum K fun i hi ↦ certL hi hτ0 hτ1 (hmem i hi)
  refine ((hGP.add hGL).mono_size ?_).congr ?_
  · simp only [sum_const, nsmul_eq_mul, hcardX, ← hndef, ← hNdef]
    have e : N⁻¹ * (N * (2 * (521 * N ^ 5) + K.card * (42 * N ^ 5))) =
        2 * (521 * N ^ 5) + K.card * (42 * N ^ 5) := by
      field_simp
    rw [e]
    have hZQ : 0 ≤ 42 * N ^ 5 := by positivity
    have hZL : 0 ≤ 7 * 81 ^ (d - 1) * N ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right hKn hZQ
    have := mul_le_mul_of_nonneg_right hKn hZL
    linarith
  · have h4 : ∀ z, ∑ i, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 4 =
        ∑ i ∈ K, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 4 := fun z ↦
      (sum_subset (subset_univ K) fun i _ hi ↦ by
        rw [Cube.rcoeff_of_not_subset (by simpa using hi)]
        ring).symm
    have h2 : ∀ z, ∑ i ∈ K, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 2 =
        ∑ i, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 2 := fun z ↦
      sum_subset (subset_univ K) fun i _ hi ↦ by
        rw [Cube.rcoeff_of_not_subset (by simpa using hi)]
        ring
    have hc2 : ∀ z, ∑ i ∈ K, Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z ^ 2 =
        ∑ i, Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z ^ 2 := fun z ↦
      sum_subset (subset_univ K) fun i _ hi ↦ by
        rw [Cube.rcoeff_of_not_subset (by simpa using hi)]
        ring
    have e1 : ∀ z, C 2 * (3 * ∑ T with 2 ≤ T.card, Cube.rcoeff K (fun _ ↦ True) T z ^ 2 +
        ∑ i, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 4 -
        ∑ i, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 2) +
        ∑ i ∈ K, (Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4 +
          Cube.rcoeff K (fun _ ↦ True) {i} z ^ 2 +
          8 * Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z ^ 2 -
          2 * Cube.rcoeff K (fun _ ↦ True) {i} z ^ 4 +
          4 * (Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z *
            Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z)) =
        6 * ∑ T with 2 ≤ T.card, Cube.rcoeff K (fun _ ↦ True) T z ^ 2 -
          ∑ i, Cube.rcoeff K (fun _ ↦ True) {i} z ^ 2 +
          ∑ i ∈ K, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4 +
          8 * ∑ i, Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z ^ 2 +
          4 * ∑ i ∈ K, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z *
            Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z := fun z ↦ by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [h4 z, h2 z, hc2 z]
      simp only [map_ofNat]
      ring
    have hswap : ∑ z : ι → Bool, ∑ i ∈ K, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4 =
        ∑ i ∈ K, ∑ z, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z ^ 4 := sum_comm
    have hcross : ∑ z : ι → Bool, ∑ i ∈ K, Cube.rcoeff K (fun S ↦ S.card ≤ d) {i} z *
        Cube.rcoeff K (fun S ↦ ¬ S.card ≤ d) {i} z = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i _ ↦ ?_
      rw [Cube.sum_rcoeff_mul_rcoeff, filter_false_of_mem fun S _ h ↦ h.2.2 h.2.1, sum_empty,
        mul_zero]
    have E1 := avg_sq K (fun _ ↦ True) (fun T ↦ 2 ≤ T.card)
    have E2 := avg_sq_singleton K (fun _ ↦ True)
    have E3 := avg_sq_singleton K (fun S ↦ ¬ S.card ≤ d)
    have E4 := sum_singleton_trace K (fun S ↦ S.card ≤ d)
    simp only [and_true] at E1 E2
    have htarget : ∑ S, C (gK K d 8 (9 ^ (d - 1) * τ) S) * (Cube.coeff S : R) ^ 2 =
        6 * ∑ S, C (if 2 ≤ (S ∩ K).card then (1 : ℝ) else 0) * Cube.coeff S ^ 2 -
          ∑ S, C (if (S ∩ K).card = 1 then (1 : ℝ) else 0) * Cube.coeff S ^ 2 +
          8 * ∑ S, C (if (S ∩ K).card = 1 ∧ ¬ S.card ≤ d then (1 : ℝ) else 0) *
            Cube.coeff S ^ 2 +
          C (9 ^ (d - 1) * τ) *
            ∑ S, C (if (S ∩ K).card = 1 ∧ S.card ≤ d then (1 : ℝ) else 0) * Cube.coeff S ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun S _ ↦ ?_
      simp only [gK, map_add, map_sub, map_mul, map_ofNat]
      ring
    rw [sum_congr rfl fun z _ ↦ e1 z, htarget, ← E1, ← E2, ← E3, ← E4]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, map_mul]
    rw [hswap, hcross, hNdef, hndef]
    ring

omit [Fintype ι] in
/-- `gK` for a set `S` of size at most `d`: `6 [|S ∩ K| ≥ 2] - (1 - c) [|S ∩ K| = 1]`. -/
private theorem gK_low {K S : Finset ι} {d : ℕ} (hS : S.card ≤ d) (B c : ℝ) :
    gK K d B c S = -((1 - c) * (if (S ∩ K).card = 1 then 1 else 0) -
      6 * (if 2 ≤ (S ∩ K).card then 1 else 0)) := by
  simp only [gK, hS, not_true_eq_false, and_false, and_true, ↓reduceIte]
  split_ifs <;> ring

omit [Fintype ι] in
/-- `gK` for a set `S` of size more than `d`: `6 [|S ∩ K| ≥ 2] + (B - 1) [|S ∩ K| = 1]`. -/
private theorem gK_high {K S : Finset ι} {d : ℕ} (hS : ¬ S.card ≤ d) (B c : ℝ) :
    gK K d B c S = 6 * (if 2 ≤ (S ∩ K).card then 1 else 0) +
      (B - 1) * (if (S ∩ K).card = 1 then 1 else 0) := by
  simp only [gK, hS, not_false_eq_true, and_true, and_false, ↓reduceIte]
  split_ifs <;> ring

omit [Fintype ι] in
private theorem gK_ge {K S : Finset ι} {d : ℕ} {B c : ℝ} (hB : 0 ≤ B) (hc0 : 0 ≤ c) :
    -1 ≤ gK K d B c S := by
  by_cases hS : S.card ≤ d
  · rw [gK_low hS]
    split_ifs <;> nlinarith
  · rw [gK_high hS]
    split_ifs <;> nlinarith

omit [Fintype ι] in
private theorem gK_high_le {K S : Finset ι} {d : ℕ} (hS : ¬ S.card ≤ d) (B c : ℝ) :
    gK K d B c S ≤ max 6 (B - 1) := by
  rw [gK_high hS]
  have h1 := le_max_left 6 (B - 1)
  have h2 := le_max_right 6 (B - 1)
  split_ifs with h3 h4 <;> first | omega | linarith

/-- The size bound of `SoS.Derives.kindler_safra`, as an inequality between reals. -/
private theorem size_bound {N E n d δ κ Cst : ℝ} (hN1 : 1 ≤ N) (hE1 : 1 ≤ E) (hn0 : 0 ≤ n)
    (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hκ : κ = δ ^ 2 / (d * (δ + 3)))
    (hCst : Cst = 7 * d * (δ + 3) / δ ^ 2) :
    κ⁻¹ * (2 * (521 * N ^ 5) + n * (42 * N ^ 5) + n * (7 * E * N ^ 4)) + N * (Cst + κ⁻¹) ≤
      4400 * d * (n + 1) * E * N ^ 5 / δ ^ 2 := by
  have hN5 : N ^ 4 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN15 : N ≤ N ^ 5 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN50 : 0 < N ^ 5 := by positivity
  set P : ℝ := (n + 1) * E * N ^ 5 with hP
  have hnE : 1 ≤ (n + 1) * E := by nlinarith
  have hP1 : N ^ 5 ≤ P := by
    have := mul_le_mul_of_nonneg_right hnE hN50.le
    linarith
  have hPu : n * N ^ 5 ≤ P := by
    have : n ≤ (n + 1) * E := by nlinarith
    have := mul_le_mul_of_nonneg_right this hN50.le
    linarith
  have hPv : n * E * N ^ 4 ≤ P := by
    have h1 : n * E * N ^ 4 ≤ n * E * N ^ 5 := mul_le_mul_of_nonneg_left hN5 (by positivity)
    have h2 : n * E * N ^ 5 ≤ (n + 1) * E * N ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        hN50.le
    linarith
  set ZG : ℝ := 2 * (521 * N ^ 5) + n * (42 * N ^ 5) + n * (7 * E * N ^ 4) with hZGdef
  have hZG0 : 0 ≤ ZG := by positivity
  have hZG : ZG ≤ 1091 * P := by
    have e : ZG = 1042 * N ^ 5 + 42 * (n * N ^ 5) + 7 * (n * E * N ^ 4) := by
      rw [hZGdef]
      ring
    rw [e]
    linarith
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hκb : κ⁻¹ ≤ 4 * d / δ ^ 2 := by
    rw [hκ, inv_div]
    exact (div_le_div_iff_of_pos_right hδ2).2 (by nlinarith)
  have hκ0 : 0 ≤ κ⁻¹ := by rw [hκ, inv_div]; positivity
  have hCb : Cst ≤ 28 * d / δ ^ 2 := by
    rw [hCst]
    exact (div_le_div_iff_of_pos_right hδ2).2 (by nlinarith)
  have hC0 : 0 ≤ Cst := by rw [hCst]; positivity
  set Q : ℝ := d * P / δ ^ 2 with hQ
  have s1 : κ⁻¹ * ZG ≤ 4364 * Q :=
    calc κ⁻¹ * ZG ≤ 4 * d / δ ^ 2 * (1091 * P) := mul_le_mul hκb hZG hZG0 (by positivity)
      _ = 4364 * Q := by rw [hQ]; ring
  have s2 : N * (Cst + κ⁻¹) ≤ 32 * Q :=
    calc N * (Cst + κ⁻¹) ≤ P * (28 * d / δ ^ 2 + 4 * d / δ ^ 2) :=
          mul_le_mul (hN15.trans hP1) (add_le_add hCb hκb) (by positivity) (by positivity)
      _ = 32 * Q := by rw [hQ]; ring
  have e : 4400 * d * (n + 1) * E * N ^ 5 / δ ^ 2 = 4400 * Q := by
    rw [hQ, hP]
    ring
  rw [e]
  have hQ0 : 0 ≤ Q := by positivity
  linarith

/-- The coefficient `e(S) = Cst [|S| > d] - [S ⊄ J, |S| ≤ d] - ĝ(S) / κ` of `f̂(S)²` in the
remainder of `SoS.Derives.kindler_safra`, for the averaged coefficient `ĝ(S) = ∑_K w_K gK(S)` over
the random sets `K ⊆ ι \ J` of live coordinates: `0 ≤ e(S) ≤ Cst + 1/κ`. -/
private theorem remainder_bounds {J : Finset ι} {d : ℕ} (hd : 1 ≤ d) {c δ p κ Cst : ℝ}
    (hc0 : 0 ≤ c) (hc : 1 - c = δ) (hδ0 : 0 < δ) (hp : p = δ / (d * (δ + 3)))
    (hκ : κ = δ ^ 2 / (d * (δ + 3))) (hCst : Cst = 7 * d * (δ + 3) / δ ^ 2) (S : Finset ι) :
    0 ≤ Cst * (if d < S.card then 1 else 0) - (if ¬ S ⊆ J ∧ S.card ≤ d then 1 else 0) -
        κ⁻¹ * ∑ K ∈ (univ \ J).powerset, weight (univ \ J) K p * gK K d 8 c S ∧
      Cst * (if d < S.card then 1 else 0) - (if ¬ S ⊆ J ∧ S.card ≤ d then 1 else 0) -
        κ⁻¹ * ∑ K ∈ (univ \ J).powerset, weight (univ \ J) K p * gK K d 8 c S ≤ Cst + κ⁻¹ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    nlinarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκinv : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ0.le
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hw1 : ∑ K ∈ (univ \ J).powerset, weight (univ \ J) K p = 1 := sum_weight _ p
  have hwnn : ∀ K, 0 ≤ weight (univ \ J) K p := weight_nonneg hp0 hp1 _
  set g := ∑ K ∈ (univ \ J).powerset, weight (univ \ J) K p * gK K d 8 c S with hg
  have hg_ge : -1 ≤ g :=
    calc (-1 : ℝ) = ∑ K ∈ (univ \ J).powerset, weight (univ \ J) K p * (-1) := by
          rw [← sum_mul, hw1]; ring
      _ ≤ g := sum_le_sum fun K _ ↦ mul_le_mul_of_nonneg_left (gK_ge (by norm_num) hc0) (hwnn K)
  have h2 := mul_le_mul_of_nonneg_left hg_ge hκinv
  by_cases hS : S.card ≤ d
  · rw [ite_eq_right (by omega : ¬ d < S.card)]
    by_cases hJ : S ⊆ J
    · have h0 : g = 0 := sum_eq_zero fun K hK ↦ by
        have hSK : S ∩ K = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx ↦ ?_
          exact (mem_sdiff.1 (mem_powerset.1 hK (mem_inter.1 hx).2)).2 (hJ (mem_inter.1 hx).1)
        rw [gK_low hS, hSK]
        simp
      rw [ite_eq_right fun h ↦ h.1 hJ, h0]
      constructor <;> linarith
    · have hr1 : 1 ≤ (S ∩ (univ \ J)).card := by
        obtain ⟨x, hxS, hxJ⟩ := not_subset.1 hJ
        exact card_pos.2 ⟨x, mem_inter.2 ⟨hxS, mem_sdiff.2 ⟨mem_univ x, hxJ⟩⟩⟩
      have hrd : (S ∩ (univ \ J)).card ≤ d := (card_le_card inter_subset_left).trans hS
      have hlb := le_sum_weight (O := univ \ J) (S := S) (c := 3) hd hδ0 (by norm_num) hr1 hrd
      rw [← hp, ← hκ] at hlb
      set X := ∑ K ∈ (univ \ J).powerset, weight (univ \ J) K p *
        (δ * (if (S ∩ K).card = 1 then 1 else 0) - 2 * 3 * (if 2 ≤ (S ∩ K).card then 1 else 0))
        with hX
      have hgX : g = -X := by
        rw [hg, hX, ← sum_neg_distrib]
        refine sum_congr rfl fun K _ ↦ ?_
        rw [gK_low hS, hc]
        ring
      have h3 := mul_le_mul_of_nonneg_left hlb hκinv
      rw [inv_mul_cancel₀ hκ0.ne'] at h3
      rw [ite_eq_left ⟨hJ, hS⟩]
      rw [hgX] at h2 ⊢
      constructor <;> linarith
  · have hle : g ≤ 7 :=
      calc g ≤ ∑ K ∈ (univ \ J).powerset, weight (univ \ J) K p * 7 :=
            sum_le_sum fun K _ ↦ mul_le_mul_of_nonneg_left
              ((gK_high_le hS _ _).trans (by norm_num)) (hwnn K)
        _ = 7 := by rw [← sum_mul, hw1, one_mul]
    have hCκ : κ⁻¹ * 7 ≤ Cst := by
      rw [hκ, inv_div, hCst]
      exact le_of_eq (by field_simp)
    have h1 := mul_le_mul_of_nonneg_left hle hκinv
    rw [ite_eq_left (by omega : d < S.card), ite_eq_right fun h ↦ hS h.2]
    constructor <;> linarith

end KindlerSafra

namespace Derives

open KindlerSafra in
/-- **The Kindler–Safra theorem**: for a function `f` with values `±1` on the hypercube `ι → Bool`,
given by its truth table `f(x) = X x`, a set `J` of coordinates, `d ≥ 1`, and `0 ≤ τ` with
`9^{d-1} τ < 1`, writing `δ = 1 - 9^{d-1} τ`,
`{f(x)² = 1}ₓ ∪ {Inf_i^{≤d}[f] ≤ τ}_{i ∉ J} ⊢
∑_{S ⊄ J, |S| ≤ d} f̂(S)² ≤ (7 d (δ + 3) / δ²) ∑_{|S| > d} f̂(S)²`, in degree `4`, with at most
one hypothesis in each term of the proof, and size `4400 d (n + 1) 81^{d-1} 32^n / δ²`, `n = |ι|`.

No SoS source found; classical [KS04, Theorem 3]. -/
theorem kindler_safra (J : Finset ι) {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : (9 : ℝ) ^ (d - 1) * τ < 1) :
    Derives ((cubeSystem (ι → Bool)) ∪
        System.ineqs ((fun i ↦ C τ - Cube.lowInf d i) '' ↑(univ \ J))) 4 1
      (4400 * d * (Fintype.card ι + 1) * 81 ^ (d - 1) * 32 ^ Fintype.card ι /
        (1 - 9 ^ (d - 1) * τ) ^ 2)
      (C (7 * d * (4 - 9 ^ (d - 1) * τ) / (1 - 9 ^ (d - 1) * τ) ^ 2) *
          ∑ S with d < S.card, Cube.coeff S ^ 2 -
        ∑ S with ¬ S ⊆ J ∧ S.card ≤ d, Cube.coeff S ^ 2) := by
  set n := Fintype.card ι with hndef
  set N : ℝ := 2 ^ n with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  set β : ℝ := 9 ^ (d - 1) with hβdef
  have hβ1 : 1 ≤ β := one_le_pow₀ (by norm_num)
  set δ : ℝ := 1 - β * τ with hδdef
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by nlinarith
  have hτ1 : τ ≤ 1 := by nlinarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set p : ℝ := δ / (d * (δ + 3)) with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hpdef, div_le_one (by positivity)]
    nlinarith
  set κ : ℝ := δ ^ 2 / (d * (δ + 3)) with hκdef
  have hκ0 : 0 < κ := by positivity
  set Cst : ℝ := 7 * d * (4 - β * τ) / δ ^ 2 with hCst
  have hCst' : Cst = 7 * d * (δ + 3) / δ ^ 2 := by
    rw [hCst, hδdef]
    ring_nf
  set O : Finset ι := univ \ J with hOdef
  set c : ℝ := β * τ with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc : 1 - c = δ := by rw [hcdef, hδdef]
  -- The averaged certificate.
  have hAvg := Derives.sum O.powerset fun K hK ↦
    (certG (J := J) (K := K) (mem_powerset.1 hK) (d := d) hτ0 hτ1).C_mul
      (weight_nonneg hp0 hp1 O K)
  simp only [← hβdef, ← hcdef, ← hndef, ← hNdef] at hAvg
  have hw1 : ∑ K ∈ O.powerset, weight O K p = 1 := sum_weight O p
  set ghat : Finset ι → ℝ := fun S ↦ ∑ K ∈ O.powerset, weight O K p * gK K d 8 c S
    with hghat
  set tgt : Finset ι → ℝ := fun S ↦
    Cst * (if d < S.card then 1 else 0) - (if ¬ S ⊆ J ∧ S.card ≤ d then 1 else 0) with htgt
  set e : Finset ι → ℝ := fun S ↦ tgt S - κ⁻¹ * ghat S with hedef
  have hκinv : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ0.le
  have he : ∀ S, 0 ≤ e S ∧ e S ≤ Cst + κ⁻¹ := remainder_bounds hd hc0 hc hδ0 hpdef hκdef hCst'
  -- The diagonal remainder `∑_S e(S) f̂(S)²`.
  have hdiag : Derives ((cubeSystem (ι → Bool)) ∪
      System.ineqs ((fun i ↦ C τ - Cube.lowInf d i) '' ↑O)) 4 1 (N * (Cst + κ⁻¹))
      (∑ S, C (e S) * Cube.coeff S ^ 2) :=
    Derives.sum_C_mul_coeff_sq _ (by norm_num) 1 he
  refine (((hAvg.C_mul hκinv).add hdiag).mono_size ?_).congr ?_
  · -- The size.
    rw [← sum_mul, hw1, one_mul]
    have h32 : (32 : ℝ) ^ n = N ^ 5 := by
      rw [hNdef, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h32]
    exact size_bound hN1 (one_le_pow₀ (by norm_num)) (Nat.cast_nonneg n) hd1 hδ0 hδ1 hκdef hCst'
  · -- The identity.
    have hpoly : ∑ K ∈ O.powerset, C (weight O K p) *
        ∑ S, C (gK K d 8 c S) * (Cube.coeff S : MvPolynomial (ι → Bool) ℝ) ^ 2 =
        ∑ S, C (ghat S) * Cube.coeff S ^ 2 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [hghat]
      simp only [map_sum, map_mul, sum_mul]
      exact sum_congr rfl fun K _ ↦ by ring
    rw [hpoly, sum_filter_eq_sum_C (fun S ↦ d < S.card),
      sum_filter_eq_sum_C (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ d), mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [hedef, htgt, map_sub, map_mul]
    ring

end Derives

end SoS
