/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Döbler–Peccati's combinatorial constant `C_d`

Döbler and Peccati (arXiv:1603.00804v4, §4, proof of Prop. 2.9, (46)–(50)) bound the fourth
moment remainder of a degenerate U-statistic of order `d` with a constant `C_d` that counts
"shadows" of quadruples of `d`-sets. A *`d`-shadow of size `r`* is a quadruple
`F = (F₁, F₂, F₃, F₄)` of `d`-subsets of `{1, …, r}`; those induced by the quadruples of their set
`T` are the ones in which every point lies in at least two of the `F_l` and some point lies in at
least three (`IsTShadow`). Their union is then `{1, …, r}` (`IsTShadow.biUnion_eq_univ`) and
`d ≤ r ≤ 2d - 1` (`IsTShadow.le_and_lt`). The symmetric
group `S_r` acts by `σ • F = (σ(F_l))_l`, and `γ(F)` is the order of the stabiliser of `F`.
Equation (50) of arXiv:1603.00804v4 defines `C_d = d! (d-1)! ∑_j γ(F_j)⁻¹`, the sum running
over representatives `F_j` of the orbits of all sizes `r` (`dpConstant`).

By the orbit–stabiliser theorem the sum over the orbits of size `r` is `N_r / r!`, where `N_r` is
the number of shadows of size `r` (`dpConstant_eq_sum_card`). We count `N_r` through the columns
of `F`: the point `j` gives the set `c_j = {l | j ∈ F_l}` of at least two indices, and `N_r` is the
number of words `c : Fin r → {a ⊆ Fin 4 | 2 ≤ |a|}` in which each index `l` occurs `d` times (for
`r < 2d` the point of degree three is automatic). That number is a coefficient of
`(∑_{|a| ≥ 2} x^a)^r`; substituting `x_l = B^{R^l}` with `R = 2d` and `B = 11^r + 1` turns it into
a base-`B` digit of a natural number (`card_tShadows`), which the kernel computes with its
arbitrary-precision arithmetic.

Döbler–Peccati remark that a finer case analysis lets one take `C_2 = 13`. The orbit sum in
arXiv:1603.00804v4, equation (50), gives `C_2 = 19`, the value computed here.

## Main results

* `dpConstant`: the orbit sum of inverse stabiliser orders in arXiv:1603.00804v4, equation (50);
* `dpConstant_eq_finsum_pointwise`: the same sum over the orbits of `S_r` on all quadruples of
  subsets (Mathlib's pointwise action), restricted to the shadows;
* `dpConstant_eq_sum_card`: `C_d = d! (d-1)! ∑_{r=d}^{2d-1} N_r / r!`;
* `card_tShadows`: `N_r = dpCount d r` for `r < 2d`, a closed form the kernel evaluates;
* `dpConstant_one`, …, `dpConstant_ten`: `C_1 = 1`, `C_2 = 19`, `C_3 = 353`, `C_4 = 7812`,
  `C_5 = 208179`, `C_6 = 6511503`, `C_7 = 232743867`, `C_8 = 9305354544`,
  `C_9 = 409491735591`, `C_10 = 19594177222377`;
* `factorial_le_dpConstant`: `(d-1)! ≤ C_d` for `d ≥ 1`;
* `centralBinom_coeff_lt_dpConstant`: `6(2k-1)(binom(2k-2, k-1) + 2) < 12 (C_k + 2k)` for
  every `k ≥ 1`, derived here from the orbit sum.

## References

* C. Döbler, G. Peccati, *Quantitative de Jong theorems in any dimension*, Electron. J. Probab.
  22 (2017), paper no. 2, doi:10.1214/16-EJP19.
-/

@[expose] public section

open Finset
open scoped Nat Pointwise

namespace ProbabilityTheory.DoblerPeccati

/-! ### Shadows and the action of `S_r` -/

/-- The number of the sets `F l` that contain the point `j`. -/
def shadowDeg {r : ℕ} (F : Fin 4 → Finset (Fin r)) (j : Fin r) : ℕ :=
  #{l | j ∈ F l}

/-- `F` is a `d`-shadow of size `r` induced by a quadruple of Döbler–Peccati's set `T`: its four
sets have `d` elements, every point lies in at least two of them and some point in at least
three. -/
def IsTShadow (d r : ℕ) (F : Fin 4 → Finset (Fin r)) : Prop :=
  (∀ l, #(F l) = d) ∧ (∀ j, 2 ≤ shadowDeg F j) ∧ ∃ j, 3 ≤ shadowDeg F j

instance (d r : ℕ) : DecidablePred (IsTShadow d r) := fun F =>
  inferInstanceAs (Decidable ((∀ l, #(F l) = d) ∧ (∀ j, 2 ≤ shadowDeg F j) ∧
    ∃ j, 3 ≤ shadowDeg F j))

/-- The shadows of size `r`. -/
def tShadows (d r : ℕ) : Finset (Fin 4 → Finset (Fin r)) :=
  {F | IsTShadow d r F}

/-- A shadow covers `{1, …, r}`. -/
theorem IsTShadow.biUnion_eq_univ {d r : ℕ} {F : Fin 4 → Finset (Fin r)}
    (hF : IsTShadow d r F) : univ.biUnion F = univ := by
  refine eq_univ_of_forall fun j => ?_
  obtain ⟨l, hl⟩ := card_pos.1 (lt_of_lt_of_le two_pos (hF.2.1 j))
  exact mem_biUnion.2 ⟨l, mem_univ _, (mem_filter.1 hl).2⟩

/-- Double counting of the incidences of a quadruple of sets. -/
theorem sum_card_eq_sum_shadowDeg {r : ℕ} (F : Fin 4 → Finset (Fin r)) :
    ∑ l, #(F l) = ∑ j, shadowDeg F j := by
  calc ∑ l, #(F l) = ∑ l, ∑ j, if j ∈ F l then 1 else 0 := by simp
    _ = ∑ j, ∑ l, if j ∈ F l then 1 else 0 := sum_comm
    _ = ∑ j, shadowDeg F j := by simp [shadowDeg, sum_boole]

/-- A shadow of size `r` has `d ≤ r ≤ 2d - 1`. -/
theorem IsTShadow.le_and_lt {d r : ℕ} {F : Fin 4 → Finset (Fin r)} (hF : IsTShadow d r F) :
    d ≤ r ∧ r < 2 * d := by
  obtain ⟨h1, h2, j, hj⟩ := hF
  refine ⟨h1 0 ▸ (card_le_univ _).trans (by simp), ?_⟩
  have hsum := sum_card_eq_sum_shadowDeg F
  simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have he := add_sum_erase univ (shadowDeg F) (mem_univ j)
  have h3 : #(univ.erase j) * 2 ≤ ∑ i ∈ univ.erase j, shadowDeg F i := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun i _ => h2 i
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
  have hr : 1 ≤ r := Fin.pos j
  have : (r - 1) * 2 + 3 ≤ 4 * d := by omega
  omega

/-- A permutation of the points acts on each of the four sets. -/
def permShadow {r : ℕ} (σ : Equiv.Perm (Fin r)) (F : Fin 4 → Finset (Fin r)) :
    Fin 4 → Finset (Fin r) :=
  fun l => (F l).map σ.toEmbedding

theorem shadowDeg_permShadow {r : ℕ} (σ : Equiv.Perm (Fin r)) (F : Fin 4 → Finset (Fin r))
    (j : Fin r) : shadowDeg (permShadow σ F) (σ j) = shadowDeg F j := by
  simp [shadowDeg, permShadow]

theorem isTShadow_permShadow {d r : ℕ} (σ : Equiv.Perm (Fin r)) {F : Fin 4 → Finset (Fin r)}
    (hF : IsTShadow d r F) : IsTShadow d r (permShadow σ F) := by
  obtain ⟨h1, h2, j, hj⟩ := hF
  refine ⟨fun l => by simp [permShadow, h1 l], σ.forall_congr_right.1 fun j => ?_,
    σ j, ?_⟩ <;> rw [shadowDeg_permShadow]
  exacts [h2 j, hj]

/-- The shadows of size `r`, as a type. -/
def TShadow (d r : ℕ) : Type := {F : Fin 4 → Finset (Fin r) // IsTShadow d r F}

instance (d r : ℕ) : Fintype (TShadow d r) := inferInstanceAs (Fintype (Subtype _))

instance (d r : ℕ) : SMul (Equiv.Perm (Fin r)) (TShadow d r) :=
  ⟨fun σ F => ⟨permShadow σ F.val, isTShadow_permShadow σ F.property⟩⟩

theorem TShadow.smul_val {d r : ℕ} (σ : Equiv.Perm (Fin r)) (F : TShadow d r) :
    (σ • F).val = permShadow σ F.val := rfl

/-- The symmetric group `S_r` acts on the shadows of size `r` by `σ • F = (σ(F_l))_l`. -/
instance (d r : ℕ) : MulAction (Equiv.Perm (Fin r)) (TShadow d r) where
  one_smul F := Subtype.ext <| by
    rw [TShadow.smul_val]; funext l; ext j; simp [permShadow, ← Equiv.Perm.inv_def]
  mul_smul σ τ F := Subtype.ext <| by
    rw [TShadow.smul_val, TShadow.smul_val, TShadow.smul_val]; funext l; ext j
    simp [permShadow, ← Equiv.Perm.inv_def, Equiv.Perm.mul_apply]

/-! ### The orbit sum and the orbit–stabiliser theorem -/

/-- Döbler–Peccati's constant (arXiv:1603.00804v4, equation (50)) is `d! (d-1)!` times the sum,
over the orbits of shadows of sizes `r ∈ [d, 2d-1]`, of the inverse stabiliser orders. -/
noncomputable def dpConstant (d : ℕ) : ℚ :=
  ((d ! * (d - 1)! : ℕ) : ℚ) * ∑ r ∈ Ico d (2 * d),
    ∑ᶠ ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) (TShadow d r),
      ((Nat.card (MulAction.stabilizer (Equiv.Perm (Fin r)) ω.out) : ℚ))⁻¹

/-- Orbit–stabiliser, summed over the orbits: `∑_ω |Stab(ω)|⁻¹ = |X| / |G|`. -/
theorem finsum_inv_card_stabilizer {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [Finite X] :
    ∑ᶠ ω : MulAction.orbitRel.Quotient G X, ((Nat.card (MulAction.stabilizer G ω.out) : ℚ))⁻¹ =
      Nat.card X / Nat.card G := by
  classical
  have hG : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have key (x : X) : ((Nat.card (MulAction.stabilizer G x) : ℚ))⁻¹ =
      Nat.card (MulAction.orbit G x) / Nat.card G := by
    have h := (MulAction.stabilizer G x).card_mul_index
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h
    have hs : (0 : ℚ) < Nat.card (MulAction.stabilizer G x) := by exact_mod_cast Nat.card_pos
    rw [eq_div_iff hG.ne', ← h]
    push_cast
    field_simp
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [finsum_eq_sum_of_fintype]
  simp_rw [key]
  rw [← Finset.sum_div, Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
  push_cast
  rfl

/-- Orbit–stabiliser, summed over the orbits on which an invariant predicate `p` holds:
`∑_{ω ⊆ {p}} |Stab(ω)|⁻¹ = |{p}| / |G|`. -/
theorem finsum_ite_inv_card_stabilizer {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [Finite X] (p : X → Prop) [DecidablePred p] (hp : ∀ (g : G) (x : X), p x → p (g • x)) :
    ∑ᶠ ω : MulAction.orbitRel.Quotient G X,
        (if p ω.out then ((Nat.card (MulAction.stabilizer G ω.out) : ℚ))⁻¹ else 0) =
      Nat.card {x // p x} / Nat.card G := by
  classical
  have hG : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have key (x : X) : ((Nat.card (MulAction.stabilizer G x) : ℚ))⁻¹ =
      Nat.card (MulAction.orbit G x) / Nat.card G := by
    have h := (MulAction.stabilizer G x).card_mul_index
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h
    have hs : (0 : ℚ) < Nat.card (MulAction.stabilizer G x) := by exact_mod_cast Nat.card_pos
    rw [eq_div_iff hG.ne', ← h]
    push_cast
    field_simp
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  have hmem (ω : MulAction.orbitRel.Quotient G X) (x : X) :
      Quotient.mk (MulAction.orbitRel G X) x = ω ↔ x ∈ MulAction.orbit G ω.out := by
    rw [← MulAction.orbitRel_apply, ← Quotient.eq (r := MulAction.orbitRel G X),
      Quotient.out_eq]
  have hfib (ω : MulAction.orbitRel.Quotient G X) :
      ∑ x with Quotient.mk (MulAction.orbitRel G X) x = ω, (if p x then (1 : ℚ) else 0) =
        if p ω.out then (Nat.card (MulAction.orbit G ω.out) : ℚ) else 0 := by
    have hconst : ∀ x ∈ ({x | Quotient.mk (MulAction.orbitRel G X) x = ω} : Finset X),
        (if p x then (1 : ℚ) else 0) = if p ω.out then 1 else 0 := by
      intro x hx
      obtain ⟨g, rfl⟩ := (hmem ω x).1 (mem_filter.1 hx).2
      have : p (g • ω.out) ↔ p ω.out :=
        ⟨fun h => by simpa using hp g⁻¹ _ h, hp g _⟩
      simp only [this]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, filter_congr fun x _ => hmem ω x,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    split_ifs <;> simp
  rw [finsum_eq_sum_of_fintype]
  calc ∑ ω : MulAction.orbitRel.Quotient G X,
        (if p ω.out then ((Nat.card (MulAction.stabilizer G ω.out) : ℚ))⁻¹ else 0)
      = (∑ ω : MulAction.orbitRel.Quotient G X,
          if p ω.out then (Nat.card (MulAction.orbit G ω.out) : ℚ) else 0) / Nat.card G := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun ω _ => ?_
        split_ifs
        exacts [key _, by simp]
    _ = (∑ ω : MulAction.orbitRel.Quotient G X,
          ∑ x with Quotient.mk (MulAction.orbitRel G X) x = ω,
            (if p x then (1 : ℚ) else 0)) / Nat.card G := by simp_rw [hfib]
    _ = Nat.card {x // p x} / Nat.card G := by
        rw [sum_fiberwise, sum_boole, Nat.card_eq_fintype_card (α := {x // p x}),
          Fintype.card_subtype]

theorem card_tShadow (d r : ℕ) : Nat.card (TShadow d r) = #(tShadows d r) := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

/-- `C_d = d! (d-1)! ∑_{r=d}^{2d-1} N_r / r!`, with `N_r` the number of shadows of size `r`. -/
theorem dpConstant_eq_sum_card (d : ℕ) :
    dpConstant d = ((d ! * (d - 1)! : ℕ) : ℚ) *
      ∑ r ∈ Ico d (2 * d), (#(tShadows d r) : ℚ) / r ! := by
  unfold dpConstant
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [finsum_inv_card_stabilizer, card_tShadow, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The pointwise action of `S_r` on all quadruples `Fin 4 → Finset (Fin r)` restricts to the
action on shadows. -/
theorem smul_eq_permShadow {r : ℕ} (σ : Equiv.Perm (Fin r)) (F : Fin 4 → Finset (Fin r)) :
    σ • F = permShadow σ F := by
  funext l; ext j
  simp [permShadow, Finset.mem_smul_finset, ← Equiv.eq_symm_apply]

/-- The orbit sum in arXiv:1603.00804v4, equation (50), expressed using the orbits of `S_r` on
quadruples of subsets of `{1, …, r}` that are shadows. -/
theorem dpConstant_eq_finsum_pointwise (d : ℕ) :
    dpConstant d = ((d ! * (d - 1)! : ℕ) : ℚ) * ∑ r ∈ Ico d (2 * d),
      ∑ᶠ ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) (Fin 4 → Finset (Fin r)),
        (if IsTShadow d r ω.out then
          ((Nat.card (MulAction.stabilizer (Equiv.Perm (Fin r)) ω.out) : ℚ))⁻¹ else 0) := by
  rw [dpConstant_eq_sum_card]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [finsum_ite_inv_card_stabilizer _ fun σ F hF => by
      rw [smul_eq_permShadow]; exact isTShadow_permShadow σ hF,
    ← card_tShadow, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
  rfl

/-! ### Counting the shadows column by column -/

/-- Rows to columns: `F` gives the sets `c_j = {l | j ∈ F l}`. -/
def transposeEquiv (r : ℕ) : (Fin 4 → Finset (Fin r)) ≃ (Fin r → Finset (Fin 4)) where
  toFun F j := {l | j ∈ F l}
  invFun c l := {j | l ∈ c j}
  left_inv F := by funext l; ext j; simp
  right_inv c := by funext j; ext l; simp

theorem card_filter_mem_transposeEquiv {r : ℕ} (F : Fin 4 → Finset (Fin r)) (l : Fin 4) :
    #{j | l ∈ transposeEquiv r F j} = #(F l) := by
  congr 1; ext j; simp [transposeEquiv]

/-- Double counting of the incidences, weighted by `g`. -/
theorem sum_sum_col_eq {r : ℕ} (c : Fin r → Finset (Fin 4)) (g : Fin 4 → ℕ) :
    ∑ j, ∑ l ∈ c j, g l = ∑ l, #{j | l ∈ c j} * g l := by
  calc ∑ j, ∑ l ∈ c j, g l = ∑ j, ∑ l, if l ∈ c j then g l else 0 := by
        simp [Finset.sum_ite_mem]
    _ = ∑ l, ∑ j, if l ∈ c j then g l else 0 := Finset.sum_comm
    _ = ∑ l, #{j | l ∈ c j} * g l := by
        refine sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, sum_const, smul_eq_mul]

/-- The sets of at least two of the four indices. -/
def goodCols : Finset (Finset (Fin 4)) := {a | 2 ≤ #a}

theorem card_goodCols : #goodCols = 11 := by decide

/-- The weight `∑_{l ∈ a} R^l` of a column. -/
def colWeight (R : ℕ) (a : Finset (Fin 4)) : ℕ := ∑ l ∈ a, R ^ (l : ℕ)

/-- Extraction of a base-`B` digit: if `s` has fewer than `B` elements, the digit of
`∑_{i ∈ s} B^{E i}` at position `e` counts the `i` with `E i = e`. -/
theorem sum_pow_div_pow_mod {ι : Type*} (s : Finset ι) (E : ι → ℕ) {B : ℕ} (hB : #s < B)
    (e : ℕ) : (∑ i ∈ s, B ^ E i) / B ^ e % B = #{i ∈ s | E i = e} := by
  classical
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  set L := ∑ i ∈ s with E i < e, B ^ E i
  set M := #{i ∈ s | E i = e}
  set H := ∑ i ∈ s with e < E i, B ^ (E i - e - 1)
  have hsum : ∑ i ∈ s, B ^ E i = B ^ e * (B * H + M) + L := by
    rw [← sum_filter_add_sum_filter_not s (fun i => E i < e),
      ← sum_filter_add_sum_filter_not (s.filter fun i => ¬E i < e) (fun i => E i = e),
      filter_filter, filter_filter]
    have h1 : ∑ i ∈ s with ¬E i < e ∧ E i = e, B ^ E i = B ^ e * M := by
      rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2.2], sum_const, smul_eq_mul,
        mul_comm, filter_congr fun i _ => show ¬E i < e ∧ E i = e ↔ E i = e by omega]
    have h2 : ∑ i ∈ s with ¬E i < e ∧ ¬E i = e, B ^ E i = B ^ e * (B * H) := by
      rw [mul_sum, mul_sum]
      rw [filter_congr fun i _ => show ¬E i < e ∧ ¬E i = e ↔ e < E i by omega]
      refine sum_congr rfl fun i hi => ?_
      have hi := (mem_filter.1 hi).2
      rw [← _root_.pow_succ', ← pow_add]
      congr 1; omega
    rw [h1, h2]; ring
  have hL : L < B ^ e := by
    have hLB : L * B ≤ #{i ∈ s | E i < e} * B ^ e := by
      rw [sum_mul]
      refine sum_le_card_nsmul _ _ _ fun i hi => ?_
      rw [← _root_.pow_succ]
      exact Nat.pow_le_pow_right hB0 (mem_filter.1 hi).2
    have hc : #{i ∈ s | E i < e} < B := lt_of_le_of_lt (card_filter_le _ _) hB
    by_contra hcon
    rw [not_lt] at hcon
    have := Nat.mul_le_mul_right B hcon
    have := Nat.mul_lt_mul_of_pos_right hc (pow_pos hB0 e)
    nlinarith
  have hM : M < B := lt_of_le_of_lt (card_filter_le _ _) hB
  rw [hsum, Nat.mul_add_div (pow_pos hB0 e), Nat.div_eq_of_lt hL, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hM]

/-- Expansion of the `r`-th power of the column generating function, evaluated at `B`. -/
theorem sum_goodCols_pow (R B r : ℕ) :
    (∑ a ∈ goodCols, B ^ colWeight R a) ^ r =
      ∑ c ∈ Fintype.piFinset fun _ : Fin r => goodCols, B ^ ∑ j, colWeight R (c j) := by
  rw [← Fin.prod_const, prod_univ_sum]
  exact sum_congr rfl fun c _ => prod_pow_eq_pow_sum _ _ _

theorem add_mul_inj {R x y x' y' : ℕ} (hx : x < R) (hx' : x' < R)
    (h : x + R * y = x' + R * y') : x = x' ∧ y = y' := by
  have hxx : x = x' := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] using this
  subst hxx
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (lt_of_le_of_lt (Nat.zero_le _) hx)
    (Nat.add_left_cancel h)⟩

theorem sum_mul_pow_inj {R : ℕ} {a b : Fin 4 → ℕ} (ha : ∀ l, a l < R) (hb : ∀ l, b l < R)
    (h : ∑ l, a l * R ^ (l : ℕ) = ∑ l, b l * R ^ (l : ℕ)) : a = b := by
  have h' : a 0 + R * (a 1 + R * (a 2 + R * a 3)) = b 0 + R * (b 1 + R * (b 2 + R * b 3)) := by
    simp only [Fin.sum_univ_four] at h
    norm_num at h
    linarith
  obtain ⟨h0, h'⟩ := add_mul_inj (ha 0) (hb 0) h'
  obtain ⟨h1, h'⟩ := add_mul_inj (ha 1) (hb 1) h'
  obtain ⟨h2, h3⟩ := add_mul_inj (ha 2) (hb 2) h'
  funext l; fin_cases l <;> assumption

/-- The generating function `∑_{|a| ≥ 2} x^a` at `x_l = B^{R^l}`, written out. -/
def kronV (R B : ℕ) : ℕ :=
  let x0 := B; let x1 := B ^ R; let x2 := B ^ (R ^ 2); let x3 := B ^ (R ^ 3)
  x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3 +
    x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 + x0 * x1 * x2 * x3

theorem sum_goodCols_eq_kronV (R B : ℕ) : ∑ a ∈ goodCols, B ^ colWeight R a = kronV R B := by
  have : goodCols = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3},
      {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
  rw [this]
  repeat rw [sum_insert (by decide)]
  simp [colWeight, kronV, pow_add, sum_insert]
  ring

/-- The number of shadows of size `r`, as a base-`(11^r + 1)` digit. -/
def dpCount (d r : ℕ) : ℕ :=
  kronV (2 * d) (11 ^ r + 1) ^ r / (11 ^ r + 1) ^ (d * (1 + 2 * d + (2 * d) ^ 2 + (2 * d) ^ 3)) %
    (11 ^ r + 1)

/-- For `r < 2d` a shadow of size `r` is a word of columns of at least two indices in which each
index occurs `d` times. -/
theorem isTShadow_iff {d r : ℕ} (hr : r < 2 * d) (F : Fin 4 → Finset (Fin r)) :
    IsTShadow d r F ↔ transposeEquiv r F ∈ Fintype.piFinset (fun _ : Fin r => goodCols) ∧
      ∀ l, #{j | l ∈ transposeEquiv r F j} = d := by
  simp only [card_filter_mem_transposeEquiv, Fintype.mem_piFinset, goodCols, mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hsum := sum_sum_col_eq (transposeEquiv r F) fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one, card_filter_mem_transposeEquiv, h1,
      Finset.card_univ, Fintype.card_fin] at hsum
    have : ∑ j, #(transposeEquiv r F j) ≤ ∑ _j : Fin r, 2 :=
      sum_le_sum fun j _ => Nat.le_of_lt_succ (hcon j)
    simp only [sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega

/-- The number of shadows of size `r < 2d` is the closed form `dpCount d r`. -/
theorem card_tShadows {d r : ℕ} (hr : r < 2 * d) : #(tShadows d r) = dpCount d r := by
  set R := 2 * d
  set B := 11 ^ r + 1
  set P := Fintype.piFinset fun _ : Fin r => goodCols
  have hP : #P = 11 ^ r := by simp [P, card_goodCols]
  have h1 : #(tShadows d r) = #{c ∈ P | ∀ l, #{j | l ∈ c j} = d} := by
    refine card_equiv (transposeEquiv r) fun F => ?_
    simp only [tShadows, mem_filter, mem_univ, true_and]
    exact isTShadow_iff hr F
  have h2 : #{c ∈ P | ∀ l, #{j | l ∈ c j} = d} =
      #{c ∈ P | ∑ j, colWeight R (c j) = d * (1 + R + R ^ 2 + R ^ 3)} := by
    congr 1
    refine filter_congr fun c _ => ?_
    have he : d * (1 + R + R ^ 2 + R ^ 3) = ∑ l : Fin 4, d * R ^ (l : ℕ) := by
      simp [Fin.sum_univ_four]; ring
    simp only [colWeight]
    rw [sum_sum_col_eq, he]
    constructor
    · intro h; simp [h]
    · intro h l
      have hlt : ∀ l, #{j | l ∈ c j} < R := fun l =>
        lt_of_le_of_lt ((card_filter_le _ _).trans (by simp)) hr
      exact congrFun (sum_mul_pow_inj hlt (fun _ => by omega) h) l
  rw [h1, h2, ← sum_pow_div_pow_mod P (fun c => ∑ j, colWeight R (c j)) (B := B)
    (by rw [hP]; omega), ← sum_goodCols_pow,
    sum_goodCols_eq_kronV]
  rfl

/-! ### Values -/

/-- The closed form of `C_d`, evaluated by the kernel. -/
def dpValue (d : ℕ) : ℚ :=
  ((d ! * (d - 1)! : ℕ) : ℚ) * ∑ r ∈ Ico d (2 * d), (dpCount d r : ℚ) / r !

theorem dpConstant_eq_dpValue (d : ℕ) : dpConstant d = dpValue d := by
  rw [dpConstant_eq_sum_card, dpValue]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [card_tShadows (mem_Ico.1 hr).2]

theorem dpConstant_one : dpConstant 1 = 1 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

/-- The orbit sum in arXiv:1603.00804v4, equation (50), gives `C_2 = 19`. Döbler–Peccati use
`C_2 = 13` in the probabilistic bound by a finer case analysis. -/
theorem dpConstant_two : dpConstant 2 = 19 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_three : dpConstant 3 = 353 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_four : dpConstant 4 = 7812 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_five : dpConstant 5 = 208179 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_six : dpConstant 6 = 6511503 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_seven : dpConstant 7 = 232743867 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_eight : dpConstant 8 = 9305354544 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_nine : dpConstant 9 = 409491735591 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

theorem dpConstant_ten : dpConstant 10 = 19594177222377 := by
  rw [dpConstant_eq_dpValue]; decide +kernel

/-! ### Lower bound and comparison -/

/-- The shadow with four equal sets `{1, …, d}` (one orbit, stabiliser `S_d`) gives
`(d-1)! ≤ C_d`. -/
theorem factorial_le_dpConstant {d : ℕ} (hd : 1 ≤ d) : ((d - 1)! : ℚ) ≤ dpConstant d := by
  rw [dpConstant_eq_sum_card]
  have hsh : IsTShadow d d fun _ => univ :=
    ⟨fun _ => by simp, fun _ => by simp [shadowDeg], ⟨0, hd⟩, by simp [shadowDeg]⟩
  have hmem : (fun _ => univ) ∈ tShadows d d := mem_filter.2 ⟨mem_univ _, hsh⟩
  have hcard : (1 : ℚ) ≤ #(tShadows d d) := by exact_mod_cast card_pos.2 ⟨_, hmem⟩
  have hterm : (1 : ℚ) / d ! ≤ ∑ r ∈ Ico d (2 * d), (#(tShadows d r) : ℚ) / r ! :=
    (div_le_div_of_nonneg_right hcard (by positivity)).trans
      (single_le_sum (f := fun r => (#(tShadows d r) : ℚ) / r !) (fun r _ => by positivity)
        (mem_Ico.2 ⟨le_rfl, by omega⟩))
  calc ((d - 1)! : ℚ) = ((d ! * (d - 1)! : ℕ) : ℚ) * (1 / d !) := by
        push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)

theorem centralBinom_growth {n : ℕ} (hn : 10 ≤ n) :
    (2 * n + 1) * (n.centralBinom + 2) < 2 * n ! := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hC : (n + 1).centralBinom ≤ 4 * n.centralBinom := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos n)
      rw [h]
      nlinarith
    calc (2 * (n + 1) + 1) * ((n + 1).centralBinom + 2)
        ≤ (2 * (2 * n + 1)) * (4 * (n.centralBinom + 2)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * ((2 * n + 1) * (n.centralBinom + 2)) := by ring
      _ < 8 * (2 * n !) := by omega
      _ ≤ 2 * (n + 1)! := by
          rw [Nat.factorial_succ]
          nlinarith [Nat.factorial_pos n]

/-- The coefficient `6(2k-1)(binom(2k-2, k-1) + 2)` stays below Döbler–Peccati's
`12 κ_k = 12 (C_k + 2k)` for every `k ≥ 1`: by the exact values for `k ≤ 10`, by
`(k-1)! ≤ C_k` beyond. -/
theorem centralBinom_coeff_lt_dpConstant {k : ℕ} (hk : 1 ≤ k) :
    ((6 * (2 * k - 1) * ((2 * k - 2).choose (k - 1) + 2) : ℕ) : ℚ) <
      12 * (dpConstant k + 2 * k) := by
  rcases lt_or_ge k 11 with hk' | hk'
  · interval_cases k
    all_goals simp only [dpConstant_one, dpConstant_two, dpConstant_three, dpConstant_four,
      dpConstant_five, dpConstant_six, dpConstant_seven, dpConstant_eight, dpConstant_nine,
      dpConstant_ten]
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h := centralBinom_growth (n := n) (by omega)
    have hb : (2 * (n + 1) - 2).choose (n + 1 - 1) = n.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose]; congr 1
    have hf := factorial_le_dpConstant (d := n + 1) hk
    rw [hb, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    simp only [Nat.add_sub_cancel] at hf
    have h' : ((2 * n + 1) * (n.centralBinom + 2) : ℚ) < 2 * n ! := by exact_mod_cast h
    push_cast
    nlinarith

end ProbabilityTheory.DoblerPeccati
