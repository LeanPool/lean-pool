/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift
public import LeanPool.LonelyRunnerTen.LonelyRunner.SmallLRC
public import LeanPool.LonelyRunnerTen.LonelyRunner.Search
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Tight
public import LeanPool.LonelyRunnerTen.LonelyRunner.CertCheckers
public import LeanPool.LonelyRunnerTen.LonelyRunner.Level1Cover
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.Level1Bridge
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.TightPrime

/-!
# Production Prime-Gate Routes & Generalized Sporadic Tight-Orbit Theorem

Formalizes all four production prime-gate certification routes used across `K ≤ 17`:

1. **Census Route (§1):**
   * `exists_minimal_subcover_unit_orbit`: every witness-free vector `w : Fin K → ℤ` mod prime `q`
     with `q ∤ w i` has a unit multiple `b • w` whose folded class multiset decomposes as
     `C₀ + F` for some representative `C₀` in any unit-complete family `L` of minimal covers of
     size `≤ K` and a free multiset `F` of size `K - |C₀|`.
   * `prime_dvd_of_census_route` (plus `_alt`, `_tight`, and `_orbit` variants): closes `q ∣ ∏ v`
     when every `(C₀, F)` completion is verified by `checkDyadicGate` (or `AltTightH`) under
     `HypH K` and `∀ Q ≥ Q0, HypTightH K Q` (or `Tight K Q0`).

2. **Subcover Divisibility Route (§2):**
   * `prime_dvd_of_subcover_route` (plus `_alt`, `_16`, `_tightH`, and `_orbits` variants): if at
     level `l = 2 ^ e`, every persistent witness-free row `w` mod `l * q` either satisfies `Alt`
     (or `AltTightH`) or its folded class multiset mod `q` contains a subcover `C₀ ∈ L_sub` of size
     `≤ K - 2` whose completion family `{C₀ + F : |F| = K - |C₀|}` is closed by
     `checkDyadicGate` / `Alt`, then `q ∣ ∏ v`.

3. **Small-Prime Canonical-Parent Tree Route (§3):**
   * `PrimeLiftTree K` and computable `checkPrimeLiftTree`: branches along any divisor chain
     `q → d₁ * q → (d₁ * d₂) * q → …`, closing nodes by proper divisibility (`r ∣ m`),
     weighted-shift
     `Closed`, `Tight` / `HypTightH` tight lifts, grid witnesses, and unit/sign/permutation
     normalization, with signed-permutation matching in children.
   * `prime_dvd_of_checkPrimeLiftTree`, `prime_dvd_of_checkPrimeLiftTree_tight`,
     `prime_dvd_of_checkPrimeLiftCert`, and abstract canonical-parent induction
     `canonical_parent_tree_complete`.

4. **Generalized Sporadic Tight-Orbit Theorem (§4):**
   * `HypTightOrbit (K Q : ℕ) (wStar : Fin K → ℕ)` and `tightOrbit_of_hypTightOrbit`: generalizes
     `Tight.lean`'s interval model, CRT reduction, and tight-orbit theorem from `(1, …, K)` to
     arbitrary tuples `wStar : Fin K → ℕ` with `∀ i, ¬ (K + 1) ∣ wStar i` (including the sporadic
     orbits at `K = 4, 5, 13`), together with `checkIntervalOrbitWitness`,
     `checkNonDiagOrbitRefuted`, `hypTightOrbit_of_cert`, and concrete instantiations.
-/

@[expose] public section

namespace LonelyRunner

/-! ## §0  Shared Multiset, CRT, and Tight-Lift Utilities -/

theorem insertionSort_le_perm_eq' {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    List.insertionSort (· ≤ ·) l₁ = List.insertionSort (· ≤ ·) l₂ := by
  have hs₁ : (List.insertionSort (· ≤ ·) l₁).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) l₁
  have hs₂ : (List.insertionSort (· ≤ ·) l₂).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) l₂
  have hp' : (List.insertionSort (· ≤ ·) l₁).Perm (List.insertionSort (· ≤ ·) l₂) :=
    (List.perm_insertionSort (· ≤ ·) l₁).trans (hp.trans (List.perm_insertionSort (· ≤ ·) l₂).symm)
  exact hp'.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hs₁ hs₂

/-- Sort a `Multiset ℕ` in ascending order using structural `insSort` (computable and
kernel-reducible under `decide +kernel` in `module` mode). -/
def sortAscMultiset (M : Multiset ℕ) : List ℕ :=
  M.liftOn (insSort (· ≤ ·)) (fun _ _ hp => insertionSort_le_perm_eq hp)

theorem ofList_sortAscMultiset (M : Multiset ℕ) :
    Multiset.ofList (sortAscMultiset M) = M := by
  rcases M with ⟨l⟩
  change Multiset.ofList (insSort (· ≤ ·) l) = Multiset.ofList l
  rw [insSort_eq_insertionSort]
  exact Quotient.sound (List.perm_insertionSort (· ≤ ·) l)

theorem length_sortAscMultiset (M : Multiset ℕ) :
    (sortAscMultiset M).length = M.card := by
  have h := congrArg Multiset.card (ofList_sortAscMultiset M)
  simpa using h

/-- Canonical integer vector `Fin K → ℤ` associated to a `Multiset ℕ` via ascending sort. -/
def vecOfMultiset (K : ℕ) (M : Multiset ℕ) (i : Fin K) : ℤ :=
  (((sortAscMultiset M).getD i.val 0 : ℕ) : ℤ)

private theorem multiset_cons_ofList {α : Type*} (a : α) (l : List α) :
    a ::ₘ Multiset.ofList l = Multiset.ofList (a :: l) := rfl

private theorem multiset_map_ofList {α β : Type*} (f : α → β) (l : List α) :
    Multiset.map f (Multiset.ofList l) = Multiset.ofList (l.map f) := rfl

private theorem finset_univ_val_eq_finRange :
    ∀ K : ℕ, (Finset.univ : Finset (Fin K)).val = Multiset.ofList (List.finRange K)
  | 0 => by simp
  | K + 1 => by
    rw [Fin.univ_succ, Finset.cons_val, Finset.map_val, finset_univ_val_eq_finRange K,
      multiset_map_ofList, multiset_cons_ofList, List.finRange_succ]
    rfl

private theorem list_map_finRange {α : Type*} :
    ∀ (K : ℕ) (f : Fin K → α), (List.finRange K).map f = List.ofFn f
  | 0, _ => by simp
  | K + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.map_map, List.ofFn_succ]
    congr 1
    exact list_map_finRange K (fun i => f i.succ)

private theorem finset_univ_val_map_eq_ofFn {α : Type*} (K : ℕ) (f : Fin K → α) :
    (Finset.univ : Finset (Fin K)).val.map f = Multiset.ofList (List.ofFn f) := by
  rw [finset_univ_val_eq_finRange K, multiset_map_ofList, list_map_finRange]

private theorem list_ofFn_getD_eq_self :
    ∀ (l : List ℕ), List.ofFn (fun i : Fin l.length => l.getD i.val 0) = l
  | [] => by simp
  | a :: as => by
    rw [List.length_cons, List.ofFn_succ]
    congr 1
    exact list_ofFn_getD_eq_self as

private theorem list_ofFn_getD_cast :
    ∀ (l : List ℕ) (K : ℕ) (_h : K = l.length),
      List.ofFn (fun i : Fin K => ((l.getD i.val 0 : ℕ) : ℤ)) = l.map (Nat.cast : ℕ → ℤ)
  | l, _, rfl => by
    have h1 : (fun i : Fin l.length => ((l.getD i.val 0 : ℕ) : ℤ)) =
        (Nat.cast : ℕ → ℤ) ∘ (fun i : Fin l.length => l.getD i.val 0) := rfl
    rw [h1, ← List.map_ofFn, list_ofFn_getD_eq_self]

theorem foldClasses_natCast_le_half {q y : ℕ} (hq : 0 < q) (hy : y ≤ q / 2) :
    classOf q (y : ℤ) = y := by
  have hy_lt : y < q := by omega
  unfold classOf
  have hmod : (y : ℤ) % (q : ℤ) = (y : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hy_lt)
  rw [hmod, Int.toNat_natCast]
  exact min_eq_left (by omega)

/-- For any `M : Multiset ℕ` with `M.card = K` and all entries `≤ q / 2` (`0 < q`),
`foldClasses q (vecOfMultiset K M) = M`. -/
theorem foldClasses_vecOfMultiset {K q : ℕ} (hq : 0 < q) {M : Multiset ℕ}
    (hcard : M.card = K) (hbnd : ∀ y ∈ M, y ≤ q / 2) :
    foldClasses q (vecOfMultiset K M) = M := by
  set l := sortAscMultiset M
  have hlen : l.length = K := (length_sortAscMultiset M).trans hcard
  have hmap_l : (Finset.univ : Finset (Fin K)).val.map
      (fun i => vecOfMultiset K M i) = M.map (Nat.cast : ℕ → ℤ) := by
    unfold vecOfMultiset
    rw [finset_univ_val_map_eq_ofFn, list_ofFn_getD_cast l K hlen.symm,
      ← multiset_map_ofList, ofList_sortAscMultiset]
  unfold foldClasses
  have hcomp : (Finset.univ : Finset (Fin K)).val.map (fun i => classOf q (vecOfMultiset K M i)) =
      ((Finset.univ : Finset (Fin K)).val.map (fun i => vecOfMultiset K M i)).map (classOf q) := by
    rw [Multiset.map_map]; rfl
  rw [hcomp, hmap_l, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id M]
  refine Multiset.map_congr rfl fun y hy => ?_
  exact foldClasses_natCast_le_half hq (hbnd y hy)

theorem foldClasses_vecOfMultiset_foldedUniv {K q : ℕ} (hq3 : 3 ≤ q) {M : Multiset ℕ}
    (hcard : M.card = K) (hbnd : ∀ y ∈ M, y ∈ foldedUniv q) :
    foldClasses q (vecOfMultiset K M) = M :=
  foldClasses_vecOfMultiset (by omega) hcard fun y hy => by
    have h := Finset.mem_Icc.mp (hbnd y hy)
    omega

/-- Chinese Remainder Theorem over a `Finset ℕ` of pairwise coprime moduli. -/
private theorem crt_finset_pr {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ → ℤ)
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b))) :
    ∃ x : ℤ, ∀ a ∈ S, x ≡ r a [ZMOD (f a : ℤ)] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hcops : (s : Set ℕ).Pairwise (fun b c => Nat.Coprime (f b) (f c)) :=
      hcop.mono (by simp)
    obtain ⟨x₁, hx₁⟩ := ih hcops
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_prod
    refine ⟨r a * (v * ((∏ b ∈ s, f b : ℕ) : ℤ)) + x₁ * (u * (f a : ℤ)), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · refine Int.modEq_iff_dvd.mpr ⟨(r b - x₁) * u, ?_⟩
      linear_combination -r b * huv
    · have hfb : (f b : ℤ) ∣ ((∏ c ∈ s, f c : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem f hbs)
      have hx_eq : r a * (v * ((∏ c ∈ s, f c : ℕ) : ℤ)) + x₁ * (u * (f a : ℤ)) ≡
          x₁ [ZMOD ((∏ c ∈ s, f c : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨(x₁ - r a) * v, ?_⟩
        linear_combination -x₁ * huv
      exact (Int.ModEq.of_dvd hfb hx_eq).trans (hx₁ b hbs)

/-- If pairwise coprime integers `f a` (`a ∈ S`) all divide `z`, their product divides `z`. -/
private theorem prod_dvd_of_pairwise_coprime_pr {S : Finset ℕ} (f : ℕ → ℕ) (z : ℤ)
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ S, (f a : ℤ) ∣ z) :
    ((∏ a ∈ S, f a : ℕ) : ℤ) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul]
    have hcops : (s : Set ℕ).Pairwise (fun b c => Nat.Coprime (f b) (f c)) :=
      hcop.mono (by simp)
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    have hiscop : IsCoprime (f a : ℤ) ((∏ b ∈ s, f b : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_prod
    exact hiscop.mul_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hcops fun b hb => hdvd b (Finset.mem_insert_of_mem hb))

/-- Lift an integer `b0` coprime to `M` (`0 < M`) to an integer `b0' ≡ b0 [ZMOD M]` coprime to
`d * M` (`0 < d`). -/
theorem exists_unit_lift {b0 : ℤ} {M d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hcop : IsCoprime b0 (M : ℤ)) :
    ∃ b0' : ℤ, IsCoprime b0' ((d * M : ℕ) : ℤ) ∧ b0' ≡ b0 [ZMOD (M : ℤ)] := by
  set S : Finset ℕ := d.primeFactors.filter (fun p => ¬ p ∣ M)
  have hcopS : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hp' hq').mpr hpq
  obtain ⟨k, hk⟩ := crt_finset_pr (fun p => p)
    (fun p => if (p : ℤ) ∣ b0 then (1 : ℤ) else 0) hcopS
  set b0' : ℤ := b0 + k * (M : ℤ)
  have hb0'_mod : b0' ≡ b0 [ZMOD (M : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-k, by dsimp only [b0']; ring⟩
  have hndvd : ∀ p : ℕ, p.Prime → p ∣ d * M → ¬ (p : ℤ) ∣ b0' := by
    intro p hp hp_dM hp_b0'
    by_cases hpM : p ∣ M
    · have hpMZ : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hpM
      have hpb0 : (p : ℤ) ∣ b0 := by
        have : b0 = b0' - k * (M : ℤ) := by dsimp only [b0']; ring
        rw [this]
        exact dvd_sub hp_b0' (dvd_mul_of_dvd_right hpMZ k)
      have hp1 : (p : ℤ) ∣ 1 := by
        obtain ⟨u, v, huv⟩ := hcop
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hpb0 u) (dvd_mul_of_dvd_right hpMZ v)
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
    · have hpd : p ∣ d := (hp.dvd_mul.mp hp_dM).resolve_right hpM
      have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩, hpM⟩
      have hkp := hk p hpS
      by_cases hpb0 : (p : ℤ) ∣ b0
      · simp only [hpb0, ↓reduceIte] at hkp
        have h1 : b0' ≡ (M : ℤ) [ZMOD (p : ℤ)] := by
          have h0 : b0 ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hpb0
          have hkM : k * (M : ℤ) ≡ 1 * (M : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (M : ℤ)
          simpa [b0'] using h0.add hkM
        have hpMZ : (p : ℤ) ∣ (M : ℤ) :=
          Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hp_b0'))
        exact hpM (Int.natCast_dvd_natCast.mp hpMZ)
      · simp only [hpb0, ↓reduceIte] at hkp
        have h1 : b0' ≡ b0 [ZMOD (p : ℤ)] := by
          have hkM : k * (M : ℤ) ≡ 0 * (M : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (M : ℤ)
          simpa [b0'] using (Int.ModEq.refl b0).add hkM
        exact hpb0 (Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hp_b0')))
  have hcop_nat : Nat.Coprime b0'.natAbs (d * M) := by
    by_contra hnc
    set g := Nat.gcd b0'.natAbs (d * M)
    have hg_ne1 : g ≠ 1 := hnc
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hd hM)
    set p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hg_ne1
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hp_b : (p : ℤ) ∣ b0' := Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_left _ _))
    have hp_dM : p ∣ d * M := hpg.trans (Nat.gcd_dvd_right _ _)
    exact hndvd p hp hp_dM hp_b
  have hiscop : IsCoprime b0' ((d * M : ℕ) : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_nat
    rcases Int.natAbs_eq b0' with h | h
    · exact ⟨u, v, by rw [h]; exact huv⟩
    · have h2 : (b0'.natAbs : ℤ) = -b0' := by omega
      exact ⟨-u, v, by rw [h2] at huv; linear_combination huv⟩
  exact ⟨b0', hiscop, hb0'_mod⟩

/-- Standalone tight-lift soundness under `Tight K Q0` (coprime `Q` and `K + 1`), extracting
the tight-branch argument of `Criterion.criterion` for reuse across prime-gate routes. -/
theorem tight_lift_hasLR_of_tight {K Q0 Q : ℕ} (hT : Tight K Q0) (hQ : Q0 ≤ Q)
    (hcopQ : Nat.Coprime Q (K + 1)) {v : Fin K → ℕ} (hprim : IsPrimitive v)
    (hlift : IsTightLift K Q (fun i => (v i : ℤ))) :
    HasLR v := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · exact ⟨0, fun i => i.elim0⟩
  obtain ⟨b, b', ε, σ, hbb', hε, hw⟩ := hlift
  obtain ⟨x2, y2, h2⟩ := Nat.isCoprime_iff_coprime.mpr hcopQ
  set c : ℤ := b' * (y2 * ((K + 1 : ℕ) : ℤ)) + x2 * (Q : ℤ)
  have hcQ : c ≡ b' [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨b' * x2 - x2, by dsimp only [c]; linear_combination -b' * h2⟩
  have hcK : c ≡ 1 [ZMOD ((K + 1 : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨y2 - b' * y2, by dsimp only [c]; linear_combination -h2⟩
  have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
    intro i z; rcases hε i with h | h <;> rw [h] <;> ring
  let x : Fin K → ℤ := fun j => ε (σ.symm j) * (c * (v (σ.symm j) : ℤ))
  have hxσ : ∀ i, x (σ i) = ε i * (c * (v i : ℤ)) := fun i => by simp [x]
  have hxmod : ∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)] := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
    rw [hxσ i]
    have h1 : c * (v i : ℤ) ≡ b' * (v i : ℤ) [ZMOD (Q : ℤ)] := hcQ.mul_right _
    have h2' : b' * (v i : ℤ) ≡ b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) [ZMOD (Q : ℤ)] :=
      (hw i).mul_left b'
    have h3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) ≡ ε i * (((σ i : ℕ) : ℤ) + 1)
        [ZMOD (Q : ℤ)] := by
      have h := hbb'.mul_right (ε i * (((σ i : ℕ) : ℤ) + 1))
      rw [one_mul] at h
      have e3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) =
          b * b' * (ε i * (((σ i : ℕ) : ℤ) + 1)) := by ring
      rwa [e3]
    have h4 := ((h1.trans h2').trans h3).mul_left (ε i)
    rwa [hεsq] at h4
  have hxnd : ¬ ∀ j, ((K + 1 : ℕ) : ℤ) ∣ x j := by
    intro hall
    have hdiv : ∀ i, K + 1 ∣ v i := by
      intro i
      have h1 : ((K + 1 : ℕ) : ℤ) ∣ ε i * (c * (v i : ℤ)) := by
        have h := hall (σ i); rwa [hxσ i] at h
      have h2' : ((K + 1 : ℕ) : ℤ) ∣ c * (v i : ℤ) := by
        have h := dvd_mul_of_dvd_right h1 (ε i); rwa [hεsq] at h
      have h3 : ((K + 1 : ℕ) : ℤ) ∣ (1 - c) * (v i : ℤ) :=
        Dvd.dvd.mul_right (Int.modEq_iff_dvd.mp hcK) _
      have h4 : ((K + 1 : ℕ) : ℤ) ∣ c * (v i : ℤ) + (1 - c) * (v i : ℤ) := dvd_add h2' h3
      have e4 : c * (v i : ℤ) + (1 - c) * (v i : ℤ) = (v i : ℤ) := by ring
      rw [e4] at h4
      exact Int.natCast_dvd_natCast.mp h4
    have hK1 := hprim (K + 1) hdiv
    omega
  obtain ⟨t, ht⟩ := hT Q hQ hcopQ x hxmod hxnd
  refine ⟨t * (c : ℝ), fun i => ?_⟩
  have h := ht (σ i)
  rw [hxσ i] at h
  rcases hε i with h1 | h1
  · rw [h1] at h
    have e5 : t * ((1 * (c * (v i : ℤ)) : ℤ) : ℝ) = t * (c : ℝ) * (v i : ℝ) := by
      push_cast; ring
    rwa [e5] at h
  · rw [h1] at h
    have e5 : t * ((-1 * (c * (v i : ℤ)) : ℤ) : ℝ) = -(t * (c : ℝ) * (v i : ℝ)) := by
      push_cast; ring
    rwa [e5, dist1_neg] at h

/-- `AltGen` is invariant under multiplying `w` by an integer `u₀` with `u₀ ≡ 1 [ZMOD 2 ^ e]`
and `¬ (q : ℤ) ∣ u₀` (for prime `q`). -/
theorem AltGen.of_unit_mul_one_mod_pow {K q Q0 : ℕ} (hq : q.Prime)
    {requireCoprime : Bool} {e : ℕ} {w : Fin K → ℤ} {u₀ : ℤ}
    (huq : ¬ (q : ℤ) ∣ u₀) (hul : u₀ ≡ 1 [ZMOD ((2 ^ e : ℕ) : ℤ)])
    (h : AltGen K q Q0 requireCoprime e (fun i => u₀ * w i)) :
    AltGen K q Q0 requireCoprime e w := by
  rcases h with ⟨he, heven⟩ | ⟨d, ρ, hd, hdl, hρ, hE, hsum⟩ |
    ⟨e', he', hQ0, hcop, b, b', ε, σ, hbb', hε, hw⟩
  · left
    refine ⟨he, fun i => ?_⟩
    have h2dvd : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
      push_cast; exact dvd_pow_self 2 (by omega)
    have hu2 : u₀ ≡ 1 [ZMOD 2] := Int.ModEq.of_dvd h2dvd hul
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hu2
    have hcop2 : IsCoprime (2 : ℤ) u₀ := ⟨k, 1, by linear_combination -hk⟩
    exact hcop2.dvd_of_dvd_mul_left (heven i)
  · right; left
    have hdL : (d : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdl
    have hu_d : u₀ ≡ 1 [ZMOD (d : ℤ)] := Int.ModEq.of_dvd hdL hul
    refine ⟨d, ρ, hd, hdl, fun i => ?_, hE, hsum⟩
    have h1 : u₀ * w i ≡ 1 * w i [ZMOD (d : ℤ)] := hu_d.mul_right (w i)
    rw [one_mul] at h1
    exact (hρ i).trans h1
  · right; right
    set Q := 2 ^ e' * q
    have hcop_q : IsCoprime u₀ (q : ℤ) := by
      have hnd_nat : ¬ q ∣ u₀.natAbs := fun h => huq (Int.natCast_dvd.mpr h)
      have hcop_nat : Nat.Coprime u₀.natAbs q := (hq.coprime_iff_not_dvd.mpr hnd_nat).symm
      obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcop_nat
      rcases Int.natAbs_eq u₀ with h | h
      · exact ⟨x, y, by rw [h]; exact hxy⟩
      · have h2 : (u₀.natAbs : ℤ) = -u₀ := by omega
        exact ⟨-x, y, by rw [h2] at hxy; linear_combination hxy⟩
    have hcop_2 : IsCoprime u₀ ((2 ^ e' : ℕ) : ℤ) := by
      have hdvd2 : ((2 ^ e' : ℕ) : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 he')
      have hu2 : u₀ ≡ 1 [ZMOD ((2 ^ e' : ℕ) : ℤ)] := Int.ModEq.of_dvd hdvd2 hul
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hu2
      exact ⟨1, k, by linear_combination -hk⟩
    have hcop_Q : IsCoprime u₀ (Q : ℤ) := by
      have hQcast : (Q : ℤ) = ((2 ^ e' : ℕ) : ℤ) * (q : ℤ) := by push_cast [Q]; ring
      rw [hQcast]
      exact hcop_2.mul_right hcop_q
    obtain ⟨u₀', yQ, hu₀'⟩ := hcop_Q
    have hu_inv : u₀ * u₀' ≡ 1 [ZMOD (Q : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨yQ, by linear_combination -hu₀'⟩
    refine ⟨e', he', hQ0, hcop, u₀' * b, b' * u₀, ε, σ, ?_, hε, fun i => ?_⟩
    · have hprod : (u₀' * b) * (b' * u₀) = (u₀ * u₀') * (b * b') := by ring
      have h1 : (u₀ * u₀') * (b * b') ≡ 1 * 1 [ZMOD (Q : ℤ)] := hu_inv.mul hbb'
      rw [mul_one] at h1
      simpa [Q, hprod] using h1
    · have h1 : u₀' * (u₀ * w i) ≡ u₀' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) [ZMOD (Q : ℤ)] :=
        (hw i).mul_left u₀'
      have h2 : w i ≡ u₀' * (u₀ * w i) [ZMOD (Q : ℤ)] := by
        have hm := (hu_inv.symm).mul_right (w i)
        simpa [mul_comm, mul_left_comm, mul_assoc] using hm
      exact h2.trans (by simpa [mul_assoc] using h1)

/-- Unified `criterion` wrapper parameterized by `requireCoprime : Bool`, combining
`Criterion.criterion_fold` (`Tight K Q0`) and `CertCheckers.criterion_fold_tightH`
(`∀ Q ≥ Q0, HypTightH K Q`). -/
theorem criterion_fold_gen {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K) (Q0 : ℕ)
    (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (R : Set (Multiset ℕ))
    (hR : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin K → ℤ,
      WitnessFree K (2 ^ e * q) w → foldClasses q w = r → AltGen K q Q0 requireCoprime e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  cases requireCoprime
  · simp only [Bool.false_eq_true, ↓reduceIte] at hTight
    refine criterion_fold_tightH hq hqK H Q0 hTight R hR ?_ v hv hprim
    intro r hr
    obtain ⟨e, he⟩ := hcert r hr
    exact ⟨e, fun w hWF hfold => altGen_false_iff.mp (he w hWF hfold)⟩
  · simp only [↓reduceIte] at hTight
    refine criterion_fold hq hqK H Q0 hTight R hR ?_ v hv hprim
    intro r hr
    obtain ⟨e, he⟩ := hcert r hr
    exact ⟨e, fun w hWF hfold => altGen_true_iff.mp (he w hWF hfold)⟩

/-! ## §1  Census Route (Lemma R + Free Coordinates) -/

private theorem not_dvd_mul_of_prime' {q : ℕ} (hq : q.Prime) {a b : ℤ}
    (ha : ¬ (q : ℤ) ∣ a) (hb : ¬ (q : ℤ) ∣ b) : ¬ (q : ℤ) ∣ a * b := by
  intro hab
  have h1 : q ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp hab
  rcases hq.dvd_mul.mp h1 with hd1 | hd2
  · exact ha (Int.natCast_dvd.mpr hd1)
  · exact hb (Int.natCast_dvd.mpr hd2)

/-- **Lemma R (Minimal Subcover + Free-Coordinate Decomposition up to Unit Scaling).**
For any prime `q > 2` and witness-free vector `w : Fin K → ℤ` mod `q` with `∀ i, ¬ (q : ℤ) ∣ w i`,
if `L : Set (Finset ℕ)` contains a unit-scaled representative of every minimal level-1 cover
`C ⊆ foldedUniv q` of size `≤ K`, then there exist a unit `b` mod `q` (`¬ (q : ℤ) ∣ b`), a
minimal cover representative `C₀ ∈ L` (`C₀ ⊆ foldedUniv q`, `C₀.card ≤ K`), and a free multiset
`F : Multiset ℕ` of size `K - C₀.card` with entries in `foldedUniv q` such that
`foldClasses q (fun i => b * w i) = C₀.val + F`. -/
theorem exists_minimal_subcover_unit_orbit {K q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (L : Set (Finset ℕ))
    (hL : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    {w : Fin K → ℤ} (hnd : ∀ i, ¬ (q : ℤ) ∣ w i) (hWF : WitnessFree K q w) :
    ∃ (b : ℤ) (C₀ : Finset ℕ) (F : Multiset ℕ),
      ¬ (q : ℤ) ∣ b ∧
      C₀ ∈ L ∧
      C₀ ⊆ foldedUniv q ∧
      C₀.card ≤ K ∧
      F.card = K - C₀.card ∧
      (∀ y ∈ F, y ∈ foldedUniv q) ∧
      foldClasses q (fun i => b * w i) = C₀.val + F := by
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  have hq0 : 0 < q := by omega
  have hcov := (witnessFree_iff_isCover_folded hq3 hq_odd w).mp hWF
  obtain ⟨C, hCS, hCmin⟩ := exists_minCover_subset hcov
  have hCU : C ⊆ foldedUniv q := hCS.trans (image_fold_subset_foldedUniv hq3 hq_odd hnd)
  have hCK : C.card ≤ K := by
    calc C.card ≤ (Finset.univ.image (fun i => fold q (w i))).card := Finset.card_le_card hCS
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by simp
  obtain ⟨b, hb, hC₀mem⟩ := hL C hCmin hCU hCK
  set C₀ : Finset ℕ := C.image (fun x : ℕ => fold q (b * (x : ℤ)))
  have hC₀U : C₀ ⊆ foldedUniv q := image_fold_mul_subset_foldedUniv hq hq2 hb hCU
  have hC₀K : C₀.card ≤ K := by
    calc C₀.card = C.card := card_image_fold_mul hq hq2 hb hCU
      _ ≤ K := hCK
  have hbw : ∀ i, ¬ (q : ℤ) ∣ b * w i := fun i => not_dvd_mul_of_prime' hq hb (hnd i)
  have hC₀_sub : C₀ ⊆ Finset.univ.image (fun i => fold q (b * w i)) := by
    intro y hy
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hCS hxC)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact (classOf_mul_classOf_right hq0 b (w i)).symm
  obtain ⟨_, F, hFcard, hFmem, hFeq⟩ := foldClasses_eq_add_extra hq3 hq_odd hbw hC₀_sub
  exact ⟨b, C₀, F, hb, hC₀mem, hC₀U, hC₀K, hFcard, hFmem, hFeq.symm⟩

/-- `Level1Cover.checkCoverTree` produces a complete set of minimal cover representatives of size
`≤ K` up to unit scaling, feeding directly into `exists_minimal_subcover_unit_orbit`. -/
theorem isCompleteMinCovers_of_checkCoverTree {K q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    (hchk : checkCoverTree (coveredTimes K q) K {1} ((foldedUniv q).erase 1) coverTree = true) :
    ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧
        C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈
          (emittedCovers (coveredTimes K q) K {1} coverTree : Set (Finset ℕ)) := by
  obtain ⟨hq3, _⟩ := prime_gt_two_ge_three_and_odd hq hq2
  intro C hCmin hCU hCK
  have hCne : C.Nonempty := by
    obtain ⟨x, hx, _⟩ := hCmin.1 ⟨1, one_mem_foldedUniv hq3⟩
    exact ⟨x, hx⟩
  obtain ⟨a, ha, h1mem⟩ := exists_unit_contains_one hq hq2 hCU hCne
  set C' := C.image (fun x : ℕ => fold q (a * (x : ℤ)))
  have hC'min : Search.IsMinCover (coveredTimes K q) C' :=
    isMinCover_image_fold_mul hq hq2 ha hCU hCmin
  have hC'U : C' ⊆ foldedUniv q := image_fold_mul_subset_foldedUniv hq hq2 ha hCU
  have hC'K : C'.card ≤ K := by
    rw [card_image_fold_mul hq hq2 ha hCU]; exact hCK
  have hCinE : Search.InE (coveredTimes K q) K {1} ((foldedUniv q).erase 1) C' := by
    refine ⟨hC'min, Finset.singleton_subset_iff.mpr h1mem, ?_, hC'K⟩
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    exact Finset.mem_erase.mpr ⟨hx.2, hC'U hx.1⟩
  exact ⟨a, ha, inE_subset_emittedCovers hchk hCinE⟩

/-- General Census Route theorem (`AltGen` / abstract closure): if `L` is complete up to unit
scaling for minimal level-1 covers of size `≤ K` and every `(C₀, F)` completion is closed by
`AltGen`, then `q ∣ ∏ i, v i`. -/
theorem prime_dvd_of_census_route_gen {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (L : Set (Finset ℕ))
    (hL : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    (hcert : ∀ C₀ ∈ L, C₀ ⊆ foldedUniv q → C₀.card ≤ K →
      ∀ F : Multiset ℕ, F.card = K - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
        ∃ e : ℕ, ∀ w : Fin K → ℤ, WitnessFree K (2 ^ e * q) w →
          foldClasses q w = C₀.val + F → AltGen K q Q0 requireCoprime e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq2 : 2 < q := by omega
  let R : Set (Multiset ℕ) :=
    { M | ∃ C₀ ∈ L, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ K ∧
      ∃ F : Multiset ℕ, F.card = K - C₀.card ∧ (∀ y ∈ F, y ∈ foldedUniv q) ∧ M = C₀.val + F }
  refine criterion_fold_gen hq hqK H Q0 requireCoprime hTight R ?_ ?_ v hv hprim
  · intro c hnd hWF
    obtain ⟨b, C₀, F, _, hC₀, hC₀U, hC₀K, hFcard, hFmem, heq⟩ :=
      exists_minimal_subcover_unit_orbit hq hq2 L hL hnd hWF
    exact ⟨b, C₀, hC₀, hC₀U, hC₀K, F, hFcard, hFmem, heq⟩
  · rintro r ⟨C₀, hC₀, hC₀U, hC₀K, F, hFcard, hFmem, rfl⟩
    exact hcert C₀ hC₀ hC₀U hC₀K F hFcard hFmem

/-- **Census Route (`AltTightH` form):** composite-`K + 1` census route closing each `(C₀, F)`
completion directly via `AltTightH` under `HypH K` and `∀ Q ≥ Q0, HypTightH K Q`. -/
theorem prime_dvd_of_census_route_alt {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hTH : ∀ Q ≥ Q0, HypTightH K Q)
    (L : Set (Finset ℕ))
    (hL : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    (hcert : ∀ C₀ ∈ L, C₀ ⊆ foldedUniv q → C₀.card ≤ K →
      ∀ F : Multiset ℕ, F.card = K - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
        ∃ e : ℕ, ∀ w : Fin K → ℤ, WitnessFree K (2 ^ e * q) w →
          foldClasses q w = C₀.val + F → AltTightH K q Q0 e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_census_route_gen hq hqK H false hTH L hL
    (fun C₀ hC₀ hC₀U hC₀K F hFcard hFmem =>
      let ⟨e, he⟩ := hcert C₀ hC₀ hC₀U hC₀K F hFcard hFmem
      ⟨e, fun w hWF hfold => altGen_false_iff.mpr (he w hWF hfold)⟩)
    v hv hprim

private theorem prime_dvd_of_census_route_gates {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (L : Set (Finset ℕ))
    (hL : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    (hgates : ∀ C₀ ∈ L, C₀ ⊆ foldedUniv q → C₀.card ≤ K →
      ∀ F : Multiset ℕ, F.card = K - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
        ∃ t : DyadicGateTree K,
          checkDyadicGate K q Q0 requireCoprime 0 (vecOfMultiset K (C₀.val + F)) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq3 : 3 ≤ q := by omega
  refine prime_dvd_of_census_route_gen hq hqK H requireCoprime hTight L hL ?_ v hv hprim
  intro C₀ hC₀ hC₀U hC₀K F hFcard hFmem
  obtain ⟨t, ht⟩ := hgates C₀ hC₀ hC₀U hC₀K F hFcard hFmem
  have hcard : (C₀.val + F).card = K := by
    rw [Multiset.card_add]
    change C₀.card + F.card = K
    omega
  have hbnd : ∀ y ∈ C₀.val + F, y ∈ foldedUniv q := by
    intro y hy
    rcases Multiset.mem_add.mp hy with hyC | hyF
    · exact hC₀U hyC
    · exact hFmem y hyF
  have hfold_vec : foldClasses q (vecOfMultiset K (C₀.val + F)) = C₀.val + F :=
    foldClasses_vecOfMultiset_foldedUniv hq3 hcard hbnd
  refine ⟨t.depth, fun w hWF hfold => ?_⟩
  cases requireCoprime
  · exact altGen_false_iff.mpr
      (altTightH_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_vec.symm))
  · exact altGen_true_iff.mpr
      (alt_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_vec.symm))

/-- **Census Route (`checkDyadicGate` form, used for `K = 17` primes `173..397`):**
if `L` is a complete set of minimal cover representatives of size `≤ K` (up to unit scaling) and
every completion `C₀ + F` (`|F| = K - |C₀|`, entries in `foldedUniv q`) has a tree `t` with
`checkDyadicGate K q Q0 false 0 (vecOfMultiset K (C₀.val + F)) t = true`, then `q ∣ ∏ i, v i`
under `HypH K` and `∀ Q ≥ Q0, HypTightH K Q`. -/
theorem prime_dvd_of_census_route {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hTH : ∀ Q ≥ Q0, HypTightH K Q)
    (L : Set (Finset ℕ))
    (hL : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    (hgates : ∀ C₀ ∈ L, C₀ ⊆ foldedUniv q → C₀.card ≤ K →
      ∀ F : Multiset ℕ, F.card = K - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
        ∃ t : DyadicGateTree K,
          checkDyadicGate K q Q0 false 0 (vecOfMultiset K (C₀.val + F)) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_census_route_gates hq hqK H false hTH L hL hgates v hv hprim

/-- **Census Route (`Tight K Q0` / `requireCoprime = true` variant):**
for prime `K + 1` (or whenever `Tight K Q0` is available), every `(C₀, F)` closed by
`checkDyadicGate K q Q0 true 0 (vecOfMultiset K (C₀.val + F)) t = true` gives `q ∣ ∏ i, v i`. -/
theorem prime_dvd_of_census_route_tight {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hT : Tight K Q0)
    (L : Set (Finset ℕ))
    (hL : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    (hgates : ∀ C₀ ∈ L, C₀ ⊆ foldedUniv q → C₀.card ≤ K →
      ∀ F : Multiset ℕ, F.card = K - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
        ∃ t : DyadicGateTree K,
          checkDyadicGate K q Q0 true 0 (vecOfMultiset K (C₀.val + F)) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_census_route_gates hq hqK H true hT L hL hgates v hv hprim

/-- **Orbit-Reduced Census Route:** allows each `(C₀, F)` completion to be verified up to a
unit scaling `u` mod `q` (`mulFoldMultiset q u (C₀.val + F)`), matching production stream/family
deduplication. -/
theorem prime_dvd_of_census_route_orbit {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (L : Set (Finset ℕ))
    (hL : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes K q) C → C ⊆ foldedUniv q → C.card ≤ K →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L)
    (hgates : ∀ C₀ ∈ L, C₀ ⊆ foldedUniv q → C₀.card ≤ K →
      ∀ F : Multiset ℕ, F.card = K - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
        ∃ (u : ℤ) (t : DyadicGateTree K), ¬ (q : ℤ) ∣ u ∧
          checkDyadicGate K q Q0 requireCoprime 0
            (vecOfMultiset K (mulFoldMultiset q u (C₀.val + F))) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq2 : 2 < q := by omega
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  let R : Set (Multiset ℕ) :=
    { M | M.card = K ∧ (∀ y ∈ M, y ∈ foldedUniv q) ∧
      ∃ t : DyadicGateTree K, checkDyadicGate K q Q0 requireCoprime 0 (vecOfMultiset K M) t = true }
  refine criterion_fold_gen hq hqK H Q0 requireCoprime hTight R ?_ ?_ v hv hprim
  · intro c hnd hWF
    obtain ⟨b, C₀, F, hb, hC₀, hC₀U, hC₀K, hFcard, hFmem, heq⟩ :=
      exists_minimal_subcover_unit_orbit hq hq2 L hL hnd hWF
    obtain ⟨u, t, hu, ht⟩ := hgates C₀ hC₀ hC₀U hC₀K F hFcard hFmem
    have hmul_eq : foldClasses q (fun i => (u * b) * c i) = mulFoldMultiset q u (C₀.val + F) := by
      have hfn : (fun i => (u * b) * c i) = (fun i => u * (b * c i)) := funext fun i => by ring
      rw [hfn, ← mulFoldMultiset_foldClasses hq.pos u (fun i => b * c i), heq]
    have hcard_M : (foldClasses q fun i => (u * b) * c i).card = K := by
      simp [foldClasses]
    have hbnd_M : ∀ y ∈ foldClasses q fun i => (u * b) * c i, y ∈ foldedUniv q := fun y hy =>
      mem_foldedUniv_of_mem_foldClasses hq3 hq_odd
        (fun i => not_dvd_mul_of_prime' hq (not_dvd_mul_of_prime' hq hu hb) (hnd i)) hy
    have ht' : checkDyadicGate K q Q0 requireCoprime 0
        (vecOfMultiset K (foldClasses q fun i => (u * b) * c i)) t = true := by
      rwa [hmul_eq]
    exact ⟨u * b, hcard_M, hbnd_M, t, ht'⟩
  · rintro r ⟨hcard, hbnd, t, ht⟩
    have hfold_vec : foldClasses q (vecOfMultiset K r) = r :=
      foldClasses_vecOfMultiset_foldedUniv hq3 hcard hbnd
    refine ⟨t.depth, fun w hWF hfold => ?_⟩
    cases requireCoprime
    · exact altGen_false_iff.mpr
        (altTightH_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_vec.symm))
    · exact altGen_true_iff.mpr
        (alt_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_vec.symm))

/-! ## §2  Subcover Divisibility Route (14-Cover / Block-Prime Route) -/

/-- Unified Subcover Divisibility Route (`AltGen` / `requireCoprime : Bool`):
if at level `l = 2 ^ e`, every witness-free vector `w` mod `l * q` (with `∀ i, ¬ (q : ℤ) ∣ w i`)
either satisfies `AltGen` OR its folded class multiset mod `q` contains a subcover `C₀ ∈ L_sub`
(`C₀ ⊆ foldedUniv q`, `C₀.card ≤ K - 2`) whose completion family `{C₀ + F : |F| = K - |C₀|}` is
closed by `AltGen`, then `q ∣ ∏ i, v i`. -/
theorem prime_dvd_of_subcover_route_gen {K q Q0 e : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (L_sub : Set (Finset ℕ))
    (hL_sub : ∀ C₀ ∈ L_sub, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ K - 2)
    (hpersist : ∀ w : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) → WitnessFree K (2 ^ e * q) w →
      AltGen K q Q0 requireCoprime e w ∨ ∃ C₀ ∈ L_sub, C₀.val ≤ foldClasses q w)
    (hsub : ∀ C₀ ∈ L_sub, ∀ F : Multiset ℕ, F.card = K - C₀.card →
      (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e_F : ℕ, ∀ w : Fin K → ℤ, WitnessFree K (2 ^ e_F * q) w →
        foldClasses q w = C₀.val + F → AltGen K q Q0 requireCoprime e_F w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq2 : 2 < q := by omega
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  let R : Set (Multiset ℕ) := { r | r.card = K ∧ ∀ y ∈ r, y ∈ foldedUniv q }
  refine criterion_fold_gen hq hqK H Q0 requireCoprime hTight R ?_ ?_ v hv hprim
  · intro c hnd _
    refine ⟨1, ?_, fun y hy => mem_foldedUniv_of_mem_foldClasses hq3 hq_odd (fun i => by
      simpa using hnd i) hy⟩
    simp [foldClasses]
  · rintro r ⟨hrcard, hrmem⟩
    by_cases hhas : ∃ C₀ ∈ L_sub, C₀.val ≤ r
    · obtain ⟨C₀, hC₀, hle⟩ := hhas
      obtain ⟨hC₀U, hC₀K⟩ := hL_sub C₀ hC₀
      obtain ⟨F, hFeq⟩ := Multiset.le_iff_exists_add.mp hle
      have hFcard : F.card = K - C₀.card := by
        have hc := congrArg Multiset.card hFeq
        rw [hrcard, Multiset.card_add] at hc
        change K = C₀.card + F.card at hc
        omega
      have hFmem : ∀ y ∈ F, y ∈ foldedUniv q := by
        intro y hy
        exact hrmem y (hFeq ▸ Multiset.mem_add.mpr (Or.inr hy))
      obtain ⟨e_F, he_F⟩ := hsub C₀ hC₀ F hFcard hFmem
      exact ⟨e_F, fun w hWF hfold => he_F w hWF (hfold.trans hFeq)⟩
    · refine ⟨e, fun w hWF hfold => ?_⟩
      have hnd_w : ∀ i, ¬ (q : ℤ) ∣ w i := by
        intro i hdvd
        have h0_mem : 0 ∈ foldClasses q w := by
          unfold foldClasses
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, classOf_zero_of_dvd hdvd⟩
        rw [hfold] at h0_mem
        have h0U := hrmem 0 h0_mem
        rw [foldedUniv, Finset.mem_Icc] at h0U
        omega
      rcases hpersist w hnd_w hWF with hAlt | ⟨C₀, hC₀, hle⟩
      · exact hAlt
      · exact absurd ⟨C₀, hC₀, hfold ▸ hle⟩ hhas

/-- **Subcover Divisibility Route (`Alt` + `Alt` completion form):**
every persistent witness-free row at level `2 ^ e` satisfies `Alt` or contains a subcover
`C₀ ∈ L_sub` whose completion family is closed by `Alt`. -/
theorem prime_dvd_of_subcover_route_alt {K q Q0 e : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hT : Tight K Q0) (L_sub : Set (Finset ℕ))
    (hL_sub : ∀ C₀ ∈ L_sub, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ K - 2)
    (hpersist : ∀ w : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) → WitnessFree K (2 ^ e * q) w →
      Alt K q Q0 e w ∨ ∃ C₀ ∈ L_sub, C₀.val ≤ foldClasses q w)
    (hsub : ∀ C₀ ∈ L_sub, ∀ F : Multiset ℕ, F.card = K - C₀.card →
      (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e_F : ℕ, ∀ w : Fin K → ℤ, WitnessFree K (2 ^ e_F * q) w →
        foldClasses q w = C₀.val + F → Alt K q Q0 e_F w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_subcover_route_gen hq hqK H true hT L_sub hL_sub
    (fun w hnd hWF => (hpersist w hnd hWF).imp altGen_true_iff.mpr id)
    (fun C₀ hC₀ F hFcard hFmem =>
      let ⟨e_F, he_F⟩ := hsub C₀ hC₀ F hFcard hFmem
      ⟨e_F, fun w hWF hfold => altGen_true_iff.mpr (he_F w hWF hfold)⟩)
    v hv hprim

private theorem prime_dvd_of_subcover_route_gates {K q Q0 e : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (L_sub : Set (Finset ℕ))
    (hL_sub : ∀ C₀ ∈ L_sub, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ K - 2)
    (hpersist : ∀ w : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) → WitnessFree K (2 ^ e * q) w →
      AltGen K q Q0 requireCoprime e w ∨ ∃ C₀ ∈ L_sub, C₀.val ≤ foldClasses q w)
    (hgates : ∀ C₀ ∈ L_sub, ∀ F : Multiset ℕ, F.card = K - C₀.card →
      (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ t : DyadicGateTree K,
        checkDyadicGate K q Q0 requireCoprime 0 (vecOfMultiset K (C₀.val + F)) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq3 : 3 ≤ q := by omega
  refine prime_dvd_of_subcover_route_gen hq hqK H requireCoprime hTight L_sub hL_sub hpersist ?_
    v hv hprim
  intro C₀ hC₀ F hFcard hFmem
  obtain ⟨t, ht⟩ := hgates C₀ hC₀ F hFcard hFmem
  obtain ⟨hC₀U, hC₀K⟩ := hL_sub C₀ hC₀
  have hcard : (C₀.val + F).card = K := by
    rw [Multiset.card_add]
    change C₀.card + F.card = K
    omega
  have hbnd : ∀ y ∈ C₀.val + F, y ∈ foldedUniv q := by
    intro y hy
    rcases Multiset.mem_add.mp hy with hyC | hyF
    · exact hC₀U hyC
    · exact hFmem y hyF
  have hfold_vec : foldClasses q (vecOfMultiset K (C₀.val + F)) = C₀.val + F :=
    foldClasses_vecOfMultiset_foldedUniv hq3 hcard hbnd
  refine ⟨t.depth, fun w hWF hfold => ?_⟩
  cases requireCoprime
  · exact altGen_false_iff.mpr
      (altTightH_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_vec.symm))
  · exact altGen_true_iff.mpr
      (alt_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_vec.symm))

/-- **Subcover Divisibility Route (14-cover Prop. 8 route for `K = 16` and `K = 10, 12`):**
if at level `l = 2 ^ e`, every persistent witness-free row `w` mod `l * q` either satisfies `Alt`
OR its folded class multiset mod `q` contains a subcover `C₀ ∈ L_sub` (`|C₀| ≤ K - 2`) whose
completion family `{C₀ + F : |F| = K - |C₀|}` is closed by `checkDyadicGate ... true`, then
`q ∣ ∏ i, v i`. -/
theorem prime_dvd_of_subcover_route {K q Q0 e : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hT : Tight K Q0) (L_sub : Set (Finset ℕ))
    (hL_sub : ∀ C₀ ∈ L_sub, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ K - 2)
    (hpersist : ∀ w : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) → WitnessFree K (2 ^ e * q) w →
      Alt K q Q0 e w ∨ ∃ C₀ ∈ L_sub, C₀.val ≤ foldClasses q w)
    (hgates : ∀ C₀ ∈ L_sub, ∀ F : Multiset ℕ, F.card = K - C₀.card →
      (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ t : DyadicGateTree K,
        checkDyadicGate K q Q0 true 0 (vecOfMultiset K (C₀.val + F)) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_subcover_route_gates hq hqK H true hT L_sub hL_sub
    (fun w hnd hWF => (hpersist w hnd hWF).imp altGen_true_iff.mpr id) hgates v hv hprim

/-- **`K = 16` Subcover Divisibility Route (`257..317`):** discharges `Tight 16 257`
unconditionally via `Lemma11.tight_16_257` (zero `Tight` hypothesis required). -/
theorem prime_dvd_of_subcover_route_16 {q Q0 e : ℕ} (hq : q.Prime) (hq17 : 17 < q)
    (hQ0 : 257 ≤ Q0) (H : HypH 16) (L_sub : Set (Finset ℕ))
    (hL_sub : ∀ C₀ ∈ L_sub, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ 14)
    (hpersist : ∀ w : Fin 16 → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) → WitnessFree 16 (2 ^ e * q) w →
      Alt 16 q Q0 e w ∨ ∃ C₀ ∈ L_sub, C₀.val ≤ foldClasses q w)
    (hgates : ∀ C₀ ∈ L_sub, ∀ F : Multiset ℕ, F.card = 16 - C₀.card →
      (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ t : DyadicGateTree 16,
        checkDyadicGate 16 q Q0 true 0 (vecOfMultiset 16 (C₀.val + F)) t = true)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_subcover_route hq hq17 H (tight_16_of_ge hQ0) L_sub hL_sub hpersist hgates v hv
    hprim

/-- **Composite-`K + 1` Subcover Divisibility Route (block primes at `K = 11, 13, 14, 15`):**
uses `AltTightH` and `∀ Q ≥ Q0, HypTightH K Q` with `checkDyadicGate ... false`. -/
theorem prime_dvd_of_subcover_route_tightH {K q Q0 e : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hTH : ∀ Q ≥ Q0, HypTightH K Q) (L_sub : Set (Finset ℕ))
    (hL_sub : ∀ C₀ ∈ L_sub, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ K - 2)
    (hpersist : ∀ w : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) → WitnessFree K (2 ^ e * q) w →
      AltTightH K q Q0 e w ∨ ∃ C₀ ∈ L_sub, C₀.val ≤ foldClasses q w)
    (hgates : ∀ C₀ ∈ L_sub, ∀ F : Multiset ℕ, F.card = K - C₀.card →
      (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ t : DyadicGateTree K,
        checkDyadicGate K q Q0 false 0 (vecOfMultiset K (C₀.val + F)) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_subcover_route_gates hq hqK H false hTH L_sub hL_sub
    (fun w hnd hWF => (hpersist w hnd hWF).imp altGen_false_iff.mpr id) hgates v hv hprim

/-- **Orbit-Partition Subcover Route:** models the exact `(α)` vs `(β₁, β₂)` split where `R₁` is
a unit-complete family of level-1 rows and persistent lifts at level `2 ^ e` may contain a
unit-orbit translate of a subcover `C₀ ∈ L_sub` (`C₀.val ≤ mulFoldMultiset q u (foldClasses q w)`).
-/
theorem prime_dvd_of_subcover_route_orbits {K q Q0 e : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (R₁ : Set (Multiset ℕ))
    (hR₁ : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ foldClasses q (fun i => a * c i) ∈ R₁)
    (L_sub : Set (Finset ℕ))
    (hL_sub : ∀ C₀ ∈ L_sub, C₀ ⊆ foldedUniv q ∧ C₀.card ≤ K - 2)
    (hpersist : ∀ r ∈ R₁, r.card = K → (∀ y ∈ r, y ∈ foldedUniv q) →
      ∀ w : Fin K → ℤ, WitnessFree K (2 ^ e * q) w → foldClasses q w = r →
        AltGen K q Q0 requireCoprime e w ∨
        ∃ C₀ ∈ L_sub, ∃ u : ℤ, ¬ (q : ℤ) ∣ u ∧ C₀.val ≤ mulFoldMultiset q u (foldClasses q w))
    (hgates : ∀ C₀ ∈ L_sub, ∀ F : Multiset ℕ, F.card = K - C₀.card →
      (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ t : DyadicGateTree K,
        checkDyadicGate K q Q0 requireCoprime 0 (vecOfMultiset K (C₀.val + F)) t = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq2 : 2 < q := by omega
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  let R : Set (Multiset ℕ) := { r | r ∈ R₁ ∧ r.card = K ∧ ∀ y ∈ r, y ∈ foldedUniv q }
  refine criterion_fold_gen hq hqK H Q0 requireCoprime hTight R ?_ ?_ v hv hprim
  · intro c hnd hWF
    obtain ⟨a, ha, haR₁⟩ := hR₁ c hnd hWF
    refine ⟨a, haR₁, by simp [foldClasses], fun y hy => ?_⟩
    exact mem_foldedUniv_of_mem_foldClasses hq3 hq_odd
      (fun i => not_dvd_mul_of_prime' hq ha (hnd i)) hy
  · rintro r ⟨hrR₁, hrcard, hrmem⟩
    by_cases hhas : ∃ C₀ ∈ L_sub, ∃ u : ℤ, ¬ (q : ℤ) ∣ u ∧ C₀.val ≤ mulFoldMultiset q u r
    · obtain ⟨C₀, hC₀, u, hu, hle⟩ := hhas
      obtain ⟨hC₀U, hC₀K⟩ := hL_sub C₀ hC₀
      set r' := mulFoldMultiset q u r
      have hr'card : r'.card = K := by
        dsimp only [r', mulFoldMultiset]; simp [hrcard]
      have hr'mem : ∀ y ∈ r', y ∈ foldedUniv q := by
        intro y hy
        dsimp only [r', mulFoldMultiset] at hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        have hxU := hrmem x hx
        rw [foldedUniv, Finset.mem_Icc] at hxU
        have hxnd : ¬ (q : ℤ) ∣ (x : ℤ) := by
          intro hd
          have hle := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd)
          omega
        exact classOf_mem_foldedUniv hq3 hq_odd (not_dvd_mul_of_prime' hq hu hxnd)
      obtain ⟨F, hFeq⟩ := Multiset.le_iff_exists_add.mp hle
      have hFcard : F.card = K - C₀.card := by
        have hc := congrArg Multiset.card hFeq
        rw [hr'card, Multiset.card_add] at hc
        change K = C₀.card + F.card at hc
        omega
      have hFmem : ∀ y ∈ F, y ∈ foldedUniv q := by
        intro y hy
        exact hr'mem y (hFeq ▸ Multiset.mem_add.mpr (Or.inr hy))
      obtain ⟨t, ht⟩ := hgates C₀ hC₀ F hFcard hFmem
      have hcard_CF : (C₀.val + F).card = K := by
        rw [Multiset.card_add]
        change C₀.card + F.card = K
        omega
      have hbnd_CF : ∀ y ∈ C₀.val + F, y ∈ foldedUniv q := by
        intro y hy
        rcases Multiset.mem_add.mp hy with hyC | hyF
        · exact hC₀U hyC
        · exact hFmem y hyF
      have hfold_vec : foldClasses q (vecOfMultiset K (C₀.val + F)) = C₀.val + F :=
        foldClasses_vecOfMultiset_foldedUniv hq3 hcard_CF hbnd_CF
      refine ⟨t.depth, fun w hWF hfold => ?_⟩
      -- CRT: `u₀ ≡ u (mod q)`, `u₀ ≡ 1 (mod 2 ^ t.depth)`
      have hq_ne2 : q ≠ 2 := by omega
      have hcopN : Nat.Coprime (2 ^ t.depth) q :=
        Nat.Coprime.pow_left t.depth ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq_ne2))
      obtain ⟨x0, y0, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcopN
      set u₀ : ℤ := u * (x0 * ((2 ^ t.depth : ℕ) : ℤ)) + y0 * (q : ℤ)
      have hu₀q : u₀ ≡ u [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨u * y0 - y0, by dsimp only [u₀]; linear_combination -u * hxy⟩
      have hu₀l : u₀ ≡ 1 [ZMOD ((2 ^ t.depth : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨x0 - u * x0, by dsimp only [u₀]; linear_combination -hxy⟩
      have hu₀_nd : ¬ (q : ℤ) ∣ u₀ := by
        intro hd
        exact hu (Int.modEq_zero_iff_dvd.mp (hu₀q.symm.trans (Int.modEq_zero_iff_dvd.mpr hd)))
      have hWF' : WitnessFree K (2 ^ t.depth * q) (fun i => u₀ * w i) := hWF.smul u₀
      have hfold' : foldClasses q (fun i => u₀ * w i) = foldClasses q (vecOfMultiset K (C₀.val +
        F)) := by
        have hcong : foldClasses q (fun i => u₀ * w i) = foldClasses q (fun i => u * w i) :=
          foldClasses_congr _ _ (fun i => hu₀q.mul_right (w i))
        rw [hcong, ← mulFoldMultiset_foldClasses hq.pos u w, hfold]
        exact hFeq.trans hfold_vec.symm
      have hAlt' : AltGen K q Q0 requireCoprime t.depth (fun i => u₀ * w i) := by
        cases requireCoprime
        · exact altGen_false_iff.mpr (altTightH_of_checkDyadicGate_fold hq.pos ht _ hWF' hfold')
        · exact altGen_true_iff.mpr (alt_of_checkDyadicGate_fold hq.pos ht _ hWF' hfold')
      exact AltGen.of_unit_mul_one_mod_pow hq hu₀_nd hu₀l hAlt'
    · refine ⟨e, fun w hWF hfold => ?_⟩
      rcases hpersist r hrR₁ hrcard hrmem w hWF hfold with hAlt | ⟨C₀, hC₀, u, hu, hle⟩
      · exact hAlt
      · exact absurd ⟨C₀, hC₀, u, hu, hfold ▸ hle⟩ hhas

/-! ## §3  Small-Prime Canonical-Parent Tree Route -/

/-- General divisor-chain prime-gate lifting tree (`q → d₁ * q → (d₁ * d₂) * q → …`):
* `divLeaf r` — proper divisibility by `r ≥ 2` dividing the current multiplier `m` (contradicts
  primitivity of `v`);
* `closedLeaf d` — weighted-shift `Closed K m` using divisor `d ∣ m`, `d ≥ 2`;
* `tightLeaf m' b b' ε σ` — tight lift at modulus `m' * q` (`m' ∣ m`, `Q0 ≤ m' * q`) closed by
  `HypTightH` (when `requireCoprime = false`) or `Tight` (when `requireCoprime = true`);
* `witnessLeaf T` — explicit grid witness `T` on the `1 / (m * q)` grid;
* `unitMap u ε σ sub` — explicit unit/sign/permutation normalization mod `m * q` (`Nat.Coprime u (m
* q)`);
* `step d_step children` — branches along arbitrary step factor `d_step ≥ 1` (`m' = d_step * m`),
  requiring every non-witness extension mod `d_step * m * q` to match a child up to signed
  coordinate permutation (`foldClasses (d_step * m * q)`). -/
inductive PrimeLiftTree (K : ℕ) where
  | divLeaf (r : ℕ) : PrimeLiftTree K
  | closedLeaf (d : ℕ) : PrimeLiftTree K
  | tightLeaf (m' : ℕ) (b b' : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)) : PrimeLiftTree K
  | witnessLeaf (T : ℕ) : PrimeLiftTree K
  | unitMap (u : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)) (sub : PrimeLiftTree K) :
      PrimeLiftTree K
  | step (d_step : ℕ) (children : List ((Fin K → ℕ) × PrimeLiftTree K)) : PrimeLiftTree K

/-- Sorted folded class signature of `w : Fin K → ℤ` mod `M` (canonical up to signs and
coordinate permutations). -/
def sortFoldVec (K M : ℕ) (w : Fin K → ℤ) : List ℕ :=
  insSort (· ≤ ·) ((List.finRange K).map (fun i => classOf M (w i)))

theorem multiset_ofList_sortFoldVec (K M : ℕ) (w : Fin K → ℤ) :
    Multiset.ofList (sortFoldVec K M w) = foldClasses M w := by
  unfold sortFoldVec foldClasses
  rw [insSort_eq_insertionSort]
  have hp : Multiset.ofList (List.insertionSort (· ≤ ·)
      ((List.finRange K).map (fun i => classOf M (w i)))) =
      Multiset.ofList ((List.finRange K).map (fun i => classOf M (w i))) :=
    Quotient.sound (List.perm_insertionSort (· ≤ ·) _)
  rw [hp, ← multiset_map_ofList, ← finset_univ_val_eq_finRange K]

/-- Search `M' = 0 .. M' - 1` for a `1 / M'` grid witness refuting `w'`. -/
def hasPrimeGridWitness (K M' : ℕ) (w' : Fin K → ℤ) : Bool :=
  anyFin M' fun T => isIntGridWitnessAt K M' w' T.val

/-- Check whether `w'` matches some child `(wc, _)` in `children` up to signs and coordinate
permutation mod `M'`. -/
def inPrimeLiftChildren (K M' : ℕ) (w' : Fin K → ℤ) :
    List ((Fin K → ℕ) × PrimeLiftTree K) → Bool
  | [] => false
  | (wc, _) :: rest =>
    (sortFoldVec K M' (fun i => (wc i : ℤ)) == sortFoldVec K M' w') ||
    inPrimeLiftChildren K M' w' rest

mutual
/-- **Executable Checker for `PrimeLiftTree K` (`checkPrimeLiftTree`).**
Verifies `tree` at level multiplier `m` (modulus `M = m * q`) and vector `w : Fin K → ℤ`. -/
def checkPrimeLiftTree (K q Q0 : ℕ) (requireCoprime : Bool) (m : ℕ) (w : Fin K → ℤ) :
    PrimeLiftTree K → Bool
  | .divLeaf r =>
    decide (0 < q) && decide (0 < m) &&
    decide (2 ≤ r) && decide (r ∣ m) &&
    allFin K fun i => decide ((r : ℤ) ∣ w i)
  | .closedLeaf d =>
    decide (0 < q) && decide (0 < m) &&
    decide (2 ≤ d) && decide (d ∣ m) &&
    let ρ : Fin K → ℕ := fun i => (w i % (d : ℤ)).toNat
    anyFin K (fun i => decide (¬ d ∣ ρ i)) &&
    decide (sumFin K (fun i => if d ∣ ρ i then 0 else cost K d (ρ i)) < d)
  | .tightLeaf m' b b' ε σ =>
    let Q := m' * q
    decide (0 < q) && decide (0 < m') && decide (m' ∣ m) &&
    decide (Q0 ≤ Q) &&
    (!requireCoprime || decide (Nat.Coprime Q (K + 1))) &&
    ((b * b') % (Q : ℤ) == (1 : ℤ) % (Q : ℤ)) &&
    allFin K (fun i => (ε i == 1) || (ε i == -1)) &&
    allFin K (fun i =>
      (w i % (Q : ℤ) == (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) % (Q : ℤ)))
  | .witnessLeaf T =>
    decide (0 < q) && decide (0 < m) &&
    isIntGridWitnessAt K (m * q) w T
  | .unitMap u ε σ sub =>
    let M := m * q
    decide (0 < q) && decide (0 < m) &&
    decide (Nat.Coprime u.natAbs M) &&
    allFin K (fun i => (ε i == 1) || (ε i == -1)) &&
    checkPrimeLiftTree K q Q0 requireCoprime m (fun i => u * (ε i * w (σ i))) sub
  | .step d_step children =>
    let M := m * q
    let m' := d_step * m
    let M' := m' * q
    decide (0 < q) && decide (0 < m) && decide (0 < d_step) &&
    checkPrimeLiftChildren K q Q0 requireCoprime m' children &&
    allVec K d_step fun δ =>
      let w' : Fin K → ℤ := fun i => w i % (M : ℤ) + (M : ℤ) * ((δ i).val : ℤ)
      inPrimeLiftChildren K M' w' children || hasPrimeGridWitness K M' w'

/-- Recursively check every child subtree in `children` at multiplier `m'`. -/
def checkPrimeLiftChildren (K q Q0 : ℕ) (requireCoprime : Bool) (m' : ℕ) :
    List ((Fin K → ℕ) × PrimeLiftTree K) → Bool
  | [] => true
  | (wc, sub) :: rest =>
    checkPrimeLiftTree K q Q0 requireCoprime m' (fun i => (wc i : ℤ)) sub &&
    checkPrimeLiftChildren K q Q0 requireCoprime m' rest
end

private theorem exists_mem_of_inPrimeLiftChildren {K M' : ℕ} {w' : Fin K → ℤ} :
    ∀ children : List ((Fin K → ℕ) × PrimeLiftTree K),
      inPrimeLiftChildren K M' w' children = true →
      ∃ wc sub, (wc, sub) ∈ children ∧
        foldClasses M' (fun i => (wc i : ℤ)) = foldClasses M' w'
  | [], h => by simp [inPrimeLiftChildren] at h
  | (wc, sub) :: rest, h => by
    unfold inPrimeLiftChildren at h
    rw [Bool.or_eq_true] at h
    rcases h with hhead | htail
    · rw [beq_iff_eq] at hhead
      refine ⟨wc, sub, List.mem_cons_self, ?_⟩
      rw [← multiset_ofList_sortFoldVec K M' (fun i => (wc i : ℤ)),
          ← multiset_ofList_sortFoldVec K M' w', hhead]
    · obtain ⟨wc', sub', hmem, heq⟩ := exists_mem_of_inPrimeLiftChildren rest htail
      exact ⟨wc', sub', List.mem_cons_of_mem _ hmem, heq⟩

private theorem checkPrimeLiftTree_of_mem_children {K q Q0 : ℕ} {requireCoprime : Bool} {m' : ℕ}
    {wc : Fin K → ℕ} {sub : PrimeLiftTree K} :
    ∀ children : List ((Fin K → ℕ) × PrimeLiftTree K),
      checkPrimeLiftChildren K q Q0 requireCoprime m' children = true →
      (wc, sub) ∈ children →
      checkPrimeLiftTree K q Q0 requireCoprime m' (fun i => (wc i : ℤ)) sub = true
  | [], _, hmem => by simp at hmem
  | (wc₀, sub₀) :: rest, hchk, hmem => by
    unfold checkPrimeLiftChildren at hchk
    rw [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; exact hchk.1
    · exact checkPrimeLiftTree_of_mem_children rest hchk.2 htail

private theorem isCoprime_of_natAbs_coprime {u : ℤ} {M : ℕ} (h : Nat.Coprime u.natAbs M) :
    IsCoprime u (M : ℤ) := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr h
  rcases Int.natAbs_eq u with hu | hu
  · exact ⟨a, b, by rw [hu]; exact hab⟩
  · have h2 : (u.natAbs : ℤ) = -u := by omega
    exact ⟨-a, b, by rw [h2] at hab; linear_combination hab⟩

private theorem isCoprime_of_dvd {b0 : ℤ} {M Q : ℕ} (hQ : Q ∣ M)
    (hcop : IsCoprime b0 (M : ℤ)) : IsCoprime b0 (Q : ℤ) := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := hQ
  refine ⟨u, v * (k : ℤ), ?_⟩
  have hkZ : (M : ℤ) = (Q : ℤ) * (k : ℤ) := by exact_mod_cast hk
  linear_combination huv - v * hkZ

private theorem gcd_eq_of_modEq_unit {d : ℕ} (_hd : 0 < d) {a b u : ℤ}
    (hcop : IsCoprime u (d : ℤ)) (hmod : a ≡ u * b [ZMOD (d : ℤ)]) :
    Int.gcd a (d : ℤ) = Int.gcd b (d : ℤ) := by
  obtain ⟨x, y, hxy⟩ := hcop
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hdvd1 : (Int.gcd b (d : ℤ) : ℤ) ∣ a := by
    have hb : (Int.gcd b (d : ℤ) : ℤ) ∣ b := Int.gcd_dvd_left _ _
    have hd1 : (Int.gcd b (d : ℤ) : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_right _ _
    have heq : a = u * b - (d : ℤ) * k := by linarith
    rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hb u) (dvd_mul_of_dvd_left hd1 k)
  have hdvd2 : (Int.gcd a (d : ℤ) : ℤ) ∣ b := by
    have ha : (Int.gcd a (d : ℤ) : ℤ) ∣ a := Int.gcd_dvd_left _ _
    have hd1 : (Int.gcd a (d : ℤ) : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_right _ _
    have heq : b = x * a + (d : ℤ) * (y * b + x * k) := by
      linear_combination -b * hxy + x * hk
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_left hd1 _)
  have h1 : Int.gcd a (d : ℤ) ∣ Int.gcd b (d : ℤ) := by
    change Nat.gcd a.natAbs (d : ℤ).natAbs ∣ Nat.gcd b.natAbs (d : ℤ).natAbs
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hdvd2) (Nat.gcd_dvd_right _ _)
  have h2 : Int.gcd b (d : ℤ) ∣ Int.gcd a (d : ℤ) := by
    change Nat.gcd b.natAbs (d : ℤ).natAbs ∣ Nat.gcd a.natAbs (d : ℤ).natAbs
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hdvd1) (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_antisymm h1 h2

/-- A closed leaf preserves the weighted-shift obstruction under a unit and signs. -/
private theorem not_orbit_of_closedLeaf {K q Q0 m d : ℕ} {requireCoprime : Bool}
    (H : HypH K) {v : Fin K → ℕ} (hv : IsCounterexample v)
    {w : Fin K → ℤ}
    (ht : checkPrimeLiftTree K q Q0 requireCoprime m w (.closedLeaf d) = true)
    {b0 : ℤ} {ε : Fin K → ℤ} {σ : Equiv.Perm (Fin K)}
    (hb0 : IsCoprime b0 ((m * q : ℕ) : ℤ))
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hw : ∀ i, w i ≡ b0 * (ε i * (v (σ i) : ℤ)) [ZMOD ((m * q : ℕ) : ℤ)]) :
    False := by
  unfold checkPrimeLiftTree at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, anyFin_eq_true] at ht
  obtain ⟨⟨⟨⟨_hq, _hm⟩, hd2⟩, hdm⟩, ⟨i₀, hi₀⟩, hcost⟩ := ht
  rw [sumFin_cost_eq_filter] at hcost
  have hdpos : 0 < d := by omega
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  have hdmq : (d : ℤ) ∣ ((m * q : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hdm q)
  have hcop_b0 : IsCoprime b0 (d : ℤ) := isCoprime_of_dvd (Dvd.dvd.mul_right hdm q) hb0
  let ρ : Fin K → ℕ := fun i => (w i % (d : ℤ)).toNat
  have hρ_mod : ∀ i : Fin K, (ρ i : ℤ) ≡ w i [ZMOD (d : ℤ)] := by
    intro i
    change (ρ i : ℤ) % (d : ℤ) = w i % (d : ℤ)
    dsimp only [ρ]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ.ne'), Int.emod_emod]
  have hgcd_eq : ∀ i : Fin K, Nat.gcd (ρ i) d = Nat.gcd (v (σ i)) d := by
    intro i
    have hcop_ε : IsCoprime (ε i) (d : ℤ) := by
      rcases hε i with h1 | h1
      · exact ⟨1, 0, by rw [h1]; ring⟩
      · exact ⟨-1, 0, by rw [h1]; ring⟩
    have hcop_u : IsCoprime (b0 * ε i) (d : ℤ) := hcop_b0.mul_left hcop_ε
    have hmod_i : (ρ i : ℤ) ≡ (b0 * ε i) * (v (σ i) : ℤ) [ZMOD (d : ℤ)] := by
      have h := (hρ_mod i).trans (Int.ModEq.of_dvd hdmq (hw i))
      rwa [← mul_assoc] at h
    have higcd := gcd_eq_of_modEq_unit hdpos hcop_u hmod_i
    simpa using higcd
  have hdvd_iff : ∀ i : Fin K, d ∣ ρ i ↔ d ∣ v (σ i) := by
    intro i
    rw [← Nat.gcd_eq_right_iff_dvd, ← Nat.gcd_eq_right_iff_dvd, hgcd_eq i]
  have hcost_eq : ∀ i : Fin K, cost K d (ρ i) = cost K d (v (σ i)) := by
    intro i; unfold cost; rw [hgcd_eq i]
  have hE : ∃ j : Fin K, ¬ d ∣ v j := ⟨σ i₀, fun h => hi₀ ((hdvd_iff i₀).mpr h)⟩
  have hsum_v : ∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬ d ∣ v j), cost K d (v j) < d := by
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬ d ∣ v j), cost K d (v j) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ d ∣ ρ i), cost K d (ρ i) := by
      simp_rw [Finset.sum_filter]
      rw [← Equiv.sum_comp σ]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hdi : d ∣ ρ i
      · have hdi' : d ∣ v (σ i) := (hdvd_iff i).mp hdi
        simp [hdi, hdi']
      · have hdi' : ¬ d ∣ v (σ i) := fun h => hdi ((hdvd_iff i).mpr h)
        simp [hdi, hdi', hcost_eq i]
    rw [hsum_eq]
    exact hcost
  exact hv.2 (weighted_shift H v hv.1 d hd2 hE hsum_v)

/-- A tight leaf identifies an orbit covered by the uniform tightness hypothesis. -/
private theorem not_orbit_of_tightLeaf {K q Q0 m m' : ℕ} {requireCoprime : Bool}
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    {w : Fin K → ℤ} {b b' : ℤ} {ε_t : Fin K → ℤ} {σ_t : Equiv.Perm (Fin K)}
    (ht : checkPrimeLiftTree K q Q0 requireCoprime m w (.tightLeaf m' b b' ε_t σ_t) = true)
    {b0 : ℤ} {ε : Fin K → ℤ} {σ : Equiv.Perm (Fin K)}
    (hb0 : IsCoprime b0 ((m * q : ℕ) : ℤ))
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hw : ∀ i, w i ≡ b0 * (ε i * (v (σ i) : ℤ)) [ZMOD ((m * q : ℕ) : ℤ)]) :
    False := by
  unfold checkPrimeLiftTree at ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    allFin_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨_hq, _hm'⟩, hm'm⟩, hQ0⟩, hcop⟩, hbb'⟩, hε_t⟩, hw_t⟩ := ht
  set Q := m' * q
  have hQm : Q ∣ m * q := Nat.mul_dvd_mul_right hm'm q
  have hQmZ : (Q : ℤ) ∣ ((m * q : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hQm
  have hcop_b0 : IsCoprime b0 (Q : ℤ) := isCoprime_of_dvd hQm hb0
  obtain ⟨b0', yQ, hb0'⟩ := hcop_b0
  have hb0_inv : b0 * b0' ≡ 1 [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨yQ, by linear_combination -hb0'⟩
  have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
    intro i z; rcases hε i with h1 | h1 <;> rw [h1] <;> ring
  have hlift_v : IsTightLift K Q (fun j => (v j : ℤ)) := by
    refine ⟨b0' * b, b' * b0, fun j => ε (σ.symm j) * ε_t (σ.symm j),
      σ.symm.trans σ_t, ?_, ?_, fun j => ?_⟩
    · have hprod : (b0' * b) * (b' * b0) = (b0 * b0') * (b * b') := by ring
      rw [hprod]
      simpa using hb0_inv.mul hbb'
    · intro j
      rcases hε (σ.symm j) with h1 | h1 <;> rcases hε_t (σ.symm j) with h2 | h2 <;>
        simp [h1, h2]
    · set i := σ.symm j
      have hwi_Q : w i ≡ b0 * (ε i * (v j : ℤ)) [ZMOD (Q : ℤ)] := by
        have h := Int.ModEq.of_dvd hQmZ (hw i)
        simpa [i, σ.apply_symm_apply j] using h
      have hwi_t : w i ≡ b * (ε_t i * (((σ_t i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)] := hw_t i
      have h1 : b0 * (ε i * (v j : ℤ)) ≡ b * (ε_t i * (((σ_t i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)] :=
        hwi_Q.symm.trans hwi_t
      have h2 : ε i * (b0' * (b0 * (ε i * (v j : ℤ)))) ≡
          ε i * (b0' * (b * (ε_t i * (((σ_t i : ℕ) : ℤ) + 1)))) [ZMOD (Q : ℤ)] :=
        (h1.mul_left b0').mul_left (ε i)
      have hlhs : ε i * (b0' * (b0 * (ε i * (v j : ℤ)))) ≡ (v j : ℤ) [ZMOD (Q : ℤ)] := by
        have he : ε i * (b0' * (b0 * (ε i * (v j : ℤ)))) = (b0 * b0') * (ε i * (ε i * (v j : ℤ)))
          := by
          ring
        rw [he, hεsq]
        simpa using hb0_inv.mul_right (v j : ℤ)
      have hrhs : ε i * (b0' * (b * (ε_t i * (((σ_t i : ℕ) : ℤ) + 1)))) =
          (b0' * b) * ((ε i * ε_t i) * ((((σ.symm.trans σ_t) j : ℕ) : ℤ) + 1)) := by
        simp only [Equiv.trans_apply, i]
        ring
      rw [hrhs] at h2
      exact hlhs.symm.trans h2
  cases requireCoprime
  · simp only [Bool.false_eq_true, ↓reduceIte] at hTight
    exact hv.2 (tight_lift_hasLR_of_H (hTight Q hQ0) hprim hlift_v)
  · simp only [↓reduceIte] at hTight
    have hcopQ : Nat.Coprime Q (K + 1) := by
      rcases hcop with hf | hc
      · cases hf
      · exact hc
    exact hv.2 (tight_lift_hasLR_of_tight hTight hQ0 hcopQ hprim hlift_v)

/-- Core inductive soundness of `checkPrimeLiftTree`: no primitive counterexample `v` can hit
the unit/sign/permutation orbit of a verified node `w` mod `m * q`. -/
theorem not_orbit_of_checkPrimeLiftTree {K q Q0 : ℕ} {requireCoprime : Bool}
    (H : HypH K)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ (t : PrimeLiftTree K) (m : ℕ) (w : Fin K → ℤ),
      checkPrimeLiftTree K q Q0 requireCoprime m w t = true →
      ∀ (b0 : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
        IsCoprime b0 ((m * q : ℕ) : ℤ) →
        (∀ i, ε i = 1 ∨ ε i = -1) →
        (∀ i, w i ≡ b0 * (ε i * (v (σ i) : ℤ)) [ZMOD ((m * q : ℕ) : ℤ)]) →
        False
  | .divLeaf r, m, w, ht, b0, ε, σ, hb0, hε, hw => by
    unfold checkPrimeLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨⟨_hq, _hm⟩, hr2⟩, hrm⟩, hall⟩ := ht
    have hrmq : (r : ℤ) ∣ ((m * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hrm q)
    have hcop_r : IsCoprime b0 (r : ℤ) := isCoprime_of_dvd (Dvd.dvd.mul_right hrm q) hb0
    have hdv : ∀ j : Fin K, r ∣ v j := by
      intro j
      set i := σ.symm j
      have h1 : (r : ℤ) ∣ w i := hall i
      have hmod : w i ≡ b0 * (ε i * (v (σ i) : ℤ)) [ZMOD (r : ℤ)] :=
        Int.ModEq.of_dvd hrmq (hw i)
      have h2 : (r : ℤ) ∣ b0 * (ε i * (v (σ i) : ℤ)) :=
        Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr h1))
      have h3 : (r : ℤ) ∣ ε i * (v (σ i) : ℤ) := hcop_r.symm.dvd_of_dvd_mul_left h2
      have h4 : (r : ℤ) ∣ (v (σ i) : ℤ) := by
        have hmul := dvd_mul_of_dvd_right h3 (ε i)
        rcases hε i with hε1 | hε1 <;> rw [hε1] at hmul
        · simpa using hmul
        · simpa [show -1 * (v (σ i) : ℤ) * -1 = (v (σ i) : ℤ) by ring] using hmul
      have hvj : (r : ℤ) ∣ (v j : ℤ) := by
        simpa [i, σ.apply_symm_apply j] using h4
      exact Int.natCast_dvd_natCast.mp hvj
    have hr1 := hprim r hdv
    omega
  | .closedLeaf _, _, _, ht, _, _, _, hb0, hε, hw =>
    not_orbit_of_closedLeaf H hv ht hb0 hε hw
  | .tightLeaf _ _ _ _ _, _, _, ht, _, _, _, hb0, hε, hw =>
    not_orbit_of_tightLeaf hTight hv hprim ht hb0 hε hw
  | .witnessLeaf T, m, w, ht, b0, ε, σ, _hb0, hε, hw => by
    unfold checkPrimeLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hq, hm⟩, hwit⟩ := ht
    have hMpos : 0 < m * q := Nat.mul_pos hm hq
    have hWF_v : WitnessFree K (m * q) (fun i => (v i : ℤ)) :=
      witnessFree_of_counterexample v hv.2 (m * q)
    have hWF_w : WitnessFree K (m * q) w :=
      (witnessFree_congr hMpos hw).mpr (((hWF_v.perm σ).signs ε hε).smul b0)
    exact not_witnessFree_of_isIntGridWitnessAt hwit hWF_w
  | .unitMap u ε_u σ_u sub, m, w, ht, b0, ε, σ, hb0, hε, hw => by
    unfold checkPrimeLiftTree at ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allFin_eq_true,
      beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨_hq, _hm⟩, hcop_u⟩, hε_u⟩, hsub⟩ := ht
    have hiscop_u : IsCoprime u ((m * q : ℕ) : ℤ) := isCoprime_of_natAbs_coprime hcop_u
    have hiscop_ub : IsCoprime (u * b0) ((m * q : ℕ) : ℤ) := hiscop_u.mul_left hb0
    refine not_orbit_of_checkPrimeLiftTree H hTight hv hprim sub m
      (fun i => u * (ε_u i * w (σ_u i))) hsub (u * b0)
      (fun i => ε_u i * ε (σ_u i)) (σ_u.trans σ) hiscop_ub ?_ ?_
    · intro i
      rcases hε_u i with h1 | h1 <;> rcases hε (σ_u i) with h2 | h2 <;> simp [h1, h2]
    · intro i
      have h1 := ((hw (σ_u i)).mul_left (ε_u i)).mul_left u
      have he1 : u * (ε_u i * (b0 * (ε (σ_u i) * (v (σ (σ_u i)) : ℤ)))) =
          (u * b0) * ((ε_u i * ε (σ_u i)) * (v ((σ_u.trans σ) i) : ℤ)) := by
        simp only [Equiv.trans_apply]; ring
      rwa [he1] at h1
  | .step d_step children, m, w, ht, b0, ε, σ, hb0, hε, hw => by
    unfold checkPrimeLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allVec_eq_true] at ht
    obtain ⟨⟨⟨⟨hq, hm⟩, hd⟩, hch⟩, hcov⟩ := ht
    set M := m * q
    set m' := d_step * m
    set M' := m' * q
    have hMpos : 0 < M := Nat.mul_pos hm hq
    have hM'pos : 0 < M' := Nat.mul_pos (Nat.mul_pos hd hm) hq
    have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
    have hM'Z : (0 : ℤ) < (M' : ℤ) := by exact_mod_cast hM'pos
    have hM'_eq : M' = d_step * M := by dsimp only [M', m', M]; ring
    have hM'Z_eq : (M' : ℤ) = (d_step : ℤ) * (M : ℤ) := by exact_mod_cast hM'_eq
    obtain ⟨b0', hb0'_cop, hb0'_mod⟩ := exists_unit_lift hMpos hd hb0
    rw [← hM'_eq] at hb0'_cop
    let w_top : Fin K → ℤ := fun i => b0' * (ε i * (v (σ i) : ℤ))
    have hw_top_M : ∀ i : Fin K, w_top i ≡ w i [ZMOD (M : ℤ)] := by
      intro i
      have h1 : b0' * (ε i * (v (σ i) : ℤ)) ≡ b0 * (ε i * (v (σ i) : ℤ)) [ZMOD (M : ℤ)] :=
        hb0'_mod.mul_right _
      exact h1.trans (hw i).symm
    let δ : Fin K → Fin d_step := fun i =>
      ⟨((w_top i % (M' : ℤ)) / (M : ℤ)).toNat, by
        set r := w_top i % (M' : ℤ)
        have hr0 : 0 ≤ r := Int.emod_nonneg _ hM'Z.ne'
        have hrM' : r < (d_step : ℤ) * (M : ℤ) := by
          rw [← hM'Z_eq]; exact Int.emod_lt_of_pos _ hM'Z
        have hq0 : 0 ≤ r / (M : ℤ) := Int.ediv_nonneg hr0 hMZ.le
        have hq_lt : r / (M : ℤ) < (d_step : ℤ) := by
          rw [Int.ediv_lt_iff_lt_mul hMZ]; linarith
        omega⟩
    let w' : Fin K → ℤ := fun i => w i % (M : ℤ) + (M : ℤ) * ((δ i).val : ℤ)
    have hw_top_w' : ∀ i : Fin K, w_top i ≡ w' i [ZMOD (M' : ℤ)] := by
      intro i
      set r := w_top i % (M' : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg _ hM'Z.ne'
      have hq0 : 0 ≤ r / (M : ℤ) := Int.ediv_nonneg hr0 hMZ.le
      have hδ_val : ((δ i).val : ℤ) = r / (M : ℤ) := Int.toNat_of_nonneg hq0
      have hr_div : (M : ℤ) * (r / (M : ℤ)) + r % (M : ℤ) = r :=
        Int.mul_ediv_add_emod r (M : ℤ)
      have hr_mod : r % (M : ℤ) = w i % (M : ℤ) := by
        have h1 : r ≡ w_top i [ZMOD (M' : ℤ)] := Int.emod_emod (w_top i) (M' : ℤ)
        have h2 : r ≡ w_top i [ZMOD (M : ℤ)] :=
          Int.ModEq.of_dvd ⟨(d_step : ℤ), by rw [hM'Z_eq]; ring⟩ h1
        exact h2.trans (hw_top_M i)
      have hr_eq_w' : r = w' i := by
        dsimp only [w']
        rw [hδ_val, ← hr_mod]
        linarith
      change w_top i % (M' : ℤ) = w' i % (M' : ℤ)
      change r = w' i % (M' : ℤ)
      rw [← hr_eq_w']
      exact (Int.emod_eq_of_lt hr0 (by exact Int.emod_lt_of_pos _ hM'Z)).symm
    have hδ := hcov δ
    rw [Bool.or_eq_true] at hδ
    rcases hδ with hin | hwit
    · obtain ⟨wc, sub, hmem, hfold_eq⟩ := exists_mem_of_inPrimeLiftChildren children hin
      have hsub_ok : checkPrimeLiftTree K q Q0 requireCoprime m' (fun i => (wc i : ℤ)) sub = true :=
        checkPrimeLiftTree_of_mem_children children hch hmem
      obtain ⟨ε₁, σ₁, hε₁, hcong₁⟩ := exists_signs_perm_of_foldClasses_eq hM'pos hfold_eq.symm
      have hcong_wc : ∀ i : Fin K,
          (wc i : ℤ) ≡ b0' * ((ε₁ i * ε (σ₁ i)) * (v (σ (σ₁ i)) : ℤ)) [ZMOD (M' : ℤ)] := by
        intro i
        have h1 : (wc i : ℤ) ≡ ε₁ i * w' (σ₁ i) [ZMOD (M' : ℤ)] := (hcong₁ i).symm
        have h2 : ε₁ i * w' (σ₁ i) ≡ ε₁ i * w_top (σ₁ i) [ZMOD (M' : ℤ)] :=
          (hw_top_w' (σ₁ i)).symm.mul_left (ε₁ i)
        have h3 := h1.trans h2
        have he : ε₁ i * w_top (σ₁ i) = b0' * ((ε₁ i * ε (σ₁ i)) * (v (σ (σ₁ i)) : ℤ)) := by
          dsimp only [w_top]; ring
        rwa [he] at h3
      refine not_orbit_of_checkPrimeLiftTree H hTight hv hprim sub m'
        (fun i => (wc i : ℤ)) hsub_ok b0' (fun i => ε₁ i * ε (σ₁ i)) (σ₁.trans σ) hb0'_cop ?_ ?_
      · intro i
        rcases hε₁ i with h1 | h1 <;> rcases hε (σ₁ i) with h2 | h2 <;> simp [h1, h2]
      · exact hcong_wc
    · unfold hasPrimeGridWitness at hwit
      rw [anyFin_eq_true] at hwit
      obtain ⟨T, hT⟩ := hwit
      have hWF_v : WitnessFree K M' (fun i => (v i : ℤ)) :=
        witnessFree_of_counterexample v hv.2 M'
      have hWF_top : WitnessFree K M' w_top := ((hWF_v.perm σ).signs ε hε).smul b0'
      have hWF_w' : WitnessFree K M' w' := (witnessFree_congr hM'pos hw_top_w').mp hWF_top
      exact not_witnessFree_of_isIntGridWitnessAt hT hWF_w'
termination_by t => sizeOf t
decreasing_by
  · simp_wf
  · have hsz := List.sizeOf_lt_of_mem hmem
    simp only [Prod.mk.sizeOf_spec] at hsz
    simp_wf
    omega

/-- Root checker for a list of `(rc, tree)` pairs at level `m = 1` (`M = q`). -/
def checkPrimeLiftRoots (K q Q0 : ℕ) (requireCoprime : Bool)
    (roots : List ((Fin K → ℕ) × PrimeLiftTree K)) : Bool :=
  roots.all (fun p => checkPrimeLiftTree K q Q0 requireCoprime 1 (fun i => (p.1 i : ℤ)) p.2)

/-- Unified divisor-chain tree route soundness (`requireCoprime : Bool`). -/
theorem prime_dvd_of_checkPrimeLiftTree_gen {K q Q0 : ℕ} (hq : q.Prime) (_hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    (roots : List ((Fin K → ℕ) × PrimeLiftTree K))
    (hroots : checkPrimeLiftRoots K q Q0 requireCoprime roots = true)
    (hcov : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ ∃ p ∈ roots,
        foldClasses q (fun i => a * c i) = foldClassesNat q p.1)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  by_contra hnd
  have hnd' : ∀ i, ¬ (q : ℤ) ∣ ((v i : ℕ) : ℤ) := fun i hi =>
    hnd ((Int.natCast_dvd_natCast.mp hi).trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  have hWF1 : WitnessFree K q (fun i => (v i : ℤ)) := witnessFree_of_counterexample v hv.2 q
  obtain ⟨a, ha, ⟨rc, tree⟩, hmem, hfold⟩ := hcov (fun i => (v i : ℤ)) hnd' hWF1
  unfold checkPrimeLiftRoots at hroots
  rw [List.all_eq_true] at hroots
  have htree : checkPrimeLiftTree K q Q0 requireCoprime 1 (fun i => (rc i : ℤ)) tree = true :=
    hroots (rc, tree) hmem
  have hfold' : foldClasses q (fun i => a * (v i : ℤ)) = foldClasses q (fun i => (rc i : ℤ)) :=
    hfold
  obtain ⟨ε, σ, hε, hcong⟩ := exists_signs_perm_of_foldClasses_eq hq.pos hfold'
  have hcop_a : IsCoprime a ((1 * q : ℕ) : ℤ) := by
    rw [one_mul]
    have hnd_nat : ¬ q ∣ a.natAbs := fun h => ha (Int.natCast_dvd.mpr h)
    exact isCoprime_of_natAbs_coprime ((hq.coprime_iff_not_dvd.mpr hnd_nat).symm)
  have hcong' : ∀ i : Fin K,
      (rc i : ℤ) ≡ a * (ε i * (v (σ i) : ℤ)) [ZMOD ((1 * q : ℕ) : ℤ)] := by
    intro i
    have h := (hcong i).symm
    rw [one_mul]
    have he : ε i * (a * (v (σ i) : ℤ)) = a * (ε i * (v (σ i) : ℤ)) := by ring
    rwa [he] at h
  exact @not_orbit_of_checkPrimeLiftTree K q Q0 requireCoprime H hTight v hv hprim tree 1
    (fun i => (rc i : ℤ)) htree a ε σ hcop_a hε hcong'

/-- **Small-Prime Divisor-Chain Tree Route (`prime_dvd_of_checkPrimeLiftTree`, composite `K + 1`):**
if `roots` passes `checkPrimeLiftRoots K q Q0 false roots = true` and hits every unit orbit of
level-1 witness-free vectors mod `q`, then under `HypH K` and `∀ Q ≥ Q0, HypTightH K Q`,
`q ∣ ∏ i, v i` for every primitive counterexample `v`. -/
theorem prime_dvd_of_checkPrimeLiftTree {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hTH : ∀ Q ≥ Q0, HypTightH K Q)
    (roots : List ((Fin K → ℕ) × PrimeLiftTree K))
    (hroots : checkPrimeLiftRoots K q Q0 false roots = true)
    (hcov : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ ∃ p ∈ roots,
        foldClasses q (fun i => a * c i) = foldClassesNat q p.1)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_checkPrimeLiftTree_gen hq hqK H false hTH roots hroots hcov v hv hprim

/-- **Small-Prime Divisor-Chain Tree Route (`Tight K Q0` / `requireCoprime = true` form):**
same conclusion as `prime_dvd_of_checkPrimeLiftTree` using `Tight K Q0`. -/
theorem prime_dvd_of_checkPrimeLiftTree_tight {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hT : Tight K Q0)
    (roots : List ((Fin K → ℕ) × PrimeLiftTree K))
    (hroots : checkPrimeLiftRoots K q Q0 true roots = true)
    (hcov : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ ∃ p ∈ roots,
        foldClasses q (fun i => a * c i) = foldClassesNat q p.1)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_checkPrimeLiftTree_gen hq hqK H true hT roots hroots hcov v hv hprim

/-- Check whether `M` matches the folded classes of some entry in `roots`. -/
def inPrimeRootsList {K : ℕ} (q : ℕ) (M : Multiset ℕ) :
    List ((Fin K → ℕ) × PrimeLiftTree K) → Bool
  | [] => false
  | (rc, _) :: rest => decide (M = foldClassesNat q rc) || inPrimeRootsList q M rest

private theorem exists_mem_of_inPrimeRootsList {K q : ℕ} {M : Multiset ℕ} :
    ∀ roots : List ((Fin K → ℕ) × PrimeLiftTree K),
      inPrimeRootsList q M roots = true →
      ∃ p ∈ roots, M = foldClassesNat q p.1
  | [], h => by simp [inPrimeRootsList] at h
  | (rc, sub) :: rest, h => by
    unfold inPrimeRootsList at h
    rw [Bool.or_eq_true] at h
    rcases h with hhead | htail
    · rw [decide_eq_true_eq] at hhead
      exact ⟨(rc, sub), List.mem_cons_self, hhead⟩
    · obtain ⟨p, hp, heq⟩ := exists_mem_of_inPrimeRootsList rest htail
      exact ⟨p, List.mem_cons_of_mem _ hp, heq⟩

/-- Check whether `M` or a unit multiple `a • M` (`1 ≤ a < q`) matches an entry of `roots`. -/
def inPrimeRootsOrbits {K : ℕ} (q : ℕ) (M : Multiset ℕ)
    (roots : List ((Fin K → ℕ) × PrimeLiftTree K)) : Bool :=
  anyFin (q - 1) fun j =>
    inPrimeRootsList q (mulFoldMultiset q ((j.val + 1 : ℕ) : ℤ) M) roots

/-- **End-to-End Executable Small-Prime Certificate Checker (`checkPrimeLiftCert`).**
Combines a level-1 `CoverTree` with `PrimeLiftTree` divisor-chain trees covering all `kExtensions`.
-/
def checkPrimeLiftCert (K q Q0 : ℕ) (requireCoprime : Bool)
    (coverTree : CoverTree ℕ (FoldedTime q))
    (roots : List ((Fin K → ℕ) × PrimeLiftTree K)) : Bool :=
  checkCoverTree (coveredTimes K q) K {1} ((foldedUniv q).erase 1) coverTree &&
  checkPrimeLiftRoots K q Q0 requireCoprime roots &&
  let minCovs1 := emittedCovers (coveredTimes K q) K {1} coverTree
  let exts := kExtensions K (foldedUniv q) minCovs1
  decide (∀ M ∈ exts, inPrimeRootsOrbits q M roots = true)

private theorem prime_dvd_of_checkPrimeLiftCert_gen {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (requireCoprime : Bool)
    (hTight : if requireCoprime then Tight K Q0 else ∀ Q ≥ Q0, HypTightH K Q)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {roots : List ((Fin K → ℕ) × PrimeLiftTree K)}
    (hcert : checkPrimeLiftCert K q Q0 requireCoprime coverTree roots = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact hpos
  have hq2 : 2 < q := by omega
  unfold checkPrimeLiftCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨hcov, hroots⟩, hexts⟩ := hcert
  refine prime_dvd_of_checkPrimeLiftTree_gen hq hqK H requireCoprime hTight roots hroots ?_
    v hv hprim
  intro c hnd hWF
  obtain ⟨a₀, ha₀, hM⟩ := exists_unit_mem_kExtensions_of_coverTree hq hq2 hcov hnd hWF
  have horb := hexts _ hM
  unfold inPrimeRootsOrbits at horb
  rw [anyFin_eq_true] at horb
  obtain ⟨j, hj⟩ := horb
  obtain ⟨p, hp, hEq⟩ := exists_mem_of_inPrimeRootsList roots hj
  rw [mulFoldMultiset_foldClasses hq.pos] at hEq
  have hj_nd : ¬ (q : ℤ) ∣ ((j.val + 1 : ℕ) : ℤ) := by
    intro hd
    have hle := Nat.le_of_dvd (Nat.succ_pos _) (Int.natCast_dvd_natCast.mp hd)
    have hj_lt : j.val < q - 1 := j.isLt
    omega
  refine ⟨((j.val + 1 : ℕ) : ℤ) * a₀, not_dvd_mul_of_prime' hq hj_nd ha₀, p, hp, ?_⟩
  simpa [mul_assoc] using hEq

/-- **End-to-End Soundness of `checkPrimeLiftCert` (composite `K + 1`, e.g., `K = 17` primes
`31, 53, 71`):** a single `checkPrimeLiftCert K q Q0 false coverTree roots = true` implies
`q ∣ ∏ i, v i` under `HypH K` and `∀ Q ≥ Q0, HypTightH K Q`. -/
theorem prime_dvd_of_checkPrimeLiftCert {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hTH : ∀ Q ≥ Q0, HypTightH K Q)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {roots : List ((Fin K → ℕ) × PrimeLiftTree K)}
    (hcert : checkPrimeLiftCert K q Q0 false coverTree roots = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_checkPrimeLiftCert_gen hq hqK H false hTH hcert v hv hprim

/-- **End-to-End Soundness of `checkPrimeLiftCert` (`Tight K Q0` / `requireCoprime = true` form):**
for prime `K + 1` or when `Tight K Q0` is available, `checkPrimeLiftCert K q Q0 true ... = true`
implies `q ∣ ∏ i, v i`. -/
theorem prime_dvd_of_checkPrimeLiftCert_tight {K q Q0 : ℕ} (hq : q.Prime) (hqK : K + 1 < q)
    (H : HypH K) (hT : Tight K Q0)
    {coverTree : CoverTree ℕ (FoldedTime q)}
    {roots : List ((Fin K → ℕ) × PrimeLiftTree K)}
    (hcert : checkPrimeLiftCert K q Q0 true coverTree roots = true)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_checkPrimeLiftCert_gen hq hqK H true hT hcert v hv hprim

/-! ### Abstract Canonical-Parent Tree Completeness (`Lemma RC`) -/

/-- A vector `w : Fin K → ℤ` contains a unit multiple mod `M` of configuration `X : Multiset ℕ`. -/
def ContainsUnitMult {K : ℕ} (M : ℕ) (X : Multiset ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ u : ℤ, IsCoprime u (M : ℤ) ∧
    X.map (fun x : ℕ => classOf M (u * (x : ℤ))) ≤ foldClasses M w

/-- A `K`-element configuration `X : Multiset ℕ` is a tight configuration at level `m` over `q`
with threshold `Q0` if some `m' ∣ m` with `Q0 ≤ m' * q` puts `X` in the unit orbit of `(1..K)`
mod `m' * q`. -/
def IsTightConfig (K q Q0 m : ℕ) (X : Multiset ℕ) : Prop :=
  X.card = K ∧
  ∃ m' : ℕ, 0 < m' ∧ m' ∣ m ∧ Q0 ≤ m' * q ∧
    ∃ (b b' : ℤ), b * b' ≡ 1 [ZMOD ((m' * q : ℕ) : ℤ)] ∧
      X.map (fun x : ℕ => classOf (m' * q) (b * (x : ℤ))) =
        foldClasses (m' * q) (fun i : Fin K => ((i : ℕ) : ℤ) + 1)

private theorem classOf_dvd_mul_classOf {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M ∣ N)
    (u : ℤ) (z : ℤ) :
    classOf M (u * (classOf N z : ℤ)) = classOf M (u * z) := by
  obtain ⟨ε, hε, hmod⟩ := exists_sign_classOf_modEq hN z
  have hmodM : (classOf N z : ℤ) ≡ ε * z [ZMOD (M : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hMN) hmod
  rw [classOf_congr (hmodM.mul_left u)]
  rcases hε with rfl | rfl
  · rw [one_mul]
  · rw [show u * (-1 * z) = -(u * z) by ring, classOf_neg hM]

private theorem hasLR_of_containsUnitMult_tightConfig {K q Q0 m : ℕ} (hq : q.Prime)
    (hTH : ∀ Q ≥ Q0, HypTightH K Q) {v : Fin K → ℕ} (hprim : IsPrimitive v)
    {X : Multiset ℕ} (hm : 0 < m)
    (hcont : ContainsUnitMult (m * q) X (fun i => (v i : ℤ)))
    (htight : IsTightConfig K q Q0 m X) :
    HasLR v := by
  obtain ⟨u, hu, hle⟩ := hcont
  obtain ⟨hcard, m', hm', hm'm, hQ0, b, b', hbb', hXeq⟩ := htight
  set Q := m' * q
  have hQpos : 0 < Q := Nat.mul_pos hm' hq.pos
  have hmqPos : 0 < m * q := Nat.mul_pos hm hq.pos
  have hQm : Q ∣ m * q := Nat.mul_dvd_mul_right hm'm q
  have heq_m : X.map (fun x : ℕ => classOf (m * q) (u * (x : ℤ))) =
      foldClasses (m * q) (fun i => (v i : ℤ)) := by
    have hc1 : (X.map (fun x : ℕ => classOf (m * q) (u * (x : ℤ)))).card = K := by simp [hcard]
    have hc2 : (foldClasses (m * q) (fun i => (v i : ℤ))).card = K := by simp [foldClasses]
    exact Multiset.eq_of_le_of_card_le hle (by omega)
  have hred := congrArg (Multiset.map (fun z : ℕ => classOf Q (z : ℤ))) heq_m
  have h1 : (X.map (fun x : ℕ => classOf (m * q) (u * (x : ℤ)))).map
        (fun z : ℕ => classOf Q (z : ℤ)) =
      X.map (fun x : ℕ => classOf Q (u * (x : ℤ))) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simpa only [Function.comp_def, one_mul] using
      classOf_dvd_mul_classOf hQpos hmqPos hQm 1 (u * (x : ℤ))
  have h2 : (foldClasses (m * q) (fun i => (v i : ℤ))).map
        (fun z : ℕ => classOf Q (z : ℤ)) =
      foldClasses Q (fun i => (v i : ℤ)) := by
    unfold foldClasses
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simpa only [Function.comp_def, one_mul] using
      classOf_dvd_mul_classOf hQpos hmqPos hQm 1 (v i : ℤ)
  rw [h1, h2] at hred
  obtain ⟨u', y', hu'⟩ := isCoprime_of_dvd hQm hu
  have hu_inv : u * u' ≡ 1 [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨y', by linear_combination -hu'⟩
  have hfold_bu' : foldClasses Q (fun i => (b * u') * (v i : ℤ)) =
      foldClasses Q (fun i : Fin K => ((i : ℕ) : ℤ) + 1) := by
    have hmul1 : foldClasses Q (fun i => (b * u') * (v i : ℤ)) =
        (foldClasses Q (fun i => (v i : ℤ))).map
          (fun z : ℕ => classOf Q ((b * u') * (z : ℤ))) := by
      unfold foldClasses
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      exact (classOf_mul_classOf_right hQpos (b * u') (v i : ℤ)).symm
    rw [hmul1, ← hred, Multiset.map_map]
    have heq_map : X.map ((fun z : ℕ => classOf Q ((b * u') * (z : ℤ))) ∘
          fun x : ℕ => classOf Q (u * (x : ℤ))) =
        X.map (fun x : ℕ => classOf Q (b * (x : ℤ))) := by
      refine Multiset.map_congr rfl fun x _ => ?_
      change classOf Q ((b * u') * (classOf Q (u * (x : ℤ)) : ℤ)) = classOf Q (b * (x : ℤ))
      rw [classOf_mul_classOf_right hQpos]
      apply classOf_congr
      have h := (hu_inv.mul_left b).mul_right (x : ℤ)
      rw [mul_one] at h
      have e1 : b * u' * (u * (x : ℤ)) = b * (u * u') * (x : ℤ) := by ring
      rwa [e1]
    rw [heq_map, hXeq]
  obtain ⟨ε, σ, hε, hcong⟩ := exists_signs_perm_of_foldClasses_eq hQpos hfold_bu'
  have hcop_bu' : IsCoprime (b * u') (Q : ℤ) := by
    have hb_cop : IsCoprime b (Q : ℤ) :=
      ⟨b', (1 - b * b') / (Q : ℤ), by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hbb'
        have hdiv : (1 - b * b') / (Q : ℤ) = k := by
          rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hQpos.ne')]
        rw [hdiv]; linarith⟩
    have hu'_cop : IsCoprime u' (Q : ℤ) := ⟨u, y', by linear_combination hu'⟩
    exact hb_cop.mul_left hu'_cop
  obtain ⟨c, yQ, hc⟩ := hcop_bu'
  have hc_inv : c * (b * u') ≡ 1 [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨yQ, by linear_combination -hc⟩
  have hlift_v : IsTightLift K Q (fun j => (v j : ℤ)) := by
    refine ⟨c, b * u', fun j => ε (σ.symm j), σ.symm, ?_, ?_, fun j => ?_⟩
    · simpa [mul_comm] using hc_inv
    · intro j; exact hε (σ.symm j)
    · have hj := (hcong (σ.symm j)).mul_left (c * ε (σ.symm j))
      have hεsq : ε (σ.symm j) * (ε (σ.symm j) * (b * u' * (v j : ℤ))) = b * u' * (v j : ℤ) := by
        rcases hε (σ.symm j) with h | h <;> rw [h] <;> ring
      have hlhs : c * ε (σ.symm j) * (ε (σ.symm j) * ((b * u') * (v (σ (σ.symm j)) : ℤ))) ≡
          (v j : ℤ) [ZMOD (Q : ℤ)] := by
        rw [σ.apply_symm_apply]
        have he1 : c * ε (σ.symm j) * (ε (σ.symm j) * ((b * u') * (v j : ℤ))) =
            (c * (b * u')) * (ε (σ.symm j) * (ε (σ.symm j) * (v j : ℤ))) := by ring
        have hεsq' : ε (σ.symm j) * (ε (σ.symm j) * (v j : ℤ)) = (v j : ℤ) := by
          rcases hε (σ.symm j) with h | h <;> rw [h] <;> ring
        rw [he1, hεsq']
        simpa using hc_inv.mul_right (v j : ℤ)
      have hrhs : c * ε (σ.symm j) * (((σ.symm j : ℕ) : ℤ) + 1) =
          c * (ε (σ.symm j) * (((σ.symm j : ℕ) : ℤ) + 1)) := by ring
      rw [hrhs] at hj
      exact hlhs.symm.trans hj
  exact tight_lift_hasLR_of_H (hTH Q hQ0) hprim hlift_v

/-- **Canonical-Parent Tree Completeness (`Lemma RC`):** along any divisor chain `m : ℕ → ℕ`
with `m 0 = 1`, `0 < m j`, `m j ∣ m (j + 1)`, if every non-dead, non-tight witness-free vector
at level `j` contains a unit multiple of some `X ∈ Tree j`, and every such lift at level `j + 1`
either closes as dead/tight or projects via canonical parent to `Tree j` (whose children lie in
`Tree (j + 1)`), then a terminal level `J` whose nodes are all dead or tight closes `q ∣ ∏ v`. -/
theorem canonical_parent_tree_complete {K q Q0 J : ℕ} (hq : q.Prime) (_hqK : K + 1 < q)
    (H : HypH K) (hTH : ∀ Q ≥ Q0, HypTightH K Q)
    (m : ℕ → ℕ) (hm0 : m 0 = 1) (hmpos : ∀ j, 0 < m j) (_hmdvd : ∀ j, m j ∣ m (j + 1))
    (Tree : ℕ → Set (Multiset ℕ))
    (hRoot : ∀ w : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) → WitnessFree K q w →
      ∃ X ∈ Tree 0, ContainsUnitMult q X w)
    (hStep : ∀ j < J, ∀ w : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ w i) →
      WitnessFree K (m (j + 1) * q) w →
      (∃ X ∈ Tree j, ¬ IsTightConfig K q Q0 (m j) X ∧ ContainsUnitMult (m j * q) X w) →
      (∃ Y ∈ Tree (j + 1), ContainsUnitMult (m (j + 1) * q) Y w) ∨
      (∃ r : ℕ, 2 ≤ r ∧ r ∣ m (j + 1) ∧ ∀ i, (r : ℤ) ∣ w i) ∨
      Closed K (m (j + 1)) w ∨
      (∃ m' : ℕ, 0 < m' ∧ m' ∣ m (j + 1) ∧ Q0 ≤ m' * q ∧ IsTightLift K (m' * q) w))
    (hTerm : ∀ X ∈ Tree J, ∀ w : Fin K → ℤ, ContainsUnitMult (m J * q) X w →
      (∃ r : ℕ, 2 ≤ r ∧ r ∣ m J ∧ ∀ i, (r : ℤ) ∣ w i) ∨
      Closed K (m J) w ∨
      (∃ m' : ℕ, 0 < m' ∧ m' ∣ m J ∧ Q0 ≤ m' * q ∧ IsTightLift K (m' * q) w) ∨
      IsTightConfig K q Q0 (m J) X)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  by_contra hnd
  have hnd' : ∀ i, ¬ (q : ℤ) ∣ ((v i : ℕ) : ℤ) := fun i hi =>
    hnd ((Int.natCast_dvd_natCast.mp hi).trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  have hClose : ∀ (k : ℕ) (w : Fin K → ℤ), 0 < k → (∀ i, w i = (v i : ℤ)) →
      ¬ ((∃ r : ℕ, 2 ≤ r ∧ r ∣ k ∧ ∀ i, (r : ℤ) ∣ w i) ∨
        Closed K k w ∨
        (∃ m' : ℕ, 0 < m' ∧ m' ∣ k ∧ Q0 ≤ m' * q ∧ IsTightLift K (m' * q) w)) := by
    intro k w hk hw hdisj
    rcases hdisj with ⟨r, hr2, hrk, hall⟩ | ⟨d, ρ, hd2, hdk, hρ, hE, hsum⟩ |
      ⟨m', _hm', _hm'k, hQ0, hlift⟩
    · have hdv : ∀ i : Fin K, r ∣ v i := fun i => by
        have := hall i; rw [hw i] at this; exact Int.natCast_dvd_natCast.mp this
      have hr1 := hprim r hdv
      omega
    · have hmod : ∀ i, ρ i ≡ v i [MOD d] := fun i =>
        Int.natCast_modEq_iff.mp ((hw i) ▸ hρ i)
      have hE' : ∃ i, ¬ d ∣ v i := hE.imp fun i hi h => hi (((hmod i).dvd_iff (dvd_refl d)).mpr h)
      have hcost' : ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ v i), cost K d (v i) < d := by
        rwa [← cost_sum_congr hmod]
      exact hv.2 (weighted_shift H v hv.1 d hd2 hE' hcost')
    · have hweq : w = fun i => (v i : ℤ) := funext hw
      have hlift' : IsTightLift K (m' * q) (fun i => (v i : ℤ)) := by
        rwa [← hweq]
      exact hv.2 (tight_lift_hasLR_of_H (hTH (m' * q) hQ0) hprim hlift')
  have hInd : ∀ j ≤ J, ∃ X ∈ Tree j, ContainsUnitMult (m j * q) X (fun i => (v i : ℤ)) := by
    intro j hj
    induction j with
    | zero =>
      rw [hm0, one_mul]
      exact hRoot (fun i => (v i : ℤ)) hnd' (witnessFree_of_counterexample v hv.2 q)
    | succ j ih =>
      obtain ⟨X, hX, hcont⟩ := ih (by omega)
      by_cases hT : IsTightConfig K q Q0 (m j) X
      · exact (hv.2 (hasLR_of_containsUnitMult_tightConfig hq hTH hprim (hmpos j) hcont hT)).elim
      · have hWF_j1 : WitnessFree K (m (j + 1) * q) (fun i => (v i : ℤ)) :=
          witnessFree_of_counterexample v hv.2 (m (j + 1) * q)
        rcases hStep j (by omega) (fun i => (v i : ℤ)) hnd' hWF_j1 ⟨X, hX, hT, hcont⟩ with
          hNext | hDead
        · exact hNext
        · exact (hClose (m (j + 1)) (fun i => (v i : ℤ)) (hmpos (j + 1)) (fun _ => rfl) hDead).elim
  obtain ⟨XJ, hXJ, hcontJ⟩ := hInd J (le_refl J)
  rcases hTerm XJ hXJ (fun i => (v i : ℤ)) hcontJ with hdiv | hcl | htl | htc
  · exact hClose (m J) (fun i => (v i : ℤ)) (hmpos J) (fun _ => rfl) (Or.inl hdiv)
  · exact hClose (m J) (fun i => (v i : ℤ)) (hmpos J) (fun _ => rfl) (Or.inr (Or.inl hcl))
  · exact hClose (m J) (fun i => (v i : ℤ)) (hmpos J) (fun _ => rfl) (Or.inr (Or.inr htl))
  · exact hv.2 (hasLR_of_containsUnitMult_tightConfig hq hTH hprim (hmpos J) hcontJ htc)

/-! ## §4  Generalized Sporadic Tight-Orbit Theorem (`HypTightOrbit`) -/

/-- Lifted vector over `Q` anchored at an arbitrary tuple `wStar : Fin K → ℕ`:
`liftVecOrbit Q wStar m i = wStar i + Q * m i`. -/
def liftVecOrbit (Q : ℕ) {K : ℕ} (wStar : Fin K → ℕ) (m : Fin K → ℤ) : Fin K → ℤ :=
  fun i => (wStar i : ℤ) + (Q : ℤ) * m i

/-- `m` is a witness-free level-`d` lift of `wStar` over `Q` if `liftVecOrbit Q wStar m` is
witness-free on the `d * Q` grid. -/
def WitnessFreeOrbitLift (K Q d : ℕ) (wStar : Fin K → ℕ) (m : Fin K → ℤ) : Prop :=
  WitnessFree K (d * Q) (liftVecOrbit Q wStar m)

/-- `m` is diagonal along `wStar` mod `d` if `∃ j : ℤ, ∀ i, m i ≡ j * wStar i [ZMOD d]`. -/
def DiagOrbitLift (K d : ℕ) (wStar : Fin K → ℕ) (m : Fin K → ℤ) : Prop :=
  ∃ j : ℤ, ∀ i : Fin K, m i ≡ j * (wStar i : ℤ) [ZMOD (d : ℤ)]

/-- **`HypTightOrbit K Q wStar`:** for every maximal prime power `d = p ^ v_p(K + 1)` dividing
`K + 1`, every witness-free level-`d` lift of `wStar` over `Q` is diagonal along `wStar` mod `d`. -/
def HypTightOrbit (K Q : ℕ) (wStar : Fin K → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ K + 1 →
    ∀ m : Fin K → ℤ,
      WitnessFreeOrbitLift K Q (p ^ (K + 1).factorization p) wStar m →
      DiagOrbitLift K (p ^ (K + 1).factorization p) wStar m

/-- Orbit tight lift at modulus `Q`: `w ≡ b * (ε i * wStar (σ i)) [ZMOD Q]` with `b` a unit mod
`Q` (`b'` its inverse), signs `ε i ∈ {±1}`, and permutation `σ`. -/
def IsTightOrbitLift (K Q : ℕ) (wStar : Fin K → ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ (b b' : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
    b * b' ≡ 1 [ZMOD (Q : ℤ)] ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i, w i ≡ b * (ε i * (wStar (σ i) : ℤ)) [ZMOD (Q : ℤ)]

/-- Primitivity of an integer vector `x : Fin K → ℤ`: no natural `n ≠ 1` divides every `x i`. -/
def IsPrimitiveInt {K : ℕ} (x : Fin K → ℤ) : Prop :=
  ∀ n : ℕ, (∀ i, (n : ℤ) ∣ x i) → n = 1

theorem witnessFreeOrbitLift_congr {K Q d : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    {wStar : Fin K → ℕ} {m m' : Fin K → ℤ}
    (h : ∀ i, m i ≡ m' i [ZMOD (d : ℤ)]) :
    WitnessFreeOrbitLift K Q d wStar m ↔ WitnessFreeOrbitLift K Q d wStar m' := by
  apply witnessFree_congr (Nat.mul_pos hd hQ)
  intro i
  unfold liftVecOrbit
  have hm : (Q : ℤ) * m i ≡ (Q : ℤ) * m' i [ZMOD ((d * Q : ℕ) : ℤ)] := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast
    linear_combination (Q : ℤ) * hk
  exact (Int.ModEq.refl _).add hm

theorem witnessFreeOrbitLift_of_not_hasLR {K Q d : ℕ} (hQ : 0 < Q) (hd : d ∣ K + 1)
    {wStar : Fin K → ℕ} {x m : Fin K → ℤ} (hx : ∀ i, x i = liftVecOrbit Q wStar m i)
    (hno : ¬ ∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ dist1 (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) :
    WitnessFreeOrbitLift K Q d wStar m := by
  have hWF : WitnessFree K ((K + 1) * Q) (liftVecOrbit Q wStar m) := by
    intro T
    by_contra hcon
    push Not at hcon
    apply hno
    refine ⟨T, fun i => ?_⟩
    have hi := not_lt.mp (hcon i)
    rw [hx i]
    have heq : (T : ℝ) / (((K + 1) * Q : ℕ) : ℝ) * (liftVecOrbit Q wStar m i : ℝ) =
        ((T * liftVecOrbit Q wStar m i : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
    exact hi
  exact witnessFree_of_dvd (Nat.mul_pos (Nat.succ_pos K) hQ) (Nat.mul_dvd_mul_right hd Q) hWF

theorem witnessFreeOrbitLift_of_dvd {K Q d' d : ℕ} (hd : 0 < d) (hQ : 0 < Q) (hdvd : d' ∣ d)
    {wStar : Fin K → ℕ} {m : Fin K → ℤ} (hm : WitnessFreeOrbitLift K Q d wStar m) :
    WitnessFreeOrbitLift K Q d' wStar m :=
  witnessFree_of_dvd (Nat.mul_pos hd hQ) (Nat.mul_dvd_mul_right hdvd Q) hm

/-- Breakpoint-free open interval constancy for arbitrary positive `wStar : Fin K → ℕ`. -/
theorem floor_const_of_no_breakpoint_orbit {K : ℕ} (wStar : Fin K → ℕ) (hwPos : ∀ i, 0 < wStar i)
    {α β : ℝ} {τ₀ : ℝ} (hτ₀ : α < τ₀ ∧ τ₀ < β)
    (hnb : ∀ τ : ℝ, α < τ → τ < β → ∀ (i : Fin K) (k : ℤ),
      ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) ≠ (k : ℝ)) :
    ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ)⌋ : ℤ) : ℝ) <
        ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) <
        ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ)⌋ : ℤ) : ℝ) + 1 := by
  intro τ hα hβ i
  set c : ℝ := ((K + 1 : ℕ) : ℝ) * (wStar i : ℝ)
  have hwi_pos : (0 : ℝ) < (wStar i : ℝ) := by exact_mod_cast hwPos i
  have hcpos : 0 < c := by positivity
  set A : ℤ := ⌊((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ)⌋
  have hτ₀_lo : (A : ℝ) < c * τ₀ := by
    have hle : (A : ℝ) ≤ c * τ₀ := by
      have := Int.floor_le (((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ))
      linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ) by ring]
    have hne : c * τ₀ ≠ (A : ℝ) := by
      rw [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ) by ring]
      exact hnb τ₀ hτ₀.1 hτ₀.2 i A
    exact lt_of_le_of_ne hle hne.symm
  have hτ₀_hi : c * τ₀ < (A : ℝ) + 1 := by
    have := Int.lt_floor_add_one (((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ))
    linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (wStar i : ℝ) by ring]
  have hmul : c * τ = ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) := by ring
  rw [← hmul]
  constructor
  · by_contra hle
    push Not at hle
    have hτ1 : α < (A : ℝ) / c := by rw [lt_div_iff₀ hcpos]; nlinarith
    have hτ2 : (A : ℝ) / c < β := by rw [div_lt_iff₀ hcpos]; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (wStar i : ℝ) = (A : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (wStar i : ℝ) = c * ((A : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb ((A : ℝ) / c) hτ1 hτ2 i A heq
  · by_contra hge
    push Not at hge
    have hτ1 : α < ((A + 1 : ℤ) : ℝ) / c := by rw [lt_div_iff₀ hcpos]; push_cast; nlinarith
    have hτ2 : ((A + 1 : ℤ) : ℝ) / c < β := by rw [div_lt_iff₀ hcpos]; push_cast; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (wStar i : ℝ) =
        ((A + 1 : ℤ) : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (wStar i : ℝ) =
        c * (((A + 1 : ℤ) : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb (((A + 1 : ℤ) : ℝ) / c) hτ1 hτ2 i (A + 1) heq

/-- **Generalized Interval Model (Theorem 2 for arbitrary `wStar : Fin K → ℕ`):**
if `d ∣ K + 1`, `0 < Q0 ≤ Q`, `m ∈ WitnessFreeOrbitLift K Q d wStar`, and `(α, β)` has length
`> 1 / Q0` with `(A i : ℝ) < (K + 1) * τ * wStar i < A i + 1` on `(α, β)`, then for every
`s : ℤ` there exists `i : Fin K` with `(A i + s * ((K + 1) / d) * m i) % (K + 1) ∈ {0, K}`. -/
theorem interval_model_orbit {K Q0 Q d : ℕ} (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {wStar : Fin K → ℕ} {m : Fin K → ℤ} (hm : WitnessFreeOrbitLift K Q d wStar m)
    {α β : ℝ} (hlen : 1 / (Q0 : ℝ) < β - α)
    (A : Fin K → ℤ)
    (hA : ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) < (A i : ℝ) + 1)
    (s : ℤ) :
    ∃ i : Fin K,
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = 0 ∨
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) - 1 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hQ0R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hinv : 1 / (Q : ℝ) ≤ 1 / (Q0 : ℝ) := one_div_le_one_div_of_le hQ0R (by exact_mod_cast hQ)
  have hlenQ : 1 / (Q : ℝ) < β - α := lt_of_le_of_lt hinv hlen
  set u : ℝ := (α * ((d * Q : ℕ) : ℝ) - (s : ℝ)) / (d : ℝ)
  set v : ℝ := (β * ((d * Q : ℕ) : ℝ) - (s : ℝ)) / (d : ℝ)
  have huv : 1 < v - u := by
    have hvu : v - u = (β - α) * (Q : ℝ) := by
      dsimp only [u, v]; push_cast; field_simp; ring
    rw [hvu]
    have := mul_lt_mul_of_pos_right hlenQ hQR
    rwa [one_div_mul_cancel hQR.ne'] at this
  set k : ℤ := ⌊u⌋ + 1
  have huk : u < (k : ℝ) := by push_cast [k]; exact Int.lt_floor_add_one u
  have hkv : (k : ℝ) < v := by
    have hfl : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
    push_cast [k]; linarith
  set T : ℤ := s + k * (d : ℤ)
  set τ : ℝ := (T : ℝ) / ((d * Q : ℕ) : ℝ)
  have hdQR : (0 : ℝ) < ((d * Q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hdpos hQpos
  have hατ : α < τ := by
    dsimp only [τ, T]; rw [lt_div_iff₀ hdQR]
    have h1 := (div_lt_iff₀ hdR).mp huk
    push_cast at h1 ⊢; linarith
  have hτβ : τ < β := by
    dsimp only [τ, T]; rw [div_lt_iff₀ hdQR]
    have h1 := (lt_div_iff₀ hdR).mp hkv
    push_cast at h1 ⊢; linarith
  obtain ⟨i, hi⟩ := hm T
  refine ⟨i, ?_⟩
  unfold BadAt liftVecOrbit at hi
  set N : ℕ := K + 1
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hdM : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hdMR : (d : ℝ) * ((N / d : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdM
  set x : ℝ := τ * (wStar i : ℝ) + ((s * m i : ℤ) : ℝ) / (d : ℝ)
  have hgrid : ((T * ((wStar i : ℤ) + (Q : ℤ) * m i) : ℤ) : ℝ) / ((d * Q : ℕ) : ℝ) =
      x + ((k * m i : ℤ) : ℝ) := by
    dsimp only [x, τ, T]; push_cast; field_simp; ring
  rw [hgrid, dist1_add_int] at hi
  have hiN : dist1 x < 1 / (N : ℝ) := by
    have hNK : ((K : ℝ) + 1) = (N : ℝ) := by push_cast [N]; ring
    rwa [hNK] at hi
  set z : ℤ := round x
  have hdist : |((N : ℝ) * x - ((N : ℤ) * z : ℤ))| < 1 := by
    unfold dist1 at hiN
    have hmul := mul_lt_mul_of_pos_left hiN hNR
    rw [mul_one_div_cancel hNR.ne'] at hmul
    have habs : (N : ℝ) * |x - (z : ℝ)| = |(N : ℝ) * x - ((N : ℤ) * z : ℤ)| := by
      calc (N : ℝ) * |x - (z : ℝ)| = |(N : ℝ)| * |x - (z : ℝ)| := by rw [abs_of_pos hNR]
        _ = |(N : ℝ) * (x - (z : ℝ))| := (abs_mul _ _).symm
        _ = |(N : ℝ) * x - ((N : ℤ) * z : ℤ)| := by congr 1; push_cast; ring
    rwa [habs] at hmul
  have ⟨hlo_z, hhi_z⟩ := abs_lt.mp hdist
  set B : ℤ := A i + s * ((N / d : ℕ) : ℤ) * m i
  have hNx : (N : ℝ) * x = (N : ℝ) * τ * (wStar i : ℝ) +
      ((s * ((N / d : ℕ) : ℤ) * m i : ℤ) : ℝ) := by
    dsimp only [x]
    rw [mul_add, ← mul_assoc]
    congr 1
    calc (N : ℝ) * (((s * m i : ℤ) : ℝ) / (d : ℝ))
        = (d : ℝ) * ((N / d : ℕ) : ℝ) * (((s : ℝ) * (m i : ℝ)) / (d : ℝ)) := by
          rw [← hdMR, Int.cast_mul]
      _ = (s : ℝ) * ((N / d : ℕ) : ℝ) * (m i : ℝ) := by field_simp
      _ = ((s * ((N / d : ℕ) : ℤ) * m i : ℤ) : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
  obtain ⟨hAlo, hAhi⟩ := hA τ hατ hτβ i
  have hBlo : (B : ℝ) < (N : ℝ) * x := by rw [hNx]; push_cast [B]; linarith
  have hBhi : (N : ℝ) * x < (B : ℝ) + 1 := by rw [hNx]; push_cast [B]; linarith
  have hB_le : B ≤ (N : ℤ) * z := by
    have h1 : (B : ℝ) < ((N : ℤ) * z : ℤ) + 1 := by linarith
    have h2 : B < (N : ℤ) * z + 1 := by exact_mod_cast h1
    omega
  have hB_ge : (N : ℤ) * z - 1 ≤ B := by
    have h1 : ((N : ℤ) * z : ℤ) - 1 < (B : ℝ) + 1 := by linarith
    have h2 : (N : ℤ) * z - 1 < B + 1 := by exact_mod_cast h1
    omega
  have hcases : B = (N : ℤ) * z ∨ B = (N : ℤ) * z - 1 := by omega
  rcases hcases with h0 | h1
  · left; rw [h0]; exact Int.mul_emod_right (N : ℤ) z
  · right; rw [h1]
    have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.succ_pos K
    have h1' : (N : ℤ) * z - 1 = (N : ℤ) * (z - 1) + ((N : ℤ) - 1) := by ring
    rw [h1', Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- **Generalized Theorem 3 (grid version):** if `HypTightOrbit K Q wStar` holds,
`∀ i, ¬ (K + 1) ∣ wStar i`, and `x i ≡ wStar i [ZMOD Q]`, then either `x` has a witness on the
`1 / ((K + 1) * Q)` grid (or `1 / (K + 1)` if `Q = 0`), or some prime `p ∣ K + 1` with `¬ p ∣ Q`
divides every `x i`. -/
theorem tightOrbit_grid_of_hypTightOrbit {K Q : ℕ} {wStar : Fin K → ℕ}
    (hnd_w : ∀ i, ¬ K + 1 ∣ wStar i) (hH : HypTightOrbit K Q wStar) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ (wStar i : ℤ) [ZMOD (Q : ℤ)]) :
    (∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ dist1 (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) ∨
    (Q = 0 ∧ ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ dist1 ((1 / ((K : ℝ) + 1)) * (x i : ℝ))) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ K + 1 ∧ ¬ p ∣ Q ∧ ∀ i : Fin K, (p : ℤ) ∣ x i) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · right; left
    refine ⟨rfl, fun i => ?_⟩
    have hxi : x i = (wStar i : ℤ) := Int.modEq_zero_iff.mp (hx i)
    have hnd : ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := by
      rw [hxi]; intro hd; exact hnd_w i (Int.natCast_dvd_natCast.mp hd)
    have h1 := le_dist1_div_of_not_dvd (Nat.succ_pos K) hnd
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rwa [hcast] at h1
  · by_cases hgood : ∃ T : ℤ, ∀ i : Fin K,
        1 / ((K : ℝ) + 1) ≤ dist1 (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))
    · exact Or.inl hgood
    · right; right
      have hm_ex : ∀ i : Fin K, ∃ mi : ℤ, x i = (wStar i : ℤ) + (Q : ℤ) * mi := by
        intro i
        obtain ⟨mi, hmi⟩ := Int.modEq_iff_dvd.mp (hx i).symm
        exact ⟨mi, by linarith⟩
      choose m hm using hm_ex
      have hdiag : ∀ p ∈ (K + 1).primeFactors,
          DiagOrbitLift K (p ^ (K + 1).factorization p) wStar m := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ K + 1 := Nat.dvd_of_mem_primeFactors hp
        have hd_dvd : p ^ (K + 1).factorization p ∣ K + 1 := Nat.ordProj_dvd (K + 1) p
        have hWF : WitnessFreeOrbitLift K Q (p ^ (K + 1).factorization p) wStar m :=
          witnessFreeOrbitLift_of_not_hasLR hQpos hd_dvd hm hgood
        exact hH p hp_prime hp_dvd m hWF
      choose j_p hj_p using hdiag
      have hcop : ((K + 1).primeFactors : Set ℕ).Pairwise
          (fun p q => Nat.Coprime (p ^ (K + 1).factorization p) (q ^ (K + 1).factorization q)) := by
        intro p hp q hq hpq
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
        exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
      obtain ⟨j, hj⟩ := crt_finset_pr
        (fun p => p ^ (K + 1).factorization p)
        (fun p => if hp : p ∈ (K + 1).primeFactors then j_p p hp else 0)
        hcop
      have hprod : ∏ p ∈ (K + 1).primeFactors, p ^ (K + 1).factorization p = K + 1 := by
        rw [← Nat.support_factorization (K + 1)]
        exact Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero K)
      have hm_mod : ∀ i : Fin K, m i ≡ j * (wStar i : ℤ) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd, ← hprod]
        refine prod_dvd_of_pairwise_coprime_pr (fun p => p ^ (K + 1).factorization p) _ hcop ?_
        intro p hp
        have h1 : m i ≡ j_p p hp * (wStar i : ℤ) [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] :=
          hj_p p hp i
        have h2 : j ≡ j_p p hp [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] := by
          have := hj p hp
          simpa [hp] using this
        exact Int.modEq_iff_dvd.mp ((h2.mul_right _).trans h1.symm)
      set c : ℤ := 1 + j * (Q : ℤ)
      have hxc : ∀ i : Fin K, x i ≡ c * (wStar i : ℤ) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        rw [hm i]
        have h1 := (hm_mod i).mul_left (Q : ℤ)
        have h2 := (Int.ModEq.refl (wStar i : ℤ)).add h1
        have heq : (wStar i : ℤ) + (Q : ℤ) * (j * (wStar i : ℤ)) = c * (wStar i : ℤ) := by
          dsimp only [c]; ring
        rwa [heq] at h2
      have hQ_fail : ¬ ∀ i : Fin K,
          1 / ((K : ℝ) + 1) ≤ dist1 ((((Q : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ)) :=
        fun h => hgood ⟨(Q : ℤ), h⟩
      push Not at hQ_fail
      obtain ⟨i₀, hi₀⟩ := hQ_fail
      have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
      have htime : ((Q : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) = 1 / ((K + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [htime] at hi₀
      have hdvd_i₀ : ((K + 1 : ℕ) : ℤ) ∣ x i₀ := by
        by_contra hnd
        have hle := le_dist1_div_of_not_dvd (Nat.succ_pos K) hnd
        have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hle hi₀
        linarith
      have hdvd_ci₀ : ((K + 1 : ℕ) : ℤ) ∣ c * (wStar i₀ : ℤ) :=
        Int.modEq_zero_iff_dvd.mp ((hxc i₀).symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_i₀))
      have hnotcop : ¬ Nat.Coprime c.natAbs (K + 1) := by
        intro hcop_c
        have hiscop : IsCoprime ((K + 1 : ℕ) : ℤ) c := by
          obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_c
          rcases Int.natAbs_eq c with hc | hc
          · exact ⟨v, u, by rw [hc]; linear_combination huv⟩
          · have h2 : (c.natAbs : ℤ) = -c := by omega
            exact ⟨v, -u, by rw [h2] at huv; linear_combination huv⟩
        have hdvd1 : ((K + 1 : ℕ) : ℤ) ∣ (wStar i₀ : ℤ) :=
          hiscop.dvd_of_dvd_mul_left hdvd_ci₀
        exact hnd_w i₀ (Int.natCast_dvd_natCast.mp hdvd1)
      set g : ℕ := Nat.gcd c.natAbs (K + 1)
      have hg_ne1 : g ≠ 1 := hnotcop
      set p : ℕ := g.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hg_ne1
      have hp_g : p ∣ g := Nat.minFac_dvd g
      have hp_c : (p : ℤ) ∣ c := Int.natCast_dvd.mpr (hp_g.trans (Nat.gcd_dvd_left _ _))
      have hp_N : p ∣ K + 1 := hp_g.trans (Nat.gcd_dvd_right _ _)
      have hp_not_Q : ¬ p ∣ Q := by
        intro hpQ
        have hpQZ : (p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hpQ
        have hp1 : (p : ℤ) ∣ 1 := by
          have : (1 : ℤ) = c - j * (Q : ℤ) := by dsimp only [c]; ring
          rw [this]
          exact dvd_sub hp_c (dvd_mul_of_dvd_right hpQZ j)
        exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
      refine ⟨p, hp_prime, hp_N, hp_not_Q, fun i => ?_⟩
      have hp_NZ : (p : ℤ) ∣ ((K + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hp_N
      have hmod_p : x i ≡ c * (wStar i : ℤ) [ZMOD (p : ℤ)] :=
        Int.ModEq.of_dvd hp_NZ (hxc i)
      exact Int.modEq_zero_iff_dvd.mp
        (hmod_p.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp_c _)))

/-- **Generalized Sporadic Tight-Orbit Theorem (`tightOrbit_of_hypTightOrbit`):**
if `∀ i, ¬ (K + 1) ∣ wStar i` and `IsPrimitive wStar` and `HypTightOrbit K Q wStar` holds (every
non-diagonal level-`d` lift of `wStar` over `Q` has a witness for prime-power divisors `d ∣ K + 1`),
then any primitive integer vector `x : Fin K → ℤ` with `x ≡ b • (±perm wStar) [ZMOD Q]`
(`IsTightOrbitLift K Q wStar x`) has a lonely time `t : ℝ` with
`1 / (K + 1) ≤ dist1 (t * x i)` for all `i`. -/
theorem tightOrbit_of_hypTightOrbit {K Q : ℕ} {wStar : Fin K → ℕ}
    (hnd_w : ∀ i, ¬ K + 1 ∣ wStar i) (_hprim_w : IsPrimitive wStar)
    (hH : HypTightOrbit K Q wStar) {x : Fin K → ℤ} (hprim_x : IsPrimitiveInt x)
    (hlift : IsTightOrbitLift K Q wStar x) :
    ∃ t : ℝ, ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x i : ℝ)) := by
  obtain ⟨b, b', ε, σ, hbb', hε, hw⟩ := hlift
  set S : Finset ℕ := (K + 1).primeFactors.filter (fun p => ¬ p ∣ Q)
  have hcopS : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hp' hq').mpr hpq
  obtain ⟨k, hk⟩ := crt_finset_pr (fun p => p)
    (fun p => if (p : ℤ) ∣ b' then (1 : ℤ) else 0) hcopS
  set c' : ℤ := b' + k * (Q : ℤ)
  have hc'Q : c' ≡ b' [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-k, by dsimp only [c']; ring⟩
  have hc'_ndvd : ∀ p : ℕ, p.Prime → p ∣ K + 1 → ¬ (p : ℤ) ∣ c' := by
    intro p hp hpN hdvd_c'
    by_cases hpQ : p ∣ Q
    · have hpQZ : (p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hpQ
      have hp_b' : (p : ℤ) ∣ b' := by
        have : b' = c' - k * (Q : ℤ) := by dsimp only [c']; ring
        rw [this]
        exact dvd_sub hdvd_c' (dvd_mul_of_dvd_right hpQZ k)
      have h1 : b * b' ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.of_dvd hpQZ hbb'
      have h2 : (p : ℤ) ∣ 1 :=
        Int.modEq_zero_iff_dvd.mp
          (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp_b' b)))
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h2)
    · have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, Nat.succ_ne_zero K⟩, hpQ⟩
      have hkp := hk p hpS
      by_cases hpb' : (p : ℤ) ∣ b'
      · simp only [hpb', ↓reduceIte] at hkp
        have h1 : c' ≡ (Q : ℤ) [ZMOD (p : ℤ)] := by
          have hb'0 : b' ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hpb'
          have hkQ : k * (Q : ℤ) ≡ 1 * (Q : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (Q : ℤ)
          simpa [c'] using hb'0.add hkQ
        have hpQZ : (p : ℤ) ∣ (Q : ℤ) :=
          Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_c'))
        exact hpQ (Int.natCast_dvd_natCast.mp hpQZ)
      · simp only [hpb', ↓reduceIte] at hkp
        have h1 : c' ≡ b' [ZMOD (p : ℤ)] := by
          have hkQ : k * (Q : ℤ) ≡ 0 * (Q : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (Q : ℤ)
          simpa [c'] using (Int.ModEq.refl b').add hkQ
        exact hpb' (Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_c')))
  have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
    intro i z; rcases hε i with h | h <;> rw [h] <;> ring
  set y : Fin K → ℤ := fun j => ε (σ.symm j) * (c' * x (σ.symm j))
  have hyσ : ∀ i : Fin K, y (σ i) = ε i * (c' * x i) := by
    intro i; simp [y]
  have hymod : ∀ j : Fin K, y j ≡ (wStar j : ℤ) [ZMOD (Q : ℤ)] := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
    rw [hyσ i]
    have h1 : c' * x i ≡ b' * x i [ZMOD (Q : ℤ)] := hc'Q.mul_right _
    have h2 : b' * x i ≡ b' * (b * (ε i * (wStar (σ i) : ℤ))) [ZMOD (Q : ℤ)] :=
      (hw i).mul_left b'
    have h3 : b' * (b * (ε i * (wStar (σ i) : ℤ))) ≡ ε i * (wStar (σ i) : ℤ) [ZMOD (Q : ℤ)] := by
      have h := hbb'.mul_right (ε i * (wStar (σ i) : ℤ))
      rw [one_mul] at h
      have he : b' * (b * (ε i * (wStar (σ i) : ℤ))) = b * b' * (ε i * (wStar (σ i) : ℤ)) := by
        ring
      rwa [he]
    have h4 := ((h1.trans h2).trans h3).mul_left (ε i)
    rwa [hεsq] at h4
  rcases tightOrbit_grid_of_hypTightOrbit hnd_w hH hymod with
    ⟨T, hT⟩ | ⟨_, h0⟩ | ⟨p, hp, hpN, _, hpy⟩
  · refine ⟨((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (c' : ℝ), fun i => ?_⟩
    have hi := hT (σ i)
    rw [hyσ i] at hi
    rcases hε i with h1 | h1
    · rw [h1] at hi
      have he : ((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * ((1 * (c' * x i) : ℤ) : ℝ) =
          ((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (c' : ℝ) * (x i : ℝ) := by
        push_cast; ring
      rwa [he] at hi
    · rw [h1] at hi
      have he : ((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * ((-1 * (c' * x i) : ℤ) : ℝ) =
          -(((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (c' : ℝ) * (x i : ℝ)) := by
        push_cast; ring
      rwa [he, dist1_neg] at hi
  · refine ⟨(1 / ((K : ℝ) + 1)) * (c' : ℝ), fun i => ?_⟩
    have hi := h0 (σ i)
    rw [hyσ i] at hi
    rcases hε i with h1 | h1
    · rw [h1] at hi
      have he : (1 / ((K : ℝ) + 1)) * ((1 * (c' * x i) : ℤ) : ℝ) =
          (1 / ((K : ℝ) + 1)) * (c' : ℝ) * (x i : ℝ) := by
        push_cast; ring
      rwa [he] at hi
    · rw [h1] at hi
      have he : (1 / ((K : ℝ) + 1)) * ((-1 * (c' * x i) : ℤ) : ℝ) =
          -((1 / ((K : ℝ) + 1)) * (c' : ℝ) * (x i : ℝ)) := by
        push_cast; ring
      rwa [he, dist1_neg] at hi
  · exfalso
    have hall : ∀ i : Fin K, (p : ℤ) ∣ x i := by
      intro i
      have h1 : (p : ℤ) ∣ ε i * (c' * x i) := by
        have h := hpy (σ i); rwa [hyσ i] at h
      have h2 : (p : ℤ) ∣ c' * x i := by
        have h := dvd_mul_of_dvd_right h1 (ε i); rwa [hεsq] at h
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd h2 with hpc | hpx
      · exact (hc'_ndvd p hp hpN hpc).elim
      · exact hpx
    exact hp.ne_one (hprim_x p hall)

/-- Specialization of `tightOrbit_of_hypTightOrbit` to natural-number speed vectors
`v : Fin K → ℕ`, yielding `HasLR v`. -/
theorem hasLR_tightOrbitLift {K Q : ℕ} {wStar : Fin K → ℕ}
    (hnd_w : ∀ i, ¬ K + 1 ∣ wStar i) (hprim_w : IsPrimitive wStar)
    (hH : HypTightOrbit K Q wStar) {v : Fin K → ℕ} (hprim_v : IsPrimitive v)
    (hlift : IsTightOrbitLift K Q wStar (fun i => (v i : ℤ))) :
    HasLR v := by
  have hprim_x : IsPrimitiveInt (fun i => (v i : ℤ)) := fun n hn =>
    hprim_v n fun i => Int.natCast_dvd_natCast.mp (hn i)
  simpa [HasLR] using tightOrbit_of_hypTightOrbit hnd_w hprim_w hH hprim_x hlift

/-! ### Computable Interval-Witness Certificate Checker for Arbitrary `wStar` -/

/-- Computable check that `m : Fin K → ℕ` is diagonal along `wStar` mod `d`:
`∃ j < d, ∀ i : Fin K, m i = (j * wStar i) % d`. -/
def isDiagOrbitMod (K d : ℕ) (wStar : Fin K → ℕ) (m : Fin K → ℕ) : Bool :=
  anyFin d fun j =>
    allFin K fun i =>
      m i == (j.val * wStar i) % d

/-- Computable check that `(α, β, s)` refutes `WitnessFreeOrbitLift K Q d wStar m` for all
`Q ≥ Q0` via `interval_model_orbit`. -/
def checkIntervalOrbitWitness (K d Q0 : ℕ) (wStar : Fin K → ℕ) (m : Fin K → ℕ)
    (α β : ℚ) (s : ℕ) : Bool :=
  decide (0 < Q0) &&
  decide ((0 : ℚ) ≤ α) &&
  decide (1 / (Q0 : ℚ) < β - α) &&
  allFin K fun i =>
    let ci : ℚ := (((K + 1) * wStar i : ℕ) : ℚ)
    let Ai : ℤ := Rat.floor (ci * α)
    decide (0 < wStar i) &&
    decide (ci * β ≤ (Ai : ℚ) + 1) &&
      (let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (m i : ℤ)) % ((K + 1 : ℕ) : ℤ)
       (rem != 0) && (rem != (K : ℤ)))

/-- Soundness of `checkIntervalOrbitWitness`. -/
theorem not_witnessFreeOrbitLift_of_checkIntervalOrbitWitness {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {wStar m : Fin K → ℕ} {α β : ℚ} {s : ℕ}
    (hw : checkIntervalOrbitWitness K d Q0 wStar m α β s = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) :
    ¬ WitnessFreeOrbitLift K Q d wStar (fun i => (m i : ℤ)) := by
  unfold checkIntervalOrbitWitness at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, bne_iff_ne] at hw
  obtain ⟨⟨⟨hQ0, _hα0⟩, hlenQ⟩, hall⟩ := hw
  intro hm
  have hlenR : 1 / (Q0 : ℝ) < (β : ℝ) - (α : ℝ) := by
    have h1 : ((1 / (Q0 : ℚ) : ℚ) : ℝ) < ((β - α : ℚ) : ℝ) := Rat.cast_lt.mpr hlenQ
    simpa using h1
  let A : Fin K → ℤ := fun i => Rat.floor ((((K + 1) * wStar i : ℕ) : ℚ) * α)
  have hA : ∀ τ : ℝ, (α : ℝ) < τ → τ < (β : ℝ) → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) < (A i : ℝ) + 1 := by
    intro τ hατ hτβ i
    set ci : ℚ := (((K + 1) * wStar i : ℕ) : ℚ)
    have hwi_pos : 0 < wStar i := (hall i).1.1
    have hciR : (ci : ℝ) = ((K + 1 : ℕ) : ℝ) * (wStar i : ℝ) := by
      dsimp only [ci]; push_cast; ring
    have hci_pos : (0 : ℝ) < (ci : ℝ) := by rw [hciR]; positivity
    have hlo_q : (A i : ℚ) ≤ ci * α := Int.floor_le (ci * α)
    have hlo_r : (A i : ℝ) ≤ (ci : ℝ) * (α : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ).mpr hlo_q)
    have hhi_q : ci * β ≤ (A i : ℚ) + 1 := (hall i).1.2
    have hhi_r : (ci : ℝ) * (β : ℝ) ≤ (A i : ℝ) + 1 := by
      simpa using (Rat.cast_le (K := ℝ).mpr hhi_q)
    have hmul1 : (ci : ℝ) * (α : ℝ) < (ci : ℝ) * τ := mul_lt_mul_of_pos_left hατ hci_pos
    have hmul2 : (ci : ℝ) * τ < (ci : ℝ) * (β : ℝ) := mul_lt_mul_of_pos_left hτβ hci_pos
    have hprod : ((K + 1 : ℕ) : ℝ) * τ * (wStar i : ℝ) = (ci : ℝ) * τ := by
      rw [hciR]; ring
    rw [hprod]
    exact ⟨lt_of_le_of_lt hlo_r hmul1, lt_of_lt_of_le hmul2 hhi_r⟩
  obtain ⟨i, hi⟩ := interval_model_orbit hd hQ0 hQ hm hlenR A hA (s : ℤ)
  obtain ⟨⟨_, _⟩, hne0, hneK⟩ := hall i
  rcases hi with h0 | hK
  · exact hne0 h0
  · apply hneK
    have hKeq : ((K + 1 : ℕ) : ℤ) - 1 = (K : ℤ) := by push_cast; ring
    rwa [hKeq] at hK

/-- Direct table checker verifying `DiagOrbitLift K d wStar` for all non-diagonal lifts over
`Q ≥ Q0`. -/
def checkNonDiagOrbitRefuted (K d Q0 : ℕ) (wStar : Fin K → ℕ)
    (cert : (Fin K → Fin d) → ℚ × ℚ × ℕ) : Bool :=
  allVec K d fun m =>
    isDiagOrbitMod K d wStar (fun i => (m i).val) ||
      let (α, β, s) := cert m
      checkIntervalOrbitWitness K d Q0 wStar (fun i => (m i).val) α β s

/-- Soundness of `checkNonDiagOrbitRefuted` for a single divisor `d ∣ K + 1`. -/
theorem diagOrbitLift_of_checkNonDiagOrbitRefuted {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {wStar : Fin K → ℕ} {cert : (Fin K → Fin d) → ℚ × ℚ × ℕ}
    (hcert : checkNonDiagOrbitRefuted K d Q0 wStar cert = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeOrbitLift K Q d wStar m) :
    DiagOrbitLift K d wStar m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  let m₀ : Fin K → Fin d := fun i =>
    ⟨(m i % (d : ℤ)).toNat, by
      have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
      have h1 : m i % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
      omega⟩
  have hm₀_mod : ∀ i : Fin K, ((m₀ i).val : ℤ) ≡ m i [ZMOD (d : ℤ)] := by
    intro i
    have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
    change ((m₀ i).val : ℤ) % (d : ℤ) = m i % (d : ℤ)
    rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  unfold checkNonDiagOrbitRefuted at hcert
  rw [allVec_eq_true] at hcert
  have hm₀_ok := hcert m₀
  rw [Bool.or_eq_true] at hm₀_ok
  rcases hm₀_ok with hdiag | hwit
  · unfold isDiagOrbitMod at hdiag
    simp only [anyFin_eq_true, allFin_eq_true, beq_iff_eq] at hdiag
    obtain ⟨j, hj⟩ := hdiag
    refine ⟨(j.val : ℤ), fun i => ?_⟩
    have hi : ((m₀ i).val : ℤ) = (((j.val * wStar i) % d : ℕ) : ℤ) := by exact_mod_cast hj i
    have hmod_j : (((j.val * wStar i) % d : ℕ) : ℤ) ≡ (j.val : ℤ) *
        (wStar i : ℤ) [ZMOD (d : ℤ)] := by
      change (((j.val * wStar i) % d : ℕ) : ℤ) % (d : ℤ) = ((j.val : ℤ) * (wStar i : ℤ)) % (d : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      push_cast; rfl
    exact (hm₀_mod i).symm.trans (hi ▸ hmod_j)
  · exfalso
    have hQ0 : 0 < Q0 := by
      unfold checkIntervalOrbitWitness at hwit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwit
      exact hwit.1.1.1
    have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
    have hm₀_wf : WitnessFreeOrbitLift K Q d wStar (fun i => ((m₀ i).val : ℤ)) :=
      (witnessFreeOrbitLift_congr hdpos hQpos hm₀_mod).mpr hm
    exact not_witnessFreeOrbitLift_of_checkIntervalOrbitWitness hd hwit hQ hm₀_wf

/-- Soundness of table certificates across all maximal prime-power divisors of `K + 1`,
producing `∀ Q ≥ Q0, HypTightOrbit K Q wStar`. -/
theorem hypTightOrbit_of_cert {K Q0 : ℕ} {wStar : Fin K → ℕ}
    (hcerts : ∀ (p e : ℕ), p.Prime → 1 ≤ e → p ^ e ∣ K + 1 → ¬ p ^ (e + 1) ∣ K + 1 →
      ∃ cert : (Fin K → Fin (p ^ e)) → ℚ × ℚ × ℕ,
        checkNonDiagOrbitRefuted K (p ^ e) Q0 wStar cert = true) :
    ∀ Q ≥ Q0, HypTightOrbit K Q wStar := by
  intro Q hQ p hp hp_dvd m hm
  set e := (K + 1).factorization p
  have he_pos : 1 ≤ e := by
    have hne0 : (K + 1).factorization p ≠ 0 := by
      intro h0
      have hmem : p ∈ (K + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.succ_ne_zero K⟩
      exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) h0
    omega
  have hdvd : p ^ e ∣ K + 1 := Nat.ordProj_dvd (K + 1) p
  have hndvd : ¬ p ^ (e + 1) ∣ K + 1 :=
    Nat.pow_succ_factorization_not_dvd (Nat.succ_ne_zero K) hp
  obtain ⟨cert, hcert⟩ := hcerts p e hp he_pos hdvd hndvd
  exact diagOrbitLift_of_checkNonDiagOrbitRefuted hdvd hcert hQ hm

/-! ### Concrete Sporadic Tight Tuples at `K = 4, 5, 13` -/

/-- Sporadic `K = 4` (`N = 5`) tight tuple `(1, 3, 4, 7)`. -/
def wStarK4 : Fin 4 → ℕ := ![1, 3, 4, 7]

/-- Sporadic `K = 5` (`N = 6`) tight tuple `(1, 3, 4, 5, 9)`. -/
def wStarK5 : Fin 5 → ℕ := ![1, 3, 4, 5, 9]

/-- Sporadic `K = 13` (`N = 14`) tight tuple `(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 24)`. -/
def wStarK13 : Fin 13 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 24]

theorem wStar_K4_not_dvd : ∀ i : Fin 4, ¬ 5 ∣ wStarK4 i := by decide

theorem wStar_K4_primitive : IsPrimitive wStarK4 := by
  intro n hn
  have h1 : n ∣ 1 := hn 0
  exact Nat.dvd_one.mp h1

theorem wStar_K5_not_dvd : ∀ i : Fin 5, ¬ 6 ∣ wStarK5 i := by decide

theorem wStar_K5_primitive : IsPrimitive wStarK5 := by
  intro n hn
  have h1 : n ∣ 1 := hn 0
  exact Nat.dvd_one.mp h1

theorem wStar_K13_not_dvd : ∀ i : Fin 13, ¬ 14 ∣ wStarK13 i := by decide

theorem wStar_K13_primitive : IsPrimitive wStarK13 := by
  intro n hn
  have h1 : n ∣ 1 := hn 0
  exact Nat.dvd_one.mp h1

/-- Sporadic `K = 4` tight-orbit theorem for `w* = (1, 3, 4, 7)`. -/
theorem tightOrbit_K4 {Q : ℕ} (hH : HypTightOrbit 4 Q wStarK4)
    {x : Fin 4 → ℤ} (hprim_x : IsPrimitiveInt x)
    (hlift : IsTightOrbitLift 4 Q wStarK4 x) :
    ∃ t : ℝ, ∀ i : Fin 4, 1 / ((4 : ℝ) + 1) ≤ dist1 (t * (x i : ℝ)) :=
  tightOrbit_of_hypTightOrbit wStar_K4_not_dvd wStar_K4_primitive hH hprim_x hlift

/-- Sporadic `K = 5` tight-orbit theorem for `w* = (1, 3, 4, 5, 9)`. -/
theorem tightOrbit_K5 {Q : ℕ} (hH : HypTightOrbit 5 Q wStarK5)
    {x : Fin 5 → ℤ} (hprim_x : IsPrimitiveInt x)
    (hlift : IsTightOrbitLift 5 Q wStarK5 x) :
    ∃ t : ℝ, ∀ i : Fin 5, 1 / ((5 : ℝ) + 1) ≤ dist1 (t * (x i : ℝ)) :=
  tightOrbit_of_hypTightOrbit wStar_K5_not_dvd wStar_K5_primitive hH hprim_x hlift

/-- Sporadic `K = 13` tight-orbit theorem for `w* = (1..11, 13, 24)`. -/
theorem tightOrbit_K13 {Q : ℕ} (hH : HypTightOrbit 13 Q wStarK13)
    {x : Fin 13 → ℤ} (hprim_x : IsPrimitiveInt x)
    (hlift : IsTightOrbitLift 13 Q wStarK13 x) :
    ∃ t : ℝ, ∀ i : Fin 13, 1 / ((13 : ℝ) + 1) ≤ dist1 (t * (x i : ℝ)) :=
  tightOrbit_of_hypTightOrbit wStar_K13_not_dvd wStar_K13_primitive hH hprim_x hlift

end LonelyRunner
