/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Completion.LinearCompact
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Complete Noetherian local rings are linearly compact

D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90, and
E. Matlis, *Injective modules over Noetherian rings*, Pacific J. Math. **8** (1958) 511–528,
§4, prove that a commutative Noetherian ring is linearly compact **in the discrete topology**
(`DartLean.IsLinearlyCompact`, see `DartLean/Slop/Completion/LinearCompact.lean`) if and only if
    it is a
finite direct product of complete Noetherian local rings.  This file proves the local case of
the harder ("if") half:

> a Noetherian local ring that is `m`-adically complete is linearly compact.

(The converse — linearly compact ⟹ `m`-adically complete — is a two-line application of linear
compactness to the system `x ≡ f n [mod m ^ n]` attached to a Cauchy sequence, and lives in
`DartLean/Slop/RingTheorems/T536.lean`.)

## Proof outline

Let `{x ≡ c i [mod I i]}`, `i : ι`, be a finitely solvable system of congruences.  Write
`Sol s = {x | ∀ i ∈ s, x - c i ∈ I i}` for the (nonempty, by hypothesis) solution set of the
finite subsystem indexed by `s : Finset ι`; it is a coset of `J s = ⨅ i ∈ s, I i`.

1. `R ⧸ m ^ n` is Artinian (`isArtinianRing_quotient_maximalIdeal_pow`), so among the ideals
   `J s ⊔ m ^ n` there is a *smallest* one, attained at some `s₀ = s₀ n`; this uses that the
   family is downward directed (`s ↦ J s` turns `s ∪ t` into a lower bound).  Transferring the
   coset along, every element of `Sol (s₀ n)` lies in `Sol s + m ^ n` for **every** `s`
   (`exists_min_of_directed`, then `key` inside the main proof).
2. Hence one can build a sequence `x : ℕ → R` with `x n ∈ Sol (s₀ n)` and
   `x n - x (n + 1) ∈ m ^ n`.  It is Cauchy, so `m`-adic completeness produces a limit `L` with
   `L - x n ∈ m ^ n` for all `n`, whence `L - c i ∈ I i ⊔ m ^ n` for every `i` and every `n`.
3. Every ideal of a Noetherian local ring is closed in the `m`-adic topology
   (`mem_of_forall_mem_sup_maximalIdeal_pow`, the relative Krull intersection theorem), so
   `L - c i ∈ I i` for every `i`: `L` solves the whole system.

This file proves linear compactness, the relative Krull intersection
`⨅ n, (J ⊔ m ^ n) = J`, and a minimality principle for a directed family of ideals with
Artinian quotient.
-/

@[expose] public section

universe u v

namespace DartLean

open IsLocalRing



variable {R : Type u} [CommRing R]

/-! ### Relative Krull intersection: ideals are `m`-adically closed -/

/-- **Relative Krull intersection theorem.**  In a Noetherian local ring every ideal `J` is
closed in the `m`-adic topology: `⨅ n, (J ⊔ m ^ n) = J`.

This is the `J = ⊥` statement `Ideal.iInf_pow_smul_eq_bot_of_isLocalRing` applied to the
finitely generated module `R ⧸ J`, together with the identification of `m ^ n • ⊤` in `R ⧸ J`
with the image of `m ^ n`. -/
theorem mem_of_forall_mem_sup_maximalIdeal_pow [IsNoetherianRing R] [IsLocalRing R]
    (J : Ideal R) {x : R} (h : ∀ n : ℕ, x ∈ J ⊔ maximalIdeal R ^ n) : x ∈ J := by
  have key : ⨅ i : ℕ, (maximalIdeal R ^ i • ⊤ : Submodule R (R ⧸ J)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top
  have hmem : (J.mkQ x) ∈ ⨅ i : ℕ, (maximalIdeal R ^ i • ⊤ : Submodule R (R ⧸ J)) := by
    refine Submodule.mem_iInf _ |>.mpr fun i ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h i)
    have h0 : J.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero J).mpr ha
    have hb' : J.mkQ b ∈ (maximalIdeal R ^ i • ⊤ : Submodule R (R ⧸ J)) := by
      have : J.mkQ b = b • J.mkQ 1 := by
        rw [← map_smul]; congr 1; simp
      rw [this]
      exact Submodule.smul_mem_smul hb Submodule.mem_top
    have hab : J.mkQ (a + b) = J.mkQ b := by rw [map_add, h0, zero_add]
    rw [hab]
    exact hb'
  rw [key] at hmem
  exact (Submodule.Quotient.mk_eq_zero J).mp (by simpa using hmem)

/-! ### Artinian quotients and a minimality principle -/

/-- A Noetherian local ring modulo a power of its maximal ideal is Artinian: `m` is the unique
prime of `R` containing `m ^ n`, so it is a minimal prime over it. -/
theorem isArtinianRing_quotient_maximalIdeal_pow [IsNoetherianRing R] [IsLocalRing R] {n : ℕ}
    (hn : n ≠ 0) : IsArtinianRing (R ⧸ maximalIdeal R ^ n) :=
  IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ <| by
    refine ⟨⟨inferInstance, Ideal.pow_le_self hn⟩, ?_⟩
    rintro q ⟨hq, hq2⟩ -
    exact @Ideal.IsPrime.le_of_pow_le _ _ _ _ hq _ hq2

/-- A downward directed family of ideals all containing a fixed ideal `K` with `R ⧸ K` Artinian
has a least member.

The family, pushed into the Artinian ring `R ⧸ K`, has a *minimal* member `A i₀`; directedness
upgrades minimal to least, and `K ≤ A i` lets one pull the comparison back to `R`. -/
theorem exists_min_of_directed (K : Ideal R) [IsArtinianRing (R ⧸ K)] {ι : Type v} [Nonempty ι]
    (A : ι → Ideal R) (hK : ∀ i, K ≤ A i) (hdir : ∀ i j, ∃ k, A k ≤ A i ∧ A k ≤ A j) :
    ∃ i₀, ∀ i, A i₀ ≤ A i := by
  classical
  have hf : Function.Surjective (Ideal.Quotient.mk K) := Ideal.Quotient.mk_surjective
  -- `Ideal.map` is injective on ideals containing `K = ker`.
  have hinj : ∀ i j : ι, Ideal.map (Ideal.Quotient.mk K) (A i) =
      Ideal.map (Ideal.Quotient.mk K) (A j) → A i = A j := by
    intro i j hij
    have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk K) hf (A i)
    have h2 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk K) hf (A j)
    rw [hij, h2] at h1
    rw [← RingHom.ker, Ideal.mk_ker] at h1
    rw [← sup_eq_left.mpr (hK i), ← h1, sup_eq_left.mpr (hK j)]
  obtain ⟨N, hN, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range fun i ↦ Ideal.map (Ideal.Quotient.mk K) (A i))
    ⟨_, Set.mem_range_self (Classical.arbitrary ι)⟩
  obtain ⟨i₀, rfl⟩ := hN
  refine ⟨i₀, fun i ↦ ?_⟩
  obtain ⟨k, hk0, hki⟩ := hdir i₀ i
  have hle : Ideal.map (Ideal.Quotient.mk K) (A k) ≤ Ideal.map (Ideal.Quotient.mk K) (A i₀) :=
    Ideal.map_mono hk0
  have heq : Ideal.map (Ideal.Quotient.mk K) (A k) = Ideal.map (Ideal.Quotient.mk K) (A i₀) := by
    by_contra hne
    exact hmin _ (Set.mem_range_self k) (lt_of_le_of_ne hle hne)
  rw [hinj _ _ heq] at hki
  exact hki

/-! ### The main theorem -/

/-- **A complete Noetherian local ring is linearly compact** (in the discrete topology).

This is the local case of Zelinsky's/Matlis's characterisation of the commutative Noetherian
linearly compact rings as the finite products of complete Noetherian local rings.  See the
module docstring for the proof outline. -/
theorem isLinearlyCompact_of_isAdicComplete (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] : IsLinearlyCompact R R := by
  classical
  intro ι I c hfin
  set m := maximalIdeal R with hm
  -- `J s` is the ideal of the finite subsystem `s`, `Sol s` its (nonempty) solution set.
  set J : Finset ι → Ideal R := fun s ↦ ⨅ i ∈ s, I i with hJ
  have hmemJ : ∀ (s : Finset ι) (x : R), x ∈ J s ↔ ∀ i ∈ s, x ∈ I i := by
    intro s x; simp [hJ, Submodule.mem_iInf]
  set Sol : Finset ι → Set R := fun s ↦ {x | ∀ i ∈ s, x - c i ∈ I i} with hSol
  have hne : ∀ s, (Sol s).Nonempty := fun s ↦ hfin s
  have hmono : ∀ {s t : Finset ι}, s ⊆ t → Sol t ⊆ Sol s := fun hst _ hx i hi ↦ hx i (hst hi)
  have hsub : ∀ {s : Finset ι} {x y}, x ∈ Sol s → y ∈ Sol s → x - y ∈ J s := by
    intro s x y hx hy
    refine (hmemJ s _).mpr fun i hi ↦ ?_
    have : x - y = (x - c i) - (y - c i) := by ring
    rw [this]
    exact sub_mem (hx i hi) (hy i hi)
  have hadd : ∀ {s : Finset ι} {x d}, x ∈ Sol s → d ∈ J s → x + d ∈ Sol s := by
    intro s x d hx hd i hi
    have : x + d - c i = (x - c i) + d := by ring
    rw [this]
    exact add_mem (hx i hi) ((hmemJ s d).mp hd i hi)
  -- Step 1: for each `n` there is a finite subsystem `s₀` whose solutions approximate, mod
  -- `m ^ n`, the solutions of *every* finite subsystem.
  have key : ∀ n : ℕ, ∃ s₀ : Finset ι, ∀ (s : Finset ι), ∀ x ∈ Sol s₀,
      ∃ y ∈ Sol s, x - y ∈ m ^ n := by
    intro n
    -- Choose `s₀` minimising `J s ⊔ m ^ n`, using that `R ⧸ m ^ n` is Artinian.
    have hart : IsArtinianRing (R ⧸ m ^ n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero, Ideal.one_eq_top]; infer_instance
      · exact isArtinianRing_quotient_maximalIdeal_pow hpos.ne'
    have hdir : ∀ s t : Finset ι, ∃ u : Finset ι, J u ⊔ m ^ n ≤ J s ⊔ m ^ n ∧
        J u ⊔ m ^ n ≤ J t ⊔ m ^ n := by
      intro s t
      have hJmono : ∀ {a b : Finset ι}, a ⊆ b → J b ≤ J a := by
        intro a b hab x hx
        exact (hmemJ a x).mpr fun i hi ↦ (hmemJ b x).mp hx i (hab hi)
      exact ⟨s ∪ t, sup_le_sup_right (hJmono Finset.subset_union_left) _,
        sup_le_sup_right (hJmono Finset.subset_union_right) _⟩
    obtain ⟨s₀, hs₀⟩ := exists_min_of_directed (R := R) (m ^ n) (A := fun s ↦ J s ⊔ m ^ n)
      (fun _ ↦ le_sup_right) hdir
    refine ⟨s₀, fun s x hx ↦ ?_⟩
    -- Work in the union `t = s₀ ∪ s`, where the minimality gives `J s₀ ≤ J t ⊔ m ^ n`.
    set t := s₀ ∪ s with ht
    obtain ⟨z, hz⟩ := hne t
    have hzs₀ : z ∈ Sol s₀ := hmono Finset.subset_union_left hz
    have hxz : x - z ∈ J s₀ := hsub hx hzs₀
    have hxz' : x - z ∈ J t ⊔ m ^ n := hs₀ t (Submodule.mem_sup_left hxz)
    obtain ⟨d, hd, v, hv, hdv⟩ := Submodule.mem_sup.mp hxz'
    refine ⟨z + d, hmono Finset.subset_union_right (hadd hz hd), ?_⟩
    have : x - (z + d) = v := by
      have : x - z = d + v := hdv.symm
      linear_combination this
    rw [this]; exact hv
  choose s₀ hs₀ using key
  -- Step 2: build a Cauchy sequence of partial solutions.
  have hstep : ∀ (n : ℕ) (x : R), x ∈ Sol (s₀ n) →
      ∃ y ∈ Sol (s₀ (n + 1)), x - y ∈ m ^ n := fun n x hx ↦ hs₀ n (s₀ (n + 1)) x hx
  choose next hnext hnext' using hstep
  obtain ⟨x0, hx0⟩ := hne (s₀ 0)
  -- `g n` is a solution of the `s₀ n`-subsystem, and `g (n + 1)` refines `g n` mod `m ^ n`.
  let g : (n : ℕ) → {x : R // x ∈ Sol (s₀ n)} := fun n ↦
    Nat.rec (motive := fun n ↦ {x : R // x ∈ Sol (s₀ n)}) ⟨x0, hx0⟩
      (fun n p ↦ ⟨next n p.val p.property, hnext n p.val p.property⟩) n
  have hgstep : ∀ n : ℕ, (g n).val - (g (n + 1)).val ∈ m ^ n := fun n ↦ hnext' n (g n).val (g
    n).property
  -- The sequence is Cauchy for the `m`-adic topology.
  have hcauchy : ∀ a b : ℕ, a ≤ b → (g a).val - (g b).val ∈ m ^ a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h1 : (g a).val - (g (b + 1)).val = ((g a).val - (g b).val) + ((g b).val - (g (b +
        1)).val) := by
        ring
      rw [h1]
      exact add_mem ih (Ideal.pow_le_pow_right hab (hgstep b))
  -- Step 2': completeness produces a limit.
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := m) (fun n ↦ (g n).val) (by
    intro a b hab
    refine (SModEq.sub_mem ..).mpr ?_
    simpa using hcauchy a b hab)
  have hL' : ∀ n : ℕ, L - (g n).val ∈ m ^ n := by
    intro n
    have := (SModEq.sub_mem ..).mp (hL n)
    simpa using neg_mem (by simpa using this : (g n).val - L ∈ m ^ n)
  -- Step 3: `L` solves every single congruence, since ideals are `m`-adically closed.
  refine ⟨L, fun i ↦ ?_⟩
  refine mem_of_forall_mem_sup_maximalIdeal_pow (I i) fun n ↦ ?_
  obtain ⟨w, hw, hwn⟩ := hs₀ n {i} (g n).val (g n).property
  have hwi : w - c i ∈ I i := hw i (Finset.mem_singleton_self i)
  have hsplit : L - c i = (w - c i) + ((L - (g n).val) + ((g n).val - w)) := by ring
  rw [hsplit]
  exact add_mem (Submodule.mem_sup_left hwi)
    (Submodule.mem_sup_right (add_mem (hL' n) hwn))

end DartLean
