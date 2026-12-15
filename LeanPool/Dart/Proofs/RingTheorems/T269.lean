/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.Distributive.ChainRing
public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P77.Def

/-! # `T269` (`LOG_000269`)

> ring is Artinian on the left or right AND ring is commutative AND ring is serial on the left or
> right `===>` ring is quasi-Frobenius.

**DART records no citation for this rule** (`citation: []` in `ringapp/logic/LOG_000269.yaml`), so
there is no source to check the statement against.  It is nevertheless classical: a commutative
serial ring is a finite direct product of chain rings (Nakayama; Anderson–Fuller, *Rings and
Categories of Modules*, §25), and an artinian chain ring is quasi-Frobenius because its socle is
the unique minimal ideal, hence simple (Lam, *Lectures on Modules and Rings*, GTM 189, (16.1)–
(16.2), pp. 422–423, and Exercise (16.1), p. 453).

Both `P63` (Artinian) and `P77` (serial) carry DART side code `4`, "on the left or right", which
this repo spells `P.left R ∨ P.right R`; `P1` (commutative) and `P19` (quasi-Frobenius) are side
`0`.  Commutativity collapses both disjunctions immediately
(`RingProperty.left_iff_right_of_isMulCommutative`), so the content is:

> a commutative artinian serial ring is quasi-Frobenius.

None of DART's three hypotheses is redundant: a discrete valuation ring is commutative and serial
    but not artinian and not
quasi-Frobenius, and the ring of upper triangular `2 × 2` matrices over a field is artinian and
serial on both sides but not quasi-Frobenius, so commutativity is doing real work.

## Proof

`P19 R` is `IsNoetherianRing R ∧ Module.Injective R R`.  Noetherian-ness is Hopkins–Levitzki
(automatic for a commutative artinian ring), and self-injectivity is obtained from the
double-annihilator condition via `P19_of_isNoetherianRing_of_dual` (Lam (15.1)); commutativity
makes the two sides of that condition the same statement.  So everything reduces to

> `key` : for every ideal `L` and every `b ∉ L` there is a `c` with `L c = 0` and `b c ≠ 0`,

i.e. `ann(ann(L)) ⊆ L`.  This is proved by localizing at one block of the serial decomposition:

1. The serial decomposition `R = ⨁ᵢ fᵢ` yields, by `exists_idempotents_of_iSupIndep`, a finite
   family of idempotents `aᵢ ∈ fᵢ` with `∑ aᵢ = 1`.  Since `b = ∑ᵢ b aᵢ`, some block has
   `b e ∉ L` where `e := a j`.
2. `I := (1 - e)` is exactly the annihilator of `e` (`hmemI`), so `S := R ⧸ I` is the corner
   `e R` presented as a quotient ring: it is nontrivial (`e ≠ 0`), commutative and artinian.
3. **`S` is a chain ring.**  An ideal of `S` is determined by the ideal `e · (comap q J)` of `R`,
   which lies below `e R ≤ f j`; the sub-ideals of `f j` are linearly ordered by the very
   definition of `P77`, and `J ≤ K` follows from `e·J' ≤ e·K'` because `x - e x ∈ I ≤ K'`.
4. `exists_mul_ne_zero_of_notMem_of_chain` (`DartLean/Slop/Distributive/ChainRing.lean`) applies
    to `S`:
   `q b ∉ Ideal.map q L` (else `b ∈ L ⊔ I` and then `b e ∈ L`), so some `cBar = q c'` annihilates
   `q L` but not `q b`.  Pulling back, `c := e c'` annihilates `L` in `R` and `b c ≠ 0`, because
   `z e = 0 ↔ z ∈ I ↔ q z = 0`.
-/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]



/-- **`LOG_000269`** — a commutative artinian serial ring is quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T269 : (P63.left R ∨ P63.right R) ∧ P1 R ∧
    (P77.left R ∨ P77.right R) → P19 R := by
  rintro ⟨hartd, hcomm, hserd⟩
  -- Commutativity collapses both "left or right" disjunctions.
  have hart : P63.left R :=
    hartd.elim id fun h ↦ (RingProperty.left_iff_right_of_isMulCommutative (P := P63) hcomm).mpr h
  have hser : P77.left R :=
    hserd.elim id fun h ↦
      (RingProperty.left_iff_right_of_isMulCommutative (P := P77) hcomm).mpr h
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hartI : IsArtinianRing R := hart
  have hnoeth : IsNoetherianRing R := inferInstance
  -- The double-annihilator condition `ann(ann(L)) ⊆ L`, elementwise.
  have key : ∀ (L : Ideal R) (b : R), b ∉ L → ∃ c : R, (∀ x ∈ L, x * c = 0) ∧ b * c ≠ 0 := by
    obtain ⟨ι, f, hindep, hsup, hchain⟩ := hser
    obtain ⟨s, a, hamem, haidem, hasum⟩ := exists_idempotents_of_iSupIndep hindep hsup
    intro L b hb
    -- Some block of the decomposition already separates `b` from `L`.
    have hex : ∃ j ∈ s, b * a j ∉ L := by
      by_contra hcon
      push Not at hcon
      refine hb ?_
      have hbe : b = ∑ j ∈ s, b * a j := by rw [← Finset.mul_sum, hasum, mul_one]
      rw [hbe]
      exact Ideal.sum_mem _ fun j hj => hcon j hj
    obtain ⟨j, hjs, hbj⟩ := hex
    set e := a j with he
    have heidem : IsIdempotentElem e := haidem j hjs
    have he0 : e ≠ 0 := by
      intro h
      exact hbj (by rw [h, mul_zero]; exact L.zero_mem)
    have hef : Ideal.span {e} ≤ f j :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hamem j))
    -- `I = (1 - e)` is the annihilator of `e`; `R ⧸ I` is the corner ring `e R`.
    set I : Ideal R := Ideal.span {1 - e} with hIdef
    have hmemI : ∀ z : R, z ∈ I ↔ z * e = 0 := by
      intro z
      constructor
      · rintro hz
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        rw [mul_assoc, sub_mul, one_mul, heidem.eq, sub_self, mul_zero]
      · intro hz
        exact Ideal.mem_span_singleton'.mpr ⟨z, by rw [mul_sub, mul_one, hz, sub_zero]⟩
    have hIne : I ≠ ⊤ := by
      intro h
      exact he0 (by simpa using (hmemI 1).mp (h ▸ Submodule.mem_top))
    have _ : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hIne
    have _ : IsArtinianRing (R ⧸ I) := inferInstance
    set q := Ideal.Quotient.mk I with hq
    have hqker : ∀ z : R, q z = 0 ↔ z ∈ I := fun z => Ideal.Quotient.eq_zero_iff_mem
    have hIle : ∀ K : Ideal (R ⧸ I), I ≤ Ideal.comap q K := fun K z hz => by
      simp [Ideal.mem_comap, (hqker z).mpr hz]
    -- The ideals of `R ⧸ I` are linearly ordered: they are determined by their `e`-parts, which
    -- are sub-ideals of the uniserial summand `f j`.
    have hchainS : ∀ J K : Ideal (R ⧸ I), J ≤ K ∨ K ≤ J := by
      have main : ∀ J K : Ideal (R ⧸ I),
          (Ideal.comap q J ⊓ Ideal.span {e}) ≤ (Ideal.comap q K ⊓ Ideal.span {e}) → J ≤ K := by
        intro J K hAB z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        have hxJ : x ∈ Ideal.comap q J := hz
        have hex : e * x ∈ Ideal.comap q K ⊓ Ideal.span {e} :=
          hAB ⟨Ideal.mul_mem_left _ _ hxJ, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
        have hrem : x - e * x ∈ I := by
          rw [hmemI, sub_mul, mul_assoc, mul_comm x e, ← mul_assoc, heidem.eq]
          ring
        have hxK : x ∈ Ideal.comap q K := by
          have := Ideal.add_mem (Ideal.comap q K) hex.1 (hIle K hrem)
          simpa using this
        exact hxK
      intro J K
      rcases hchain j (Ideal.comap q J ⊓ Ideal.span {e}) (Ideal.comap q K ⊓ Ideal.span {e})
        (inf_le_right.trans hef) (inf_le_right.trans hef) with h | h
      · exact Or.inl (main J K h)
      · exact Or.inr (main K J h)
    -- `b` is still outside `L` after passing to the block.
    have hnot : q b ∉ Ideal.map q L := by
      intro hmem
      have hb' : b ∈ Ideal.comap q (Ideal.map q L) := hmem
      rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective L] at hb'
      obtain ⟨l, hl, z, hz, hlz⟩ := Submodule.mem_sup.mp hb'
      have hzI : z ∈ I := (hqker z).mp (by simpa using hz)
      refine hbj ?_
      have hbl : b * e = l * e := by
        rw [← hlz, add_mul, (hmemI z).mp hzI, add_zero]
      rw [hbl]
      exact Ideal.mul_mem_right _ _ hl
    -- Separate there, then pull the separating element back to `e R ⊆ R`.
    obtain ⟨cbar, hc1, hc2⟩ := exists_mul_ne_zero_of_notMem_of_chain hchainS hnot
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective cbar
    refine ⟨e * c', ?_, ?_⟩
    · intro x hx
      have hxq : q x ∈ Ideal.map q L := Ideal.mem_map_of_mem q hx
      have h1 := hc1 (q x) hxq
      have hxc : x * c' ∈ I := by
        rw [← hqker, map_mul]
        exact h1
      have h2 := (hmemI _).mp hxc
      calc x * (e * c') = x * c' * e := by ring
        _ = 0 := h2
    · intro h0
      refine hc2 ?_
      have hbc : b * c' ∈ I := by
        rw [hmemI]
        calc b * c' * e = b * (e * c') := by ring
          _ = 0 := h0
      rw [← map_mul]
      exact (hqker _).mpr hbc
  -- `ann(ann(L)) = L` on both sides, then Lam (15.1).
  have hLdual : IsLeftDualRing R := by
    intro L
    refine le_antisymm ?_ (le_lAnn_rAnn L)
    intro b hbmem
    by_contra hbL
    obtain ⟨c, hc, hbc⟩ := key L b hbL
    exact hbc (mem_lAnn.mp hbmem c (mem_rAnn.mpr hc))
  have hLd : P91.left R := isLeftDualRing_iff.mpr hLdual
  have hRd : P91.right R := RingProperty.right_of_isMulCommutative hcomm hLd
  exact P19_of_isNoetherianRing_of_dual hnoeth hLd hRd

end DartLean
