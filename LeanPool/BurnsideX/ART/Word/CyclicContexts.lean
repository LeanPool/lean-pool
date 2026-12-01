/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.GroupTheory
public import LeanPool.BurnsideX.ART.Word.Inverse
public import LeanPool.BurnsideX.ART.Word.Bounds

/-!
# Word: CyclicContexts

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- A period and its inverse cannot share a factor as long as one whole period
unless the free-group element is trivial. Such a factor identifies two cyclic
cuts, giving conjugacy to the inverse; unique square roots rule this out. -/
theorem eq_one_of_inverse_period_overlap {α : Type*} [DecidableEq α]
    (b : FreeGroup α) (u : List (α × Bool)) (N M : ℕ)
    (hu : u <:+: (List.replicate N b.toWord).flatten)
    (hinv : FreeGroup.invRev u <:+: (List.replicate M b.toWord).flatten)
    (hlen : b.toWord.length ≤ u.length) : b = 1 := by
  have huinv : u <:+: (List.replicate M b⁻¹.toWord).flatten := by
    simpa only [invRev_flatten_replicate, FreeGroup.invRev_invRev, FreeGroup.toWord_inv] using
      invRev_isInfix hinv
  obtain ⟨P, Q, hb, hp⟩ := exists_cyclic_cut_prefix_of_long_factor b.toWord u N hu hlen
  obtain ⟨R, S, hbinv, hpinv⟩ := exists_cyclic_cut_prefix_of_long_factor b⁻¹.toWord u M huinv
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlen)
  have heqlen : (Q ++ P).length = (S ++ R).length := by
    have hlen₁ := congrArg List.length hb
    have hlen₂ := congrArg List.length hbinv
    simp only [List.length_append, FreeGroup.toWord_inv, FreeGroup.invRev_length] at hlen₁ hlen₂ ⊢
    omega
  have heq : Q ++ P = S ++ R :=
    (List.prefix_of_prefix_length_le hp hpinv heqlen.le).eq_of_length heqlen
  have hrot : b.toWord.rotate P.length = Q ++ P := by rw [hb, List.rotate_append_length_eq]
  have hrotinv : b⁻¹.toWord.rotate R.length = S ++ R := by rw [hbinv, List.rotate_append_length_eq]
  have hconj : IsConj b (FreeGroup.mk (Q ++ P)) := by
    simpa only [hrot, FreeGroup.mk_toWord] using mk_rotate_isConj b.toWord P.length
  have hconjinv : IsConj b⁻¹ (FreeGroup.mk (S ++ R)) := by
    simpa only [hrotinv, FreeGroup.mk_toWord] using mk_rotate_isConj b⁻¹.toWord R.length
  rw [heq] at hconj
  exact eq_one_of_isConj_inv_self b (hconj.trans hconjinv.symm)

/-- Fixed contexts bound the cyclic-reduction conjugator of a periodic word.
If both ends entered the periodic middle by a whole period, they would contain
inverse factors of that length, contradicting the preceding overlap lemma. -/
theorem cyclic_conjugator_length_lt_of_periodic_context {α : Type*} [DecidableEq α]
    (b : FreeGroup α) (hb : b ≠ 1) (T S : List (α × Bool)) (K : ℕ) :
    (FreeGroup.reduceCyclically.conjugator
      (T ++ (List.replicate K b.toWord).flatten ++ S)).length <
        max T.length S.length + b.toWord.length := by
  let W := T ++ (List.replicate K b.toWord).flatten ++ S
  let P := FreeGroup.reduceCyclically.conjugator W
  let C := FreeGroup.reduceCyclically W
  have hdecomp : P ++ C ++ FreeGroup.invRev P = W :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically W
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h))
  change P.length < max T.length S.length + b.toWord.length
  by_contra hlong
  have hlong' : max T.length S.length + b.toWord.length ≤ P.length := le_of_not_gt hlong
  have hTlen : T.length ≤ P.length := by
    have hmax := le_max_left T.length S.length
    omega
  have hSlen : S.length ≤ (FreeGroup.invRev P).length := by
    rw [FreeGroup.invRev_length]
    have hmax := le_max_right T.length S.length
    omega
  have hPprefix : P <+: W := ⟨C ++ FreeGroup.invRev P, by simpa only [List.append_assoc] using
      hdecomp⟩
  have hPsuffix : FreeGroup.invRev P <:+ W := ⟨P ++ C, hdecomp⟩
  have hTprefix : T <+: W := ⟨(List.replicate K b.toWord).flatten ++ S, by
    dsimp only [W]; simp only [List.append_assoc]⟩
  have hSsuffix : S <:+ W := ⟨T ++ (List.replicate K b.toWord).flatten, rfl⟩
  obtain ⟨L, hP⟩ := List.prefix_of_prefix_length_le hTprefix hPprefix hTlen
  obtain ⟨R, hPinv⟩ := List.suffix_of_suffix_length_le hSsuffix hPsuffix hSlen
  have hmiddle : (List.replicate K b.toWord).flatten = L ++ C ++ R := by
    apply List.append_cancel_left (as := T)
    apply List.append_cancel_right (bs := S)
    have heq := hdecomp
    rw [← hPinv, ← hP] at heq
    simpa only [W, List.append_assoc] using heq.symm
  have hLlen : b.toWord.length ≤ L.length := by
    have h := congrArg List.length hP
    simp only [List.length_append] at h
    have hmax := le_max_left T.length S.length
    omega
  have hRlen : b.toWord.length ≤ R.length := by
    have h := congrArg List.length hPinv
    simp only [List.length_append, FreeGroup.invRev_length] at h
    have hmax := le_max_right T.length S.length
    omega
  have hRpre : R <+: FreeGroup.invRev P := ⟨S, hPinv⟩
  have hLinvpre : FreeGroup.invRev L <+: FreeGroup.invRev P := by
    rw [← hP, FreeGroup.invRev_append]
    exact List.prefix_append _ _
  let u := R.take b.toWord.length
  have hUlen : u.length = b.toWord.length := by
    dsimp only [u]
    rw [List.length_take, Nat.min_eq_left hRlen]
  have hUpreR : u <+: R := List.take_prefix _ _
  have hUpreLinv : u <+: FreeGroup.invRev L :=
    List.prefix_of_prefix_length_le (hUpreR.trans hRpre) hLinvpre
      (by rw [hUlen, FreeGroup.invRev_length]; exact hLlen)
  have hUinvL : FreeGroup.invRev u <:+ L := by
    simpa only [FreeGroup.invRev_invRev] using invRev_isPrefix hUpreLinv
  have hRmid : R <:+: (List.replicate K b.toWord).flatten :=
    ⟨L ++ C, [], by simpa only [List.append_nil] using hmiddle.symm⟩
  have hLmid : L <:+: (List.replicate K b.toWord).flatten :=
    ⟨[], C ++ R, by simpa only [List.nil_append, List.append_assoc] using hmiddle.symm⟩
  exact hb (eq_one_of_inverse_period_overlap b u K K
    (hUpreR.isInfix.trans hRmid) (hUinvL.isInfix.trans hLmid) hUlen.ge)

/-- Three whole periods survive in the cyclic core once a fixed-context
periodic word is long enough. The previous uniform conjugator bound leaves an
arbitrarily long periodic factor in the core. -/
theorem replicate_three_infix_cyclicCore_of_context {α : Type*} [DecidableEq α]
    (b : FreeGroup α) (hb : b ≠ 1) (T S : List (α × Bool)) (K : ℕ)
    (hlarge : 2 * (max T.length S.length + b.toWord.length) + 4 * b.toWord.length ≤
      K * b.toWord.length) :
    (List.replicate 3 b.toWord).flatten <:+:
      FreeGroup.reduceCyclically (T ++ (List.replicate K b.toWord).flatten ++ S) := by
  let Z := (List.replicate K b.toWord).flatten
  let W := T ++ Z ++ S
  let P := FreeGroup.reduceCyclically.conjugator W
  let C := FreeGroup.reduceCyclically W
  let B := max T.length S.length + b.toWord.length
  have hdecomp : P ++ C ++ FreeGroup.invRev P = W :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically W
  have hPlen : P.length < B := cyclic_conjugator_length_lt_of_periodic_context b hb T S K
  have hPinvlen : (FreeGroup.invRev P).length < B := by
    rw [FreeGroup.invRev_length]; exact hPlen
  by_contra hno
  have hPbound (u : List (α × Bool)) (hu : u <:+: P) (_hz : u <:+: Z) : u.length < B :=
    hu.length_le.trans_lt hPlen
  have hPinvbound (u : List (α × Bool)) (hu : u <:+: FreeGroup.invRev P)
      (_hz : u <:+: Z) : u.length < B := hu.length_le.trans_lt hPinvlen
  have hCbound (u : List (α × Bool)) (hu : u <:+: C) (hz : u <:+: Z) :
      u.length < 4 * b.toWord.length := by
    by_contra hlen
    exact hno ((replicate_infix_of_long_factor b.toWord 3 K u hz (le_of_not_gt hlen)).trans hu)
  have hPC (u : List (α × Bool)) (hu : u <:+: P ++ C) (hz : u <:+: Z) :
      u.length < B + 4 * b.toWord.length :=
    infix_length_lt_append P C Z B (4 * b.toWord.length) hPbound hCbound u hu hz
  have hZword : Z <:+: (P ++ C) ++ FreeGroup.invRev P :=
    ⟨T, S, hdecomp.symm⟩
  have htotal := infix_length_lt_append (P ++ C) (FreeGroup.invRev P) Z
    (B + 4 * b.toWord.length) B hPC hPinvbound Z hZword (List.infix_refl _)
  have hZlen : Z.length = K * b.toWord.length := by
    simp only [Z, List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  rw [hZlen] at htotal
  dsimp only [B] at htotal
  omega

end ART
