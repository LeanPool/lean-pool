/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PrimitiveRotation
public import LeanPool.BurnsideX.ART.Word.PeriodicOccurrenceTranslation
public import Mathlib.Data.Nat.Periodic

/-! # A primitive periodic ray aligned to an actual fractional word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section Ray

variable {α : Type*}

/-- Read a nonempty period repeatedly, with index zero at the first letter. -/
def periodicWordRay (word : List α) (hWord : 0 < word.length) (i : ℕ) : α :=
  word[i % word.length]'(Nat.mod_lt _ hWord)

private theorem periodicWordRay_periodic (word : List α) (hWord : 0 < word.length) :
    Function.Periodic (periodicWordRay word hWord) word.length := by
  intro i
  simp only [periodicWordRay, Nat.add_mod_right]

private theorem periodicWordRay_getElem_of_prefix
    (word body : List α) (hWord : 0 < word.length) (K : ℕ)
    (hBody : body <+: (List.replicate K word).flatten) :
    ∀ i, ∀ hi : i < body.length, periodicWordRay word hWord i = body[i] := by
  intro i hi
  cases K with
  | zero =>
    have hZero : body.length ≤ 0 := by
      simpa only [List.replicate_zero, List.flatten_nil, List.length_nil] using hBody.length_le
    exact False.elim ((hi.trans_le hZero).not_ge (Nat.zero_le i))
  | succ K =>
    let w := (List.replicate (K + 1) word).flatten
    have hiW : i < w.length := hi.trans_le hBody.length_le
    have hj : i % word.length < word.length := Nat.mod_lt i hWord
    have hWordPrefix : word <+: w := by
      dsimp only [w]
      rw [List.replicate_succ, List.flatten_cons]
      exact List.prefix_append _ _
    have hWordAt := List.prefix_iff_getElem?.mp hWordPrefix _ hj
    have hBodyAt := List.prefix_iff_getElem?.mp hBody _ hi
    have hPeriod := (hasPeriod_flatten_replicate word (K + 1)).getElem?_mod word.length i w hiW
    exact Option.some.inj (hWordAt.symm.trans (hPeriod.trans hBodyAt))

/-- For a primitive free-group word, repeating its reduced representative
has no proper positive period even when measured on the entire infinite ray. -/
theorem not_periodicWordRay_of_lt_period {m : ℕ} {a : FreeGroup (Fin m)} (ha : IsPrimitive a)
    (hWord : 0 < a.toWord.length) (g : ℕ) (hg : 0 < g) (hSmall : g < a.toWord.length) :
    ¬Function.Periodic (periodicWordRay a.toWord hWord) g := by
  intro hPeriod
  apply ha.not_rotate_eq_self_of_pos_of_lt g hg hSmall
  apply List.ext_getElem (List.length_rotate _ _)
  intro i hiRotate hi
  rw [List.getElem_rotate]
  change periodicWordRay a.toWord hWord (i + g) = a.toWord[i]
  exact (hPeriod i).trans (by simp only [periodicWordRay, Nat.mod_eq_of_lt hi])

/-- The entire actual fractional occurrence agrees pointwise with one
primitive periodic ray at its literal starting phase. An arbitrary infix
of a power is allowed. Its starting phase is a rotation of the given root. -/
theorem exists_primitive_periodic_ray_of_fractional_word
    {m : ℕ} (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hCyclic : FreeGroup.IsCyclicallyReduced a.toWord)
    (body : List (Fin m × Bool)) (K : ℕ)
    (hBody : body <:+: (List.replicate K a.toWord).flatten) :
    ∃ f : ℕ → (Fin m × Bool),
      Function.Periodic f a.toWord.length ∧
      (∀ g, 0 < g → g < a.toWord.length → ¬Function.Periodic f g) ∧
      ∀ i, ∀ hi : i < body.length, f i = body[i] := by
  obtain ⟨P, Q, hCut, hPrefix⟩ := exists_cyclic_cut_of_replicate_infix a.toWord body K hBody
  let b := FreeGroup.mk (a.toWord.rotate P.length)
  have hb : IsPrimitive b := ha.rotate _
  have hB : b.toWord = a.toWord.rotate P.length := by
    rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a.toWord hCyclic
        P.length).isReduced.reduce_eq]
  have hBLength : b.toWord.length = a.toWord.length :=
    (congrArg List.length hB).trans (List.length_rotate _ _)
  have hPos : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun hz => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hRot : a.toWord.rotate P.length = Q ++ P := by
    rw [hCut, List.rotate_append_length_eq]
  have hAlign : body <+: (List.replicate (K + 1) b.toWord).flatten := by
    rw [hB, hRot]
    exact hPrefix
  refine ⟨periodicWordRay b.toWord hPos, ?_, ?_,
    periodicWordRay_getElem_of_prefix b.toWord body hPos (K + 1) hAlign⟩
  · rw [← hBLength]
    exact periodicWordRay_periodic b.toWord hPos
  · rw [← hBLength]
    exact not_periodicWordRay_of_lt_period hb hPos

end Ray

section Ports

variable {α : Type*}

private theorem periodic_apply_eq_of_modEq {f : ℕ → α} {d i j : ℕ}
    (h : Function.Periodic f d) (hPhase : i ≡ j [MOD d]) : f i = f j :=
  (h.map_mod_nat i).symm.trans ((congrArg f hPhase).trans (h.map_mod_nat j))

private theorem multiple_add_modEq (d copies j : ℕ) :
    copies * d + j ≡ j [MOD d] := by
  simpa only [Nat.mul_comm copies d] using
    (Nat.ModEq.modulus_mul_add (m := d) (a := copies) (b := j))

private theorem port_add_lt_length {port : List α}
    {d copies s t q i : ℕ} (hLength : port.length = copies * d + t)
    (hGap : q + s = copies * d) (hi : i < t + s) :
    i + q < port.length := by
  calc
    _ < (t + s) + q := Nat.add_lt_add_right hi _
    _ = port.length := by rw [Nat.add_assoc, Nat.add_comm s q, hGap, Nat.add_comm t, ← hLength]

private theorem getElem_eq_add_of_hasPeriod {port : List α} {q i : ℕ}
    (hPeriod : port.HasPeriod q) (hi : i + q < port.length) :
    port[i]'((Nat.le_add_right i q).trans_lt hi) = port[i + q] := by
  have h := (List.hasPeriod_iff_getElem?.mp hPeriod) i (Nat.lt_sub_of_add_lt hi)
  rw [List.getElem?_eq_getElem ((Nat.le_add_right i q).trans_lt hi),
    List.getElem?_eq_getElem hi, Option.some.injEq] at h
  exact h

/-- A literal periodic prefix of the observer induces the left phase
comparison in the observer's own ray. The other period is copies*d-s
and the shared prefix has length copies*d+t. -/
theorem observer_left_port_phase_eq {f : ℕ → α} {d copies s t q : ℕ}
    (hRay : Function.Periodic f d)
    (body port : List α) (hAgree : ∀ i, ∀ hi : i < body.length, f i = body[i])
    (hPort : port <+: body) (hPeriod : port.HasPeriod q)
    (hLength : port.length = copies * d + t)
    (hGap : q + s = copies * d) (hSpan : t + s < d) :
    ∀ i < t + s, f (d - s + i) = f (d + i) := by
  intro i hi
  have hiq := port_add_lt_length hLength hGap hi
  have hi₀ := (Nat.le_add_right i q).trans_lt hiq
  have hAt (j : ℕ) (hj : j < port.length) : f j = port[j] := by
    have hBodyAt := List.prefix_iff_getElem?.mp hPort j hj
    rw [List.getElem?_eq_getElem (hj.trans_le hPort.length_le)] at hBodyAt
    exact (hAgree j (hj.trans_le hPort.length_le)).trans (Option.some.inj hBodyAt)
  have hs : s ≤ d := (Nat.le_add_left s t).trans hSpan.le
  have hMod : q ≡ d - s [MOD d] := by
    apply Nat.ModEq.add_right_cancel' s
    rw [hGap, Nat.sub_add_cancel hs]
    have hZero := multiple_add_modEq d copies 0
    rw [Nat.add_zero] at hZero
    exact hZero.trans (by
      change 0 % d = d % d
      rw [Nat.zero_mod, Nat.mod_self])
  calc
    _ = f (q + i) := periodic_apply_eq_of_modEq hRay (hMod.symm.add_right i)
    _ = f (i + q) := by rw [Nat.add_comm q i]
    _ = port[i + q] := hAt _ hiq
    _ = port[i] := (getElem_eq_add_of_hasPeriod hPeriod hiq).symm
    _ = f i := (hAt _ hi₀).symm
    _ = f (d + i) := by simpa only [Nat.add_comm i d] using (hRay i).symm

/-- A literal periodic suffix of the same observer induces the right
phase comparison at d + body.length % d. The entire observer length
sets the right phase, even if the two end ports have different periods. -/
theorem observer_right_port_phase_eq {f : ℕ → α} {d copies s t q : ℕ}
    (hRay : Function.Periodic f d)
    (body port : List α) (hAgree : ∀ i, ∀ hi : i < body.length, f i = body[i])
    (hPort : port <:+ body) (hPeriod : port.HasPeriod q)
    (hLength : port.length = copies * d + t)
    (hGap : q + s = copies * d) (hSpan : t + s < d) :
    ∀ i < t + s,
      f (d + body.length % d - (t + s) + i) = f (d + body.length % d - t + i) := by
  obtain ⟨before, hBody⟩ := hPort
  have hBodyWord : body = before ++ port := hBody.symm
  have hCut : before.length + port.length = body.length := by
    simpa only [List.length_append] using congrArg List.length hBody
  let anchor := d + body.length % d
  have hAnchor : anchor ≡ body.length [MOD d] := by
    have h := multiple_add_modEq d 1 (body.length % d)
    rw [Nat.one_mul] at h
    exact h.trans (Nat.mod_modEq _ _)
  have hAnchorGe : d ≤ anchor := Nat.le_add_right _ _
  have ht : t ≤ anchor := ((Nat.le_add_right t s).trans hSpan.le).trans hAnchorGe
  have hts : t + s ≤ anchor := hSpan.le.trans hAnchorGe
  have hStartPhase : before.length ≡ anchor - t [MOD d] := by
    apply Nat.ModEq.add_right_cancel' t
    rw [Nat.sub_add_cancel ht]
    have h := (multiple_add_modEq d copies t).symm.add_left before.length
    rw [← hLength, hCut] at h
    exact h.trans hAnchor.symm
  have hEnd : (before.length + q) + (t + s) = body.length := by
    rw [Nat.add_assoc, Nat.add_comm t s, ← Nat.add_assoc q s t, hGap, ← hLength, hCut]
  have hEndPhase : before.length + q ≡ anchor - (t + s) [MOD d] := by
    apply Nat.ModEq.add_right_cancel' (t + s)
    rw [hEnd, Nat.sub_add_cancel hts]
    exact hAnchor.symm
  have hAt (j : ℕ) (hj : j < port.length) : f (before.length + j) = port[j] := by
    have hjBody : before.length + j < body.length := by
      rw [← hCut]
      exact Nat.add_lt_add_left hj _
    have hGet := getElem?_literal_middle body before port []
      (by simpa only [List.append_nil] using hBodyWord) j hj
    rw [List.getElem?_eq_getElem hjBody, List.getElem?_eq_getElem hj, Option.some.injEq] at hGet
    exact (hAgree _ hjBody).trans hGet
  intro i hi
  have hiq := port_add_lt_length hLength hGap hi
  have hi₀ := (Nat.le_add_right i q).trans_lt hiq
  change f (anchor - (t + s) + i) = f (anchor - t + i)
  calc
    _ = f (before.length + q + i) :=
      periodic_apply_eq_of_modEq hRay (hEndPhase.symm.add_right i)
    _ = f (before.length + (i + q)) := by
      rw [Nat.add_assoc, Nat.add_comm q i]
    _ = port[i + q] := hAt _ hiq
    _ = port[i] := (getElem_eq_add_of_hasPeriod hPeriod hiq).symm
    _ = f (before.length + i) := (hAt _ hi₀).symm
    _ = _ := periodic_apply_eq_of_modEq hRay (hStartPhase.add_right i)

end Ports

end BurnsideX.Proof
