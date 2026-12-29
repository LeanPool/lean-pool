/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.Rows
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.RowProviders

/-! # Consequences of `RowAPI` -/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
universe u

namespace Rows

variable {p : Nat.Primes} {D : Type} [AddCommGroup D]

lemma Covers.ker_le {l k : Rows p D} (h : Covers l k) : l.ker ≤ k.ker := by
  intro x hx
  rw [mem_ker] at hx ⊢
  intro r hr
  rcases h r hr with h0 | ⟨b,hb,hle⟩
  · rw [RowAPI.ker_of_nonpos _ h0]; trivial
  exact RowAPI.ker_anti _ hle (hx (r.1,b) hb)

lemma Covers.len_le {l k : Rows p D} (h : Covers l k) : k.len ≤ l.len :=
  RowAPI.len_anti h.ker_le

lemma ker_of_nonpos {l : Rows p D} (h : ∀ r ∈ l, r.2 ≤ 0) : l.ker = ⊤ := by
  have : Covers [] l := fun r hr => Or.inl (h r hr)
  exact top_unique (by simpa only [ker_nil] using this.ker_le)

lemma len_of_nonpos {l : Rows p D} (h : ∀ r ∈ l, r.2 ≤ 0) : l.len = 0 := by
  rw [← RowAPI.len_nil (p := p) (D := D), len, len, ker_nil, ker_of_nonpos h]
lemma dir_nonneg (l k : Rows p D) (t : ℝ) : 0 ≤ l.dir k t := by
  rw [dir, sub_nonneg]
  exact RowAPI.len_anti (by rw [ker_append]; exact inf_le_right)

lemma dir_eq (l k : Rows p D) (t : ℝ) :
    l.dir k t = l.len - colength (l.ker ⊔ (k.shift t).ker) := by
  rw [dir, sub_eq_sub_iff_add_eq_add]
  exact RowAPI.len_append ..

lemma ker_prod {E : Type} [AddCommGroup E] (l : Rows p D) (k : Rows p E) :
    (l.prod k).ker =
      l.ker.comap (ambMap p (AddMonoidHom.fst D E)) ⊓
      k.ker.comap (ambMap p (AddMonoidHom.snd D E)) := by
  rw [prod,ker_append, RowAPI.ker_comp, RowAPI.ker_comp]

section
variable [Finite D] (hD : Primary p D)
include hD

lemma dir_of_depth_le (l k : Rows p D) {t : ℝ} (ht : ∀ r ∈ l, r.2 ≤ t) :
    l.dir k t = 0 := by
  rw [dir_eq, shift, ker_append, sup_eq_left.mpr
    (le_trans inf_le_right (RowAPI.ker_full_le hD l t ht)), len, sub_self]

lemma len_le_of_covers_shift (l k : Rows p D) {t : ℝ} (ht : 0 ≤ t)
    (h : Covers (l.shift t) k) :
    k.len ≤ l.len + weight p D * t := by
  rw [← RowAPI.len_shift hD _ ht]
  exact h.len_le

end

end Rows
end OAI.NumberTheory.BSD.RADCOM.Witt
