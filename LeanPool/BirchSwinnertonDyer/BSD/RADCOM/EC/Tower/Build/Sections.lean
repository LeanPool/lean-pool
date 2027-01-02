/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Build.Subst
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Bpf
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Build.Through
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Detect
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Rational
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Extend
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Const
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover.Consequences

/-!
# Evaluation tests for sections

Compatible points detect sections, and detect pairs with no common zeros.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open AG AG.Space

variable {E : Curve} {D : ℕ}

private lemma div_curve (E : Curve) (hD : 0 < D) (x : E.X KB (.self KB)) :
    ∃ y : E.X KB (.self KB), D • y = x := by
  obtain ⟨x,rfl⟩ := (E.project KB).surjective x
  obtain ⟨y,rfl⟩ := E.nsmul_surjective_algClosed KB hD.ne' x
  exact ⟨_, (map_nsmul (E.project KB) _ _).symm⟩

lemma ax_through (hD : 0 < D) (x : Ax E (.self KB)) :
    ∃ p : Compatible (Ax E), (p.get D hD).val = x := by
  refine compatible_through ?_ hD x
  intro n hn z
  choose y hy using fun i => div_curve _ hn (z i)
  exact ⟨y, funext hy⟩

lemma compatible_nonempty (E : Curve) : Nonempty (Compatible (Ax E)) :=
  (ax_through Nat.one_pos 0).nonempty

lemma emb_inj (hD : 0 < D) (L : Line (Ax E)) : Set.InjOn (emb D L) L.sects := by
  intro s hs t ht e
  apply UnaryAux.Detect.line (UnaryAux.detect_pi KB (fun i => (color i).curve E)) hs ht
  intro x
  obtain ⟨p,rfl⟩ := ax_through hD x
  have := congrFun e p
  rw [emb_apply hD, emb_apply hD, Framed.eval_apply, Framed.eval_apply] at this
  exact (div_left_inj₀ (Framed.basis_ne_zero _ _)).mp this

private lemma emb_ne (hD : 0 < D) (L : Line (Ax E)) (s : (Ax E).Fn) (p : Compatible (Ax E)) :
    emb D L s p ≠ 0 ↔ s (p.get D hD).val ≠ 0 := by
  rw [emb_apply hD, Framed.eval_apply, div_ne_zero_iff]
  exact and_iff_left (Framed.basis_ne_zero _ _)

lemma emb_bpf (hD : 0 < D) {L M : Line (Ax E)} {s t : (Ax E).Fn}
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    (∀ p, emb D L s p ≠ 0 ∨ emb D M t p ≠ 0) ↔ AG.Bpf s t := by
  rw [bpf_iff_point hs ht]
  simp only [emb_ne hD]
  constructor
  · intro h x
    obtain ⟨p,rfl⟩ := ax_through hD x
    exact fun e => (h p).resolve_left (not_not.mpr e)
  · intro h p
    exact or_iff_not_imp_left.mpr fun e => h _ (not_not.mp e)

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
