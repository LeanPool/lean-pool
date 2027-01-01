/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Expedition
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Bank
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Produce
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Execute
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Stationary

/-! # The bank -/

namespace OAI.NumberTheory.EllipticRank.IPC.Expedition

open _root_.OAI.NumberTheory.EllipticRank.Inv LEX

/-- Any ready expedition sustains an inventory wallet bank, with extra realization.
In particular `Wallet.Sound.honors`: tables agreeing with wallet quotes
have `Expedition.Quote` (actual LEX realizations as specified there),
under its conditions. -/
public theorem Ready.bank {E : Env} {P : Palette} {D : Expedition E P} (R : D.Ready) :
    Nonempty (P.Bank D.extra) := by
  exact ⟨{
    good := D.GoodWallet
    start := R.start
    sound := by
      rintro _ ⟨_,g,rfl⟩
      exact g.sound R
    peel := by
      rintro _ ⟨_,g,rfl⟩ A B h
      obtain ⟨_,v,p,q⟩ := g.peel R A B h
      exact ⟨_,v.wallet_good,p.toMove,q⟩
    produce := by
      rintro _ ⟨_,g,rfl⟩ _ _ a img n hn size nh h
      obtain ⟨_,_,v,p⟩ := g.produce R a img n hn size nh h
      exact ⟨_,_,v.wallet_good,p⟩
    execute := by
      rintro _ ⟨_,g,rfl⟩ _ _ a b k i size h
      obtain ⟨_,_,_,v,u,e⟩ := g.execute R a b k i size h
      exact ⟨_,_,_,v.wallet_good,u.wallet_good,e⟩
  }⟩

end OAI.NumberTheory.EllipticRank.IPC.Expedition
