/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Join.Construction
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Join.PairSupply
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.Receive
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Recovery.Theorem
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Transport
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepKeep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Keep
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.API
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Map
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Scaled
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.TransportBook
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Keep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheoryProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.AssemblyProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.FieldProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.ReceiveProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.TransportProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Recovery.Provide
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Ink.Saturation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.CoordTheory.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.API.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Join.PairProof

/-! # Proof of the simultaneous construction -/

namespace OAI.NumberTheory.BSD.RADCOM.C04
open Join FA Lift OAI.NumberTheory.HeckeWeil AR Coh Filter

private lemma readyBay {p : Triple} {E : Curve} {t : Tariff E}
    {ι : Type} {U : Ultrafilter ι} {e : ι → Engine} {Λ : ι → ℝ} {W : Coh} [W.Coords]
    (h : Sourced p E t U e Λ)
    (r : ∀ A : ∀ i, (e i).stage.F,
      Receives W U (fun i => (e i).stage.arch (A i)) Λ) :
    ∃ B : Bay, B.Incoming p t ∧ B.Receives W := by
  obtain ⟨A, C,ε, hC, hε, height, L, R, _, _, a,δ, D, Z, d, pair, _, valid, got, hd, tr⟩ := h
  exact ⟨{ L := R, cost := _, good := tr.good, δ := _ },
    ⟨L, _, a, δ, pair, tr.cost, tr.sectors, D, Z, valid, got⟩,
    (r A).receiver C hC ε hε height d hd⟩

public instance construction :
    Construction where
  simultaneous s ne := by
    have hp : ∀ᶠ p in cofinite, ∀ E ∈ s, E.PGood p :=
      (eventually_all_finite s.finite_toSet).mpr (fun E _ => E.eventually_pgood)
    let P : GoodSet := ⟨{p | ∀ E ∈ s, E.PGood p}, hp⟩
    obtain ⟨D₀, t, valid, supply⟩ := PairSupply.supply
    obtain ⟨W, w, ready, r, hamper⟩ := Assembly.assemble (ι := ↥s) (↑·)
      (fun i => t i) (fun i => valid i) P (fun i p h => h i i.property) D₀ (by
        intro p
        obtain ⟨ι, U, _, e,Λ, ok, hK, hΛ, all⟩ := supply s ne p
        obtain ⟨X, x, hx, rec⟩ := Receive.receive U D₀ _ hK (fun i => (e i).stage)
          (fun i => (ok i).refined) (fun i => (ok i).productive) (fun i => (ok i).book)
          Λ (hΛ.mono fun i hi => zero_lt_one.trans_le hi)
        exact ⟨X, x, hx, fun i => readyBay (all i i.property) rec⟩)
    have := ready.dense
    have := ready.trimmed
    have := ready.scaled
    obtain ⟨V, v, vd, vt, m, F⟩ := SatTheory.exists_sat W
    obtain ⟨F⟩ := F
    have tc := Monster.torComplete V
    have sc := F.scaled
    obtain ⟨d, hd⟩ := CoordTheory.push_coords F
    let := d.coords
    have : F.Coords := hd
    let := W.C.restrictLinear ℚ KB
    let := V.C.restrictLinear ℚ KB
    refine ⟨P, V, d.coords, vd, vt, tc, sc, m, inferInstance, BookData.Keep.strong F ready.bookable,
      ⟨D₀, Sep.Keep.strong F ready.sep⟩, fun E hE => ?_⟩
    obtain ⟨H, h⟩ := hamper ⟨E, hE⟩
    obtain ⟨q, e, K, hK, f⟩ := Recovery.Theorem.recover h
    refine ⟨fun p hp => (hp E hE).1, K, q.map F, hK, fun a => ⟨(f a).map F, ?_⟩⟩
    change ((q.toWallRep.shift (-HMat.diagId a)).map (F.rf P)).Triangle a
    rw [e]
    exact (h a).triangle.map _

end OAI.NumberTheory.BSD.RADCOM.C04
