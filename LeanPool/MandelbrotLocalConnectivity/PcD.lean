/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PcC
public import LeanPool.MandelbrotLocalConnectivity.WrC
public import LeanPool.MandelbrotLocalConnectivity.PbTop
public import LeanPool.MandelbrotLocalConnectivity.TnOB

/-! # Empty interior of the filled Julia set, IV: infinitely renormalizable parameters

* `deep_of_infRen`: an infinitely renormalizable parameter (in the copies of infinitely many words
  of the constructed tuning data) is `Deep`: it is the root of none of its levels, since `1/4` is
  in no small copy;
* `no_interior_infRen`, `no_interior_ren`: so for infinitely renormalizable `c ∈ ∂M` the filled
  Julia set has no interior. -/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.Pc
open MLC.Tun (Po Co)

/-- the parameters of an infinite itinerary are `Deep` -/
theorem deep_of_itin {T : TuningData} {a a' : T.P → ℝ} (S : Tn.Sys T a a') (hT : Tun.DHT)
    {c : M} {l : ℕ → T.P} (hl : T.Itin c l) : Deep c := fun N =>
  by
  have : T.Quarter := ⟨fun i x => (Tn.co_card (S.po i) (S.mem i x)).2⟩
  obtain ⟨t, t', P, h, -⟩ := S.word hT (T.pre l N) (l N)
  have hp : T.pre l (N + 1) = T.pre l N ++ [l N] := by
    simp [TuningData.pre, List.range_succ]
  rw [← hp, ← Lit.lvl_eq] at P h
  refine
    ⟨_, t, t', _, (Nat.le_succ N).trans ((Wr.lvl_mono l).id_le _), P, ?_, fun e =>
      TuningData.Itin.ne_root T hl (N + 1) (Subtype.ext (e.trans h.root.symm))⟩
  rw [← h.img]; exact mem_image_of_mem _ (hl (N + 1))

theorem deep_of_infRen {c : M} (h : (Tn.TT Tn.dht).InfRen c) : Deep c := by
  obtain ⟨l, hl⟩ := h.exists_itin _
  exact deep_of_itin (Tn.sys Tn.dht) Tn.dht hl

/-- **The filled Julia set of an infinitely renormalizable `c ∈ ∂M` has no interior.** -/
theorem no_interior_infRen {c : M} (hc : (c : ℂ) ∈ frontier M)
    (h : (Tn.TT Tn.dht).InfRen c) : interior (Prim.fill c) = ∅ :=
  no_interior hc (deep_of_infRen h)

/-- the same in terms of the periods of renormalization; `L` is the field `ren` of `Bd.Out₀`
-/
theorem no_interior_ren (L : Lit.LitRen (Tn.TT Tn.dht)) {c : M} (hc : (c : ℂ) ∈ frontier M)
    (h : (renPeriods c).Infinite) : interior (Prim.fill c) = ∅ :=
  no_interior_infRen hc (Wr.infRen_of L h)

end MLC.Pc
