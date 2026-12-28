/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZH

/-! # The coordinates of the bushes for two parameters with the same small copies

For `Re.Deliver` (MLC/ReB.lean): two parameters in the same small copies have chains with the same
periods, angles and roots (`exists_chain_two`), so `Fam` (`fam_two`), and
`Side₀` with the same constants `s, l, R, δ₀` (`side₀_two`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co Kn)
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.Annul (Ext)

noncomputable section
namespace MLC.Pt

local notation "𝕋" => Tn.TT Tn.dht

/-- the proof is that of `Rg.exists_chain` -/
theorem exists_chain_two {c c' : M} (hi : (renPeriods c).Infinite) (hs : Wr.SatFrom 0 c)
    (hc : Wr.SameCopies c c') :
    ∃ (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ),
      StrictMono n ∧
        renPeriods c = range (fun k => n (k + 1)) ∧
          (∀ N, 1 ≤ N → Chain c N n t t' ρ y) ∧ ∀ N, 1 ≤ N → Chain c' N n t t' ρ y' :=
  by
  have S := Tn.sys Tn.dht
  have L := Ck.out.ren
  obtain ⟨l, hl⟩ := (Wr.infRen_of L hi).exists_itin
  have hl' := (Wr.sameCopies_iff S Tn.dht L hl).1 hc
  have hQ : (𝕋).Quarter := ⟨fun i x => (Tn.co_card (S.po i) (S.mem i x)).2⟩
  have hs' := Rg.same_satFrom hi hc hs
  have h :
    ∀ k,
      ∃ t t' r,
        Po ((𝕋).lvlPeriod l (k + 1)) t t' r ∧
          ∀ x : M,
            (𝕋).Itin x l →
              (x : ℂ) ∈ Co ((𝕋).lvlPeriod l (k + 1)) t t' r ∧
                (x : ℂ) ≠ r ∧ ∃ y, Ld (Rb x) t y ∧ Ld (Rb x) t' y :=
    fun k => by
    obtain ⟨t, t', P, T, -⟩ := S.word Tn.dht ((𝕋).pre l k) (l k)
    have hp : (𝕋).pre l (k + 1) = (𝕋).pre l k ++ [l k] := by
      simp [TuningData.pre, List.range_succ]
    rw [← hp, ← Lit.lvl_eq] at P T
    refine ⟨t, t', _, P, fun x hx => ?_⟩
    have h1 : (x : ℂ) ∈ Co ((𝕋).lvlPeriod l (k + 1)) t t' ((𝕋).root ((𝕋).pre l (k + 1))) :=
      by rw [← T.img]; exact mem_image_of_mem _ (hx (k + 1))
    have h2 : (x : ℂ) ≠ (𝕋).root ((𝕋).pre l (k + 1)) := fun e =>
      TuningData.Itin.ne_root (𝕋) hx (k + 1) (Subtype.ext (e.trans T.root.symm))
    obtain ⟨y, y', α, U', W, e, β, Z⟩ := Tn.exists_zero P h1 h2
    obtain ⟨U, D⟩ := Z.D
    exact ⟨h1, h2, y, D.crit.land, D.crit.land'⟩
  choose t t' ρ h1 h2 using h
  have hmono := Wr.lvl_mono l
  have key :
    ∀ x : M,
      (𝕋).Itin x l →
        Wr.SatFrom 0 x →
          ∃ y : ℕ → ℂ,
            ∀ N,
              1 ≤ N →
                Chain x N ((𝕋).lvlPeriod l) (fun k => t (k - 1)) (fun k => t' (k - 1))
                  (fun k => ρ (k - 1)) y :=
    fun x hx hsx => by
    choose y h3 using fun k => (h2 k x hx).2.2
    refine
      ⟨fun k => y (k - 1), fun N hN =>
        ⟨hN, by simp [TuningData.lvlPeriod], fun k _ => ⟨hmono (Nat.lt_succ_self k), ?_⟩,
          fun k _ => h1 k, fun k _ => ⟨(h2 k x hx).1, (h2 k x hx).2.1⟩, fun k _ =>
          hsx _ _ _ _ (Nat.zero_le _) (h1 k) (h2 k x hx).1, fun k _ => h3 k,
          fun k _ m s s' u a1 a2 P hc => ?_⟩⟩
    · rw [(𝕋).lvlPeriod_succ]; exact Dvd.intro _ rfl
    · obtain ⟨j, rfl, -, -⟩ := Wr.level_of S Tn.dht L hx P hc
      have b1 := hmono.lt_iff_lt.1 a1
      have b2 := hmono.lt_iff_lt.1 a2
      omega
  obtain ⟨y, hy⟩ := key c hl hs
  obtain ⟨y', hy'⟩ := key c' hl' hs'
  exact ⟨_, _, _, _, y, y', hmono, Ck.periods_eq hl, hy, hy'⟩

/-- **the bushes of two parameters**, with the hypotheses of `Re.Deliver` -/
theorem fam_two {c c' : M} {b : ℕ} (hs : Wr.SatFrom 0 c)
    (hF : TuningData.FeigType (renPeriods c) b) (hc : Wr.SameCopies c c') (hW : PBw.BddW c)
    (hW' : PBw.BddW c') :
    ∃ (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ) (K K' : ℝ),
      n 0 = 1 ∧
        StrictMono n ∧
          (∀ k, n k ∣ n (k + 1)) ∧
            (∀ k, n (k + 1) ≤ b * n k) ∧
              renPeriods c = range (fun k => n (k + 1)) ∧
                Fam K b c n t t' ρ y ∧ Fam K' b c' n t t' ρ y' :=
  by
  have hi := Ck.infinite_of hF
  obtain ⟨n, t, t', ρ, y, y', h1, h2, h3, h3'⟩ := exists_chain_two hi hs hc
  have hb : ∀ k, n (k + 1) ≤ b * n k := fun k =>
    by
    have hk : n k ∈ insert 1 (renPeriods c) :=
      by
      rcases k with _ | k
      · exact Or.inl (h3 1 le_rfl).zero
      · exact Or.inr (h2 ▸ ⟨k, rfl⟩)
    obtain ⟨m', a1, a2, a3⟩ := hF _ hk
    rw [h2] at a1
    obtain ⟨j, rfl⟩ := a1
    exact (h1.monotone (Nat.succ_le_of_lt (h1.lt_iff_lt.1 a2))).trans a3
  have key :
    ∀ x : M,
      PBw.BddW x →
        renPeriods x = renPeriods c →
          ∀ y : ℕ → ℂ, (∀ N, 1 ≤ N → Chain x N n t t' ρ y) → ∃ K, Fam K b x n t t' ρ y :=
    fun x ⟨K, hK⟩ hx y hy =>
    by
    have hK' : PBw.WidLe x (max K 1) := fun p hp => by
      obtain ⟨w, h5, h6⟩ := hK p hp
      exact ⟨w, h5.trans (le_max_left _ _), h6⟩
    exact
      fam_of (x : ℂ) n b (K := max K 1) (by positivity)
        (wb_of hK' fun k => (hx.trans h2) ▸ mem_range_self k) hb t t' ρ y hy
  obtain ⟨K, F⟩ := key c hW rfl y h3
  obtain ⟨K', F'⟩ := key c' hW' (Rg.same_periods hi hc) y' h3'
  exact ⟨n, t, t', ρ, y, y', K, K', (h3 1 le_rfl).zero, h1, F.dvd, hb, h2, F, F'⟩

/-- the exterior maps exist, and can be rotated -/
theorem Fam.exists_ext {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (F : Fam K b c n t t' ρ y) :
    ∃ φ Θ : ℕ → ℕ → ℂ → ℂ, ∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i) :=
  by
  choose φ Θ h using fun N i =>
    hER _ (F.cont N i).cpt (F.cont N i).conn (F.cont N i).full (F.cont N i).ntr
  exact ⟨φ, Θ, h⟩

end MLC.Pt
