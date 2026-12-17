/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200MessageIO

/-! # Explicit fixed-pattern cold code at every sufficiently large original depth -/

@[expose] public section

namespace C200.Coding
open C200.Physical C200.Entropy.Pulse U3 Resource Resource.Binary InnerScan InnerBits
open Real Filter Finset
open scoped ENNReal Topology
noncomputable section

/-- Exact dimension and reliability statement for the *named* code on a
single original specimen. All design parameters are fixed before choosing a
depth; the only existential variables here are proofs of numerical conditions. -/
def ColdAt {R k : ℕ} (name : Fin R → ℕ → Box) (u T : Fin R → ℝ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (target ri ro c : ℝ) (M prec num den D : ℕ) : Prop :=
  let L := geom M D
  let n := D / L
  let b := D % L
  let d := n * L + b
  let w := ⌊ri * L⌋₊
  let m := ⌊ro * n⌋₊
  let z := (n - m) / 2
  let tab :=
    (coldMachine L k (2 ^ w) name (2 * (prec * L)) blank read num den d (weightAt L L)
        (weightAt L (L - 1))).1
  d = D ∧
    target * D ≤ (w : ℝ) * m ∧
      ∃ hw : 0 < w,
        ∃ space : n ≤ 2 ^ w,
          ∃ room : 2 ^ w ≤ tab.kept.card,
            ∀ msg : Fin m → Word w,
              (∑' x : Fin d → Fin R → ℤ,
                  if
                      decodeMsg hw space tab z
                          (exportCharge blank read (encodeMsg (b := b) hw space tab room msg)
                            x) ≠
                        msg then
                    thermalGrid R d u T x
                  else 0) ≤
                ee (-(D : ℝ)) + ee (-c * D)

/-- On the same raw specimen and the same original export tuple, each raw
binary coefficient message has exponentially small error from the stated,
executed cold Gaussian, inner, and outer routines at every large depth. -/
theorem cold_at_rate {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ j, 0 < T j) (name : Fin R → ℕ → Box)
    (valid : ∀ j p, (name j p).Valid (u j) (T j) ((1 / 2 : ℚ) ^ p)) {blank : Fin R}
    {read : Fin (k + 1) → Fin R} (num den : ℕ) (denp : 0 < den) {ri ro target τ : ℝ}
    (P : TypicalParams u T blank read ((num : ℝ) / den * Real.log 2)) (hi : 0 < ri)
    (ho : 0 < ro) (ho' : ro < 1) (below : target < ri * ro) (ht : 0 < τ)
    (gap : ri * Real.log 2 + (num : ℝ) / den * Real.log 2 + 2 * τ ≤ Real.log 2) :
    ∃ M prec : ℕ,
      0 < M ∧
        0 < prec ∧
          ∃ c : ℝ,
            0 < c ∧
              ∀ᶠ d : ℕ in atTop, ColdAt name u T blank read target ri ro c M prec num den d :=
  by
  classical
  let γ : ℝ := (1 - ro) / 2
  have hg : 0 < γ := by dsimp [γ]; linarith only [ho']
  obtain ⟨a, ha, L₀, d₀, Gc⟩ := cold_binary_code hT name num den denp P ht gap hg
  obtain ⟨prec, pp, cold⟩ := native_linear_cold_certificate u T hT τ name valid
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp cold
  obtain ⟨C, Cp, avail⟩ := eventual_budgets k P.n P.positive hi ho ho' ht below (max L₀ L₁) d₀
  refine ⟨C * P.n, prec, Nat.mul_pos Cp P.positive, pp, a * γ / 4, by positivity, ?_⟩
  filter_upwards [avail] with D H
  let t := bitWindow D * C
  let L := t * P.n
  let n := D / L
  let b := D % L
  let d := n * L + b
  let m := ⌊ro * n⌋₊
  let z := (n - m) / 2
  let w := ⌊ri * L⌋₊
  obtain ⟨eq, large, big, width, cnt, span, rad, wp, mp, f1, f2, rate⟩ := H
  change d = D at eq
  have Lbig : L₁ ≤ L := by exact_mod_cast (le_max_right L₀ (L₁ : ℝ)).trans large
  have big' : d₀ ≤ d := eq.symm ▸ big
  have width' : 8 * (k + 1 : ℕ) * Real.log ((d : ℝ) + 1) ≤ τ * L := eq.symm ▸ width
  have span' : (d : ℝ) ≤ 2 * (L : ℝ) * n := eq.symm ▸ span
  have go :=
    Gc t n b m z ((le_max_left ..).trans large) big' width' cnt span' rad w wp f1 f2
      (2 * (prec * L)) (hL₁ _ Lbig)
  let tab :=
    (coldMachine L k (2 ^ w) name (2 * (prec * L)) blank read num den d (weightAt L L)
        (weightAt L (L - 1))).1
  let := wordField wp
  obtain ⟨room, works⟩ := go
  unfold ColdAt
  rw [show geom (C * P.n) D = L from (Nat.mul_assoc ..).symm]
  refine ⟨eq, rate, wp, f1, room, ?_⟩
  intro msg
  have per := works (Resource.poly msg) (Resource.poly_degree mp msg)
  let enc := encodeMsg (b := b) wp f1 tab room msg
  have es :
    enc =
      placeBuf b
        (fun i : Fin n =>
          tab.centers[keptMap tab.kept room ((Resource.poly msg).eval (nodes f1 i))]) :=
    by
    unfold enc encodeMsg; congr 1; funext i
    exact
      congrArg (fun z : Word w => tab.centers[keptMap tab.kept room z])
        (congrArg Prod.fst (hornerMsg_spec m msg (nodes f1 i)))
  have result :
    (∑' x : Fin d → Fin R → ℤ,
        if decodeMsg wp f1 tab z (exportCharge blank read enc x) ≠ msg then
          thermalGrid R d u T x
        else 0) ≤
      ee (-(d : ℝ)) + ee (-(a * γ / 4) * d) :=
    by
    apply LE.le.trans _ per
    apply tsum_le_tsum
    intro x
    dsimp only
    by_cases ok : decodeMsg wp f1 tab z (exportCharge blank read enc x) = msg
    · simp only [ok, ne_self_iff_false, ite_false]; exact bot_le
    · rw [ite_eq_left ok]
      apply le_of_eq
      symm
      apply ite_eq_left
      intro p
      apply ok
      apply message_succeeds
      rwa [es]
  simpa only [eq] using result

end
end C200.Coding
