/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Super
public import LeanPool.SolaUnique.Paper.Ratio.CvLocal

import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-! # Localprop: Caseb -/

public section

open MeasureTheory Topology

namespace PLaplace.Paper

private theorem finite_rep_of_super {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {m : Measure Q}
    (hd : ∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m E = 0)
    {v : (Fin n → ℝ) → ℝ} {u vt : (Fin n → ℝ) → EReal}
    (hvt : ∀ (k : ℝ) (hk : 0 < k) (f : (Fin n → ℝ) → ℝ),
      IsLocalQuasiContinuousRep Q p (fun x => trunc k hk (v x)) f →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
          (fun x => f x = (max ((-k : ℝ) : EReal) (min (k : EReal) (vt x))).toReal))
    (hfin : QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
      (fun x => vt x = u x ∧ vt x ≠ ⊤ ∧ vt x ≠ ⊥)) :
    (∀ᵐ x : Q ∂m, vt x ≠ ⊤ ∧ vt x ≠ ⊥) ∧
      IsLocalTruncationRep Q p v (fun x => (vt x).toReal) := by
  refine ⟨?_, ?_⟩
  · apply Capacity.ae_of_qe_of_diffuse hp _ Q.isOpen.measurableSet hd
    refine isPolar_mono (E := Subtype.val '' {x : Q | ¬ (vt x ≠ ⊤ ∧ vt x ≠ ⊥)}) ?_ hfin
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y.property, fun h => hy h.2⟩
  · intro k hk f hf
    have hc := hvt k hk f hf
    apply isPolar_mono _ (isPolar_union hp hfin hc)
    rintro x ⟨hx, hbad⟩
    by_cases h : vt x = u x ∧ vt x ≠ ⊤ ∧ vt x ≠ ⊥
    · right
      refine ⟨hx, fun he => hbad ?_⟩
      have hcoe := EReal.coe_toReal h.2.1 h.2.2
      change f x = (max ((-k : ℝ) : EReal) (min (k : EReal) (vt x))).toReal at he
      rw [← hcoe] at he
      have hmono : Monotone ((↑) : ℝ → EReal) := fun _ _ hle => EReal.coe_le_coe_iff.mpr hle
      simpa only [trunc, ← hmono.map_min, ← hmono.map_max, EReal.toReal_coe, min_comm k]
        using he.symm
    · exact Or.inl ⟨hx, h⟩

/-- `localprop#caseb`: in the diffuse alternative the capacitary
decomposition is `m = m_d`, `m_c = 0`, and both representatives are finite almost everywhere
for `m`. Their real-valued versions have the same truncation representatives. -/
theorem localprop.caseb {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b 2 (by omega) mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (v : Fin 2 → (Fin n → ℝ) → ℝ) (H : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hv : ∀ i, IsLocalFluxLimit Q p hp hpn (vSeq i) (v i) (H i)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.pos E = 0) →
    ∀ md mc : Measure Q, IsLocalCapacitaryDecomposition p m.pos md mc →
      m.neg = 0 ∧ m.pos = md ∧ mc = 0 ∧
      ∀ (i : Fin 2) (vt : (Fin n → ℝ) → EReal),
        (∀ (k : ℝ) (hk : 0 < k) (f : (Fin n → ℝ) → ℝ),
          IsLocalQuasiContinuousRep Q p (fun x => trunc k hk (v i x)) f →
            QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
              (fun x => f x = (max ((-k : ℝ) : EReal) (min (k : EReal) (vt x))).toReal)) →
        (∀ᵐ x : Q ∂m.pos, vt x ≠ ⊤ ∧ vt x ≠ ⊥) ∧
          IsLocalTruncationRep Q p (v i) (fun x => (vt x).toReal) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hd md mc hdec
  obtain ⟨heq, -, N, hNm, hNp, hNc⟩ := hdec
  have hc : mc = 0 := by
    have hle : mc ≤ m.pos := by rw [heq]; exact Measure.le_add_left le_rfl
    have hN0 : mc N = 0 := le_antisymm ((hle N).trans_eq (hd N hNm hNp)) bot_le
    rw [← Measure.measure_univ_eq_zero, ← Set.union_compl_self N,
      measure_union disjoint_compl_right hNm.compl, hN0, hNc, add_zero]
  have hs i := (lem_super Q p hp hpn b 2 (by omega) mSeq vSeq hL hnonneg m hm
    i (v i) (H i) (hv i)).2.2
  obtain ⟨_, _, _, hneg, _⟩ := hs 0
  refine ⟨hneg, by simpa [hc] using heq, hc, ?_⟩
  intro i vt hvt
  obtain ⟨u, _, _, _, _, _, hu, _⟩ := hs i
  exact finite_rep_of_super (by linarith) hd hvt (hu vt fun k hk f hf hfae => hvt k hk f ⟨hf, hfae⟩)

end PLaplace.Paper

end
