/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ProjectedProbe

/-! All the projected inner differences lie together in the small
ball of a single chart. The precision only depends on the covering
budget of the outer differences. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Finset Spectral Local Local.Paths Gap Gap.Small


variable {G : Type} [DecidableEq G] {L : Local G} {K K' : Budget} {A D Z F : Finset G}
  {g : G} {u U B J : ℕ}

theorem monitored_precision (K : Budget) :
    stretch K * scale K * ((testLength K : ℝ) / (time K)) ≤ 1 / 1000 / 10 := by
  let n := densityScale K (1 / 1000)
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.succ_pos _)
  have p := testLength_pos K
  have ne : 0 < (n : ℝ) := by linarith
  have cap : 10 * stretch K * scale K / (1 / 1000) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have b : (testLength K : ℝ) / (time K) = (n : ℝ)⁻¹ := by
    change (testLength K : ℝ) / ((↑(testLength K * n : ℕ)) : ℝ) = _
    rw [Nat.cast_mul]
    field_simp
  rw [b, ← div_eq_mul_inv]
  exact (div_le_iff₀ ne).mpr (by linarith)

theorem Buffered.monitor [Fintype (Window L D)] (h : L.Covered K A) (H : L.Covered K' D)
    (inc : L.power D 200 ⊆ L.power A 4) (hk : 1 ≤ K'.base)
    (P : Buffered L D Z F (param K')) (hg : g ∈ F) :
    Monitored L D K' g (extra K' * time K') := by
  have good (m : ℕ) (hm : m ≤ extra K' * time K') :
      ∃ y ∈ shifts L D K', L.Product (List.replicate m g) y ∧
        ∃ σ : Equiv.Perm (Window L D), Extends y σ ∧ Probe σ (8 * (cutoffD K':ℝ))⁻¹ := by
    obtain ⟨y, hy, prod, a, b⟩ := P.tests _ hg _ (hm.trans (time_bound K'))
    have e := pad H (Local.letter hy H) (by decide : 1 ≤ 12) (by decide)
    obtain ⟨σ, ext⟩ := extend_shift H e
    have q := boundary_probe h H inc e ext a b ((boundary_bound K' _).trans P.edge)
    have sm : (8 * (cutoffD K':ℝ))⁻¹ ≤ (272 * (unitCost K':ℝ))⁻¹ :=
      inv_anti₀ (by have := unit_pos K'; positivity)
        (by
          rw [cutoffD, Nat.cast_mul]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) (unitCost K')])
    exact ⟨y, probe_shift H hk ext (by positivity) sm q, prod, σ, ext, q⟩
  constructor
  · intro m _ le
    obtain ⟨y, hy, r, _⟩ := good m le
    exact ⟨y, hy, r⟩
  intro m le
  obtain ⟨y, _, r⟩ := good m le
  exact ⟨y, r⟩

theorem Buffered.regular (h : L.Covered K A) (H : L.Covered K' D)
    (inc : L.power D 200 ⊆ L.power A 4) (hk : 1 ≤ K'.base)
    (P : Buffered L D Z F (param K')) :
    ∃ R : Regular L D K', (F : Set G) ⊆ R.inner (1 / 1000 / 10) := by
  let : Fintype (Window L D) := (finite_window H).fintype
  obtain ⟨M, run⟩ := model_exists_monitored hk H
  let R := M.regular H
  have qeq : R.q = M.q := by
    unfold R Model.regular
    generalize stretch_spec K' = p
    rcases p with ⟨_, _, _⟩
    rfl
  refine ⟨R,?_⟩
  intro x hx
  have mon := P.monitor h H inc hk hx
  have a : R.q x ≤ (testLength K':ℝ) / (time K') := by rw [qeq]; exact run (time_pos K') mon
  have e : x ∈ L.power D 12 := by
    obtain ⟨z, hz, p⟩ := mon.1 1 le_rfl (Nat.mul_pos (extra_pos K') (time_pos K'))
    rw [← p.single L]
    exact pad H hz.1 (by decide) (by decide)
  have b := a.trans (time_small K').1
  refine ⟨⟨R.detect e (b.trans (by norm_num)), b⟩, (R.upper e).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left a (mul_nonneg (stretch_spec K').1.le
    (scale_pos K').le)).trans (monitored_precision K')

omit [DecidableEq G] in
theorem Scales.chart [Fintype (Window L A)] (C : Scales u B J U)
    (h : L.Covered K A) (lim : param K ≤ 2 ^ u) :
    ∃ (K' : Budget) (D F : Finset G) (R : Regular L D K'),
      L.Covered K' D ∧ L.power D 200 ⊆ L.power A 4 ∧
      (F : Set G) ⊆ R.inner (1 / 1000 / 10) ∧
      Fintype.card (Window L A) ≤ 2 ^ (B + U ^ 1650) * F.card := by
  classical
  obtain ⟨S, T, P⟩ := C.control h lim
  obtain ⟨i, n, W⟩ := P.band C
  let K' : Budget := ⟨↑(2 ^ B : ℕ), 1⟩
  have eq : param K' = 2 ^ B := by simp only [K', param, Nat.ceil_natCast, max_eq_right W.k2]
  have hk : 1 ≤ K'.base := by
    change (1 : ℝ) ≤ ↑(2 ^ B : ℕ)
    exact_mod_cast (by positivity : 0 < (2 : ℕ) ^ B)
  obtain ⟨D, Z, H, inc, m⟩ := W.shell P.volume eq
  obtain ⟨R, sub⟩ := m.regular h H inc hk
  exact ⟨K', D, points h T, R, H, inc, sub, P.density⟩

end BGT.Root
