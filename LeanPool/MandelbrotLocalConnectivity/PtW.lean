/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlM
public import LeanPool.MandelbrotLocalConnectivity.RgH
public import LeanPool.MandelbrotLocalConnectivity.PtT

/-! # Bushes in the normal form: the bushes of `z² + c`

Package B6 of `notes-review/PartB-blueprint.md`: the hypotheses `Pl`, `Pl₁` for the bushes `Bsh c
p m i`, `p = n (N-1)`, `m = n N`, of a chain of satellite levels; the domain is `Om c 0 = {G <
1}`.

* `exists_fill`: the filled covers at the bushes, normalized with the cusp at `0` (from
  `Fl.fillExists`);
* `pl_bsh`, `pl₁_bsh`: the return map of a bush; the maps to the bush of `0`;
* `height_all`: all bushes of a level have at least the height of the bush of `0`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.CoverFacts MLC.Fl
open MLC.FinOrb (Gr Gr_nonneg)
open MLC.Delay (Om mem_Om isOpen_Om)
open MLC.Rg (Bsh lvl_facts mem_bsh mem_bsh' bsh_cont bsh_disj bsh_img bsh_zero bsh_mod
  lit_eq bsh_sub cusp_off chain_pred lit_meet image_mod)
open MLC.Tun (Kn)
open MLC.Nc (Chain)
open MLC.PBw (Lit)

noncomputable section
namespace MLC.Pt

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the cusp of the bush `i` -/
def cu (c : ℂ) (m : ℕ) (y : ℂ) (i : ℕ) : ℂ := (f c)^[i] ((f c)^[m - 1] y)

lemma cu_iter (m : ℕ) (y : ℂ) (i j : ℕ) : (f c)^[j] (cu c m y i) = cu c m y (i + j) := by
  rw [cu, cu, ← Function.iterate_add_apply, add_comm]

lemma om_pull (j : ℕ) (z : ℂ) (h : (f c)^[j] z ∈ Om c 0) : z ∈ Om c 0 := by
  rw [mem_Om, Gr_iter, neg_zero, Real.rpow_zero] at h
  rw [mem_Om, neg_zero, Real.rpow_zero]
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  nlinarith [Gr_nonneg c z]

section chain
variable (C : Chain c N n t t' ρ y)
include C

lemma p_pos : 0 < n (N - 1) := (lvl_facts C).1

lemma lit_iff {z : ℂ} : z ∈ Lit c (n N) ↔ ∃ i < n (N - 1), z ∈ Bsh c (n (N - 1)) (n N) i :=
  by rw [lit_eq C]; simp

lemma bsh_lit (i : ℕ) : Bsh c (n (N - 1)) (n N) i ⊆ Lit c (n N) := fun z hz =>
  (lit_iff C).2 ⟨i % n (N - 1), Nat.mod_lt _ (p_pos C), by rwa [bsh_mod]⟩

lemma bsh_c (i : ℕ) : Cont (Bsh c (n (N - 1)) (n N) i) :=
  let h := bsh_cont C i;
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

lemma lit_gr {z : ℂ} (hz : z ∈ Lit c (n N)) : Gr c z = 0 :=
  by
  obtain ⟨-, -, hm, ⟨K, T⟩, -⟩ := lvl_facts C
  obtain ⟨i, -, a, ha, rfl⟩ : ∃ i, i < n N ∧ z ∈ (f c)^[i] '' Kn c (n N) := by
    simpa [Lit] using hz
  rw [Gr_iter,
    ArmWire.Gr_zero_of_inv hm T.cpt (fun w hw => T.cyc ▸ mem_image_of_mem _ hw) a ha,
    mul_zero]

lemma lit_V : Lit c (n N) ⊆ Om c 0 := fun z hz => by rw [mem_Om, lit_gr C hz]; positivity

lemma bsh_iter (i j : ℕ) :
    (f c)^[j] '' Bsh c (n (N - 1)) (n N) i = Bsh c (n (N - 1)) (n N) (i + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ', image_comp, ih, bsh_img C, add_assoc]

omit C in
lemma bsh_congr {p m i j : ℕ} (h : i % p = j % p) : Bsh c p m i = Bsh c p m j := by
  rw [← bsh_mod, h, bsh_mod]

lemma bsh_mem {i j : ℕ} {z : ℂ} (hz : z ∈ Bsh c (n (N - 1)) (n N) i) :
    z ∈ Bsh c (n (N - 1)) (n N) j ↔ i % n (N - 1) = j % n (N - 1) :=
  ⟨fun h => by_contra fun hne => disjoint_left.1 (bsh_disj C hne) hz h, fun h =>
    bsh_congr h ▸ hz⟩

lemma zero_mem : (0 : ℂ) ∈ Bsh c (n (N - 1)) (n N) 0 := (bsh_zero C 0).2 (Nat.zero_mod _)
lemma zero_gr : Gr c 0 = 0 := lit_gr C (bsh_lit C 0 (zero_mem C))

lemma orb_mem (j : ℕ) : (f c)^[j] c ∈ Bsh c (n (N - 1)) (n N) (j + 1) :=
  by
  have h : (f c)^[j + 1] 0 ∈ Bsh c (n (N - 1)) (n N) (0 + (j + 1)) :=
    bsh_iter C 0 (j + 1) ▸ mem_image_of_mem _ (zero_mem C)
  rwa [Function.iterate_succ_apply, zero_add, show f c 0 = c by simp [f]] at h

lemma lit_inv (j : ℕ) {z : ℂ} (hz : z ∈ Lit c (n N)) : (f c)^[j] z ∈ Lit c (n N) := by
  obtain ⟨i, -, h⟩ := (lit_iff C).1 hz
  exact bsh_lit C (i + j) (bsh_iter C i j ▸ mem_image_of_mem _ h)

lemma cu_mem (i : ℕ) : cu c (n N) (y N) i ∈ Bsh c (n (N - 1)) (n N) i :=
  (mem_bsh' C).2 ⟨i, rfl, mem_image_of_mem _ (lvl_facts C).2.2.2.2.1⟩

lemma cu_eq {i j : ℕ} (h : i % n (N - 1) = j % n (N - 1)) :
    cu c (n N) (y N) i = cu c (n N) (y N) j :=
  ((lvl_facts C).2.2.2.2.2.2 i j).2 h

lemma lit_cpt : IsCompact (Lit c (n N)) := by
  rw [lit_eq C]
  exact (Finset.range _).isCompact_biUnion fun i _ => (bsh_c C i).cpt

lemma lit_sdiff (i : ℕ) : IsClosed (Lit c (n N) \ Bsh c (n (N - 1)) (n N) i) :=
  by
  have e :
    Lit c (n N) \ Bsh c (n (N - 1)) (n N) i =
      ⋃ j ∈ (Finset.range (n (N - 1))).filter fun j => j ≠ i % n (N - 1),
        Bsh c (n (N - 1)) (n N) j :=
    by
    ext z
    simp only [Set.mem_sdiff, lit_iff C, mem_iUnion, Finset.mem_filter, Finset.mem_range,
      exists_prop]
    constructor
    · rintro ⟨⟨j, hj, h⟩, h'⟩;
      exact ⟨j, ⟨hj, fun e => h' ((bsh_mem C h).2 (by rw [e, Nat.mod_mod]))⟩, h⟩
    · rintro ⟨j, ⟨hj, hne⟩, h⟩;
      exact ⟨⟨j, hj, h⟩, fun h' => hne (by rw [← (bsh_mem C h).1 h', Nat.mod_eq_of_lt hj])⟩
  rw [e];
  exact ((Finset.finite_toSet _).isClosed_biUnion fun j _ => (bsh_c C j).cpt.isClosed)

/-- the annular covers at the bushes -/
lemma exists_cover (i : ℕ) :
    ∃ h P,
      Height.AnnularCover (Om c 0) (Lit c (n N)) (Bsh c (n (N - 1)) (n N) i) h P ∧
        AC (Bsh c (n (N - 1)) (n N) i) (Om c 0 \ Lit c (n N)) P h :=
  by
  have h0 := zero_gr C
  have hu : ⋃ j : Fin (n (N - 1)), Bsh c (n (N - 1)) (n N) j = Lit c (n N) := by
    ext z; rw [lit_iff C, mem_iUnion];
    exact ⟨fun ⟨j, h⟩ => ⟨j, j.isLt, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩
  have :=
    Pw.exists_annular_family (isOpen_Om c 0)
      ⟨⟨0, lit_V C (bsh_lit C 0 (zero_mem C))⟩, Om_conn h0 0⟩ (Om_bdd c 0) (K :=
      fun j : Fin (n (N - 1)) => Bsh c (n (N - 1)) (n N) j) (fun j => (bsh_c C j).cpt)
      (fun j => (bsh_c C j).conn) (fun j => (bsh_c C j).full) (fun j => (bsh_c C j).ntr)
      (fun i j hij =>
        bsh_disj C (by
            rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
            exact fun e => hij (Fin.ext e)))
      (fun j => (bsh_lit C j).trans (lit_V C)) ⟨i % n (N - 1), Nat.mod_lt _ (p_pos C)⟩
  rwa [hu, bsh_mod] at this

/-- **the filled covers at the bushes**, with the cusp at `0` -/
theorem exists_fill (i : ℕ) :
    ∃ h P K σ E,
      Filled (Om c 0) (Lit c (n N)) (Bsh c (n (N - 1)) (n N) i) h P (ball 0 1) K σ E ∧
        (0 : ℂ) ∈ K ∧ σ 0 = cu c (n N) (y N) i :=
  by
  obtain ⟨h, P, A, B⟩ := exists_cover C i
  have h0 := zero_gr C
  have cB := bsh_c C i
  obtain ⟨D, K', σ, E, F⟩ :=
    fillExists _ _ _ h P (isOpen_Om c 0)
      ⟨⟨0, lit_V C (bsh_lit C 0 (zero_mem C))⟩, Om_conn h0 0⟩ (Om_bdd c 0) (lit_cpt C)
      (lit_V C) (bsh_lit C i) cB.cpt cB.conn cB.full cB.ntr (lit_sdiff C i) A B
  obtain ⟨K₁, σ₁, E₁, F₁, h1, h2⟩ := norm_filled F (cu_mem C i)
  exact ⟨h, P, K₁, σ₁, E₁, F₁, h1, h2⟩

lemma bsh_pre {i j k : ℕ} (hk : (i + j) % n (N - 1) = k % n (N - 1)) {z : ℂ}
    (hz : z ∈ Lit c (n N)) (h : (f c)^[j] z ∈ Bsh c (n (N - 1)) (n N) k) :
    z ∈ Bsh c (n (N - 1)) (n N) i :=
  by
  obtain ⟨l, -, hl⟩ := (lit_iff C).1 hz
  have h1 : (f c)^[j] z ∈ Bsh c (n (N - 1)) (n N) (l + j) :=
    bsh_iter C l j ▸ mem_image_of_mem _ hl
  have h2 := (bsh_mem C h1).1 h
  exact (bsh_mem C hl).2 (Nat.ModEq.add_right_cancel' j (h2.trans hk.symm))

/-- **the return map of a bush** -/
theorem pl_bsh {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n (N - 1)) :
    Pl c (Om c 0) (Lit c (n N)) (Bsh c (n (N - 1)) (n N) i) (Bsh c (n (N - 1)) (n N) i)
      (n (N - 1)) (i - 1)
    where
  bdd := Om_bdd c 0
  pull := om_pull _
  inv := fun z hz => lit_inv C _ hz
  pre := fun z hz h => bsh_pre C (by simp) hz h
  maps := fun z hz => by
    have := mem_image_of_mem (f c)^[n (N - 1)] hz
    rwa [bsh_iter C, bsh_congr (Nat.add_mod_right i _)] at this
  orb := fun j _ => bsh_lit C _ (orb_mem C j)
  lt := by omega
  crit := by have := orb_mem C (i - 1); rwa [Nat.sub_add_cancel h1] at this
  only := fun j hj h => by
    have h2 := (bsh_mem C (orb_mem C j)).1 h
    rcases Nat.lt_or_ge (j + 1) (n (N - 1)) with h3 | h3
    · rcases hi.lt_or_eq with h4 | h4
      · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h2; omega
      · rw [h4, Nat.mod_self, Nat.mod_eq_of_lt h3] at h2; omega
    · have h5 : j + 1 = n (N - 1) := by omega
      rw [h5, Nat.mod_self] at h2
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2.symm); omega
  mem :=
    by
    rw [bsh_iter C, show i + (n (N - 1) - (i - 1)) = 1 + n (N - 1) by omega,
      bsh_congr (Nat.add_mod_right 1 _)]
    exact orb_mem C 0

lemma bsh_nhd (i : ℕ) : IsOpen (Bsh c (n (N - 1)) (n N) i ∪ Om c 0 \ Lit c (n N)) :=
  by
  have e :
    Bsh c (n (N - 1)) (n N) i ∪ Om c 0 \ Lit c (n N) =
      Om c 0 \ (Lit c (n N) \ Bsh c (n (N - 1)) (n N) i) :=
    by
    ext z; constructor
    · rintro (h | h)
      · exact ⟨lit_V C (bsh_lit C i h), fun h' => h'.2 h⟩
      · exact ⟨h.1, fun h' => h.2 h'.1⟩
    · rintro ⟨h1, h2⟩
      by_cases h : z ∈ Bsh c (n (N - 1)) (n N) i
      · exact .inl h
      · exact .inr ⟨h1, fun h' => h2 ⟨h', h⟩⟩
  rw [e]; exact (isOpen_Om c 0).sdiff (lit_sdiff C i)

lemma bsh_off (i : ℕ) : Disjoint (Bsh c (n (N - 1)) (n N) i) (Om c 0 \ Lit c (n N)) :=
  disjoint_left.2 fun _ h h' => h'.2 (bsh_lit C i h)

/-- the height does not depend on the cover -/
lemma height_uniq {i j : ℕ} (hij : i % n (N - 1) = j % n (N - 1)) {P P' : ℂ → ℂ} {h h' : ℝ}
    (A : AC (Bsh c (n (N - 1)) (n N) i) (Om c 0 \ Lit c (n N)) P h)
    (B : AC (Bsh c (n (N - 1)) (n N) j) (Om c 0 \ Lit c (n N)) P' h') : h ≤ h' :=
  by
  rw [bsh_congr hij] at A
  exact
    ac_mono (bsh_c C j) A B Subset.rfl (bsh_off C j) (bsh_off C j) (bsh_nhd C j)
      (bsh_nhd C j)

end chain

end MLC.Pt
