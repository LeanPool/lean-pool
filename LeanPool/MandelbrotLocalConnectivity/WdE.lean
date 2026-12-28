/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdD

/-!
# (AL) (i): `K/2 ≤ W_i(𝕍) ≤ 2K`

`notes-review/AL-proof.md`, hypotheses (i) and (iii) of (AL); `DL-depth.md`, Lemma 2; `Chain.md`,
J3. For a chain of satellite levels `n 0 = 1 < n 1 < …` (`P_k = n k`) the bushes of level `k` are
`Rg.Bsh c (n k) (n (k + 1)) i`, `i` mod `n k`; their union is `𝔅^k = PBw.Lit c (n (k + 1))`, and
`PBw.Bu c (n (k + 1))` is the one that contains `0`. `V = {G_c < 1}`; `w_k` is the width `1 / h`
of the annular cover
of `V ∖ 𝔅^k` at the bush of `0`. `𝕍 = D` is the annular cover of `V ∖ 𝔅^j` at a bush `B` of level
`j`, with `B` filled in (`Fl.Filled`), and `W_i(𝕍)` is the width of the annular cover of `𝕍 ∖ 𝔅^l`
at `C_i ⊆ B`, `j < l`.

* `Cyc.width_filled`: `w_l / 2 ≤ W_i(𝕍) ≤ w_l + W(𝕍 ∖ B)` for a cycle of islands.
* `al_i`: **if `w_j ≤ K = w_l`, then `K / 2 ≤ W_i(𝕍) ≤ 2 K` for all `i`, and `W(𝕍 ∖ B) ≤ K`.**
* `al_i_ex`: all the covers in `al_i` exist, for each chain (`Fl.fillExists`). Chains exist:
  `Rg.exists_chain`; `al_i_model` is the case of period doubling, without hypotheses.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Wd
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts
open MLC.Pt (Cont)
open MLC.FinOrb (Gr)
open MLC.Rg

/-! ## 1. A cycle of islands in a filled cover -/

/-- the height of a filled cover is the height of the annular cover -/
lemma filled_height {V 𝔅 B : Set ℂ} {g g' : ℝ} {Q Q' : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}
    (F : Fl.Filled V 𝔅 B g Q D K' ρ E) (A : Height.AnnularCover V 𝔅 B g' Q') : g' ≤ g :=
  by
  obtain ⟨hm, -⟩ := A.cover
  obtain ⟨J, b, hb, -⟩ :=
    lift_near (ac_img A) F.ac (disjoint_left.2 fun x hx hx' => hx'.2 (F.k_sub hx)) (g := id)
      differentiableOn_id (by rintro _ ⟨z, hz, rfl⟩; exact hm hz) isOpen_univ
      (subset_univ _) (injOn_id _) differentiableOn_id (fun z _ => by simp) (image_id _)
  exact Height.le_of_hol A.pos hb.hol

/-- **[Dep, Lemma 2]: `w_n / 2 ≤ W_i(𝕍) ≤ w_n + W(𝕍 ∖ L)`** -/
theorem Cyc.width_filled {c : ℂ} {V : Set ℂ} {p : ℕ} [NeZero p] {B : ZMod p → Set ℂ}
    (H : Cyc c V B) {𝔅 L : Set ℂ} {g : ℝ} {Q : ℂ → ℂ} {D L' : Set ℂ} {ρ E : ℂ → ℂ}
    (F : Fl.Filled V 𝔅 L g Q D L' ρ E) (hB : ⋃ i, B i ⊆ 𝔅) {i : ZMod p} (hi : B i ⊆ L)
    {h₀ h : ℝ} {P₀ P : ℂ → ℂ} (A₀ : Height.AnnularCover V (⋃ i, B i) (B 0) h₀ P₀)
    (A : Height.AnnularCover D (L' ∩ ρ ⁻¹' ⋃ i, B i) (L' ∩ ρ ⁻¹' B i) h P) :
    1 / h₀ / 2 ≤ 1 / h ∧ 1 / h ≤ 1 / h₀ + 1 / g :=
  by
  obtain ⟨h₂, P₂, C⟩ := H.covers i
  refine ⟨H.width_level_filled F hB hi A₀ A, ?_⟩
  have h1 :=
    widthUp F hB (subset_inter (subset_iUnion B i) hi)
      (isCompact_iUnion fun i => (H.cont i).cpt).isClosed (H.cont i) A C
  linarith [(H.width_level A₀ C).2]

/-! ## 2. Two levels of a chain -/

section
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the first levels of a chain are a chain -/
lemma chain_le (C : Nc.Chain c N n t t' ρ y) {M : ℕ} (h1 : 1 ≤ M) (h2 : M ≤ N) :
    Nc.Chain c M n t t' ρ y :=
  ⟨h1, C.zero, fun k hk => C.lt k (by omega), fun k hk => C.po k (by omega), fun k hk =>
    C.mem k (by omega), fun k hk => C.sat k (by omega), fun k hk => C.land k (by omega),
    fun k hk => C.next k (by omega)⟩

lemma chain_dvd (C : Nc.Chain c N n t t' ρ y) {j l : ℕ} (h1 : j ≤ l) (h2 : l ≤ N) : n j ∣ n l := by
  induction l, h1 using Nat.le_induction with
  | base => exact dvd_rfl
  | succ l hl ih => exact (ih (by omega)).trans (C.lt l (by omega)).2

/-- a bush of level `l` lies in the bush of level `j ≤ l` with the same index -/
lemma bsh_nest (C : Nc.Chain c N n t t' ρ y) {j l : ℕ} (h1 : j ≤ l) (h2 : l < N) (i : ℕ) :
    Bsh c (n l) (n (l + 1)) i ⊆ Bsh c (n j) (n (j + 1)) i := by
  induction l, h1 using Nat.le_induction with
  | base => exact Subset.rfl
  | succ l hl ih =>
    refine Subset.trans ?_ (ih (by omega))
    have h3 := bsh_sub (chain_le C (M := l + 1 + 1) (by omega) (by omega)) (by omega) i
    rw [show l + 1 + 1 - 1 = l + 1 from rfl] at h3
    have h0 : 0 < n (l + 1) := (Nat.zero_le _).trans_lt (C.lt l (by omega)).1
    exact fun z hz =>
      mem_bsh.2 ⟨_, ⟨Nat.mod_lt _ h0, Nat.mod_mod_of_dvd _ (C.lt l (by omega)).2⟩, h3 hz⟩

lemma lit_nest (C : Nc.Chain c N n t t' ρ y) {j l : ℕ} (h1 : j ≤ l) (h2 : l < N) :
    PBw.Lit c (n (l + 1)) ⊆ PBw.Lit c (n (j + 1)) :=
  by
  have e : ∀ {m k : ℕ}, Bsh c m (n (j + 1)) k ⊆ PBw.Lit c (n (j + 1)) := fun {m k} z hz =>
    by
    obtain ⟨a, ⟨ha, -⟩, hz⟩ := mem_bsh.1 hz
    simp only [PBw.Lit, mem_iUnion, exists_prop, Finset.mem_range]; exact ⟨a, ha, hz⟩
  have h3 := lit_eq (chain_le C (M := l + 1) (by omega) (by omega))
  rw [Nat.add_sub_cancel] at h3
  rw [h3]
  exact iUnion₂_subset fun i _ => (bsh_nest C h1 h2 i).trans e

/-- level `l` of a chain, as a cycle of islands -/
lemma level_cyc (C : Nc.Chain c N n t t' ρ y) {l : ℕ} (hl : l < N) [NeZero (n l)] :
    Cyc c {z | Gr c z < 1} (fun i : ZMod (n l) => Bsh c (n l) (n (l + 1)) i.val) ∧
      PBw.Lit c (n (l + 1)) = ⋃ i : ZMod (n l), Bsh c (n l) (n (l + 1)) i.val ∧
        PBw.Bu c (n (l + 1)) = Bsh c (n l) (n (l + 1)) 0 :=
  by
  have C' := chain_le C (M := l + 1) (by omega) (by omega)
  have : NeZero (n (l + 1 - 1)) := ‹NeZero (n l)›
  refine ⟨cyc_bush C', ?_, bu_eq C'⟩
  have h3 := lit_eq C'
  rw [Nat.add_sub_cancel] at h3
  rw [h3]; ext z; simp only [mem_iUnion, Finset.mem_range, exists_prop]
  exact
    ⟨fun ⟨k, hk, hz⟩ => ⟨(k : ZMod _), by rwa [ZMod.val_natCast, bsh_mod]⟩, fun ⟨k, hz⟩ =>
      ⟨k.val, ZMod.val_lt k, hz⟩⟩

lemma chain_pos (C : Nc.Chain c N n t t' ρ y) {l : ℕ} (hl : l < N) : NeZero (n l) := by
  refine ⟨fun h0 => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | h
  · rw [C.zero] at h0; exact one_ne_zero h0
  · have := (C.lt (l - 1) (by omega)).1; rw [Nat.sub_add_cancel h] at this; omega

/--
**`w_l / 2 ≤ W_i(𝕍) ≤ w_l + w_j` and `W(𝕍 ∖ B) ≤ w_j`** ([Dep, Lemma 2]) for the bushes `B = Bsh …
b` of level `j` and `C_i = Bsh … i ⊆ B` (`i ≡ b` mod `n j`) of level `l > j`
-/
theorem width_chain (C : Nc.Chain c N n t t' ρ y) {j l : ℕ} (hjl : j < l) (hl : l < N)
    {b i : ℕ} (hib : i % n j = b % n j) {w_l w_j g h : ℝ} {P₀ Q₀ Q P : ℂ → ℂ} {D B' : Set ℂ}
    {r E : ℂ → ℂ}
    (A₀ :
      Height.AnnularCover {z | Gr c z < 1} (PBw.Lit c (n (l + 1))) (PBw.Bu c (n (l + 1)))
        (1 / w_l) P₀)
    (B₀ :
      Height.AnnularCover {z | Gr c z < 1} (PBw.Lit c (n (j + 1))) (PBw.Bu c (n (j + 1)))
        (1 / w_j) Q₀)
    (F :
      Fl.Filled {z | Gr c z < 1} (PBw.Lit c (n (j + 1))) (Bsh c (n j) (n (j + 1)) b) g Q D
        B' r E)
    (A :
      Height.AnnularCover D (B' ∩ r ⁻¹' PBw.Lit c (n (l + 1)))
        (B' ∩ r ⁻¹' Bsh c (n l) (n (l + 1)) i) h P) :
    w_l / 2 ≤ 1 / h ∧ 1 / h ≤ w_l + w_j ∧ 1 / g ≤ w_j :=
  by
  have := chain_pos C hl
  have := chain_pos C (hjl.trans hl)
  obtain ⟨H, e1, e2⟩ := level_cyc C hl
  have hsub : Bsh c (n l) (n (l + 1)) i ⊆ Bsh c (n j) (n (j + 1)) b :=
    by
    have h1 := bsh_nest C hjl.le hl i
    rwa [← bsh_mod c (n j) _ i, hib, bsh_mod] at h1
  have hL := lit_nest C hjl.le hl
  have hv : ((i : ZMod (n l))).val = i % n l := ZMod.val_natCast _ _
  rw [e1] at A hL
  rw [e1, e2] at A₀
  have h1 :=
    H.width_filled F hL (i := ((i : ℕ) : ZMod (n l))) (by rw [hv, bsh_mod]; exact hsub)
      (by rwa [ZMod.val_zero]) (by rwa [hv, bsh_mod])
  have h2 : 1 / g ≤ w_j :=
    by
    obtain ⟨H', e3, e4⟩ := level_cyc C (hjl.trans hl)
    obtain ⟨g', Q', G⟩ := H'.covers ((b : ℕ) : ZMod (n j))
    have h3 := (H'.width_level (by rw [ZMod.val_zero, ← e3, ← e4]; exact B₀) G).2
    rw [ZMod.val_natCast, bsh_mod, ← e3] at G
    have h4 := one_div_le_one_div_of_le G.pos (filled_height F G)
    rw [one_div_one_div] at h3
    linarith
  rw [one_div_one_div] at h1
  exact ⟨h1.1, by linarith [h1.2], h2⟩

/--
**(AL) (i) and (iii).** `K = w_l`, and the width `w_j` of the coarser level is `≤ K`. Then for
every bush `B` of level `j` and all bushes `C_i ⊆ B` of level `l`: `K / 2 ≤ W_i(𝕍) ≤ 2 K`; and
`W(𝕍 ∖ B) ≤ K`.
-/
theorem al_i (C : Nc.Chain c N n t t' ρ y) {j l : ℕ} (hjl : j < l) (hl : l < N) {b : ℕ}
    {K w_j g : ℝ} {P₀ Q₀ Q : ℂ → ℂ} {D B' : Set ℂ} {r E : ℂ → ℂ}
    (A₀ :
      Height.AnnularCover {z | Gr c z < 1} (PBw.Lit c (n (l + 1))) (PBw.Bu c (n (l + 1)))
        (1 / K) P₀)
    (B₀ :
      Height.AnnularCover {z | Gr c z < 1} (PBw.Lit c (n (j + 1))) (PBw.Bu c (n (j + 1)))
        (1 / w_j) Q₀)
    (hK : w_j ≤ K)
    (F :
      Fl.Filled {z | Gr c z < 1} (PBw.Lit c (n (j + 1))) (Bsh c (n j) (n (j + 1)) b) g Q D
        B' r E) :
    (∀ (i : ℕ) (h : ℝ) (P : ℂ → ℂ),
        i % n j = b % n j →
          Height.AnnularCover D (B' ∩ r ⁻¹' PBw.Lit c (n (l + 1)))
              (B' ∩ r ⁻¹' Bsh c (n l) (n (l + 1)) i) h P →
            K / 2 ≤ 1 / h ∧ 1 / h ≤ 2 * K) ∧
      1 / g ≤ K :=
  by
  refine ⟨fun i h P hib A => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := width_chain C hjl hl hib A₀ B₀ F A
    exact ⟨h1, by linarith⟩
  · have := chain_pos C (hjl.trans hl)
    obtain ⟨H', e3, e4⟩ := level_cyc C (hjl.trans hl)
    obtain ⟨g', Q', G⟩ := H'.covers ((b : ℕ) : ZMod (n j))
    have h3 := (H'.width_level (by rw [ZMod.val_zero, ← e3, ← e4]; exact B₀) G).2
    rw [ZMod.val_natCast, bsh_mod, ← e3] at G
    have h4 := one_div_le_one_div_of_le G.pos (filled_height F G)
    rw [one_div_one_div] at h3
    linarith

end

end MLC.Wd
