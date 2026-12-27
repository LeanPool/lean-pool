/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlP
public import LeanPool.MandelbrotLocalConnectivity.WdH

/-!
# The tower over a bush of the level before

`notes-review/WaveBd-blueprint.md`, section 3, package C1.

* `Low`: the tower over the bush `a` of level `l - 1`; one step is `f^{n (l-1)}`.
* `lowEx`: **it exists for every bush.** The flowers are the bushes of level `l` in the bush `a`,
  numbered along `f^{n (l-1)}` from the one that contains the critical point `c₀` of `f^{n
  (l-1)}`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Wv
open MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw MLC.Fl MLC.Wd

/-- the tower over the bush `a` of level `l - 1`; one step is `f^{n (l-1)}` -/
def Low (c : ℂ) (n : ℕ → ℕ) (l a : ℕ) (U Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) : Prop :=
  ∃ (b₀ c₀ : ℂ) (p : ℕ) (_ : NeZero p) (C : ZMod p → Set ℂ),
    b₀ ∈ Bsh c (n (l - 1)) (n l) a ∧
      TowerX (f c)^[n (l - 1)] (Om c 0) (Lit c (n l)) b₀ c₀ p C U Y pr fs is

/-- C1: this tower exists -/
def LowEx : Prop :=
  ∀ (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
    Lvs b c n t t' ρ y → ∀ l a, 1 ≤ l → ∃ U Y pr fs is, Low c n l a U Y pr fs is

section
open MLC.Nc (Chain)
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- `f^l` shifts the bushes -/
lemma bsh_iter (C : Chain c N n t t' ρ y) (l k : ℕ) :
    (f c)^[l] '' Bsh c (n (N - 1)) (n N) k = Bsh c (n (N - 1)) (n N) (k + l) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih => rw [iterate_succ', image_comp, ih, bsh_img C]; rfl

/--
**`Flowers` for the bush `a`**: `P = n (J-1)`, the bushes of level `J` of the chain, numbered from
`i₀`
-/
theorem flowers_from (C : Chain c N n t t' ρ y) {J p i₀ : ℕ} [NeZero p] {B : Set ℂ} {c₀ : ℂ}
    (hJ : 1 ≤ J) (hN : J < N) (hp : p * n (J - 1) = n (N - 1))
    (hB : B = Bsh c (n (J - 1)) (n J) i₀) (h0 : c₀ ∈ Bsh c (n (N - 1)) (n N) i₀) :
    Flowers (f c)^[n (J - 1)] B c₀ p fun i =>
      Bsh c (n (N - 1)) (n N) (i₀ + n (J - 1) * i.val) :=
  by
  have CJ := Fl.chain_le hJ hN.le C
  have hP : 0 < n (J - 1) := (lvl_facts CJ).1
  have hlt : ∀ i : ZMod p, n (J - 1) * i.val < n (N - 1) := fun i => by
    rw [← hp, mul_comm p]; exact Nat.mul_lt_mul_of_pos_left i.val_lt hP
  refine
    { two_le := ?_, cpt := fun i => (bsh_cont C _).1, conn := fun i => (bsh_cont C _).2.1,
      full := fun i => (bsh_cont C _).2.2.1, nontriv := fun i => (bsh_cont C _).2.2.2
      disj := fun i j hij => bsh_disj C ?_, sub := fun i => ?_, cyc := fun i => ?_,
      crit := by simpa using h0 }
  · have h1 : n (J - 1) < n (N - 1) := chain_lt C (by omega) (by omega)
    by_contra h2
    have h3 : p = 1 := by have := NeZero.ne p; omega
    rw [h3, one_mul] at hp; omega
  · intro e
    have h1 : n (J - 1) * i.val ≡ n (J - 1) * j.val [MOD n (N - 1)] :=
      Nat.ModEq.add_left_cancel' i₀ e
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)] at h1
    exact hij (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hP h1))
  · refine (Fl.bsh_nest hJ hN.le C _).trans ?_
    rw [hB, ← bsh_mod c _ _ (i₀ + n (J - 1) * i.val), Nat.add_mul_mod_self_left, bsh_mod]
  · rw [bsh_iter C, ← bsh_mod c _ _ (i₀ + n (J - 1) * i.val + n (J - 1)), ←
      bsh_mod c _ _ (i₀ + n (J - 1) * (i + 1).val)]
    congr 1
    have h2 :=
      (show (i.val + 1) ≡ (i + 1).val [MOD p] from cast_cong i).mul_left' (n (J - 1))
    rw [mul_comm (n (J - 1)) p, hp] at h2
    rw [add_assoc]; exact Nat.ModEq.add_left i₀ h2
end

/-- **C1.** -/
theorem lowEx : LowEx := by
  intro b c n t t' ρ y H l a hl
  have C := H.ch (l + 1) (by omega)
  have Cl := H.ch l hl
  have : NeZero (n (l - 1)) := ⟨(H.pos _).ne'⟩
  obtain ⟨D, G⟩ := cage_chain Cl
  set α : ZMod (n (l - 1)) := (a : ZMod (n (l - 1))) with hα
  set v := (-α).val with hv
  have hvl : v < n (l - 1) := (-α).val_lt
  have hle : n (l - 1) ≤ n l := H.mono.monotone (by omega)
  obtain ⟨c₀, h1, h2⟩ := G.exists_crit α
  have e :
    ∀ i : ℕ,
      (i : ZMod (n (l - 1))) = α →
        Bsh c (n (l - 1)) (n l) i = Bsh c (n (l - 1)) (n l) α.val :=
    fun i hi => by rw [← hi, ZMod.val_natCast, bsh_mod]
  have ha := e a rfl
  obtain ⟨p, hp⟩ := H.dvd (show l - 1 ≤ l by omega)
  have hp0 : NeZero p := ⟨by rintro rfl; have := H.pos l; omega⟩
  set i₀ := n l - v with hi₀
  have hi : Bsh c (n (l - 1)) (n l) i₀ = Bsh c (n (l - 1)) (n l) α.val :=
    e _
      (by rw [hi₀, Nat.cast_sub (by omega), hv, ZMod.natCast_zmod_val, hp]; push_cast; simp)
        -- the flower `i₀` contains the critical point
  have h3 : c₀ ∈ Bsh c (n l) (n (l + 1)) i₀ :=
    by
    have h4 : (0 : ℂ) ∈ (f c)^[v] '' Bsh c (n l) (n (l + 1)) i₀ :=
      by
      have := bsh_iter C v i₀
      rw [Nat.add_sub_cancel] at this
      rw [this, hi₀, Nat.sub_add_cancel (by omega)]
      have h5 := (bsh_zero C (n l)).2 (by simp)
      rwa [Nat.add_sub_cancel] at h5
    obtain ⟨x, hx, ex⟩ := h4
    have hx' : x ∈ Bsh c (n (l - 1)) (n l) α.val :=
      hi ▸
        (by
          have :=
            Fl.bsh_nest hl (Nat.le_succ l) C i₀
              (by rwa [Nat.succ_eq_add_one, Nat.add_sub_cancel]);
          exact this)
    have h6 :=
      (G.inj_iter v 0 α fun m hm e => ?_).1 (G.b_sub _ α h1) (G.b_sub _ α hx')
        (h2.trans ex.symm)
    · exact h6 ▸ hx
    · have h4 : (m : ZMod (n (l - 1))) = -α := by linear_combination e
      have h5 := congrArg ZMod.val h4
      rw [ZMod.val_natCast_of_lt (hm.trans hvl)] at h5; omega
  have B := G.bush h1 h1 h2
  rw [← lit_iUnion Cl] at B
  have hY : Yk (f c)^[n (l - 1)] (Lit c (n l)) c₀ 0 = Bsh c (n (l - 1)) (n l) i₀ := by
    rw [lit_iUnion Cl, G.yk_zero h1, hi]
  have F :=
    flowers_from C (p := p) (J := l) (i₀ := i₀) hl (Nat.lt_succ_self l)
      (by rw [Nat.add_sub_cancel, mul_comm, ← hp]) hY (by rwa [Nat.add_sub_cancel])
  obtain ⟨U, Y, pr, fs, is, X⟩ := tower_exists B F
  exact ⟨U, Y, pr, fs, is, c₀, c₀, p, hp0, _, ha ▸ h1, X⟩

end MLC.Wv
