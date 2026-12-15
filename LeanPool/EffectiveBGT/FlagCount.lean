/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FlagRise

/-! Count cyclic factors seen by a commutator-stable test set.
A nontrivial image always contributes a letter in the center.
Each chosen direction gives one generator and a factor of two. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup
open scoped Pointwise IsMulCommutative

variable {W H J : Type} [Group W] [Group H] [Group J]
    [DecidableEq W] [DecidableEq H] [DecidableEq J]
    {π : W →* J} {f : W →* H} {S : Finset H} {T : Finset W} {r b : ℕ}

open Classical in
/-- The central image of an element when that image is central, and the identity otherwise. -/
def middle (f : W →* H) (x : W) : center H :=
  if h : f x ∈ center H then ⟨_, h⟩ else 1

open Classical in
omit [DecidableEq W] [DecidableEq H] [DecidableEq J] in
theorem center_layer (I : Subgroup H) [I.Normal] (inc : I ≤ center H)
    (low : π.ker ≤ f.ker) :
    Layer π ((QuotientGroup.mk' I).comp f).ker f.ker (middle f) := by
  let g := (QuotientGroup.mk' I).comp f
  have eq {x : W} (hx : x ∈ g.ker) : (middle f x).val = f x := by
    have e : f x ∈ I := (QuotientGroup.eq_one_iff _).mp hx
    rw [middle, dite_eq_left (inc e)]
  refine ⟨fun x hx => ?_, low,?_,?_⟩
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · intro x y hx hy
    exact Subtype.ext (by rw [eq (g.ker.mul_mem hx hy), Subgroup.coe_mul, eq hx, eq hy, map_mul])
  intro x hx
  rw [← Subtype.coe_inj, eq hx]
  rfl

open Classical in
omit [DecidableEq W] in
theorem Alphabet.pick (a : Alphabet S r) (st : Stable S (T.image f))
    (sub : T.image f ⊆ S) (ne : ∃ z ∈ S, z ≠ 1) :
    ∃ z ∈ S, z ≠ 1 ∧ z ∈ center H ∧ (z ∈ T.image f ∨ ∀ t ∈ T.image f, t = 1) := by
  by_cases h : ∀ t ∈ T.image f, t = 1
  · obtain ⟨x, hx, n⟩ := ne
    obtain ⟨z, hz, nz, c⟩ := a.central_letter a.stable hx n
    exact ⟨z, hz, nz, c,.inr h⟩
  push Not at h
  obtain ⟨x, hx, n⟩ := h
  obtain ⟨z, hz, nz, c⟩ := a.central_letter st hx n
  exact ⟨z, sub hz, nz, c,.inl hz⟩

open Classical in
omit [DecidableEq H] [DecidableEq J] in
theorem central_bound (p : H →* J) (c : p.ker ≤ center H) (h : ℕ) :
    (upperCentralSeries J h).comap p ≤ upperCentralSeries H (h + 1) := by
  induction h with
  | zero =>
    rw [upperCentralSeries_one]
    exact c
  | succ h ih =>
    intro x hx
    apply mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    rw [mem_comap, map_commutatorElement]
    exact mem_upperCentralSeries_succ_iff.mp (mem_comap.mp hx) (p y)

open Classical in
theorem Alphabet.induct_rise (a : Alphabet S r) (st : Stable S (T.image f))
    (sub : T.image f ⊆ S) (one : 1 ∈ T) (tf : Aperiodic H)
    (low : π.ker ≤ f.ker) (base : Rise π T f.ker b) :
    ∃ h, RankLE (span (T.image f)) h ∧
      span (T.image f) ≤ upperCentralSeries H h ∧ Rise π T ⊤ (b + h) := by
  have go (n : ℕ) (size : S.card ≤ n) :
      ∃ h, RankLE (span (T.image f)) h ∧
      span (T.image f) ≤ upperCentralSeries H h ∧ Rise π T ⊤ (b + h) := by
    induction n generalizing H b with
    | zero =>
      have : 0 < S.card := card_pos.mpr ⟨1, a.unit⟩
      omega
    | succ n ih =>
      by_cases null : ∀ z ∈ S, z = 1
      · have k : f.ker = ⊤ := top_unique (fun x _ => a.all_one null (f x))
        rw [k] at base
        exact ⟨0, trivial_rank _ (fun x _ => a.all_one null x), fun x _ => a.all_one null x, base⟩
      push Not at null
      obtain ⟨z, hz, ne, c, alt⟩ := a.pick st sub null
      let I := line z
      let : I.Normal := central_normal (line_central z)
      let p := QuotientGroup.mk' I
      let g := p.comp f
      have q := center_layer I (line_central z) low
      have free : Aperiodic (H ⧸ I) := (line_isolated
        (tf.center_isolated a.gen a.top) z).quotient
      have unit : p z = 1 := (QuotientGroup.eq_one_iff _).mpr (mem_line c)
      have bound : (S.image p).card ≤ n := by
        have := image_lt p a.unit hz ne unit
        omega
      have eq : T.image g = (T.image f).image p := by rw [image_image]; rfl
      have st' : Stable (S.image p) (T.image g) := eq.symm ▸ st.image p
      have sub' : T.image g ⊆ S.image p := eq.symm ▸ image_mono _ sub
      have step (d : ℕ) (p' : Rise π T g.ker d) :=
        ih (a.quotient I) st' sub' free (low.trans q.down) p' bound
      rcases alt with hit|triv
      · obtain ⟨x, hx, ex⟩ := mem_image.mp hit
        have l : x ∈ g.ker := by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ex, unit]
        have un : x ∉ f.ker := fun e => ne (ex.symm.trans (MonoidHom.mem_ker.mp e))
        obtain ⟨h, rank, cls, rise⟩ := step (b + 1) (q.active (tf.subgroup _) one hx l un base)
        rw [eq, span_image] at rank cls
        let : IsCyclic p.ker := by
          rw [QuotientGroup.ker_mk']
          exact line_cyclic a tf z
        have cent : p.ker ≤ center H := by rw [QuotientGroup.ker_mk']; exact line_central z
        exact ⟨h + 1, RankLE.lift p rank, (map_le_iff_le_comap.mp cls).trans (central_bound p cent
            h),
          (by rw [show b + (h + 1)=b + 1 + h by omega]; exact rise)⟩
      obtain ⟨h, _, _, rise⟩ := step b (q.inactive (tf.subgroup _) base)
      have k : span (T.image f) ≤ ⊥ :=
        (Subgroup.closure_le _).mpr (fun x hx => mem_bot.mpr (triv x hx))
      exact ⟨0, trivial_rank _ (fun _ hx => mem_bot.mp (k hx)), k, rise.mono (by omega)⟩
  exact go _ le_rfl

open Classical in
theorem Alphabet.count (a : Alphabet S r) {T : Finset H}
    (st : Stable S T) (sub : T ⊆ S) (one : 1 ∈ T) (tf : Aperiodic H) :
    ∃ h, RankLE (span T) h ∧ span T ≤ upperCentralSeries H h ∧
      ∀ i ≤ h, ∀ X : Finset H, 2 ^ i * X.card ≤ (X * T ^ i * X).card := by
  let f := MonoidHom.id H
  have e : T.image f = T := by simp [f]
  obtain ⟨h, rank, cls, rise⟩ := a.induct_rise (f := f) (by rwa [e]) (by rwa [e])
    one tf le_rfl (rise_base f T)
  rw [e] at rank cls
  rw [Nat.zero_add] at rise
  refine ⟨h, rank, cls, fun i hi X => ?_⟩
  simpa [mass, f] using rise.growth i hi X

end BGT.Layers
