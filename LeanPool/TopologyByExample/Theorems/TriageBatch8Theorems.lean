/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Exponential
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties

/-!
# Triage batch 8 theorems

Formalizations resolving implication candidates from open-problem triage batch 8:

* `TopologyByExample.omegaOne_not_finitelyManyOrbits`: the first uncountable ordinal `ω₁`
  has infinitely many autohomeomorphism orbits (witnessed by Cantor–Bendixson derived sets
  at `ω^n`), refuting that `T₀` countable dense homogeneous spaces have finitely many orbits.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace
open scoped Ordinal

namespace TopologyByExample

universe u

/-- The `n`-th iterated Cantor–Bendixson derived set of a topological space. -/
def cbDerived (X : Type u) [TopologicalSpace X] : ℕ → Set X
  | 0 => Set.univ
  | n + 1 => {x ∈ cbDerived X n | x ∈ closure (cbDerived X n \ {x})}

/-- Autohomeomorphisms preserve every finite Cantor–Bendixson derived set. -/
theorem mem_cbDerived_iff_of_homeomorph {X : Type u} [TopologicalSpace X] (h : X ≃ₜ X) :
    ∀ n x, h x ∈ cbDerived X n ↔ x ∈ cbDerived X n
  | 0, _ => Iff.rfl
  | n + 1, x => by
    have ih : h '' cbDerived X n = cbDerived X n := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (mem_cbDerived_iff_of_homeomorph h n z).2 hz
      · intro hy
        exact ⟨h.symm y, (mem_cbDerived_iff_of_homeomorph h n (h.symm y)).1 (by simpa using hy),
          by simp⟩
    have hdiff : h '' (cbDerived X n \ {x}) = cbDerived X n \ {h x} := by
      rw [Set.image_sdiff h.injective, ih, Set.image_singleton]
    have hcl : h x ∈ closure (cbDerived X n \ {h x}) ↔ x ∈ closure (cbDerived X n \ {x}) := by
      rw [← hdiff, ← h.image_closure, h.injective.mem_set_image]
    exact and_congr (mem_cbDerived_iff_of_homeomorph h n x) hcl

/-- Cantor–Bendixson derived sets are nested downward. -/
theorem cbDerived_antitone {X : Type u} [TopologicalSpace X] :
    Antitone (cbDerived X) :=
  antitone_nat_of_succ_le fun _ _ hx ↦ hx.1

private theorem ord_mul_pos {a b : Ordinal.{0}} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  pos_iff_ne_zero.2 (mul_ne_zero ha.ne' hb.ne')

private theorem ord_mul_lt_mul_left {a b c : Ordinal.{0}} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c :=
  (Ordinal.isNormal_mul_right ha).strictMono hbc

private theorem ord_mul_le_mul_left {a b c : Ordinal.{0}} (hbc : b ≤ c) :
    a * b ≤ a * c := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Ordinal.isNormal_mul_right (pos_iff_ne_zero.2 ha)).monotone hbc

private theorem ord_add_lt_add_left {a b c : Ordinal.{0}} (hbc : b < c) :
    a + b < a + c :=
  (Ordinal.isNormal_add_right a).strictMono hbc

private theorem omega0_pow_lt_omega_one : ∀ n : ℕ, (ω : Ordinal.{0}) ^ n < ω₁
  | 0 => by
    have h01 : (ω : Ordinal.{0}) < ω₁ := by
      rw [← Ordinal.omega_zero]
      exact Ordinal.omega_strictMono (by norm_num : (0 : Ordinal) < 1)
    simpa using Ordinal.one_lt_omega0.trans h01
  | n + 1 => by
    rw [pow_succ]
    have h1 : ((ω : Ordinal.{0}) ^ n).card < Cardinal.aleph 1 := by
      rw [← Cardinal.lt_ord, Cardinal.ord_aleph]
      exact omega0_pow_lt_omega_one n
    have h2 : (ω : Ordinal.{0}).card < Cardinal.aleph 1 := by
      rw [Ordinal.card_omega0]
      exact Cardinal.aleph0_lt_aleph_one
    have hmul : ((ω : Ordinal.{0}) ^ n * ω).card < Cardinal.aleph 1 := by
      rw [Ordinal.card_mul]
      exact Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_aleph_one.le h1 h2
    rwa [← Cardinal.lt_ord, Cardinal.ord_aleph] at hmul

private theorem omega0_pow_pos (n : ℕ) : (0 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ord_mul_pos ih Ordinal.omega0_pos

private theorem exists_omega0_mul_of_isSuccLimit {a : Ordinal.{0}} (ha : Order.IsSuccLimit a) :
    ∃ q : Ordinal.{0}, 0 < q ∧ a = ω * q := by
  have hmod : a % ω = 0 := by
    by_contra hne
    have hlt : a % ω < ω := Ordinal.mod_lt a Ordinal.omega0_ne_zero
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hlt
    rcases k with _ | k
    · exact hne (by simpa using hk)
    · have hdiv := Ordinal.div_add_mod a ω
      have heq : a = Order.succ (ω * (a / ω) + (k : Ordinal)) := by
        rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ, ← hk, hdiv]
      exact Order.not_isSuccLimit_succ (ω * (a / ω) + (k : Ordinal)) (heq ▸ ha)
  refine ⟨a / ω, ?_, ?_⟩
  · by_contra hq
    have hq0 : a / ω = 0 := le_antisymm (not_lt.1 hq) zero_le
    have ha0 : a = 0 := by
      have := Ordinal.div_add_mod a ω
      rw [hq0, mul_zero, zero_add, hmod] at this
      exact this.symm
    exact ha.ne_bot ha0
  · have := Ordinal.div_add_mod a ω
    rw [hmod, add_zero] at this
    exact this.symm

private theorem isSuccLimit_omega0_mul {q : Ordinal.{0}} (hq : 0 < q) :
    Order.IsSuccLimit ((ω : Ordinal.{0}) * q) := by
  refine ⟨fun hmin ↦ not_lt_of_ge (hmin zero_le) (ord_mul_pos Ordinal.omega0_pos hq), ?_⟩
  intro c hc
  have hlt : c < ω * q := hc.lt
  have hdiv_lt : c / ω < q := by
    by_contra hge
    have hle : ω * q ≤ c :=
      (ord_mul_le_mul_left (not_lt.1 hge)).trans (Ordinal.mul_div_le c ω)
    exact not_le_of_gt hlt hle
  have hmod_lt : c % ω < ω := Ordinal.mod_lt c Ordinal.omega0_ne_zero
  have hmod_succ : c % ω + 1 < ω := by
    rw [← Order.succ_eq_add_one]
    exact Ordinal.isSuccLimit_omega0.succ_lt hmod_lt
  have hsucc_lt : Order.succ c < ω * q := by
    rw [Order.succ_eq_add_one]
    calc c + 1
        = ω * (c / ω) + (c % ω + 1) := by rw [← add_assoc, Ordinal.div_add_mod]
      _ < ω * (c / ω) + ω := ord_add_lt_add_left hmod_succ
      _ = ω * (c / ω + 1) := by rw [mul_add, mul_one]
      _ = ω * Order.succ (c / ω) := by rw [Order.succ_eq_add_one]
      _ ≤ ω * q := ord_mul_le_mul_left (Order.succ_le_of_lt hdiv_lt)
  exact not_le_of_gt hsucc_lt (hc.succ_eq.symm ▸ le_rfl)

private theorem toOrd_bot : (⊥ : OmegaOne).toOrd = 0 := by
  change (OmegaOne.mk.symm (OmegaOne.mk ⟨0, Ordinal.omega_pos 1⟩) : Ordinal.{0}) = 0
  simp

private theorem exists_Ioc_subset_of_isOpen {x : OmegaOne} {U : Set OmegaOne}
    (hUo : IsOpen U) (hxU : x ∈ U) (hnebot : x ≠ ⊥) :
    ∃ a : OmegaOne, a < x ∧ Set.Ioc a x ⊆ U := by
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨⊥, bot_lt_iff_ne_bot.2 hnebot⟩
      ⟨Order.succ x, Order.lt_succ x⟩).1 (hUo.mem_nhds hxU)
  exact ⟨a, hax, fun z hz ↦ hab ⟨hz.1, lt_of_le_of_lt hz.2 hxb⟩⟩

private theorem mem_cbDerived_omegaOne_succ (n : ℕ) (x : OmegaOne) :
    x ∈ cbDerived OmegaOne (n + 1) ↔
      ∃ q : Ordinal.{0}, 0 < q ∧ x.toOrd = (ω : Ordinal.{0}) ^ (n + 1) * q := by
  induction n generalizing x with
  | zero =>
    simp only [cbDerived, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · intro hx
      have hlim : Order.IsSuccLimit x.toOrd := by
        by_contra hnot
        by_cases hx0 : x.toOrd = 0
        · have hxbot : x = ⊥ := OmegaOne.toOrd_injective (hx0.trans toOrd_bot.symm)
          have hopen : IsOpen ({x} : Set OmegaOne) := by
            rw [hxbot]
            have : ({(⊥ : OmegaOne)} : Set OmegaOne) = Set.Iic ⊥ := by ext z; simp
            rw [this]
            exact OmegaOne.isOpen_Iic ⊥
          rw [mem_closure_iff] at hx
          obtain ⟨y, hyU, hy⟩ := hx {x} hopen rfl
          exact hy.2 hyU
        · rcases Ordinal.zero_or_succ_or_isSuccLimit x.toOrd with h0 | ⟨b, hb⟩ | hlim'
          · exact hx0 h0
          · have hblt : b < ω₁ :=
              lt_trans (hb ▸ Order.lt_succ b) (OmegaOne.toOrd_lt_omega_one x)
            let y : OmegaOne := OmegaOne.mk ⟨b, hblt⟩
            have hyx : y < x := by
              rw [← OmegaOne.toOrd_lt_toOrd, OmegaOne.toOrd_mk, ← hb]
              exact Order.lt_succ b
            have hopen : IsOpen (Set.Ioc y x) := isOpen_Ioi.inter (OmegaOne.isOpen_Iic x)
            have hsub : Set.Ioc y x = {x} := by
              ext z
              simp only [mem_Ioc, mem_singleton_iff]
              constructor
              · rintro ⟨hyz, hzx⟩
                apply le_antisymm hzx
                rw [← OmegaOne.toOrd_le_toOrd, ← hb]
                have : b < z.toOrd := by
                  simpa [y] using OmegaOne.toOrd_lt_toOrd.2 hyz
                exact Order.succ_le_of_lt this
              · rintro rfl
                exact ⟨hyx, le_rfl⟩
            rw [hsub] at hopen
            rw [mem_closure_iff] at hx
            obtain ⟨z, hzU, hz⟩ := hx {x} hopen rfl
            exact hz.2 hzU
          · exact hnot hlim'
      obtain ⟨q, hq, hxq⟩ := exists_omega0_mul_of_isSuccLimit hlim
      exact ⟨q, hq, by simpa using hxq⟩
    · rintro ⟨q, hq, hx⟩
      have hx' : x.toOrd = ω * q := by simpa using hx
      have hlim : Order.IsSuccLimit x.toOrd := hx' ▸ isSuccLimit_omega0_mul hq
      rw [mem_closure_iff]
      intro U hUo hxU
      have hnebot : x ≠ ⊥ := fun hbot ↦ hlim.ne_bot (hbot ▸ toOrd_bot)
      obtain ⟨a, hax, hsub⟩ := exists_Ioc_subset_of_isOpen hUo hxU hnebot
      have hlt : a.toOrd < x.toOrd := OmegaOne.toOrd_lt_toOrd.2 hax
      have hmid : Order.succ a.toOrd < x.toOrd := hlim.succ_lt hlt
      let z : OmegaOne := OmegaOne.mk ⟨Order.succ a.toOrd,
        lt_trans hmid (OmegaOne.toOrd_lt_omega_one x)⟩
      have haz : a < z := by
        rw [← OmegaOne.toOrd_lt_toOrd, OmegaOne.toOrd_mk]
        exact Order.lt_succ _
      have hzx : z < x := by
        rw [← OmegaOne.toOrd_lt_toOrd, OmegaOne.toOrd_mk]
        exact hmid
      exact ⟨z, hsub ⟨haz, hzx.le⟩, mem_univ z, hzx.ne⟩
  | succ n ih =>
    constructor
    · intro hx
      obtain ⟨q, hq, hxq⟩ := (ih x).1 hx.1
      have hqlim : Order.IsSuccLimit q := by
        by_contra hnot
        rcases Ordinal.zero_or_succ_or_isSuccLimit q with h0 | ⟨b, hb⟩ | hlim'
        · exact hq.ne' h0
        · have hblt : (ω : Ordinal.{0}) ^ (n + 1) * b < x.toOrd := by
            rw [hxq, ← hb]
            exact ord_mul_lt_mul_left (omega0_pow_pos (n + 1)) (Order.lt_succ b)
          let y : OmegaOne := OmegaOne.mk ⟨(ω : Ordinal.{0}) ^ (n + 1) * b,
            lt_trans hblt (OmegaOne.toOrd_lt_omega_one x)⟩
          have hyx : y < x := by
            rw [← OmegaOne.toOrd_lt_toOrd, OmegaOne.toOrd_mk]
            exact hblt
          have hopen : IsOpen (Set.Ioc y x) := isOpen_Ioi.inter (OmegaOne.isOpen_Iic x)
          have hcl : x ∈ closure (cbDerived OmegaOne (n + 1) \ {x}) := hx.2
          rw [mem_closure_iff] at hcl
          obtain ⟨z, hzIoc, hzcb, hzx⟩ := hcl (Set.Ioc y x) hopen ⟨hyx, le_rfl⟩
          obtain ⟨r, hr, hzr⟩ := (ih z).1 hzcb
          have hrz_lt : r < Order.succ b := by
            by_contra hge
            have hle : Order.succ b ≤ r := not_lt.1 hge
            have : x.toOrd ≤ z.toOrd := by
              rw [hxq, ← hb, hzr]
              exact ord_mul_le_mul_left hle
            exact hzx (le_antisymm hzIoc.2 (OmegaOne.toOrd_le_toOrd.1 this))
          have hrb : r ≤ b := Order.lt_succ_iff.1 hrz_lt
          have hzy : z.toOrd ≤ y.toOrd := by
            rw [hzr, OmegaOne.toOrd_mk]
            exact ord_mul_le_mul_left hrb
          exact not_lt_of_ge (OmegaOne.toOrd_le_toOrd.1 hzy) hzIoc.1
        · exact hnot hlim'
      obtain ⟨r, hr, hqr⟩ := exists_omega0_mul_of_isSuccLimit hqlim
      refine ⟨r, hr, ?_⟩
      rw [hxq, hqr, ← mul_assoc, ← pow_succ]
    · rintro ⟨r, hr, hxr⟩
      have hxr' : x.toOrd = (ω : Ordinal.{0}) ^ (n + 1) * (ω * r) := by
        rw [hxr, pow_succ, mul_assoc]
      refine ⟨(ih x).2 ⟨ω * r, ord_mul_pos Ordinal.omega0_pos hr, hxr'⟩, ?_⟩
      rw [mem_closure_iff]
      intro U hUo hxU
      have hqpos : (0 : Ordinal.{0}) < ω * r := ord_mul_pos Ordinal.omega0_pos hr
      have hxpos : (0 : Ordinal.{0}) < x.toOrd := by
        rw [hxr']
        exact ord_mul_pos (omega0_pow_pos (n + 1)) hqpos
      have hnebot : x ≠ ⊥ := fun hbot ↦ hxpos.ne' (hbot ▸ toOrd_bot)
      obtain ⟨a, hax, hsub⟩ := exists_Ioc_subset_of_isOpen hUo hxU hnebot
      have halt : a.toOrd < (ω : Ordinal.{0}) ^ (n + 1) * (ω * r) :=
        hxr' ▸ OmegaOne.toOrd_lt_toOrd.2 hax
      have hqlim : Order.IsSuccLimit (ω * r) := isSuccLimit_omega0_mul hr
      have hdiv_lt : a.toOrd / (ω : Ordinal.{0}) ^ (n + 1) < ω * r := by
        by_contra hge
        have hle : (ω : Ordinal.{0}) ^ (n + 1) * (ω * r) ≤ a.toOrd :=
          (ord_mul_le_mul_left (not_lt.1 hge)).trans (Ordinal.mul_div_le a.toOrd _)
        exact not_le_of_gt halt hle
      let q' : Ordinal.{0} := Order.succ (a.toOrd / (ω : Ordinal.{0}) ^ (n + 1))
      have hq'lt : q' < ω * r := hqlim.succ_lt hdiv_lt
      have hq'pos : 0 < q' := lt_of_le_of_lt zero_le (Order.lt_succ _)
      have ha_lt_z : a.toOrd < (ω : Ordinal.{0}) ^ (n + 1) * q' := by
        have h1 := Ordinal.div_add_mod a.toOrd ((ω : Ordinal.{0}) ^ (n + 1))
        have h2 := Ordinal.mod_lt a.toOrd (omega0_pow_pos (n + 1)).ne'
        calc a.toOrd
            = (ω : Ordinal.{0}) ^ (n + 1) * (a.toOrd / (ω : Ordinal.{0}) ^ (n + 1)) +
                a.toOrd % (ω : Ordinal.{0}) ^ (n + 1) := h1.symm
          _ < (ω : Ordinal.{0}) ^ (n + 1) * (a.toOrd / (ω : Ordinal.{0}) ^ (n + 1)) +
                (ω : Ordinal.{0}) ^ (n + 1) := ord_add_lt_add_left h2
          _ = (ω : Ordinal.{0}) ^ (n + 1) * q' := by
                rw [show q' = a.toOrd / (ω : Ordinal.{0}) ^ (n + 1) + 1 from
                  Order.succ_eq_add_one _, mul_add, mul_one]
      have hz_lt_x : (ω : Ordinal.{0}) ^ (n + 1) * q' < x.toOrd := by
        rw [hxr']
        exact ord_mul_lt_mul_left (omega0_pow_pos (n + 1)) hq'lt
      let z : OmegaOne := OmegaOne.mk ⟨(ω : Ordinal.{0}) ^ (n + 1) * q',
        lt_trans hz_lt_x (OmegaOne.toOrd_lt_omega_one x)⟩
      have haz : a < z := by
        rw [← OmegaOne.toOrd_lt_toOrd, OmegaOne.toOrd_mk]
        exact ha_lt_z
      have hzx : z < x := by
        rw [← OmegaOne.toOrd_lt_toOrd, OmegaOne.toOrd_mk]
        exact hz_lt_x
      exact ⟨z, hsub ⟨haz, hzx.le⟩, (ih z).2 ⟨q', hq'pos, OmegaOne.toOrd_mk _⟩, hzx.ne⟩

/-- The first uncountable ordinal `ω₁` has infinitely many autohomeomorphism orbits: for each
`n ≥ 1`, the ordinal `ω^n` lies in the `n`-th Cantor–Bendixson derived set but not the
`(n + 1)`-th, so the points `ω^(n + 1)` lie in pairwise distinct orbits. -/
theorem omegaOne_not_finitelyManyOrbits : ¬ FinitelyManyOrbitsSpace OmegaOne := by
  rintro ⟨hfin⟩
  let p : ℕ → OmegaOne := fun n ↦ OmegaOne.mk ⟨(ω : Ordinal.{0}) ^ (n + 1),
    omega0_pow_lt_omega_one (n + 1)⟩
  have hmem : ∀ n, p n ∈ cbDerived OmegaOne (n + 1) := fun n ↦
    (mem_cbDerived_omegaOne_succ n (p n)).2 ⟨1, zero_lt_one, by simp [p]⟩
  have hnotmem : ∀ n, p n ∉ cbDerived OmegaOne (n + 2) := by
    intro n hn
    obtain ⟨q, hq, hqeq⟩ := (mem_cbDerived_omegaOne_succ (n + 1) (p n)).1 hn
    have hqeq' : (ω : Ordinal.{0}) ^ (n + 1) * 1 = (ω : Ordinal.{0}) ^ (n + 1) * (ω * q) := by
      calc (ω : Ordinal.{0}) ^ (n + 1) * 1
          = (p n).toOrd := by simp [p]
        _ = (ω : Ordinal.{0}) ^ (n + 2) * q := hqeq
        _ = (ω : Ordinal.{0}) ^ (n + 1) * (ω * q) := by rw [pow_succ, mul_assoc]
    have h1 : (1 : Ordinal.{0}) = ω * q :=
      (Ordinal.isNormal_mul_right (omega0_pow_pos (n + 1))).strictMono.injective hqeq'
    have h1le : (1 : Ordinal.{0}) ≤ q := by
      simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hq
    have hle : ω ≤ (1 : Ordinal.{0}) := by
      calc ω = ω * 1 := (mul_one _).symm
        _ ≤ ω * q := ord_mul_le_mul_left h1le
        _ = 1 := h1.symm
    exact not_lt_of_ge hle Ordinal.one_lt_omega0
  have hinj : Function.Injective (fun n : ℕ ↦ Quotient.mk (homeoOrbitSetoid OmegaOne) (p n)) := by
    intro m n hmn
    obtain ⟨h, hh⟩ := Quotient.exact hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hpm : p m ∈ cbDerived OmegaOne (n + 1) :=
        (mem_cbDerived_iff_of_homeomorph h (n + 1) (p m)).1 (hh ▸ hmem n)
      exact (hnotmem m (cbDerived_antitone (Nat.succ_le_of_lt (Nat.succ_lt_succ hlt)) hpm)).elim
    · rfl
    · have hpn : p n ∈ cbDerived OmegaOne (m + 1) := by
        have hpm' : h (p m) ∈ cbDerived OmegaOne (m + 1) :=
          (mem_cbDerived_iff_of_homeomorph h (m + 1) (p m)).2 (hmem m)
        exact hh ▸ hpm'
      exact (hnotmem n (cbDerived_antitone (Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)) hpn)).elim
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

end TopologyByExample
