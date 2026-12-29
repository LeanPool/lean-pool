/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnME
public import LeanPool.MandelbrotLocalConnectivity.FbrA
public import LeanPool.MandelbrotLocalConnectivity.TnMC

/-! # The tuning data, package O, I: the letters and the words

Paper proof: `notes-review/TunPackages-proof.md`, section O.
* `Ltr`: the maximal portraits; `TT`: **the tuning data**;
* `Sys T a a'`: what is used of `TT` (`sys`); everything after this file is proved for a `T` with
  `Sys T a a'`;
* `Sys.word`: the copy of a word is the copy of a portrait, of the type of the last letter;
* the restrictions at the points of a word are in `MLC/TnOC.lean` (`Sys.hdat`), also
  `Sys.ne_quarter`, `Sys.ne_card`: `1/4` and the main cardioid are in no copy.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co HRes q4 Tuned Kn)
open MLC.Prim (fill)
open MLC.Pseudo (Lands)
open MLC.Btt (Phi Rb Yb)

variable {n m p : ℕ} {t t' s s' : ℝ} {r u c β : ℂ} {U V N : Set ℂ} {ψ : ℂ → ℂ}

/-! ## 1. The tuning data -/

/-- a portrait whose copy is in the copy of no portrait of another period -/
def Max (n : ℕ) (t t' : ℝ) (r : ℂ) : Prop :=
  ∀ m s s' u, Po m s s' u → Co n t t' r ⊆ Co m s s' u → m = n

/-- The type of maximal characteristic portraits used as tuning letters. -/
def Ltr : Type :=
  { q : ℕ × ℝ × ℝ × ℂ // Po q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ Max q.1 q.2.1 q.2.2.1 q.2.2.2 }

/-- two maximal copies are equal or disjoint -/
lemma max_disj (P : Po n t t' r) (P₂ : Po m s s' u) (h : Max n t t' r) (h₂ : Max m s s' u)
    (hx : (Co n t t' r ∩ Co m s s' u).Nonempty) : n = m ∧ t = s ∧ t' = s' ∧ r = u :=
  by
  rcases le_total n m with hnm | hnm
  · obtain ⟨-, h1, h3⟩ := nest _ _ _ _ _ _ _ _ P P₂ hx hnm
    have e := h₂ _ _ _ _ P h1
    exact ⟨e, h3 e⟩
  · obtain ⟨-, h1, h3⟩ := nest _ _ _ _ _ _ _ _ P₂ P (by rwa [inter_comm]) hnm
    have e := h _ _ _ _ P₂ h1
    obtain ⟨a, b, d⟩ := h3 e
    exact ⟨e.symm, a.symm, b.symm, d.symm⟩

/-- **the tuning data** -/
def TT (hT : Tun.DHT) : TuningData where
  P := Ltr
  τ i := (hT _ _ _ _ i.property.1).choose
  cont i := (hT _ _ _ _ i.property.1).choose_spec.cont
  inj i := (hT _ _ _ _ i.property.1).choose_spec.inj
  period i := i.val.1
  two_le_period i := i.property.1.two_le
  satellite i := SameOrb i.val.2.1 i.val.2.2.1
  disj i j
    hij := by
    refine disjoint_left.2 fun x h1 h2 => hij ?_
    have e1 := (hT _ _ _ _ i.property.1).choose_spec.img
    have e2 := (hT _ _ _ _ j.property.1).choose_spec.img
    obtain ⟨a, b, d, e⟩ :=
      max_disj i.property.1 j.property.1 i.property.2 j.property.2
        ⟨x, by rw [← e1]; exact mem_image_of_mem _ h1, by rw [← e2]; exact mem_image_of_mem _ h2⟩
    exact Subtype.ext (Prod.ext a (Prod.ext b (Prod.ext d e)))

/-- the properties of the tuning data that are used -/
structure Sys (T : TuningData) (a a' : T.P → ℝ) : Prop where
  po : ∀ i, Po (T.period i) (a i) (a' i) (T.root [i])
  tu : ∀ i, Tuned (T.period i) (a i) (a' i) (T.root [i]) (T.τ i)
  sat : ∀ i, T.satellite i ↔ SameOrb (a i) (a' i)
  max : ∀ i, Max (T.period i) (a i) (a' i) (T.root [i])
  all :
    ∀ n t t' r,
      Po n t t' r →
        Max n t t' r → ∃ i, T.period i = n ∧ a i = t ∧ a' i = t' ∧ T.root [i] = r

theorem sys (hT : Tun.DHT) : Sys (TT hT) (fun i => i.val.2.1) (fun i => i.val.2.2.1) :=
  by
  have key : ∀ i : Ltr, (TT hT).root [i] = i.val.2.2.2 := fun i =>
    (hT _ _ _ _ i.property.1).choose_spec.root
  refine
    ⟨fun i => by rw [key i]; exact i.property.1, fun i => by
      rw [key i]
      exact (hT _ _ _ _ i.property.1).choose_spec, fun i => Iff.rfl, fun i => by
        rw [key i]
        exact i.property.2, fun n t t' r P h => ?_⟩
  exact ⟨⟨(n, t, t', r), P, h⟩, rfl, rfl, rfl, key _⟩

/-- off the root `f_c` is simply renormalizable -/
lemma renorm_off (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) : MLC.Renorm c n :=
  by
  obtain ⟨U, V, β, hQ, h0, hK, b1, b2, -, b3, hD, hB⟩ := resOff n t t' r P c hc hr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := topQL hQ
  refine
    ⟨P.two_le, U, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hK, b1, b2, b3,
      fun i k hik hk z hz => ?_⟩
  by_cases hs : SameOrb t t'
  · exact (hB hs).meet i k hik hk z hz
  · exact (disjoint_left.1 (hD hs i k hik hk) hz.1 hz.2).elim

/-- the class of a center -/
lemma hres_center (hn : 0 < n) (h : HRes c n ⟨0, zero_mem_M⟩) : (f c)^[n] 0 = 0 :=
  by
  obtain ⟨U, V, hQ, h0, -, N, ψ, H, a1, a2, a3, a4, -, -, a7, -⟩ := h
  have h2 := a2 (Kf_maps h0)
  have hO : IsOpen (N ∩ (f c)^[n] ⁻¹' N) :=
    a1.inter (a1.preimage (Pseudo.f_iter_diff c n).continuous)
  have h1 : ψ 0 = 0 :=
    Lev.crit_zero (g := (f c)^[n]) (N := N ∩ (f c)^[n] ⁻¹' N) (y := 0)
      (hO.mem_nhds ⟨a2 h0, h2⟩) (a3.continuousAt (a1.mem_nhds (a2 h0)))
      (a4.mono inter_subset_left) (fun z => Pseudo.f_iter_even c z hn) fun z hz =>
      a7 z hz.1 hz.2
  refine a4 h2 (a2 h0) ?_
  rw [a7 0 (a2 h0) h2, h1]; simp [f]

/-- a center is not a root -/
lemma center_ne (hn : 0 < n) (h0 : (f c)^[n] 0 = 0) (P : Po m s s' u) : c ≠ u :=
  by
  rintro rfl
  obtain ⟨-, -, y, -, -, -, -, -, C, hd⟩ := root_data P
  have h1 : (f c)^[n * m] 0 = 0 := by rw [Function.iterate_mul]; exact Function.iterate_fixed h0 m
  refine
    simple_center (Nat.mul_pos hn (npos P)) h1 y
      (by rw [Nat.mul_comm, Function.iterate_mul]; exact Function.iterate_fixed C.fix n) ?_
  rw [Nat.mul_comm, RootP.mult_pow C.fix, hd, one_pow]

/-- a copy is not in a copy of larger period -/
lemma le_of_sub (hT : Tun.DHT) (P : Po n t t' r) (P₂ : Po m s s' u)
    (h : Co n t t' r ⊆ Co m s s' u) : m ≤ n :=
  by
  obtain ⟨τ, T⟩ := hT _ _ _ _ P
  have hn := npos P
  have h0 :=
    hres_center hn
      (T.cls ⟨0, zero_mem_M⟩
        (Or.inl fun e => by have h1 : (0 : ℂ) = 1 / 4 := congrArg Subtype.val e; norm_num at h1))
  have hc : ((τ ⟨0, zero_mem_M⟩ : M) : ℂ) ∈ Co n t t' r := by
    rw [← T.img]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  by_contra! hlt
  exact Fbr.ren_orbit (renorm_off P₂ (h hc) (center_ne hn h0 P₂)) hn hlt (Nat.zero_le _) h0

/-- every copy is in a maximal copy -/
lemma exists_max (hT : Tun.DHT) (P : Po n t t' r) :
    ∃ m s s' u, Po m s s' u ∧ Max m s s' u ∧ Co n t t' r ⊆ Co m s s' u := by
  induction n using Nat.strong_induction_on generalizing t t' r with
  | _ n ih =>
    by_cases h : Max n t t' r
    · exact ⟨n, t, t', r, P, h, Subset.rfl⟩
    · unfold Max at h; push Not at h
      obtain ⟨m, s, s', u, P₂, h1, h2⟩ := h
      obtain ⟨m', v, v', w, P₃, h4, h5⟩ :=
        ih m (lt_of_le_of_ne (le_of_sub hT P P₂ h1) h2) P₂
      exact ⟨m', v, v', w, P₃, h4, h1.trans h5⟩

/-! ## 2. The words -/

namespace Sys
variable {T : TuningData} {a a' : T.P → ℝ} (S : Sys T a a')
include S

lemma mem (i : T.P) (x : M) :
    ((T.τ i x : M) : ℂ) ∈ Co (T.period i) (a i) (a' i) (T.root [i]) := by
  rw [← (S.tu i).img]; exact ⟨_, ⟨x, rfl⟩, rfl⟩

omit S in
lemma ne_root {i : T.P} {x : M} (hx : (x : ℂ) ≠ 1 / 4) : ((T.τ i x : M) : ℂ) ≠ T.root [i] :=
  fun h => hx (congrArg Subtype.val (T.inj i (Subtype.ext h) : x = ⟨1 / 4, quarter_mem_M⟩))

/-- the copy of a word -/
theorem word (hT : Tun.DHT) (w : List T.P) (i : T.P) :
    ∃ s s',
      Po (T.wordPeriod (w ++ [i])) s s' (T.root (w ++ [i])) ∧
        Tuned (T.wordPeriod (w ++ [i])) s s' (T.root (w ++ [i])) (T.comp (w ++ [i])) ∧
          (SameOrb s s' ↔ T.satellite i) :=
  by
  induction w with
  | nil =>
    have e : T.wordPeriod [i] = T.period i := by simp [TuningData.wordPeriod]
    exact ⟨a i, a' i, by rw [List.nil_append, e]; exact S.po i,
      by rw [List.nil_append, e]; exact S.tu i, (S.sat i).symm⟩
  | cons j w ih =>
    obtain ⟨s, s', P, h, h1⟩ := ih
    obtain ⟨b, b', v, P', h', h2⟩ := comp_of hT _ _ _ _ _ _ _ _ _ _ (S.po j) (S.tu j) P h
    have e : T.wordPeriod (j :: w ++ [i]) = T.period j * T.wordPeriod (w ++ [i]) := by
      simp [TuningData.wordPeriod]
    have hv : v = T.root (j :: w ++ [i]) := h'.root.symm
    subst hv
    exact ⟨b, b', by rw [e]; exact P', by rw [e]; exact h', h2.trans h1⟩

end Sys

end MLC.Tn
