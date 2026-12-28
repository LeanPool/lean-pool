/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcK
public import LeanPool.MandelbrotLocalConnectivity.NcF
public import LeanPool.MandelbrotLocalConnectivity.TwA

/-!
# The invariance `𝓡`: a piece at time `t` is made of pieces at time `t + 1`

`notes-review/AL-blueprint-A.md`, package B6; `AL-proof.md`, 6.1; `AL-blueprint-B.md`, T14.

* `Pair`: the pair `(𝐟, ι) : U' ⇉ U` in the plane of the polynomial. `pairStep`: a class of a
  curve `ι ∘ γ`, `γ` in `U'`, whose pieces have image classes in `A`, is in `𝓡(A)`.
* `step`: the same for a curve `l` in `U N` and a piece at time `t`.
* `prn`: the sets `S_k` of 6.1; `prn_stop`: they are constant from some `k ≤ |S₀|` on.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Nc MLC.Tw

section
variable {p q : ℕ} [NeZero p] [NeZero q] (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ)
  (a : ZMod p → ℂ) (θ : Pt p q → ℝ)

/--
**The pair `(𝐟, ι) : U' ⇉ U`, read in the plane of the polynomial.** `Θ' = Θ ∘ ι` near the flowers
only; the last field is what is used.
-/
structure Pair (U U' : Set ℂ) (C C' : ZMod p → Set ℂ) (Θ Θ' F i : ℂ → ℂ) : Prop where
  m : Mrk K U C Θ
  m' : Mrk K U' C' Θ'
  semi : ∀ z ∈ U', f c (Θ' z) = Θ (F z)
  near : ∀ j, ∀ z ∈ C' j, ∀ᶠ y in 𝓝 z, Θ' y = Θ (i y)
  word :
    ∀ (γ : ℝ → ℂ) (w : FL p q),
      ContinuousOn γ (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U' ∧ ∀ j, Θ' (γ t) ≠ a j) →
          γ 0 ∈ ⋃ j, C' j →
            γ 1 ∈ ⋃ j, C' j →
              (Wd r θ (fun t => Θ' (γ t)) w ↔ Wd r θ (fun t => Θ (i (γ t))) w)
end

variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-- **One step**, for a curve in `U'`. -/
theorem pairStep (N : NestP c r p q K a θ) {U U' : Set ℂ} {C C' : ZMod p → Set ℂ}
    {Θ Θ' F i : ℂ → ℂ} (H : Pair c r K a θ U U' C C' Θ Θ' F i) (I : Imm U' C' U C i)
    {A : Set (Cl p q)} {γ : ℝ → ℂ} {σ : Cl p q} (hγ : ContinuousOn γ (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) U') (hσ : InC r K a θ (fun t => Θ (i (γ t))) σ)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, f c (Θ' (γ t)) ≠ a j)
    (hp :
      ∀ s t,
        Pc c K (fun u => Θ' (γ u)) s t →
          ∃ τ, (τ ∈ A ∨ τ.Triv) ∧ InC r K a θ (fun u => Θ (F (γ (s + u * (t - s))))) τ) :
    Rz c r K a θ A σ :=
  by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have k1 : ∀ z ∈ U', ∀ k, Θ (i z) ∈ K k → z ∈ C' (fl k) := fun z hz k h => by
    rw [← I.pre]
    exact ⟨hz, H.m.mem_of (I.maps hz) h⟩
  have k2 : ∀ j, ∀ z ∈ C' j, Θ' z = Θ (i z) := fun j z hz => (H.near j z hz).self_of_nhds
  have hcu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, Θ' (γ t) ≠ a j := fun t ht j e =>
    hc t ht (j + 1) (by rw [e, N.cyc])
  have s0 := k1 _ (hm h0) _ hσ.1.start
  have s1 := k1 _ (hm h1) _ hσ.1.stop
  refine
    ⟨fun t => Θ' (γ t), ⟨⟨H.m'.cont.comp hγ hm, ?_, ?_, hcu, fun t ht k h => ?_⟩, ?_⟩, hc,
      fun s t hst => ?_⟩
  · rw [k2 _ _ s0]; exact hσ.1.start
  · rw [k2 _ _ s1]; exact hσ.1.stop
  · have h2 := H.m'.mem_of (hm (Ioo_subset_Icc_self ht)) h
    rw [k2 _ _ h2] at h
    exact hσ.1.off t ht k h
  · exact
      (H.word γ σ.w hγ (fun t ht => ⟨hm ht, hcu t ht⟩) (mem_iUnion.2 ⟨_, s0⟩)
            (mem_iUnion.2 ⟨_, s1⟩)).2
        hσ.2
  · obtain ⟨τ, h2, h3⟩ := hp s t hst
    refine ⟨τ, h2, h3.congr fun u hu => ?_⟩
    obtain ⟨a1, a2, a3, -⟩ := hst
    exact H.semi _ (hm ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)

/-! ## A tower -/
section
variable {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ} {Θ Θ' : ℂ → ℂ}

section
variable (T : Tower p U C fs is)
include T

lemma cm {t s : ℕ} {z : ℂ} (hz : z ∈ U (t + s)) :
    ft fs 0 t (ft is t s z) = ft is 0 s (ft fs s t z) := by
  have := T.comm' 0 t s (z := z) (by rwa [zero_add]); rwa [zero_add, zero_add] at this
lemma cm_isl {t s : ℕ} {z : ℂ} (hz : z ∈ U (t + s)) (i : ZMod p) :
    ft fs 0 t (ft is t s z) ∈ C 0 i ↔ ft fs s t z ∈ C s i := by
  have := T.i_isl 0 t s (z := z) (by rwa [zero_add]) i; rwa [zero_add, zero_add] at this
lemma cm_mem {t s : ℕ} {z : ℂ} (hz : z ∈ U (t + s)) : ft fs s t z ∈ U s :=
  T.ft_maps s t (by rwa [add_comm])
lemma imm0 (s : ℕ) : Imm (U s) (C s) (U 0) (C 0) (ft is 0 s) := by
  have := T.imm 0 s; rwa [zero_add] at this
end

lemma aff_mem {u v y : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    u + y * (v - u) ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩

/--
**One step, in the tower**: `l` is a curve in `U (t + 1 + s)`, without cusps at time `t + 1`, and
`(u, v)` a piece at time `t` of class `σ`. If the pieces at time `t + 1` have classes in `A`, then
`σ ∈ 𝓡(A)`.
-/
theorem step (N : NestP c r p q K a θ) (T : Tower p U C fs is)
    (H : Pair c r K a θ (U 0) (U 1) (C 0) (C 1) Θ Θ' (fs 0) (is 0)) {A : Set (Cl p q)}
    {t s : ℕ} {l : ℝ → ℂ} (l1 : ContinuousOn l (Icc 0 1))
    (l2 : MapsTo l (Icc 0 1) (U (t + 1 + s)))
    (l3 : ∀ y ∈ Icc (0 : ℝ) 1, ∀ j, Θ (ft fs 0 (t + 1) (ft is (t + 1) s (l y))) ≠ a j)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) {σ : Cl p q}
    (hσ : InC r K a θ (fun y => Θ (ft fs 0 t (ft is t (s + 1) (l (u + y * (v - u)))))) σ)
    (hp :
      ∀ u v,
        PcF (ft fs 0 (t + 1)) (C 0) (fun y => ft is (t + 1) s (l y)) u v →
          ∃ τ,
            (τ ∈ A ∨ τ.Triv) ∧
              InC r K a θ
                (fun y => Θ (ft fs 0 (t + 1) (ft is (t + 1) s (l (u + y * (v - u)))))) τ) :
    Rz c r K a θ A σ :=
  by
  set z : ℝ → ℂ := fun y => l (u + y * (v - u)) with hz
  have z1 : ContinuousOn z (Icc 0 1) :=
    l1.comp (by fun_prop) fun y hy => aff_mem hu huv hv hy
  have z2 : ∀ y ∈ Icc (0 : ℝ) 1, z y ∈ U (t + 1 + s) := fun y hy =>
    l2 (aff_mem hu huv hv hy)
  have z3 : ∀ y ∈ Icc (0 : ℝ) 1, z y ∈ U (t + (s + 1)) := fun y hy => by
    rw [← add_assoc, add_right_comm]; exact z2 y hy
  set γ : ℝ → ℂ := fun y => ft is 1 s (ft fs (s + 1) t (z y)) with hγ
  have I1 := T.imm 1 s
  have w1 : ∀ y ∈ Icc (0 : ℝ) 1, ft fs (s + 1) t (z y) ∈ U (1 + s) := fun y hy => by
    rw [add_comm 1 s]; exact cm_mem T (z3 y hy)
  have g1 : ContinuousOn γ (Icc 0 1) :=
    I1.holo.continuousOn.comp
      ((T.ft_holo (s + 1) t).continuousOn.comp z1 fun y hy => by
        rw [add_comm (s + 1) t]
        exact z3 y hy)
      w1
  have g2 : MapsTo γ (Icc 0 1) (U 1) := fun y hy => I1.maps (w1 y hy)
  have g3 : ∀ y ∈ Icc (0 : ℝ) 1, is 0 (γ y) = ft fs 0 t (ft is t (s + 1) (z y)) :=
    fun y hy => by rw [cm T (z3 y hy), ft_succ']
  have g4 : ∀ y ∈ Icc (0 : ℝ) 1, fs 0 (γ y) = ft fs 0 (t + 1) (ft is (t + 1) s (z y)) :=
    fun y hy => by
    have h1 := cm T (t := 1) (s := s) (w1 y hy)
    rw [cm T (z2 y hy), ft_succ' fs s t]; exact h1
  refine
    pairStep N H (T.i_imm 0) g1 g2 (hσ.congr fun y hy => by dsimp only; rw [g3 y hy])
      (fun y hy j => ?_) fun s' t' hst => ?_
  · rw [H.semi _ (g2 hy), g4 y hy]; exact l3 _ (aff_mem hu huv hv hy) j
  · obtain ⟨a1, a2, a3, ⟨i, a4⟩, ⟨i', a5⟩, a6⟩ := hst
    have hd : 0 < v - u := sub_pos.2 huv
    have b1 : s' ∈ Icc (0 : ℝ) 1 := ⟨a1, by linarith⟩
    have b2 : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, a3⟩
    have key :
      ∀ y ∈ Icc (0 : ℝ) 1,
        ∀ k, f c (Θ' (γ y)) ∈ K k → ft fs 0 (t + 1) (ft is (t + 1) s (z y)) ∈ C 0 (fl k) :=
      fun y hy k h => by
      rw [H.semi _ (g2 hy)] at h
      rw [← g4 y hy]; exact H.m.mem_of (T.f_maps 0 (g2 hy)) h
    obtain ⟨τ, h1, h2⟩ :=
      hp (u + s' * (v - u)) (u + t' * (v - u))
        ⟨by nlinarith, by nlinarith, (aff_mem hu huv hv b2).2, ⟨_, key s' b1 i a4⟩,
          ⟨_, key t' b2 i' a5⟩, fun w hw j hj =>
          by
          set y := (w - u) / (v - u) with hy
          have e : w = u + y * (v - u) := by rw [hy, div_mul_cancel₀ _ hd.ne']; ring
          have hy1 : y ∈ Ioo s' t' :=
            ⟨by rw [hy, lt_div_iff₀ hd]; linarith [hw.1], by rw [hy, div_lt_iff₀ hd]; linarith
                [hw.2]⟩
          have hy2 : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
          dsimp only at hj
          rw [e] at hj
          change ft fs 0 (t + 1) (ft is (t + 1) s (z y)) ∈ C 0 j at hj
          obtain ⟨k, -, hk⟩ := H.m.petal hj
          exact a6 y hy1 k (by rw [H.semi _ (g2 hy2), g4 y hy2]; exact hk)⟩
    refine ⟨τ, h1, h2.congr fun y hy => ?_⟩
    dsimp only
    rw [g4 _ (aff_mem a1 a2 a3 hy), hz]
    dsimp only
    ring_nf
end

/-! ## Pruning -/

/-- `S₀ ⊇ S₁ ⊇ …`, `S (k + 1) = S k ∩ 𝓡(S k)` -/
def prn (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ)
    (S₀ : Set (Cl p q)) : ℕ → Set (Cl p q)
  | 0 => S₀
  | k + 1 => {τ ∈ prn c r K a θ S₀ k | Rz c r K a θ (prn c r K a θ S₀ k) τ}

omit [NeZero p] [NeZero q] in
lemma prn_sub (S₀ : Set (Cl p q)) (k : ℕ) : prn c r K a θ S₀ k ⊆ S₀ := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (sep_subset _ _).trans ih

omit [NeZero p] [NeZero q] in
/-- it stops after at most `|S₀|` steps -/
lemma prn_stop {S₀ : Set (Cl p q)} (hf : S₀.Finite) :
    ∃ k ≤ S₀.ncard, prn c r K a θ S₀ (k + 1) = prn c r K a θ S₀ k :=
  by
  by_contra! h
  have key : ∀ k ≤ S₀.ncard + 1, (prn c r K a θ S₀ k).ncard + k ≤ S₀.ncard := fun k => by
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (prn c r K a θ S₀ (k + 1)).ncard < (prn c r K a θ S₀ k).ncard :=
        ncard_lt_ncard ((sep_subset _ _).ssubset_of_ne (h k (by omega)))
          (hf.subset (prn_sub S₀ k))
      omega
  have := key _ le_rfl
  omega

end MLC.Pn
