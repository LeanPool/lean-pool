/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Algebra

/-!
# The deterministic witness bound `L_q(A) ≥ φ(q)`

This is the deterministic part of the proof of Theorem 1.1 given Proposition 1.4:
for a singular, twin-free simple `d`-regular graph without stopping sets of size
`3, …, t` (where `d t < n`), and for primes `p, r > d`, if the bad kernel event of
(5) fails then every unit multiple of a primitive integer null vector, reduced
modulo `q = p r`, is a lifted witness. Hence `L_q(A) ≥ φ(q)`.
-/

@[expose] public section

namespace SharpSingularity

open Matrix Finset

/-- A nonzero null vector modulo a prime `p > d` of a twin-free `d`-regular graph
with no stopping set of size in `[3, t]`, `d t < n`, is far from every constant word:
an untouched row forces the constant to vanish, and then the support would be a
small nonempty stopping set. -/
theorem not_nearConst_of_mem_ker {n d p t : ℕ} (hp : p.Prime) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hreg : ∀ v, (G.neighborFinset v).card = d) (hd : 1 ≤ d)
    (hdp : d < p) (htw : ¬ HasTwins G) (hst : ¬ HasSmallStopping G t) (hdt : d * t < n)
    (x : Fin n → ZMod p) (hx : G.adjMatrix (ZMod p) *ᵥ x = 0) (hx0 : x ≠ 0) :
    ¬ NearConst t x := by
  have := Fact.mk hp
  rintro ⟨c, hc⟩
  set T : Finset (Fin n) := univ.filter (fun i => x i ≠ c) with hTdef
  have hT : T.card ≤ t := by
    rw [← Set.ncard_coe_finset]
    convert hc using 2
    ext i; simp [T]
  -- An untouched row.
  have hcov : (T.biUnion fun j => G.neighborFinset j).card < n := by
    calc _ ≤ ∑ j ∈ T, (G.neighborFinset j).card := card_biUnion_le
      _ = T.card * d := by simp [hreg]
      _ ≤ t * d := Nat.mul_le_mul_right _ hT
      _ < n := by rw [mul_comm]; exact hdt
  obtain ⟨i, hi⟩ : ∃ i, i ∉ T.biUnion fun j => G.neighborFinset j := by
    by_contra h
    push Not at h
    have hsub : (univ : Finset (Fin n)) ⊆ T.biUnion fun j => G.neighborFinset j :=
      fun i _ => h i
    have := card_le_card hsub
    simp only [card_univ, Fintype.card_fin] at this
    omega
  have hrow : ∀ j, G.Adj i j → x j = c := by
    intro j hij
    by_contra hne
    exact hi (mem_biUnion.mpr ⟨j, by simp [T, hne], (G.mem_neighborFinset j i).mpr hij.symm⟩)
  have hc0 : c = 0 := by
    have hsum := congrFun hx i
    rw [G.adjMatrix_mulVec_apply,
      Finset.sum_congr rfl (fun j hj => hrow j ((G.mem_neighborFinset i j).mp hj)), sum_const,
      hreg, Pi.zero_apply, nsmul_eq_mul] at hsum
    have hd0 : (d : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    exact (mul_eq_zero.mp hsum).resolve_left hd0
  subst hc0
  have hstop : IsStopping G T := isStopping_support G x hx
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hx0
    funext j
    by_contra hj
    rw [Pi.zero_apply] at hj
    have : j ∈ T := by simp [T, hj]
    rw [h] at this
    simp at this
  rcases Nat.lt_or_ge T.card 3 with h3 | h3
  · have hpos := hTne.card_pos
    interval_cases hTc : T.card
    · obtain ⟨v, hv⟩ := card_eq_one.mp hTc
      rw [hv] at hstop
      refine not_isStopping_singleton G v ?_ hstop
      have : (G.neighborFinset v).Nonempty := by
        rw [← card_pos, hreg]; omega
      obtain ⟨u, hu⟩ := this
      exact ⟨u, ((G.mem_neighborFinset v u).mp hu).symm⟩
    · obtain ⟨a, b, hab, hv⟩ := card_eq_two.mp hTc
      rw [hv] at hstop
      exact htw (hasTwins_of_isStopping_pair G hab hstop)
  · exact hst ⟨T, h3, hT, hstop⟩

/-- Reduction modulo a divisor `m ∣ q` of a multiple of an integer vector. -/
theorem cast_unit_mul_intCast {q m : ℕ} (hm : m ∣ q) (u : ZMod q) (k : ℤ) :
    ((u * (k : ZMod q)).cast : ZMod m) = (u.cast : ZMod m) * (k : ZMod m) := by
  rw [ZMod.cast_mul hm, ZMod.cast_intCast hm]

/-- The reduction modulo a prime divisor `m ∣ q` of a unit multiple of a primitive
integer null vector is a nonzero modular null vector, hence far from constants. -/
theorem not_nearConst_reduction {n d q m t : ℕ} (hm : m.Prime) (hmq : m ∣ q)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hreg : ∀ v, (G.neighborFinset v).card = d)
    (hd : 1 ≤ d) (hdm : d < m) (htw : ¬ HasTwins G) (hst : ¬ HasSmallStopping G t)
    (hdt : d * t < n) (w : Fin n → ℤ) (hw : G.adjMatrix ℤ *ᵥ w = 0)
    (hw1 : (univ : Finset (Fin n)).gcd w = 1) (u : (ZMod q)ˣ) :
    G.adjMatrix (ZMod m) *ᵥ (fun i => (((u : ZMod q) * (w i : ZMod q)).cast : ZMod m)) = 0 ∧
      ¬ NearConst t (fun i => (((u : ZMod q) * (w i : ZMod q)).cast : ZMod m)) := by
  have := Fact.mk hm
  have hfun : (fun i => (((u : ZMod q) * (w i : ZMod q)).cast : ZMod m)) =
      fun i => ((u : ZMod q).cast : ZMod m) * (w i : ZMod m) := by
    funext i; exact cast_unit_mul_intCast hmq _ _
  have hker := adjMatrix_mulVec_cast_eq_zero G w hw ((u : ZMod q).cast : ZMod m)
  refine ⟨hfun ▸ hker, ?_⟩
  rw [hfun]
  refine not_nearConst_of_mem_ker hm hreg hd hdm htw hst hdt _ hker ?_
  intro h0
  have hunit : IsUnit ((u : ZMod q).cast : ZMod m) := by
    have := u.isUnit.map (ZMod.castHom hmq (ZMod m))
    simpa [ZMod.castHom_apply] using this
  apply cast_ne_zero_of_gcd_eq_one hm w hw1
  funext i
  have := congrFun h0 i
  simp only [Pi.zero_apply] at this ⊢
  exact (hunit.mul_right_eq_zero).mp this

/-- **The deterministic core of the proof of Theorem 1.1.** For a singular, twin-free
simple `d`-regular graph (`d ≥ 1`) with no stopping set of size in `[3, t]`, `d t < n`,
and primes `p, r > d` such that the bad kernel event of (5) fails, the lifted witness
count satisfies `L_{pr}(A) ≥ φ(pr)`. -/
theorem totient_le_liftedWitnessCount {n d p r t cap : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (hd : 1 ≤ d) (hp : p.Prime) (hr : r.Prime)
    (hdp : d < p) (hdr : d < r) (hdt : d * t < n)
    (hsing : IsSingular G) (htw : ¬ HasTwins G) (hst : ¬ HasSmallStopping G t)
    (hbad : ¬ BadKernel G p t cap) :
    (p * r).totient ≤ liftedWitnessCount G p r t cap := by
  classical
  have hreg : ∀ v, (G.neighborFinset v).card = d := by
    intro v
    unfold regularGraphs at hG
    rw [mem_filter] at hG
    have := hG.2 v
    rw [← this, SimpleGraph.card_neighborFinset_eq_degree]
  unfold IsSingular at hsing
  obtain ⟨w, hw, hw1⟩ := exists_primitive_null _ hsing
  have : NeZero (p * r) := ⟨(Nat.mul_pos hp.pos hr.pos).ne'⟩
  have hwit : ∀ u : (ZMod (p * r))ˣ,
      IsLiftedWitness G p r t cap (fun i => (u : ZMod (p * r)) * (w i : ZMod (p * r))) := by
    intro u
    obtain ⟨hkp, hfp⟩ := not_nearConst_reduction hp (dvd_mul_right p r) hreg hd hdp htw hst hdt
      w hw hw1 u
    obtain ⟨-, hfr⟩ := not_nearConst_reduction hr (dvd_mul_left r p) hreg hd hdr htw hst hdt
      w hw hw1 u
    unfold IsLiftedWitness
    refine ⟨⟨hfp, fun hcap => hbad ?_⟩, hfr, ?_, ?_⟩
    · unfold BadKernel
      exact ⟨_, hkp, hfp, hcap⟩
    · exact adjMatrix_mulVec_cast_eq_zero G w hw _
    · have hlift := (lifting_congruences (G.adjMatrix ℤ) (G.isSymm_adjMatrix) w
        (fun i => (((u : ZMod (p * r)) * (w i : ZMod (p * r))).val : ℤ)) hw
        ((p * r : ℕ) : ℤ) (((u : ZMod (p * r))).val : ℤ) (fun i => ?_)).2
      · simpa using hlift
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
  let f : (ZMod (p * r))ˣ → {x : Fin n → ZMod (p * r) // IsLiftedWitness G p r t cap x} :=
    fun u => ⟨_, hwit u⟩
  have hf : Function.Injective f := by
    intro u u' h
    exact units_smul_injective w hw1 (congrArg Subtype.val h)
  calc (p * r).totient = Nat.card (ZMod (p * r))ˣ := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    _ ≤ liftedWitnessCount G p r t cap := Nat.card_le_card_of_injective f hf

end SharpSingularity
