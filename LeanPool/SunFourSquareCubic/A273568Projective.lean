/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Tables

/-! # Projective -/

@[expose] public section

namespace Sun273568.Projective
open Geo Mark OddGrid Sun273568.Field


/-- The primes data for the projective construction. -/
def primes (F : Family) : List ℕ := F.b.p :: F.b.other.map Prod.fst
/-- The product data for the projective construction. -/
def product : List ℕ → ℤ
  | [] => 1
  | p::l => p * product l

/-- The valid data for the projective construction. -/
def valid : List ℕ → Bool
  | [] => true
  | p::l => decide p.Prime && (Int.gcd (p : ℤ) (product l) == 1) && valid l

lemma family_facts (F : Family) (hf : F ∈ allFamilies) :
    product (primes F) = modulus F ∧ valid (primes F) = true := by
  simp only [allFamilies,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma local_info {q : ℕ} {l : List ℕ} (hl : valid l = true) (hq : q ∈ l) :
    q.Prime ∧ (q : ℤ) ∣ product l := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
    rw [product]
    rcases List.mem_cons.mp hq with rfl|h
    · exact ⟨hl.1.1,dvd_mul_right _ _⟩
    · exact ⟨(ih hl.2 h).1,dvd_mul_of_dvd_right (ih hl.2 h).2 _⟩

lemma scalar_eq {q k a : ℤ} (e : k ≡ a [ZMOD q]) (z : Vec) :
    cut q (scale k z) = cut q (scale a z) :=
  Prod.ext (e.mul_right z.1) (Prod.ext (e.mul_right z.2.1) (e.mul_right z.2.2))

/-- The unit may be chosen independently at each prime, even at primes
    where all three coordinates vanish. -/
lemma simultaneous {l : List ℕ} (hl : valid l = true) (v : Vec) :
    ∃ k : ℤ, IsCoprime (product l) k ∧ ∀ q ∈ l, cut q (scale k v) ∈ probes q := by
  induction l with
  | nil => exact ⟨1,⟨0,1,by ring⟩,by simp⟩
  | cons p l ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hl
    obtain ⟨a,ha,ea⟩ := Field.normalize hl.1.1 v
    obtain ⟨b,hb,eb⟩ := ih hl.2
    obtain ⟨m,n,eq⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hl.1.2
    let k := a + (p : ℤ) * (m * (b - a))
    have ek : k = b + product l * (n * (a - b)) := by
      unfold k
      linear_combination (b - a) * eq
    rw [product]
    refine ⟨k,IsCoprime.mul_left (ha.add_mul_left_right _) ?_,?_⟩
    · rw [ek]; exact hb.add_mul_left_right _
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · have e : k ≡ a [ZMOD (q : ℤ)] := by
        exact Int.modEq_iff_dvd.mpr ⟨-(m * (b - a)),by unfold k;ring⟩
      rwa [scalar_eq e]
    · have e : k ≡ b [ZMOD product l] := by
        exact Int.modEq_iff_dvd.mpr ⟨-(n * (a - b)),by rw [ek];ring⟩
      rw [scalar_eq (e.of_dvd (local_info hl.2 h).2)]
      exact eb q h

/-- The normal condition used in the projective argument. -/
def Normal (F : Family) (z : Vec) : Prop := ∀ q ∈ primes F, cut q z ∈ probes q
/-- The u data for the projective construction. -/
def U (H k : ℤ) (z : Vec) := cut H (scale k z)

lemma cut_smaller {q H : ℤ} (hd : q ∣ H) (v : Vec) : cut q (cut H v) = cut q v := by
  have a (x : ℤ) : x % H ≡ x [ZMOD q] :=
    Int.ModEq.of_dvd hd (show x % H ≡ x [ZMOD H] from Int.emod_emod _ _)
  exact Prod.ext (a _) (Prod.ext (a _) (a _))

theorem representative {F : Family} (hf : F ∈ allFamilies) (z : Vec) :
    ∃ k : ℤ, IsCoprime (modulus F) k ∧ Normal F (U (modulus F) k z) := by
  obtain ⟨hm,hv⟩ := family_facts F hf
  obtain ⟨k,hk,h⟩ := simultaneous hv z
  rw [← hm]
  refine ⟨k,hk,?_⟩
  intro q hq
  unfold U
  rw [cut_smaller (local_info hv hq).2]
  exact h q hq

lemma transfer {q H k : ℤ} (hk : IsCoprime H k) (hd : q ∣ H) (f z : Vec) :
    q ∣ dot f (U H k z) ↔ q ∣ dot f z := by
  unfold U
  rw [((cut_right H f (scale k z)).of_dvd hd).dvd_iff,scale_dot]
  exact ⟨(hk.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

lemma pick {F : Family} {H k : ℤ} (dh : Denom F H) (hk : IsCoprime H k) (v : Vec) :
    firstLines (U H k v) F = firstLines v F := by
  unfold firstLines
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  have e : hits a.1 (U H k v) a.2.2.2 = hits a.1 v a.2.2.2 := by
    unfold hits
    apply List.filter_congr
    intro d _
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,← Int.dvd_iff_emod_eq_zero,← Int.dvd_iff_emod_eq_zero]
    exact transfer hk (dh.2.2.2.2 a ha) d v
  unfold chooseOther
  rw [e]

lemma labels {F : Family} {H k : ℤ} {z : Vec} {a : Label}
    (dh : Denom F H) (hk : IsCoprime H k) (ha : Candidate F z a) (hi : Incident F z a) :
    Candidate F (U H k z) a ∧ Incident F (U H k z) a := by
  constructor
  · unfold Candidate at *
    rwa [pick dh hk]
  · exact ⟨fun u hu => (transfer hk (line_div dh ha u hu) u.2 z).mpr (hi.1 u hu),
      (transfer hk dh.2.2.2.1 a.back z).mpr hi.2.1, (transfer hk dh.2.2.2.1 a.go z).mpr hi.2.2⟩

lemma sq_unit {q : ℕ} {H k : ℤ} {v : Vec} {s : Bool} (hp : q.Prime)
    (hd : (q : ℤ) ∣ H) (hu : IsCoprime H k) (hs : Grid.Square v q s) :
    Grid.Square (U H k v) q s := by
  obtain ⟨j,hj,hn,he⟩ := hs
  obtain ⟨l,hl,el⟩ := Int.existsUnique_equiv_nat (k * j) (show (0 : ℤ)<q by exact_mod_cast hp.pos)
  have e := ((cut_dot H (scale k v) (scale k v)).of_dvd hd).add (el.pow 2)
  rw [dot_scale, scale_dot, show k * (k * dot v v) + (k * j) ^ 2 = k ^ 2 * (dot v v + (j : ℤ) ^ 2)
    by ring] at e
  refine ⟨l,by omega,?_,e.trans (by simpa using he.mul_left (k ^ 2))⟩
  rintro hs rfl
  have hn0 : ¬ (q : ℤ) ∣ (j : ℤ) :=
    fun d => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (hn hs)) hj (Int.natCast_dvd_natCast.mp
      d)
  exact hn0 ((hu.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left
    (Int.modEq_zero_iff_dvd.mp (by simpa using el.symm)))

lemma admitted {F : Family} {H k : ℤ} {z : Vec} (hf : F ∈ allFamilies)
    (dh : Denom F H) (hk : IsCoprime H k) (hz : Admitted F H z) :
    Admitted F H (U H k z) := by
  have hv := (family_facts F hf).2
  refine ⟨by simp [U,cut],sq_unit (local_info hv List.mem_cons_self).1 dh.2.2.2.1 hk hz.2.1,?_⟩
  intro a ha
  have hmem : a.1 ∈ primes F := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  exact sq_unit (local_info hv hmem).1 (dh.2.2.2.2 _ ha) hk (hz.2.2 _ ha)

lemma tiling {H k C : ℤ} {z x b r : Vec} (hk : IsCoprime H k)
    (ht : Tiling C H x (U H k z) r b) : Tiling C H x z r b := by
  induction ht with
  | @done b M h =>
    apply Tiling.done (M:=M)
    unfold Works at h ⊢
    dsimp only at h ⊢
    rwa [transfer hk (dvd_refl H) M.1 z,transfer hk (dvd_refl H) M.2.1 z,
      transfer hk (dvd_refl H) M.2.2 z] at h
  | split _ _ _ _ a b c d => exact .split a b c d

lemma act_scale (M : Mat) (k : ℤ) (z : Vec) :
    act M (scale k z) = scale k (act M z) := by simp only [act,scale_dot]; rfl

lemma commute (q k : ℤ) (z : Vec) :
    scale q (scale k z) = scale k (scale q z) := by
  simp only [scale,Prod.mk.injEq]; exact ⟨by ring,by ring,by ring⟩

lemma cut_lin {H : ℤ} {u v : Vec} (k : ℤ) (e : cut H u = cut H v) :
    cut H (scale k u) = cut H (scale k v) := by
  rw [← OddGrid.scaled H k u,e,OddGrid.scaled]

/-- Pull a whole rejection tree back along a unit. Each successor is
    transported through both congruences, including at the move prime. -/
theorem pull {F : Family} {H k : ℤ} {x r : Vec} (hf : F ∈ allFamilies)
    (dh : Denom F H) (hk : IsCoprime H k) (bad : Rejected F H x r) :
    ∀ z, U H k z = r → Rejected F H x z := by
  induction bad with
  | @direct x r faces =>
    intro z he
    subst r
    exact .direct (fun b t h => tiling hk (faces b t h))
  | @move x r y q M hq hd ho hm hx hp _ ih =>
    intro z he
    subst r
    refine .move hq hd ho ⟨(transfer hk hd _ _).mp hm.1,
      (transfer hk hd _ _).mp hm.2.1,(transfer hk hd _ _).mp hm.2.2⟩ hx hp ?_
    intro w hw e₁ e₂
    apply ih (U H k w) (admitted hf dh hk hw) _ _ w rfl
    · unfold U
      rw [OddGrid.scaled,acted,commute q k,act_scale]
      exact cut_lin k e₁
    · unfold U
      rw [rcut,OddGrid.scaled,RotationStep.right_scale,commute q k]
      exact cut_lin k e₂

/-- The reduced tables condition used in the projective argument. -/
def ReducedTables : Prop :=
  ∀ F ∈ allFamilies, let H := modulus F;
    ∀ z : Vec, Admitted F H z → Normal F z → ∀ a : Label,
      Candidate F z a → Incident F z a → Twins.Retained F a ∨ Rejected F H a.x z

theorem covers (h : ReducedTables) : OddTables := by
  intro F hf H z hz a ha hi
  obtain ⟨k,hk,hn⟩ := representative hf z
  have dh := (modulus_ok F hf).1
  obtain ⟨ha',hi'⟩ := labels dh hk ha hi
  rcases h F hf _ (admitted hf dh hk hz) hn a ha' hi' with ok|bad
  · exact .inl ok
  · exact .inr (pull hf dh hk bad z rfl)

theorem equivalent : ReducedTables ↔ OddTables :=
  ⟨covers,fun h F hf z hz _ a ha hi => h F hf z hz a ha hi⟩

end Sun273568.Projective
